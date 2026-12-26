// A single worker belongs to one language. The UI serializes requests and can
// terminate this worker (including webR's child worker) during a long computation.
let engine, helpers, id, pending, length, flushTimer;
let stepping, resume;
let elementMode, elementSupport, operationMode, functionMode;
const helperSources = new Map();
async function stepHelper(file) {
  if (!helperSources.has(file)) {
    const response = await fetch(new URL(file, location.href));
    if (!response.ok) throw Error("Could not load the calculation stepper.");
    helperSources.set(file, await response.text());
  }
  return helperSources.get(file);
}
// A stepping worker owns one interpreter scope for the entire walk. The
// parsers supply source spans and nested blocks. All values, iterators and
// branch conditions stay in the native interpreter until a line is requested.
let lastLine;
async function execute(statements, evaluate, snapshot, ops) {
  if (!statements.length) throw Error("Add a statement before stepping.");
  if (!stepping) return evaluate(statements[0][2], 1, true, true);
  if (statements.length > 300)
    throw Error("Step through up to 300 statements at once, or use Run code.");
  const hasLoops = statements.some(
    (node) => !!node[3] && node[3] !== "elements",
  );
  const containsMap = (nodes) =>
    nodes.some(
      (node) =>
        node[3] === "elements" ||
        (node[6] && (containsMap(node[6]) || containsMap(node[7]))),
    );
  const hasElements = elementSupport && containsMap(statements);
  let functionEvents = 0,
    elementEvents = 0,
    operationEvents = 0;
  let events = 0,
    size = 0,
    index = 0;
  function begin([start, end, source], loop, progress) {
    if (++events > 1500 || size > 16e6)
      throw Error(
        "This trace is full. Try a shorter loop or smaller data set.",
      );
    lastLine = {
      start,
      end,
      source,
      index,
      total: statements.length,
      hasLoops,
      hasElements,
      loop,
      progress,
    };
    send("line", lastLine);
  }
  async function pause(final, reuse = false) {
    if (final) return;
    const values = reuse ? undefined : await snapshot();
    if (values) size += JSON.stringify(values).length;
    flush();
    await new Promise((resolve) => {
      resume = resolve;
      send("pause", { values, line: lastLine, reuse });
    });
  }
  // Each statement owns a segment of its enclosing Manim clip. Subdivide
  // that segment again for nested loops and selected conditional branches.
  async function block(nodes, parent, lo, hi, tail, final) {
    const width = (hi - lo) / Math.max(1, nodes.length);
    for (const [i, node] of nodes.entries()) {
      const end = i === nodes.length - 1;
      const signal = await run(
        node,
        parent,
        lo + width * i,
        lo + width * (i + 1),
        tail && end,
        final && end,
      );
      if (signal) return signal;
    }
  }
  async function run(node, parent, lo, hi, tail, final) {
    const [start, , source, kind, expr, target, body, other] = node;
    const loop = parent && { ...parent, phase: "body", end: tail };
    if (!kind || kind === "elements") {
      begin(node, loop, hi);
      // Only one cursor owns a statement. Switching to Next line drains it
      // in the same interpreter without repeating any completed operations.
      const calls =
        functionMode &&
        (await ops.calls(source, start, final && !parent, !parent));
      if (calls) {
        const statement = lastLine;
        let at = 0;
        try {
          for (;;) {
            const item = await calls.next(!functionMode);
            if (!item) break;
            const call = { ...item, at: ++at, group: events };
            size += JSON.stringify(call).length;
            if (++functionEvents > 5000 || size > 16e6)
              throw Error(
                "Function trace full. Try fewer calls or a smaller sample.",
              );
            lastLine = {
              ...statement,
              call,
              start: item.line,
              end: item.end,
              source: item.source,
              loop: loop && { ...loop, end: false },
              progress: lo + ((hi - lo) * at) / (at + 4),
            };
            send("line", lastLine);
            if (item.error)
              throw Error(
                item.name + " · line " + item.line + "\n" + item.error,
              );
            await pause(false, true);
          }
        } finally {
          await calls.close();
        }
        lastLine = { ...statement, returned: at };
        if (at) send("line", lastLine);
        await pause(final);
        return;
      }
      const operations =
        operationMode &&
        (await ops.operations(source, start, final && !parent, !parent));
      if (operations) {
        const statement = lastLine;
        let at = 0;
        try {
          for (;;) {
            const item = await operations.next(!operationMode);
            if (!item) break;
            const operation = { ...item, at: ++at, group: events };
            size += JSON.stringify(operation).length;
            if (++operationEvents > 5000 || size > 16e6)
              throw Error(
                "Operation trace full. Use Next line for longer calculations.",
              );
            const portion = item.total ? at / (item.total + 1) : at / (at + 3);
            lastLine = {
              ...statement,
              operation,
              progress: lo + (hi - lo) * portion,
              loop: loop && { ...loop, end: false },
            };
            send("line", lastLine);
            if (item.error) throw Error("At " + item.expr + "\n" + item.error);
            await pause(false, true);
          }
        } finally {
          await operations.close();
        }
        lastLine = { ...statement, calculated: at };
        if (at) send("line", lastLine);
        await pause(final);
        return;
      }
      const cursor =
        kind === "elements" &&
        elementMode &&
        (await ops.elements(source, start, final && !parent, !parent));
      if (cursor) {
        const statement = lastLine;
        let at = 0;
        try {
          for (;;) {
            let item;
            try {
              item = await cursor.next(!elementMode);
            } catch (error) {
              lastLine = { ...statement, progress: lastLine.progress };
              send("line", lastLine);
              throw Error(
                (elementMode
                  ? "At element " + (at + 1)
                  : "While finishing this expression") +
                  "\n" +
                  error.message,
              );
            }
            if (!item) break;
            if (++elementEvents > 5000)
              throw Error(
                "Element trace full. Use Next line for long vectors.",
              );
            at++;
            const element = { ...item, at, group: events };
            size += JSON.stringify(element).length;
            if (size > 16e6) throw Error("Trace full. Try a shorter vector.");
            const fraction = item.total ? at / (item.total + 1) : at / (at + 3);
            lastLine = {
              ...statement,
              element,
              progress: lo + (hi - lo) * fraction,
              loop: loop && { ...loop, end: false },
            };
            if (at > 1) send("line", lastLine);
            // The assignment has not happened. Keep one copy of the prior
            // namespace, even for thousands of distinct bootstrap samples.
            await pause(false, true);
          }
        } finally {
          await cursor.close();
        }
        lastLine = { ...statement, assembled: at };
        if (at) send("line", lastLine);
      } else await evaluate(source, start, final && !parent, !parent);
      await pause(final);
      return;
    }
    if (kind === "continue" || kind === "break") {
      begin(node, { ...loop, phase: kind, end: true }, hi);
      await pause(kind === "break" && parent.terminal);
      return kind;
    }
    if (kind === "if") {
      begin(node, loop, lo);
      const pass = await ops.test(expr);
      const branch = pass ? body : other;
      lastLine.pass = pass;
      lastLine.progress = branch.length ? lo + (hi - lo) * 0.25 : hi;
      if (loop && branch.length) loop.end = false;
      await pause(final && !branch.length);
      return block(branch, parent, lastLine.progress, hi, tail, final);
    }
    let iterator,
      iteration = 0;
    const loopEnd = other.length ? lo + 0.95 * (hi - lo) : hi;
    const path = parent ? [...parent.path, parent.iteration] : [];
    try {
      for (;;) {
        const current = {
          kind,
          header: start,
          variable: target,
          iteration: iteration + 1,
          path,
          phase: "enter",
          terminal: final,
        };
        begin(node, current, lo);
        if (kind === "for" && !iterator)
          iterator = await ops.open(expr, target);
        const enter = iterator
          ? await iterator.next()
          : kind === "repeat" || (await ops.test(expr));
        if (iterator?.total >= 0) current.total = iterator.total;
        if (!enter) {
          Object.assign(current, { iteration, phase: "exit", end: false });
          lastLine.progress = loopEnd;
          await pause(final && !other.length);
          return block(other, parent, lastLine.progress, hi, tail, final);
        }
        iteration++;
        // Open-ended loops approach their final hold without guessing a count.
        const fraction = (n) =>
          current.total ? Math.min(1, n / current.total) : n / (n + 3);
        const from = lo + (loopEnd - lo) * fraction(iteration - 1);
        const to = lo + (loopEnd - lo) * fraction(iteration);
        current.end = !body.length;
        lastLine.progress = from + (to - from) / (body.length + 1);
        await pause(false);
        const signal = await block(
          body,
          current,
          lastLine.progress,
          to,
          true,
          false,
        );
        if (signal === "break") return;
      }
    } finally {
      iterator?.close?.();
    }
  }
  // Reserve most of the clip for the repeated work, even when the loop
  // has several setup statements before it and a single output after it.
  const weights = statements.map((node) =>
    functionMode &&
    /\w+\s*\(/.test(node[2]) &&
    !/^(def\s|print\s*\()|function\s*\(/.test(node[2])
      ? 6
      : node[3] === "elements"
        ? hasElements
          ? 4
          : 1
        : node[3]
          ? Math.max(4, statements.length * 2)
          : 1,
  );
  const span = weights.reduce((sum, n) => sum + n, 0);
  let offset = 0;
  for (; index < statements.length; index++) {
    await run(
      statements[index],
      undefined,
      offset / span,
      (offset + weights[index]) / span,
      false,
      index === statements.length - 1,
    );
    offset += weights[index];
  }
}
function send(type, payload = {}) {
  self.postMessage({ id, type, ...payload });
}
function flush() {
  clearTimeout(flushTimer);
  if (pending) send("output", { text: pending });
  pending = "";
}
function write(text) {
  if (length >= 30000) return;
  pending += text.slice(0, 30000 - length);
  length += text.length;
  if (length >= 30000) pending += "\n… Output limited to 30,000 characters.\n";
  if (length <= 900) flush();
  else if (!flushTimer)
    flushTimer = setTimeout(() => {
      flushTimer = null;
      flush();
    }, 35);
}
async function python(code) {
  const indexURL = new URL("./runtimes/pyodide/", location.href).href;
  if (!engine) {
    send("status", { text: "Starting Python…" });
    const { loadPyodide } = await import(indexURL + "pyodide.mjs");
    engine = await loadPyodide({ indexURL, stdin: () => undefined });
    helpers = engine
      .runPython(
        String.raw`
def make_helpers():
    import io, sys, json, math, numbers
    def collect(scope):
        result = {}
        for k, v in list(scope.items()):
            if not k.isidentifier() or k.startswith('_') or len(k) > 60:
                continue
            if type(v).__module__.startswith('numpy') and hasattr(v, 'ndim') and not isinstance(v, numbers.Number):
                if getattr(v, 'ndim', 2) > 1 or getattr(v, 'size', 0) > 5000:
                    continue
                v = v.tolist()
            vals = list(v) if isinstance(v, (tuple, list, set, range)) and 0 < len(v) <= 5000 else [v]
            if all(isinstance(x, numbers.Real) and math.isfinite(x) for x in vals):
                result[k] = [float(x) for x in vals]
            elif all(isinstance(x, str) for x in vals):
                result[k] = [x[:80] for x in vals]
            if len(result) >= 64: break
        return json.dumps(result)
    def figures():
        plt = sys.modules.get('matplotlib.pyplot')
        if plt is None: return []
        pictures = []
        try:
            for i in plt.get_fignums()[:6]:
                data = io.BytesIO()
                plt.figure(i).savefig(data, format="png", bbox_inches="tight", dpi=110)
                pictures.append(data.getvalue())
        finally:
            plt.close('all')
        return pictures
    def statements(source):
        import ast
        tree = ast.parse(source, filename="lecture.py")
        compile(tree, "lecture.py", "exec")
        def text(node):
            return ast.get_source_segment(source, node)
        def parse(node, inside=False):
            if isinstance(node, (ast.For, ast.While)) or (
                isinstance(node, ast.If) and (inside or any(isinstance(n, (ast.For,ast.While)) for n in ast.walk(node)))
            ):
                expr = node.iter if isinstance(node, ast.For) else node.test
                target = text(node.target) if isinstance(node, ast.For) else ""
                kind = type(node).__name__.lower()
                header = kind + " " + (target + " in " if target else "") + text(expr) + ":"
                return [node.lineno, expr.end_lineno, header, kind, ast.unparse(expr), target,
                    [parse(n, True) for n in node.body], [parse(n, True) for n in node.orelse]]
            decorators = getattr(node, "decorator_list", [])
            if decorators:
                node.lineno = decorators[0].lineno
                node.col_offset = 0
            part = [node.lineno,node.end_lineno,text(node)]
            if isinstance(node,(ast.Continue,ast.Break)):
                part.append(type(node).__name__.lower())
            if isinstance(node,(ast.Expr,ast.Assign,ast.AnnAssign)):
                expr = node.value
                while isinstance(expr, ast.Call) and len(expr.args)==1:
                    expr = expr.args[0]
                if isinstance(expr,(ast.ListComp,ast.GeneratorExp)):
                    part.append("elements")
            return part
        return json.dumps([parse(node) for node in tree.body])
    def iterate(expr,target,scope):
        items = eval(expr,scope)
        it = iter(items)
        yield len(items) if type(items) in (list,tuple,range,str,dict,set) else -1
        for item in it:
            if target.isidentifier():
                scope[target] = item
            else:
                key = "__statbook_item"
                while key in scope or key in target:
                    key += "_"
                scope[key] = item
                try:
                    exec(target+" = "+key,scope)
                finally:
                    scope.pop(key,None)
            yield True
    def condition(expr,scope):
        return bool(eval(expr,scope))
    return (collect,figures,statements,iterate,condition)
make_helpers()
`,
      )
      .toJs();
  }
  const imports = ["scipy", "numpy", "matplotlib"].filter(
    (pkg) =>
      new RegExp("\\b(?:import|from)\\s+" + pkg + "\\b").test(code) &&
      !engine.loadedPackages[pkg],
  );
  if (imports.length) {
    send("status", { text: "Loading " + imports.join(", ") + "…" });
    await engine.loadPackage(imports, { messageCallback: () => {} });
    if (imports.includes("matplotlib"))
      engine.runPython('import matplotlib; matplotlib.use("Agg")');
  }
  const scope = engine.runPython('dict(__name__="__main__")');
  engine.setStdout({ batched: (line) => write(line + "\n") });
  engine.setStderr({ batched: (line) => write(line + "\n") });
  let result;
  try {
    send("status", { text: "Running Python…" });
    const chunks = stepping ? JSON.parse(helpers[2](code)) : [[1, 1, code]];
    await execute(
      chunks,
      async (source, start, last) => {
        result = await engine.runPythonAsync("\n".repeat(start - 1) + source, {
          globals: scope,
          filename: "lecture.py",
        });
        if (last && result !== undefined && result !== null)
          write(String(result) + "\n");
        result?.destroy?.();
        result = undefined;
      },
      () => JSON.parse(helpers[0](scope)),
      {
        calls(source, start, display) {
          return this.elements(source, start, display, false, false, true);
        },
        operations(source, start, display) {
          return this.elements(source, start, display, false, true);
        },
        async elements(
          source,
          start,
          display,
          _auto,
          operation = false,
          call = false,
        ) {
          const slot = call ? 7 : operation ? 6 : 5;
          if (!helpers[slot])
            helpers[slot] = engine.runPython(
              await stepHelper(
                call
                  ? "function-python.py"
                  : operation
                    ? "operation-python.py"
                    : "element-python.py",
              ),
            );
          const cursor = helpers[slot](
            source,
            scope,
            start,
            display,
            ...(call ? [code] : []),
          );
          if (!cursor) return;
          return {
            next(finish) {
              const item = cursor(finish);
              return item && JSON.parse(item);
            },
            close: () => cursor.destroy(),
          };
        },
        test: (expr) => helpers[4](expr, scope),
        open(expr, target) {
          const it = helpers[3](expr, target, scope);
          try {
            return {
              total: it.next().value,
              next: () => !it.next().done,
              close: () => it.destroy(),
            };
          } catch (error) {
            it.destroy();
            throw error;
          }
        },
      },
    );
    const values = JSON.parse(helpers[0](scope));
    const pictures = helpers[1]();
    try {
      return {
        values,
        plots: pictures
          .toJs()
          .map((bytes) => new Blob([bytes], { type: "image/png" })),
      };
    } finally {
      pictures.destroy();
    }
  } finally {
    result?.destroy?.();
    scope.destroy();
    if (engine.loadedPackages.matplotlib)
      engine.runPython(
        'import sys\nif "matplotlib.pyplot" in sys.modules: sys.modules["matplotlib.pyplot"].close("all")',
      );
  }
}

// Stream the R console and retain just the latest frame of each graphics page.
const frames = new Map();
async function readConsole(runtime) {
  for await (const { type, data } of runtime.stream()) {
    if (type === "stdout" || type === "stderr") write(data + "\n");
    if (type === "canvas" && data.event === "canvasImage") {
      frames.get(data.id)?.close();
      frames.set(data.id, data.image);
    }
  }
}
async function r(code) {
  if (!engine) {
    send("status", { text: "Starting R…" });
    const baseUrl = new URL("./runtimes/webr/", location.href).href;
    const { WebR, ChannelType } = await import(baseUrl + "webr.js");
    engine = new WebR({ baseUrl, channelType: ChannelType.PostMessage });
    await engine.init();
    await engine.evalRVoid(
      "options(device=function(...) webr::canvas(width=672, height=420, bg='white'))",
    );
    await engine.flush();
    void readConsole(engine);
  }
  const shelf = await new engine.Shelter();
  try {
    send("status", { text: "Running R…" });
    const env = await shelf.evalR("new.env(parent=globalenv())");

    let chunks = [[1, 1, code]];
    if (stepping) {
      const parts = await shelf.evalR(
        String.raw`
        local({
          exprs <- parse(text=sourceText, keep.source=TRUE)
          data <- utils::getParseData(exprs)
          # Track possible vector inputs so scalar code and constructors keep
          # their ordinary line controls. The evaluator checks the real values.
          vectors <- character()
          op <- function(x) if (is.call(x) && is.symbol(x[[1]])) as.character(x[[1]]) else ""
          constructors <- c("c","seq","seq_len","seq_along","rep",":","numeric","integer",
                            "logical","matrix","data.frame","expand.grid","list","sample","rnorm","runif")
          reductions <- c("sum","mean","sd","var","min","max","median","any","all","prod")
          isVector <- function(x) {
            if (is.symbol(x)) return(as.character(x) %in% vectors)
            if (!is.call(x)) return(FALSE)
            fn <- op(x)
            if (fn %in% constructors) return(TRUE)
            if (fn %in% c(reductions,"length","[[","function")) return(FALSE)
            if (fn=="[") return(length(x)==3L && isVector(x[[3L]]))
            any(vapply(as.list(x)[-1L],isVector,logical(1)))
          }
          mark <- function(plain) {
            if(!traceElements) return(plain)
            stmt <- parse(text=plain[[3L]],keep.source=FALSE)[[1L]]
            assign <- op(stmt) %in% c("=","<-")
            value <- if(assign) stmt[[3L]] else stmt
            if(op(value)=="print" && length(value)==2L) value <- value[[2L]]
            full <- isVector(value)
            maps <- if(op(value) %in% reductions && length(value)==2L) isVector(value[[2L]]) else full
            if(assign && is.symbol(stmt[[2L]])){
              name <- as.character(stmt[[2L]])
              vectors <<- if(full) union(vectors,name) else setdiff(vectors,name)
            }
            if (maps && is.call(value) && !op(value) %in% c(constructors,"print"))
              return(c(plain,list("elements")))
            plain
          }
          children <- function(row) data[data$parent==row$id & data$token!="COMMENT",,drop=FALSE]
          span <- function(row) utils::getParseText(data,row$id)
          parseBlock <- function(row) {
            sub <- children(row)
            if (sub$text[1]=="{") return(parseRows(sub))
            list(parseNode(row))
          }
          parseRows <- function(rows) {
            lapply(which(rows$token %in% c("expr","expr_or_assign_or_help")), function(i) parseNode(rows[i,]))
          }
          parseNode <- function(row) {
            sub <- children(row)
            kind <- tolower(sub$token[1])
            terms <- sub[sub$token=="expr",,drop=FALSE]
            plain <- list(row$line1,row$line2,span(row))
            if (kind %in% c("break","next")) return(c(plain,list(if(kind=="next") "continue" else "break")))
            if (kind=="for") {
              cond <- sub[sub$token=="forcond",]
              fields <- children(cond)
              target <- as.character(parse(text=fields$text[fields$token=="SYMBOL"][1])[[1]])
              return(list(row$line1,cond$line2,paste("for",span(cond)),kind,
                span(fields[fields$token=="expr",]),target,parseBlock(terms[1,]),list()))
            }
            if(kind=="repeat") return(list(row$line1,row$line1,"repeat",kind,"","",parseBlock(terms[1,]),list()))
            if(kind %in% c("while","if")) {
              expr <- span(terms[1,])
              return(list(row$line1,sub$line2[sub$text==")"][1],paste0(kind," (",expr,")"),
                kind,expr,"",parseBlock(terms[2,]),if(nrow(terms)>2) parseBlock(terms[3,]) else list()))
            }
            mark(plain)
          }
          if (any(data$token %in% c("FOR","WHILE","REPEAT"))) {
            parseRows(data[data$parent==0,])
          } else {
            lapply(attr(exprs,"srcref"),function(ref) {
              mark(list(as.integer(ref)[1],as.integer(ref)[3],paste(as.character(ref),collapse="\n")))
            })
          }
        })
      `,
        { env: { sourceText: code, traceElements: elementSupport } },
      );
      const unpack = (node) =>
        node.type === "list" ? node.values.map(unpack) : node.values[0];
      chunks = unpack(await parts.toJs());
    }
    async function evaluate(source, _start, _last, auto = true, context = env) {
      const { output, result } = await shelf.captureR(source, {
        env: context,
        withAutoprint: auto,
        captureStreams: stepping,
        captureGraphics: false,
        throwJsException: false,
      });
      for (const entry of output) {
        if (entry.type === "stdout" || entry.type === "stderr")
          write(entry.data + "\n");
        else if (["message", "warning", "error"].includes(entry.type)) {
          const message = await engine.evalRString("conditionMessage(cnd)", {
            env: { cnd: entry.data },
          });
          if (entry.type === "error") throw Error(message);
          write(message + "\n");
        }
      }
      return result;
    }
    async function collect() {
      const snapshot = await shelf.evalR(
        String.raw`
    local({
      e <- parent.env(environment())
      vars <- head(ls(e),64)
      data <- lapply(vars,function(name){
        v <- get(name,envir=e)
        if (!is.atomic(v) || length(v)>5000 || !length(v) || !is.null(dim(v))) return(NULL)
        if (is.factor(v)) v <- as.character(v)
        if (is.logical(v)) v <- as.numeric(v)
        if (is.numeric(v) && all(is.finite(v))) return(as.numeric(v))
        if (is.character(v) && !anyNA(v)) return(substr(v,1,80))
        NULL
      })
      names(data) <- vars
      Filter(Negate(is.null),data)
    })
  `,
        { env },
      );
      const data = await snapshot.toJs();
      await shelf.destroy(snapshot);
      return Object.fromEntries(
        (data.names ?? []).map((k, i) => [k, data.values[i].values]),
      );
    }
    await execute(chunks, evaluate, collect, {
      calls(source, start, display, auto) {
        return this.elements(source, start, display, auto, false, true);
      },
      operations(source, start, display, auto) {
        return this.elements(source, start, display, auto, true);
      },
      async elements(
        source,
        start,
        display,
        auto,
        operation = false,
        call = false,
      ) {
        const factory = await stepHelper(
          call ? "function-r.R" : operation ? "operation-r.R" : "element-r.R",
        );
        const cursor = await evaluate(
          "(" +
            factory +
            "\n)(sourceText,dest,auto" +
            (call ? ",program)" : ")"),
          0,
          false,
          false,
          {
            sourceText: source,
            dest: env,
            auto,
            ...(call ? { program: code } : {}),
          },
        );
        if ((await cursor.type()) === "null") {
          await shelf.destroy(cursor);
          return;
        }
        return {
          async next(finish) {
            const obj = await evaluate("fn(done)", 0, false, false, {
              fn: cursor,
              done: finish,
            });
            const data = await obj.toJs();
            await shelf.destroy(obj);
            const fields = Object.fromEntries(
              data.names.map((name, i) => [name, data.values[i]]),
            );
            if (fields.complete) return;
            const result = {};
            for (const [key, v] of Object.entries(fields)) {
              result[key] =
                key === "args"
                  ? v.values.map((entry) => entry.values)
                  : ["inputs", "arguments", "locals"].includes(key)
                    ? Object.fromEntries(
                        (v.names ?? []).map((key, i) => [
                          key,
                          v.values[i].values,
                        ]),
                      )
                    : key === "value" || key === "labels" || key === "stack"
                      ? v.values
                      : v.values[0];
            }
            return result;
          },
          close: () => shelf.destroy(cursor),
        };
      },
      async test(expr) {
        const test = await evaluate(
          "if (" + expr + ") TRUE else FALSE",
          0,
          false,
          false,
        );
        return (await test.toJs()).values[0];
      },
      async open(expr, name) {
        const raw = await evaluate(expr, 0, false, false);
        const items = await shelf.evalR(
          "if (is.factor(x)) as.character(x) else x",
          { env: { x: raw } },
        );
        const total = await engine.evalRNumber("length(x)", {
          env: { x: items },
        });
        let index = 0;
        return {
          total,
          async next() {
            if (!total)
              await engine.evalRVoid("assign(name,NULL,envir=dest)", {
                env: { name, dest: env },
              });
            if (index >= total) return false;
            await engine.evalRVoid("assign(name,items[[index]],envir=dest)", {
              env: { items, index: ++index, name, dest: env },
            });
            return true;
          },
        };
      },
    });
    const values = await collect();
    const plots = [];
    const images = [...frames.values()];
    frames.clear();
    for (const image of images) {
      if (plots.length < 6) {
        const canvas = new OffscreenCanvas(image.width, image.height);
        canvas.getContext("2d").drawImage(image, 0, 0);
        plots.push(await canvas.convertToBlob());
      }
      image.close();
    }
    return { values, plots };
  } finally {
    await engine.evalRVoid("graphics.off()");
    for (const image of frames.values()) image.close();
    frames.clear();
    await shelf.purge();
  }
}
self.onmessage = async ({ data }) => {
  if (data.type === "next") {
    if (data.id === id && resume) {
      if (data.elements !== undefined) elementMode = !!data.elements;
      if (data.operations !== undefined) operationMode = !!data.operations;
      if (data.functions !== undefined) functionMode = !!data.functions;
      const advance = resume;
      resume = undefined;
      advance();
    }
    return;
  }
  lastLine = undefined;
  stepping = !!data.step;
  elementSupport = stepping && data.elements !== undefined;
  elementMode = !!data.elements;
  operationMode = stepping && !!data.operations;
  functionMode = stepping && !!data.functions;
  id = data.id;
  pending = "";
  length = 0;
  flushTimer = null;
  try {
    const result = await (data.lang === "python" ? python : r)(data.code);
    flush();
    send("done", { ...result, line: lastLine });
  } catch (e) {
    flush();
    send("error", { text: String(e?.message || e).slice(-4500) });
  }
};
