"""Suspend actual Python calls at their source lines, without replaying a prefix."""
def open_functions(source, scope, start, display, program):
    import ast
    import inspect
    import json
    import math
    import numbers
    import sys
    import traceback

    stmt = ast.parse(source).body[0]
    if not isinstance(stmt, (ast.Expr, ast.Assign, ast.AugAssign, ast.AnnAssign)):
        return
    ast.increment_lineno(stmt, start - 1)
    definitions = {}
    for fn in ast.parse(program).body:
        if not isinstance(fn, ast.FunctionDef) or fn.decorator_list:
            continue
        real = scope.get(fn.name)
        if not inspect.isfunction(real) or real.__code__.co_firstlineno != fn.lineno:
            continue
        if any(isinstance(n, (ast.Yield, ast.YieldFrom, ast.AsyncFunctionDef, ast.ClassDef))
               for n in ast.walk(fn)):
            continue
        definitions[fn.name] = fn
    if not definitions:
        return
    prefix = "__sb_call_"
    while prefix in program or any(str(k).startswith(prefix) for k in scope):
        prefix += "_"

    def name(s):
        return ast.Name(prefix + s, ast.Load())

    # Keep Python's argument binding, evaluation order, and short circuiting.
    # A shadowed name resolves to its actual callable, never to the wrong copy.
    copies = {}
    failed = {}
    def invoke(fn, /, *args, **kwargs):
        traced = copies.get(id(fn))
        if traced:
            depth = len(stack)
            try:
                return (yield from traced(*args, **kwargs))
            except Exception as exc:
                if len(stack) > depth:
                    failed.setdefault(id(exc), stack.copy())
                    del stack[depth:]
                raise
        return fn(*args, **kwargs)

    class Calls(ast.NodeTransformer):
        count = 0
        def visit_Call(self, node):
            self.generic_visit(node)
            if isinstance(node.func, ast.Name) and node.func.id in definitions:
                self.count += 1
                node.args.insert(0, node.func)
                node.func = name("invoke")
                return ast.copy_location(ast.YieldFrom(node), node)
            return node
        # Yield is illegal in a comprehension or a nested non-generator scope.
        def skip(self, node):
            return node
        visit_ListComp = visit_DictComp = visit_SetComp = visit_GeneratorExp = skip
        visit_Lambda = visit_FunctionDef = visit_ClassDef = skip

    transform = Calls()
    transform.visit(stmt)
    if not transform.count:
        return

    def show(v):
        if type(v).__module__.startswith("numpy") and getattr(v, "ndim", 2) == 1 and v.size <= 5000:
            v = v.tolist()
        if type(v) in (tuple, list, range) and len(v) <= 5000:
            values = v
        else:
            values = [v]
        def scalar(x):
            if isinstance(x, numbers.Real) and type(x) is not bool:
                try:
                    if math.isfinite(x):
                        return float(x)
                except OverflowError:
                    pass
            if x is None or isinstance(x, (str, bool, numbers.Real)):
                return str(x)[:80]
            return "<" + type(x).__name__ + ">"
        return [scalar(x) for x in values]

    stack, serial = [], 0
    missing = object()
    def event(phase, function, line, end, source, value=missing):
        nonlocal serial
        local = sys._getframe(1).f_locals
        if phase == "enter":
            serial += 1
            stack.append((serial, function, [k for k in local if not k.startswith(prefix)]))
        key, _, params = stack[-1]
        args = {k: show(local[k]) for k in params if k in local}
        variables = {k: show(v) for k, v in list(local.items())[:64]
                     if not k.startswith(prefix) and k not in params}
        data = dict(phase=phase, name=function, serial=key, stack=[s[1] for s in stack],
                    line=line, end=end, source=source, arguments=args, locals=variables)
        if value is not missing:
            data["value"] = show(value)
        if phase == "return":
            stack.pop()
        return json.dumps(data)

    def instrument(fn):
        key = fn.name
        def emit(phase, node, expr=None, header=False, implicit=False):
            line = node.end_lineno if implicit else node.lineno
            end = line if header else node.end_lineno
            text = "" if implicit else ast.get_source_segment(program, node) or ""
            if header:
                text = text.split("\n")[0]
            args = [ast.Constant(v) for v in (phase, key, line, end, text)]
            if expr is not None:
                args.append(expr)
            return ast.copy_location(ast.Expr(ast.Yield(ast.Call(name("event"), args, []))), node)

        def save(node, value):
            return ast.copy_location(ast.Assign([ast.Name(prefix + "value", ast.Store())], value), node)

        def block(nodes):
            result = []
            for n in nodes:
                if isinstance(n, ast.Return):
                    result.extend([save(n, transform.visit(n.value) if n.value else ast.Constant(None)),
                                   emit("return", n, name("value")),
                                   ast.copy_location(ast.Return(name("value")), n)])
                elif isinstance(n, (ast.If, ast.While)):
                    # Capture a single bool, even when __bool__ has side effects.
                    test = ast.NamedExpr(ast.Name(prefix + "value", ast.Store()),
                                         ast.Call(name("bool"), [transform.visit(n.test)], []))
                    condition = emit("condition", n.test, name("value"))
                    n.test = ast.Subscript(ast.Tuple([test, condition.value, name("value")], ast.Load()),
                                           ast.Constant(2), ast.Load())
                    n.body = block(n.body)
                    n.orelse = block(n.orelse)
                    result.append(n)
                elif isinstance(n, ast.For):
                    n.iter = transform.visit(n.iter)
                    n.body = [emit("line", n, header=True)] + block(n.body)
                    n.orelse = block(n.orelse)
                    result.append(n)
                elif isinstance(n, (ast.Break, ast.Continue, ast.Raise)):
                    result.extend([emit("line", n), n])
                elif isinstance(n, (ast.With, ast.Try)):
                    n.body = block(n.body)
                    if isinstance(n, ast.Try):
                        n.orelse, n.finalbody = block(n.orelse), block(n.finalbody)
                        for h in n.handlers:
                            h.body = block(h.body)
                    result.append(n)
                else:
                    result.extend([transform.visit(n), emit("line", n)])
            return result

        fn.body = [emit("enter", fn, header=True)] + block(fn.body) + [
            emit("return", fn, ast.Constant(None), implicit=True)]
        fn.name = prefix + "fn_" + key
        # Reuse the live defaults. Defining a trace copy must not rerun them.
        fn.args.defaults = []
        fn.args.kw_defaults = [None for _ in fn.args.kwonlyargs]
        for arg in ast.walk(fn.args):
            if isinstance(arg, ast.arg):
                arg.annotation = None
        fn.returns = None
        return fn

    # Private helpers and temporary variables live in a closure. Only targets
    # from the student's outer statement are written to the real workspace.
    module = ast.parse("def build():\n    def run():\n        pass\n")
    build = module.body[0]
    run = build.body[0]
    run.name = prefix + "run"
    build.args.args = [ast.arg(prefix + arg) for arg in ("event", "invoke", "bool")]
    targets = set()
    if isinstance(stmt, (ast.Assign, ast.AugAssign, ast.AnnAssign)):
        for lhs in stmt.targets if isinstance(stmt, ast.Assign) else [stmt.target]:
            targets.update(n.id for n in ast.walk(lhs) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store))
    if isinstance(stmt, ast.AnnAssign):
        stmt = ast.Assign([stmt.target], stmt.value)
    run.body = ([ast.Global(sorted(targets))] if targets else []) + [
        ast.Return(stmt.value) if isinstance(stmt, ast.Expr) else stmt]
    functions = [instrument(fn) for fn in definitions.values()]
    build.body = functions + [run, ast.Return(ast.Tuple(
        [ast.Name(fn.name, ast.Load()) for fn in functions + [run]], ast.Load()))]
    namespace = {}
    exec(compile(ast.fix_missing_locations(module), "lecture.py", "exec"), scope, namespace)
    *traced, run = namespace["build"](event, invoke, bool)
    for key, fn in zip(definitions, traced):
        real = scope[key]
        fn.__defaults__, fn.__kwdefaults__ = real.__defaults__, real.__kwdefaults__
        copies[id(real)] = fn
    stream = run()

    def advance(finish):
        try:
            while True:
                item = next(stream)
                if not finish:
                    return item
        except StopIteration as done:
            if display and done.value is not None:
                print(done.value)
        except Exception as exc:
            path = failed.get(id(exc), stack)
            if not path:
                raise
            line = next((f.lineno for f in reversed(traceback.extract_tb(exc.__traceback__))
                         if f.filename == "lecture.py"), start)
            return json.dumps(dict(phase="error", name=path[-1][1], serial=path[-1][0],
                                   stack=[s[1] for s in path], line=line, end=line,
                                   arguments={}, locals={}, source=program.splitlines()[line-1],
                                   error=type(exc).__name__ + ": " + str(exc)))
    return advance

open_functions
