# Each continuation runs up to one teaching pause. The caller's continuation
# stays suspended while its callee owns the screen. No line is replayed.
function(sourceText, dest, auto, program) {
  op <- function(x) if (is.call(x) && is.symbol(x[[1]])) as.character(x[[1]]) else ""
  statement <- parse(text=sourceText, keep.source=FALSE)[[1]]
  if (!is.call(statement) || op(statement) == "function" ||
      (op(statement) %in% c("=", "<-") && op(statement[[3]]) == "function")) return(NULL)
  script <- parse(text=program, keep.source=TRUE)
  table <- utils::getParseData(script)
  children <- function(id) table[table$parent == id &
    table$token %in% c("expr", "expr_or_assign_or_help"), , drop=FALSE]
  roots <- children(0L)
  defs <- list()
  for (i in seq_along(script)) {
    def <- script[[i]]
    if (!op(def) %in% c("<-", "=") || !is.symbol(def[[2]]) || op(def[[3]]) != "function") next
    key <- as.character(def[[2]])
    fn <- get0(key, dest, inherits=FALSE)
    if (!is.function(fn) || !identical(deparse(body(fn)), deparse(def[[3]][[3]]))) next
    # Dynamic frame inspection, dots and non-local exits require a native call.
    if ("..." %in% names(formals(fn)) ||
        any(all.names(body(fn)) %in% c("on.exit","Recall","missing","substitute","parent.frame",
                                        "match.call","sys.call","sys.function","UseMethod"))) next
    row <- tail(children(roots$id[i]), 1L)
    defs[[key]] <- list(fn=fn, row=row, body=tail(children(row$id), 1L))
  }
  containsCall <- function(x) any(all.names(x) %in% names(defs))
  if (!length(defs) || !containsCall(statement)) return(NULL)

  show <- function(x) {
    if (is.null(x)) return("NULL")
    if (!is.atomic(x) || length(x)>5000L || !is.null(dim(x)))
      return(paste0("<", typeof(x), ">"))
    if (is.numeric(x) && !is.factor(x) && all(is.finite(x))) return(as.numeric(x))
    out <- as.character(x)
    out[is.na(out)] <- "NA"
    substr(out, 1L, 80L)
  }
  text <- function(row) utils::getParseText(table, row$id)
  serial <- 0L
  pending <- packet <- active <- location <- NULL
  # Save a delayed expression in an isolated environment. Looking at the
  # arguments panel must never force a draw, print or unused stop() call.
  bind <- function(frame, key, expr, from) {
    force(frame); force(key); force(expr); force(from)
    frame$lazy[[key]] <- list(expr=expr, from=from)
    delayedAssign(key, {
      value <- eval(expr, from)
      frame$lazy[[key]] <- NULL
      value
    }, assign.env=frame$env)
  }
  preview <- function(frame, key) {
    item <- frame$lazy[[key]]
    if (is.null(item)) return(show(get(key, frame$env, inherits=FALSE)))
    x <- item$expr
    if (is.symbol(x) && !identical(x, quote(expr=))) {
      arg <- as.character(x)
      parent <- frame$caller
      if (!is.null(parent) && identical(item$from, parent$env) && arg %in% ls(parent$env, all.names=TRUE))
        return(preview(parent, arg))
      if (identical(item$from, dest) && exists(arg, dest, inherits=FALSE) && !bindingIsActive(arg,dest))
        return(show(get(arg,dest)))
    }
    if (is.atomic(x)) return(show(x))
    if (op(x) %in% c("-", "+") && length(x)==2L && is.numeric(x[[2]]))
      return(show(eval(x, baseenv())))
    if (op(x) == "c" && all(vapply(as.list(x)[-1], is.atomic, logical(1))))
      return(show(eval(x, baseenv())))
    paste0("pending ", substr(deparse1(x), 1L, 50L))
  }
  emit <- function(f, phase, row, then, value=NULL, error=NULL) {
    pending <<- then
    args <- intersect(f$params, ls(f$env, all.names=TRUE))
    locals <- head(setdiff(ls(f$env, all.names=TRUE), args), 64L)
    read <- function(keys) setNames(lapply(keys, function(k) preview(f,k)), keys)
    header <- phase == "enter" || opFromRow(row) %in% c("for","while","repeat")
    packet <<- list(phase=phase, name=f$name, serial=f$serial, stack=f$stack,
                    line=row$line1, end=if(header) row$line1 else row$line2,
                    source=if(header) strsplit(text(row),"\n",fixed=TRUE)[[1]][1] else text(row),
                    arguments=read(args), locals=read(locals))
    if (phase %in% c("return","condition")) packet$value <<- show(value)
    if (!is.null(error)) packet$error <<- error
  }
  opFromRow <- function(row) tolower(table$token[which(table$parent == row$id)[1]])
  invoke <- function(call, env, caller, done) {
    force(done); force(caller)
    key <- op(call)
    def <- defs[[key]]
    actual <- as.list(match.call(def$fn, call))[-1L]
    defaults <- formals(def$fn)
    # A missing formal must shadow any global of the same name. Let the
    # real closure decide whether that argument is needed.
    if (any(vapply(setdiff(names(defaults),names(actual)),
                   function(k) identical(defaults[[k]], quote(expr=)),logical(1)))) {
      ans <- withVisible(eval(call, env))
      return(done(ans$value, ans$visible))
    }
    paused <- active
    pausedRow <- location
    f <- new.env(parent=emptyenv())
    f$env <- new.env(parent=environment(def$fn))
    f$caller <- caller
    f$name <- key
    f$stack <- c(paused$stack, key)
    serial <<- serial + 1L
    f$serial <- serial
    f$params <- names(defaults)
    f$lazy <- list()
    for (k in f$params) {
      if (k %in% names(actual)) bind(f, k, actual[[k]], env)
      else if (!identical(defaults[[k]], quote(expr=))) bind(f, k, defaults[[k]], f$env)
    }
    f$exit <- function(x, row, visible=TRUE) {
      force(x); force(visible)
      emit(f, "return", row, function() {
        active <<- paused
        location <<- pausedRow
        done(x, visible)
      }, x)
    }
    active <<- f
    location <<- def$row
    emit(f, "enter", def$row, function()
      walk(body(def$fn), def$body, f, f$exit))
  }

  # Rebuild strict expression parents from already evaluated children. R
  # itself performs the arithmetic, indexing, coercions and vector recycling.
  strict <- c("(","+","-","*","/","^","%%","%/%","<",">","<=",">=","==","!=",
              "!","&","|","sum","mean","sqrt","abs","length","c","min","max",
              "round","exp","log","print","cat","prod","sd","var")
  literal <- function(value) as.call(list(quote(quote), value))
  compute <- function(expr, env, frame, done) {
    force(expr); force(env); force(frame); force(done)
    label <- op(expr)
    if (!is.null(frame) && is.symbol(expr)) {
      key <- as.character(expr)
      item <- frame$lazy[[key]]
      if (!is.null(item) && containsCall(item$expr) && !identical(item$from,env)) {
        return(compute(item$expr, item$from, frame$caller, function(v,visible) {
          assign(key, v, env)
          frame$lazy[[key]] <- NULL
          done(v,visible)
        }))
      }
    }
    if (label %in% names(defs) && identical(get0(label,env,mode="function"), defs[[label]]$fn))
      return(invoke(expr, env, frame, done))
    if (label %in% c("<-","=") && is.symbol(expr[[2]])) {
      key <- as.character(expr[[2]])
      return(compute(expr[[3]], env, frame, function(v, visible) {
        assign(key, v, env)
        if (!is.null(frame)) frame$lazy[[key]] <- NULL
        done(v,FALSE)
      }))
    }
    lazyCalls <- !is.null(frame) && any(vapply(intersect(all.vars(expr), names(frame$lazy)),
      function(k) containsCall(frame$lazy[[k]]$expr), logical(1)))
    if (label %in% strict && (containsCall(expr) || lazyCalls)) {
      reduce <- function(i, call) {
        force(i); force(call)
        if (i>length(call)) {
          ans <- withVisible(eval(call,env))
          return(done(ans$value,ans$visible))
        }
        compute(call[[i]],env,frame,function(v,visible) {
          call[[i]] <- literal(v)
          reduce(i+1L,call)
        })
      }
      return(reduce(2L,expr))
    }
    ans <- withVisible(eval(expr,env))
    done(ans$value,ans$visible)
  }

  walk <- function(expr, row, f, done, again=NULL, leave=NULL) {
    force(expr); force(row); force(done); force(again); force(leave)
    active <<- f
    location <<- row
    label <- op(expr)
    parts <- children(row$id)
    if (label == "{") {
      step <- function(i) {
        force(i)
        if (i>length(expr)) return(done(NULL,row,FALSE))
        walk(expr[[i]],parts[i-1L,],f,
             if (i==length(expr)) done else function(...) step(i+1L),again,leave)
      }
      return(step(2L))
    }
    if (label == "return") {
      if (length(expr)==1L) return(f$exit(NULL,row))
      return(compute(expr[[2]],f$env,f,function(v,visible) f$exit(v,row,visible)))
    }
    if (label == "if") {
      return(compute(expr[[2]],f$env,f,function(v,visible) {
        chosen <- if (v) 3L else 4L
        emit(f,"condition",parts[1L,],function() {
          if (chosen>length(expr)) return(done(NULL,row,FALSE))
          walk(expr[[chosen]],parts[chosen-1L,],f,done,again,leave)
        },as.logical(v))
      }))
    }
    if (label %in% c("for","while","repeat")) {
      if (label=="for") {
        items <- eval(expr[[3]],f$env)
        if (is.factor(items)) items <- as.character(items)
        i <- 0L
      }
      finish <- function() done(NULL,row,FALSE)
      iterate <- function(...) {
        active <<- f
        location <<- row
        if (label=="for") {
          i <<- i+1L
          if (i>length(items)) return(finish())
          key <- as.character(expr[[2]])
          f$lazy[[key]] <- NULL
          assign(key, items[[i]], f$env)
        }
        if (label=="while" && !eval(expr[[2]],f$env)) return(finish())
        emit(f,"line",row,function()
          walk(expr[[length(expr)]],tail(parts,1L),f,iterate,iterate,finish))
      }
      return(iterate())
    }
    if (label %in% c("next","break"))
      return(emit(f,"line",row,if(label=="next") again else leave))
    compute(expr,f$env,f,function(v,visible) {
      force(v); force(visible)
      if (identical(done,f$exit) && !label %in% c("<-","=")) return(done(v,row,visible))
      emit(f,"line",row,function() done(v,row,visible))
    })
  }
  pending <- function() compute(statement,dest,NULL,function(v,visible) {
    if (auto && visible) print(v)
  })
  function(finish) {
    repeat {
      if (is.null(pending)) return(list(complete=TRUE))
      action <- pending
      pending <<- packet <<- NULL
      tryCatch(action(),error=function(e) {
        if (is.null(active)) stop(e)
        emit(active,"error",location,NULL,error=conditionMessage(e))
      })
      if (!is.null(packet) && (!finish || !is.null(packet$error))) return(packet)
    }
  }
}
