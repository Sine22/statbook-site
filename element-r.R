# Build a scalar evaluator for ordinary atomic vectors. Expressions outside
# this subset remain one native statement, including calls with side effects.
function(sourceText, dest, auto) {
  statement <- parse(text=sourceText, keep.source=FALSE)[[1L]]
  op <- function(x) if (is.call(x) && is.symbol(x[[1L]])) as.character(x[[1L]]) else ""
  label <- function(x) paste(deparse(x, width.cutoff=500L), collapse=" ")
  assignment <- op(statement) %in% c("<-","=")
  if (assignment && !is.symbol(statement[[2L]])) return(NULL)
  target <- if (assignment) as.character(statement[[2L]]) else "result"
  expr <- if (assignment) statement[[3L]] else statement
  printing <- op(expr)=="print" && length(expr)==2L
  if (printing) expr <- expr[[2L]]
  reduction <- ""
  reducers <- c("sum","prod","mean","min","max","sd","var","median","any","all")
  cumulative <- c("cumsum","cumprod","cummin","cummax")
  if (op(expr) %in% c(reducers,cumulative) && length(expr)==2L) {
    reduction <- op(expr)
    expr <- expr[[2L]]
  }
  rows <- op(expr) %in% c("rowMeans","rowSums","colMeans","colSums") && length(expr)==2L
  mapping <- (op(expr)=="sapply" && length(expr)==3L ||
              op(expr)=="vapply" && length(expr)==4L) &&
    is.null(names(expr)) && is.symbol(expr[[2L]])
  functions <- c("+","-","*","/","^","%%","%/%","(","==","!=",">",">=","<","<=",
                 "&","|","!","abs","sqrt","exp","expm1","log","log1p","log2","log10",
                 "sin","cos","tan","asin","acos","atan","sign","floor","ceiling","trunc",
                 "round","signif","pmin","pmax","ifelse","choose","factorial","as.numeric",
                 "as.integer","is.na","is.finite","pnorm","dnorm","qnorm","dbinom","pbinom",
                 "dpois","ppois","dhyper","phyper","pt","qt","dt","toupper","tolower","nchar")
  leaves <- c("c",":","seq","seq_len","seq_along","rep","length","[","%in%",reducers,cumulative)
  supported <- function(x) {
    if (is.atomic(x) || is.symbol(x)) return(TRUE)
    fn <- op(x)
    if (!(fn %in% c(functions,leaves))) return(FALSE)
    original <- get0(fn, envir=baseenv(), mode="function")
    if (is.null(original)) original <- get0(fn, envir=asNamespace("stats"), mode="function")
    if (is.null(original) || !identical(get0(fn,envir=dest,mode="function"),original)) return(FALSE)
    all(vapply(as.list(x)[-1],supported,logical(1)))
  }
  if (!rows && !mapping && !supported(expr)) return(NULL)
  if (!rows && !mapping && !nzchar(reduction) && !op(expr) %in% c(functions,"[","%in%")) return(NULL)
  inputs <- list()
  clean <- function(x) {
    if (is.logical(x)) x <- as.numeric(x)
    if (is.numeric(x) && all(is.finite(x))) return(as.numeric(x))
    ifelse(is.na(x),"NA",substr(as.character(x),1L,80L))
  }
  # Each node has its own length. Recycling takes place at the relevant
  # operator, even when shorter nested vectors have different periods.
  plan <- function(x) {
    fn <- op(x)
    if (!fn %in% functions) {
      value <- eval(x,dest)
      if (!is.atomic(value) || is.object(value) || !is.null(dim(value)) ||
          !length(value) || is.complex(value)) return(NULL)
      key <- label(x)
      n <- length(value)
      return(list(n=n,names=names(value),at=function(i) {
        v <- value[[(i-1L) %% n+1L]]
        if (!is.atomic(x)) inputs[[key]] <<- clean(v)
        v
      }))
    }
    args <- lapply(as.list(x)[-1],plan)
    if (!length(args) || any(vapply(args,is.null,logical(1)))) return(NULL)
    lens <- vapply(args,function(a) a$n,integer(1))
    n <- max(lens)
    if (fn=="ifelse" && lens[1L]!=n) return(NULL)
    if (fn %in% c("log","round","signif") && length(args)>1L && lens[2L]!=1L) return(NULL)
    if (any(n %% lens != 0L) && fn %in% c("+","-","/","*","^","%%","%/%","<","<=",">",">=","==","!=","&","|"))
      warning("longer object length is not a multiple of shorter object length")
    fun <- get(fn,envir=dest,mode="function")
    list(n=n,names=args[[which.max(lens)]]$names,at=function(i) {
      j <- (i-1L) %% n+1L
      do.call(fun,lapply(args,function(a) a$at(j)))
    })
  }
  calculationText <- label(expr)
  if (mapping) {
    data <- eval(expr[[2L]],dest)
    if (!is.atomic(data) || is.object(data) || !is.null(dim(data))) return(NULL)
    typed <- op(expr)=="vapply"
    if (typed) {
      template <- eval(expr[[4L]],dest)
      if (!is.atomic(template) || length(template)!=1L) return(NULL)
    }
    fun <- match.fun(eval(expr[[3L]],dest))
    argument <- label(expr[[2L]])
    if (op(expr[[3L]])=="function"){
      argument <- names(formals(fun))[1L]
      calculationText <- label(body(fun))
    }
    p <- list(n=length(data),names=if(is.null(names(data)) && is.character(data)) data else names(data),
              at=function(i){
                inputs[[argument]] <<- clean(data[[i]])
                if (typed) return(vapply(data[i],fun,template,USE.NAMES=FALSE)[[1L]])
                fun(data[[i]])
              })
  } else if (rows) {
    if (!is.symbol(expr[[2L]])) return(NULL)
    data <- eval(expr[[2L]],dest)
    if (!is.matrix(data) && !is.data.frame(data)) return(NULL)
    horizontal <- startsWith(op(expr),"row")
    mapper <- get(op(expr),mode="function")
    p <- list(n=if (horizontal) nrow(data) else ncol(data),
              names=if (horizontal) rownames(data) else colnames(data),
              at=function(i) {
                part <- if (horizontal) data[i,,drop=FALSE] else data[,i,drop=FALSE]
                inputs[[label(expr[[2L]])]] <<- clean(head(unlist(part),12))
                mapper(part)[[1L]]
              })
  } else p <- plan(expr)
  if (is.null(p) || p$n<1L || p$n>100000L) return(NULL)
  result <- vector("list",p$n)
  i <- 0L
  step <- function(finish) {
    while (i<p$n) {
      i <<- i+1L
      v <- p$at(i)
      result[i] <<- list(v)
      if (!finish) {
        calculation <- calculationText
        if (reduction %in% cumulative) {
          prefix <- do.call(reduction,list(unlist(result[seq_len(i)])))
          if (i>1L) {
            inputs[["previous"]] <<- clean(prefix[i-1L])
            inputs[["current"]] <<- clean(v)
            calculation <- switch(reduction,cumsum="previous + current",cumprod="previous * current",
                                  cummin="min(previous, current)",cummax="max(previous, current)")
          }
          v <- prefix[i]
        }
        return(list(target=target,expression=calculation,highlight=calculationText,
                    inputs=inputs,kept=TRUE,count=i,total=p$n,value=clean(head(v,12L)),
                    reduction=reduction))
      }
    }
    if (mapping) {
      names(result) <- p$names
      value <- simplify2array(result,higher=FALSE)
    } else {
      value <- unlist(result,use.names=FALSE)
      names(value) <- p$names
    }
    if (nzchar(reduction)) value <- do.call(reduction,list(value),envir=dest)
    if (printing || (auto && !assignment)) print(value)
    if (assignment) assign(target,value,envir=dest)
    list(complete=TRUE)
  }
  step
}
