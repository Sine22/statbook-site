# Return a suspended expression tree. Each call evaluates one ready operator
# using the original R values, including names, dimensions and NA values.
function(sourceText,dest,auto) {
  parsed <- parse(text=sourceText,keep.source=TRUE)
  stmt <- parsed[[1L]]
  tokens <- utils::getParseData(parsed)
  op <- function(x) if(is.call(x) && is.symbol(x[[1L]])) as.character(x[[1L]]) else ""
  root <- tokens[tokens$parent==0L & !tokens$terminal,][1L,]
  children <- function(row) tokens[tokens$parent==row$id & tokens$token=="expr",,drop=FALSE]
  text <- function(row) utils::getParseText(tokens,row$id)
  assignment <- op(stmt) %in% c("=","<-")
  if (assignment && !is.symbol(stmt[[2L]])) return(NULL)
  target <- if(assignment) as.character(stmt[[2L]]) else "result"
  expr <- if(assignment) stmt[[3L]] else stmt
  if(assignment) root <- children(root)[2L,]
  if(!is.call(expr) || op(expr) %in% c("function","{","for","while","repeat","<-","=","<<-","->","~")) return(NULL)
  # Never force lazy arguments of an unknown function. Treat it as one
  # operation and let R decide which promises to evaluate.
  eager <- c("+","-","*","/","^","%%","%/%","%*%","%in%","==","<",">","!=",
             ">=","<=","&","|","!","&&","||","if","(","sum","length","mean",
             "median","var","sd","min","max","prod","sqrt","abs","exp","expm1",
             "log","log2","log10","log1p","sin","cos","tan","round","ceiling",
             "floor","trunc","sign","signif","diff","sort","rev","as.numeric",
             "as.integer","cumsum","cumprod","which","all","any","quantile",
             "factorial","choose","pnorm","dnorm","qnorm","pt","qt","dt",
             "dbinom","pbinom","dpois","ppois","dhyper","phyper","cor","cov",
             "c","print","pmin","pmax","union","intersect","rowMeans","rowSums",
             "colMeans","colSums","rank","is.na","is.finite","IQR","range")
  count <- 0L
  dynamic <- FALSE
  make <- function(x,row) {
    node <- new.env(parent=emptyenv())
    node$expr <- x
    node$kind <- op(x)
    node$row <- row
    node$done <- FALSE
    node$parts <- list()
    fn <- node$kind
    node$show <- is.call(x) && !fn %in% c("(","print",":") &&
      !(fn %in% c("-","+") && length(x)==2L && is.numeric(x[[2L]]))
    if(fn %in% c("if","&&","||")) dynamic <<- TRUE
    if(fn %in% eager && !exists(fn,envir=dest,inherits=FALSE,mode="function")){
      args <- as.list(x)[-1L]
      refs <- children(row)
      # The parse tree includes the function identifier for prefix calls.
      if(nrow(refs)==length(args)+1L) refs <- refs[-1L,,drop=FALSE]
      if(nrow(refs)==length(args) && !any(vapply(args,identical,logical(1),quote(expr=)))) {
        node$parts <- lapply(seq_along(args),function(i) make(args[[i]],refs[i,,drop=FALSE]))
      }
    }
    if(fn=="c" && !any(vapply(node$parts,function(a) a$show,logical(1)))) node$show<-FALSE
    if(node$show) count <<- count+1L
    node
  }
  plan <- make(expr,root)
  if(count==0L) return(NULL)
  describe <- function(value) {
    if(is.null(value)) return("NULL")
    if(!is.atomic(value) || is.object(value)) return(paste0("<",class(value)[1L],">"))
    n <- length(value)
    v <- as.vector(value)[seq_len(min(n,12L))]
    if(is.numeric(v) && all(is.finite(v)) && n<=12L) return(as.numeric(v))
    if(n>12L) v <- c(v,"…")
    substr(ifelse(is.na(v),"NA",as.character(v)),1L,60L)
  }
  # For a short circuit, leave the unchosen expression unevaluated.
  skip <- function(node,i){
    if(i==1L || !node$kind %in% c("if","&&","||")) return(FALSE)
    v <- node$parts[[1L]]$value
    if(length(v)!=1L) return(TRUE)
    yes <- suppressWarnings(as.logical(v))
    if(node$kind=="if") return(is.na(yes) || (if (yes) i!=2L else i!=3L))
    if(node$kind=="&&") return(isFALSE(yes))
    isTRUE(yes)
  }
  run <- function(node,finish) {
    call <- node$expr
    args <- list()
    labels <- character()
    for(i in seq_along(node$parts)){
      child <- node$parts[[i]]
      if(skip(node,i)) next
      if(!child$done){
        step <- run(child,finish)
        if(!is.null(step)) return(step)
      }
      call[[i+1L]] <- as.call(list(as.name("quote"),child$value))
      if(!finish && node$show) {
        args[[length(args)+1L]] <- describe(child$value)
        labels <- c(labels,text(child$row))
      }
    }
    row <- node$row
    info <- function(value,error="") list(
      kind=node$kind,expr=text(row),row=row$line1-1L,col=row$col1-1L,
      labels=labels,args=args,value=value,target=target,
      total=if(dynamic) 0L else count,error=error)
    err <- NULL
    evaluated <- tryCatch(withVisible(eval(call,dest)),error=function(e){err<<-conditionMessage(e);NULL})
    if(!is.null(err)) return(info(numeric(),err))
    node$value <- evaluated$value
    node$visible <- evaluated$visible
    node$done <- TRUE
    if (!finish && node$show) return(info(describe(node$value)))
    NULL
  }
  function(finish) {
    if(!plan$done){
      step <- run(plan,finish)
      if(!is.null(step)) return(step)
    }
    if(assignment) assign(target,plan$value,envir=dest)
    else if(auto && plan$visible) print(plan$value)
    list(complete=TRUE)
  }
}
