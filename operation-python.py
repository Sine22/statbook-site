"""Native Python expression stepping. Compile once and suspend at each yield."""
def open_operations(source, scope, start, display):
    import ast
    import json
    import math
    import numbers
    import operator
    import traceback

    tree = ast.parse(source)
    stmt = tree.body[0]
    if not isinstance(stmt, (ast.Assign, ast.Expr, ast.AugAssign)):
        return None
    if any(isinstance(n, (ast.NamedExpr, ast.Await, ast.Yield, ast.YieldFrom))
           for n in ast.walk(stmt)):
        return None
    target = "result"
    if isinstance(stmt, ast.Assign):
        target = ast.unparse(stmt.targets[0])
    if isinstance(stmt, ast.AugAssign):
        if not isinstance(stmt.target, ast.Name):
            return None
        target = stmt.target.id
    # Inject no helper names into the student's globals.
    prefix = "__operation"
    while prefix in source or any(k.startswith(prefix) for k in scope if isinstance(k,str)):
        prefix += "_"
    specs, builders, active = [], [], []
    lines = source.splitlines()
    dynamic = False

    def text(node):
        return ast.get_source_segment(source, node) or ast.unparse(node)

    def location(node):
        col = lines[node.lineno-1].encode()[:node.col_offset].decode()
        return dict(expr=text(node), row=node.lineno-1, col=len(col))

    def describe(x):
        if isinstance(x, bool):
            return "True" if x else "False"
        if isinstance(x, numbers.Real):
            try:
                return float(x) if math.isfinite(x) else str(x)
            except OverflowError:
                return str(x)[:64]
        if isinstance(x, str):
            return x[:60]
        if x is None:
            return "None"
        return "<"+type(x).__name__+">"

    def values(x):
        if type(x).__module__.startswith("numpy") and getattr(x,"ndim",0)==1:
            x=x[:13].tolist()
        if type(x) in (tuple, list, range):
            return [describe(v) for v in x[:12]] + (["…"] if len(x)>12 else [])
        return [describe(x)]

    def enter(i):
        active.append(dict(specs[i],args=[]))

    def capture(x):
        active[-1]["args"].append(values(x))
        return x

    def report(x):
        return active.pop(), x

    def name(s):
        return ast.Name(prefix+s,ast.Load())

    def call(s,*args):
        return ast.Call(name(s),list(args),[])

    def wrap(node, kind, labels, changed):
        spec = dict(location(node), kind=kind, labels=labels)
        specs.append(spec)
        # Enter before evaluating any operands so a failed calculation keeps
        # its exact span, including repeated copies of the same expression.
        pair = ast.Tuple([call("enter",ast.Constant(len(specs)-1)),
                          ast.Yield(call("report",changed))],ast.Load())
        return ast.copy_location(ast.Subscript(pair,ast.Constant(1),ast.Load()),node)

    binary = {ast.Add:"+",ast.Sub:"-",ast.Mult:"*",ast.Div:"/",ast.FloorDiv:"//",
              ast.Pow:"**",ast.Mod:"%",ast.MatMult:"@",ast.BitOr:"|",ast.BitAnd:"&",
              ast.BitXor:"^",ast.LShift:"<<",ast.RShift:">>"}
    comparisons = {ast.Lt:"<",ast.LtE:"<=",ast.Gt:">",ast.GtE:">=",ast.Eq:"==",
                   ast.NotEq:"!=",ast.In:"in",ast.NotIn:"not in",ast.Is:"is",ast.IsNot:"is not"}

    class Instrument(ast.NodeTransformer):
        def operand(self,x):
            return call("capture",self.visit(x))

        def visit_BinOp(self,node):
            labels = [text(node.left),text(node.right)]
            return wrap(node,binary[type(node.op)],labels,
                        ast.BinOp(self.operand(node.left),node.op,self.operand(node.right)))

        def visit_UnaryOp(self,node):
            if isinstance(node.operand,ast.Constant) and isinstance(node.op,(ast.USub,ast.UAdd)):
                return node
            kind={ast.UAdd:"+",ast.USub:"-",ast.Invert:"~",ast.Not:"not"}[type(node.op)]
            return wrap(node,kind,[text(node.operand)],ast.UnaryOp(node.op,self.operand(node.operand)))

        def visit_Compare(self,node):
            nonlocal dynamic
            dynamic |= len(node.ops)>1
            return wrap(node, " ".join(comparisons[type(op)] for op in node.ops),
                [text(v) for v in [node.left,*node.comparators]],
                ast.Compare(self.operand(node.left),node.ops,[self.operand(x) for x in node.comparators]))

        def visit_BoolOp(self,node):
            nonlocal dynamic
            dynamic=True
            return wrap(node,"and" if isinstance(node.op,ast.And) else "or",
                [text(v) for v in node.values],ast.BoolOp(node.op,[self.operand(v) for v in node.values]))

        def visit_IfExp(self,node):
            nonlocal dynamic
            dynamic=True
            return wrap(node,"if",["condition","chosen value"],
                        ast.IfExp(self.operand(node.test),self.operand(node.body),self.operand(node.orelse)))

        def visit_Subscript(self,node):
            if not isinstance(node.ctx,ast.Load):
                return node
            sliced = isinstance(node.slice,ast.Slice)
            sub = self.visit(node.slice) if sliced else self.operand(node.slice)
            return wrap(node,"index",[text(node.value),text(node.slice)],
                        ast.Subscript(self.operand(node.value),sub,node.ctx))

        def visit_Call(self,node):
            kind = text(node.func)
            if kind in ("print","display"):
                return self.generic_visit(node)
            if any(isinstance(a,ast.Starred) for a in node.args) or any(k.arg is None for k in node.keywords):
                return node
            labels = [text(x) for x in node.args] + [k.arg for k in node.keywords]
            args=[]
            for arg in node.args:
                if isinstance(arg,ast.GeneratorExp) and kind in ("sum","mean","list","tuple","prod","sorted"):
                    args.append(call("capture",self.comprehension(arg)))
                else:
                    args.append(self.operand(arg))
            kw=[ast.keyword(k.arg,self.operand(k.value)) for k in node.keywords]
            return wrap(node,kind,labels,ast.Call(self.visit(node.func),args,kw))

        # Leave deferred bodies intact. In particular never force generators
        # used by short-circuiting consumers such as any() or all().
        def visit_Lambda(self,node): return node
        def visit_GeneratorExp(self,node): return node
        def visit_DictComp(self,node): return node
        def visit_SetComp(self,node): return node
        def visit_ListComp(self,node): return self.comprehension(node)

        def comprehension(self,node):
            nonlocal dynamic
            if any(g.is_async for g in node.generators):
                return node
            dynamic=True
            # A nested generator keeps target names local. Its iterable is
            # evaluated in the surrounding scope, as it is in a comprehension.
            fn="build"+str(len(builders))
            index=len(builders)
            builders.append(None)
            append=ast.Call(ast.Attribute(name("items"),"append",ast.Load()),[self.visit(node.elt)],[])
            body=[ast.Expr(append)]
            for j,g in reversed(list(enumerate(node.generators))):
                for check in reversed(g.ifs):
                    body=[ast.If(self.visit(check),body,[])]
                body=[ast.For(g.target,name("outer") if j==0 else self.visit(g.iter),body,[])]
            args=ast.arguments(posonlyargs=[],args=[ast.arg(prefix+"outer")],kwonlyargs=[],kw_defaults=[],defaults=[])
            builders[index]=ast.FunctionDef(name=prefix+fn,args=args,decorator_list=[],body=[
                ast.Assign([ast.Name(prefix+"items",ast.Store())],ast.List([],ast.Load())),
                ast.If(ast.Constant(False),[ast.Expr(ast.Yield(ast.Constant(None)))],[]),
                *body,ast.Return(name("items"))])
            result=ast.YieldFrom(call(fn,self.visit(node.generators[0].iter)))
            return wrap(node,"collect",[],result)

    transformed=Instrument().visit(stmt.value)
    inplace=None
    if isinstance(stmt, ast.AugAssign):
        # Load the old value before the RHS, then let Python perform the
        # actual in-place operation. This preserves aliases to mutable data.
        suffix={ast.Add:"add",ast.Sub:"sub",ast.Mult:"mul",ast.Div:"truediv",
                ast.FloorDiv:"floordiv",ast.Pow:"pow",ast.Mod:"mod",ast.MatMult:"matmul",
                ast.BitOr:"or",ast.BitAnd:"and",ast.BitXor:"xor",ast.LShift:"lshift",ast.RShift:"rshift"}
        inplace=getattr(operator,"i"+suffix[type(stmt.op)])
        updated=call("apply",call("capture",ast.Name(target,ast.Load())),call("capture",transformed))
        transformed=wrap(stmt,binary[type(stmt.op)],[target,text(stmt.value)],updated)
        stmt=ast.copy_location(ast.Assign([stmt.target],transformed),stmt)
    if not specs:
        return None
    if isinstance(stmt,ast.Expr):
        body=ast.Return(transformed)
        globals_=[]
    else:
        stmt.value=transformed
        body=stmt
        globals_=[n.id for n in ast.walk(stmt.target if isinstance(stmt,ast.AugAssign) else ast.Tuple(stmt.targets,ast.Load()))
                  if isinstance(n,ast.Name) and isinstance(n.ctx,ast.Store)]
    stream_fn=ast.parse("def run(a,b,c,d):\n    pass").body[0]
    for arg,s in zip(stream_fn.args.args,("enter","capture","report","apply")):
        arg.arg=prefix+s
    stream_fn.body=([ast.Global(globals_)] if globals_ else []) + builders + [body]
    module=ast.fix_missing_locations(ast.Module([stream_fn],[]))
    ast.increment_lineno(module,start-1)
    local={}
    exec(compile(module,"lecture.py","exec"),scope,local)
    stream=local["run"](enter,capture,report,inplace)
    pending=None

    def advance(finish):
        nonlocal pending
        try:
            while True:
                step,pending=stream.send(pending)
                if not finish:
                    return json.dumps(dict(step,value=values(pending),target=target,total=0 if dynamic else len(specs)))
        except StopIteration as end:
            if display and end.value is not None:
                print(end.value)
        except Exception as error:
            if not active:
                raise
            return json.dumps(dict(active[-1],value=[],target=target,total=0,
                                   error="".join(traceback.format_exception_only(type(error),error))))
    return advance

open_operations
