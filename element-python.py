"""Suspend a comprehension between inputs without leaking its local bindings."""
def open_elements(source, scope, start, display):
    import ast
    import json
    import math
    import numbers

    tree = ast.parse(source)
    stmt = tree.body[0]
    target = ast.unparse(stmt.targets[0]) if isinstance(stmt, ast.Assign) else "result"
    expr = stmt.value
    wrappers = []
    while isinstance(expr, ast.Call) and len(expr.args) == 1 and not expr.keywords:
        wrappers.append(ast.unparse(expr.func))
        expr = expr.args[0]
    generator = isinstance(expr, ast.GeneratorExp)
    reducers = ("sum", "mean", "min", "max", "prod", "list", "tuple", "sorted")
    if not isinstance(expr, (ast.ListComp, ast.GeneratorExp)):
        return None
    if generator and (not wrappers or wrappers[-1] not in reducers):
        return None
    if any(g.is_async for g in expr.generators):
        return None
    reduction = wrappers[-1] if wrappers and wrappers[-1] in reducers else ""
    key = "__statbook_elements"
    while key in scope or key in source:
        key += "_"

    # The outermost iterable is evaluated once. The generator's own scope
    # handles unpacking, shadowing, nested for clauses and the user's filters.
    gens = expr.generators
    outer = gens[0].iter
    sequence = eval(compile(ast.Expression(outer), "lecture.py", "eval"), scope)
    total = 0
    sized = (tuple, list, str, range, set, dict)
    if len(gens) == 1:
        if type(sequence) in sized:
            total = len(sequence)
        elif isinstance(outer, ast.Call) and isinstance(outer.func,ast.Name):
            args = [scope.get(x.id) if isinstance(x,ast.Name) else None for x in outer.args]
            if type(sequence) is zip and args and all(type(a) in sized for a in args):
                total = min(map(len,args))
            if type(sequence) is enumerate and args and type(args[0]) in sized:
                total = len(args[0])
    gens[0].iter = ast.Name(key, ast.Load())
    names = list(dict.fromkeys(n.id for g in gens for n in ast.walk(g.target)
                               if isinstance(n,ast.Name) and isinstance(n.ctx,ast.Store)))
    if any(isinstance(n,(ast.Attribute,ast.Subscript)) for g in gens for n in ast.walk(g.target)):
        names = []
    names_expr = ast.Tuple([ast.Name(n,ast.Load()) for n in names], ast.Load())
    calculation = ast.get_source_segment(source,expr.elt) or ast.unparse(expr.elt)
    checks = gens[-1].ifs
    gens[-1].ifs = []
    include = ast.Tuple([ast.Constant(True), expr.elt],ast.Load())
    guard = ""
    if checks:
        test = checks[0] if len(checks)==1 else ast.BoolOp(ast.And(),checks)
        guard = ast.get_source_segment(source,checks[0]) or ast.unparse(test)
        include = ast.IfExp(test, include, ast.Tuple([ast.Constant(False),ast.Constant(None)],ast.Load()))
    mapped = ast.GeneratorExp(ast.Tuple([names_expr, include], ast.Load()), gens)
    plan = ast.fix_missing_locations(ast.Expression(mapped))
    ast.increment_lineno(plan, start-1)
    scope[key] = sequence
    try:
        stream = eval(compile(plan,"lecture.py","eval"),scope)
    finally:
        del scope[key]

    # Replace only the completed expression. The assignment and any enclosing
    # aggregate run once, after all accepted values have been produced.
    class Replace(ast.NodeTransformer):
        def visit(self,node):
            if node is expr:
                return ast.copy_location(ast.Name(key, ast.Load()),node)
            return super().visit(node)
    tree = Replace().visit(tree)
    ast.increment_lineno(tree,start-1)

    def scalar(x):
        if isinstance(x, bool):
            return int(x)
        if isinstance(x, numbers.Real) and math.isfinite(x):
            return float(x)
        if isinstance(x,str):
            return x[:80]
        if x is None or type(x) in (int,float):
            return str(x)
        return "<"+type(x).__name__+">"

    def values(x):
        return [scalar(t) for t in x[:12]] if type(x) in (list,tuple) else [scalar(x)]

    result = []
    def advance(finish):
        for bindings, (keep,item) in stream:
            if keep:
                result.append(item)
            if not finish:
                return json.dumps(dict(
                    target=target, expression=calculation, highlight=calculation if keep else guard,
                    inputs={name:values(x) for name,x in zip(names,bindings)},
                    kept=keep, count=len(result), total=total, value=values(item) if keep else [],
                    reduction=reduction))
        scope[key] = iter(result) if generator else result
        try:
            if isinstance(stmt,ast.Expr):
                val = eval(compile(ast.Expression(stmt.value),"lecture.py","eval"),scope)
                if display and val is not None:
                    print(val)
            else:
                exec(compile(tree,"lecture.py","exec"),scope)
        finally:
            del scope[key]
        return None
    return advance

open_elements
