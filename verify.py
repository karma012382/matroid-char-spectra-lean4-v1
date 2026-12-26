"""Independent integer replay of the finite certificates. Python 3.10+."""
import ast
import hashlib
import json
import sys
if sys.version_info < (3, 10):
    print("Python 3.10 or newer is required. EXIT=2", file=sys.stderr)
    sys.exit(2)
if sys.argv[1:] not in ([], ["--force-fail"], ["--force-spectrum"]):
    print("usage: verify.py [--force-fail | --force-spectrum] EXIT=2", file=sys.stderr)
    sys.exit(2)
from itertools import combinations, combinations as choose
from pathlib import Path

root = Path(__file__).resolve().parent
tests = 0


def require(value, label):
    global tests
    tests += 1
    if not value:
        raise ValueError(label)


def wedge(a, b):
    return [a[i-2]*b[i-1] - a[i-1]*b[i-2] for i in range(3)]


def triple(a, b, c):
    return sum(x*y for x, y in zip(a, wedge(b, c)))


def obstruction(p, pts, weights):
    require(len(pts) == 10, 'size')
    for a, b in choose(pts, 2):
        require(any(t % p for t in wedge(a, b)), 'pair')
    jac = [[0]*3 for _ in pts]
    rhs = used = 0
    for i, j, k in choose(range(10), 3):
        d = triple(pts[i], pts[j], pts[k])
        if d % p:
            continue
        w = weights[used]
        used += 1
        rhs += w*(d//p)
        for _ in range(3):
            for col, z in enumerate(wedge(pts[j], pts[k])):
                jac[i][col] += z*w
            i, j, k = j, k, i
    require(used == len(weights), 'dependency count')
    require(all(x % p == 0 for row in jac for x in row), 'left kernel')
    require(rhs % p != 0, 'affine inconsistency')


def field_tables(p, poly):
    # Extension elements use the low coefficient as the low base-p digit.
    n = len(poly)-1
    q = p**n
    words = [[i//(p**k) % p for k in range(n)] for i in range(q)]

    def encode(v):
        return sum((z % p)*p**k for k, z in enumerate(v))

    def product(a, b):
        v = [0]*(2*n-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                v[i+j] += x*y
        for i in range(n-2, -1, -1):
            s = v[n+i]
            for j, c in enumerate(poly):
                v[i+j] -= c*s
        return encode(v)

    if n == 1:
        return lambda x, y: x*y % p, lambda x, y: (x-y) % p
    require(poly[-1] == 1, 'monic')
    mult = [[product(a, b) for b in words] for a in words]
    sub = [[encode([x-y for x, y in zip(a,b)]) for b in words] for a in words]
    require(all(1 in row for row in mult[1:]), 'field inverses')
    return lambda x,y: mult[x][y], lambda x,y: sub[x][y]


def gp_signs(n, signs, dep):
    table = dict(zip(choose(range(n), 3), signs, strict=True))
    for t, v in table.items():
        require(v in (-1,0,1) and (v == 0) == (t in dep), 'support')

    def sign(a, b, c):
        t = tuple(sorted((a,b,c)))
        return table[t]*(-1 if (a>b) ^ (a>c) ^ (b>c) else 1)

    for x in range(n):
        for a,b,c,d in choose([i for i in range(n) if i != x], 4):
            s = {sign(x,a,b)*sign(x,c,d), -sign(x,a,c)*sign(x,b,d),
                 sign(x,a,d)*sign(x,b,c)}
            require(s == {0} or {-1,1} <= s, 'three-term signs')


def chart_proof(row):
    p, pts = row['p'], row['points']
    n = len(pts)
    require(n == (11 if (p in (7,11) if 'chi' in row else p <= 23) else 12), 'size')
    times, minus = field_tables(p, row.get('mod', [0,1]))

    def bracket(a,b):
        return [minus(times(a[i-2],b[i-1]),times(a[i-1],b[i-2])) for i in range(3)]

    dep = set()
    for a,b in choose(pts,2):
        require(any(bracket(a,b)), 'distinct')
    for i,j,k in choose(range(n),3):
        z = 0
        for u,v in zip(pts[i],bracket(pts[j],pts[k])):
            z = minus(z,times(u,v))
        if z == 0:
            dep.add((i,j,k))
    if 'lines' in row:
        require(dep == {t for l in row['lines'] for t in choose(sorted(l),3)}, 'lines')
    if 'chi' in row:
        gp_signs(n,row['chi'],dep)

    m, frame, steps = row['chart']
    require(all(tuple(sorted(t)) not in dep for t in choose(frame,3)), 'frame')
    # Interpolation over Z. Bound degrees by adding at each product.
    deg = dict.fromkeys(frame,0)
    bounds = []
    for cost,i,pairs in steps:
        require(i not in deg, 'order')
        for a,b in pairs:
            require(tuple(sorted((i,a,b))) in dep, 'incidence')
        if cost:
            (a,b), = pairs
            deg[i] = max(deg[a],1+deg[b])
        else:
            (a,b),(c,d) = pairs[:2]
            require(any(tuple(sorted((a,b,h))) not in dep for h in (c,d)
                        if h not in (a,b)), 'different lines')
            deg[i] = deg[a]+deg[b]+deg[c]+deg[d]
            bounds.extend(deg[i]+deg[j]+deg[k] for j,k in pairs[2:])
    require(set(deg)==set(range(n)) and sum(s[0] for s in steps)==m<=1, 'coverage')
    K = row['K']
    require(K != 0 and K % p == 0, 'constant')
    degree = max(b+len(u)-1 for b,u in zip(bounds,row['U'],strict=True))
    for x in range(degree+1):
        v = dict(zip(frame,[(1,0,0),(0,1,0),(0,0,1),(1,1,1)]))
        residual = []
        for cost,i,pairs in steps:
            a,b = pairs[0]
            if cost:
                v[i] = [y+x*z for y,z in zip(v[a],v[b])]
            else:
                c,d = pairs[1]
                v[i] = wedge(wedge(v[a],v[b]),wedge(v[c],v[d]))
                residual.extend(triple(v[i],v[j],v[k]) for j,k in pairs[2:])
        value = sum(f*c*x**j for f,u in zip(residual,row['U']) for j,c in enumerate(u))
        require(value == K, 'integer polynomial identity')


def radix_checks(p, b):
    k = 0
    while b**(k+1) <= p:
        k += 1
    z = (-1)**k*p
    digits = []
    for _ in range(k):
        digits.append(z % b)
        z = (digits[-1]-z)//b
    require(1 <= z <= b, 'leading digit')
    x = 0
    seen = {(0,0),(1,0)}
    for i,d in enumerate([z]+digits[::-1]):
        x = -b*x+(b+1)*d
        if i < k:
            key = (i%2,x%p)
            require(key not in seen, 'prefix')
            seen.add(key)
    require(x == (b+1)*(-1)**k*p, 'closure')
    return 2*b+7+k


def replay():
    tree = ast.parse(Path(__file__).read_text(encoding='utf8'))
    require(not any(isinstance(t, ast.Div) or isinstance(t,ast.Constant)
                    and type(t.value) is float for t in ast.walk(tree)), 'arithmetic')
    manifest = root.joinpath('SHA256SUMS.txt').read_text(encoding='utf8')
    for name in ['obstructions.json', 'configurations.json']:
        actual = hashlib.sha256(root.joinpath(name).read_bytes()).hexdigest()
        if actual+'  '+name not in manifest.splitlines():
            raise ValueError('input checksum')
    obs = json.loads(root.joinpath('obstructions.json').read_bytes())
    rows = json.loads(root.joinpath('configurations.json').read_bytes())
    if sys.argv[1:] == ['--force-fail']:
        rows[5]['U'][0][0] += 1
    require([r[0] for r in obs] == [7]*5+[11]*7+[23]*8+[37], 'boundary')
    poly = next(r['mod'] for r in rows if r['p']==5)
    require(poly == [4,2,1] and all((a-4*b)%5==0 for a,b in zip([-4,-2,4],poly))
            and all((t*t+2*t+4)%5 for t in range(5)), 'field isomorphism')
    for rec in obs:
        obstruction(*rec)
    primes = [p for p in range(7,100) if all(p%i for i in range(2,p))]
    require([r['p'] for r in rows if 'chi' not in r] == primes, 'prime list')
    require(sorted(r['p'] for r in rows if 'chi' in r) ==
            [2,3,5,7,11,13,17,19,23,29,31,41], 'orientable list')
    for r in rows:
        chart_proof(r)
    for p in [5]+primes:
        for b in range(2,p-1):
            radix_checks(p,b)
    for p,n in [(1000003,24),(2147483647,30)]:
        require(radix_checks(p,4)==n, 'radix size')
    for p,n in [(2752513,253),(2147483647,613)]:
        require(13+10*(p.bit_length()+p.bit_count()-2)==n, 'word size')
        require((n+1)*n*(n-1)<6*p, 'avoidance')


def need(b, msg):
    if not b:
        raise ValueError(msg)

def primes_of(n):
    result, d = ([], 2)
    while d * d <= n:
        if n % d == 0:
            result.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        result.append(n)
    return result

def chain(N, copy=True, fin=True):
    vals, steps, cur = ([0, 1], [], 1)
    for b in bin(N)[3:]:
        if copy:
            vals.append(vals[cur])
            c = len(vals) - 1
            steps.append(('two', cur, c))
            vals.append(vals[cur] + vals[c])
            steps.append(('four', c, cur, len(vals) - 1))
        else:
            vals.append(2 * vals[cur])
            steps.append(('four', cur, cur, len(vals) - 1))
        cur = len(vals) - 1
        if b == '1':
            vals.append(vals[cur] + 1)
            steps.append(('four', cur, 1, len(vals) - 1))
            cur = len(vals) - 1
    need(vals[cur] == N, 'chain')
    steps.append(('two' if fin else 'mis', cur, 0))
    steps.append(('mis', 1, 0))
    return (vals, steps)

def pairs(c):
    if c[0] == 'four':
        _, left, j, out = c
        return [((left, 1), (out, 1)), ((j, 1), (0, 1)), ((out, 0), (left, 0)), ((0, 0), (j, 0))]
    _, left, out = c
    return [((left, 1), (out, 1)), ((out, 0), (left, 0))]

def fadd(a, b, s=1):
    result = dict(a)
    for t, x in b.items():
        result[t] = result.get(t, 0) + s * x
    return {t: x for t, x in result.items() if x}

def gap_model(N, copy=True, zero=False, fin=True):
    vals, steps = chain(N, copy, fin)
    v = [0] * len(vals) if zero else vals
    F, required = ({}, set())
    for m in range(len(vals)):
        F['A', m, 0] = {('T', m): 1}
        F['A', m, 1] = fadd({('T', m): 1, 'D': 1}, {'1': v[m]})
    for group, c in enumerate(steps):
        ps = pairs(c)
        b = {('R', group): 1}
        for result, (u, w) in enumerate(ps):
            F['B', group, result] = b
            cc = fadd(b, F[('A',) + u])
            F['C', group, result] = cc
            required.add((('A',) + u, ('B', group, result), ('C', group, result)))
            b = fadd(cc, F[('A',) + w], -1)
            if result + 1 < len(ps):
                required.add((('A',) + w, ('B', group, result + 1), ('C', group, result)))
            elif c[0] != 'mis':
                required.add((('A',) + w, ('B', group, 0), ('C', group, result)))
    return (vals, steps, F, required)

def extra(F, required, p):
    # R_g is a separate variable in each cycle. C-B can equal A only
    # within one cycle. Check that hypothesis on the generated forms.
    def canonical(form):
        return frozenset((left, x % p if p else x) for left,x in form.items()
                         if (x % p if p else x))
    seen = set()
    clash = []
    blocks = {}
    lookup = {}
    for point, form in F.items():
        kind = point[0]
        key = canonical(form)
        if (kind,key) in seen:
            clash.append(point)
        seen.add((kind,key))
        tags = {t:x for t,x in form.items() if isinstance(t,tuple) and t[0]=='R'}
        if kind == 'A':
            need(not tags, 'independent offset')
            lookup[key] = point
        else:
            group = point[1]
            need(tags == {('R',group):1}, 'cycle offset')
            blocks.setdefault(group,{'B':[], 'C':[]})[kind].append(point)
    hits = set()
    for block in blocks.values():
        for b in block['B']:
            for c in block['C']:
                a = lookup.get(canonical(fadd(F[c],F[b],-1)))
                if a is not None:
                    hits.add((a,b,c))
    return clash, hits-required, required-hits

def force_cert(vals, steps, required, N):
    rel = []
    for group, c in enumerate(steps):
        if c[0] == 'mis':
            rel.append(None)
            continue
        comb = {}
        ps = pairs(c)
        for result, (u, w) in enumerate(ps):
            e1 = (('A',) + u, ('B', group, result), ('C', group, result))
            e2 = (('A',) + w, ('B', group, (result + 1) % len(ps)), ('C', group, result))
            comb[e1] = comb.get(e1, 0) + 1
            comb[e2] = comb.get(e2, 0) - 1
        rel.append(comb)
    E = {0: {}, 1: {}}
    tot = None
    for group, c in enumerate(steps):
        if c[0] == 'mis':
            continue
        if c[0] == 'four':
            _, left, j, out = c
            E[out] = fadd(fadd(E[left], E[j]), rel[group])
        elif c[2] != 0:
            _, left, out = c
            E[out] = fadd(E[left], rel[group])
        else:
            _, left, out = c
            tot = fadd(E[left], rel[group])
    need(all((e in required for e in tot)), 'cert uses a missing line')
    s = {}
    for (a, b, c), x in tot.items():
        for pt, q in ((a, x), (b, x), (c, -x)):
            s[pt] = s.get(pt, 0) + q
    s = {t: x for t, x in s.items() if x}
    return (tot, s == {('A', 1, 1): N, ('A', 1, 0): -N, ('A', 0, 1): -N, ('A', 0, 0): N})

QS = (0,2,3,5,7,11,13,17,19,23)
NMAX = 300
def forms():
    bad = units = 0
    for N in range(1, NMAX + 1):
        vals, steps, F, required = gap_model(N)
        for p in primes_of(N):
            cl, ex, miss = extra(F, required, p)
            bad += len(cl) + len(ex) + len(miss)
            units += len(required) + len(F)
        for q in QS:
            if q == 0 or N % q:
                bad += not extra(F, required, q)[2]
                units += 1
        try:
            identity = force_cert(vals, steps, required, N + (N==6 and sys.argv[1:]==['--force-spectrum']))[1]
        except ValueError:
            identity = False
        bad += not identity
        units += 1
        _, _, G, opened = gap_model(N, True, fin=False)
        for q in QS:
            result = extra(G, opened, q)
            if q == 0 or N % q:
                bad += len(result[0]) + len(result[1]) + len(result[2])
                units += len(opened) + len(G)
            else:
                bad += not result[1]
                units += 1
    return (bad, units)

def spectrum_cases():
    for n in range(1,301):
        values, cycles, columns, lines = gap_model(n)
        size = 16*(n.bit_length()-1)+10*n.bit_count()+3
        require(values[-1] == n and len(columns)+1 == size, 'length')
        require(size <= 26*(n.bit_length()-1)+13, 'ceiling')
    for n, p, out in [(6,2,16),(6,3,16),(15,3,16),(15,5,8)]:
        s = len(gap_model(n)[2])+1
        require(n%p == 0 and p**out > (s+1)*s*(s-1)//6, 'tower')
    for n,p,possible in [(6,2,False),(6,3,False),(15,3,False),(15,5,True)]:
        _,_,cols,required = gap_model(n,False)
        require((not any(extra(cols,required,p))) == possible, 'plain doubling')
    failures,count = forms()
    print('spectra N=1..300 units',count,'errors',failures)
    require(failures == 0, 'spectra')


try:
    replay()
    spectrum_cases()
except (ValueError, KeyError, IndexError, TypeError, OSError) as e:
    print(e, 'checks', tests, 'FloatOps=0 BAD=1 EXIT=1')
    sys.exit(1)
print('checks', tests, 'FloatOps=0 BAD=0 EXIT=0')
