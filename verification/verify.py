#!/usr/bin/env python3
"""Deterministic exact checks. All norms are handled by integers or rational squares."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import isqrt

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def sqnorm(v):
    return sum(t*t for t in v)


def add(x, y):
    return tuple(a+b for a, b in zip(x, y, strict=True))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y, strict=True))


def balance(pairs, radii, u):
    """Select slot indices, keeping one pair idle for odd path counts."""
    m = len(pairs)
    a, c, w = [], [], []
    d = (0,) * len(u[0])
    idle = min(range(m), key=lambda j: sum(radii[i] for i in pairs[j])) if m % 2 else -1
    for j, (x, y) in enumerate(pairs):
        if j == idle:
            w = [x, y]
            continue
        v = sub(u[x], u[y])
        fwd, rev = add(d, v), sub(d, v)
        if sqnorm(fwd) <= sqnorm(rev):
            d = fwd
        else:
            x, y, d = y, x, rev
        a.append(x)
        c.append(y)
    if sum(radii[i] for i in c) > sum(radii[i] for i in a):
        a, c = c, a
    return a, c, w


def check_split(radii, u, unit):
    """u is a list of support vectors multiplied by a common denominator."""
    m = len(radii)//2
    pairs = [(i, i+1) for i in range(0, 2*m, 2)]
    a, c, w = balance(pairs, radii, u)
    b = c+w
    q = (m+1)//2

    def vec(indices):
        return tuple(map(sum, zip(*(u[i] for i in indices), strict=True)))

    assert sorted(a+b) == list(range(2*m)) and len(b) == 2*q
    assert all(x//2 == y//2 for x, y in zip(a, c, strict=True))
    assert len(set(x//2 for x in a)) == len(a) == 2*(m-q)
    assert sqnorm(vec(a+b)) == 0
    assert all(sqnorm(v) <= unit**2 for v in u)
    assert sqnorm(sub(vec(a), vec(c))) <= 4*len(a)*unit**2
    assert m*sum(radii[i] for i in w) <= (m % 2)*sum(radii)
    assert m*sum(radii[i] for i in b) <= q*sum(radii)
    if m > 64:
        for f in (a, b):
            # 2 ||U_F|| / |F| <= 16/(7 sqrt(m))
            assert 196*m*sqnorm(vec(f)) <= 256*unit**2*len(f)**2
    return a, c, w


def median_cost(xs):
    ys = sorted(xs)
    return sum(abs(y-ys[len(ys)//2]) for y in ys)


def join(paths, links, idle):
    """Links use endpoint slots 2*j and 2*j+1 of path j."""
    result = [paths[idle[0]//2]] if idle else []
    for i, j in links:
        assert i//2 != j//2
        left, right = paths[i//2], paths[j//2]
        result.append((left if i % 2 else left[::-1]) + (right[::-1] if j % 2 else right))
    assert sorted(v for p in result for v in p) == list(range(sum(map(len, paths))))
    return result


def matchings(slots):
    if not slots:
        yield ()
        return
    for j in range(1, len(slots)):
        for rest in matchings(slots[1:j] + slots[j+1:]):
            yield ((slots[0], slots[j]),) + rest


def forest_audit():
    """Test every possible join on 2..7 paths, with arbitrary edge scores.

    Compute the best cyclic completion by an independent subset recursion.
    The arbitrary symmetric scores do not obey any triangle inequality.
    """
    def weight(i, j):
        x, y = sorted((i, j))
        return (31*x*x+53*y+127*x*y+17) % 211

    @lru_cache(None)
    def completion(pairs):
        # Fix the first path and direction by rotation and reversal.
        start, end = pairs[0]

        @lru_cache(None)
        def extend(x, remaining):
            if not remaining:
                return weight(x, start)
            return max(weight(x, a) + extend(b, remaining[:j]+remaining[j+1:])
                       for j, pair in enumerate(remaining) for a, b in (pair, pair[::-1]))

        return extend(end, pairs[1:])

    count = 0
    for m in range(2, 8):
        ps = tuple((2*i, 2*i+1) for i in range(m))
        best = completion(ps)
        for bye in (range(m) if m % 2 else [-1]):
            live = [p for i, p in enumerate(ps) if i != bye]
            idle = ps[bye] if bye >= 0 else ()
            for a in product(*live):
                for links in matchings(a):
                    compressed = join(ps, links, idle)
                    assert len(compressed) == (m+1)//2
                    ends = tuple((p[0], p[-1]) for p in compressed)
                    assert sorted(i for pair in ends for i in pair) == sorted(set(range(2*m))-set(a))
                    assert all((p[j], p[j+1]) in links
                               for p in compressed for j in range(1, len(p)-1, 2))
                    gain = sum(weight(x, y) for x, y in links)
                    assert gain + completion(ends) <= best
                    count += 1
    print(f"forest: {count} joins on 2..7 paths, all byes, orientations and perfect matchings")


def line_replay(xs):
    """Run even the small base cases down to a single path."""
    paths = [(j,) for j in range(len(xs))]
    rounds = []
    while len(paths) > 1:
        m = len(paths)
        y = [xs[i] for p in paths for i in (p[0], p[-1])]
        order = sorted(range(2*m), key=y.__getitem__)
        center = y[order[m]]
        u = [(1,)]*(2*m)
        for i in order[:m]:
            u[i] = (-1,)
        radii = [abs(t-center) for t in y]
        assert all(v*(t-center) == r for (v,), t, r in zip(u, y, radii, strict=True))
        a, c, w = check_split(radii, u, 1)
        b = c+w
        M = median_cost(y)
        A, B = [median_cost([y[i] for i in f]) for f in (a, b)]
        assert M == sum(radii)
        for f, cost in [(a, A), (b, B)]:
            R = sum(radii[i] for i in f)
            assert 0 <= (R-cost)*len(f) <= 2*abs(sum(u[i][0] for i in f))*R
        assert 0 <= M-A-B and 49*m*(M-A-B)**2 <= 256*M**2
        assert m*B <= ((m+1)//2)*M
        order = sorted(a, key=y.__getitem__)
        links = list(zip(order[:len(a)//2], order[len(a)//2:], strict=True))
        gain = sum(abs(y[i]-y[j]) for i, j in links)
        assert gain == A
        paths = join(paths, links, w)
        assert sorted(y[i] for i in b) == sorted(xs[v] for p in paths for v in (p[0], p[-1]))
        rounds.append((m, M, gain))
    p, = paths
    length = abs(xs[p[0]]-xs[p[-1]])
    for m, M, gain in reversed(rounds):
        length += gain
        # sqrt(m)*(M-sqrt(2)*length) <= 8M. Isolate the radicals.
        if m > 64:
            lhs = (m+64)*M*M-2*m*length*length
            assert lhs <= 0 or lhs*lhs <= 256*m*M**4
    assert sum(abs(xs[p[i]]-xs[p[i-1]]) for i in range(len(p))) == length
    return length


def line_cases():
    count = 0
    for n in range(2, 9):
        for xs in combinations_with_replacement((-19, -1, 0, 3, 10**12), n):
            assert line_replay(xs) <= 2*median_cost(xs)
            count += 1
    print(f"line: {count} multisets (2..8 labels), including equal positions")
    count = 0
    for n in [63, 64, 65, 66, 127, 128, 129, 254, 255, 256, 257, 513, 1025, 4097]:
        for xs in [[0]*n, [0]*(n-1)+[10**60], [i % 2 for i in range(n)],
                   [(i*i-17*i+31) % 109 for i in range(n)],
                   [(-1)**i*3**(i % 43) for i in range(n)]]:
            assert line_replay(xs) <= 2*median_cost(xs)
            count += 1
    print(f"line: {count} longer tours (63..4097 labels), outliers up to 10^60")


def vector_cases():
    # Center zero, integer positions x_i = weight_i * u_i.
    # Opposite directions, possibly very unequal weights, certify the median.
    axes = [(5, 0), (0, 5), (3, 4), (-4, 3), (4, 3), (-3, 4), (0, 0)]
    cases = 0
    for m in [64, 65, 66, 67, 113, 128, 129, 257]:
        for shift in range(17):
            up = [axes[(i*i+shift*i+1) % len(axes)] for i in range(m)]
            vs = up + [(-x, -y) for x, y in up[shift:]+up[:shift]]
            weights = [(i+2)**(i % 6) if i % 11 else 10**40 for i in range(2*m)]
            points = [(w*x, w*y) for (x, y), w in zip(vs, weights, strict=True)]
            radii = [isqrt(sqnorm(p)) for p in points]
            for v, p, r in zip(vs, points, radii, strict=True):
                assert sqnorm(p) == r*r and sum(x*y for x, y in zip(v, p)) == 5*r
            a, c, w = check_split(radii, vs, 5)
            for f in [a, c+w]:
                # Pointwise support and displacement at adversarial test centers.
                for z in [(0, 0), (3, 4), (-5, 12), (10**42, 0), points[f[0]]]:
                    for i in f:
                        y = sub(points[i], z)
                        dot = sum(x*t for x, t in zip(vs[i], y))
                        assert dot <= 0 or dot**2 <= 25*sqnorm(y)
                        gap = isqrt(sqnorm(z))-radii[i]
                        assert gap <= 0 or gap**2 <= sqnorm(y)
            cases += 1
    print(f"plane: {cases} signed endpoint splits with rational support certificates")


def simplex(n):
    """Exact path construction on basis vectors. The initial order is even."""
    assert n % 2 == 0
    paths = [(i,) for i in range(n)]
    while len(paths) > 1:
        m = len(paths)
        ids = [i for p in paths for i in (p[0], p[-1])]
        k = len(set(ids))
        assert k == (n if m == n else 2*m)
        # Every radius about the mean of the k distinct basis vectors is sqrt(1-1/k).
        # Pair differences vanish initially and are orthogonal at all later steps.
        a = list(range(0, 2*(m-m%2), 2))
        b = [i+1 for i in a] + ([2*m-2, 2*m-1] if m % 2 else [])
        h, ell = len(a), len(b)
        assert len(set(ids[i] for i in a)) == h
        assert len(set(ids[i] for i in b)) == ell
        # A group with s distinct labels has median cost sqrt(s*(s-1)).
        # Its squared sum of support vectors is s*(k-s)/(k-1).
        M2 = Q(4*m*m*(k-1), k)
        for s in (h, ell):
            U2 = Q(s*(k-s), k-1)
            if m > 64:
                assert 196*m*U2 <= 256*s*s
        assert m*m*ell*(ell-1) <= (ell//2)**2*M2
        assert h*h >= h*(h-1)  # matching length times sqrt(2) equals h
        paths = join(paths, list(zip(a[::2], a[1::2], strict=True)), b[-2:] if m % 2 else [])
        assert sorted(ids[i] for i in b) == sorted(v for p in paths for v in (p[0], p[-1]))
    tour, = paths
    assert len(tour) == len(set(tour)) == n
    assert all(tour[i] != tour[i-1] for i in range(n))


def projections():
    # For all labeled 3-by-4 rectangle instances up to 5 points, enumerate tours
    # both before and after mapping the rectangle to a line.
    corners = [(0, 0), (0, 3), (4, 0), (4, 3)]

    @lru_cache(None)
    def optimum(xs):
        return max(sum(isqrt(sqnorm(sub(p[i], p[i-1]))) for i in range(len(p)))
                   for p in permutations(xs))

    tested = adaptive = 0
    for n in range(3, 6):
        for xs in combinations_with_replacement(corners, n):
            before = optimum(xs)
            for a, b in product(range(-4, 5), repeat=2):
                ys = tuple((a*x+b*y,) for x, y in xs)
                after = optimum(ys)
                assert after == 2*median_cost([y[0] for y in ys])
                if all(16*sqnorm(sub(ys[i], ys[j])) <= 25*sqnorm(sub(xs[i], xs[j]))
                       for i in range(n) for j in range(i)):
                    assert 4*after <= 5*before
                    tested += 1
                # Direct star bound using the image of a fixed corner.
                assert after <= 2*sum(abs(y[0]) for y in ys)
                if before and after:
                    lengths = [(sum(isqrt(sqnorm(sub(xs[p[i]], xs[p[i-1]]))) for i in range(n)),
                                sum(abs(ys[p[i]][0]-ys[p[i-1]][0]) for i in range(n)))
                               for p in permutations(range(n))]
                    if (before, after) not in lengths:
                        adaptive += 1
    print(f"projection: {tested} all-pairs upper events, {adaptive} cases with disjoint optimal tour sets")
    assert adaptive > 0

    # A boundary case of the many-label proof. Send alternating basis vectors to ±1.
    # This map is deterministic. It tests the inequalities, not Gaussian probabilities.
    n, eps = 16384, Q(1, 4)
    assert n*eps**2 == 32**2
    S2, T2, U = n*(n-1), 2*n*n, 2*n
    assert n*n <= (1+eps/4)**2*S2  # projected star about image of barycenter
    assert U*U == 2*T2 and U*U >= (1-eps/4)**2*T2
    assert 4 > Q(25, 16)*2  # some distances violate the small-input cap
    print("basis projection: n=16384, epsilon=1/4, exact squared ratio 2, pair cap violated")


def constants():
    # Exact monotone envelopes for m >= 64.
    assert Q(65, 128) <= Q(25, 49)
    assert Q(16, 7)+8*Q(5, 7) == 8
    assert Q(3, 2)**2 > 2 > Q(4, 3)**2
    for m in range(65, 100001):
        q = (m+1)//2
        assert 49*q <= 25*m and 2*q - m == m % 2
        # 2/(sqrt(m)-1) <= 16/(7*sqrt(m)) iff sqrt(m) >= 8.
        assert 2*(m-q) >= m-1 and isqrt(m) >= 8
    print("constants: induction envelope and path counts m=65..100000")


if __name__ == "__main__":
    constants()
    forest_audit()
    line_cases()
    vector_cases()
    for n in (2, 4, 64, 66, 128, 130, 258, 514, 1026, 16384):
        simplex(n)
    print("basis: 10 complete path replays through n=16384, including odd residual counts")
    projections()
    print("PASS")
