"""verify_constructions.py -- checks the explicit assignments of the paper.

Usage:  python3 verify_constructions.py

Part 1 (upper bounds, Theorem on tripartite thresholds and the K_{1,1,3}
proposition).  For each explicit assignment on the fixed graph H the script
lists the images of all proper colourings, confirms admissibility (every image
has at least ell colours), computes the inclusion-minimal images, checks that
the completion given in the proof covers all of them, and computes the exact
covering number by an exhaustive recursion.

Part 2 (complete split graphs).  For small (g, u, m) it enumerates every
m-assignment of K_g v I_u with pairwise disjoint lists on I_u, and confirms that
the least number of images is binom(m, g+1) m^(u-1) and that, for g >= 1, the
minimisers are exactly the assignments giving every clique vertex one common
list equal to a list on I_u.

Part 3 (closed formulas).  Evaluates the top-level thresholds and the
generalized Ohba ranges of the conjecture of Cano et al. for small parameters.

Only the Python standard library is used; all arithmetic is exact.
The exit status is nonzero if any check fails.
"""
from itertools import combinations, product
from math import comb
import sys

FAIL = []


def check(cond, msg):
    print(("  ok    " if cond else "  FAIL  ") + msg)
    if not cond:
        FAIL.append(msg)


def multipartite(parts):
    lab = [p for p, size in enumerate(parts) for _ in range(size)]
    n = len(lab)
    return n, {(a, b) for a in range(n) for b in range(a + 1, n) if lab[a] != lab[b]}


def images(lists, edges):
    out = set()
    for ch in product(*lists):
        if all(ch[a] != ch[b] for a, b in edges):
            out.add(frozenset(ch))
    return out


def minimal(sets):
    return {T for T in sets if not any(S < T for S in sets)}


def cover_number(M, ell, limit):
    """least number of ell-sets covering every member of M (search up to limit)."""
    M = sorted(M, key=len)

    def dec(rest, j):
        if not rest:
            return True
        if j == 0:
            return False
        for C in combinations(sorted(rest[0]), ell):
            C = frozenset(C)
            if dec([T for T in rest if not C <= T], j - 1):
                return True
        return False

    forced = [T for T in M if len(T) == ell]
    other = [T for T in M if len(T) > ell]
    for j in range(limit - len(forced) + 1):
        if dec(other, j):
            return len(forced) + j
    return None


def case(name, parts, lists, ell, completion, theta):
    print(f"{name}: H = K_{{{','.join(map(str, parts))}}}, ell = {ell}")
    n, edges = multipartite(parts)
    assert len(lists) == n and all(len(L) == ell for L in lists)
    imgs = images(lists, edges)
    check(min(map(len, imgs)) >= ell, "admissible (every proper image has >= ell colours)")
    M = minimal(imgs)
    comp = {frozenset(C) for C in completion}
    check(all(len(C) == ell for C in comp), f"completion consists of {len(comp)} distinct {ell}-sets")
    check(all(any(C <= T for C in comp) for T in M), "completion covers every minimal image")
    c = cover_number(M, ell, theta)
    check(c == theta, f"exact covering number = {c} (claimed {theta})")


def part1():
    print("Part 1: explicit assignments")
    # T_3(1,3) <= 7
    A = {2, 3, 4}; B1 = {0, 1, 3}; B2 = {0, 1, 4}
    comp = [A] + [{x} | set(P) for x in (0, 1) for P in combinations(sorted(A), 2)]
    case("(a,b,j)=(1,3,3)", [1, 3], [A, B1, B2, A], 3, comp, 7)

    # T_3(2,2) <= 5 : matched pairs (u1,v1),(u2,v2) with palettes L1, L2
    L1, L2 = {1, 2, 3}, {4, 5, 6}
    comp = [{1} | set(Q) for Q in combinations(sorted(L2), 2)] + [{2, 3, 4}, {2, 3, 5}]
    case("(a,b,j)=(2,2,3)", [2, 2], [L1, L2, L1, L2], 3, comp, 5)

    # T_3(1,4) <= 4 : the four triples of a 4-set on the 4-part, a triple on the singleton
    Lam = [1, 2, 3, 4]
    tri = [set(t) for t in combinations(Lam, 3)]
    n, edges = multipartite([1, 4, 4])
    lists = [tri[0]] + tri + tri
    print("(a,b,j)=(1,4,3): K_{1,4,4} with lists from a 4-set")
    check(not images(lists, edges), "no proper colouring, so K_{1,4,4} is not 3-choosable")

    # T_4(1,4) <= 64
    E1, E2, E3, Y = {1, 2}, {3, 4}, {5, 6}, {7, 8, 9, 10}
    U = sorted(E1 | E2 | E3)
    good = [set(t) for t in combinations(U, 3) if len(set(t) & E3) <= 1]
    comp = [t | {y} for t in good for y in Y]
    case("(a,b,j)=(1,4,4)", [1, 4], [E1 | E2, E1 | E2, E1 | E3, E2 | E3, Y], 4, comp, 64)

    # T_4(2,3) <= 35
    y0 = 7
    forced = [set(Q) | set(Qp) for Q in combinations(sorted(E1 | E2), 2) if set(Q) & E2
              for Qp in combinations(sorted(Y), 2)]
    extra = [E1 | {e, y0} for e in E3] + [E1 | set(Qp) for Qp in combinations(sorted(Y - {y0}), 2)]
    case("(a,b,j)=(2,3,4)", [2, 3], [E1 | E2, Y, E1 | E2, E2 | E3, Y], 4, forced + extra, 35)

    # theta_4(K_{1,1,3}) <= 9
    S = [set(t) | {e} for e in E3 for t in combinations(sorted(E1 | E2), 3) if E1 <= set(t) or E2 <= set(t)]
    case("K_{1,1,3}, ell=4", [1, 1, 3], [E1 | E2, E1 | E2, E1 | E2, E1 | E3, E2 | E3], 4,
         [E1 | E2] + S, 9)


def split_images(g, lists_clique, lists_ind):
    """number of images of proper colourings of K_g v I_u."""
    out = set()
    for cc in product(*lists_clique):
        if len(set(cc)) < g:
            continue
        rest = [[x for x in L if x not in cc] for L in lists_ind]
        for ci in product(*rest):
            out.add(frozenset(cc) | frozenset(ci))
    return len(out)


def part2():
    print("Part 2: complete split graphs K_g v I_u, m-assignments, disjoint lists on I_u")
    for g, u, m in [(1, 1, 2), (1, 2, 2), (2, 1, 3), (1, 2, 3), (2, 2, 3), (1, 3, 2)]:
        ind = [list(range(i * m, (i + 1) * m)) for i in range(u)]
        universe = list(range(u * m + g * m))
        target = comb(m, g + 1) * m ** (u - 1)
        best, minimisers, characterised = None, 0, True
        for cl in product(list(combinations(universe, m)), repeat=g):
            r = split_images(g, [list(c) for c in cl], ind)
            if best is None or r < best:
                best, minimisers, characterised = r, 0, True
            if r == best:
                minimisers += 1
                common = len(set(cl)) == 1 and list(cl[0]) in ind
                characterised &= common
        check(best == target and characterised,
              f"(g,u,m)=({g},{u},{m}): least number of images {best} = binom(m,g+1) m^(u-1) = {target}; "
              f"{minimisers} minimisers, all with a common clique list equal to a list on I_u")


def part3():
    print("Part 3: closed formulas")
    split = lambda g, u: comb(g + u, g + 1) * (g + u) ** (u - 1)
    yue = lambda a, b: comb(a + b, 2) ** a * (a + b) ** (b - a)
    for b in range(1, 6):
        check(split(1, b) == yue(1, b), f"K_{{1,{b}}}: split formula {split(1, b)} = triangle-free formula")
    check([yue(1, 2), yue(1, 3), yue(2, 2), yue(1, 4), yue(2, 3)] == [9, 96, 36, 1250, 500],
          "top-level entries 9, 96, 36, 1250, 500 of the table")
    for s in range(0, 3):
        prev_hi = None
        for l in range(1, 5):
            lo = comb(l + s + 1, l) * (l + s + 1) ** (s + 1)
            hi = split(l, s + 2) - 1
            ok = lo == split(l - 1, s + 2) and lo <= hi and (prev_hi is None or lo == prev_hi + 1)
            check(ok, f"s={s}, l={l}: tau_s(s+2,b)=l exactly for {lo} <= b <= {hi} (consecutive ranges)")
            prev_hi = hi

if __name__ == "__main__":
    part1()
    part2()
    part3()
    print("ALL CHECKS PASSED" if not FAIL else f"{len(FAIL)} CHECK(S) FAILED")
    sys.exit(1 if FAIL else 0)
