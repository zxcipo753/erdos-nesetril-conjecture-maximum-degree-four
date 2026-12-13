"""Exact finite certificate for twenty strong colors at maximum degree four."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
from fractions import Fraction
import json
from math import comb, factorial, gcd, prod


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"))


def digest(value):
    return sha256(canonical(value).encode("ascii")).hexdigest()


def link(A, a, b):
    A[a].add(b)
    A[b].add(a)


def undo(A, a, b):
    A[a].remove(b)
    A[b].remove(a)


def graph(n, edges):
    A = [set() for _ in range(n)]
    for a, b in edges:
        need(0 <= a < n and 0 <= b < n and a != b, "simple endpoints")
        need(b not in A[a], "repeated edge")
        link(A, a, b)
    need(all(len(row) <= 4 for row in A), "maximum degree")
    return A


def host_edges(A):
    return [(a, b) for a, row in enumerate(A) for b in row if a < b]


def line_square(n, edges):
    """Build the whole square by closed line neighborhoods, using integer masks."""
    star = [0] * n
    for i, (a, b) in enumerate(edges):
        star[a] |= 1 << i
        star[b] |= 1 << i
    near = [star[a] | star[b] for a, b in edges]
    two = [0] * n
    for i, (a, b) in enumerate(edges):
        two[a] |= near[i]
        two[b] |= near[i]
    return [(two[a] | two[b]) ^ (1 << i) for i, (a, b) in enumerate(edges)]


def linked(A, a, b, x, y):
    return (a == x or a == y or b == x or b == y or x in A[a] or
            y in A[a] or x in A[b] or y in A[b])


def validate_marking(A, red, bound):
    """Recheck every completed instance independently of incremental pruning."""
    n = len(A)
    edges = host_edges(A)
    need(graph(n, edges) == A, "symmetric host")
    mark = {(min(a, b), max(a, b)) for a, b in red}
    need(len(mark) == len(red) and mark.issubset(edges), "red edge set")
    degrees = Counter(v for edge in red for v in edge)
    need(max(degrees.values()) == bound, "maximum red degree")
    need(all(not A[a] & A[b] for a, b in red), "triangular red edge")
    J = line_square(n, edges)
    selected = [i for i, e in enumerate(edges) if e in mark]
    full = sum(1 << i for i in selected)
    need(all((J[i] | (1 << i)) & full == full for i in selected),
         "missing red conflict")
    # Each unordered opposite pair with two common neighbors identifies a
    # square. Select just the pair containing its smallest vertex.
    squares = [[0] * n for _ in range(n)]
    for x, y in combinations(range(n), 2):
        common = A[x] & A[y]
        if len(common) < 2:
            continue
        need(len(common) == 2, "three common neighbors")
        u, v = common
        if x < u and x < v:
            for a in (x, y):
                for b in (u, v):
                    squares[a][b] += 1
                    squares[b][a] += 1
    profile = []
    for i in selected:
        a, b = edges[i]
        s = squares[a][b]
        need(s == sum(len(A[x] & A[b]) - 1 for x in A[a] if x != b),
             "square incidence identity")
        need(bin(J[i]).count("1") <= 24 - s, "conflict degree loss")
        profile.append(s)
    return tuple(sorted(profile))


SCALE = 2520


def scaled_weight(profile):
    need(all(0 <= s <= 3 and SCALE % (6 + s) == 0 for s in profile),
         "reciprocal denominator")
    w = sum(SCALE // (6 + s) for s in profile)
    need(5 * w <= 8 * SCALE, "weighted clique inequality")
    return w


def fraction(w):
    g = gcd(w, SCALE)
    return [w // g, SCALE // g]


def equality_example(claim=55):
    # Root 0, neighbors 1 and rows 2,3,4. Additional triples P and Q.
    red = [(0, i) for i in ROWS]
    edges = red[:]
    for i in range(3):
        p, q = 5 + i, 8 + i
        selected = [(1, p), (q, 2 + (i + 1) % 3), (p, q)]
        edges.extend(selected + [(2 + i, p), (2 + (i + 2) % 3, q), (p, 8 + (i + 1) % 3)])
        red.extend(selected)
    hits = validate_marking(graph(11, edges), red, 4)
    value = fraction(scaled_weight(hits))
    need(hits == (2,) * 6 + (3,) * 7 and value == [claim, 36], "thirteen-edge equality")
    return {"profile": hits, "weight": value}


def after_exclusions(A):
    # Additional check only. This condition never prunes the main search.
    for row in A:
        for i, j, k in combinations(row, 3):
            if len(A[i] & A[j]) > 1 and len(A[i] & A[k]) > 1 and len(A[j] & A[k]) > 1:
                return False
    tri = {i for i, row in enumerate(A) if any(A[j] & row for j in row)}
    for i, row in enumerate(A):
        if i in tri:
            if sum(len(A[j] & row) for j in row) > 2:
                return False
            if any(len(row & A[j]) >= 2 for j in range(len(A)) if i != j):
                return False
        elif len(row & tri) >= 2:
            return False
    return True


def record(A, red, r, tally, nodes):
    hits = validate_marking(A, red, r)
    scaled_weight(hits)
    tally[hits] += 1
    if after_exclusions(A):
        need(len(red) <= 10 and hits.count(0) <= 7, "analytic clique check")
        nodes[-1] += 1


def admissible(A, R, a, b):
    """A new host edge. R lists the currently marked neighbors."""
    if len(A[a]) >= 4 or len(A[b]) >= 4:
        return False
    if A[a] & R[b] or A[b] & R[a]:
        return False
    for x in A[a]:
        if len(A[x] & A[b]) >= 2:
            return False
    for y in A[b]:
        if len(A[y] & A[a]) >= 2:
            return False
    return True


def fill_links(A, R, red, r, tally, nodes):
    # At each step satisfy one still unlinked pair by one of its four joins.
    # In the linear case an available incidence can reach at most two reds.
    q = len(red)
    todo = [(i, j) for i, j in combinations(range(q), 2)
            if not linked(A, *red[i], *red[j])]

    def visit(missing):
        nodes[0] += 1
        if not missing:
            record(A, red, r, tally, nodes)
            return
        if r == 2:
            room = [8 - len(A[x]) - len(A[y]) for x, y in red]
            pending = [0] * q
            for u, v in missing:
                pending[u] += 1
                pending[v] += 1
            i = max(range(q), key=lambda a: pending[a] - 2 * room[a])
            if pending[i] > 2 * room[i]:
                return
            if pending[i]:
                j = min((u + v - i for u, v in missing if i == u or i == v),
                        key=lambda a: room[a])
                if room[j] == 0:
                    return
            else:
                i, j = missing[0]
        else:
            i, j = missing[0]
        for a in red[i]:
            for b in red[j]:
                if admissible(A, R, a, b):
                    link(A, a, b)
                    # A previously missing pair is satisfied exactly when
                    # the new edge joins its two endpoint sets.
                    visit([(u, v) for u, v in missing if not
                           ((a in red[u] and b in red[v]) or
                            (a in red[v] and b in red[u]))])
                    undo(A, a, b)

    visit(todo)


def shapes(q, least=0):
    """Parts 2k (path) and 2k+1 (cycle) each account for k marked edges."""
    if q == 0:
        yield ()
        return
    for code in range(max(2, least), 2 * q + 2):
        k, cycle = divmod(code, 2)
        if cycle and k < 4:
            continue
        for rest in shapes(q - k, code):
            yield (code,) + rest


def linear_start(shape):
    red = []
    n = 0
    for code in reversed(shape):
        k, cycle = divmod(code, 2)
        size = k + 1 - cycle
        red.extend((n + i, n + (i + 1) % size) for i in range(k))
        n += size
    return n, red


def linear_cases():
    tally = Counter()
    details = {}
    for q in (10, 11):
        nodes = [0, 0]
        count = 0
        for shape in shapes(q):
            n, red = linear_start(shape)
            need(len(red) == q, "linear size")
            A, R = graph(n, red), graph(n, red)
            if max(map(len, R)) == 2:
                fill_links(A, R, red, 2, tally, nodes)
            count += 1
        details[str(q)] = [count, nodes[0], nodes[-1]]
    need(all(len(p) == 10 for p in tally), "linear eleven-edge exclusion")
    return tally, details


ROWS = (1, 2, 3, 4)


def boards(r):
    """Take the least set of double columns under the spoke-preserving group."""
    pairs = tuple(combinations(ROWS, 2))
    perms = [(0,) + p for p in permutations(ROWS) if max(p[:r]) == r]
    for mask in range(64):
        double = tuple(edge for i, edge in enumerate(pairs) if mask & (1 << i))
        orbit = {tuple(sorted((min(p[i], p[j]), max(p[i], p[j]))
                              for i, j in double)) for p in perms}
        if double == min(orbit):
            columns = list(double)
            for x in ROWS:
                columns.extend([(x,)] * (3 - sum(x in h for h in double)))
            yield columns, len(orbit)


def star_search(r, columns, tally, nodes):
    n = 5 + len(columns)
    rows = set(ROWS[:r])
    spokes = [(0, i) for i in ROWS]
    inc = [(i, j) for j, column in enumerate(columns, 5) for i in column]
    A = graph(n, spokes + inc)
    red = spokes[:r]
    R = graph(n, red)
    need(all(len(A[i]) == 4 for i in range(5)), "saturated frame")
    possible = list(inc)
    for i, j in combinations(range(5, n), 2):
        if rows <= A[i] | A[j] and not (A[i] & A[j]):
            possible.append((i, j))

    def choose(start):
        nodes[1] += 1
        if len(red) >= 10:
            fill_links(A, R, red, r, tally, nodes)
        for pos in range(start, len(possible)):
            if len(red) + len(possible) - pos < 10:
                break
            a, b = possible[pos]
            if len(R[a]) >= r or len(R[b]) >= r or A[a] & A[b]:
                continue
            added = []
            if b not in A[a]:
                if not admissible(A, R, a, b):
                    continue
                link(A, a, b)
                added.append((a, b))
            link(R, a, b)
            good = True
            if a < 5:
                # Only row-column incidences have been considered so far.
                # All other potential links use a saturated endpoint.
                for j in range(r, len(red)):
                    x, y = red[j]
                    if not linked(A, a, b, x, y):
                        if not admissible(A, R, b, y):
                            good = False
                            break
                        link(A, b, y)
                        added.append((b, y))
            if good:
                red.append((a, b))
                choose(pos + 1)
                red.pop()
            undo(R, a, b)
            for x, y in added:
                undo(A, x, y)

    choose(0)


def star_cases(r):
    tally = Counter()
    nodes = [0, 0, 0]
    coverage = count = 0
    for columns, orbit in boards(r):
        coverage += orbit
        count += 1
        star_search(r, columns, tally, nodes)
    need(coverage == 64, "row symmetry coverage")
    return tally, [count, coverage, nodes[1], nodes[0], nodes[-1]]


def summarize(tally, details):
    histogram = []
    by_size = {}
    for p, n in sorted(tally.items()):
        histogram.append([p, n])
        q = str(len(p))
        v = by_size.setdefault(q, [0, 0, 0])
        v[0] += n
        v[1] += 1
        v[2] = max(v[2], scaled_weight(p))
    for v in by_size.values():
        v[2] = fraction(v[2])
    return {"sizes": by_size, "coverage": details,
            "profiles_sha256": digest(histogram)}


def weight_budget(size=10, full=7):
    # Maximize the sum over all remaining clique degree profiles.
    best = 0
    count = 0
    for q in range(1, size + 1):
        for profile in combinations_with_replacement(range(20, 25), q):
            if profile.count(24) <= full:
                w = sum(SCALE // (30 - d) for d in profile)
                best = max(w, best)
                count += 1
    need(5 * best <= 8 * SCALE, "analytic reciprocal cutoff")
    diff = 8 * SCALE // 5 - best
    need(diff > 0 and fraction(diff) == [1, 210], "strict weight margin")
    return {"profiles": count, "maximum": fraction(best), "gap": fraction(diff)}


def partition_budget(tight_base=30, tree_credit=1, path_gain=2, shift=1):
    # Local integer inequalities. The unbounded path argument is analytic.
    counts = Counter()
    for extra in range(5):
        for positions in combinations_with_replacement(range(10), extra):
            degrees = [2] * 10
            for i in positions:
                degrees[i] += 1
            d = sum(degrees)
            need(degrees.count(2) >= tight_base - d >= 6, "tight count")
            counts[d] += 1
    exchanges = 0
    for m in range(23):
        for new_trees in range(m + 2):
            old_min = tree_credit if new_trees > m else 0
            change = (-m + new_trees - old_min, -m)
            need(change <= (0, 0) and (m == 0 or change < (0, 0)),
                 "tight exchange objective")
            exchanges += 1
    transfers = 0
    for r in range(2, 24, 2):
        for i in range(r):
            pieces = (i, r - i - 1)
            lost_edges = sum(s > 0 for s in pieces)
            new_even = sum(s > 0 and s % 2 == 0 for s in pieces)
            saving = lost_edges + 1 - new_even
            need(saving == path_gain, "moving path deletion")
            for d in range(25):
                # d contacts with d distinct even paths, creating one odd tree.
                need(d - d - saving < 0, "strict transfer saving")
                transfers += 1
    # Coefficients of a formal affine expression in total path order.
    lower = (1, shift)
    upper = (1, 0)
    need(lower[0] == upper[0] and lower[1] > upper[1], "initial hole surplus")
    return {"holes": dict(counts), "exchanges": exchanges, "transfers": transfers}


def path_cover(numerator=8, denominator=5, repeats=2):
    # r = 4 + 2u. Multiply r - (r+1)*cap/repeats by repeats*denominator.
    constant = 4 * repeats * denominator - 5 * numerator
    slope = 2 * (repeats * denominator - numerator)
    need(numerator <= 2 * denominator, "edge support capacity")
    need(constant >= 0 and slope >= 0, "odd cycle support capacity")
    return [constant, slope]


def rotation_checks(min_seen=2, adjacent=True):
    tested = 0
    for n in (5, 7, 9, 11):
        C = set(range(n))
        contacts = {}
        for i in C:
            occupied = C - {i}
            tips = {(i - 1) % n, (i + 1) % n}
            kept = []
            for x in (tips, tips | {i}):
                need(x & occupied == tips, "endpoints of path")
                if all(len(x - {u}) >= min_seen for u in C):
                    kept.append(x)
            need(kept == [tips | {i}], "forced third contact")
            contacts[i] = kept[0]
        for i in C:
            for j in (i, (i + 1) % n):
                # x outside, center i. y is the other outside vertex at j.
                path = C - {j}
                seen = contacts[i] & path
                reduced = min(len(seen - {u}) for u in path)
                need(reduced == 1 and reduced + int(adjacent) >= 2,
                     "adjacency of consecutive classes")
                tested += 1
    return tested


def bipartition(A, S):
    """Return the two-coloring and the components, or None on an odd cycle."""
    colors = {}
    parts = []
    for root in sorted(S):
        if root in colors:
            continue
        colors[root] = 0
        queue = [root]
        for i in queue:
            for j in A[i] & S:
                if j in colors:
                    if colors[j] == colors[i]:
                        return None
                else:
                    colors[j] = 1 - colors[i]
                    queue.append(j)
        parts.append(frozenset(queue))
    return colors, parts


def objective(A, hole, B):
    need(sum(map(len, B)) == len(A) - 1 and
         set().union(*B) == set(range(len(A))) - {hole}, "state membership")
    edges = trees = 0
    for group in B:
        info = bipartition(A, group)
        need(info is not None, "state bipartiteness")
        for component in info[1]:
            size = len(component)
            e = sum(len(A[i] & component) for i in component) // 2
            edges += e
            trees += int(size % 2 == 0 and e == size - 1)
    return edges + trees, edges


def materialize(owners, positions):
    B = [set() for _ in range(10)]
    for label, group in enumerate(owners):
        B[group].update(positions[label])
    return B


def one_tree(A, start, initial, stats):
    """Execute one search from the constructive proof on an explicit input."""
    cost = objective(A, start, initial)
    original, owners = [], []
    for i, group in enumerate(initial):
        for part in bipartition(A, group)[1]:
            original.append(part)
            owners.append(i)
    nodes = [(start, original)]
    holes = set()
    witnesses, tests = {}, {}
    for hole, parts in nodes:
        need(hole not in holes, "distinct test holes")
        holes.add(hole)
        stats["nodes"] += 1
        B = materialize(owners, parts)
        need(objective(A, hole, B) == cost, "rotation preserves cost")
        for i, group in enumerate(B):
            if bipartition(A, group | {hole}) is not None:
                B[i].add(hole)
                return "color", None, B
        tight = 0
        for i, group in enumerate(B):
            neighbors = A[hole] & group
            need(len(neighbors) >= 2, "blocked group size")
            if len(neighbors) > 2:
                continue
            tight += 1
            p = next(j for j, part in enumerate(parts) if neighbors <= part)
            cycle = parts[p] | {hole}
            # Follow degree-two vertices until we return or hit a surplus.
            prev, u = hole, min(neighbors)
            while u != hole and len(A[u] & cycle) == 2:
                prev, u = u, next(iter((A[u] & cycle) - {prev}))
            if u != hole:
                B[i] = (group | {hole}) - {u}
                need(objective(A, u, B) < cost, "exchange descent")
                return "exchange", u, B
            need(len(cycle) % 2 == 1 and all(len(A[v] & cycle) == 2 for v in cycle),
                 "isolated odd cycle")
            if p not in tests:
                need(parts[p] == original[p], "first use of path")
                witnesses[p] = cycle
                tests[p] = {}
                for v in sorted(parts[p]):
                    child = parts[:]
                    child[p] = cycle - {v}
                    nodes.append((v, child))
            tests[p][hole] = parts
        need(tight >= 30 - len(A[hole]), "test multiplicity")
    need(len(holes) == 1 + sum(len(original[p]) for p in tests), "test tree size")
    # Test the common superset property once per node. Two sets of
    # order r inside the same (r+1)-set differ by at most one replacement.
    for _, parts in nodes:
        for j, part in enumerate(parts):
            if j in witnesses:
                need(part < witnesses[j] and len(part) + 1 == len(witnesses[j]),
                     "witness occupancy")
            else:
                need(part == original[j], "stationary component")
    for p, states in tests.items():
        i = owners[p]
        for x, before in states.items():
            for y, parts in states.items():
                if x == y or x in parts[p]:
                    continue
                contact = A[x] & (parts[p] | {y})
                need(contact and len(parts[p] - before[p]) <= 1, "one replacement")
                if len(contact) < 3:
                    # Drop one neighbor of x, then insert x in this group.
                    u = min(contact)
                    B = materialize(owners, parts)
                    j = next(k for k, S in enumerate(B) if x in S)
                    need(i != j, "transfer source")
                    B[j].remove(x)
                    B[i].add(y)
                    B[i].remove(u)
                    B[i].add(x)
                    need(objective(A, u, B)[0] == cost[0] - 2, "transfer descent")
                    return "transfer", u, B
    heavy = False
    for p, states in tests.items():
        C = witnesses[p]
        if len(C) == 3:
            cliques = [set(states)]
        else:
            Y = {v: {v} for v in C}
            for x in set(states) - C:
                stats["outside"] += 1
                center, = C - states[x][p]
                need(A[x] & C == (A[center] & C) | {center}, "three contacts")
                Y[center].add(x)
            cliques = [Y[u] | Y[v] for u, v in combinations(C, 2) if v in A[u]]
        for clique in cliques:
            need(all(v in A[u] for u, v in combinations(clique, 2)), "support clique")
            if sum(Fraction(1, 30 - len(A[u])) for u in clique) > Fraction(8, 5):
                heavy = True
    need(heavy, "weight contradiction")
    return "clique", None, None


def run_search(A, groups):
    need(all(len(row) <= 24 and i not in row and all(i in A[v] for v in row)
             for i, row in enumerate(A)), "partition example graph")
    stats = Counter()
    hole = 0
    for _ in range((13 * len(A) + 1) ** 2):
        action, hole, groups = one_tree(A, hole, groups, stats)
        stats[action] += 1
        if action == "color":
            colors = {}
            for i, group in enumerate(groups):
                for v, c in bipartition(A, group)[0].items():
                    colors[v] = 2 * i + c
            need(len(colors) == len(A) and all(colors[i] != colors[j]
                 for i, row in enumerate(A) for j in row), "search output coloring")
            return dict(stats)
        if action == "clique":
            return dict(stats)
    raise RuntimeError("search length")


def rotation_example(remove):
    # Five local cliques of order 19, each with a distinguished pair.
    # The five pairs are completely joined to cyclically consecutive pairs.
    A = [set() for _ in range(110)]
    B = [set(range(1, 5))] + [set() for _ in range(9)]
    centers = []
    for i in range(5):
        block = list(range(5 + 18 * i, 23 + 18 * i))
        guard = [95 + 3 * i + j for j in range(3)]
        centers.append((i, block[2 * i]))
        for u, v in combinations([i] + block, 2):
            link(A, u, v)
        for v in block:
            if v != centers[-1][1]:
                for w in guard:
                    link(A, v, w)
        link(A, guard[0], guard[1])
        link(A, guard[1], guard[2])
        B[0].update(guard)
        for j, v in enumerate(block):
            B[1 + j // 2].add(v)
    for i in range(5):
        for x, y in product(centers[i - 1], centers[i]):
            link(A, x, y)
    if remove:
        undo(A, centers[0][1], centers[1][1])
    return A, B


def trace_checks(omit=False, restore=False):
    first = run_search(*rotation_example(omit))
    need(first.get("outside") == 5 and first.get("clique") == 1 and first["nodes"] == 95,
         "five outside positions")
    second = run_search(*rotation_example(not restore))
    need(second.get("transfer") == 1 and second.get("color") == 1, "missing join transfer")
    # Five cyclically consecutive cliques, of sizes 9,8,8,8,8.
    A = [{j for j in range(41) if i != j and (i - j) % 5 in (0, 1, 4)}
         for i in range(41)]
    available = [list(range(i + 5 * int(i == 0), 41, 5)) for i in range(5)]
    B = [{available[i].pop() for i in range(5) if i != k // 2} for k in range(10)]
    third = run_search(A, B)
    need(third.get("exchange") == 10 and third.get("clique") == 1, "surplus exchanges")
    return [first, second, third, insertion_check()]


def insertion_check(expected=2):
    A = [set(range(21)) - {i} for i in range(21)]
    undo(A, 1, 3)
    last = run_search(A, [{2 * i + 1, 2 * i + 2} for i in range(10)])
    need(last["nodes"] == expected and last.get("color") == 1, "absorption after rotation")
    return last


def exchange_checks(tie_break=True):
    # Connected bipartite components through order six, up to relabeling.
    # Put the two neighbors of 0 first on opposite shores of the component.
    tested = ties = 0
    for n in range(2, 7):
        S = set(range(1, n + 1))
        for a in range(1, n // 2 + 1):
            contacts = (1, a + 1)
            cross = tuple(product(range(1, a + 1), range(a + 1, n + 1)))
            for mask in range(1 << len(cross)):
                if bin(mask).count("1") < n - 1:
                    continue
                A = [set() for _ in range(n + 1)]
                for i in indices(mask):
                    link(A, *cross[i])
                if len(bipartition(A, S)[1]) != 1:
                    continue
                for x in contacts:
                    link(A, 0, x)
                old = objective(A, 0, [S])
                for u in contacts:
                    new = objective(A, u, [(S - {u}) | {0}])
                    m = len(A[u]) - 2
                    need(new[1] == old[1] - m and new[0] <= old[0], "exchange count")
                    strict = new < old if tie_break else new[0] < old[0]
                    need(strict if m else new == old, "exchange secondary coordinate")
                    tested += 1
                    ties += int(m > 0 and new[0] == old[0])
    return [tested, ties]


def transfer_checks(extra=False):
    # Recompute the objective before and after a transfer to d separate paths.
    tested = 0
    for r, x in ((2, 1), (4, 1), (6, 3)):
        for d in range(24 if x == 1 else 23):
            lengths = [4 + 2 * (j % 3) for j in range(d)]
            A = [set() for _ in range(1 + r + sum(lengths))]
            source = set(range(1, r + 1))
            target = set(range(1 + r, len(A)))
            for i in range(1, r):
                link(A, i, i + 1)
            start = r + 1
            for j, length in enumerate(lengths):
                for v in range(start, start + length - 1):
                    link(A, v, v + 1)
                link(A, x, start + j % 2)
                if extra and d == 2:
                    link(A, x, start + 2 + j % 2)
                start += length
            old = objective(A, 0, [source, target])
            new = objective(A, 0, [source - {x}, target | {x}])
            need(new[0] == old[0] - 2, "transfer contact credit")
            tested += 1
    return tested


def incidence_insertion(move=False):
    E = levi(13, (0, 1, 3, 9))
    A = graph(26, E)
    J = line_square(26, E)
    N = [set(indices(mask)) for mask in J]
    need(all(len(row) == 24 for row in N), "incidence conflict degrees")
    idx = {e: i for i, e in enumerate(E)}
    x, y = E[0]
    B = []
    for a, b in ((x, y), (y, x)):
        spare = []
        for v in sorted(A[a] - {b}):
            f, g, h = sorted(idx[pair(v, w)] for w in A[v] - {a})
            B.append({idx[pair(a, v)], f})
            spare.append({g, h})
        B.extend((spare[0] | spare[1], spare[2]))
    need(set().union(*B) == N[0], "six rim stars")
    for i in sorted(set(range(len(E))) - N[0] - {0}):
        for S in B:
            if bipartition(N, S | {i}) is not None:
                S.add(i)
                break
        else:
            raise RuntimeError("incidence group assignment")
    if move:
        v = min(B[0])
        B[0].remove(v)
        B[7].add(v)
    cost = objective(N, 0, B)
    need(all(bipartition(N, S | {0}) is None for S in B), "blocked incidence insertion")
    stats = run_search(N, B)
    need(stats == {"nodes": 2, "exchange": 1, "color": 1}, "incidence exchange")
    return [cost, stats]


def triangle_bounds(size=6, cap=20):
    need(cap - size - 2 * 6 >= 2, "triangle list floor")
    need(size + 3 * 6 > cap, "triangle equality exclusion")
    # Equality in the rim count for a spoke at a triangle.
    upper = (2, 2, 4, 4, 4, 4)
    need(sum(upper) == cap and all(sum(upper) - t < cap for t in (1, 2, 3, 4)),
         "triangular rim saturation")
    return [cap - size - 12, size + 18, sum(upper)]


def hub_lists(rows, common, a, star_overlap, end_bound=12):
    """Worst union sizes for all nonempty subfamilies of hub-edge lists."""
    ends = 2 if rows == 3 else 0
    if ends:
        need(20 - a - end_bound >= 2, "fresh end colors")
    cases = 0
    margins = []
    for mask in range(1, 1 << (2 * rows)):
        take = [(mask >> (2 * i)) & 3 for i in range(rows)]
        number = bin(mask).count("1")
        full_row = 3 in take
        all_pairs = number == 2 * rows
        # One chosen list gives a bound using its two terminal stars.
        # A complete row allows just the overlap of the end stars.
        # Use C only when we have such a bound in EVERY row, or when
        # there are no end stars and every row is represented.
        if ends:
            term = common if all_pairs else 6
            exterior = star_overlap if full_row else 3
        else:
            term = common if all(take) else 6
            exterior = 0
        lower = 20 - a - ends - term - exterior
        if rows == 4:
            need(lower >= number, "four-row Hall bound")
        elif star_overlap == 0:
            need(lower >= number, "disjoint star Hall bound")
        else:
            need(lower >= number, "adjacent end Hall bound")
        if all_pairs:
            margins.append(lower - number)
        cases += 1
    return cases, min(margins)


def share_six(remaining=6, first_palette=14):
    # All top colors lie in the same six-element set.
    first = []
    mates = []
    others = []
    for s in range(4):
        L = first_palette - 3 * (3 - s)
        first.append(Fraction(L, 2 + s))
        mates.append(Fraction(L - 1, 1 + s))
        others.append(Fraction(L - 1, 2 + s))
    need(6 * min(first) > first_palette, "six-color first repeat")
    value = 2 * min(mates) + (remaining - 2) * min(others)
    need(value > first_palette - 1, "six-color second repeat")
    return [[f.numerator, f.denominator] for f in (min(first), min(mates), min(others))]


def terminal_patterns(rows):
    """All identifications of 2*rows terminals, up to terminal relabeling."""
    names = []

    def extend(used):
        if len(names) == 2 * rows:
            yield tuple(names)
            return
        for v in range(used + 1):
            if len(names) % 2 and names[-1] == v:
                continue
            if names.count(v) >= 4:
                continue
            names.append(v)
            yield from extend(max(used, v + 1))
            names.pop()

    yield from extend(0)


def hub_graph(rows, names):
    # The first eight edges are precisely the ones incident to the hubs.
    first = 2 + rows
    z = first + max(names) + 1
    stars = [(u, 2 + i) for i in range(rows) for u in (0, 1)]
    if rows == 3:
        stars += [(0, z), (1, z + 1)]
    spokes = [(2 + i // 2, first + v) for i, v in enumerate(names)]
    return z + (2 if rows == 3 else 0), stars + spokes


def terminal_checks(rows, common, minimize=True):
    tested = admitted = 0
    for names in terminal_patterns(rows):
        n, edges = hub_graph(rows, names)
        A = graph(n, edges)
        tested += 1
        R = range(2, rows + 2)
        if minimize and rows == 4 and any(len(A[i] & A[j]) == 3
                                          for i, j in combinations(R, 2)):
            continue
        if any(sum(4 - len(A[x]) for x in A[i] - {0, 1}) < common for i in R):
            continue
        need(len(set(names)) == 2 * rows, "distinct terminals for repetition")
        admitted += 1
    need(admitted == 1, "unshared terminals represented")
    return [tested, admitted]


def hub_conflicts(rows, loss=0):
    n, E = hub_graph(rows, tuple(range(2 * rows)))
    x = E[8][1]
    others = [v for i, v in E[10:]]
    cases = 0
    for s in range(4):
        for ends in combinations(others, s):
            edges = E + [(x, y) for y in ends]
            graph(n, edges)
            J = line_square(n, edges)
            need(J[8] & 255 == 255, "eight hub conflicts")
            mates = sum((J[8] >> j) & 1 for j in range(8, len(E)))
            need(mates == 1 + s + loss, "spoke conflict count")
            cases += 1
    return cases


def share_five(rows=4, extra=0):
    ratios = []
    for s in range(4):
        L = 20 - 6 - 3 * (3 - s) - (1 + extra) * s
        ratios.append(Fraction(L, 2 + s))
    need(min(ratios) > 2, "five-color terminal saving")
    need(2 * rows * min(ratios) > 15, "four-row repetition")
    q = min(ratios)
    return [q.numerator, q.denominator]


def hub_checks():
    cases = []
    for c in range(7):
        for overlap in (0, 1):
            cases.append(hub_lists(3, c, 6 - int(c == 6), overlap))
        cases.append(hub_lists(4, c, 8 - max(0, c - 4), 0))
    patterns = [terminal_checks(k, c) for k, c in ((3, 6), (4, 5), (4, 6))]
    return {"hall_subfamilies": sum(c for c, _ in cases),
            "hall_final_slack": min(d for _, d in cases),
            "six_ratios": share_six(), "five_ratio": share_five(),
            "terminal_partitions": patterns,
            "spoke_checks": sum(hub_conflicts(k) for k in (3, 4))}


def patch_hall(sizes, overlap=0):
    """After greedy reuse, opposite pairs still present have disjoint lists."""
    pairs = [(4, 5), (6, 7), (8, 9)]
    cases = 0
    for t in range(4):
        for chosen in combinations(pairs, t):
            deleted = {x for pair in chosen for x in pair}
            left = sorted(set(range(10)) - deleted)
            for count in range(1, len(left) + 1):
                for sub in combinations(left, count):
                    available = max(sizes[i] - t for i in sub)
                    for i, j in pairs:
                        if i in sub and j in sub:
                            available = max(available, sizes[i] + sizes[j] - 2 * t - overlap)
                    if count <= 7 - t:
                        need(available >= count, "three-square small subfamily")
                    else:
                        need(available >= count, "opposite pair Hall bound")
                    cases += 1
    return cases


def claim_coverage(r, tally, details):
    sizes = {
        2: {"10": [849, 14, [121, 84]]},
        3: {"10": [4242, 59, [79, 56]], "11": [402, 14, [359, 252]],
            "12": [20, 4, [3, 2]]},
        4: {"10": [3734, 66, [31, 21]], "11": [1268, 29, [92, 63]],
            "12": [210, 11, [127, 84]], "13": [8, 1, [55, 36]]},
    }
    data = summarize(tally, details)
    if r == 2:
        need(details["10"][0] == 77 and details["11"][0] == 110,
             "linear component multisets")
    else:
        need(details[0] == {3: 20, 4: 11}[r] and details[1] == 64,
             "star board count")
    filtered = sum(v[-1] for v in details.values()) if r == 2 else details[-1]
    need(filtered == {2: 0, 3: 36, 4: 142}[r], "filtered clique count")
    need(data["sizes"] == sizes[r], "table for red degree " + str(r))
    return data


def normalize(edges):
    return tuple(sorted((min(a, b), max(a, b)) for a, b in edges))


def blowup():
    return normalize((2 * i + a, 2 * ((i + 1) % 5) + b)
                     for i in range(5) for a, b in product(range(2), repeat=2))


def extremal(edges):
    A = graph(10, edges)
    need(all(len(r) == 4 for r in A), "extremal quartic degrees")
    J = line_square(10, edges)
    need(len(J) == 20 and all(bin(x).count("1") == 19 for x in J),
         "twenty-clique witness")
    return len(J)


def verify_colors(J, colors):
    need(len(J) == len(colors), "assignment length")
    classes = [0] * 20
    for i, c in enumerate(colors):
        need(0 <= c < 20, "palette range")
        need(not (classes[c] & J[i]), "strong coloring conflict")
        classes[c] |= 1 << i


def first_fit(J):
    classes = [0] * 20
    colors = []
    for i, N in enumerate(J):
        for c, occupied in enumerate(classes):
            if not occupied & N:
                classes[c] |= 1 << i
                colors.append(c)
                break
        else:
            raise RuntimeError("first-fit supply")
    verify_colors(J, colors)
    return colors


def saturation(J):
    """Produce a witness, then check it independently of the choices."""
    n = len(J)
    scale = n + 1
    ranking = [scale * bin(row).count("1") - i for i, row in enumerate(J)]
    used = [0] * n
    left = (1 << n) - 1
    colors = [-1] * n
    while left:
        best = max(ranking)
        i = ranking.index(best)
        ranking[i] = -scale
        left ^= 1 << i
        color = (used[i] + 1) & ~used[i]
        colors[i] = color.bit_length() - 1
        N = J[i] & left
        while N:
            j = N & -N
            N -= j
            v = j.bit_length() - 1
            if not (used[v] & color):
                used[v] |= color
                ranking[v] += scale * scale
    verify_colors(J, colors)
    return colors


def girth(adj):
    if any(row & adj[v] for row in adj for v in row):
        return 3
    if any(len(u & v) >= 2 for u, v in combinations(adj, 2)):
        return 4
    n = len(adj)
    best = n + 1
    for s in range(n):
        dist = {s: 0}
        queue = [(s, -1)]
        for v, parent in queue:
            if 2 * dist[v] >= best:
                continue
            for w in adj[v]:
                if w == parent:
                    continue
                if w in dist:
                    best = min(best, dist[v] + dist[w] + 1)
                else:
                    dist[w] = dist[v] + 1
                    queue.append((w, v))
    return best


def circulant(n, a, b):
    return normalize((i, (i + t) % n) for i in range(n) for t in (a, b))


def rose(r, a, b):
    return normalize((i + x * r, (i + d) % r + y * r) for i in range(r)
                     for x, y, d in ((0, 0, 1), (1, 1, b), (0, 1, 0), (0, 1, a)))


def levi(r, shifts):
    return normalize((i, r + (i + d) % r) for i in range(r) for d in shifts)


def petersen(r, step):
    return normalize((i + x * r, (i + d) % r + y * r)
                     for i in range(r) for x, y, d in ((0, 0, 1), (1, 1, step), (0, 1, 0)))


def complete_petersen():
    E = petersen(5, 2)

    def match(remaining, added):
        if not remaining:
            yield normalize(E + tuple(added))
            return
        v = remaining[0]
        for u in remaining[1:]:
            if (v, u) not in E:
                unused = [w for w in remaining[1:] if w != u]
                yield from match(unused, added + [(v, u)])

    yield from match(list(range(10)), [])


def semidirect(a, b):
    # C7 semidirect C3, where the action multiplies by 2.
    x, y = divmod(a, 3)
    w, z = divmod(b, 3)
    return 3 * ((x + pow(2, y, 7) * w) % 7) + (y + z) % 3


def added_families():
    for E in complete_petersen():
        yield "petersen_factor", 10, E
    for r in range(5, 11):
        for step in range(1, (r + 1) // 2):
            F = petersen(r, step)
            E = [(i, j) for i, j in combinations(range(len(F)), 2) if set(F[i]) & set(F[j])]
            yield "petersen_line", len(F), normalize(E)
    reps = [a for a in range(1, 21) if not any(semidirect(a, b) == 0 for b in range(1, a))]
    for a, b in combinations(reps, 2):
        yield "order21", 21, normalize((i, semidirect(i, s)) for i in range(21) for s in (a, b))


def frugal_search(E, cap=2):
    """Exact proper four-coloring search with at most cap copies per open neighborhood."""
    A = graph(22, E)
    count = 0
    allowed = [15] * len(A)
    mult = [[0] * 4 for _ in A]

    def search(remaining, used):
        nonlocal count
        count += 1
        if not remaining:
            return True
        i = min(remaining, key=lambda v: (bin(allowed[v]).count("1"), v))
        # Branch on used colors and at most one representative of unused colors.
        possible = allowed[i] & ((1 << (used + 1)) - 1)
        rest = remaining - {i}
        while possible:
            bit = possible & -possible
            possible -= bit
            c = bit.bit_length() - 1
            touch = A[i] & rest
            for u in A[i]:
                mult[u][c] += 1
                if mult[u][c] == cap:
                    touch.update(A[u] & rest)
            removed = [v for v in touch if allowed[v] & bit]
            for v in removed:
                allowed[v] ^= bit
            if search(rest, max(c + 1, used)):
                return True
            for v in removed:
                allowed[v] |= bit
            for u in A[i]:
                mult[u][c] -= 1
        return False

    need(not search(set(range(len(A))), 0), "frugal obstruction")
    return count


def fixed_factor(step=4):
    E = circulant(11, 1, step)
    graph(11, E)
    J = line_square(11, E)
    I = [i for i, (u, v) in enumerate(E) if v - u in (1, 10)]
    need(len(I) == 11 and all(J[i] & (1 << j) for i, j in combinations(I, 2)),
         "fixed factor clique")
    return len(I)


def cover_example(last=3):
    E = []
    colors = []
    for i, group in enumerate((0, 1, 2) * 3 + (last,)):
        for a, b in product(range(2), repeat=2):
            E.append((2 * i + a, 2 * ((i + 1) % 10) + b))
            colors.append(4 * group + 2 * a + b)
    A = graph(20, E)
    core = graph(10, blowup())
    need(all({x % 10 for x in row} == core[i % 10] and len(row) == 4
             for i, row in enumerate(A)), "double cover neighborhoods")
    J = line_square(20, E)
    need(all(colors[i] != colors[j] or not (J[i] & (1 << j))
             for i, j in combinations(range(len(E)), 2)), "cover coloring")
    return len(set(colors))


def theta_budgets(lengths, claimed=14):
    edges = []
    n = 2
    for length in lengths:
        path = [0] + list(range(n, n + length - 1)) + [1]
        n += length - 1
        edges.extend(zip(path, path[1:]))
    A = graph(n, edges)
    need(girth(A) >= 5, "theta core")
    for i, row in enumerate(A):
        for _ in range(4 - len(row)):
            edges.append((i, n))
            n += 1
    graph(n, edges)
    degrees = [bin(row).count("1") for row in line_square(n, edges)]
    size = sum(degrees) // 2
    slack = sum(d - 5 for d in degrees) - size
    need(slack == claimed, "theta degree budget")
    return [len(edges), size, slack]


def candidates():
    # Deterministic edge interchanges. Keep only simple quartic graphs.
    state = 122

    def next_int(mod):
        nonlocal state
        state = (state * 48271) % 2147483647
        return state % mod

    def twist(edges, steps):
        E = list(edges)
        taken = set(E)
        for _ in range(steps):
            i = next_int(len(E))
            j = next_int(len(E) - 1)
            j += int(j >= i)
            u, v = E[i]
            x, y = E[j]
            if next_int(2):
                x, y = y, x
            if len({x, y, u, v}) < 4:
                continue
            a, b = sorted((pair(u, x), pair(v, y)))
            if a not in taken and b not in taken:
                taken.remove(E[i])
                taken.remove(E[j])
                taken.update((a, b))
                E[i], E[j] = a, b
        return tuple(sorted(E))

    for n in range(10, 33):
        for a, b in combinations(range(1, (n + 1) // 2), 2):
            yield "circulant", n, circulant(n, a, b)
    for r in range(5, 17):
        for a, b in product(range(1, r // 2 + 1), range(1, (r + 1) // 2)):
            yield "rose", 2 * r, rose(r, a, b)
        for a, b in combinations(range(2, r), 2):
            yield "levi", 2 * r, levi(r, (0, 1, a, b))
    plane = levi(13, (0, 1, 3, 9))
    for k in range(1, 45):
        yield "plane_switch", 26, twist(plane, 1 + k // 4)
    for n in range(10, 33):
        for _ in range(12):
            yield "cayley_switch", n, twist(circulant(n, 1, 2), n * 10)
    pent = normalize((2 * i + a, 2 * ((i + 1) % 5) + b)
                     for i in range(5) for a, b in product(range(2), repeat=2))
    for n in (10, 20, 30):
        base = normalize((i + a, i + b) for i in range(0, n, 10) for a, b in pent)
        for t in range(28):
            yield "pentagon_switch", n, twist(base, t)
    yield from added_families()


def survey():
    # Ancillary finite experiments. None is used for the upper bound.
    family, by_girth, palette = Counter(), Counter(), Counter()
    labeled = set()
    stream = sha256()
    for name, n, edges in candidates():
        A = graph(n, edges)
        need(all(len(row) == 4 for row in A), "sample degree sequence")
        J = line_square(n, edges)
        colors = first_fit(J)
        family[name] += 1
        by_girth[girth(A)] += 1
        palette[max(colors) + 1] += 1
        labeled.add(digest([n, edges]))
        stream.update(canonical([name, n, edges, colors]).encode("ascii") + b"\n")
    return {"inputs": sum(family.values()), "distinct_labeled": len(labeled),
            "families": dict(family), "girth": dict(by_girth),
            "colors_used": {str(k): v for k, v in palette.items()}, "witness_stream": stream.hexdigest()}


def obstructed_split(edges, n, clause_size=5):
    """Exact search for two degree-two parts each avoiding a five-clique."""
    A = graph(n, edges)
    need(girth(A) >= 5 and all(len(row) == 4 for row in A), "split host")
    J = line_square(n, edges)
    saturation(J)
    rows = [tuple(i for i, e in enumerate(edges) if u in e) for u in range(n)]
    constraints = [(row, 2) for row in rows]

    def cliques(prefix, bits):
        if len(prefix) == clause_size:
            if max(Counter(v for i in prefix for v in edges[i]).values()) <= 2:
                constraints.append((prefix, clause_size - 1))
            return
        while bits:
            z = bits & -bits
            bits -= z
            j = z.bit_length() - 1
            cliques(prefix + (j,), bits & J[j])

    cliques((), (1 << len(edges)) - 1)
    watches = [[] for _ in edges]
    for row, cap in constraints:
        for j in row:
            watches[j].append((row, cap))
    nodes = [0]

    def search(state, pending):
        nodes[0] += 1
        while pending:
            j, color = pending.pop()
            if state[j] != -1:
                if color != state[j]:
                    return False
                continue
            state[j] = color
            for group, cap in watches[j]:
                num = sum(state[k] == color for k in group)
                if num > cap:
                    return False
                if num == cap:
                    pending.extend((k, 1 - color) for k in group if state[k] < 0)
        free = [j for j, v in enumerate(state) if v == -1]
        if not free:
            return True
        pivot = max(free, key=lambda i: len(watches[i]))
        return any(search(state[:], [(pivot, c)]) for c in range(2))

    need(not search([-1] * len(edges), [(0, 0)]), "factor obstruction")
    return [n, len(constraints) - n, nodes[0]]


def cage():
    tree = [(0, i) for i in range(1, 5)]
    tree.extend((i + 1, 5 + 3 * i + j) for i in range(4) for j in range(3))
    other = ((5, 8), (5, 11), (5, 14), (6, 9), (6, 15), (6, 18), (7, 12),
             (7, 16), (7, 17), (8, 12), (8, 15), (9, 11), (9, 17), (10, 13),
             (10, 16), (10, 18), (11, 16), (12, 18), (13, 15), (13, 17),
             (14, 17), (14, 18))
    return normalize(tree + list(other))


def square_patch():
    spokes = [(0, i) for i in ROWS]
    C = (1, 5, 2, 6, 3, 7)
    arms = [(C[i], C[(i + 1) % 6]) for j in range(3) for i in (j, j + 3)]
    return spokes + arms


def interpolation(J, powers):
    """Exact grid functional for the graph polynomial, in integer arithmetic."""
    order = sorted(range(len(J)), key=lambda x: (powers[x], x))
    denom = prod(factorial(f) for f in powers)
    colors = [-1] * len(J)
    total = terms = 0

    def visit(k, factor):
        nonlocal total, terms
        if k == len(order):
            total += factor
            terms += 1
            return
        i = order[k]
        f = powers[i]
        prior = [j for j in order[:k] if J[i] & (1 << j)]
        for x in range(f + 1):
            weight = factor * (-1) ** (f - x) * comb(f, x)
            for j in prior:
                weight *= x - colors[j] if j < i else colors[j] - x
                if not weight:
                    break
            if weight:
                colors[i] = x
                visit(k + 1, weight)
        colors[i] = -1

    visit(0, 1)
    need(total % denom == 0, "grid integrality")
    return total // denom, terms


def alternant(powers):
    """Expand the determinant, grouping the two orders in each missing pair."""
    if len(set(powers[:4])) < 4:
        return 0
    left = sorted(set(range(10)) - set(powers[:4]))
    result = 0
    for seq in permutations(left):
        exponents = tuple(powers[:4]) + seq
        if not all(exponents[i] < exponents[i + 1] for i in (4, 6, 8)):
            continue
        sign = (-1) ** sum(u > v for u, v in combinations(exponents, 2))
        for i in (4, 6, 8):
            a, b = exponents[i:i + 2]
            sign *= sum((a + j, b - 1 - j) == tuple(powers[i:i + 2])
                        for j in range(b - a))
        result += sign
    return result


def polynomial(edges, powers, coefficient):
    A = graph(8, edges)
    J = line_square(8, edges)
    need(len(J) == 10 and [(i, j) for i, j in combinations(range(10), 2)
                           if not (J[i] & (1 << j))] == [(4, 5), (6, 7), (8, 9)],
         "three-square conflict pattern")
    s = [sum(1 for x in A[a] - {b} for y in A[b] - {a} if y in A[x])
         for a, b in edges]
    need(s == [2, 2, 2, 0] + [1] * 6, "three-square losses")
    deg = [bin(x).count("1") for x in J]
    limits = [d - 5 + loss for d, loss in zip(deg, s)]
    need(len(powers) == len(J) and all(0 <= p <= l for p, l in zip(powers, limits)),
         "polynomial list sizes")
    need(2 * sum(powers) == sum(deg), "polynomial total degree")
    value, terms = interpolation(J, powers)
    need(value == alternant(powers), "coefficient agreement")
    need(value != 0, "vanishing coefficient")
    need(value == coefficient, "coefficient sign and value")
    return {"hall_subfamilies": patch_hall([x + 1 for x in limits]),
            "degree": sum(powers), "limits": limits, "powers": powers,
            "coefficient": value, "grid_terms": terms}


def complete_quartic(n, edges):
    """Pair the missing incidences, using a separate opened graph for each pair."""
    E = list(edges)
    A = graph(n, E)
    slots = [x for x, row in enumerate(A) for _ in range(4 - len(row))]
    block = levi(13, (0, 1, 3, 9))
    need(girth(graph(26, block)) == 6 and len(slots) % 2 == 0, "completion block")
    u, v = block[0]
    for i in range(0, len(slots), 2):
        E.extend((x + n, y + n) for x, y in block[1:])
        E.extend(((slots[i], n + u), (slots[i + 1], n + v)))
        n += 26
    need(all(len(row) == 4 for row in graph(n, E)), "completion degrees")
    return n, E


def direct_test(marked=12, numerator=29):
    # A quartic graph defeating a direct use of the sufficient criterion.
    base = [(0, 1), (0, 2), (0, 3), (0, 4), (2, 9), (3, 9), (4, 9),
            (3, 8), (4, 8), (3, 6), (4, 7), (5, 9), (1, 5), (6, 7)]
    n, E = complete_quartic(10, base)
    J = line_square(n, E)
    degrees = [bin(row).count("1") for row in J]
    need(girth(graph(n, E)) == 4 and min(degrees) == 21, "dense example degrees")
    mask = (1 << marked) - 1
    need(all((J[i] | (1 << i)) & mask == mask for i in range(marked)),
         "dense example marking")
    w = sum(Fraction(1, 30 - d) for d in degrees[:marked])
    need(w == Fraction(numerator, 18) and w > Fraction(8, 5), "direct test fails")
    colors = saturation(J)
    return {"order": n, "profile": dict(Counter(degrees[:marked])),
            "weight": [w.numerator, w.denominator], "colors": 1 + max(colors)}


def auxiliary_example(chosen=0):
    # The auxiliary color can already occur on a row spoke.
    n, base = hub_graph(3, tuple(range(6)))
    n, E = complete_quartic(n, base)
    z, w = E[6][1], E[7][1]
    smaller = [(z, w)] + E[8:]
    graph(n, smaller)
    auxiliary = line_square(n, smaller)
    old = first_fit(auxiliary)
    J = line_square(n, E)
    need(old[0] == old[1] == chosen and not (auxiliary[0] & 2),
         "coinciding auxiliary color")
    need(J[6] & (1 << 8) and J[7] & (1 << 8), "end conflict via a hub")
    verify_colors([x >> 8 for x in J[8:]], old[1:])
    lists = [set(range(20)) - {old[i - 7] for i in range(8, len(E))
                              if J[j] & (1 << i)} for j in (6, 7)]
    need(all(chosen not in row and len(row) >= 2 for row in lists), "fresh colors exist")
    fresh = [min(lists[0]), min(lists[1] - {min(lists[0])})]
    assigned = fresh + old[1:]
    verify_colors([x >> 6 for x in J[6:]], assigned)
    core = []
    for i in range(6):
        forbidden = {c for j, c in enumerate(assigned, 6) if J[i] & (1 << j)}
        core.append(min(set(range(20)) - forbidden - set(core)))
    verify_colors(J, core + assigned)
    return [n, chosen, len(lists[0]), len(lists[1])] + fresh


def residual(n, E, count, outside):
    graph(n, E)
    J = line_square(n, E)
    verify_colors([x >> count for x in J[count:]], outside)
    choices = [set(range(20)) - {c for j, c in enumerate(outside, count)
                                 if row & (1 << j)} for row in J[:count]]
    return J, choices


def frozen_cycle(target=16, replace=False, budget=0):
    # Six cycle edges, twelve spokes, then twelve trees with two edge levels.
    E = [(i, (i + 1) % 6) for i in range(6)]
    E.extend((i // 2, i + 6) for i in range(12))
    n = 18
    B = set(range(8))
    L = [{0, 1, 2, 3, 4}, {3, 4, 5, 6, 7}, {0, 1, 5, 6, 7}]
    outside = []
    for i in range(6):
        start = 8 + 6 * (i % 2)
        top = list(range(start, start + 6))
        other = sorted(set(range(20)) - set(top) - L[i % 3])
        for pos in (0, 1):
            t = 6 + 2 * i + pos
            E.extend((t, n + j) for j in range(3))
            E.extend((n + j // 3, n + 3 + j) for j in range(9))
            n += 12
            outside.extend(top[3 * pos:3 * (pos + 1)] + other)
    if replace:
        outside[3] = 4
    J, choices = residual(n, E, 18, outside)
    need(choices == [B] * 6 + [L[(i // 2) % 3] for i in range(12)], "cycle spoke lists")
    patch = [v & ((1 << 18) - 1) for v in J[:18]]
    deg = [bin(x).count("1") for x in patch]
    need(deg == [12] * 6 + [9] * 12 and sum(d - 5 for d in deg) == sum(deg) // 2 + budget,
         "cycle degree budget")
    need(all((patch[i] | (1 << i)) == (patch[i + 1] | (1 << (i + 1)))
             for i in range(6, 18, 2)), "cycle true twins")
    bound = 0
    for color in sorted(B):
        skip = next(i for i in range(3) if color not in L[i])
        covered = set()
        for start in (skip + 1, skip + 4):
            pair = {start % 6, (start + 1) % 6}
            clique = {j % 6 for j in range(start - 1, start + 2)}
            clique.update(6 + 2 * i + t for i in pair for t in (0, 1))
            need(len(clique) == 7 and all(J[i] & (1 << j) for i, j in combinations(clique, 2)),
                 "seven-clique cover")
            covered.update(clique)
            bound += 1
        need(all(i in covered for i, C in enumerate(choices) if color in C), "cycle coverage")
    partial = [0, 1, 7] * 2 + [2, 3, 4, 5, 6, -1] * 2
    selected = [i for i, c in enumerate(partial) if c >= 0]
    need(len(selected) == bound == target, "exact frozen capacity")
    need(all(partial[i] in choices[i] for i in selected), "cycle assignment lists")
    need(all(partial[i] != partial[j] or not (J[i] & (1 << j))
             for i, j in combinations(selected, 2)), "cycle assignment conflicts")
    return [n, len(outside), len(partial), bound]


def blocked_star(change=False):
    E = [(0, i) for i in range(1, 4)]
    outside = []
    for i in range(3):
        E.extend((1 + i, 4 + 3 * i + j) for j in range(3))
        E.extend((4 + 3 * i + j // 3, 13 + 9 * i + j) for j in range(9))
        outside.extend(range(3 * i, 3 * i + 3))
        outside.extend(range(9, 18))
    if change:
        outside[3] = 18
    J, choices = residual(40, E, 3, outside)
    need(all(J[i] & (1 << j) for i, j in combinations(range(3), 2)) and
         choices == [{18, 19}] * 3, "three-slot shortage")
    return sorted(set.union(*choices))


def affine_barrier(skip=-1):
    """Check the interval cover for the homogeneous one-site test."""
    tests = [(20,), (18, 6), (16, 8), (12, 12), (8, 8, 8), (3,) * 6]
    reached = 0
    for i, nums in enumerate(tests):
        if i == skip:
            continue
        p = [Fraction(k, 20) for k in nums]
        need(len(p) <= 6 and 14 * sum(p) < 17, "one-site linear cost")
        low = 14 * prod(1 - x for x in p)
        high = Fraction(17, 14 * sum(Fraction(x ** 2, 3 - 2 * x) for x in p))
        need(low <= reached < high, "one-site interval cover")
        reached = high
    need(reached > 14, "zero vector tail")
    return [len(tests), reached.numerator, reached.denominator]


def message_check(degree=3):
    # One excluded color, a uniform unordered triple and an input edge.
    def energy(a, b):
        return 14 * a * a - a * b + b * b
    norm = Fraction(20 * comb(19, 3), comb(16, 3))
    high = norm * Fraction(comb(16, 3), 19 * comb(18, 3))
    low = norm * Fraction(comb(15, 3), 19 * comb(18, 3))
    hot = Fraction(1, 20) * high ** degree
    total = hot + Fraction(16, 20) * low ** degree
    a, b = Fraction(-1, 20), Fraction(-3, 20)
    ratio = Fraction(total ** 2 * energy(a + Fraction(hot, total), b), energy(a, b))
    need(ratio > 1, "quadratic contraction obstruction")
    return [[total.numerator, total.denominator], [ratio.numerator, ratio.denominator]]


# Constructive form of the main proof.

def pair(u, v):
    return (u, v) if u < v else (v, u)


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def pair_coloring(N, active, events):
    """Insert active sites successively, with ten ordered bipartite groups."""
    sites = sorted(active)
    rename = {e: j for j, e in enumerate(sites)}
    D = [{rename[f] for f in N[e] & active} for e in sites]
    groups = [set() for _ in range(10)]
    for h in range(len(D)):
        for S in groups:
            if len(S & D[h]) <= 1 or bipartition(D, S | {h}) is not None:
                S.add(h)
                break
        else:
            prefix = set(range(h + 1))
            A = [row & prefix for row in D[:h + 1]]
            hole = h
            for _ in range((13 * len(A) + 1) ** 2):
                action, hole, groups = one_tree(A, hole, groups, events)
                events[action] += 1
                need(action != "clique", "unexpected overweight clique")
                if action == "color":
                    break
            else:
                raise RuntimeError("insertion length")
    colors = {}
    for k, S in enumerate(groups):
        for v, side in bipartition(D, S)[0].items():
            colors[sites[v]] = 2 * k + side
    return colors


def available(N, colors, i):
    return set(range(20)) - {colors[j] for j in N[i] if j in colors}


def representatives(N, colors, sites):
    lists = {e: sorted(available(N, colors, e)) for e in sites}
    matched = {}

    def augment(e, seen):
        for c in lists[e]:
            if c in seen:
                continue
            seen.add(c)
            if c not in matched or augment(matched[c], seen):
                matched[c] = e
                return True
        return False

    for e in sorted(sites):
        need(augment(e, set()), "distinct representatives")
    colors.update({i: c for c, i in matched.items()})


def peel(A, E, N):
    triangles = {i for i, (a, b) in enumerate(E) if A[a] & A[b]}
    active = set(range(len(E))) - triangles
    queue = sorted(i for i in active if len(N[i] & active) < 20)
    peeled = []
    for i in queue:
        if i not in active:
            continue
        active.remove(i)
        peeled.append(i)
        queue.extend(j for j in sorted(N[i] & active) if len(N[j] & active) == 19)
    return active, peeled, triangles


def host_step(A, E, active):
    """Return an action and the smaller host, if one is needed."""
    if not active:
        return ("empty",), None
    support = {v for i in active for v in E[i]}
    vertices = [v for v, row in enumerate(A) if row]
    if len(support) < len(vertices):
        return ("restrict",), tuple(e for e in E if e[0] in support and e[1] in support)
    cubic = [v for v in vertices if len(A[v]) == 3]
    if cubic:
        need(len(cubic) >= 2 and cubic[1] not in A[cubic[0]], "cubic reduction")
        return ("join",), tuple(sorted(E + (tuple(cubic[:2]),)))
    common = Counter(pair(u, v) for row in A for u, v in combinations(row, 2))
    hubs = min(((k, a, b) for (a, b), k in common.items() if k >= 3), default=None)
    if hubs is not None:
        k, a, b = hubs
        rows = A[a] & A[b]
        deleted = rows | {a, b}
        smaller = {e for e in E if deleted.isdisjoint(e)}
        if k == 3:
            x, = A[a] - rows
            y, = A[b] - rows
            smaller.add(pair(x, y))
        return ("hubs", a, b), tuple(sorted(smaller))
    for v in vertices:
        for triple in combinations(sorted(A[v]), 3):
            if all(common[e] == 2 for e in combinations(triple, 2)):
                return ("squares", v, triple), tuple(e for e in E if v not in e)
    return ("pairs",), None


def restore_hubs(A, E, N, idx, action, smaller, events):
    _, a, b = action
    rows = A[a] & A[b]
    terminals = [sorted(A[i] - {a, b}) for i in sorted(rows)]
    spokes = {idx[pair(i, x)] for i, t in zip(sorted(rows), terminals) for x in t}
    center = {idx[pair(u, v)] for u in (a, b) for v in rows}
    colors = {i: smaller[e] for i, e in enumerate(E) if e in smaller}
    common = set(range(20))
    for t in terminals:
        common &= {colors[idx[pair(x, y)]] for x in t for y in A[x] - rows}
    repeats = max(0, len(common) + len(rows) - 8)
    events["repeat"] += repeats
    excluded = set(common)
    for _ in range(repeats):
        for i, j in combinations(sorted(spokes), 2):
            if j in N[i]:
                continue
            choices = (available(N, colors, i) & available(N, colors, j)) - excluded
            if choices:
                c = min(choices)
                colors[i] = colors[j] = c
                excluded.add(c)
                spokes -= {i, j}
                break
        else:
            raise RuntimeError("hub repetition")
    for e in sorted(spokes):
        colors[e] = min(available(N, colors, e))
    used = set()
    if len(rows) == 3:
        for u in (a, b):
            z, = A[u] - rows
            e = idx[pair(u, z)]
            colors[e] = min(available(N, colors, e) - used)
            used.add(colors[e])
    representatives(N, colors, center)
    return colors


def restore_squares(A, E, N, idx, action, smaller, active):
    _, v, triple = action
    patch = {idx[pair(v, i)] for i in A[v]}
    for i, j in combinations(triple, 2):
        w, = (A[i] & A[j]) - {v}
        patch.update((idx[pair(i, w)], idx[pair(j, w)]))
    colors = {i: smaller[E[i]] for i in active - patch}
    left = patch.copy()
    for i, j in combinations(sorted(patch), 2):
        if i in left and j in left and j not in N[i]:
            both = available(N, colors, i) & available(N, colors, j)
            if both:
                colors[i] = colors[j] = min(both)
                left -= {i, j}
    representatives(N, colors, left)
    return {i: colors[i] for i in active}


def restore_triangles(A, E, N, idx, triangles, colors):
    remaining = triangles.copy()
    while remaining:
        block = {min(remaining)}
        queue = list(block)
        for i in queue:
            a, b = E[i]
            for v in A[a] & A[b]:
                for j in (idx[pair(a, v)], idx[pair(b, v)]):
                    if j not in block:
                        block.add(j)
                        queue.append(j)
        remaining -= block
        low = min((i for i in block if len(N[i]) < 20), default=None)
        if low is None:
            representatives(N, colors, block)
        else:
            queue = [low]
            unseen = block - {low}
            for i in queue:
                queue.extend(sorted(N[i] & unseen))
                unseen -= N[i]
            need(not unseen, "triangle connectivity")
            for i in reversed(queue):
                colors[i] = min(available(N, colors, i))


def construct(n, ordered, events):
    E = normalize(ordered)
    stack = []
    while True:
        A = graph(n, E)
        J = line_square(n, E)
        N = [set(indices(mask)) for mask in J]
        active, peeled, triangles = peel(A, E, N)
        action, smaller = host_step(A, E, active)
        events[action[0]] += 1
        if smaller is None:
            colors = pair_coloring(N, active, events)
            break
        stack.append((E, action))
        E = smaller
    while True:
        idx = {e: i for i, e in enumerate(E)}
        if action[0] in ("empty", "pairs", "restrict", "squares"):
            for e in reversed(peeled):
                colors[e] = min(available(N, colors, e))
            restore_triangles(A, E, N, idx, triangles, colors)
        verify_colors(J, [colors[i] for i in range(len(E))])
        solved = {e: colors[i] for i, e in enumerate(E)}
        if not stack:
            return [solved[pair(u, v)] for u, v in ordered]
        E, action = stack.pop()
        A = graph(n, E)
        J = line_square(n, E)
        N = [set(indices(mask)) for mask in J]
        idx = {e: i for i, e in enumerate(E)}
        if action[0] == "hubs":
            colors = restore_hubs(A, E, N, idx, action, solved, events)
        elif action[0] == "join":
            colors = {i: solved[e] for i, e in enumerate(E)}
        else:
            active, peeled, triangles = peel(A, E, N)
            if action[0] == "squares":
                colors = restore_squares(A, E, N, idx, action, solved, active)
            else:
                colors = {i: solved[E[i]] for i in active}


def strong_coloring(n, edges):
    """Return colors 0 through 19 in input order for a simple subquartic graph on range(n)."""
    return construct(n, tuple(edges), Counter())


def hub_trial(rows, repeat, adjacent):
    # Complete a frame from Lemma 4. Open selected diagonal edges in an
    # incidence graph, then attach their endpoints to the prescribed vertices.
    n, edges = hub_graph(rows, tuple(range(2 * rows)))

    def attach(vertices, left, right):
        nonlocal n
        opened = {x for part in left for x in part}
        need(opened == {x for part in right for x in part}, "completion indices")
        for a, b in levi(13, (0, 1, 3, 9)):
            if a not in opened or b != 13 + a:
                edges.append((n + a, n + b))
        for i, (L, R) in enumerate(zip(left, right)):
            edges.extend((vertices[2 * i], n + x) for x in L)
            edges.extend((vertices[2 * i + 1], n + 13 + y) for y in R)
        n += 26

    V = list(range(2 + rows, n))
    base = [(0, 1, 4), (2, 3, 6), (5, 8, 9), (7, 10, 11)]
    if adjacent:
        edges.append((11, 12))
        attach(V[:6], base[:3], base[:3])
        attach(V[6:], [(0, 1)], [(0, 1)])
    elif rows == 3:
        attach(V, [(0, 3, 4), (1, 2, 11), (5, 8, 9), (6, 7, 10)], base)
    elif repeat == 2:
        attach(V, [(0, 3, 4), (1, 2, 5), (6, 9, 10), (7, 8, 11)],
               base[:2] + base[2:][::-1])
    else:
        attach(V, base, base)
    return n, edges


def solver_check(n, E, event, expected, message):
    A = graph(n, E)
    need(all(len(row) == 4 for row in A), "construction trial degrees")
    events = Counter()
    colors = construct(n, E, events)
    need(events[event] == expected, message)
    verify_colors(line_square(n, E), colors)
    # Compare directly with all pairs of endpoints in the original host.
    need(all(colors[i] != colors[j] or not linked(A, *E[i], *E[j])
             for i, j in combinations(range(len(E)), 2)), "endpoint check")
    return [n, 1 + max(colors), dict(events)]


def solver_checks():
    reports = []
    for k, t, adj in ((3, 1, False), (3, 1, True), (4, 1, False), (4, 2, False)):
        reports.append(solver_check(*hub_trial(k, t, adj), "repeat", t, "hub reuse count"))
    reports.append(solver_check(12, circulant(12, 2, 3), "squares", 1, "square reduction"))
    reports.append(solver_check(19, cage(), "pairs", 1, "core construction"))
    reports.append(solver_check(9, circulant(9, 1, 3), "empty", 1, "triangle restoration"))
    reports.append(solver_check(10, blowup(), "empty", 1, "sharp construction"))
    E = [(b, a) for a, b in reversed(blowup())]
    verify_colors(line_square(11, E), strong_coloring(11, E))
    need(strong_coloring(0, []) == [], "empty graph")
    return reports


def link_checks():
    # On a three-edge path the middle edge is indispensable as a connector.
    J = line_square(4, [(0, 1), (1, 2), (2, 3)])
    need(J[0] & 4 and J[2] & 1, "uncolored connector")
    # Cross-check local pruning against constructing the new graph from
    # scratch on all labeled graphs on four vertices, with all red subsets.
    pairs = tuple(combinations(range(4), 2))
    cases = 0
    for labels in product(range(3), repeat=len(pairs)):
        A = graph(4, [e for e, k in zip(pairs, labels) if k])
        red = [e for e, k in zip(pairs, labels) if k == 2]
        R = graph(4, red)
        if any(A[a] & A[b] for a, b in red):
            continue
        for (a, b), k in zip(pairs, labels):
            if k:
                continue
            got = admissible(A, R, a, b)
            link(A, a, b)
            good = all(not A[i] & A[j] for i, j in red)
            need(good == got, "red triangle pruning")
            undo(A, a, b)
            cases += 1
    # A join that would create a third common neighbor.
    W = graph(5, [(0, i) for i in range(2, 5)] + [(1, 2), (1, 3)])
    need(not admissible(W, graph(5, []), 1, 4), "third common neighbor pruning")
    return cases


def negative_controls(raw):
    path = [(0, 1), (1, 2), (2, 3)]
    J = line_square(4, path)
    tr = graph(3, [(0, 1), (1, 2), (0, 2)])
    marked = [(0, 1), (1, 2)]
    hubs = graph(5, [(i, j) for i in (0, 1) for j in range(2, 5)])
    disconnected = graph(4, [(0, 1), (2, 3)])
    altered = {r: raw[r][0].copy() for r in raw}
    for r, data in altered.items():
        key = max(data, key=scaled_weight)
        data[key] -= 1
    patch = square_patch()
    swapped = patch[:]
    swapped[4], swapped[6] = swapped[6], swapped[4]
    changed = patch[:]
    changed[2], changed[3] = changed[3], changed[2]
    powers = (6, 5, 4, 3) + (4,) * 6
    tests = [
        ("simple endpoints", lambda: graph(4, path + [(3, 3)])),
        ("repeated edge", lambda: graph(4, path + [(1, 0)])),
        ("maximum degree", lambda: graph(6, [(0, i) for i in range(1, 6)])),
        ("extremal quartic degrees", lambda: extremal(blowup()[1:])),
        ("twenty-clique witness", lambda: extremal(circulant(10, 1, 2))),
        ("assignment length", lambda: verify_colors(J, [0, 1])),
        ("palette range", lambda: verify_colors(J, [0, 1, 20])),
        ("strong coloring conflict", lambda: verify_colors(J, [0, 1, 0])),
        ("tight count", lambda: partition_budget(tight_base=31)),
        ("tight exchange objective", lambda: partition_budget(tree_credit=0)),
        ("moving path deletion", lambda: partition_budget(path_gain=3)),
        ("initial hole surplus", lambda: partition_budget(shift=0)),
        ("edge support capacity", lambda: path_cover(numerator=11)),
        ("odd cycle support capacity", lambda: path_cover(numerator=9)),
        ("forced third contact", lambda: rotation_checks(min_seen=1)),
        ("adjacency of consecutive classes", lambda: rotation_checks(adjacent=False)),
        ("triangle list floor", lambda: triangle_bounds(size=7)),
        ("triangle equality exclusion", lambda: triangle_bounds(size=2)),
        ("triangular rim saturation", lambda: triangle_bounds(cap=21)),
        ("fresh end colors", lambda: hub_lists(3, 6, 6, 0, 13)),
        ("disjoint star Hall bound", lambda: hub_lists(3, 7, 6, 0)),
        ("adjacent end Hall bound", lambda: hub_lists(3, 6, 6, 1)),
        ("four-row Hall bound", lambda: hub_lists(4, 5, 8, 0)),
        ("six-color first repeat", lambda: share_six(first_palette=13)),
        ("six-color second repeat", lambda: share_six(remaining=5)),
        ("five-color terminal saving", lambda: share_five(extra=1)),
        ("four-row repetition", lambda: share_five(rows=3)),
        ("three common neighbors", lambda: validate_marking(hubs, [(0, 2)], 1)),
        ("red edge set", lambda: validate_marking(disconnected, [(0, 2)], 1)),
        ("maximum red degree", lambda: validate_marking(tr, marked, 3)),
        ("triangular red edge", lambda: validate_marking(tr, marked, 2)),
        ("missing red conflict", lambda: validate_marking(disconnected, [path[0], path[2]], 1)),
        ("reciprocal denominator", lambda: scaled_weight((0, 4))),
        ("weighted clique inequality", lambda: scaled_weight((0,) * 10)),
        ("linear component multisets",
         lambda: claim_coverage(2, raw[2][0], {"10": [76], "11": [110]})),
        ("star board count", lambda: claim_coverage(3, raw[3][0], [19, 63])),
        ("table for red degree 2", lambda: claim_coverage(2, altered[2], raw[2][1])),
        ("table for red degree 3", lambda: claim_coverage(3, altered[3], raw[3][1])),
        ("table for red degree 4", lambda: claim_coverage(4, altered[4], raw[4][1])),
        ("split host", lambda: obstructed_split(rose(11, 3, 5)[1:], 22)),
        ("factor obstruction", lambda: obstructed_split(cage(), 19, 6)),
        ("three-square conflict pattern", lambda: polynomial(swapped, powers, 6)),
        ("three-square losses", lambda: polynomial(changed, powers, 6)),
        ("polynomial list sizes", lambda: polynomial(patch, (7, 4) + powers[2:], 6)),
        ("polynomial total degree", lambda: polynomial(patch, (5,) + powers[1:], 6)),
        ("vanishing coefficient", lambda: polynomial(patch, (6, 4, 4, 4) + powers[4:], 6)),
        ("coefficient sign and value", lambda: polynomial(patch, powers, -6)),
        ("analytic reciprocal cutoff", lambda: weight_budget(full=8)),
        ("strict weight margin", lambda: weight_budget(size=9)),
        ("filtered clique count", lambda: claim_coverage(4, raw[4][0], [11, 64, 0])),
        ("distinct terminals for repetition", lambda: terminal_checks(4, 5, False)),
        ("spoke conflict count", lambda: hub_conflicts(3, loss=1)),
        ("three-square small subfamily", lambda: patch_hall([6] * 3 + [5] * 7)),
        ("opposite pair Hall bound", lambda: patch_hall([7] * 3 + [5] * 7, 1)),
        ("dense example marking", lambda: direct_test(marked=13)),
        ("direct test fails", lambda: direct_test(numerator=30)),
        ("coinciding auxiliary color", lambda: auxiliary_example(1)),
        ("cycle spoke lists", lambda: frozen_cycle(replace=True)),
        ("exact frozen capacity", lambda: frozen_cycle(target=17)),
        ("three-slot shortage", lambda: blocked_star(True)),
        ("one-site interval cover", lambda: affine_barrier(2)),
        ("quadratic contraction obstruction", lambda: message_check(2)),
        ("five outside positions", lambda: trace_checks(omit=True)),
        ("absorption after rotation", lambda: insertion_check(expected=1)),
        ("frugal obstruction", lambda: frugal_search(rose(11, 3, 5), 3)),
        ("fixed factor clique", lambda: fixed_factor(2)),
        ("cover coloring", lambda: cover_example(1)),
        ("theta degree budget", lambda: theta_budgets((1, 4, 4), 15)),
        ("cycle degree budget", lambda: frozen_cycle(budget=1)),
        ("thirteen-edge equality", lambda: equality_example(54)),
        ("hub reuse count", lambda: solver_check(*hub_trial(4, 2, False),
                                                "repeat", 1, "hub reuse count")),
        ("square reduction", lambda: solver_check(12, circulant(12, 2, 3),
                                                  "squares", 0, "square reduction")),
        ("core construction", lambda: solver_check(19, cage(), "pairs", 0, "core construction")),
        ("exchange secondary coordinate", lambda: exchange_checks(False)),
        ("transfer contact credit", lambda: transfer_checks(True)),
        ("blocked incidence insertion", lambda: incidence_insertion(True)),
        ("missing join transfer", lambda: trace_checks(restore=True)),
    ]
    report = {}
    for i, (message, trial) in enumerate(tests, 1):
        name = "NC%02d" % i
        try:
            trial()
        except RuntimeError as err:
            need(str(err) == message, name + " unexpected rejection " + str(err))
            need(message not in report.values(), name + " repeated diagnostic")
            report[name] = message
        else:
            raise RuntimeError(name + " mutation survived")
    return report


def main():
    parser = argparse.ArgumentParser(description="Exact strong edge coloring checks",
                                     allow_abbrev=False)
    parser.add_argument("--mode", choices=("primary",), default="primary")
    parser.parse_args()
    raw = {2: linear_cases(), 3: star_cases(3), 4: star_cases(4)}
    census = {r: claim_coverage(r, tally, details) for r, (tally, details) in raw.items()}
    controls = negative_controls(raw)
    result = {
        "sharp": extremal(blowup()),
        "polynomial": polynomial(square_patch(), (6, 5, 4, 3) + (4,) * 6, 6),
        "clique_budget": weight_budget(),
        "partition": partition_budget(),
        "affine": path_cover(),
        "rotations": rotation_checks(),
        "search_traces": trace_checks(),
        "exchanges_on_graphs": exchange_checks(),
        "transfers_on_graphs": transfer_checks(),
        "incidence_insertion": incidence_insertion(),
        "constructive": solver_checks(),
        "triangles": triangle_bounds(),
        "hubs": hub_checks(),
        "census": census,
        "equality": equality_example(),
        "links": link_checks(),
        "survey": survey(),
        "diagnostics": {
            "direct_test": direct_test(),
            "auxiliary": auxiliary_example(),
            "cycle": frozen_cycle(),
            "star": blocked_star(),
            "scalar": affine_barrier(),
            "message": message_check(),
            "frugal_nodes": [frugal_search(rose(11, 3, 5)), frugal_search(rose(11, 5, 2))],
            "fixed_factor": fixed_factor(),
            "cover_palette": cover_example(),
            "theta": [theta_budgets((2, 3, 3)), theta_budgets((1, 4, 4))],
        },
        "split_obstructions": [obstructed_split(cage(), 19),
                               obstructed_split(rose(11, 3, 5), 22)],
        "negative_count": len(controls),
        "negative_controls": controls,
    }
    line = canonical(result)
    need(canonical(json.loads(line)) == line, "canonical JSON order")
    print(line)
    print("PASS")


if __name__ == "__main__":
    main()
