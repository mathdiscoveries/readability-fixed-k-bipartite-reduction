"""Hermetic exact computation script for ReadabilityFixedKBipartiteReduction."""

from collections import Counter, defaultdict
import itertools
import os
import sys

try:
    from ouropen_emit import Emitter
except ImportError:
    # `python3 -I` drops the script's own folder from sys.path; put it back
    # so the sibling `ouropen_emit.py` is found when the script runs alone.
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    try:
        from ouropen_emit import Emitter
    except ImportError:
        Emitter = None

if Emitter is None:
    class Emitter:  # type: ignore[no-redef]
        def __init__(self) -> None:
            self.values = {}
            self.checks = []

        def emit(self, key, val, tex=None, **kwargs):
            self.values[key] = (val, str(val) if tex is None else tex)

        def check(self, name, ok, detail=""):
            assert ok, f"check failed: {name}: {detail}"
            self.checks.append((name, ok, detail))

        def save(self):
            print(f"standalone Emitter: {len(self.values)} values, {len(self.checks)} checks passed.")


# --- Box 1 verbatim core (lines <= 52 chars, no hardcoded emitted outputs) ---
def exh_sizes(n_max):
    sizes = [1]
    for i in range(1, n_max + 1):
        sizes.append(1 + i * sizes[-1])
    return sizes


def blocker_size(K, k, t_sizes):
    total = 1
    for s in range(1, K - k + 1):
        total += (K - s) * t_sizes[K - s + 1] + 2
    return total


def check_pr_pred_form(n, edges, w):
    inc = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        inc[u].append((i, w[i]))
        inc[v].append((i, w[i]))
    for i, (u, v) in enumerate(edges):
        we = w[i]
        pu = max(
            (x for j, x in inc[u] if j != i and x <= we),
            default=0
        )
        pv = max(
            (x for j, x in inc[v] if j != i and x <= we),
            default=0
        )
        if pu > 0 and pv > 0 and pu + pv > we:
            return False
    return True
# --- End Box 1 verbatim core ---


def ov_str(x, y):
    m = min(len(x), len(y))
    for i in range(1, m + 1):
        if x[len(x) - i:] == y[:i]:
            return i
    return 0


def check_pr_path_form(n, edges, w):
    """Exact induced-P4 PR check on an arbitrary simple graph."""
    adj = [set() for _ in range(n)]
    wmap = {}
    for (u, v), wt in zip(edges, w):
        adj[u].add(v)
        adj[v].add(u)
        wmap[(u, v)] = wt
        wmap[(v, u)] = wt
    for b, c in edges:
        wbc = wmap[(b, c)]
        for a in adj[b]:
            if a == c or a in adj[c]:
                continue
            wab = wmap[(a, b)]
            if wab > wbc:
                continue
            for d in adj[c]:
                if d == b or d == a or d in adj[b] or d in adj[a]:
                    continue
                wcd = wmap[(c, d)]
                if wcd <= wbc and wab + wcd > wbc:
                    return False
    return True


def section31_construct(n, side, edges, w):
    """Run Chikhi et al. Section 3.1 construction in non-decreasing weight order."""
    order = sorted(range(len(edges)), key=lambda i: (w[i], i))
    labels = [() for _ in range(n)]
    for idx in order:
        u, v = edges[idx]
        if side[u] == 1:
            u, v = v, u
        a = labels[u]
        b = labels[v]
        need = w[idx] - len(a) - len(b)
        if need < 0:
            return None
        filler = tuple((idx, j) for j in range(1, need + 1))
        new_lbl = b + filler + a
        labels[u] = new_lbl
        labels[v] = new_lbl
    return labels


def pad_labels(side, labels, L):
    """Pad V_s on the left and V_p on the right with fresh distinct symbols."""
    out = []
    for x, lbl in enumerate(labels):
        need = L - len(lbl)
        assert need >= 0
        pad = tuple(("P", x, j) for j in range(need))
        if side[x] == 0:
            out.append(pad + lbl)
        else:
            out.append(lbl + pad)
    return out


def hash_join_overlaps(side, labels):
    """Exact all-pairs least overlap ov(l(u), l(v)) for u in V_s, v in V_p."""
    vs = [x for x, s in enumerate(side) if s == 0]
    vp = [x for x, s in enumerate(side) if s == 1]
    max_len = max((len(x) for x in labels), default=0)
    found = {}
    for i in range(1, max_len + 1):
        pref_map = defaultdict(list)
        for v in vp:
            lv = labels[v]
            if len(lv) >= i:
                pref_map[lv[:i]].append(v)
        for u in vs:
            lu = labels[u]
            if len(lu) >= i:
                suf = lu[len(lu) - i:]
                if suf in pref_map:
                    for v in pref_map[suf]:
                        if (u, v) not in found:
                            found[(u, v)] = i
    return found


def verify_exact_labeling(side, edges, w, labels, exact_len=None):
    if exact_len is not None:
        if any(len(lbl) != exact_len for lbl in labels):
            return False
    expected = {}
    for (u, v), wt in zip(edges, w):
        if side[u] == 1:
            u, v = v, u
        expected[(u, v)] = wt
    found = hash_join_overlaps(side, labels)
    return found == expected


def longest_descending_walk(n, edges, w):
    """Exact longest descending walk length under non-decreasing edge order."""
    order = sorted(range(len(edges)), key=lambda i: (w[i], i))
    pos = {idx: r for r, idx in enumerate(order)}
    adj = [[] for _ in range(n)]
    for idx, (u, v) in enumerate(edges):
        adj[u].append((v, pos[idx]))
        adj[v].append((u, pos[idx]))
    # DP over directed edges (x -> y via rank r): max length starting with rank r
    # Compute in increasing order of rank r.
    best_from = {}  # (v, rank) -> longest descending walk starting at v with first edge < rank
    ans = 0
    edge_best = {}  # (u, v, rank) -> longest walk starting with (u->v, rank)
    for r, idx in enumerate(order):
        u, v = edges[idx]
        for a, b in ((u, v), (v, u)):
            nxt = 0
            for c, r2 in adj[b]:
                if r2 < r:
                    val = edge_best[(b, c, r2)]
                    if val > nxt:
                        nxt = val
            edge_best[(a, b, r)] = 1 + nxt
            if 1 + nxt > ans:
                ans = 1 + nxt
    return ans


# --- Exact tree DP for PR weightings into [K] ---
class TreeDP:
    """Exact dynamic programming for PR weightings of rooted trees into [K]."""

    def __init__(self, K):
        self.K = K
        self._T_cache = {}
        self._comb_cache = {}
        self._opts_cache = {}

    def _table_opts(self, tbl):
        if tbl not in self._opts_cache:
            opts = []
            seen = set()
            for m, q in tbl:
                fb = 0
                if q > 0:
                    for x in range(m - q + 1, m + 1):
                        fb |= 1 << (x - 1)
                pair = (m, fb)
                if pair not in seen:
                    seen.add(pair)
                    opts.append((1 << (m - 1), fb))
            self._opts_cache[tbl] = tuple(opts)
        return self._opts_cache[tbl]

    def combine_children(self, child_tables):
        """Return set of (present_mask, forbid_mask) bitmask states achievable at a root.

        Each child table is a frozenset of feasible pairs (m_c, q_c) where m_c in 1..K is
        the weight of the edge from the root to child c and q_c in 0..m_c is pred_c(root-c)
        inside the child subtree. A child edge (m, q) with q > 0 forbids every other incident
        edge at the root from taking any weight in (m - q, m]. Tracking (present_mask,
        forbid_mask) over 1..K captures all sibling and parent PR constraints exactly.
        """
        key = tuple(child_tables)
        if key in self._comb_cache:
            return self._comb_cache[key]
        states = {(0, 0)}
        for idx, tbl in enumerate(child_tables):
            sub_key = key[:idx + 1]
            if sub_key in self._comb_cache:
                states = self._comb_cache[sub_key]
                continue
            opts = self._table_opts(tbl)
            next_states = set()
            for pres, forb in states:
                for mbit, fb in opts:
                    if (forb & mbit) or (fb & pres):
                        continue
                    next_states.add((pres | mbit, forb | fb))
            states = frozenset(next_states)
            self._comb_cache[sub_key] = states
            if not states:
                break
        self._comb_cache[key] = states
        return states

    def lift_to_parent(self, root_states, allowed_parent_weights=None):
        """Convert root states at u to set of feasible (w(pu), pred_u(pu))."""
        K = self.K
        if allowed_parent_weights is None:
            allowed_parent_weights = range(1, K + 1)
        out = set()
        for pres, forb in root_states:
            for mp in allowed_parent_weights:
                if forb & (1 << (mp - 1)):
                    continue
                # pred_u(pu) = largest child weight <= mp, or 0
                pred = 0
                for x in range(mp, 0, -1):
                    if pres & (1 << (x - 1)):
                        pred = x
                        break
                out.add((mp, pred))
        return frozenset(out)

    def T_table(self, i, allowed_root_edge=None):
        """Feasible (w(parent_edge), pred_root(parent_edge)) for copy of T_i."""
        key = (i, None if allowed_root_edge is None else frozenset(allowed_root_edge))
        if key in self._T_cache:
            return self._T_cache[key]
        if i == 0:
            states = {(0, 0)}
        else:
            child_tbl = self.T_table(i - 1)
            states = self.combine_children([child_tbl] * i)
        res = self.lift_to_parent(states, allowed_root_edge)
        self._T_cache[key] = res
        return res

    def T_root_feasible(self, i, allowed_child_weights=None):
        """Whether T_i itself has a PR weighting (with optional restriction on root's child edges)."""
        if i == 0:
            return True
        child_tbl = self.T_table(i - 1, allowed_child_weights)
        return bool(self.combine_children([child_tbl] * i))

    def blocker_interface(self, k, pin_f=None, pin_y=None):
        """Exact set of (w(e), w(f_t)) for B_{K,k} + x, with optional pins on f_s / z_{s-1}y_s."""
        K = self.K
        t = K - k
        leaf_all = frozenset((w, 0) for w in range(1, K + 1))
        prev_tbl = None
        for s in range(1, t + 1):
            y_allowed = pin_y.get(s) if pin_y else None
            y_tbl = leaf_all if y_allowed is None else frozenset((w, 0) for w in y_allowed)
            t_tbl = self.T_table(K - s + 1)
            kids = [y_tbl] + [t_tbl] * (K - s)
            if prev_tbl is not None:
                kids.append(prev_tbl)
            states = self.combine_children(kids)
            f_allowed = pin_f.get(s) if pin_f else None
            prev_tbl = self.lift_to_parent(states, f_allowed)
        # Now at z_t: only child is z_{t-1} via f_t (table prev_tbl), parent edge is e = z_t x.
        # Return exact set of (w(e), w(f_t)).
        out = set()
        # At z_t, edges are f_t (weight mu, pred_{z_{t-1}}(f_t)=q_ft) and e (weight m).
        # Thus pred_{z_t}(f_t) = m if m <= mu else 0; PR at f_t requires q_ft == 0 or m > mu or m + q_ft <= mu.
        for mu, q_ft in prev_tbl:
            for m in range(1, K + 1):
                if m <= mu and q_ft > 0 and m + q_ft > mu:
                    continue
                out.add((m, mu))
        return out


# --- Explicit non-isomorphic trees on n <= 6 vertices ---
def non_iso_trees(n):
    """Enumerate all non-isomorphic trees on n vertices via canonical AHU encoding."""
    if n == 1:
        return [[]]
    if n == 2:
        return [[(0, 1)]]
    # Generate all labeled trees via Prufer codes and deduplicate by canonical tree hash.
    seen = set()
    out = []

    def canon_rooted(adj, u, p):
        subs = sorted(canon_rooted(adj, v, u) for v in adj[u] if v != p)
        return "(" + "".join(subs) + ")"

    def canon_tree(n_, edges_):
        adj = [[] for _ in range(n_)]
        for a, b in edges_:
            adj[a].append(b)
            adj[b].append(a)
        return min(canon_rooted(adj, r, -1) for r in range(n_))

    for seq in itertools.product(range(n), repeat=n - 2):
        deg = [1] * n
        for x in seq:
            deg[x] += 1
        edges = []
        for x in seq:
            leaf = next(i for i in range(n) if deg[i] == 1)
            edges.append((min(leaf, x), max(leaf, x)))
            deg[leaf] -= 1
            deg[x] -= 1
        rem = [i for i in range(n) if deg[i] == 1]
        edges.append((min(rem[0], rem[1]), max(rem[0], rem[1])))
        key = canon_tree(n, edges)
        if key not in seen:
            seen.add(key)
            out.append(sorted(edges))
    return out


def bipartite_sides(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    side = [-1] * n
    for start in range(n):
        if side[start] != -1:
            continue
        side[start] = 0
        stack = [start]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if side[v] == -1:
                    side[v] = 1 - side[u]
                    stack.append(v)
                else:
                    assert side[v] == 1 - side[u]
    return side


def c6_242231_achievable_length4():
    """Exact union-find proof that C_6 weighting (2,4,2,2,3,1) has no overlap labeling
    of length 4 (and hence of any length L >= 4, since all prescribed overlaps are <= 4).

    Vertices: u0, u1, u2 in V_s; v0, v1, v2 in V_p.
    Edges around C_6:
      (u0, v0)=2, (u1, v0)=4, (u1, v1)=2, (u2, v1)=2, (u2, v2)=3, (u0, v2)=1.
    Non-edges: (u0, v1), (u1, v2), (u2, v0).
    In any labeling achieving these overlaps, the length-4 suffix of each u_i and
    length-4 prefix of each v_j satisfy exact character equalities across the 24
    window slots, which force the length-3 suffix of u1 to equal the length-3 prefix
    of v2, contradicting that (u1, v2) is a non-edge.
    """
    parent = list(range(24))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(x, y):
        rx, ry = find(x), find(y)
        if rx != ry:
            parent[rx] = ry

    # Vertices: u0=0, u1=1, u2=2, v0=3, v1=4, v2=5; slot(vert, pos) = 4*vert + pos
    def eq_overlap(u, v, length):
        for j in range(length):
            union(4 * u + (4 - length + j), 4 * v + j)

    eq_overlap(0, 3, 2)  # (u0, v0) = 2
    eq_overlap(1, 3, 4)  # (u1, v0) = 4
    eq_overlap(1, 4, 2)  # (u1, v1) = 2
    eq_overlap(2, 4, 2)  # (u2, v1) = 2
    eq_overlap(2, 5, 3)  # (u2, v2) = 3
    eq_overlap(0, 5, 1)  # (u0, v2) = 1

    # Check if non-edge (u1, v2) is forced to overlap by 3:
    forced_u1_v2_ov3 = all(find(4 * 1 + 1 + j) == find(4 * 5 + j) for j in range(3))
    return not forced_u1_v2_ov3


def build_cycle_plus_blockers(girth_len, K, k):
    """Build G = C_{girth_len} with PR weighting into [k], attach full B_{K,k} at every vertex,
    and assign the canonical weighting into [K]."""
    assert girth_len % 2 == 0 and girth_len >= 6
    n = girth_len
    side = [i % 2 for i in range(n)]
    edges = [(i, (i + 1) % n) for i in range(n)]
    # Construct a non-trivial PR weighting of C_n into [k]:
    if k == 3:
        if n % 3 == 0:
            pattern = [1, 2, 3]
            w = [pattern[i % 3] for i in range(n)]
        else:
            # Universal PR pattern into [3] for any even n >= 6: alternating 1 with {3, 2}.
            w = [1 if i % 2 == 0 else (3 if (i // 2) % 2 == 0 else 2) for i in range(n)]
    else:
        w = [1 if i % 2 == 0 else k for i in range(n)]
    assert check_pr_pred_form(n, edges, w)

    # Now attach full blocker B_{K,k} at every host vertex x in 0..n-1.
    t = K - k
    next_id = n

    def add_v(s):
        nonlocal next_id
        vid = next_id
        next_id += 1
        side.append(s)
        return vid

    def add_T(parent_v, depth_below_root, i_level, edge_w):
        r = add_v(1 - side[parent_v])
        edges.append((parent_v, r))
        w.append(edge_w)
        if i_level > 0:
            for _ in range(i_level):
                add_T(r, depth_below_root + 1, i_level - 1, depth_below_root + 1)
        return r

    for x in range(n):
        # Path x - z_t - z_{t-1} - ... - z_0
        z = [None] * (t + 1)
        z[t] = add_v(1 - side[x])
        edges.append((x, z[t]))
        w.append(K)
        for s in range(t, 0, -1):
            z[s - 1] = add_v(1 - side[z[s]])
            edges.append((z[s], z[s - 1]))
            w.append(s)
        for s in range(1, t + 1):
            # pendant leaf y_s at z_{s-1}
            y_s = add_v(1 - side[z[s - 1]])
            edges.append((z[s - 1], y_s))
            w.append(s)
            # K - s copies of T_{K-s+1} with root edges weighted s+1 .. K
            for j in range(K - s):
                add_T(z[s - 1], 0, K - s + 1, s + 1 + j)

    return next_id, side, edges, w


def build_p4_plus_b65():
    """Build the full graph P_4 + B_{6,5} (39,156 vertices) with host weights (3, 6, 3),
    inner blocker pairs (m, mu) = (2, 1), outer blocker pairs (6, 1), and canonical
    exhaustion-tree weights into [6]."""
    K, k = 6, 5
    edges = [(0, 1), (1, 2), (2, 3)]
    w = [3, 6, 3]
    next_id = 4

    def add_v():
        nonlocal next_id
        vid = next_id
        next_id += 1
        return vid

    def add_T(parent_v, depth_below_root, i_level, edge_w):
        r = add_v()
        edges.append((parent_v, r))
        w.append(edge_w)
        if i_level > 0:
            for _ in range(i_level):
                add_T(r, depth_below_root + 1, i_level - 1, depth_below_root + 1)

    # Outer vertices (0, 3) get (m, mu) = (6, 1); inner vertices (1, 2) get (m, mu) = (2, 1).
    attach_w = [6, 2, 2, 6]
    for x in range(4):
        z1 = add_v()
        z0 = add_v()
        y1 = add_v()
        edges.append((x, z1))
        w.append(attach_w[x])
        edges.append((z1, z0))
        w.append(1)
        edges.append((z0, y1))
        w.append(1)
        # K - 1 = 5 copies of T_6 attached to z0 with root edges weighted 2..6
        for j in range(K - 1):
            add_T(z0, 0, K, 2 + j)

    return next_id, edges, w


def is_twin_free(n, edges):
    nbrs = [set() for _ in range(n)]
    for u, v in edges:
        nbrs[u].add(v)
        nbrs[v].add(u)
    counts = Counter(frozenset(s) for s in nbrs)
    return all(c == 1 for c in counts.values())


def max_degree(n, edges):
    deg = [0] * n
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    return max(deg, default=0)


def check_lemma_d_shift(n, side, edges, labels_g):
    """Apply the (<=) construction of Lemma D and verify exact injective digraph labeling."""
    L = len(labels_g[0])
    assert all(len(lbl) == L for lbl in labels_g)
    digraph_lbl = []
    for x in range(n):
        if side[x] == 0:
            digraph_lbl.append((("A", x),) + labels_g[x])
        else:
            digraph_lbl.append(labels_g[x] + (("B", x),))
    # Injectivity and length L + 1
    if len(set(digraph_lbl)) != n:
        return False
    if any(len(lbl) != L + 1 for lbl in digraph_lbl):
        return False
    arcs = set()
    for u, v in edges:
        if side[u] == 1:
            u, v = v, u
        arcs.add((u, v))
    # Check ALL ordered pairs (x, y) including loops x == y
    for x in range(n):
        for y in range(n):
            o = ov_str(digraph_lbl[x], digraph_lbl[y])
            has_proper = 0 < o < L + 1
            if has_proper != ((x, y) in arcs):
                return False
    return True


def set_partitions(n):
    """Yield every set partition of range(n) as a restricted growth string."""
    if n == 0:
        yield ()
        return
    out = [0] * n

    def rec(i, top):
        if i == n:
            yield tuple(out)
            return
        for b in range(top + 2):
            out[i] = b
            yield from rec(i + 1, max(top, b))

    yield from rec(1, 0)


def no_labeling_below(n, side, edges, r):
    """Exhaustively show that G has no overlap labeling of length L < r.

    Only r <= 2 is supported. Length 0 gives no overlap at all, so it
    exists iff E is empty. A length-1 labeling overlaps iff two labels are
    equal, so up to renaming symbols it is a set partition of V(G), and
    all of them are enumerated. Returns (ok, labelings_examined).
    """
    assert r <= 2
    arcs = set()
    for u, v in edges:
        arcs.add((u, v) if side[u] == 0 else (v, u))
    pairs = [(u, v) for u in range(n) for v in range(n)
             if side[u] == 0 and side[v] == 1]
    examined = 0
    for L in range(r):
        if L == 0:
            examined += 1
            if not arcs:
                return False, examined
            continue
        for part in set_partitions(n):
            examined += 1
            if all((part[u] == part[v]) == ((u, v) in arcs)
                   for u, v in pairs):
                return False, examined
    return True, examined


def main() -> None:
    e = Emitter()

    # 1. Exhaustion-tree sizes |T_i| (i = 0..7) and blocker sizes |B_{K,3}| (K = 4..7)
    t_sizes = exh_sizes(7)
    # Independent factorial formula check: |T_i| = sum_{j=0}^i i!/j!
    fact = [1]
    for i in range(1, 8):
        fact.append(fact[-1] * i)
    t_fact_ok = all(
        t_sizes[i] == sum(fact[i] // fact[j] for j in range(i + 1))
        for i in range(8)
    )
    e.check("exh_tree_factorial_identity", t_fact_ok)

    b43 = blocker_size(4, 3, t_sizes)
    b53 = blocker_size(5, 3, t_sizes)
    b63 = blocker_size(6, 3, t_sizes)
    b73 = blocker_size(7, 3, t_sizes)
    b54 = blocker_size(5, 4, t_sizes)
    b64 = blocker_size(6, 4, t_sizes)

    # 2. Exact tree DP verification of Lemma E, Corollary E1, and Lemma G
    e1_cases = 0
    e1_all_ok = True
    t_no_pr_ok = True
    for K in (4, 5, 6):
        dp = TreeDP(K)
        if dp.T_root_feasible(K + 1) or not dp.T_root_feasible(K):
            t_no_pr_ok = False
        for j in range(1, K + 1):
            for m in range(1, K + 1):
                # Vertex c joined to root of T_j with edge weight m and to a leaf with edge weight m
                tj_m = dp.T_table(j, {m})
                leaf_m = frozenset([(m, 0)])
                feas = bool(dp.combine_children([tj_m, leaf_m]))
                e1_cases += 1
                if feas != (m <= K - j):
                    e1_all_ok = False
    e.check("exh_tree_TK_vs_TKplus1", t_no_pr_ok)
    e.check("corollary_E1_exact_iff", e1_all_ok)

    # Lemma G exact interface check across all 15 pairs (K, k) with 4 <= K <= 8, 3 <= k < K
    lg_pairs = [(K, k) for K in range(4, 9) for k in range(3, K)]
    lg_all_ok = True
    lg_pin_checks = 0
    for K, k in lg_pairs:
        dp = TreeDP(K)
        got = dp.blocker_interface(k)
        want = {(m, mu) for mu in range(K - k, K) for m in range(mu + 1, K + 1)}
        if got != want:
            lg_all_ok = False
        t = K - k
        for s in range(1, t + 1):
            if s < t:
                bad_f = dp.blocker_interface(k, pin_f={s: set(range(1, K + 1)) - {s}})
                lg_pin_checks += 1
                if bad_f:
                    lg_all_ok = False
            for val in range(1, K + 1):
                bad_y = dp.blocker_interface(
                    k, pin_f={s: {val}}, pin_y={s: set(range(1, K + 1)) - {val}}
                )
                lg_pin_checks += 1
                if bad_y:
                    lg_all_ok = False
    e.check("lemma_G_exact_interface_and_pins", lg_all_ok)

    # 3. Exhaustive tree sweep: all non-isomorphic trees n=2..6 into [2],[3] and n=2..5 into [4]
    tree_total_w = 0
    tree_pr_w = 0
    tree_exact_ok = True
    tree_walk_ok = True
    for k, nmax in ((2, 6), (3, 6), (4, 5)):
        for n in range(2, nmax + 1):
            for edges in non_iso_trees(n):
                side = bipartite_sides(n, edges)
                m = len(edges)
                for wt in itertools.product(range(1, k + 1), repeat=m):
                    w = list(wt)
                    tree_total_w += 1
                    pr_pred = check_pr_pred_form(n, edges, w)
                    pr_path = check_pr_path_form(n, edges, w)
                    if pr_pred != pr_path:
                        tree_exact_ok = False
                    if pr_pred:
                        tree_pr_w += 1
                        lbl = section31_construct(n, side, edges, w)
                        if lbl is None:
                            tree_exact_ok = False
                        else:
                            plbl = pad_labels(side, lbl, k)
                            if not verify_exact_labeling(side, edges, w, plbl, exact_len=k):
                                tree_exact_ok = False
                        if longest_descending_walk(n, edges, w) > k + 1:
                            tree_walk_ok = False
    e.check("exhaustive_trees_lemma3_exact", tree_exact_ok)
    e.check("exhaustive_trees_lemma4_walk_bound", tree_walk_ok)

    # 4. C_6 non-strict PR counterexample (2, 4, 2, 2, 3, 1) from Chikhi et al.
    c6_edges = [(i, (i + 1) % 6) for i in range(6)]
    c6_side = [i % 2 for i in range(6)]
    c6_w = [2, 4, 2, 2, 3, 1]
    c6_is_pr = check_pr_pred_form(6, c6_edges, c6_w) and check_pr_path_form(6, c6_edges, c6_w)
    c6_lbl = section31_construct(6, c6_side, c6_edges, c6_w)
    c6_s31_fails = (c6_lbl is None) or (not verify_exact_labeling(c6_side, c6_edges, c6_w, c6_lbl))
    c6_unachievable = not c6_242231_achievable_length4()
    e.check("c6_counterexample_pr_but_unachievable", c6_is_pr and c6_s31_fails and c6_unachievable)

    # 5. Full-graph Theorem C / Proposition A' / Lemma P / Lemma C string-level replay
    n30, side30, edges30, w30 = build_cycle_plus_blockers(30, 4, 3)
    pr30 = check_pr_pred_form(n30, edges30, w30)
    lbl30 = pad_labels(side30, section31_construct(n30, side30, edges30, w30), 4)
    exact30 = verify_exact_labeling(side30, edges30, w30, lbl30, exact_len=4)
    tf30 = is_twin_free(n30, edges30)
    md30 = max_degree(n30, edges30)
    e.check("c30_blocker43_full_string_replay", pr30 and exact30 and tf30 and md30 == 5)

    n22, side22, edges22, w22 = build_cycle_plus_blockers(22, 4, 3)
    pr22 = check_pr_pred_form(n22, edges22, w22)
    lbl22 = pad_labels(side22, section31_construct(n22, side22, edges22, w22), 4)
    exact22 = verify_exact_labeling(side22, edges22, w22, lbl22, exact_len=4)
    tf22 = is_twin_free(n22, edges22)
    md22 = max_degree(n22, edges22)
    e.check("c22_blocker43_propAprime_replay", pr22 and exact22 and tf22 and md22 == 5)

    # 6. Remark after Theorem B: full-graph P_4 + B_{6,5} truncation counterexample
    n65, edges65, w65 = build_p4_plus_b65()
    b65_expected = 4 * (1 + blocker_size(6, 5, t_sizes))
    p4_edges = [(0, 1), (1, 2), (2, 3)]
    p4_trunc_w = [min(x, 5) for x in (3, 6, 3)]
    trunc65_ok = (
        n65 == b65_expected
        and all(1 <= wt <= 6 for wt in w65)
        and check_pr_pred_form(n65, edges65, w65)
        and check_pr_path_form(n65, edges65, w65)
        and not check_pr_pred_form(4, p4_edges, p4_trunc_w)
        and not check_pr_path_form(4, p4_edges, p4_trunc_w)
    )
    e.check("truncation_65_counterexample", trunc65_ok)

    # 7. Lemma D exact digraph shift verification on 4 concrete bipartite graphs
    lemma_d_graphs = [
        ("K2", 2, [(0, 1)], [1], 1),
        ("P3", 3, [(0, 1), (1, 2)], [1, 1], 1),
        ("P4", 4, [(0, 1), (1, 2), (2, 3)], [1, 2, 1], 2),
        ("C8", 8, [(i, (i + 1) % 8) for i in range(8)], [1, 2, 1, 2, 1, 2, 1, 2], 2),
    ]
    lemma_d_ok = True
    lemma_d_pairs = 0
    lower_ok = True
    lower_examined = 0
    for _, gn, gedges, gw, gr in lemma_d_graphs:
        gside = bipartite_sides(gn, gedges)
        # Lower bound r(G) >= gr: no labeling of any length L < gr exists.
        ok, examined = no_labeling_below(gn, gside, gedges, gr)
        lower_ok = lower_ok and ok
        lower_examined += examined
        glbl = pad_labels(gside, section31_construct(gn, gside, gedges, gw), gr)
        if not verify_exact_labeling(gside, gedges, gw, glbl, exact_len=gr):
            lemma_d_ok = False
        if not check_lemma_d_shift(gn, gside, gedges, glbl):
            lemma_d_ok = False
        lemma_d_pairs += gn * gn
    e.check("lemma_D_digraph_shift_exact", lemma_d_ok)
    e.check("lemma_D_test_graph_lower_bounds", lower_ok)

    # Emit exact computed values
    e.emit("T_size_0", t_sizes[0], note="|T_0|")
    e.emit("T_size_1", t_sizes[1], note="|T_1|")
    e.emit("T_size_2", t_sizes[2], note="|T_2|")
    e.emit("T_size_3", t_sizes[3], note="|T_3|")
    e.emit("T_size_4", t_sizes[4], note="|T_4|")
    e.emit("T_size_5", t_sizes[5], note="|T_5|")
    e.emit("T_size_6", t_sizes[6], note="|T_6|")
    e.emit("T_size_7", t_sizes[7], note="|T_7|")

    e.emit("B43_size", b43, note="|B_{4,3}| vertices besides host vertex x")
    e.emit("B53_size", b53, note="|B_{5,3}| vertices besides host vertex x")
    e.emit("B63_size", b63, note="|B_{6,3}| vertices besides host vertex x")
    e.emit("B73_size", b73, note="|B_{7,3}| vertices besides host vertex x")
    e.emit("B54_size", b54, note="|B_{5,4}| vertices besides host vertex x")
    e.emit("B64_size", b64, note="|B_{6,4}| vertices besides host vertex x")

    e.emit("E1_dp_cases", e1_cases, note="Exact tree-DP (K,j,m) cases verified for Corollary E1")
    e.emit("lemmaG_dp_pairs", len(lg_pairs), note="Exact (K,k) pairs verified by tree DP for Lemma G")
    e.emit("lemmaG_dp_pins", lg_pin_checks, note="Exact spine/leaf forcing pin checks for Lemma G")

    e.emit("tree_weightings_checked", tree_total_w, note="Total weightings over non-isomorphic trees")
    e.emit("tree_pr_weightings_exact", tree_pr_w, note="PR weightings realized exactly by Section 3.1")

    e.emit("c30_blocker_verts", n30, note="|V(C_30 + B_{4,3})|")
    e.emit("c30_blocker_edges", len(edges30), note="|E(C_30 + B_{4,3})|")
    e.emit("c30_blocker_maxdeg", md30, note="Delta(C_30 + B_{4,3})")
    e.emit("c22_blocker_verts", n22, note="|V(C_22 + B_{4,3})|")
    e.emit("c22_blocker_edges", len(edges22), note="|E(C_22 + B_{4,3})|")
    e.emit("p4_b65_verts", n65, note="|V(P_4 + B_{6,5})|")

    e.emit("lemmaD_graphs_checked", len(lemma_d_graphs), note="Bipartite graphs verified for Lemma D")
    e.emit("lemmaD_ordered_pairs", lemma_d_pairs, note="Ordered vertex pairs checked for Lemma D")
    e.emit("lemmaD_lower_labelings", lower_examined,
           note="Length-0 and length-1 labelings (up to renaming) ruled out for the Lemma D lower bounds")

    e.save()


if __name__ == "__main__":
    main()
