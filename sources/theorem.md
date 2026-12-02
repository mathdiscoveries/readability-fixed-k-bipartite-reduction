# Frozen statement: readability-fixed-k-bipartite-reduction (P1)

Frozen 2026-12-01 by the pod manager. Sources of record:
`shadow/CS-readability-k/results.md` (commit 01f391e, sha256 `25722398...`)
read with its dated notes `shadow/CS-readability-k/errata.md` (commit
52bc787, sha256 `0929d238...`, items 1-17), and the statement already frozen
for the Stage-1 blind seats, `shadow/CS-readability-k-object/statement.md`
(01f391e, sha256 `b2464080...`). Where they differ, the errata win. Full
hashes and the map to the proof are in `object/proof.md`. After the pin
(`proof-of-record.json`) this file and `object/proof.md` are never edited;
later changes are dated addenda in separate files.

## Definitions (fidelity to Chikhi et al. is audit item F1)

- Bipartite graphs are G = (V_s, V_p, E), finite and simple, with E a subset
  of V_s x V_p. For strings x, y and 1 <= i <= min(|x|, |y|), *x overlaps y
  by i* if the suffix of x of length i equals the prefix of y of length i.
  ov(x, y) is the least such i, or 0 if there is none.
- An *overlap labeling* of G assigns a string over an unrestricted alphabet
  to every vertex so that for all u in V_s, v in V_p:
  uv in E iff ov(l(u), l(v)) > 0. Labels need not be distinct. The
  *readability* r(G) is the least L such that G has an overlap labeling with
  all strings of length exactly L (by Lemma 1 below, equivalently the least
  maximum length over all overlap labelings). r(G) = 0 iff E is empty.
  READ<=k is the decision problem "given G, is r(G) <= k?"; the input size is
  |V| + |E|.
- G is *twin-free* if no two distinct vertices have the same neighbourhood
  (the strong form; it implies the same-side form). Girth is the length of a
  shortest cycle (infinite for a forest). Delta(G) is the maximum degree.
  [k] = {1, ..., k}.
- A *weighting* is a map w : E -> {1, 2, ...}; it is *into [k]* if all its
  values are <= k. The weighting of an overlap labeling l is
  w_l(uv) = ov(l(u), l(v)).
- *P4-rule (PR)* (arXiv:1504.04616 Section 3.1): w satisfies PR if, for
  every induced path with edges e1, e2, e3 in this order, w(e2) >= w(e1) and
  w(e2) >= w(e3) imply w(e2) >= w(e1) + w(e3).
- *Exhaustion trees* (arXiv:1504.04616 Theorem 4.3): T_0 is one vertex;
  T_i is a root joined to the roots of i disjoint copies of T_{i-1}.
- *Blocker B_{K,k}* (K > k >= 1, t = K - k), attached at a vertex x: a path
  z_0, z_1, ..., z_t, x with edges f_s = z_{s-1} z_s (1 <= s <= t) and
  e = z_t x; and at z_{s-1}, for each s = 1, ..., t, one pendant leaf y_s and
  K - s pendant copies of T_{K-s+1}, each joined to z_{s-1} by an edge to its
  root. It is a tree, and its vertices other than x have no other
  neighbours. |B_{K,k}| counts its vertices other than x.
- For bipartite G and K > k, G' = G + B_{K,k} is G with a separate blocker
  B_{K,k} attached at every vertex of G. Edges of G are *host* edges.
- For bipartite G, D_G is the digraph on V_s u V_p with an arc (u, v) for
  each uv in E, u in V_s, v in V_p. An overlap labeling of a digraph
  D = (V, A) assigns strings of one common length L so that for all ordered
  pairs (x, y), x = y included: (x, y) in A iff 0 < ov(l(x), l(y)) < L. It is
  injective if the strings are distinct, and r(D) is the least L admitting
  an injective overlap labeling (arXiv:1504.04616 Section 2).

## Unconditional results (headline)

**Theorem A (characterization).** Let k >= 1 and let G be bipartite and
either a forest or of girth >= 6k + 6. Then r(G) <= k iff E has a weighting
into [k] that satisfies PR. Moreover every PR weighting into [k] of such a G
is the weighting of an overlap labeling with all strings of length k.

**Proposition A' (smaller girth).** Theorem A holds with girth >= 4k + 6 in
place of 6k + 6.

**Theorem B (weighting transfer).** Let K > k >= 1, let G be bipartite with
no 4-cycle, and let K >= 2k - 1 or (K, k) = (4, 3). Then G has a PR weighting
into [k] iff G' = G + B_{K,k} has a PR weighting into [K].

**Lemma P (properties of G').** Let G be bipartite with V(G) nonempty, let
K > k >= 1 and G' = G + B_{K,k}. Then G' is bipartite; G' is connected iff G
is; girth(G') = girth(G); Delta(G') = max(Delta(G) + 1, K + 1);
|V(G')| = |V(G)| (1 + |B_{K,k}|), with
|B_{K,k}| = 1 + sum_{s=1..t} ((K - s) |T_{K-s+1}| + 2); and G' is twin-free
whether or not G is.

**Theorem C (reduction from 3 to every K >= 4).** Let K >= 4 and let G be
bipartite of girth >= 6K + 6, or a forest. Then
r(G) <= 3 iff r(G + B_{K,3}) <= K.

**Lemma D (digraph embedding).** If G is bipartite with E nonempty, then
r(D_G) = r(G) + 1.

## Conditional corollaries (conditional on readability-three Theorem 2)

(H3) is Theorem 2 of the sibling pod `readability-three-bipartite-np-complete`
(`pods/readability-three-bipartite-np-complete/object/theorem.md`): for every
fixed g >= 8, READ<=3 restricted to connected twin-free bipartite graphs with
girth >= g and Delta <= 4 is NP-complete. It is used as a black box and is not
claimed here. Every sentence that states C1 or D1, in every title, abstract
and summary line, keeps the words "conditional on readability-three
Theorem 2" until that pod's Theorem 2 passes its own S2.

**Corollary C1 (conditional on readability-three Theorem 2).** Assuming (H3),
for every fixed K >= 4 and every fixed g, READ<=K restricted to connected
twin-free bipartite graphs with girth >= g and Delta <= K + 1 is
NP-complete. Exact dependence: C1 uses (H3) only as "READ<=3 is NP-hard on
connected twin-free bipartite graphs of girth >= g' and Delta <= 4, for every
fixed g' >= 8"; the inputs it receives are connected, which Lemma P carries
to G'.

**Corollary D1 (conditional on readability-three Theorem 2).** Assuming (H3),
for every fixed k >= 4 the problem "given a digraph D, is r(D) <= k?" is
NP-complete, already for digraphs D_G with G connected, twin-free,
bipartite, of girth >= g (any fixed g) and Delta(G) <= k. Note on the
trivial case of Lemma D: Lemma D assumes E nonempty; the reduction's
instances all have edges, so the case E empty (for example G = K_1) is never
used.

## Supporting statements (proved in the source, not headline)

- **Lemma 1 (padding).** An overlap labeling with all strings of length
  <= L (empty strings allowed) yields one with all strings of length exactly
  L and the same weighting.
- **Lemma 2 (necessity; Lemma 3.1 of arXiv:1504.04616).** The weighting of an
  overlap labeling satisfies PR.
- **Lemma 3 (forests).** On a bipartite forest with a PR weighting, the
  construction of arXiv:1504.04616 Section 3.1 gives an overlap labeling
  whose weighting is w (re-proof of the tree case of their Lemma 3.3).
- **Lemma 4 (locality).** For a C4-free bipartite graph with a PR weighting
  into [k]: the final label at x depends only on the set D(x) of last edges
  of descending walks from x; a symbol (e, i) occurs in l(x) only if e is in
  D(x); every descending walk has at most k + 1 edges.
- **Lemma E, Corollary E1 (exhaustion trees).** For a C4-free bipartite graph
  with a PR weighting into [K]: if T_i (i >= 1) is rooted at v and
  K - t0 < i, not all i child edges of v in the copy weigh > t0; and if c is
  joined to the root of a copy of T_j (j >= 1) and another edge at c has the
  same weight m as that edge, then m <= K - j.
- **Lemma G (forcing).** In a C4-free bipartite G' containing B_{K,k}
  attached at x, every PR weighting into [K] has w(z_{s-1} y_s) = w(f_s) = s
  for s < t, and K - k <= w(f_t) < w(e) <= K with pred_{z_t}(e) = w(f_t).
- **Lemma C (canonical weighting).** A PR weighting of a C4-free bipartite G
  into [k] extends by the canonical blocker weighting to a PR weighting of
  G' into [K].
- **Proposition 6.1 (the reduction keeps the gap at one).** Let K >= 4 and
  let G be bipartite with V(G) nonempty and girth >= 6K + 12,
  G' = G + B_{K,3}. Then r(G') >= K; r(G') = K iff r(G) <= 3; and
  r(G') = K + 1 if r(G) = 4.
- **Section 8 item 4 (degree bound).** If Delta(G) >= 1 and G is a forest or
  has girth >= 6 * 2^(Delta - 1) + 6, then r(G) <= 2^(Delta - 1). (Read
  pred = 0 as the empty case when the colour is c = 1.)

## Not part of the claim

- (H3) itself, i.e. the k = 3 case: the theorem of the sibling pod.
- Any inapproximability ratio beyond 4/3; digraph readability at k = 3;
  membership of READ<=k in NP when k is part of the input in binary.
- That 6k + 6 or 4k + 6 is sharp.
- The Remark of results.md Section 3.5 (girth >= 4k + 4): one reading only.
- The lead of Stage-1 blind Seat 2 (errata item 16): Theorem A at girth
  >= 3k + 2, Theorem B without C4-freeness, Theorem C at girth >= 3K + 2. One
  reader wrote it and no second reader has checked it; it is not a theorem
  of this pod.
- Theorem B for K < 2k - 1 other than (4, 3).
- Any statement about the literature beyond the logged searches.

## Required credits

- Chikhi, Medvedev, Milanic, Raskhodnikova, "On the readability of overlap
  digraphs", arXiv:1504.04616 (DAM 2016): Section 3.1 (the labeling
  construction and setting: C4-free bipartite graph, P4-rule weighting, edges
  in non-decreasing weight), Theorem 3.1 (PR characterizes readability on
  trees; Theorem A extends it to girth >= 6k + 6, resp. 4k + 6), Theorem 3.2
  (factor-2 bracket by the strict rule on C4-free graphs) with its C6
  remark (the non-strict rule is not exact on C6), Lemma 3.1 (= Lemma 2),
  Lemma 3.3 (tree case re-proved as Lemma 3), Theorem 4.3 (exhaustion
  trees), Lemma A.1 (the >= direction of Lemma D), and line 532 (digraph
  readability complexity printed as open; D1 answers it conditionally for
  every fixed k >= 4).
- Chikhi et al., "Bipartite graphs of small readability", arXiv:1805.04765
  (TCS 806, 2020): the definition of readability and Theorem 4.3 (T4).
- Milanic, IWOCA 2015 open problem "Readability of bipartite graphs": "For
  every constant k >= 3, the complexity of the problem of testing if
  r(G) <= k is open." C1 answers it conditionally for every K >= 4.
- Goncalves and Ochem (2009): the closest printed gadget pattern (a vertex
  gadget at every vertex forcing local structure in star-forest partitions);
  their gadgets use cycles, pendants and paths, not exhaustion trees.
- Sibling disclosures: `readability-three-bipartite-np-complete` (whose
  Theorem 2 the corollaries use) and the chain-graph readability package
  (explore-inventor, build-CS, a5b8089). Neither is used in Theorems A, B, C
  or Lemma D.

## Audit items for every verifier (Record, builder, blind)

- **F1 definition fidelity.** Does the definition above agree with
  arXiv:1504.04616 Section 2 and arXiv:1805.04765 on: nonempty overlap
  length i >= 1; whole-string overlap counting for bipartite graphs; labels
  of a bipartite graph not required to be distinct; orientation (suffix of
  the V_s label, prefix of the V_p label); for digraphs, proper overlaps
  0 < ov < L, loops (x = y) included, injectivity? Any disagreement is a
  blocking red until resolved.
- **F2 boundary cases.** V(G) empty in Lemma P and Proposition 6.1;
  Delta = 0 in Section 8 item 4; E empty in Lemma D (errata item 14-15).
- **F3 condition hygiene.** No sentence states C1 or D1 without the words
  "conditional on readability-three Theorem 2".
