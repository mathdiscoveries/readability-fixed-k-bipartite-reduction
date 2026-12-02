# Lean-facing claims: readability-fixed-k-bipartite-reduction

Target `ReadabilityFixedKBipartiteReduction`; frozen statements in
`ReadabilityFixedKBipartiteReduction/Spec.lean` (sha256
`ae2d3c2d4aec864d9f24b57769b5bec049031227d92fd77211ffbcdf20426c24`, Google Gemini author,
**22** unconditional Spec theorems proved in `ReadabilityFixedKBipartiteReduction/Main.lean` and
axiom-checked alongside all remaining public theorems in `Verify.lean` — 300 public theorems
total, pure kernel, standard axioms only).

Scope ceiling: P4-rule characterization of fixed-`k` bipartite readability (`r(G) <= k`) at high
girth / on forests, forcing-tree reduction `G -> G + B_{K,3}` from `k = 3` to every fixed `K >= 4`,
digraph embedding `r(D_G) = r(G) + 1`, gap-one preservation, degree bound `2^(Delta - 1)`, and the
unconditional reduction cores and polynomial-size certificate characterizations for Corollaries C1
and D1. Does NOT formalize `(H3)` (`readability-three` Theorem 2) or the
complexity-class / Turing-machine polynomial-time NP-completeness wrappers (outside-Lean claims
`C23` and `C24`), digraph readability at `k = 3`, `k` in binary input, or fixed finite alphabets.

## Source

Every `informal_statement` below occurs verbatim (whitespace-normalised) in `sources/theorem.md`
(byte-identical to `object/theorem.md`, sha256
`5de850081b8db71406f9fb89ec9ae8ccac163a05d9546a9d8660a02924376fe8`), read alongside
`sources/record-notes.md` (sha256 `044fc1ef143ec08819d40c4f4dcec96391f184f6fcf166ae1384ff04e35b06d6`).

## Claims with a Spec theorem (22 of 22)

| claim_id | is_main | informal_statement (verbatim from `sources/theorem.md`) | Spec theorem | Blind theorem | Equiv bridge |
|---|---|---|---|---|---|
| C1 | false | `r(G) = 0 iff E is empty.` | `readability_eq_zero_iff` | `readability_eq_zero_iff` | `readability_eq_zero_iff_equiv` |
| C2 | false | `**Lemma 1 (padding).** An overlap labeling with all strings of length <= L (empty strings allowed) yields one with all strings of length exactly L and the same weighting.` | `lemma1_padding` | `lemma1_padding` | `lemma1_padding_equiv` |
| C3 | false | `**Lemma 2 (necessity; Lemma 3.1 of arXiv:1504.04616).** The weighting of an overlap labeling satisfies PR.` | `lemma2_necessity` | `lemma2_necessity` | `lemma2_necessity_equiv` |
| C4 | false | `**Lemma 3 (forests).** On a bipartite forest with a PR weighting, the construction of arXiv:1504.04616 Section 3.1 gives an overlap labeling whose weighting is w (re-proof of the tree case of their Lemma 3.3).` | `lemma3_forests` | `lemma3_forests` | `lemma3_forests_equiv` |
| C5 | false | `**Lemma 4 (locality).** For a C4-free bipartite graph with a PR weighting into [k]: the final label at x depends only on the set D(x) of last edges of descending walks from x; a symbol (e, i) occurs in l(x) only if e is in D(x); every descending walk has at most k + 1 edges.` | `lemma4_locality` | `lemma4_locality` | `lemma4_locality_equiv` |
| C6 | true | `**Theorem A (characterization).** Let k >= 1 and let G be bipartite and either a forest or of girth >= 6k + 6. Then r(G) <= k iff E has a weighting into [k] that satisfies PR. Moreover every PR weighting into [k] of such a G is the weighting of an overlap labeling with all strings of length k.` | `theoremA` | `theoremA` | `theoremA_equiv` |
| C7 | true | `**Proposition A' (smaller girth).** Theorem A holds with girth >= 4k + 6 in place of 6k + 6.` | `propA_prime` | `propositionA'` | `propA_prime_equiv` |
| C8 | false | `if T_i (i >= 1) is rooted at v and K - t0 < i, not all i child edges of v in the copy weigh > t0;` | `lemmaE` | `lemmaE` | `lemmaE_equiv` |
| C9 | false | `if c is joined to the root of a copy of T_j (j >= 1) and another edge at c has the same weight m as that edge, then m <= K - j.` | `corollaryE1` | `corollaryE1` | `corollaryE1_equiv` |
| C10 | false | `**Lemma G (forcing).** In a C4-free bipartite G' containing B_{K,k} attached at x, every PR weighting into [K] has w(z_{s-1} y_s) = w(f_s) = s for s < t, and K - k <= w(f_t) < w(e) <= K with pred_{z_t}(e) = w(f_t).` | `lemmaG` | `lemmaG` | `lemmaG_of_spec` |
| C11 | false | `**Lemma C (canonical weighting).** A PR weighting of a C4-free bipartite G into [k] extends by the canonical blocker weighting to a PR weighting of G' into [K].` | `lemmaC` | `lemmaC` | `lemmaC_equiv` |
| C12 | true | `**Theorem B (weighting transfer).** Let K > k >= 1, let G be bipartite with no 4-cycle, and let K >= 2k - 1 or (K, k) = (4, 3). Then G has a PR weighting into [k] iff G' = G + B_{K,k} has a PR weighting into [K].` | `theoremB` | `theoremB` | `theoremB_equiv` |
| C13 | true | `**Lemma P (properties of G').** Let G be bipartite with V(G) nonempty, let K > k >= 1 and G' = G + B_{K,k}. Then G' is bipartite; G' is connected iff G is; girth(G') = girth(G); Delta(G') = max(Delta(G) + 1, K + 1); \|V(G')\| = \|V(G)\| (1 + \|B_{K,k}\|), with \|B_{K,k}\| = 1 + sum_{s=1..t} ((K - s) \|T_{K-s+1}\| + 2); and G' is twin-free whether or not G is.` | `lemmaP` | `lemmaP` | `lemmaP_equiv` |
| C14 | true | `**Theorem C (reduction from 3 to every K >= 4).** Let K >= 4 and let G be bipartite of girth >= 6K + 6, or a forest. Then r(G) <= 3 iff r(G + B_{K,3}) <= K.` | `theoremC` | `theoremC` | `theoremC_equiv` |
| C15 | true | `**Lemma D (digraph embedding).** If G is bipartite with E nonempty, then r(D_G) = r(G) + 1.` | `lemmaD` | `lemmaD` | `lemmaD_equiv` |
| C16 | false | `**Proposition 6.1 (the reduction keeps the gap at one).** Let K >= 4 and let G be bipartite with V(G) nonempty and girth >= 6K + 12, G' = G + B_{K,3}. Then r(G') >= K; r(G') = K iff r(G) <= 3; and r(G') = K + 1 if r(G) = 4.` | `prop6_1` | `proposition6_1` | `prop6_1_equiv` |
| C17 | false | `**Section 8 item 4 (degree bound).** If Delta(G) >= 1 and G is a forest or has girth >= 6 * 2^(Delta - 1) + 6, then r(G) <= 2^(Delta - 1).` | `sec8_degree_bound` | `section8_degree_bound` | `sec8_degree_bound_equiv` |
| C18 | false | `connected twin-free bipartite graphs with girth >= g and Delta <= K + 1` | `c1_reduction_core` | `corollaryC1_reduction_core` | `c1_reduction_core_equiv` |
| C19 | false | `READ<=k is the decision problem "given G, is r(G) <= k?"; the input size is \|V\| + \|E\|.` | `c1_np_certificate` | `corollaryC1_certificate` | `c1_np_certificate_equiv` |
| C20 | false | `digraphs D_G with G connected, twin-free, bipartite, of girth >= g (any fixed g) and Delta(G) <= k.` | `d1_reduction_core_four` | `corollaryD1_reduction_core_four` | `d1_reduction_core_four_equiv` |
| C21 | false | `G connected, twin-free, bipartite, of girth >= g (any fixed g) and Delta(G) <= k.` | `d1_reduction_core_ge_five` | `corollaryD1_reduction_core_succ` | `d1_reduction_core_ge_five_equiv` |
| C22 | false | `An overlap labeling of a digraph D = (V, A) assigns strings of one common length L so that for all ordered pairs (x, y), x = y included: (x, y) in A iff 0 < ov(l(x), l(y)) < L. It is injective if the strings are distinct, and r(D) is the least L admitting an injective overlap labeling (arXiv:1504.04616 Section 2).` | `d1_np_certificate` | `corollaryD1_certificate` | `d1_np_certificate_equiv` |

## Outside-Lean claims (conditional `(H3)` & NP-completeness wrappers, 2 claims)

| claim_id | is_main | outside_lean_class | informal_statement (verbatim from `sources/theorem.md`) | outside_lean_barrier |
|---|---|---|---|---|
| C23 | false | `external_literature_not_in_mathlib` | `**Corollary C1 (conditional on readability-three Theorem 2).** Assuming (H3), for every fixed K >= 4 and every fixed g, READ<=K restricted to connected twin-free bipartite graphs with girth >= g and Delta <= K + 1 is NP-complete.` | External hypothesis `(H3)` (`readability-three` Theorem 2, kept explicitly conditional in every statement) and complexity-class / Turing-machine polynomial-time wrapper ("NP-complete", polynomial-time many-one computability of `G -> G + B_{K,3}` and certificate verification): Mathlib v4.35.0 defines no complexity classes `P` or `NP` and no polynomial-time many-one reductions (`Turing.TM2ComputableInPolyTime.comp` is an open `proof_wanted`), while all underlying graph-theoretic reduction, property-preservation, size, and certificate equivalences are proved unconditionally in `c1_reduction_core` and `c1_np_certificate`. |
| C24 | false | `external_literature_not_in_mathlib` | `**Corollary D1 (conditional on readability-three Theorem 2).** Assuming (H3), for every fixed k >= 4 the problem "given a digraph D, is r(D) <= k?" is NP-complete, already for digraphs D_G with G connected, twin-free, bipartite, of girth >= g (any fixed g) and Delta(G) <= k.` | External hypothesis `(H3)` (`readability-three` Theorem 2, kept explicitly conditional in every statement; using `g' = max(g, 8)` at `k = 4` per `sources/record-notes.md`) and complexity-class / Turing-machine polynomial-time wrapper ("NP-complete", polynomial-time many-one computability of `G -> D_G` / `G -> D_{G + B_{K,3}}` and digraph certificate verification): Mathlib v4.35.0 defines no complexity classes `P` or `NP` and no polynomial-time many-one reductions (`Turing.TM2ComputableInPolyTime.comp` is an open `proof_wanted`), while all underlying graph-theoretic reduction, property-preservation, size, and certificate equivalences are proved unconditionally in `d1_reduction_core_four`, `d1_reduction_core_ge_five`, and `d1_np_certificate`. |

Every Spec theorem name above is in `ReadabilityFixedKBipartiteReduction`, every Blind
theorem in `ReadabilityFixedKBipartiteReductionBlind`, every bridge in
`ReadabilityFixedKBipartiteReduction.SpecEquiv`, and every non-vacuity witness
`<thm>_nonvacuous` in `ReadabilityFixedKBipartiteReduction.Sanity`. Note that `lemmaG_of_spec`
is proved in the strict-strengthening direction `Spec -> Blind` (`Spec.lemmaG` additionally
asserts `w(z_{t-1} y_t) = w(f_t)` at `s = t`).
