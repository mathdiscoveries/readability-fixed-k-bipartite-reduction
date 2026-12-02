/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityFixedKBipartiteReduction.Corollaries

set_option autoImplicit false

/-!
Main entry point discharging all 22 theorems of `ReadabilityFixedKBipartiteReduction.Spec`
with exact statement signatures and pure-kernel proofs.
-/

@[expose] public section

namespace ReadabilityFixedKBipartiteReduction

/-- Boundary property (Definitions): `r(G) = 0` iff `E(G)` is empty. -/
theorem readability_eq_zero_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (hb : IsBip G side) :
    readability G side = 0 ↔ ∀ u v, ¬G.Adj u v :=
  readability_eq_zero_iff_aux G side hb

/-- Lemma 1 (padding): an overlap labeling with all strings of length `≤ L` (empty strings
allowed) yields one with all strings of length exactly `L` and the same weighting. -/
theorem lemma1_padding {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (_hb : IsBip G side) (L : ℕ) (ℓ : V → List ℕ)
    (hlen : ∀ x, (ℓ x).length ≤ L) (hlab : IsOverlapLabeling G side ℓ) :
    ∃ ℓ' : V → List ℕ, (∀ x, (ℓ' x).length = L) ∧ IsOverlapLabeling G side ℓ' ∧
      ∀ u v, side u = false → side v = true → ov (ℓ' u) (ℓ' v) = ov (ℓ u) (ℓ v) :=
  lemma1_padding_aux G side L ℓ hlen hlab

/-- Lemma 2 (necessity; arXiv:1504.04616 Lemma 3.1): the weighting of an overlap labeling
satisfies PR. -/
theorem lemma2_necessity {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (hb : IsBip G side) (ℓ : V → List ℕ) (hlab : IsOverlapLabeling G side ℓ) :
    SatisfiesPR G (labelingWeight side ℓ) :=
  lemma2_necessity_aux G side hb ℓ hlab

/-- Lemma 3 (forests; re-proof of the tree case of arXiv:1504.04616 Lemma 3.3): on a bipartite
forest with a PR weighting, the Section 3.1 construction gives an overlap labeling whose weighting
is `w`. -/
theorem lemma3_forests {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (side : V → Bool) (hb : IsBip G side) (hf : G.IsAcyclic) (w : Sym2 V → ℕ)
    (hw : IsWeighting G w) (hpr : SatisfiesPR G w) (order : List (V × V))
    (ho : IsEdgeOrder G side w order) :
    ∀ u v, side u = false → side v = true →
      (G.Adj u v → ov (buildLabeling w order u) (buildLabeling w order v) = w s(u, v)) ∧
      (¬G.Adj u v → ov (buildLabeling w order u) (buildLabeling w order v) = 0) :=
  lemma3_forests_aux G side hb hf w hw hpr order ho

/-- Lemma 4 (locality): for a `C4`-free bipartite graph with a PR weighting into `[k]`,
(a) the final label at `x` depends only on `D(x)`, (b) symbol `(e, i)` occurs in `ℓ(x)` only if
`e ∈ D(x)`, and (c) every descending walk has at most `k + 1` edges. -/
theorem lemma4_locality {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (side : V → Bool) (k : ℕ) (hb : IsBip G side) (h4 : C4Free G) (w : Sym2 V → ℕ)
    (hw : IntoK G w k) (hpr : SatisfiesPR G w) (order : List (V × V))
    (ho : IsEdgeOrder G side w order) (x : V) :
    (∀ (H : SimpleGraph V) (orderH : List (V × V)),
      H ≤ G → DescLastEdges G order x ⊆ H.edgeSet → IsRestrictedOrder H order orderH →
        buildLabeling w orderH x = buildLabeling w order x) ∧
    (∀ (e : Sym2 V) (i : ℕ), (e, i) ∈ buildLabeling w order x → e ∈ DescLastEdges G order x) ∧
    (∀ (y : V) (p : G.Walk x y), IsDescending order p → p.length ≤ k + 1) :=
  lemma4_locality_aux G side k hb h4 w hw hpr order ho x

/-- Theorem A (characterization): for `k ≥ 1` and bipartite `G` that is either a forest or of
girth `≥ 6k + 6`, `r(G) ≤ k` iff `E` has a PR weighting into `[k]`; moreover every PR weighting
into `[k]` is the weighting of an overlap labeling with all strings of length `k`. -/
theorem theoremA {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (k : ℕ) (hk : 1 ≤ k) (hb : IsBip G side) (hg : ((6 * k + 6 : ℕ) : ℕ∞) ≤ G.egirth) :
    (ReadLe G side k ↔ HasPRWeighting G k) ∧
    (∀ w, IntoK G w k → SatisfiesPR G w →
      ∃ ℓ : V → List ℕ, (∀ x, (ℓ x).length = k) ∧ IsOverlapLabeling G side ℓ ∧
        ∀ u v, side u = false → side v = true → G.Adj u v → ov (ℓ u) (ℓ v) = w s(u, v)) :=
  theoremA_aux G side k hk hb hg

/-- Proposition A' (smaller girth): Theorem A holds with girth `≥ 4k + 6` in place of `6k + 6`. -/
theorem propA_prime {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (k : ℕ) (hk : 1 ≤ k) (hb : IsBip G side) (hg : ((4 * k + 6 : ℕ) : ℕ∞) ≤ G.egirth) :
    (ReadLe G side k ↔ HasPRWeighting G k) ∧
    (∀ w, IntoK G w k → SatisfiesPR G w →
      ∃ ℓ : V → List ℕ, (∀ x, (ℓ x).length = k) ∧ IsOverlapLabeling G side ℓ ∧
        ∀ u v, side u = false → side v = true → G.Adj u v → ov (ℓ u) (ℓ v) = w s(u, v)) :=
  propA_prime_aux G side k hk hb hg

/-- Lemma E (exhaustion trees): in a `C4`-free bipartite graph with a PR weighting into `[K]`, if
`T_i` (`i ≥ 1`) is rooted at `v` and `K - t₀ < i`, then not all `i` child edges of `v` in the copy
have weight `> t₀`. -/
theorem lemmaE {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (K : ℕ) (w : Sym2 V → ℕ) (i : ℕ) (hi : 1 ≤ i) (t₀ : ℤ) (v : V)
    (φ : ExhaustionTreeVert i → V)
    (hb : IsBip G side) (h4 : C4Free G) (hw : IntoK G w K) (hpr : SatisfiesPR G w)
    (ht : (K : ℤ) - t₀ < (i : ℤ)) (hcopy : HasExhaustionTreeCopy G i v φ) :
    ¬∀ u : ExhaustionTreeVert i,
      exhaustionTreeParent i u = some (exhaustionTreeRoot i) → t₀ < (w s(v, φ u) : ℤ) :=
  lemmaE_aux G side K w i hi t₀ v φ hb h4 hw hpr ht hcopy

/-- Corollary E1 (exhaustion trees): in a `C4`-free bipartite graph with a PR weighting into `[K]`,
if `c` is joined by `cy` to the root `y` of a copy of `T_j` (`j ≥ 1`, not using `cy`) and another
edge `cc'` at `c` has the same weight `m` as `cy`, then `m ≤ K - j` (written `m + j ≤ K`). -/
theorem corollaryE1 {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (K : ℕ) (w : Sym2 V → ℕ) (j : ℕ) (hj : 1 ≤ j) (c y c' : V)
    (φ : ExhaustionTreeVert j → V)
    (hb : IsBip G side) (h4 : C4Free G) (hw : IntoK G w K) (hpr : SatisfiesPR G w)
    (hcy : G.Adj c y) (hcopy : HasExhaustionTreeCopy G j y φ)
    (hnotuse : ∀ a b, (exhaustionTreeGraph j).Adj a b → s(φ a, φ b) ≠ s(c, y))
    (hcc' : G.Adj c c') (hne : c' ≠ y) (heq : w s(c, c') = w s(c, y)) :
    w s(c, y) + j ≤ K :=
  corollaryE1_aux G side K w j hj c y c' φ hb h4 hw hpr hcy hcopy hnotuse hcc' hne heq

/-- Lemma G (forcing): in a `C4`-free bipartite `G'` containing `B_{K,k}` (`K > k ≥ 1`,
`t = K - k`) attached at `x`, every PR weighting into `[K]` satisfies `w(z_{s-1} y_s) = w(f_s)`
for all `1 ≤ s ≤ t`, `w(f_s) = s` for `1 ≤ s < t`, and `K - k ≤ w(f_t) < w(e) ≤ K` with
`pred_{z_t}(e) = w(f_t)`. -/
theorem lemmaG {V : Type*} [Fintype V] (G' : SimpleGraph V) (side : V → Bool)
    (K k : ℕ) (hk : 1 ≤ k) (hK : k < K) (x : V) (φ : Option (BlockerVert K k) → V)
    (hb : IsBip G' side) (h4 : C4Free G') (hblk : HasAttachedBlocker G' K k x φ)
    (w : Sym2 V → ℕ) (hw : IntoK G' w K) (hpr : SatisfiesPR G' w) :
    (∀ s : Fin (K - k),
      w s(φ (some (.inl s.castSucc)), φ (some (.inr (.inl s)))) =
      w s(φ (some (.inl s.castSucc)), φ (some (.inl s.succ)))) ∧
    (∀ s : Fin (K - k), s.1 + 1 < K - k →
      w s(φ (some (.inl s.castSucc)), φ (some (.inl s.succ))) = s.1 + 1) ∧
    (∀ s : Fin (K - k), s.1 + 1 = K - k →
      let ztm1 := φ (some (.inl s.castSucc))
      let zt := φ (some (.inl s.succ))
      K - k ≤ w s(ztm1, zt) ∧ w s(ztm1, zt) < w s(zt, x) ∧ w s(zt, x) ≤ K ∧
      predAt G' w zt x = w s(ztm1, zt)) :=
  lemmaG_aux G' side K k hk hK x φ hb h4 hblk w hw hpr

/-- Lemma C (canonical weighting): a PR weighting `wG` of a `C4`-free bipartite `G` into `[k]`
extends by the canonical blocker weighting to a PR weighting of `G' = G + B_{K,k}` into `[K]`. -/
theorem lemmaC {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (K k : ℕ) (hk : 1 ≤ k) (hK : k < K) (hb : IsBip G side) (h4 : C4Free G)
    (wG : Sym2 V → ℕ) (hw : IntoK G wG k) (hpr : SatisfiesPR G wG) :
    IntoK (attachBlockers G K k) (canonicalBlockerWeight K k wG) K ∧
    SatisfiesPR (attachBlockers G K k) (canonicalBlockerWeight K k wG) ∧
    ∀ u v, G.Adj u v → canonicalBlockerWeight K k wG s(.inl u, .inl v) = wG s(u, v) :=
  lemmaC_aux G side K k hk hK hb h4 wG hw hpr

/-- Theorem B (weighting transfer): for `K > k ≥ 1`, `C4`-free bipartite `G`, and `K ≥ 2k - 1`
(written `2k ≤ K + 1`) or `(K, k) = (4, 3)`, `G` has a PR weighting into `[k]` iff
`G' = G + B_{K,k}` has a PR weighting into `[K]`. -/
theorem theoremB {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (K k : ℕ) (hk : 1 ≤ k) (hK : k < K) (hb : IsBip G side) (h4 : C4Free G)
    (hKk : 2 * k ≤ K + 1 ∨ (K = 4 ∧ k = 3)) :
    HasPRWeighting G k ↔ HasPRWeighting (attachBlockers G K k) K :=
  theoremB_aux G side K k hk hK hb h4 hKk

/-- Lemma P (properties of `G'`): for bipartite `G` with `V(G)` nonempty and `K > k ≥ 1`,
`G' = G + B_{K,k}` is bipartite (extending `side`), connected iff `G` is, preserves girth, has
`Δ(G') = max(Δ(G) + 1, K + 1)`, has `|V(G')| = |V(G)| (1 + |B_{K,k}|)` with the closed-form
blocker size, and is strongly twin-free whether or not `G` is. -/
theorem lemmaP {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (side : V → Bool)
    (K k : ℕ) (hk : 1 ≤ k) (hK : k < K) (hb : IsBip G side) :
    (∃ s', ExtendsBip G side K k s') ∧
    ((attachBlockers G K k).Connected ↔ G.Connected) ∧
    (attachBlockers G K k).egirth = G.egirth ∧
    maxDeg (attachBlockers G K k) = max (maxDeg G + 1) (K + 1) ∧
    Fintype.card (V ⊕ V × BlockerVert K k) = Fintype.card V * (1 + blockerSize K k) ∧
    Fintype.card (BlockerVert K k) = blockerSize K k ∧
    TwinFree (attachBlockers G K k) :=
  lemmaP_aux G side K k hk hK hb

/-- Theorem C (reduction from `3` to every `K ≥ 4`): for `K ≥ 4` and bipartite `G` of girth
`≥ 6K + 6` or a forest, `G + B_{K,3}` extends `side` to a bipartition `s'` and satisfies
`r(G) ≤ 3 ↔ r(G + B_{K,3}) ≤ K`. -/
theorem theoremC {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (K : ℕ) (hK : 4 ≤ K) (hb : IsBip G side) (hg : ((6 * K + 6 : ℕ) : ℕ∞) ≤ G.egirth) :
    (∃ s', ExtendsBip G side K 3 s') ∧
    ∀ s', ExtendsBip G side K 3 s' →
      (ReadLe G side 3 ↔ ReadLe (attachBlockers G K 3) s' K) :=
  theoremC_aux G side K hK hb hg

/-- Lemma D (digraph embedding; `≥` direction arXiv:1504.04616 Lemma A.1): for bipartite `G` with
`E` nonempty, `r(D_G) = r(G) + 1`. -/
theorem lemmaD {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (hb : IsBip G side) (hE : ∃ u v, G.Adj u v) :
    digraphReadability (sourceSinkDigraph G side) = readability G side + 1 :=
  lemmaD_aux G side hb hE

/-- Proposition 6.1 (the reduction keeps the gap at one): for `K ≥ 4` and bipartite `G` with
`V(G)` nonempty and girth `≥ 6K + 12`, `G' = G + B_{K,3}` has `r(G') ≥ K`,
`r(G') = K ↔ r(G) ≤ 3`, and `r(G') = K + 1` if `r(G) = 4`. -/
theorem prop6_1 {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (side : V → Bool)
    (K : ℕ) (hK : 4 ≤ K) (hb : IsBip G side) (hg : ((6 * K + 12 : ℕ) : ℕ∞) ≤ G.egirth) :
    (∃ s', ExtendsBip G side K 3 s') ∧
    ∀ s', ExtendsBip G side K 3 s' →
      K ≤ readability (attachBlockers G K 3) s' ∧
      (readability (attachBlockers G K 3) s' = K ↔ readability G side ≤ 3) ∧
      (readability G side = 4 → readability (attachBlockers G K 3) s' = K + 1) :=
  prop6_1_aux G side K hK hb hg

/-- Section 8 item 4 (degree bound): if `G` is bipartite with `Δ(G) ≥ 1` and is a forest or has
girth `≥ 6 · 2^(Δ - 1) + 6`, then `r(G) ≤ 2^(Δ - 1)`. -/
theorem sec8_degree_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (hb : IsBip G side) (hΔ : 1 ≤ maxDeg G)
    (hg : ((6 * 2 ^ (maxDeg G - 1) + 6 : ℕ) : ℕ∞) ≤ G.egirth) :
    ReadLe G side (2 ^ (maxDeg G - 1)) :=
  sec8_degree_bound_aux G side hb hΔ hg

/-- Corollary C1 reduction core (unconditional; NP-completeness wrapper and `(H3)` stay outside
Lean): for `K ≥ 4` and `g : ℕ`, `G ↦ G + B_{K,3}` preserves connectedness, bipartiteness, and
twin-freeness, maps girth `≥ max(g, 6K + 6)` and `Δ ≤ 4` to girth `≥ g` and `Δ ≤ K + 1` with
linear size `|V(G)| (1 + |B_{K,3}|)`, and satisfies `r(G) ≤ 3 ↔ r(G + B_{K,3}) ≤ K`. -/
theorem c1_reduction_core {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (K g : ℕ) (hK : 4 ≤ K) (hb : IsBip G side) (hc : G.Connected) (ht : TwinFree G)
    (hg : ((max g (6 * K + 6) : ℕ) : ℕ∞) ≤ G.egirth) (hΔ : maxDeg G ≤ 4) :
    ∃ s', ExtendsBip G side K 3 s' ∧
      (attachBlockers G K 3).Connected ∧
      TwinFree (attachBlockers G K 3) ∧
      (g : ℕ∞) ≤ (attachBlockers G K 3).egirth ∧
      maxDeg (attachBlockers G K 3) ≤ K + 1 ∧
      Fintype.card (V ⊕ V × BlockerVert K 3) = Fintype.card V * (1 + blockerSize K 3) ∧
      (ReadLe G side 3 ↔ ReadLe (attachBlockers G K 3) s' K) :=
  c1_reduction_core_aux G side K g hK hb hc ht hg hΔ

/-- Corollary C1 NP membership certificate (unconditional): for fixed `K : ℕ`, `r(G) ≤ K` iff `G`
admits a length-`K` overlap labeling over at most `K |V|` symbols. -/
theorem c1_np_certificate {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (hb : IsBip G side) (K : ℕ) :
    ReadLe G side K ↔
      ∃ ℓ : V → List (Fin (K * Fintype.card V)),
        (∀ x, (ℓ x).length = K) ∧ IsOverlapLabeling G side (fun x => (ℓ x).map Fin.val) :=
  c1_np_certificate_aux G side hb K

/-- Corollary D1 reduction core at `k = 4` (unconditional; uses girth `g' = max(g, 8)`):
for connected twin-free bipartite `G` of girth `≥ max(g, 8)` and `Δ(G) ≤ 4`, `G` has girth `≥ g`,
`Δ(G) ≤ 4`, and `r(G) ≤ 3 ↔ r(D_G) ≤ 4` (including the trivial case `E = ∅`). -/
theorem d1_reduction_core_four {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (g : ℕ) (hb : IsBip G side) (hc : G.Connected) (ht : TwinFree G)
    (hg : ((max g 8 : ℕ) : ℕ∞) ≤ G.egirth) (hΔ : maxDeg G ≤ 4) :
    (g : ℕ∞) ≤ G.egirth ∧ maxDeg G ≤ 4 ∧
      (ReadLe G side 3 ↔ DReadLe (sourceSinkDigraph G side) 4) :=
  d1_reduction_core_four_aux G side g hb hc ht hg hΔ

/-- Corollary D1 reduction core at `k = K + 1 ≥ 5` (unconditional): for `K ≥ 4` and `g : ℕ`,
`G ↦ D_{G + B_{K,3}}` maps connected twin-free bipartite `G` of girth `≥ max(g, 6K + 6)` and
`Δ(G) ≤ 4` to `D_{G'}` with `G'` connected, twin-free, bipartite, girth `≥ g`, `Δ(G') ≤ K + 1`,
`|V(G')| = |V(G)| (1 + |B_{K,3}|)`, and `r(G) ≤ 3 ↔ r(D_{G'}) ≤ K + 1`. -/
theorem d1_reduction_core_ge_five {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (K g : ℕ) (hK : 4 ≤ K) (hb : IsBip G side) (hc : G.Connected) (ht : TwinFree G)
    (hg : ((max g (6 * K + 6) : ℕ) : ℕ∞) ≤ G.egirth) (hΔ : maxDeg G ≤ 4) :
    ∃ s', ExtendsBip G side K 3 s' ∧
      (attachBlockers G K 3).Connected ∧
      TwinFree (attachBlockers G K 3) ∧
      (g : ℕ∞) ≤ (attachBlockers G K 3).egirth ∧
      maxDeg (attachBlockers G K 3) ≤ K + 1 ∧
      Fintype.card (V ⊕ V × BlockerVert K 3) = Fintype.card V * (1 + blockerSize K 3) ∧
      (ReadLe G side 3 ↔ DReadLe (sourceSinkDigraph (attachBlockers G K 3) s') (K + 1)) :=
  d1_reduction_core_ge_five_aux G side K g hK hb hc ht hg hΔ

/-- Corollary D1 NP membership certificate (unconditional): for fixed `k : ℕ`, `r(D) ≤ k` iff `D`
admits an injective overlap labeling of some length `L ≤ k` over at most `L |W|` symbols. -/
theorem d1_np_certificate {W : Type*} [Fintype W] (A : W → W → Prop) (k : ℕ) :
    DReadLe A k ↔
      ∃ L ≤ k, ∃ ℓ : W → List (Fin (L * Fintype.card W)),
        Function.Injective ℓ ∧ (∀ x, (ℓ x).length = L) ∧
        ∀ x y, A x y ↔
          (0 < ov ((ℓ x).map Fin.val) ((ℓ y).map Fin.val) ∧
            ov ((ℓ x).map Fin.val) ((ℓ y).map Fin.val) < L) :=
  d1_np_certificate_aux A k

end ReadabilityFixedKBipartiteReduction
