/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityFixedKBipartiteReduction.TheoremC
public import ReadabilityFixedKBipartiteReduction.Digraph

set_option autoImplicit false

/-! Reduction cores and NP membership certificates: Corollaries C1 and D1. -/

@[expose] public section

namespace ReadabilityFixedKBipartiteReduction

/-- Alphabet compression helper: any labeling `ℓ : W → List ℕ` with all strings of length `L`
maps via an injective relabeling into `Fin (L * Fintype.card W)` preserving all overlaps and
label injectivity. -/
private theorem compress_alphabet {W : Type*} [Fintype W] (L : ℕ) (ℓ : W → List ℕ)
    (hlen : ∀ x, (ℓ x).length = L) :
    ∃ ℓ' : W → List (Fin (L * Fintype.card W)),
      (∀ x, (ℓ' x).length = L) ∧
      (∀ x y, ov ((ℓ' x).map Fin.val) ((ℓ' y).map Fin.val) = ov (ℓ x) (ℓ y)) ∧
      (Function.Injective ℓ → Function.Injective ℓ') := by
  classical
  let S : Finset ℕ := Finset.univ.biUnion fun x : W => (ℓ x).toFinset
  have hS_card : S.card ≤ L * Fintype.card W := by
    calc S.card
        ≤ ∑ x : W, ((ℓ x).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ x : W, (ℓ x).length := Finset.sum_le_sum fun x _ => List.toFinset_card_le (ℓ x)
      _ = ∑ _x : W, L := Finset.sum_congr rfl fun x _ => hlen x
      _ = Fintype.card W * L := by simp
      _ = L * Fintype.card W := Nat.mul_comm _ _
  let e : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
  let g : S → Fin (L * Fintype.card W) := fun s => ⟨(e s).1, lt_of_lt_of_le (e s).2 hS_card⟩
  have hg_inj : Function.Injective g := by
    intro a b hab
    have h : (g a).1 = (g b).1 := congrArg Fin.val hab
    exact e.injective (Fin.ext h)
  have hval_g_inj : Function.Injective (Fin.val ∘ g) := Fin.val_injective.comp hg_inj
  let ℓS : W → List S := fun x =>
    (ℓ x).pmap (fun a ha => ⟨a, ha⟩)
      (fun a ha => Finset.mem_biUnion.2 ⟨x, Finset.mem_univ x, List.mem_toFinset.2 ha⟩)
  have hℓS_val : ∀ x, (ℓS x).map Subtype.val = ℓ x := by
    intro x
    simp [ℓS, List.map_pmap]
  let ℓ' : W → List (Fin (L * Fintype.card W)) := fun x => (ℓS x).map g
  refine ⟨ℓ', ?_, ?_, ?_⟩
  · intro x
    simp only [ℓ', List.length_map, ℓS, List.length_pmap, hlen x]
  · intro x y
    calc ov ((ℓ' x).map Fin.val) ((ℓ' y).map Fin.val)
        = ov ((ℓS x).map (Fin.val ∘ g)) ((ℓS y).map (Fin.val ∘ g)) := by simp [ℓ', List.map_map]
      _ = ov (ℓS x) (ℓS y) := ov_map_injective hval_g_inj (ℓS x) (ℓS y)
      _ = ov ((ℓS x).map Subtype.val) ((ℓS y).map Subtype.val) :=
          (ov_map_injective Subtype.val_injective (ℓS x) (ℓS y)).symm
      _ = ov (ℓ x) (ℓ y) := by rw [hℓS_val x, hℓS_val y]
  · intro hinj x y hxy
    have hS_eq : ℓS x = ℓS y := List.map_injective_iff.2 hg_inj hxy
    apply hinj
    rw [← hℓS_val x, ← hℓS_val y, hS_eq]

/-- Corollary C1 reduction core: for `K ≥ 4` and `g : ℕ`, `G ↦ G + B_{K,3}` preserves
connectedness, bipartiteness, and twin-freeness, maps girth `≥ max(g, 6K + 6)` and `Δ ≤ 4` to
girth `≥ g` and `Δ ≤ K + 1` with linear size `|V(G)| (1 + |B_{K,3}|)`, and satisfies
`r(G) ≤ 3 ↔ r(G + B_{K,3}) ≤ K`. -/
theorem c1_reduction_core_aux {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (K g : ℕ) (hK : 4 ≤ K) (hb : IsBip G side) (hc : G.Connected) (_ht : TwinFree G)
    (hg : ((max g (6 * K + 6) : ℕ) : ℕ∞) ≤ G.egirth) (hΔ : maxDeg G ≤ 4) :
    ∃ s', ExtendsBip G side K 3 s' ∧
      (attachBlockers G K 3).Connected ∧
      TwinFree (attachBlockers G K 3) ∧
      (g : ℕ∞) ≤ (attachBlockers G K 3).egirth ∧
      maxDeg (attachBlockers G K 3) ≤ K + 1 ∧
      Fintype.card (V ⊕ V × BlockerVert K 3) = Fintype.card V * (1 + blockerSize K 3) ∧
      (ReadLe G side 3 ↔ ReadLe (attachBlockers G K 3) s' K) := by
  have : Nonempty V := hc.nonempty
  obtain ⟨⟨s', hs'⟩, hconn_iff, hegirth, hmaxdeg, hcard, _, htf⟩ :=
    lemmaP_aux G side K 3 (by omega) (by omega) hb
  have hg6K : ((6 * K + 6 : ℕ) : ℕ∞) ≤ G.egirth :=
    le_trans (by exact_mod_cast le_max_right g (6 * K + 6)) hg
  have hgg : (g : ℕ∞) ≤ G.egirth :=
    le_trans (by exact_mod_cast le_max_left g (6 * K + 6)) hg
  have hC := (theoremC_aux G side K hK hb hg6K).2 s' hs'
  refine ⟨s', hs', hconn_iff.2 hc, htf, ?_, ?_, hcard, hC⟩
  · rw [hegirth]; exact hgg
  · rw [hmaxdeg]; omega

/-- Corollary C1 NP membership certificate: for fixed `K : ℕ`, `r(G) ≤ K` iff `G` admits a
length-`K` overlap labeling over at most `K |V|` symbols. -/
theorem c1_np_certificate_aux {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (_hb : IsBip G side) (K : ℕ) :
    ReadLe G side K ↔
      ∃ ℓ : V → List (Fin (K * Fintype.card V)),
        (∀ x, (ℓ x).length = K) ∧ IsOverlapLabeling G side (fun x => (ℓ x).map Fin.val) := by
  constructor
  · rintro ⟨L, hLK, ℓ, hlen, hlab⟩
    obtain ⟨ℓ1, hlen1, hlab1, _⟩ :=
      lemma1_padding_aux G side K ℓ (fun x => by rw [hlen x]; exact hLK) hlab
    obtain ⟨ℓ', hlen', hov', _⟩ := compress_alphabet K ℓ1 hlen1
    refine ⟨ℓ', hlen', ?_⟩
    intro u v hu hv
    rw [hov' u v]
    exact hlab1 u v hu hv
  · rintro ⟨ℓ, hlen, hlab⟩
    exact ⟨K, le_rfl, fun x => (ℓ x).map Fin.val, fun x => by simp [hlen x], hlab⟩

/-- Corollary D1 reduction core at `k = 4`: for connected twin-free bipartite `G` of girth
`≥ max(g, 8)` and `Δ(G) ≤ 4`, `G` has girth `≥ g`, `Δ(G) ≤ 4`, and `r(G) ≤ 3 ↔ r(D_G) ≤ 4`
(including the trivial case `E = ∅`). -/
theorem d1_reduction_core_four_aux {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (g : ℕ) (hb : IsBip G side) (hc : G.Connected) (_ht : TwinFree G)
    (hg : ((max g 8 : ℕ) : ℕ∞) ≤ G.egirth) (hΔ : maxDeg G ≤ 4) :
    (g : ℕ∞) ≤ G.egirth ∧ maxDeg G ≤ 4 ∧
      (ReadLe G side 3 ↔ DReadLe (sourceSinkDigraph G side) 4) := by
  refine ⟨le_trans (by exact_mod_cast le_max_left g 8) hg, hΔ, ?_⟩
  by_cases hE : ∃ u v, G.Adj u v
  · rw [readLe_iff_readability_le, dReadLe_iff_digraphReadability_le, lemmaD_aux G side hb hE]
    omega
  · push Not at hE
    have hsub : Subsingleton V := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨p⟩ := hc.preconnected x y
      cases p with
      | nil => rfl
      | cons h _ => exact False.elim (hE _ _ h)
    have h0 : ov ([] : List ℕ) [] = 0 := by
      have := ov_le_left ([] : List ℕ) []; simp at this; exact this
    have hRead : ReadLe G side 3 := by
      refine ⟨0, by omega, fun _ => [], fun _ => rfl, ?_⟩
      intro u v _ _
      simp [h0, hE u v]
    have hDRead : DReadLe (sourceSinkDigraph G side) 4 := by
      refine ⟨0, by omega, fun _ => [], fun x y _ => Subsingleton.elim x y, fun _ => rfl, ?_⟩
      intro x y
      simp [sourceSinkDigraph, h0, hE x y]
    exact ⟨fun _ => hDRead, fun _ => hRead⟩

/-- Corollary D1 reduction core at `k = K + 1 ≥ 5`: for `K ≥ 4` and `g : ℕ`,
`G ↦ D_{G + B_{K,3}}` maps connected twin-free bipartite `G` of girth `≥ max(g, 6K + 6)` and
`Δ(G) ≤ 4` to `D_{G'}` with `G'` connected, twin-free, bipartite, girth `≥ g`, `Δ(G') ≤ K + 1`,
`|V(G')| = |V(G)| (1 + |B_{K,3}|)`, and `r(G) ≤ 3 ↔ r(D_{G'}) ≤ K + 1`. -/
theorem d1_reduction_core_ge_five_aux {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (K g : ℕ) (hK : 4 ≤ K) (hb : IsBip G side) (hc : G.Connected) (ht : TwinFree G)
    (hg : ((max g (6 * K + 6) : ℕ) : ℕ∞) ≤ G.egirth) (hΔ : maxDeg G ≤ 4) :
    ∃ s', ExtendsBip G side K 3 s' ∧
      (attachBlockers G K 3).Connected ∧
      TwinFree (attachBlockers G K 3) ∧
      (g : ℕ∞) ≤ (attachBlockers G K 3).egirth ∧
      maxDeg (attachBlockers G K 3) ≤ K + 1 ∧
      Fintype.card (V ⊕ V × BlockerVert K 3) = Fintype.card V * (1 + blockerSize K 3) ∧
      (ReadLe G side 3 ↔ DReadLe (sourceSinkDigraph (attachBlockers G K 3) s') (K + 1)) := by
  obtain ⟨s', hs', hconn', htf', hg', hΔ', hcard', hC⟩ :=
    c1_reduction_core_aux G side K g hK hb hc ht hg hΔ
  have hE' : ∃ a b, (attachBlockers G K 3).Adj a b := by
    obtain ⟨x₀⟩ := hc.nonempty
    let zt : BlockerVert K 3 := .inl ⟨K - 3, by omega⟩
    refine ⟨.inr (x₀, zt), .inl x₀, ?_⟩
    rw [attachBlockers, SimpleGraph.fromRel_adj]
    refine ⟨(by intro h; cases h), Or.inl ?_⟩
    simp [zt, blockerParent]
  refine ⟨s', hs', hconn', htf', hg', hΔ', hcard', ?_⟩
  rw [hC, readLe_iff_readability_le, dReadLe_iff_digraphReadability_le,
    lemmaD_aux (attachBlockers G K 3) s' hs'.1 hE']
  omega

/-- Corollary D1 NP membership certificate: for fixed `k : ℕ`, `r(D) ≤ k` iff `D` admits an
injective overlap labeling of some length `L ≤ k` over at most `L |W|` symbols. -/
theorem d1_np_certificate_aux {W : Type*} [Fintype W] (A : W → W → Prop) (k : ℕ) :
    DReadLe A k ↔
      ∃ L ≤ k, ∃ ℓ : W → List (Fin (L * Fintype.card W)),
        Function.Injective ℓ ∧ (∀ x, (ℓ x).length = L) ∧
        ∀ x y, A x y ↔
          (0 < ov ((ℓ x).map Fin.val) ((ℓ y).map Fin.val) ∧
            ov ((ℓ x).map Fin.val) ((ℓ y).map Fin.val) < L) := by
  constructor
  · rintro ⟨L, hLk, ℓ, hinj, hlen, hlab⟩
    obtain ⟨ℓ', hlen', hov', hinj'⟩ := compress_alphabet L ℓ hlen
    refine ⟨L, hLk, ℓ', hinj' hinj, hlen', ?_⟩
    intro x y
    rw [hov' x y]
    exact hlab x y
  · rintro ⟨L, hLk, ℓ, hinj, hlen, hlab⟩
    refine ⟨L, hLk, fun x => (ℓ x).map Fin.val, ?_, fun x => by simp [hlen x], hlab⟩
    intro x y hxy
    exact hinj (List.map_injective_iff.2 Fin.val_injective hxy)

end ReadabilityFixedKBipartiteReduction
