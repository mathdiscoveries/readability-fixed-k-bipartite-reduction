/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityFixedKBipartiteReduction.TheoremA
public import ReadabilityFixedKBipartiteReduction.LemmaP

set_option autoImplicit false

/-! Theorem C (reduction from 3 to every `K ≥ 4`), Proposition 6.1 (gap-preserving reduction),
and Section 8 item 4 (degree bound `r(G) ≤ 2^(Δ - 1)` via König's edge-coloring theorem). -/

@[expose] public section

namespace ReadabilityFixedKBipartiteReduction

/-- Theorem C (reduction from `3` to every `K ≥ 4`): for `K ≥ 4` and bipartite `G` of girth
`≥ 6K + 6` or a forest, `G + B_{K,3}` extends `side` to a bipartition `s'` and satisfies
`r(G) ≤ 3 ↔ r(G + B_{K,3}) ≤ K`. -/
theorem theoremC_aux {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (K : ℕ) (hK : 4 ≤ K) (hb : IsBip G side) (hg : ((6 * K + 6 : ℕ) : ℕ∞) ≤ G.egirth) :
    (∃ s', ExtendsBip G side K 3 s') ∧
    ∀ s', ExtendsBip G side K 3 s' →
      (ReadLe G side 3 ↔ ReadLe (attachBlockers G K 3) s' K) := by
  refine ⟨⟨attachBip side K 3, attachBlockers_extendsBip G side K 3 hb⟩, ?_⟩
  intro s' hs'
  have hg3 : ((6 * 3 + 6 : ℕ) : ℕ∞) ≤ G.egirth :=
    le_trans (by exact_mod_cast (show 6 * 3 + 6 ≤ 6 * K + 6 by omega)) hg
  have h4 : C4Free G :=
    c4Free_of_egirth_ge (le_trans (by exact_mod_cast (show 5 ≤ 6 * K + 6 by omega)) hg)
  have hg' : ((6 * K + 6 : ℕ) : ℕ∞) ≤ (attachBlockers G K 3).egirth := by
    rw [attachBlockers_egirth]; exact hg
  have hA3 := (theoremA_aux G side 3 (by omega) hb hg3).1
  have hAK := (theoremA_aux (attachBlockers G K 3) s' K (by omega) hs'.1 hg').1
  have hKk : 2 * 3 ≤ K + 1 ∨ (K = 4 ∧ 3 = 3) := by omega
  have hB := theoremB_aux G side K 3 (by omega) (by omega) hb h4 hKk
  exact hA3.trans (hB.trans hAK.symm)

/-- Proposition 6.1 (the reduction keeps the gap at one): for `K ≥ 4` and bipartite `G` with
`V(G)` nonempty and girth `≥ 6K + 12`, `G' = G + B_{K,3}` has `r(G') ≥ K`,
`r(G') = K ↔ r(G) ≤ 3`, and `r(G') = K + 1` if `r(G) = 4`. -/
theorem prop6_1_aux {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (side : V → Bool)
    (K : ℕ) (hK : 4 ≤ K) (hb : IsBip G side) (hg : ((6 * K + 12 : ℕ) : ℕ∞) ≤ G.egirth) :
    (∃ s', ExtendsBip G side K 3 s') ∧
    ∀ s', ExtendsBip G side K 3 s' →
      K ≤ readability (attachBlockers G K 3) s' ∧
      (readability (attachBlockers G K 3) s' = K ↔ readability G side ≤ 3) ∧
      (readability G side = 4 → readability (attachBlockers G K 3) s' = K + 1) := by
  refine ⟨⟨attachBip side K 3, attachBlockers_extendsBip G side K 3 hb⟩, ?_⟩
  intro s' hs'
  set G' := attachBlockers G K 3
  have hgC : ((6 * K + 6 : ℕ) : ℕ∞) ≤ G.egirth :=
    le_trans (by exact_mod_cast (show 6 * K + 6 ≤ 6 * K + 12 by omega)) hg
  have h4 : C4Free G :=
    c4Free_of_egirth_ge (le_trans (by exact_mod_cast (show 5 ≤ 6 * K + 12 by omega)) hg)
  have h4' : C4Free G' := attachBlockers_c4Free h4 K 3
  have hC := (theoremC_aux G side K hK hb hgC).2 s' hs'
  -- (1) Lower bound `K ≤ readability G' s'` via an exhaustion tree `T_K` inside the blocker at `x₀`
  have hgeK : K ≤ readability G' s' := by
    by_contra hlt
    have hle : readability G' s' ≤ K - 1 := by omega
    have hread : ReadLe G' s' (K - 1) := (readLe_iff_readability_le G' s' (K - 1)).2 hle
    rcases hread with ⟨L, hLK, ℓ, hlen, hlab⟩
    let w := labelingWeight s' ℓ
    have hw : IntoK G' w (K - 1) := by
      intro a b hab
      have hpr_pos : 1 ≤ w s(a, b) := by
        rcases hs'.1.mem_of_adj hab with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
        · simp only [Set.mem_ofPred_eq] at ha hb'
          rw [show w s(a, b) = ov (ℓ a) (ℓ b) from labelingWeight_eq_ov s' ℓ ha hb']
          exact (hlab a b ha hb').1 hab
        · simp only [Set.mem_ofPred_eq] at ha hb'
          rw [show w s(a, b) = ov (ℓ b) (ℓ a) from labelingWeight_eq_ov_symm s' ℓ ha hb']
          exact (hlab b a hb' ha).1 hab.symm
      have hpr_le : w s(a, b) ≤ K - 1 := by
        have hleL : w s(a, b) ≤ L := by
          rcases hs'.1.mem_of_adj hab with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
          · simp only [Set.mem_ofPred_eq] at ha hb'
            rw [show w s(a, b) = ov (ℓ a) (ℓ b) from labelingWeight_eq_ov s' ℓ ha hb']
            have hpos := (hlab a b ha hb').1 hab
            have h1 := ((overlapsBy_iff_take _ _ _).1 (ov_spec (ℓ a) (ℓ b) hpos).1).2.1
            have := hlen a
            exact le_trans h1 (le_trans (Nat.min_le_left _ _) (by omega))
          · simp only [Set.mem_ofPred_eq] at ha hb'
            rw [show w s(a, b) = ov (ℓ b) (ℓ a) from labelingWeight_eq_ov_symm s' ℓ ha hb']
            have hpos := (hlab b a hb' ha).1 hab.symm
            have h1 := ((overlapsBy_iff_take _ _ _).1 (ov_spec (ℓ b) (ℓ a) hpos).1).2.1
            have := hlen b
            exact le_trans h1 (le_trans (Nat.min_le_left _ _) (by omega))
        omega
      exact ⟨hpr_pos, hpr_le⟩
    have hpr : SatisfiesPR G' w := lemma2_necessity_aux G' s' hs'.1 ℓ hlab
    let x₀ : V := Classical.arbitrary V
    let s0 : Fin (K - 3) := ⟨0, by omega⟩
    let j0 : Fin (K - (s0.1 + 1)) := ⟨0, by dsimp [s0]; omega⟩
    let φT : ExhaustionTreeVert K → V ⊕ V × BlockerVert K 3 :=
      fun u => .inr (x₀, .inr (.inr ⟨s0, j0, u⟩))
    have hcopy : HasExhaustionTreeCopy G' K (φT (exhaustionTreeRoot K)) φT := by
      refine ⟨?_, rfl, ?_⟩
      · intro a b hab
        have h1 := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj (Prod.mk.inj (Sum.inr.inj hab)).2))).2
        exact (Prod.mk.inj h1).2
      · intro a b hab
        dsimp only [G', attachBlockers]
        rw [SimpleGraph.fromRel_adj]
        rw [exhaustionTreeGraph, SimpleGraph.fromRel_adj] at hab
        refine ⟨fun h => hab.1 (by
          have h1 := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj (Prod.mk.inj (Sum.inr.inj h)).2))).2
          exact (Prod.mk.inj h1).2), ?_⟩
        rcases hab.2 with h1 | h2
        · left; dsimp only [φT, blockerParent, s0]
          have h1' : exhaustionTreeParent (K - 0) a = some b := h1
          rw [h1']; rfl
        · right; dsimp only [φT, blockerParent, s0]
          have h2' : exhaustionTreeParent (K - 0) b = some a := h2
          rw [h2']; rfl
    apply lemmaE_aux G' s' (K - 1) w K (by omega) 0 (φT (exhaustionTreeRoot K)) φT
      hs'.1 h4' hw hpr (by omega) hcopy
    intro u hpar
    have hadj_tk : (exhaustionTreeGraph K).Adj (exhaustionTreeRoot K) u := by
      rw [exhaustionTreeGraph, SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inr hpar⟩
      intro heq
      rw [← heq, exhaustionTreeParent_root] at hpar
      cases hpar
    have hadj_G' : G'.Adj (φT (exhaustionTreeRoot K)) (φT u) := hcopy.2.2 _ _ hadj_tk
    have hpos := (hw _ _ hadj_G').1
    omega
  -- (2) `readability G' s' = K ↔ readability G side ≤ 3`
  have heqK : readability G' s' = K ↔ readability G side ≤ 3 := by
    rw [← readLe_iff_readability_le G side 3, hC, readLe_iff_readability_le G' s' K]
    omega
  -- (3) `readability G side = 4 → readability G' s' = K + 1`
  have hgap : readability G side = 4 → readability G' s' = K + 1 := by
    intro hr4
    have hgtK : K + 1 ≤ readability G' s' := by
      have hne : readability G' s' ≠ K := fun h => by have := heqK.1 h; omega
      omega
    have hread4 : ReadLe G side 4 := (readLe_iff_readability_le G side 4).2 (by omega)
    rcases hread4 with ⟨L, hL4, ℓ, hlen, hlab⟩
    let wG := labelingWeight side ℓ
    have hwG : IntoK G wG 4 := by
      intro a b hab
      rcases hb.mem_of_adj hab with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
      · simp only [Set.mem_ofPred_eq] at ha hb'
        rw [show wG s(a, b) = ov (ℓ a) (ℓ b) from labelingWeight_eq_ov side ℓ ha hb']
        have hpos := (hlab a b ha hb').1 hab
        have h1 := ((overlapsBy_iff_take _ _ _).1 (ov_spec (ℓ a) (ℓ b) hpos).1).2.1
        have := hlen a
        exact ⟨hpos, le_trans h1 (le_trans (Nat.min_le_left _ _) (by omega))⟩
      · simp only [Set.mem_ofPred_eq] at ha hb'
        rw [show wG s(a, b) = ov (ℓ b) (ℓ a) from labelingWeight_eq_ov_symm side ℓ ha hb']
        have hpos := (hlab b a hb' ha).1 hab.symm
        have h1 := ((overlapsBy_iff_take _ _ _).1 (ov_spec (ℓ b) (ℓ a) hpos).1).2.1
        have := hlen b
        exact ⟨hpos, le_trans h1 (le_trans (Nat.min_le_left _ _) (by omega))⟩
    have hprG : SatisfiesPR G wG := lemma2_necessity_aux G side hb ℓ hlab
    obtain ⟨hw', hpr', _⟩ := lemmaC_general G side K 3 4 (K + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) hb h4 wG hwG hprG
    have hg'_kp1 : ((6 * (K + 1) + 6 : ℕ) : ℕ∞) ≤ G'.egirth := by
      rw [show G'.egirth = G.egirth from attachBlockers_egirth G K 3]
      simpa [show 6 * (K + 1) + 6 = 6 * K + 12 by omega] using hg
    have hread_kp1 : ReadLe G' s' (K + 1) :=
      (theoremA_aux G' s' (K + 1) (by omega) hs'.1 hg'_kp1).1.2 ⟨_, hw', hpr'⟩
    have hle_kp1 : readability G' s' ≤ K + 1 :=
      (readLe_iff_readability_le G' s' (K + 1)).1 hread_kp1
    omega
  exact ⟨hgeK, heqK, hgap⟩

/-! ## König's edge-coloring theorem for finite bipartite graphs and Section 8 degree bound -/

/-- A proper `Δ`-edge-coloring of a graph `H`. -/
private def IsProperEdgeColoring {V : Type*} (H : SimpleGraph V) (Δ : ℕ)
    (c : Sym2 V → Fin Δ) : Prop :=
  ∀ u v₁ v₂, H.Adj u v₁ → H.Adj u v₂ → v₁ ≠ v₂ → c s(u, v₁) ≠ c s(u, v₂)

/-- Parity of walk length in a bipartite graph: walks between same side have even length,
between opposite sides have odd length. -/
private theorem isBip_walk_length_mod_two {V : Type*} {G : SimpleGraph V} {side : V → Bool}
    (hb : IsBip G side) : ∀ {u v : V} (p : G.Walk u v),
    (side u = side v → p.length % 2 = 0) ∧ (side u ≠ side v → p.length % 2 = 1) := by
  intro u v p
  induction p with
  | nil =>
    exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
  | @cons a b c hab p ih =>
    have hne := isBip_ne_side hb hab
    simp only [SimpleGraph.Walk.length_cons]
    cases hsa : side a <;> cases hsb : side b <;> cases hsc : side c <;> simp_all <;> omega

/-- Alternating `{α, β}`-colored walk lemma: if a walk `p` in `H` uses only edges of colors `α` or
`β` (`α ≠ β`) under a proper edge-coloring `c`, and has no edge-backtracking (`p.IsTrail`), then
the colors along `p` strictly alternate, so the parity of `p.length` determines whether the last
edge has the same color as the first edge! -/
private theorem alternating_path_last_color {V : Type*} {H : SimpleGraph V} {Δ : ℕ}
    {c : Sym2 V → Fin Δ} (hc : IsProperEdgeColoring H Δ c) {α β : Fin Δ} (hαβ : α ≠ β) :
    ∀ {u v : V} (p : H.Walk u v), p.IsPath →
      (∀ e ∈ p.edges, c e = α ∨ c e = β) →
      (∀ w, H.Adj u w → c s(u, w) ≠ α) →
      0 < p.length →
      ∃ x, ∃ _ : H.Adj x v,
        (p.length % 2 = 1 → c s(x, v) = β) ∧
        (p.length % 2 = 0 → c s(x, v) = α) := by
  -- Strengthen by induction on path `p` parameterized by the forbidden color at the start!
  suffices hgen : ∀ {u v : V} (p : H.Walk u v), p.IsPath →
      ∀ (a b : Fin Δ), a ≠ b →
        (∀ e ∈ p.edges, c e = a ∨ c e = b) →
        (∀ w, H.Adj u w → s(u, w) ∈ p.edges → c s(u, w) ≠ a) →
        0 < p.length →
        ∃ x, ∃ _ : H.Adj x v,
          (p.length % 2 = 1 → c s(x, v) = b) ∧
          (p.length % 2 = 0 → c s(x, v) = a) by
    intro u v p hp hcol hmiss hpos
    exact hgen p hp α β hαβ hcol (fun w hw _ => hmiss w hw) hpos
  intro u v p
  induction p with
  | nil => intro _ _ _ _ _ _ hpos; simp at hpos
  | @cons u w v huw p ih =>
    intro hp a b hab hcol hfirst _
    have hfirst_col : c s(u, w) = b := by
      have h1 := hcol s(u, w) (by simp)
      have h2 := hfirst w huw (by simp)
      rcases h1 with h | h
      · exact absurd h h2
      · exact h
    cases p with
    | nil =>
      exact ⟨u, huw, fun _ => hfirst_col, fun h => by simp at h⟩
    | @cons w' z v hwz q =>
      have hp_sub : (SimpleGraph.Walk.cons hwz q).IsPath := hp.of_cons
      have hcol_sub : ∀ e ∈ (SimpleGraph.Walk.cons hwz q).edges, c e = b ∨ c e = a := by
        intro e he
        rcases hcol e (List.mem_cons_of_mem _ he) with h | h
        · exact Or.inr h
        · exact Or.inl h
      have hfirst_sub : ∀ y, H.Adj w y → s(w, y) ∈ (SimpleGraph.Walk.cons hwz q).edges →
          c s(w, y) ≠ b := by
        intro y hwy hmem
        have hyu : y ≠ u := by
          intro heq
          rw [heq] at hmem
          have hu_mem : u ∈ (SimpleGraph.Walk.cons hwz q).support :=
            SimpleGraph.Walk.snd_mem_support_of_mem_edges _ hmem
          have hnd := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 hu_mem
        have hne := hc w y u hwy huw.symm hyu
        rw [Sym2.eq_swap (a := w) (b := u)] at hne
        rw [← hfirst_col]
        exact hne
      obtain ⟨x, hxv, hodd, heven⟩ :=
        ih hp_sub b a hab.symm hcol_sub hfirst_sub (by simp)
      refine ⟨x, hxv, ?_, ?_⟩
      · intro hlen
        apply heven
        simp only [SimpleGraph.Walk.length_cons] at hlen ⊢
        omega
      · intro hlen
        apply hodd
        simp only [SimpleGraph.Walk.length_cons] at hlen ⊢
        omega

/-- König's edge-coloring theorem: every finite bipartite graph with maximum degree `≤ Δ` (`Δ ≥ 1`)
admits a proper `Δ`-edge-coloring. -/
private theorem konig_edge_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (side : V → Bool) (hb : IsBip G side)
    (Δ : ℕ) (hΔ_pos : 1 ≤ Δ) (hΔ_max : maxDeg G ≤ Δ) :
    ∃ c : Sym2 V → Fin Δ, IsProperEdgeColoring G Δ c := by
  classical
  have hΔ : ∀ v : V, (Finset.univ.filter (G.Adj v)).card ≤ Δ := by
    intro v
    have h1 : G.degree v ≤ maxDeg G := by
      unfold maxDeg
      convert G.degree_le_maxDegree v
    have h2 : (Finset.univ.filter (G.Adj v)).card = G.degree v := by
      rw [SimpleGraph.degree]
      congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
    omega
  -- Build edge list of `G` with `side e.1 = false, side e.2 = true`
  let allEdges : List (V × V) :=
    (Finset.univ.filter fun p : V × V => side p.1 = false ∧ side p.2 = true ∧ G.Adj p.1 p.2).toList
  have hall_ok : ∀ e ∈ allEdges, side e.1 = false ∧ side e.2 = true ∧ G.Adj e.1 e.2 := by
    intro e he
    have := Finset.mem_toList.1 he
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
  have hall_nodup : allEdges.Nodup := Finset.nodup_toList _
  -- Induction on any nodup sublist `es` of bipartite edges of `G`
  have hind : ∀ (es : List (V × V)), es.Nodup →
      (∀ e ∈ es, side e.1 = false ∧ side e.2 = true ∧ G.Adj e.1 e.2) →
      ∃ c : Sym2 V → Fin Δ, IsProperEdgeColoring (edgeListGraph es) Δ c := by
    intro es
    induction es with
    | nil =>
      intro _ _
      refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
      intro u v₁ _ h1 _ _
      simp [edgeListGraph] at h1
    | cons e es ih =>
      intro hnd hok
      have hnd_es : es.Nodup := (List.nodup_cons.1 hnd).2
      have he_not_es : e ∉ es := (List.nodup_cons.1 hnd).1
      have he_ok := hok e (List.mem_cons_self ..)
      have hes_ok : ∀ f ∈ es, side f.1 = false ∧ side f.2 = true ∧ G.Adj f.1 f.2 :=
        fun f hf => hok f (List.mem_cons_of_mem e hf)
      obtain ⟨c, hc⟩ := ih hnd_es hes_ok
      set u := e.1
      set v := e.2
      set H := edgeListGraph es
      set H' := edgeListGraph (e :: es)
      have hH_le_G : H ≤ G := by
        intro a b hab
        dsimp only [H, edgeListGraph] at hab
        rw [SimpleGraph.fromRel_adj] at hab
        rcases hab.2 with h | h
        · exact (hes_ok (a, b) h).2.2
        · exact (hes_ok (b, a) h).2.2.symm
      have hnot_H_uv : ¬H.Adj u v := by
        intro hab
        dsimp only [H, edgeListGraph] at hab
        rw [SimpleGraph.fromRel_adj] at hab
        rcases hab.2 with h | h
        · exact he_not_es h
        · have hv : side v = true := he_ok.2.1
          have := (hes_ok (v, u) h).1
          rw [hv] at this; exact Bool.noConfusion this
      have hH'_iff : ∀ a b, H'.Adj a b ↔ H.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
        intro a b
        dsimp only [H, H', edgeListGraph]
        rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj]
        simp only [List.mem_cons]
        constructor
        · rintro ⟨hne, (h1 | h1) | (h2 | h2)⟩
          · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inl ⟨hne, Or.inl h1⟩
          · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inl ⟨hne, Or.inr h2⟩
        · rintro (⟨hne, h1 | h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hne, Or.inl (Or.inr h1)⟩
          · exact ⟨hne, Or.inr (Or.inr h2)⟩
          · exact ⟨he_ok.2.2.ne, Or.inl (Or.inl rfl)⟩
          · exact ⟨he_ok.2.2.ne.symm, Or.inr (Or.inl rfl)⟩
      -- Find a color `α` missing at `u` in `H` and a color `β` missing at `v` in `H`
      have hex_miss : ∀ x : V, (∃ y, G.Adj x y ∧ ¬H.Adj x y) →
          ∃ col : Fin Δ, ∀ w, H.Adj x w → c s(x, w) ≠ col := by
        intro x ⟨y, hxyG, hxyH⟩
        let N_H := Finset.univ.filter (H.Adj x)
        let N_G := Finset.univ.filter (G.Adj x)
        have hss : N_H ⊂ N_G := by
          rw [Finset.ssubset_iff_of_subset (fun z hz =>
            Finset.mem_filter.2 ⟨Finset.mem_univ z, hH_le_G (Finset.mem_filter.1 hz).2⟩)]
          exact ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ y, hxyG⟩,
            fun hm => hxyH (Finset.mem_filter.1 hm).2⟩
        have hlt : N_H.card < Δ := lt_of_lt_of_le (Finset.card_lt_card hss) (hΔ x)
        have himg_lt : (N_H.image fun w => c s(x, w)).card < (Finset.univ : Finset (Fin Δ)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          exact lt_of_le_of_lt Finset.card_image_le hlt
        obtain ⟨col, _, hcol_nmem⟩ := Finset.exists_mem_notMem_of_card_lt_card himg_lt
        refine ⟨col, fun w hxw heq => hcol_nmem ?_⟩
        exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hxw⟩, heq⟩
      obtain ⟨α, hα⟩ := hex_miss u ⟨v, he_ok.2.2, hnot_H_uv⟩
      obtain ⟨β, hβ⟩ := hex_miss v ⟨u, he_ok.2.2.symm, fun h => hnot_H_uv h.symm⟩
      -- Helper to extend a proper coloring `c'` of `H` when `β` is missing at both `u` and `v`
      have hfinish : ∀ (c' : Sym2 V → Fin Δ), IsProperEdgeColoring H Δ c' →
          (∀ w, H.Adj u w → c' s(u, w) ≠ β) →
          (∀ w, H.Adj v w → c' s(v, w) ≠ β) →
          ∃ c'' : Sym2 V → Fin Δ, IsProperEdgeColoring H' Δ c'' := by
        intro c' hc' huβ hvβ
        let c'' : Sym2 V → Fin Δ := fun f => if f = s(u, v) then β else c' f
        refine ⟨c'', ?_⟩
        intro a b₁ b₂ h1 h2 hne
        have h1' := (hH'_iff a b₁).1 h1
        have h2' := (hH'_iff a b₂).1 h2
        dsimp only [c'']
        by_cases he1 : s(a, b₁) = s(u, v) <;> by_cases he2 : s(a, b₂) = s(u, v)
        · exfalso
          have heq := he1.trans he2.symm
          rcases Sym2.eq_iff.1 heq with ⟨_, hb⟩ | ⟨hab1, hab2⟩
          · exact hne hb
          · exact hne (hab2.trans hab1)
        · simp only [he1, he2, ↓reduceIte]
          have h2H : H.Adj a b₂ := by
            rcases h2' with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h
            · exact absurd rfl he2
            · exact absurd Sym2.eq_swap he2
          rcases Sym2.eq_iff.1 he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (huβ b₂ h2H).symm
          · exact (hvβ b₂ h2H).symm
        · simp only [he1, he2, ↓reduceIte]
          have h1H : H.Adj a b₁ := by
            rcases h1' with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h
            · exact absurd rfl he1
            · exact absurd Sym2.eq_swap he1
          rcases Sym2.eq_iff.1 he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huβ b₁ h1H
          · exact hvβ b₁ h1H
        · simp only [he1, he2, ↓reduceIte]
          have h1H : H.Adj a b₁ := by
            rcases h1' with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h
            · exact absurd rfl he1
            · exact absurd Sym2.eq_swap he1
          have h2H : H.Adj a b₂ := by
            rcases h2' with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h
            · exact absurd rfl he2
            · exact absurd Sym2.eq_swap he2
          exact hc' a b₁ b₂ h1H h2H hne
      by_cases hαβ : α = β
      · subst hαβ
        exact hfinish c hc hα hβ
      · -- Kempe `{α, β}`-swap on the component of `u`
        let K_H : SimpleGraph V :=
          { Adj := fun a b => H.Adj a b ∧ (c s(a, b) = α ∨ c s(a, b) = β)
            symm := ⟨fun _ _ ⟨hab, hcol⟩ => ⟨hab.symm, by rwa [Sym2.eq_swap]⟩⟩
            loopless := ⟨fun _ ⟨haa, _⟩ => haa.ne rfl⟩ }
        have hK_le_H : K_H ≤ H := fun _ _ h => h.1
        -- Crucial: `¬K_H.Reachable u v` by bipartiteness + color alternation!
        have hnot_reach : ¬K_H.Reachable u v := by
          intro hr
          obtain ⟨p⟩ := hr
          let q := p.toPath
          let qH := q.1.mapLe hK_le_H
          have hqH_path : qH.IsPath := q.2.mapLe hK_le_H
          have hqH_col : ∀ f ∈ qH.edges, c f = α ∨ c f = β := by
            intro f hf
            simp only [qH, SimpleGraph.Walk.mapLe, SimpleGraph.Walk.edges_map,
              SimpleGraph.Hom.coe_ofLE, Sym2.map_id, List.map_id_fun, id_eq] at hf
            have hmem := SimpleGraph.Walk.edges_subset_edgeSet q.1 hf
            cases f using Sym2.ind with
            | _ a b => exact (hmem : K_H.Adj a b).2
          have hqH_pos : 0 < qH.length := by
            rcases Nat.eq_zero_or_pos qH.length with h0 | h0
            · exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero h0) he_ok.2.2.ne
            · exact h0
          obtain ⟨x, hxv, hodd, _⟩ := alternating_path_last_color hc hαβ qH hqH_path hqH_col hα hqH_pos
          have hlen_odd : qH.length % 2 = 1 := by
            have hside_ne : side u ≠ side v := by rw [he_ok.1, he_ok.2.1]; decide
            have h1 := (isBip_walk_length_mod_two hb (qH.mapLe hH_le_G)).2 hside_ne
            rwa [SimpleGraph.Walk.length_mapLe] at h1
          have hcol_xv : c s(x, v) = β := hodd hlen_odd
          rw [Sym2.eq_swap] at hcol_xv
          exact hβ x hxv.symm hcol_xv
        -- Swap `α ↔ β` on edges incident to `C = {w | K_H.Reachable u w}`
        let swapCol : Fin Δ → Fin Δ := fun col =>
          if col = α then β else if col = β then α else col
        let c' : Sym2 V → Fin Δ := fun f =>
          if ∃ a, a ∈ f ∧ K_H.Reachable u a then swapCol (c f) else c f
        have hswap_inj : Function.Injective swapCol := by
          intro a b hab
          dsimp only [swapCol] at hab
          split_ifs at hab <;> simp_all
        have hcomp_closed : ∀ a b, H.Adj a b → (c s(a, b) = α ∨ c s(a, b) = β) →
            (K_H.Reachable u a ↔ K_H.Reachable u b) := by
          intro a b hab hcol
          have hadjK : K_H.Adj a b := ⟨hab, hcol⟩
          exact ⟨fun hr => hr.trans hadjK.reachable, fun hr => hr.trans hadjK.symm.reachable⟩
        -- For every edge `H.Adj a b`, `c' s(a, b) = swapCol (c s(a, b))` iff `K_H.Reachable u a`
        -- whenever `c s(a, b) ∈ {α, β}`, and `c' s(a, b) = c s(a, b)` otherwise!
        have hc'_eq : ∀ a b, H.Adj a b →
            c' s(a, b) = if K_H.Reachable u a then swapCol (c s(a, b)) else c s(a, b) := by
          intro a b hab
          dsimp only [c']
          by_cases hcol : c s(a, b) = α ∨ c s(a, b) = β
          · have hiff := hcomp_closed a b hab hcol
            by_cases hra : K_H.Reachable u a
            · have hex : ∃ z, z ∈ s(a, b) ∧ K_H.Reachable u z := ⟨a, Sym2.mem_mk_left a b, hra⟩
              simp only [hex, hra, ↓reduceIte]
            · have hnex : ¬∃ z, z ∈ s(a, b) ∧ K_H.Reachable u z := by
                rintro ⟨z, hz, hrz⟩
                rcases Sym2.mem_iff.1 hz with rfl | rfl
                · exact hra hrz
                · exact hra (hiff.2 hrz)
              simp only [hnex, hra, ↓reduceIte]
          · push Not at hcol
            have hfix : swapCol (c s(a, b)) = c s(a, b) := by
              simp [swapCol, hcol.1, hcol.2]
            split_ifs <;> simp [hfix]
        have hc' : IsProperEdgeColoring H Δ c' := by
          intro a b₁ b₂ h1 h2 hne
          rw [hc'_eq a b₁ h1, hc'_eq a b₂ h2]
          by_cases hra : K_H.Reachable u a
          · simp only [hra, ↓reduceIte]
            exact fun heq => hc a b₁ b₂ h1 h2 hne (hswap_inj heq)
          · simp only [hra, ↓reduceIte]
            exact hc a b₁ b₂ h1 h2 hne
        have huβ' : ∀ w, H.Adj u w → c' s(u, w) ≠ β := by
          intro w huw heq
          rw [hc'_eq u w huw] at heq
          simp only [SimpleGraph.Reachable.refl, ↓reduceIte, swapCol] at heq
          split_ifs at heq with h1 h2
          · exact hα w huw h1
          · exact hαβ heq
          · exact h2 heq
        have hvβ' : ∀ w, H.Adj v w → c' s(v, w) ≠ β := by
          intro w hvw heq
          rw [hc'_eq v w hvw] at heq
          simp only [hnot_reach, ↓reduceIte] at heq
          exact hβ w hvw heq
        exact hfinish c' hc' huβ' hvβ'
  obtain ⟨c, hc⟩ := hind allEdges hall_nodup hall_ok
  refine ⟨c, ?_⟩
  have heq_G : edgeListGraph allEdges = G := by
    ext x y
    rw [edgeListGraph, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact (hall_ok (x, y) h).2.2
      · exact (hall_ok (y, x) h).2.2.symm
    · intro hxy
      refine ⟨hxy.ne, ?_⟩
      rcases hb.mem_of_adj hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · simp only [Set.mem_ofPred_eq] at hx hy
        left; exact Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, hy, hxy⟩)
      · simp only [Set.mem_ofPred_eq] at hx hy
        right; exact Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy, hx, hxy.symm⟩)
  rwa [heq_G] at hc

/-- Section 8 item 4 (degree bound): if `G` is bipartite with `Δ(G) ≥ 1` and is a forest or has
girth `≥ 6 · 2^(Δ - 1) + 6`, then `r(G) ≤ 2^(Δ - 1)`. -/
theorem sec8_degree_bound_aux {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (hb : IsBip G side) (hΔ : 1 ≤ maxDeg G)
    (hg : ((6 * 2 ^ (maxDeg G - 1) + 6 : ℕ) : ℕ∞) ≤ G.egirth) :
    ReadLe G side (2 ^ (maxDeg G - 1)) := by
  classical
  obtain ⟨c, hc⟩ := konig_edge_coloring G side hb (maxDeg G) hΔ le_rfl
  let w : Sym2 V → ℕ := fun e => 2 ^ (c e).1
  have hk_pos : 1 ≤ 2 ^ (maxDeg G - 1) := Nat.one_le_two_pow
  rw [(theoremA_aux G side (2 ^ (maxDeg G - 1)) hk_pos hb hg).1]
  refine ⟨w, ?_, ?_⟩
  · intro u v _
    refine ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (by omega) ?_⟩
    have := (c s(u, v)).isLt; omega
  · intro a b c_v d hac hbd _ hab hbc hcd _ _ _ h1 h2
    dsimp only [w] at h1 h2 ⊢
    have hne1 : c s(a, b) ≠ c s(b, c_v) := by
      rw [Sym2.eq_swap (a := a) (b := b)]
      exact hc b a c_v hab.symm hbc hac
    have hne2 : c s(c_v, d) ≠ c s(b, c_v) := by
      rw [Sym2.eq_swap (a := b) (b := c_v)]
      exact hc c_v d b hcd hbc.symm hbd.symm
    have hle1 : (c s(a, b)).1 ≤ (c s(b, c_v)).1 :=
      (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 h1
    have hle2 : (c s(c_v, d)).1 ≤ (c s(b, c_v)).1 :=
      (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 h2
    have hlt1 : (c s(a, b)).1 < (c s(b, c_v)).1 :=
      lt_of_le_of_ne hle1 (fun h => hne1 (Fin.ext h))
    have hlt2 : (c s(c_v, d)).1 < (c s(b, c_v)).1 :=
      lt_of_le_of_ne hle2 (fun h => hne2 (Fin.ext h))
    have hpos : 1 ≤ (c s(b, c_v)).1 := by omega
    have hp1 : 2 ^ (c s(a, b)).1 ≤ 2 ^ ((c s(b, c_v)).1 - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hp2 : 2 ^ (c s(c_v, d)).1 ≤ 2 ^ ((c s(b, c_v)).1 - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hsum : 2 * 2 ^ ((c s(b, c_v)).1 - 1) = 2 ^ (c s(b, c_v)).1 := by
      have hpow : 2 ^ ((c s(b, c_v)).1 - 1 + 1) = 2 ^ ((c s(b, c_v)).1 - 1) * 2 :=
        Nat.pow_succ 2 ((c s(b, c_v)).1 - 1)
      rw [Nat.sub_add_cancel hpos, Nat.mul_comm] at hpow
      exact hpow.symm
    omega

end ReadabilityFixedKBipartiteReduction
