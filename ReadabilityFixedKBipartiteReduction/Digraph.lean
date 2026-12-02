/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityFixedKBipartiteReduction.Overlap

set_option autoImplicit false

/-! Digraph embedding: Lemma D (`r(D_G) = r(G) + 1` for bipartite `G` with nonempty edge set). -/

@[expose] public section

namespace ReadabilityFixedKBipartiteReduction

/-- If `a` does not appear in `xs`, then the only nonempty suffix of `a :: xs` that is also a
prefix of `a :: xs` is `a :: xs` itself. -/
private theorem ov_cons_fresh_self {α : Type*} [DecidableEq α] (a : α) (xs : List α)
    (ha : a ∉ xs) : ov (a :: xs) (a :: xs) = xs.length + 1 := by
  have hlen : 1 ≤ (a :: xs).length := by simp
  rw [ov_eq_iff (a :: xs) (a :: xs) (xs.length + 1) (by omega)]
  refine ⟨⟨by omega, a :: xs, by simp, List.suffix_refl _, List.prefix_refl _⟩, ?_⟩
  intro j hj
  rcases hj with ⟨hj1, z, hzl, ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
  by_contra hlt
  have ht1_pos : 0 < t₁.length := by
    have := congrArg List.length ht₁; simp at this; omega
  have hz_pos : 0 < z.length := by omega
  have ha_in_z : a ∈ z := by
    have h1 : (z ++ t₂)[0]? = some a := by rw [ht₂]; rfl
    rw [List.getElem?_append_left hz_pos] at h1
    exact List.mem_of_getElem? h1
  have hz_sub_xs : ∀ x ∈ z, x ∈ xs := by
    cases t₁ with
    | nil => simp at ht1_pos
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at ht₁
      intro x hx
      rw [← ht₁.2]
      exact List.mem_append_right bs hx
  exact ha (hz_sub_xs a ha_in_z)

/-- If `a` does not appear in `xs`, then the only nonempty suffix of `xs ++ [a]` that is also a
prefix of `xs ++ [a]` is `xs ++ [a]` itself. -/
private theorem ov_append_singleton_fresh_self {α : Type*} [DecidableEq α] (xs : List α) (a : α)
    (ha : a ∉ xs) : ov (xs ++ [a]) (xs ++ [a]) = xs.length + 1 := by
  rw [ov_eq_iff (xs ++ [a]) (xs ++ [a]) (xs.length + 1) (by omega)]
  refine ⟨⟨by omega, xs ++ [a], by simp, List.suffix_refl _, List.prefix_refl _⟩, ?_⟩
  intro j hj
  rcases hj with ⟨hj1, z, hzl, ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
  by_contra hlt
  have ht2_pos : 0 < t₂.length := by
    have := congrArg List.length ht₂; simp at this; omega
  have hz_pos : 0 < z.length := by omega
  have ha_in_z : a ∈ z := by
    have h1 : (t₁ ++ z)[xs.length]? = some a := by
      rw [ht₁, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    have ht1_le : t₁.length ≤ xs.length := by
      have := congrArg List.length ht₁; simp at this; omega
    rw [List.getElem?_append_right ht1_le] at h1
    exact List.mem_of_getElem? h1
  have hz_sub_xs : ∀ x ∈ z, x ∈ xs := by
    have hlt_z : z.length ≤ xs.length := by omega
    have htake : z = (xs ++ [a]).take z.length := eq_take_of_prefix ⟨t₂, ht₂⟩
    rw [List.take_append_of_le_length hlt_z] at htake
    intro x hx
    rw [htake] at hx
    exact List.mem_of_mem_take hx
  exact ha (hz_sub_xs a ha_in_z)

/-- Upper bound of Lemma D: any exact length-`L` overlap labeling of `(G, side)` lifts to an
injective digraph overlap labeling of `sourceSinkDigraph G side` of length `L + 1`. -/
theorem hasDigraphLabeling_succ_of_hasExactLabeling {V : Type*} [Fintype V]
    (G : SimpleGraph V) (side : V → Bool) {L : ℕ} (h : HasExactLabeling G side L) :
    HasDigraphLabeling (sourceSinkDigraph G side) (L + 1) := by
  rcases h with ⟨ℓ, hlen, hlab⟩
  let M : ℕ := maxLabelSym ℓ + 1
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let fresh : V → ℕ := fun x => M + (e x).1
  have hfresh_inj : Function.Injective fresh := by
    intro x y hxy
    exact e.injective (Fin.ext (by dsimp only [fresh] at hxy; omega))
  have hfresh_not_mem : ∀ x y, fresh x ∉ ℓ y := by
    intro x y hmem
    have h1 := lt_succ_maxLabelSym ℓ hmem
    dsimp only [fresh, M] at h1
    omega
  let ℓ' : V → List ℕ := fun x =>
    if side x = false then fresh x :: ℓ x else ℓ x ++ [fresh x]
  have hlen' : ∀ x, (ℓ' x).length = L + 1 := by
    intro x
    dsimp only [ℓ']
    split_ifs <;> simp [hlen x]
  have hinj : Function.Injective ℓ' := by
    intro x y hxy
    dsimp only [ℓ'] at hxy
    cases hsx : side x <;> cases hsy : side y <;> simp only [hsx, hsy, ↓reduceIte,
      Bool.true_eq_false] at hxy
    · exact hfresh_inj (List.cons.inj hxy).1
    · have hmem : fresh x ∈ ℓ y ++ [fresh y] := by rw [← hxy]; exact List.mem_cons_self ..
      rw [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact False.elim (hfresh_not_mem x y h1)
      · exact hfresh_inj h2
    · have hmem : fresh y ∈ ℓ x ++ [fresh x] := by rw [hxy]; exact List.mem_cons_self ..
      rw [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact False.elim (hfresh_not_mem y x h1)
      · exact (hfresh_inj h2).symm
    · have hmem : fresh x ∈ ℓ y ++ [fresh y] := by
        rw [← hxy]; exact List.mem_append_right _ (List.mem_singleton_self _)
      rw [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact False.elim (hfresh_not_mem x y h1)
      · exact hfresh_inj h2
  refine ⟨ℓ', hinj, hlen', ?_⟩
  intro x y
  dsimp only [sourceSinkDigraph]
  cases hsx : side x <;> cases hsy : side y
  · -- `false, false`: not an arc
    simp only [Bool.false_eq_true, and_false, false_iff, not_and, not_lt]
    intro hpos
    dsimp only [ℓ'] at hpos ⊢
    simp only [hsx, hsy, ↓reduceIte] at hpos ⊢
    by_cases hxy : x = y
    · subst hxy
      rw [ov_cons_fresh_self (fresh x) (ℓ x) (hfresh_not_mem x x), hlen x]
    · exfalso
      rcases (ov_pos_iff _ _).1 hpos with ⟨i, hi, z, hzl, hs, hp⟩
      have hmem : fresh y ∈ z := by
        rcases hp with ⟨t, ht⟩
        have h1 : (z ++ t)[0]? = some (fresh y) := by rw [ht]; rfl
        rw [List.getElem?_append_left (by omega)] at h1
        exact List.mem_of_getElem? h1
      have hmem_x : fresh y ∈ fresh x :: ℓ x := hs.subset hmem
      rw [List.mem_cons] at hmem_x
      rcases hmem_x with heq | hmem_ℓ
      · exact hxy (hfresh_inj heq).symm
      · exact hfresh_not_mem y x hmem_ℓ
  · -- `false, true`: arc iff `G.Adj x y`
    have hxy : x ≠ y := by intro h; subst h; rw [hsx] at hsy; exact Bool.noConfusion hsy
    have hov : ov (ℓ' x) (ℓ' y) = ov (ℓ x) (ℓ y) := by
      dsimp only [ℓ']
      simp only [hsx, hsy, ↓reduceIte, Bool.true_eq_false]
      show ov ([fresh x] ++ ℓ x) (ℓ y ++ [fresh y]) = ov (ℓ x) (ℓ y)
      apply ov_append_fresh
      · intro a ha
        simp only [List.mem_singleton] at ha; subst ha
        exact ⟨hfresh_not_mem x y, fun h => hxy (hfresh_inj (List.mem_singleton.1 h))⟩
      · intro a ha
        simp only [List.mem_singleton] at ha; subst ha
        exact ⟨fun h => hxy (hfresh_inj (List.mem_singleton.1 h)).symm, hfresh_not_mem y x⟩
    rw [hov]
    have hle : ov (ℓ x) (ℓ y) ≤ L := by
      by_cases hpos : 0 < ov (ℓ x) (ℓ y)
      · have h1 := ((overlapsBy_iff_take _ _ _).1 (ov_spec (ℓ x) (ℓ y) hpos).1).2.1
        have := hlen x
        exact le_trans h1 (le_trans (Nat.min_le_left _ _) (by omega))
      · omega
    simp only [and_true]
    rw [hlab x y hsx hsy]
    constructor
    · intro hpos; exact ⟨hpos, by omega⟩
    · intro h; exact h.1
  · -- `true, false`: not an arc
    have hxy : x ≠ y := by intro h; subst h; rw [hsx] at hsy; exact Bool.noConfusion hsy
    simp only [Bool.true_eq_false, false_and, and_false, false_iff, not_and, not_lt]
    intro hpos
    exfalso
    dsimp only [ℓ'] at hpos
    simp only [hsx, hsy, ↓reduceIte, Bool.true_eq_false] at hpos
    rcases (ov_pos_iff _ _).1 hpos with ⟨i, hi, z, hzl, hs, hp⟩
    have hmem : fresh x ∈ z := by
      rcases hs with ⟨t, ht⟩
      have h1 : (t ++ z)[(ℓ x).length]? = some (fresh x) := by
        rw [ht, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
      have ht_le : t.length ≤ (ℓ x).length := by
        have := congrArg List.length ht; simp at this; omega
      rw [List.getElem?_append_right ht_le] at h1
      exact List.mem_of_getElem? h1
    have hmem_y : fresh x ∈ fresh y :: ℓ y := hp.subset hmem
    rw [List.mem_cons] at hmem_y
    rcases hmem_y with heq | hmem_ℓ
    · exact hxy (hfresh_inj heq)
    · exact hfresh_not_mem x y hmem_ℓ
  · -- `true, true`: not an arc
    simp only [Bool.true_eq_false, false_and, and_false, false_iff, not_and, not_lt]
    intro hpos
    dsimp only [ℓ'] at hpos ⊢
    simp only [hsx, hsy, ↓reduceIte, Bool.true_eq_false] at hpos ⊢
    by_cases hxy : x = y
    · subst hxy
      rw [ov_append_singleton_fresh_self (ℓ x) (fresh x) (hfresh_not_mem x x), hlen x]
    · exfalso
      rcases (ov_pos_iff _ _).1 hpos with ⟨i, hi, z, hzl, hs, hp⟩
      have hmem : fresh x ∈ z := by
        rcases hs with ⟨t, ht⟩
        have h1 : (t ++ z)[(ℓ x).length]? = some (fresh x) := by
          rw [ht, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
        have ht_le : t.length ≤ (ℓ x).length := by
          have := congrArg List.length ht; simp at this; omega
        rw [List.getElem?_append_right ht_le] at h1
        exact List.mem_of_getElem? h1
      have hmem_y : fresh x ∈ ℓ y ++ [fresh y] := hp.subset hmem
      rw [List.mem_append, List.mem_singleton] at hmem_y
      rcases hmem_y with hmem_ℓ | heq
      · exact hfresh_not_mem x y hmem_ℓ
      · exact hxy (hfresh_inj heq)

/-- Lower bound of Lemma D: any injective digraph overlap labeling of `sourceSinkDigraph G side`
of length `L ≥ 1` restricts (by deleting the first symbol of `V_s` and the last symbol of `V_p`)
to an exact length-`(L - 1)` overlap labeling of `(G, side)`. -/
theorem hasExactLabeling_pred_of_hasDigraphLabeling {V : Type*}
    (G : SimpleGraph V) (side : V → Bool) {L : ℕ} (hL : 1 ≤ L)
    (h : HasDigraphLabeling (sourceSinkDigraph G side) L) :
    HasExactLabeling G side (L - 1) := by
  rcases h with ⟨ℓ, hinj, hlen, hlab⟩
  let ℓ' : V → List ℕ := fun x =>
    if side x = false then (ℓ x).tail else (ℓ x).dropLast
  refine ⟨ℓ', ?_, ?_⟩
  · intro x
    dsimp only [ℓ']
    split_ifs <;> simp [hlen x]
  · intro u v hu hv
    have huv : u ≠ v := by intro h; subst h; rw [hu] at hv; exact Bool.noConfusion hv
    have hℓ_ne : ℓ u ≠ ℓ v := fun heq => huv (hinj heq)
    have hnotL : ¬OverlapsBy (ℓ u) (ℓ v) L := by
      intro hov
      have htake := ((overlapsBy_iff_take _ _ _).1 hov).2.2
      rw [show L = (ℓ u).reverse.length by simp [hlen u], List.take_length,
        List.reverse_reverse] at htake
      have htake_v : (ℓ v).take L = ℓ v := by rw [← hlen v, List.take_length]
      rw [show (ℓ u).reverse.length = L by simp [hlen u], htake_v] at htake
      exact hℓ_ne htake
    have hiff : ∀ i, OverlapsBy (ℓ' u) (ℓ' v) i ↔ (OverlapsBy (ℓ u) (ℓ v) i ∧ i < L) := by
      intro i
      dsimp only [ℓ']
      simp only [hu, hv, ↓reduceIte, Bool.true_eq_false]
      constructor
      · rintro ⟨hi, z, hzl, hs, hp⟩
        have hlt : i < L := by
          have := hs.length_le; simp [hlen u] at this; omega
        exact ⟨⟨hi, z, hzl, hs.trans (List.tail_suffix _), hp.trans (List.dropLast_prefix _)⟩, hlt⟩
      · rintro ⟨⟨hi, z, hzl, hs, hp⟩, hlt⟩
        have hle : z.length ≤ L - 1 := by omega
        refine ⟨hi, z, hzl, ?_, ?_⟩
        · rcases hs with ⟨t, ht⟩
          have ht_pos : 0 < t.length := by
            have := congrArg List.length ht; rw [List.length_append, hlen u] at this; omega
          cases t with
          | nil => simp at ht_pos
          | cons a as =>
            exact ⟨as, by rw [← ht]; rfl⟩
        · rcases hp with ⟨t, ht⟩
          have ht_pos : 0 < t.length := by
            have := congrArg List.length ht; rw [List.length_append, hlen v] at this; omega
          have htake : z = (ℓ v).take z.length := eq_take_of_prefix ⟨t, ht⟩
          have hdl : (ℓ v).dropLast = (ℓ v).take (L - 1) := by
            rw [List.dropLast_eq_take, hlen v]
          rw [hdl, htake]
          have : (ℓ v).take z.length = ((ℓ v).take (L - 1)).take z.length := by
            rw [List.take_take, Nat.min_eq_left hle]
          rw [this]
          exact List.take_prefix _ _
    have hpos_iff : 0 < ov (ℓ' u) (ℓ' v) ↔ (0 < ov (ℓ u) (ℓ v) ∧ ov (ℓ u) (ℓ v) < L) := by
      constructor
      · intro hpos
        obtain ⟨i, hi⟩ := (ov_pos_iff _ _).1 hpos
        obtain ⟨hov, hlt⟩ := (hiff i).1 hi
        have hpos_orig : 0 < ov (ℓ u) (ℓ v) := (ov_pos_iff _ _).2 ⟨i, hov⟩
        have hle_i : ov (ℓ u) (ℓ v) ≤ i := (ov_spec _ _ hpos_orig).2 i hov
        exact ⟨hpos_orig, lt_of_le_of_lt hle_i hlt⟩
      · rintro ⟨hpos_orig, hlt⟩
        have hspec := (ov_spec _ _ hpos_orig).1
        exact (ov_pos_iff _ _).2 ⟨ov (ℓ u) (ℓ v), (hiff _).2 ⟨hspec, hlt⟩⟩
    rw [hpos_iff, ← hlab u v]
    simp [sourceSinkDigraph, hu, hv]

/-- Lemma D (digraph embedding): for bipartite `G` with nonempty edge set,
`r(D_G) = r(G) + 1`. -/
theorem lemmaD_aux {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (hb : IsBip G side) (hE : ∃ u v, G.Adj u v) :
    digraphReadability (sourceSinkDigraph G side) = readability G side + 1 := by
  have hne_G : {L : ℕ | HasExactLabeling G side L}.Nonempty := exists_hasExactLabeling G side
  have hmem_G : HasExactLabeling G side (readability G side) := Nat.sInf_mem hne_G
  have hmem_D : HasDigraphLabeling (sourceSinkDigraph G side) (readability G side + 1) :=
    hasDigraphLabeling_succ_of_hasExactLabeling G side hmem_G
  have hle : digraphReadability (sourceSinkDigraph G side) ≤ readability G side + 1 :=
    Nat.sInf_le hmem_D
  have hge : readability G side + 1 ≤ digraphReadability (sourceSinkDigraph G side) := by
    apply le_csInf ⟨readability G side + 1, hmem_D⟩
    intro L hL
    have hL_ge : 1 ≤ L := by
      rcases hE with ⟨u, v, huv⟩
      rcases hL with ⟨ℓ, _, _, hlab⟩
      rcases hb.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · simp only [Set.mem_ofPred_eq] at hu hv
        have h1 := (hlab u v).1 ⟨huv, hu, hv⟩
        omega
      · simp only [Set.mem_ofPred_eq] at hu hv
        have h1 := (hlab v u).1 ⟨huv.symm, hv, hu⟩
        omega
    have hG : HasExactLabeling G side (L - 1) :=
      hasExactLabeling_pred_of_hasDigraphLabeling G side hL_ge hL
    have hle_G : readability G side ≤ L - 1 := Nat.sInf_le hG
    omega
  exact le_antisymm hle hge

/-- Equivalence `DReadLe (sourceSinkDigraph G side) k ↔ digraphReadability (sourceSinkDigraph G side) ≤ k`
for any finite bipartite graph. -/
theorem dReadLe_iff_digraphReadability_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (side : V → Bool) (k : ℕ) :
    DReadLe (sourceSinkDigraph G side) k ↔ digraphReadability (sourceSinkDigraph G side) ≤ k := by
  have hne_G : {L : ℕ | HasExactLabeling G side L}.Nonempty := exists_hasExactLabeling G side
  have hne_D : {L : ℕ | HasDigraphLabeling (sourceSinkDigraph G side) L}.Nonempty :=
    ⟨readability G side + 1,
      hasDigraphLabeling_succ_of_hasExactLabeling G side (Nat.sInf_mem hne_G)⟩
  constructor
  · rintro ⟨L, hLk, hL⟩
    exact le_trans (Nat.sInf_le hL) hLk
  · intro hk
    exact ⟨digraphReadability (sourceSinkDigraph G side), hk, Nat.sInf_mem hne_D⟩

end ReadabilityFixedKBipartiteReduction
