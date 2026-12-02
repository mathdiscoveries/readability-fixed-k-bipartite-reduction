/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityFixedKBipartiteReduction.Overlap

set_option autoImplicit false

/-! Exhaustion-tree forcing results: Lemma E and Corollary E1. -/

@[expose] public section

namespace ReadabilityFixedKBipartiteReduction

theorem exhaustionTreeParent_root : ∀ i : ℕ, exhaustionTreeParent i (exhaustionTreeRoot i) = none
  | 0 => rfl
  | _ + 1 => rfl

theorem exhaustionTreeParent_child (m : ℕ) (j : Fin (m + 1)) :
    exhaustionTreeParent (m + 1) (some (j, exhaustionTreeRoot m)) =
      some (exhaustionTreeRoot (m + 1)) := by
  simp only [exhaustionTreeParent, exhaustionTreeParent_root, Option.map_none]
  rfl

theorem exhaustionTreeGraph_child_adj (m : ℕ) (j : Fin (m + 1)) :
    (exhaustionTreeGraph (m + 1)).Adj (exhaustionTreeRoot (m + 1))
      (some (j, exhaustionTreeRoot m)) := by
  refine ⟨?_, Or.inr (exhaustionTreeParent_child m j)⟩
  intro h; cases h

theorem exhaustionTreeGraph_lift_adj (m : ℕ) (j : Fin (m + 1))
    {a b : ExhaustionTreeVert m} (h : (exhaustionTreeGraph m).Adj a b) :
    (exhaustionTreeGraph (m + 1)).Adj (some (j, a)) (some (j, b)) := by
  refine ⟨fun heq => h.1 (Prod.mk.inj (Option.some.inj heq)).2, ?_⟩
  rcases h.2 with h1 | h2
  · left; simp [exhaustionTreeParent, h1]
  · right; simp [exhaustionTreeParent, h2]

/-- Lemma E (exhaustion trees): in a C4-free bipartite graph with a PR weighting into `[K]`,
if `T_i` (`i ≥ 1`) is rooted at `v` and `K - t₀ < i`, then not all `i` child edges of `v` in
the copy have weight strictly greater than `t₀`. -/
theorem lemmaE_aux {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (K : ℕ) (w : Sym2 V → ℕ) (i : ℕ) (hi : 1 ≤ i) :
    ∀ (t₀ : ℤ) (v : V) (φ : ExhaustionTreeVert i → V),
      IsBip G side → C4Free G → IntoK G w K → SatisfiesPR G w →
      (K : ℤ) - t₀ < (i : ℤ) → HasExhaustionTreeCopy G i v φ →
      ¬∀ u : ExhaustionTreeVert i,
        exhaustionTreeParent i u = some (exhaustionTreeRoot i) → t₀ < (w s(v, φ u) : ℤ) := by
  induction i with
  | zero => omega
  | succ m ih =>
    intro t₀ v φ hb h4 hw hpr ht hcopy hall
    have hw1 : IsWeighting G w := fun a b h => (hw a b h).1
    rcases m with _ | m'
    · -- Base case `i = 1`
      let u0 : ExhaustionTreeVert 1 := some (⟨0, by omega⟩, exhaustionTreeRoot 0)
      have hpar : exhaustionTreeParent 1 u0 = some (exhaustionTreeRoot 1) :=
        exhaustionTreeParent_child 0 ⟨0, by omega⟩
      have hadj : G.Adj v (φ u0) := by
        rw [← hcopy.2.1]
        exact hcopy.2.2 _ _ (exhaustionTreeGraph_child_adj 0 ⟨0, by omega⟩)
      have hle : w s(v, φ u0) ≤ K := (hw v (φ u0) hadj).2
      have hgt := hall u0 hpar
      omega
    · -- Inductive step `i = m' + 2 ≥ 2`
      let child : Fin (m' + 1 + 1) → ExhaustionTreeVert (m' + 1 + 1) :=
        fun j => some (j, exhaustionTreeRoot (m' + 1))
      let f : Fin (m' + 1 + 1) → ℕ := fun j => w s(v, φ (child j))
      -- Every `f j` lies in `Finset.Icc lo K` where `lo = max 1 (Int.toNat (t₀ + 1))`
      let lo : ℕ := if t₀ < 0 then 1 else t₀.toNat + 1
      have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin (m' + 1 + 1))), f j ∈ Finset.Icc lo K := by
        intro j _
        have hpar : exhaustionTreeParent (m' + 1 + 1) (child j) = some (exhaustionTreeRoot (m' + 1 + 1)) :=
          exhaustionTreeParent_child (m' + 1) j
        have hadj : G.Adj v (φ (child j)) := by
          rw [← hcopy.2.1]
          exact hcopy.2.2 _ _ (exhaustionTreeGraph_child_adj (m' + 1) j)
        have h1K := hw v (φ (child j)) hadj
        have hgt := hall (child j) hpar
        rw [Finset.mem_Icc]
        refine ⟨?_, h1K.2⟩
        dsimp only [lo, f]
        split_ifs with hneg
        · exact h1K.1
        · omega
      have hcard : (Finset.Icc lo K).card < (Finset.univ : Finset (Fin (m' + 1 + 1))).card := by
        rw [Nat.card_Icc, Finset.card_univ, Fintype.card_fin]
        dsimp only [lo]
        split_ifs with hneg <;> omega
      obtain ⟨j₁, _, j₂, _, hjne, hfeq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
      -- Two distinct children `c = φ (child j₁)` and `c' = φ (child j₂)` share weight `m_w`
      set c := φ (child j₁)
      set c' := φ (child j₂)
      set m_w := w s(v, c)
      have hvc : G.Adj v c := by
        rw [← hcopy.2.1]; exact hcopy.2.2 _ _ (exhaustionTreeGraph_child_adj (m' + 1) j₁)
      have hvc' : G.Adj v c' := by
        rw [← hcopy.2.1]; exact hcopy.2.2 _ _ (exhaustionTreeGraph_child_adj (m' + 1) j₂)
      have hcc'_ne : c ≠ c' := fun h => hjne (Prod.mk.inj (Option.some.inj (hcopy.1 h))).1
      have hmw_gt : t₀ < (m_w : ℤ) := hall (child j₁) (exhaustionTreeParent_child (m' + 1) j₁)
      -- Restrict `φ` to the `j₁`-th child copy of `T_{m' + 1}` rooted at `c`
      let φ' : ExhaustionTreeVert (m' + 1) → V := fun x => φ (some (j₁, x))
      have hcopy' : HasExhaustionTreeCopy G (m' + 1) c φ' := by
        refine ⟨?_, rfl, ?_⟩
        · intro a b hab
          exact (Prod.mk.inj (Option.some.inj (hcopy.1 hab))).2
        · intro a b hab
          exact hcopy.2.2 _ _ (exhaustionTreeGraph_lift_adj (m' + 1) j₁ hab)
      have hchild_gt : ∀ x : ExhaustionTreeVert (m' + 1),
          exhaustionTreeParent (m' + 1) x = some (exhaustionTreeRoot (m' + 1)) →
          (m_w : ℤ) < (w s(c, φ' x) : ℤ) := by
        intro x hxpar
        have hadj_cx : G.Adj c (φ' x) := by
          have hadj_tm : (exhaustionTreeGraph (m' + 1)).Adj (exhaustionTreeRoot (m' + 1)) x := by
            rw [exhaustionTreeGraph, SimpleGraph.fromRel_adj]
            refine ⟨?_, Or.inr hxpar⟩
            intro heq
            rw [← heq, exhaustionTreeParent_root] at hxpar
            cases hxpar
          exact hcopy'.2.2 _ _ hadj_tm
        have hne_v : φ' x ≠ v := by
          intro h
          rw [← hcopy.2.1] at h
          have heq := hcopy.1 h
          cases heq
        have hlt := pr_F1 hb h4 hw1 hpr hvc hvc' hcc'_ne hfeq.symm hadj_cx hne_v
        exact_mod_cast hlt
      exact ih (by omega) (m_w : ℤ) c φ' hb h4 hw hpr (by omega) hcopy' hchild_gt

/-- Corollary E1 (exhaustion trees): if `c` is joined by `cy` to the root `y` of a copy of `T_j`
(`j ≥ 1`, not using `cy`) and another edge `cc'` at `c` has the same weight as `cy`, then
`w(cy) + j ≤ K`. -/
theorem corollaryE1_aux {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (K : ℕ) (w : Sym2 V → ℕ) (j : ℕ) (hj : 1 ≤ j) (c y c' : V)
    (φ : ExhaustionTreeVert j → V)
    (hb : IsBip G side) (h4 : C4Free G) (hw : IntoK G w K) (hpr : SatisfiesPR G w)
    (hcy : G.Adj c y) (hcopy : HasExhaustionTreeCopy G j y φ)
    (hnotuse : ∀ a b, (exhaustionTreeGraph j).Adj a b → s(φ a, φ b) ≠ s(c, y))
    (hcc' : G.Adj c c') (hne : c' ≠ y) (heq : w s(c, c') = w s(c, y)) :
    w s(c, y) + j ≤ K := by
  have hw1 : IsWeighting G w := fun a b h => (hw a b h).1
  by_contra hlt
  have ht : (K : ℤ) - (w s(c, y) : ℤ) < (j : ℤ) := by omega
  apply lemmaE_aux G side K w j hj (w s(c, y) : ℤ) y φ hb h4 hw hpr ht hcopy
  intro u hpar
  have hadj_tj : (exhaustionTreeGraph j).Adj (exhaustionTreeRoot j) u := by
    rw [exhaustionTreeGraph, SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inr hpar⟩
    intro h0
    rw [← h0, exhaustionTreeParent_root] at hpar
    cases hpar
  have hadj_yu : G.Adj y (φ u) := by
    rw [← hcopy.2.1]; exact hcopy.2.2 _ _ hadj_tj
  have hne_c : φ u ≠ c := by
    intro h
    have hbad := hnotuse (exhaustionTreeRoot j) u hadj_tj
    rw [hcopy.2.1, h, Sym2.eq_swap] at hbad
    exact hbad rfl
  have hgt := pr_F1 hb h4 hw1 hpr hcy hcc' hne.symm heq hadj_yu hne_c
  exact_mod_cast hgt

end ReadabilityFixedKBipartiteReduction
