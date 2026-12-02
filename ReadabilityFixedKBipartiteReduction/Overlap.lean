/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityFixedKBipartiteReduction.Defs

set_option autoImplicit false

/-! Overlap string utilities, Lemma 1 (padding), finite readability existence,
`r(G) = 0 ↔ E = ∅`, Lemma 2 (necessity of PR), and C4-free bipartite PR helpers
(`predAt`, F1, F2, subgraph inheritance). -/

@[expose] public section

namespace ReadabilityFixedKBipartiteReduction

/-! ## Basic properties of `OverlapsBy` and `ov` -/

theorem suffix_reverse_take_reverse {α : Type*} (x : List α) (i : ℕ) :
    (x.reverse.take i).reverse <:+ x := by
  refine ⟨(x.reverse.drop i).reverse, ?_⟩
  rw [← List.reverse_append, List.take_append_drop, List.reverse_reverse]

theorem length_reverse_take_reverse {α : Type*} (x : List α) (i : ℕ) (hi : i ≤ x.length) :
    (x.reverse.take i).reverse.length = i := by
  simp [List.length_take, Nat.min_eq_left hi]

theorem eq_reverse_take_reverse_of_suffix {α : Type*} {z x : List α} (h : z <:+ x) :
    z = (x.reverse.take z.length).reverse := by
  rcases h with ⟨t, rfl⟩
  rw [List.reverse_append, List.take_left' (by simp), List.reverse_reverse]

theorem eq_take_of_prefix {α : Type*} {z y : List α} (h : z <+: y) :
    z = y.take z.length := by
  rcases h with ⟨t, rfl⟩
  rw [List.take_left]

theorem overlapsBy_iff_take {α : Type*} (x y : List α) (i : ℕ) :
    OverlapsBy x y i ↔
      1 ≤ i ∧ i ≤ min x.length y.length ∧ (x.reverse.take i).reverse = y.take i := by
  constructor
  · rintro ⟨hi, z, rfl, hs, hp⟩
    have hzx : z.length ≤ x.length := hs.length_le
    have hzy : z.length ≤ y.length := hp.length_le
    refine ⟨hi, Nat.le_min.2 ⟨hzx, hzy⟩, ?_⟩
    rw [← eq_reverse_take_reverse_of_suffix hs, ← eq_take_of_prefix hp]
  · rintro ⟨hi, hmin, heq⟩
    have hix : i ≤ x.length := le_trans hmin (Nat.min_le_left _ _)
    refine ⟨hi, (x.reverse.take i).reverse, length_reverse_take_reverse x i hix,
      suffix_reverse_take_reverse x i, ?_⟩
    rw [heq]
    exact List.take_prefix i y

theorem ov_eq_zero_iff {α : Type*} [DecidableEq α] (x y : List α) :
    ov x y = 0 ↔ ∀ i, ¬OverlapsBy x y i := by
  unfold ov
  cases hfind : (List.range' 1 (min x.length y.length)).find?
      (fun i => decide ((x.reverse.take i).reverse = y.take i)) with
  | none =>
    simp only [Option.getD_none, true_iff]
    intro i hi
    rw [overlapsBy_iff_take] at hi
    have hmem : i ∈ List.range' 1 (min x.length y.length) := by
      rw [List.mem_range']
      exact ⟨i - 1, by omega, by omega⟩
    have hfalse := List.find?_eq_none.1 hfind i hmem
    simp [hi.2.2] at hfalse
  | some j =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    rw [List.mem_range'] at hmem
    rcases hmem with ⟨k, hk, rfl⟩
    simp only [Option.getD_some, decide_eq_true_eq, Nat.one_mul] at hpred ⊢
    constructor
    · intro h0; omega
    · intro hall
      exact False.elim (hall (1 + k) ((overlapsBy_iff_take x y (1 + k)).2
        ⟨by omega, by omega, hpred⟩))

theorem ov_pos_iff {α : Type*} [DecidableEq α] (x y : List α) :
    0 < ov x y ↔ ∃ i, OverlapsBy x y i := by
  rw [Nat.pos_iff_ne_zero, ne_eq, ov_eq_zero_iff]
  push Not
  rfl

theorem ov_spec {α : Type*} [DecidableEq α] (x y : List α) (h : 0 < ov x y) :
    OverlapsBy x y (ov x y) ∧ ∀ j, OverlapsBy x y j → ov x y ≤ j := by
  unfold ov at h ⊢
  cases hfind : (List.range' 1 (min x.length y.length)).find?
      (fun i => decide ((x.reverse.take i).reverse = y.take i)) with
  | none =>
    rw [hfind] at h
    simp at h
  | some i =>
    simp only [Option.getD_some]
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [decide_eq_true_eq] at hpred
    rw [List.mem_range'] at hmem
    rcases hmem with ⟨k, hk, rfl⟩
    simp only [Nat.one_mul] at hpred ⊢
    refine ⟨(overlapsBy_iff_take x y (1 + k)).2 ⟨by omega, by omega, hpred⟩, ?_⟩
    intro j hj
    rw [overlapsBy_iff_take] at hj
    by_contra hlt
    have hjk : j < 1 + k := by omega
    rcases List.find?_eq_some_iff_append.1 hfind with ⟨_, pre, suf, happ, hpre⟩
    have hj_mem : j ∈ pre := by
      have hidx_pre : pre.length = k := by
        have hget : (List.range' 1 (min x.length y.length))[pre.length]? = some (1 + 1 * k) := by
          rw [happ]; simp
        have hlt_len : pre.length < (List.range' 1 (min x.length y.length)).length := by
          have := congrArg List.length happ
          simp at this ⊢; omega
        rw [List.getElem?_eq_getElem hlt_len, List.getElem_range'] at hget
        have := Option.some.inj hget
        omega
      have hlt_j : j - 1 < pre.length := by omega
      have hget_j : (List.range' 1 (min x.length y.length))[j - 1]? = some j := by
        have hlt_all : j - 1 < (List.range' 1 (min x.length y.length)).length := by
          simp; omega
        rw [List.getElem?_eq_getElem hlt_all, List.getElem_range']
        congr 1; omega
      rw [happ, List.getElem?_append_left hlt_j] at hget_j
      exact List.mem_of_getElem? hget_j
    have hnot := hpre j hj_mem
    simp [hj.2.2] at hnot

theorem ov_eq_iff {α : Type*} [DecidableEq α] (x y : List α) (i : ℕ) (hi : 1 ≤ i) :
    ov x y = i ↔ OverlapsBy x y i ∧ ∀ j, OverlapsBy x y j → i ≤ j := by
  constructor
  · intro heq
    have hpos : 0 < ov x y := by omega
    have hspec := ov_spec x y hpos
    rwa [heq] at hspec
  · rintro ⟨hov, hmin⟩
    have hpos : 0 < ov x y := (ov_pos_iff x y).2 ⟨i, hov⟩
    have hspec := ov_spec x y hpos
    exact le_antisymm (hspec.2 i hov) (hmin (ov x y) hspec.1)

theorem ov_le_min {α : Type*} [DecidableEq α] (x y : List α) :
    ov x y ≤ min x.length y.length := by
  by_cases h : 0 < ov x y
  · exact ((overlapsBy_iff_take x y (ov x y)).1 (ov_spec x y h).1).2.1
  · omega

theorem ov_le_left {α : Type*} [DecidableEq α] (x y : List α) : ov x y ≤ x.length :=
  le_trans (ov_le_min x y) (Nat.min_le_left _ _)

theorem ov_le_right {α : Type*} [DecidableEq α] (x y : List α) : ov x y ≤ y.length :=
  le_trans (ov_le_min x y) (Nat.min_le_right _ _)

theorem exists_mem_of_overlapsBy {α : Type*} {x y : List α} {i : ℕ} (h : OverlapsBy x y i) :
    ∃ a, a ∈ x ∧ a ∈ y := by
  rcases h with ⟨hi, z, hlen, hs, hp⟩
  cases z with
  | nil => simp at hlen; omega
  | cons a zs =>
    exact ⟨a, hs.subset (List.mem_cons_self ..), hp.subset (List.mem_cons_self ..)⟩

theorem ov_eq_zero_of_disjoint {α : Type*} [DecidableEq α] {x y : List α}
    (h : ∀ a ∈ x, a ∉ y) : ov x y = 0 := by
  rw [ov_eq_zero_iff]
  intro i hi
  rcases exists_mem_of_overlapsBy hi with ⟨a, hax, hay⟩
  exact h a hax hay

theorem ov_self_of_nodup {α : Type*} [DecidableEq α] (x : List α)
    (hne : x ≠ []) (hnd : x.Nodup) : ov x x = x.length := by
  have hlen : 1 ≤ x.length := List.length_pos_of_ne_nil hne
  rw [ov_eq_iff x x x.length hlen]
  refine ⟨⟨hlen, x, rfl, List.suffix_refl x, List.prefix_refl x⟩, ?_⟩
  intro j hj
  rcases hj with ⟨hj1, z, hzl, ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
  by_contra hlt
  have htz : t₁.length + z.length = x.length := by
    have := congrArg List.length ht₁; simp at this; omega
  have ht1_pos : 0 < t₁.length := by omega
  have hz_pos : 0 < z.length := by omega
  have hx0 : x[0]'(by omega) = z[0]'hz_pos := by
    have hopt : x[0]? = some (z[0]'hz_pos) := by
      rw [← ht₂, List.getElem?_append_left hz_pos, List.getElem?_eq_getElem hz_pos]
    rw [List.getElem?_eq_getElem (by omega)] at hopt
    exact Option.some.inj hopt
  have hxt : x[t₁.length]'(by omega) = z[0]'hz_pos := by
    have hopt : x[t₁.length]? = some (z[0]'hz_pos) := by
      rw [← ht₁, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_eq_getElem hz_pos]
    rw [List.getElem?_eq_getElem (by omega)] at hopt
    exact Option.some.inj hopt
  have heq_idx := (List.Nodup.getElem_inj_iff hnd).1 (hx0.trans hxt.symm)
  omega

theorem overlapsBy_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (x y : List α) (i : ℕ) : OverlapsBy (x.map f) (y.map f) i ↔ OverlapsBy x y i := by
  rw [overlapsBy_iff_take, overlapsBy_iff_take]
  simp only [List.length_map]
  constructor
  · rintro ⟨hi, hmin, heq⟩
    refine ⟨hi, hmin, ?_⟩
    rw [← List.map_reverse, ← List.map_take, ← List.map_reverse, ← List.map_take] at heq
    exact List.map_injective_iff.2 hf heq
  · rintro ⟨hi, hmin, heq⟩
    refine ⟨hi, hmin, ?_⟩
    rw [← List.map_reverse, ← List.map_take, ← List.map_reverse, ← List.map_take, heq]

theorem ov_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (x y : List α) :
    ov (x.map f) (y.map f) = ov x y := by
  by_cases h : 0 < ov x y
  · have hspec := ov_spec x y h
    rw [ov_eq_iff _ _ (ov x y) h]
    refine ⟨(overlapsBy_map_injective hf x y _).2 hspec.1, ?_⟩
    intro j hj
    exact hspec.2 j ((overlapsBy_map_injective hf x y j).1 hj)
  · have h0 : ov x y = 0 := by omega
    rw [h0, ov_eq_zero_iff]
    rw [ov_eq_zero_iff] at h0
    intro i hi
    exact h0 i ((overlapsBy_map_injective hf x y i).1 hi)

theorem overlapsBy_append_fresh {α : Type*} (p x y q : List α)
    (hp : ∀ a ∈ p, a ∉ y ∧ a ∉ q) (hq : ∀ a ∈ q, a ∉ p ∧ a ∉ x) (i : ℕ) :
    OverlapsBy (p ++ x) (y ++ q) i ↔ OverlapsBy x y i := by
  constructor
  · rintro ⟨hi, z, hzl, hs, hpfx⟩
    have hzx : z.length ≤ x.length := by
      by_contra hgt
      rcases hs with ⟨t, ht⟩
      have ht_lt : t.length < p.length := by
        have := congrArg List.length ht; simp at this; omega
      have hmem_z : p[t.length]'ht_lt ∈ z := by
        have hz_idx : t.length < (t ++ z).length := by
          simp; omega
        have heq_el : (p ++ x)[t.length]'(by simp; omega) = (t ++ z)[t.length]'hz_idx := by
          simp [ht]
        rw [List.getElem_append_left ht_lt, List.getElem_append_right (le_refl _)] at heq_el
        simp only [Nat.sub_self] at heq_el
        rw [heq_el]
        exact List.getElem_mem _
      have hmem_yq : p[t.length]'ht_lt ∈ y ++ q := hpfx.subset hmem_z
      rw [List.mem_append] at hmem_yq
      have hnot := hp _ (List.getElem_mem ht_lt)
      exact hmem_yq.elim hnot.1 hnot.2
    have hzy : z.length ≤ y.length := by
      by_contra hgt
      rcases hpfx with ⟨t, ht⟩
      have hylt : y.length < z.length := by omega
      have hqlt : 0 < q.length := by
        have := congrArg List.length ht; simp at this; omega
      have hmem_z : q[0]'hqlt ∈ z := by
        have heq_el : (y ++ q)[y.length]'(by simp; omega) = (z ++ t)[y.length]'(by simp; omega) := by
          simp [ht]
        rw [List.getElem_append_right (le_refl _), List.getElem_append_left hylt] at heq_el
        simp only [Nat.sub_self] at heq_el
        rw [heq_el]
        exact List.getElem_mem _
      have hmem_px : q[0]'hqlt ∈ p ++ x := hs.subset hmem_z
      rw [List.mem_append] at hmem_px
      have hnot := hq _ (List.getElem_mem hqlt)
      exact hmem_px.elim hnot.1 hnot.2
    refine ⟨hi, z, hzl, ?_, ?_⟩
    · rw [eq_reverse_take_reverse_of_suffix hs]
      rw [List.reverse_append, List.take_append_of_le_length (by simp; exact hzx)]
      exact suffix_reverse_take_reverse x z.length
    · rw [eq_take_of_prefix hpfx, List.take_append_of_le_length hzy]
      exact List.take_prefix z.length y
  · rintro ⟨hi, z, hzl, hs, hpfx⟩
    exact ⟨hi, z, hzl, hs.trans (List.suffix_append p x), hpfx.trans (List.prefix_append y q)⟩

theorem ov_append_fresh {α : Type*} [DecidableEq α] (p x y q : List α)
    (hp : ∀ a ∈ p, a ∉ y ∧ a ∉ q) (hq : ∀ a ∈ q, a ∉ p ∧ a ∉ x) :
    ov (p ++ x) (y ++ q) = ov x y := by
  by_cases h : 0 < ov x y
  · have hspec := ov_spec x y h
    rw [ov_eq_iff _ _ (ov x y) h]
    refine ⟨(overlapsBy_append_fresh p x y q hp hq _).2 hspec.1, ?_⟩
    intro j hj
    exact hspec.2 j ((overlapsBy_append_fresh p x y q hp hq j).1 hj)
  · have h0 : ov x y = 0 := by omega
    rw [h0, ov_eq_zero_iff]
    rw [ov_eq_zero_iff] at h0
    intro i hi
    exact h0 i ((overlapsBy_append_fresh p x y q hp hq i).1 hi)

/-! ## Lemma 1 (padding), existence of overlap labeling, and `r(G) = 0 ↔ E = ∅` -/

/-- Upper bound on all natural-number symbols appearing in a labeling `ℓ : V → List ℕ`. -/
noncomputable def maxLabelSym {V : Type*} [Fintype V] (ℓ : V → List ℕ) : ℕ :=
  Finset.univ.sup fun v => (ℓ v).foldr max 0

theorem lt_succ_maxLabelSym {V : Type*} [Fintype V] (ℓ : V → List ℕ) {v : V} {a : ℕ}
    (ha : a ∈ ℓ v) : a ≤ maxLabelSym ℓ := by
  have h1 : a ≤ (ℓ v).foldr max 0 := by
    generalize ℓ v = l at ha ⊢
    induction l with
    | nil => cases ha
    | cons x xs ih =>
      simp only [List.mem_cons] at ha
      simp only [List.foldr_cons]
      rcases ha with rfl | ha'
      · exact le_max_left _ _
      · exact le_trans (ih ha') (le_max_right _ _)
  exact le_trans h1 (Finset.le_sup (f := fun v => (ℓ v).foldr max 0) (Finset.mem_univ v))

/-- Lemma 1 (padding): an overlap labeling with all strings of length `≤ L` yields one with
all strings of length exactly `L` and identical overlap weights. -/
theorem lemma1_padding_aux {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (L : ℕ) (ℓ : V → List ℕ)
    (hlen : ∀ x, (ℓ x).length ≤ L) (hlab : IsOverlapLabeling G side ℓ) :
    ∃ ℓ' : V → List ℕ, (∀ x, (ℓ' x).length = L) ∧ IsOverlapLabeling G side ℓ' ∧
      ∀ u v, side u = false → side v = true → ov (ℓ' u) (ℓ' v) = ov (ℓ u) (ℓ v) := by
  let M : ℕ := maxLabelSym ℓ + 1
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let pad : V → List ℕ := fun x =>
    (List.range (L - (ℓ x).length)).map fun j => M + (e x).1 * (L + 1) + j
  let ℓ' : V → List ℕ := fun x =>
    if side x = false then pad x ++ ℓ x else ℓ x ++ pad x
  have hpad_len : ∀ x, (pad x).length = L - (ℓ x).length := by
    intro x; simp [pad]
  have hpad_mem : ∀ x a, a ∈ pad x ↔ ∃ j < L - (ℓ x).length, a = M + (e x).1 * (L + 1) + j := by
    intro x a
    simp only [pad, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  have hpad_ge : ∀ x a, a ∈ pad x → M ≤ a := by
    intro x a ha
    rcases (hpad_mem x a).1 ha with ⟨j, _, rfl⟩
    omega
  have hpad_disj : ∀ u v, u ≠ v → ∀ a ∈ pad u, a ∉ pad v := by
    intro u v huv a hau hav
    rcases (hpad_mem u a).1 hau with ⟨ju, hju, rfl⟩
    rcases (hpad_mem v _).1 hav with ⟨jv, hjv, heq⟩
    have hne : (e u).1 ≠ (e v).1 := fun h => huv (e.injective (Fin.ext h))
    have hju' : ju < L + 1 := by omega
    have hjv' : jv < L + 1 := by omega
    have hq : (L + 1) * (e u).1 + ju = (L + 1) * (e v).1 + jv := by
      rw [Nat.mul_comm (L + 1), Nat.mul_comm (L + 1)]; omega
    have hdiv := congrArg (· / (L + 1)) hq
    rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt hju', Nat.div_eq_of_lt hjv'] at hdiv
    omega
  have hov_eq : ∀ u v, side u = false → side v = true → ov (ℓ' u) (ℓ' v) = ov (ℓ u) (ℓ v) := by
    intro u v hu hv
    have huv : u ≠ v := by intro h; subst h; rw [hu] at hv; exact Bool.noConfusion hv
    simp only [ℓ', hu, hv, ↓reduceIte, Bool.true_eq_false]
    apply ov_append_fresh
    · intro a ha
      refine ⟨?_, hpad_disj u v huv a ha⟩
      intro hav
      have h1 := hpad_ge u a ha
      have h2 := lt_succ_maxLabelSym ℓ hav
      omega
    · intro a ha
      refine ⟨hpad_disj v u huv.symm a ha, ?_⟩
      intro hau
      have h1 := hpad_ge v a ha
      have h2 := lt_succ_maxLabelSym ℓ hau
      omega
  refine ⟨ℓ', ?_, ?_, hov_eq⟩
  · intro x
    dsimp only [ℓ']
    split_ifs <;> simp only [List.length_append, hpad_len] <;> have := hlen x <;> omega
  · intro u v hu hv
    rw [hov_eq u v hu hv]
    exact hlab u v hu hv

/-- Braga–Meidanis single-edge insertion step: preserves all existing overlaps while making
`(u, v)` overlap, using a fresh symbol `c`. -/
theorem bm_insert_edge {V : Type*} [DecidableEq V] (side : V → Bool)
    (E : V → V → Prop) (ℓ : V → List ℕ)
    (hlab : ∀ x y, side x = false → side y = true → (E x y ↔ 0 < ov (ℓ x) (ℓ y)))
    (u v : V) (hu : side u = false) (hv : side v = true) (c : ℕ)
    (hc : ∀ z, c ∉ ℓ z) :
    let N := ℓ v ++ [c] ++ ℓ u
    let ℓ' : V → List ℕ := fun z => if z = u ∨ z = v then N else ℓ z
    ∀ x y, side x = false → side y = true →
      ((E x y ∨ (x = u ∧ y = v)) ↔ 0 < ov (ℓ' x) (ℓ' y)) := by
  intro N ℓ' x y hx hy
  have huv : u ≠ v := by intro h; subst h; rw [hu] at hv; exact Bool.noConfusion hv
  have hN_ne : N ≠ [] := by simp [N]
  have hN_ov : 0 < ov N N := by
    rw [ov_pos_iff]
    exact ⟨N.length, List.length_pos_of_ne_nil hN_ne, N, rfl, List.suffix_refl N, List.prefix_refl N⟩
  have hxv : x ≠ v := by intro h; subst h; rw [hx] at hv; exact Bool.noConfusion hv
  have hyu : y ≠ u := by intro h; subst h; rw [hy] at hu; exact Bool.noConfusion hu
  by_cases hxu : x = u <;> by_cases hyv : y = v
  · subst x; subst y
    simp only [ℓ', true_or, or_true, ↓reduceIte, and_self, or_true, true_iff]
    exact hN_ov
  · subst x
    simp only [ℓ', true_or, ↓reduceIte, hyu, hyv, or_self, and_false, or_false]
    rw [hlab u y hx hy, ov_pos_iff, ov_pos_iff]
    constructor
    · rintro ⟨i, hi, z, hzl, hs, hp⟩
      exact ⟨i, hi, z, hzl, hs.trans (List.suffix_append (ℓ v ++ [c]) (ℓ u)), hp⟩
    · rintro ⟨i, hi, z, hzl, hs, hp⟩
      have hzu : z.length ≤ (ℓ u).length := by
        by_contra hgt
        rcases hs with ⟨t, ht⟩
        have ht_le : t.length ≤ (ℓ v).length := by
          have := congrArg List.length ht; simp [N] at this; omega
        have hc_mem : c ∈ z := by
          have h1 : (ℓ v ++ [c] ++ ℓ u)[(ℓ v).length]? = some c := by
            rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
          have h2 : (t ++ z)[(ℓ v).length]? = some c := by rw [ht]; exact h1
          rw [List.getElem?_append_right ht_le] at h2
          exact List.mem_of_getElem? h2
        exact hc y (hp.subset hc_mem)
      refine ⟨i, hi, z, hzl, ?_, hp⟩
      rw [eq_reverse_take_reverse_of_suffix hs]
      simp only [N, List.reverse_append, List.append_assoc]
      rw [List.take_append_of_le_length (by simp; exact hzu)]
      exact suffix_reverse_take_reverse (ℓ u) z.length
  · subst y
    simp only [ℓ', hxu, hxv, or_self, or_true, ↓reduceIte, false_and, or_false]
    rw [hlab x v hx hy, ov_pos_iff, ov_pos_iff]
    constructor
    · rintro ⟨i, hi, z, hzl, hs, hp⟩
      exact ⟨i, hi, z, hzl, hs, hp.trans (by
        rw [show N = ℓ v ++ ([c] ++ ℓ u) by simp [N, List.append_assoc]]
        exact List.prefix_append _ _)⟩
    · rintro ⟨i, hi, z, hzl, hs, hp⟩
      have hzv : z.length ≤ (ℓ v).length := by
        by_contra hgt
        rcases hp with ⟨t, ht⟩
        have hc_mem : c ∈ z := by
          have h1 : (ℓ v ++ [c] ++ ℓ u)[(ℓ v).length]? = some c := by
            rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
          have h2 : (z ++ t)[(ℓ v).length]? = some c := by rw [ht]; exact h1
          rw [List.getElem?_append_left (by omega)] at h2
          exact List.mem_of_getElem? h2
        exact hc x (hs.subset hc_mem)
      refine ⟨i, hi, z, hzl, hs, ?_⟩
      rw [eq_take_of_prefix hp]
      have hN' : N = ℓ v ++ ([c] ++ ℓ u) := by simp [N, List.append_assoc]
      rw [hN', List.take_append_of_le_length hzv]
      exact List.take_prefix z.length (ℓ v)
  · simp only [ℓ', hxu, hxv, hyu, hyv, or_self, ↓reduceIte, and_false, or_false]
    exact hlab x y hx hy

/-- Every finite bipartite graph admits some overlap labeling. -/
theorem exists_overlapLabeling {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool) :
    ∃ ℓ : V → List ℕ, IsOverlapLabeling G side ℓ := by
  classical
  let edges : List (V × V) :=
    (Finset.univ.filter fun p : V × V => side p.1 = false ∧ side p.2 = true ∧ G.Adj p.1 p.2).toList
  have hbuild : ∀ (es : List (V × V)),
      (∀ e ∈ es, side e.1 = false ∧ side e.2 = true) →
      ∃ ℓ : V → List ℕ, ∀ x y, side x = false → side y = true →
        ((x, y) ∈ es ↔ 0 < ov (ℓ x) (ℓ y)) := by
    intro es
    induction es with
    | nil =>
      intro _
      refine ⟨fun _ => [], ?_⟩
      intro x y _ _
      simp [ov]
    | cons e es ih =>
      intro hes
      obtain ⟨ℓ, hℓ⟩ := ih (fun e' he' => hes e' (List.mem_cons_of_mem e he'))
      have he := hes e (List.mem_cons_self ..)
      let c : ℕ := maxLabelSym ℓ + 1
      have hc : ∀ z, c ∉ ℓ z := fun z hz => by
        have := lt_succ_maxLabelSym ℓ hz; omega
      have hstep := bm_insert_edge side (fun x y => (x, y) ∈ es) ℓ hℓ e.1 e.2 he.1 he.2 c hc
      refine ⟨fun z => if z = e.1 ∨ z = e.2 then ℓ e.2 ++ [c] ++ ℓ e.1 else ℓ z, ?_⟩
      intro x y hx hy
      rw [← hstep x y hx hy]
      simp only [List.mem_cons, Prod.ext_iff, or_comm]
  obtain ⟨ℓ, hℓ⟩ := hbuild edges (fun e he => by
    have hm := (Finset.mem_toList.1 he)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact ⟨hm.1, hm.2.1⟩)
  refine ⟨ℓ, ?_⟩
  intro u v hu hv
  rw [← hℓ u v hu hv]
  simp [edges, hu, hv]

/-- Every finite bipartite graph admits an exact-length overlap labeling of some length `L`. -/
theorem exists_hasExactLabeling {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool) :
    ∃ L, HasExactLabeling G side L := by
  obtain ⟨ℓ, hlab⟩ := exists_overlapLabeling G side
  let L : ℕ := Finset.univ.sup fun v => (ℓ v).length
  have hlen : ∀ x, (ℓ x).length ≤ L :=
    fun x => Finset.le_sup (f := fun v => (ℓ v).length) (Finset.mem_univ x)
  obtain ⟨ℓ', hlen', hlab', _⟩ := lemma1_padding_aux G side L ℓ hlen hlab
  exact ⟨L, ℓ', hlen', hlab'⟩

theorem readLe_iff_readability_le {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (k : ℕ) : ReadLe G side k ↔ readability G side ≤ k := by
  constructor
  · rintro ⟨L, hLk, hL⟩
    exact le_trans (Nat.sInf_le hL) hLk
  · intro hle
    have hne : {L : ℕ | HasExactLabeling G side L}.Nonempty := exists_hasExactLabeling G side
    exact ⟨readability G side, hle, Nat.sInf_mem hne⟩

/-- Boundary property: `r(G) = 0` iff `E(G)` is empty. -/
theorem readability_eq_zero_iff_aux {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (hb : IsBip G side) :
    readability G side = 0 ↔ ∀ u v, ¬G.Adj u v := by
  constructor
  · intro h0 u v huv
    have hne : {L : ℕ | HasExactLabeling G side L}.Nonempty := exists_hasExactLabeling G side
    have hex0 : HasExactLabeling G side 0 := by
      have hm := Nat.sInf_mem hne
      rwa [show sInf {L : ℕ | HasExactLabeling G side L} = 0 from h0] at hm
    rcases hex0 with ⟨ℓ, hlen, hlab⟩
    have h0len : ∀ x, ℓ x = [] := fun x => List.eq_nil_of_length_eq_zero (hlen x)
    rcases hb.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have hpos := (hlab u v hu hv).1 huv
      rw [h0len u, h0len v] at hpos
      simp [ov] at hpos
    · have hpos := (hlab v u hv hu).1 huv.symm
      rw [h0len v, h0len u] at hpos
      simp [ov] at hpos
  · intro hno
    unfold readability
    apply Nat.sInf_eq_zero.2
    left
    refine ⟨fun _ => [], fun _ => rfl, ?_⟩
    intro u v _ _
    simp [hno u v, ov]

/-! ## Lemma 2 (necessity of P4-rule) -/

theorem labelingWeight_eq_ov {V : Type*} (side : V → Bool) (ℓ : V → List ℕ)
    {u v : V} (hu : side u = false) (hv : side v = true) :
    labelingWeight side ℓ s(u, v) = ov (ℓ u) (ℓ v) := by
  simp [labelingWeight, pairOverlapWeight, hu, hv]

theorem labelingWeight_eq_ov_symm {V : Type*} (side : V → Bool) (ℓ : V → List ℕ)
    {u v : V} (hu : side u = true) (hv : side v = false) :
    labelingWeight side ℓ s(u, v) = ov (ℓ v) (ℓ u) := by
  rw [Sym2.eq_swap]
  exact labelingWeight_eq_ov side ℓ hv hu

theorem isBip_ne_side {V : Type*} {G : SimpleGraph V} {side : V → Bool}
    (hb : IsBip G side) {u v : V} (h : G.Adj u v) : side u ≠ side v := by
  rcases hb.mem_of_adj h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · simp only [Set.mem_ofPred_eq] at hu hv; rw [hu, hv]; decide
  · simp only [Set.mem_ofPred_eq] at hu hv; rw [hu, hv]; decide

/-- Core overlap geometry of Lemma 2 when `b ∈ V_s` and `c ∈ V_p`. -/
private theorem lemma2_core {V : Type*} (G : SimpleGraph V) (side : V → Bool)
    (ℓ : V → List ℕ) (hlab : IsOverlapLabeling G side ℓ)
    {a b c d : V} (ha : side a = true) (hb' : side b = false)
    (hc : side c = true) (hd : side d = false)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hnad : ¬G.Adj a d)
    (h1 : labelingWeight side ℓ s(a, b) ≤ labelingWeight side ℓ s(b, c))
    (h2 : labelingWeight side ℓ s(c, d) ≤ labelingWeight side ℓ s(b, c)) :
    labelingWeight side ℓ s(a, b) + labelingWeight side ℓ s(c, d) ≤
      labelingWeight side ℓ s(b, c) := by
  simp only [labelingWeight_eq_ov_symm side ℓ ha hb', labelingWeight_eq_ov side ℓ hb' hc,
    labelingWeight_eq_ov_symm side ℓ hc hd] at h1 h2 ⊢
  set i1 := ov (ℓ b) (ℓ a)
  set i2 := ov (ℓ b) (ℓ c)
  set i3 := ov (ℓ d) (ℓ c)
  have hi1_pos : 0 < i1 := (hlab b a hb' ha).1 hab.symm
  have hi2_pos : 0 < i2 := (hlab b c hb' hc).1 hbc
  have hi3_pos : 0 < i3 := (hlab d c hd hc).1 hcd.symm
  by_contra hlt
  have hsum : i2 < i1 + i3 := by omega
  have hs1 := (overlapsBy_iff_take _ _ _).1 (ov_spec (ℓ b) (ℓ a) hi1_pos).1
  have hs2 := (overlapsBy_iff_take _ _ _).1 (ov_spec (ℓ b) (ℓ c) hi2_pos).1
  have hs3 := (overlapsBy_iff_take _ _ _).1 (ov_spec (ℓ d) (ℓ c) hi3_pos).1
  set X : List ℕ := (ℓ c).take i2
  have hX_len : X.length = i2 := by
    simp only [X, List.length_take]
    exact Nat.min_eq_left (le_trans hs2.2.1 (Nat.min_le_right _ _))
  have hX_eq_b : (ℓ b).reverse.take i2 = X.reverse := by
    rw [← hs2.2.2, List.reverse_reverse]
  -- `X.take i3 = (ℓ c).take i3 = ((ℓ d).reverse.take i3).reverse <:+ ℓ d`
  have hX_take_i3 : X.take i3 <:+ ℓ d := by
    have htake : X.take i3 = (ℓ c).take i3 := by
      simp [X, List.take_take, Nat.min_eq_left h2]
    rw [htake, ← hs3.2.2]
    exact suffix_reverse_take_reverse (ℓ d) i3
  -- `X.drop (i2 - i1) = (ℓ a).take i1 <+: ℓ a`
  have hX_drop : X.drop (i2 - i1) <+: ℓ a := by
    have h1eq : X.drop (i2 - i1) = ((ℓ b).reverse.take i1).reverse := by
      have hrev : (X.drop (i2 - i1)).reverse = X.reverse.take i1 := by
        rw [List.reverse_drop, hX_len, show i2 - (i2 - i1) = i1 by omega]
      have htake1 : X.reverse.take i1 = (ℓ b).reverse.take i1 := by
        rw [← hX_eq_b, List.take_take, Nat.min_eq_left h1]
      rw [← List.reverse_reverse (X.drop (i2 - i1)), hrev, htake1]
    rw [h1eq, hs1.2.2]
    exact List.take_prefix i1 (ℓ a)
  set z : List ℕ := (X.take i3).drop (i2 - i1)
  have hz_len : z.length = i1 + i3 - i2 := by
    simp [z, List.length_drop, List.length_take, hX_len, Nat.min_eq_left h2]
    omega
  have hz_suf : z <:+ ℓ d := (List.drop_suffix (i2 - i1) (X.take i3)).trans hX_take_i3
  have hz_pre : z <+: ℓ a := by
    have hz_eq : z = (X.drop (i2 - i1)).take (i3 - (i2 - i1)) := by
      simp [z, List.drop_take]
    rw [hz_eq]
    exact (List.take_prefix _ _).trans hX_drop
  have hov_da : 0 < ov (ℓ d) (ℓ a) :=
    (ov_pos_iff (ℓ d) (ℓ a)).2 ⟨i1 + i3 - i2, by omega, z, hz_len, hz_suf, hz_pre⟩
  exact hnad ((hlab d a hd ha).2 hov_da).symm

/-- Lemma 2 (necessity): the weighting of any overlap labeling satisfies PR. -/
theorem lemma2_necessity_aux {V : Type*} (G : SimpleGraph V) (side : V → Bool)
    (hb : IsBip G side) (ℓ : V → List ℕ) (hlab : IsOverlapLabeling G side ℓ) :
    SatisfiesPR G (labelingWeight side ℓ) := by
  intro a b c d _ _ _ hab hbc hcd _ _ hnad h1 h2
  rcases hb.mem_of_adj hbc with ⟨hb0, hc1⟩ | ⟨hb1, hc0⟩
  · simp only [Set.mem_ofPred_eq] at hb0 hc1
    have ha1 : side a = true := by
      have hne := isBip_ne_side hb hab; rw [hb0] at hne; cases hsa : side a <;> simp_all
    have hd0 : side d = false := by
      have hne := isBip_ne_side hb hcd; rw [hc1] at hne; cases hsd : side d <;> simp_all
    exact lemma2_core G side ℓ hlab ha1 hb0 hc1 hd0 hab hbc hcd hnad h1 h2
  · simp only [Set.mem_ofPred_eq] at hb1 hc0
    have ha0 : side a = false := by
      have hne := isBip_ne_side hb hab; rw [hb1] at hne; cases hsa : side a <;> simp_all
    have hd1 : side d = true := by
      have hne := isBip_ne_side hb hcd; rw [hc0] at hne; cases hsd : side d <;> simp_all
    have hcore := lemma2_core G side ℓ hlab hd1 hc0 hb1 ha0 hcd.symm hbc.symm hab.symm
      (fun h => hnad h.symm)
      (by simpa only [Sym2.eq_swap] using h2)
      (by simpa only [Sym2.eq_swap] using h1)
    rw [Sym2.eq_swap (a := d) (b := c), Sym2.eq_swap (a := b) (b := a),
      Sym2.eq_swap (a := c) (b := b), Nat.add_comm] at hcore
    exact hcore

/-! ## C4-free bipartite PR helpers: inducedness, `predAt`, F1, F2, subgraph inheritance -/

theorem c4Free_bip_path_induced {V : Type*} {G : SimpleGraph V} {side : V → Bool}
    (hb : IsBip G side) (h4 : C4Free G) {a b c d : V}
    (hac : a ≠ c) (hbd : b ≠ d) (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) :
    a ≠ d ∧ ¬G.Adj a c ∧ ¬G.Adj b d ∧ ¬G.Adj a d := by
  have hsab := isBip_ne_side hb hab
  have hsbc := isBip_ne_side hb hbc
  have hscd := isBip_ne_side hb hcd
  have hsac : side a = side c := by
    cases hsa : side a <;> cases hsb : side b <;> cases hsc : side c <;> simp_all
  have hsbd : side b = side d := by
    cases hsb : side b <;> cases hsc : side c <;> cases hsd : side d <;> simp_all
  have had : a ≠ d := by
    intro h; subst h; rw [hsac] at hscd; exact hscd.symm rfl
  have hnac : ¬G.Adj a c := fun h => isBip_ne_side hb h hsac
  have hnbd : ¬G.Adj b d := fun h => isBip_ne_side hb h hsbd
  have hnad : ¬G.Adj a d := by
    intro h
    apply h4
    refine ⟨⟨⟨fun i => match i with | 0 => a | 1 => b | 2 => c | 3 => d, ?_⟩, ?_⟩⟩
    · intro x y hxy
      fin_cases x <;> fin_cases y
      all_goals first
        | exact absurd hxy (by decide)
        | exact hab | exact hab.symm
        | exact hbc | exact hbc.symm
        | exact hcd | exact hcd.symm
        | exact h   | exact h.symm
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> simp at hxy ⊢
      · exact absurd hxy hab.ne
      · exact absurd hxy hac
      · exact absurd hxy had
      · exact absurd hxy hab.ne.symm
      · exact absurd hxy hbc.ne
      · exact absurd hxy hbd
      · exact absurd hxy hac.symm
      · exact absurd hxy hbc.ne.symm
      · exact absurd hxy hcd.ne
      · exact absurd hxy had.symm
      · exact absurd hxy hbd.symm
      · exact absurd hxy hcd.ne.symm
  exact ⟨had, hnac, hnbd, hnad⟩

theorem satisfiesPR_apply_c4Free {V : Type*} {G : SimpleGraph V} {side : V → Bool}
    (hb : IsBip G side) (h4 : C4Free G) {w : Sym2 V → ℕ} (hpr : SatisfiesPR G w)
    {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (h1 : w s(a, b) ≤ w s(b, c)) (h2 : w s(c, d) ≤ w s(b, c)) :
    w s(a, b) + w s(c, d) ≤ w s(b, c) := by
  obtain ⟨had, hnac, hnbd, hnad⟩ := c4Free_bip_path_induced hb h4 hac hbd hab hbc hcd
  exact hpr a b c d hac hbd had hab hbc hcd hnac hnbd hnad h1 h2

theorem satisfiesPR_mono {V : Type*} {H G : SimpleGraph V} {side : V → Bool}
    (hb : IsBip G side) (h4 : C4Free G) (hle : H ≤ G) {w : Sym2 V → ℕ}
    (hpr : SatisfiesPR G w) : SatisfiesPR H w := by
  intro a b c d hac hbd _ hab hbc hcd _ _ _ h1 h2
  exact satisfiesPR_apply_c4Free hb h4 hpr hac hbd (hle hab) (hle hbc) (hle hcd) h1 h2

theorem c4Free_of_egirth_ge {V : Type*} {G : SimpleGraph V} (hg : (5 : ℕ∞) ≤ G.egirth) :
    C4Free G := by
  intro ⟨f⟩
  have hc4 : (SimpleGraph.cycleGraph 4).egirth ≤ (4 : ℕ∞) := by
    let p : (SimpleGraph.cycleGraph 4).Walk (0 : Fin 4) 0 :=
      SimpleGraph.Walk.cons (v := (1 : Fin 4)) (by decide) <|
      SimpleGraph.Walk.cons (v := (2 : Fin 4)) (by decide) <|
      SimpleGraph.Walk.cons (v := (3 : Fin 4)) (by decide) <|
      SimpleGraph.Walk.cons (v := (0 : Fin 4)) (by decide) .nil
    have hp : p.IsCycle :=
      { edges_nodup := by decide
        ne_nil := by simp [p]
        support_nodup := by decide }
    simpa [p] using hp.egirth_le_length
  have hle : G.egirth ≤ (SimpleGraph.cycleGraph 4).egirth :=
    SimpleGraph.IsContained.egirth_le ⟨f⟩
  have h54 : (5 : ℕ∞) ≤ 4 := le_trans hg (le_trans hle hc4)
  exact absurd h54 (by decide)

theorem le_predAt {V : Type*} [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℕ}
    {x y z : V} (hxz : G.Adj x z) (hne : z ≠ y) (hle : w s(x, z) ≤ w s(x, y)) :
    w s(x, z) ≤ predAt G w x y := by
  unfold predAt
  classical
  exact Finset.le_sup (f := fun z => w s(x, z))
    (Finset.mem_filter.2 ⟨Finset.mem_univ z, hxz, hne, hle⟩)

theorem predAt_le {V : Type*} [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℕ) (x y : V) :
    predAt G w x y ≤ w s(x, y) := by
  unfold predAt
  classical
  refine Finset.sup_le ?_
  intro z hz
  exact (Finset.mem_filter.1 hz).2.2.2

theorem exists_of_predAt_pos {V : Type*} [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℕ}
    {x y : V} (hpos : 0 < predAt G w x y) :
    ∃ z, G.Adj x z ∧ z ≠ y ∧ w s(x, z) = predAt G w x y := by
  unfold predAt at hpos ⊢
  classical
  set S := Finset.univ.filter fun z => G.Adj x z ∧ z ≠ y ∧ w s(x, z) ≤ w s(x, y)
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [S, hemp] at hpos
  obtain ⟨z, hz, hmax⟩ := Finset.exists_mem_eq_sup S hne (fun z => w s(x, z))
  have hz' := Finset.mem_filter.1 hz
  exact ⟨z, hz'.2.1, hz'.2.2.1, hmax.symm⟩

theorem predAt_eq_zero_of_forall_gt {V : Type*} [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℕ}
    {x y : V} (h : ∀ z, G.Adj x z → z ≠ y → w s(x, y) < w s(x, z)) :
    predAt G w x y = 0 := by
  by_contra hne
  obtain ⟨z, hxz, hzy, heq⟩ := exists_of_predAt_pos (Nat.pos_of_ne_zero hne)
  have hle := predAt_le G w x y
  have hgt := h z hxz hzy
  omega

theorem predAt_sum_le_of_pr {V : Type*} [Fintype V] {G : SimpleGraph V} {side : V → Bool}
    (hb : IsBip G side) (h4 : C4Free G) {w : Sym2 V → ℕ} (hpr : SatisfiesPR G w)
    {x y : V} (hxy : G.Adj x y) (hx : 0 < predAt G w x y) (hy : 0 < predAt G w y x) :
    predAt G w x y + predAt G w y x ≤ w s(x, y) := by
  obtain ⟨a, hxa, hay, hwa⟩ := exists_of_predAt_pos hx
  obtain ⟨d, hyd, hdx, hwd⟩ := exists_of_predAt_pos hy
  have hwa_le : w s(a, x) ≤ w s(x, y) := by
    rw [Sym2.eq_swap, hwa]; exact predAt_le G w x y
  have hwd_le : w s(y, d) ≤ w s(x, y) := by
    rw [hwd, Sym2.eq_swap (a := x) (b := y)]; exact predAt_le G w y x
  have hsum := satisfiesPR_apply_c4Free hb h4 hpr hay hdx.symm hxa.symm hxy hyd hwa_le hwd_le
  rw [Sym2.eq_swap (a := a) (b := x), hwa, hwd] at hsum
  exact hsum

/-- F1 (equal pair): if `x` has two distinct edges `xy, xy'` of the same weight `m`, then every
other edge `yz` at `y` has weight strictly greater than `m`. -/
theorem pr_F1 {V : Type*} {G : SimpleGraph V} {side : V → Bool}
    (hb : IsBip G side) (h4 : C4Free G) {w : Sym2 V → ℕ}
    (hw : IsWeighting G w) (hpr : SatisfiesPR G w)
    {x y y' z : V} (hxy : G.Adj x y) (hxy' : G.Adj x y') (hyy' : y ≠ y')
    (heq : w s(x, y') = w s(x, y)) (hyz : G.Adj y z) (hzx : z ≠ x) :
    w s(x, y) < w s(y, z) := by
  by_contra hle
  have hzy_le : w s(z, y) ≤ w s(y, x) := by
    rw [Sym2.eq_swap (a := z) (b := y), Sym2.eq_swap (a := y) (b := x)]; omega
  have hxy'_le : w s(x, y') ≤ w s(y, x) := by
    rw [Sym2.eq_swap (a := y) (b := x), heq]
  have hsum := satisfiesPR_apply_c4Free hb h4 hpr hzx hyy' hyz.symm hxy.symm hxy' hzy_le hxy'_le
  have hwpos : 1 ≤ w s(z, y) := hw z y hyz.symm
  rw [Sym2.eq_swap (a := y) (b := x), heq] at hsum
  omega

/-- F2 (forbidden interval): if `e = xz` has `1 ≤ pred_z(e)` and another edge `xy` at `x` has
weight `≤ w(xz)`, then `w(xy) + pred_z(e) ≤ w(xz)`. -/
theorem pr_F2 {V : Type*} [Fintype V] {G : SimpleGraph V} {side : V → Bool}
    (hb : IsBip G side) (h4 : C4Free G) {w : Sym2 V → ℕ}
    (hw : IsWeighting G w) (hpr : SatisfiesPR G w)
    {x y z : V} (hxz : G.Adj x z) (hxy : G.Adj x y) (hyz : y ≠ z)
    (hq : 1 ≤ predAt G w z x) (hle : w s(x, y) ≤ w s(x, z)) :
    w s(x, y) + predAt G w z x ≤ w s(x, z) := by
  have hxpos : 0 < predAt G w x z :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero (by have := hw x y hxy; omega)) (le_predAt hxy hyz hle)
  have hsum := predAt_sum_le_of_pr hb h4 hpr hxz hxpos (by omega)
  have hle_px := le_predAt hxy hyz hle
  omega

/-- Pred-form sufficiency: on a C4-free bipartite graph, if `pred_x(e) + pred_y(e) ≤ w(e)` whenever
both preds are positive, then `w` satisfies PR. -/
theorem satisfiesPR_of_pred {V : Type*} [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℕ}
    (h : ∀ x y, G.Adj x y →
      predAt G w x y = 0 ∨ predAt G w y x = 0 ∨ predAt G w x y + predAt G w y x ≤ w s(x, y)) :
    SatisfiesPR G w := by
  intro a b c d hac hbd _ hab hbc hcd _ _ _ h1 h2
  have h1' : w s(b, a) ≤ w s(b, c) := by rwa [Sym2.eq_swap]
  have h2' : w s(c, d) ≤ w s(c, b) := by rwa [Sym2.eq_swap (a := c) (b := b)]
  have hpb : w s(b, a) ≤ predAt G w b c := le_predAt hab.symm hac h1'
  have hpc : w s(c, d) ≤ predAt G w c b := le_predAt hcd hbd.symm h2'
  rcases h b c hbc with hb0 | hc0 | hsum
  · rw [hb0] at hpb
    rw [Sym2.eq_swap (a := a) (b := b)]
    omega
  · rw [hc0] at hpc
    omega
  · rw [Sym2.eq_swap (a := a) (b := b)]
    omega

end ReadabilityFixedKBipartiteReduction
