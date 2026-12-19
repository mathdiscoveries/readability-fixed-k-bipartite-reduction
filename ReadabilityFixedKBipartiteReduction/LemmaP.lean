/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityFixedKBipartiteReduction.Blocker

set_option autoImplicit false

/-! Lemma P (properties of `G' = G + B_{K,k}`): bipartition extension, connectivity equivalence,
girth preservation, maximum degree `max(Δ(G) + 1, K + 1)`, exact blocker & vertex counts, and
strong twin-freeness. -/

@[expose] public section

namespace ReadabilityFixedKBipartiteReduction

/-! ## Cardinality of `ExhaustionTreeVert` and `BlockerVert` -/

theorem exhaustionTreeVert_card : ∀ i : ℕ, Fintype.card (ExhaustionTreeVert i) = exhaustionTreeSize i
  | 0 => Fintype.card_unit
  | i + 1 => by
    change Fintype.card (Option (Fin (i + 1) × ExhaustionTreeVert i)) = 1 + (i + 1) * exhaustionTreeSize i
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, exhaustionTreeVert_card i]
    omega

theorem blockerVert_card (K k : ℕ) : Fintype.card (BlockerVert K k) = blockerSize K k := by
  unfold BlockerVert blockerSize
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fin, exhaustionTreeVert_card]
  rw [Fin.sum_univ_eq_sum_range (fun s => (K - (s + 1)) * exhaustionTreeSize (K - s))]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

theorem attachBlockers_vert_card {V : Type*} [Fintype V] (K k : ℕ) :
    Fintype.card (V ⊕ V × BlockerVert K k) = Fintype.card V * (1 + blockerSize K k) := by
  rw [Fintype.card_sum, Fintype.card_prod, blockerVert_card, Nat.mul_add, Nat.mul_one]

/-! ## Connectivity and girth preservation -/

theorem attachBlockers_reachable_host {V : Type*} (G : SimpleGraph V) (K k : ℕ)
    (x : V) (c : BlockerVert K k) :
    (attachBlockers G K k).Reachable (.inr (x, c)) (.inl x) := by
  suffices ∀ d (c : BlockerVert K k), blockerHostDepth K k (some c) = d →
      (attachBlockers G K k).Reachable (.inr (x, c)) (.inl x) from this _ c rfl
  intro d
  induction d with
  | zero =>
    intro c hc
    have hd := blockerParent_depth_succ K k c
    omega
  | succ m ih =>
    intro c hc
    have hadj : (attachBlockers G K k).Adj (.inr (x, c))
        ((blockerParent K k c).elim (.inl x) fun p => .inr (x, p)) := by
      rw [attachBlockers, SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inl rfl⟩
      cases hp : blockerParent K k c with
      | none => simp
      | some p =>
        simp only [Option.elim_some, ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and]
        intro heq; subst heq; exact blockerParent_ne_self K k c hp
    have hd := blockerParent_depth_succ K k c
    cases hp : blockerParent K k c with
    | none =>
      rw [hp] at hadj
      exact hadj.reachable
    | some p =>
      rw [hp] at hadj hd
      exact hadj.reachable.trans (ih p (by omega))

theorem attachBlockers_connected_iff {V : Type*} [Nonempty V] (G : SimpleGraph V) (K k : ℕ) :
    (attachBlockers G K k).Connected ↔ G.Connected := by
  set G' := attachBlockers G K k
  constructor
  · intro hc
    refine ⟨fun u v => ?_⟩
    obtain ⟨p⟩ := hc.preconnected (.inl u) (.inl v)
    let proj : V ⊕ V × BlockerVert K k → V := fun z => match z with
      | .inl x => x
      | .inr (x, _) => x
    have hproj : ∀ {a b : V ⊕ V × BlockerVert K k}, G'.Walk a b → G.Reachable (proj a) (proj b) := by
      intro a b q
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy _ ih =>
        have hstep : G.Reachable (proj x) (proj y) := by
          dsimp only [G', attachBlockers] at hxy
          rw [SimpleGraph.fromRel_adj] at hxy
          rcases hxy.2 with h | h
          · cases x with
            | inl u0 =>
              cases y with
              | inl v0 => exact h.reachable
              | inr _ => exact False.elim h
            | inr xc =>
              subst h
              cases hp : blockerParent K k xc.2 <;> exact SimpleGraph.Reachable.refl _
          · cases y with
            | inl u0 =>
              cases x with
              | inl v0 => exact h.symm.reachable
              | inr _ => exact False.elim h
            | inr xc =>
              subst h
              cases hp : blockerParent K k xc.2 <;> exact SimpleGraph.Reachable.refl _
        exact hstep.trans ih
    exact hproj p
  · intro hc
    have : Nonempty (V ⊕ V × BlockerVert K k) := ⟨.inl (Classical.arbitrary V)⟩
    have hlift : ∀ {u v : V}, G.Walk u v → G'.Reachable (.inl u) (.inl v) := by
      intro u v q
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy _ ih =>
        have hxy' : G'.Adj (.inl x) (.inl y) := by
          dsimp only [G', attachBlockers]
          rw [SimpleGraph.fromRel_adj]
          exact ⟨fun h => hxy.ne (Sum.inl.inj h), Or.inl hxy⟩
        exact hxy'.reachable.trans ih
    refine ⟨fun a b => ?_⟩
    have ha : ∃ u, G'.Reachable a (.inl u) := by
      cases a with
      | inl u => exact ⟨u, SimpleGraph.Reachable.refl _⟩
      | inr xc => exact ⟨xc.1, attachBlockers_reachable_host G K k xc.1 xc.2⟩
    have hb : ∃ v, G'.Reachable b (.inl v) := by
      cases b with
      | inl v => exact ⟨v, SimpleGraph.Reachable.refl _⟩
      | inr yc => exact ⟨yc.1, attachBlockers_reachable_host G K k yc.1 yc.2⟩
    obtain ⟨u, hru⟩ := ha
    obtain ⟨v, hrv⟩ := hb
    obtain ⟨q⟩ := hc.preconnected u v
    exact hru.trans ((hlift q).trans hrv.symm)

theorem attachBlockers_egirth {V : Type*} (G : SimpleGraph V) (K k : ℕ) :
    (attachBlockers G K k).egirth = G.egirth := by
  classical
  set G' := attachBlockers G K k
  apply le_antisymm
  · -- `G ⊑ G'` via `Sum.inl`
    have hsub : SimpleGraph.IsContained G G' :=
      ⟨⟨⟨Sum.inl, fun h => by
        dsimp only [G', attachBlockers]
        rw [SimpleGraph.fromRel_adj]
        exact ⟨fun heq => h.ne (Sum.inl.inj heq), Or.inl h⟩⟩, Sum.inl_injective⟩⟩
    exact SimpleGraph.IsContained.egirth_le hsub
  · -- Every cycle `c` in `G'` has all vertices in `Sum.inl`, hence gives a cycle of equal length in `G`
    rw [SimpleGraph.le_egirth]
    intro v c hc
    let dep : V ⊕ V × BlockerVert K k → ℕ := fun z => match z with
      | .inl _ => 0
      | .inr (_, b) => blockerHostDepth K k (some b)
    let par : V ⊕ V × BlockerVert K k → Option (V ⊕ V × BlockerVert K k) := fun z => match z with
      | .inl _ => none
      | .inr (x, b) => some ((blockerParent K k b).elim (.inl x) fun p => .inr (x, p))
    have hpar_dep : ∀ z p, par z = some p → dep p < dep z := by
      intro z p hp
      cases z with
      | inl _ => simp [par] at hp
      | inr xc =>
        simp only [par, Option.some.injEq] at hp; subst hp
        have hd := blockerParent_depth_succ K k xc.2
        cases hpc : blockerParent K k xc.2 <;> (rw [hpc] at hd; simp [dep, blockerHostDepth] at hd ⊢; omega)
    have hadj_par : ∀ a b, G'.Adj a b → (0 < dep a ∨ 0 < dep b) →
        par a = some b ∨ par b = some a := by
      intro a b hab hpos
      dsimp only [G', attachBlockers] at hab
      rw [SimpleGraph.fromRel_adj] at hab
      rcases hab.2 with h | h
      · cases a with
        | inl _ => cases b with | inl _ => simp [dep] at hpos | inr _ => exact False.elim h
        | inr xc => exact Or.inl (by simp [par, h])
      · cases b with
        | inl _ => cases a with | inl _ => simp [dep] at hpos | inr _ => exact False.elim h
        | inr xc => exact Or.inr (by simp [par, h])
    have hall0 : ∀ z ∈ c.support, dep z = 0 := by
      by_contra hnot
      push Not at hnot
      have hne : c.support.toFinset.Nonempty := by
        rcases hnot with ⟨z, hz, _⟩
        exact ⟨z, List.mem_toFinset.2 hz⟩
      obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image c.support.toFinset dep hne
      have hw_sup : w ∈ c.support := List.mem_toFinset.1 hw_mem
      have hw_pos : 0 < dep w := by
        rcases hnot with ⟨z, hz, hne0⟩
        have hle := hw_max z (List.mem_toFinset.2 hz)
        omega
      -- Rotate cycle to start at `w`: its first and last vertices' neighbors on `cr` are distinct!
      set cr := c.rotate w hw_sup
      have hcr_cyc : cr.IsCycle := (SimpleGraph.Walk.isCycle_rotate hw_sup).2 hc
      have hcr_len : 3 ≤ cr.length := hcr_cyc.three_le_length
      have hn1 : G'.Adj w (cr.getVert 1) := by
        have := SimpleGraph.Walk.adj_getVert_succ cr (by omega : 0 < cr.length)
        simpa using this
      have hn2 : G'.Adj w (cr.getVert (cr.length - 1)) := by
        have h := SimpleGraph.Walk.adj_getVert_succ cr (by omega : cr.length - 1 < cr.length)
        have hlen : cr.length - 1 + 1 = cr.length := by omega
        rw [hlen, SimpleGraph.Walk.getVert_length] at h
        exact h.symm
      have h1_mem : cr.getVert 1 ∈ c.support :=
        (SimpleGraph.Walk.mem_support_rotate_iff c w hw_sup).1 (SimpleGraph.Walk.getVert_mem_support cr 1)
      have h2_mem : cr.getVert (cr.length - 1) ∈ c.support :=
        (SimpleGraph.Walk.mem_support_rotate_iff c w hw_sup).1
          (SimpleGraph.Walk.getVert_mem_support cr (cr.length - 1))
      have hp1 : par w = some (cr.getVert 1) := by
        rcases hadj_par _ _ hn1 (Or.inl hw_pos) with hp | hp
        · exact hp
        · have := hpar_dep _ _ hp
          have := hw_max _ (List.mem_toFinset.2 h1_mem)
          omega
      have hp2 : par w = some (cr.getVert (cr.length - 1)) := by
        rcases hadj_par _ _ hn2 (Or.inl hw_pos) with hp | hp
        · exact hp
        · have := hpar_dep _ _ hp
          have := hw_max _ (List.mem_toFinset.2 h2_mem)
          omega
      have heq_v : cr.getVert 1 = cr.getVert (cr.length - 1) := Option.some.inj (hp1.symm.trans hp2)
      -- Contradicts `cr.support.tail.Nodup` since `1 ≠ cr.length - 1` (as `cr.length ≥ 3`)
      have hnd := hcr_cyc.support_nodup
      have htail_len : cr.support.tail.length = cr.length := by
        simp [SimpleGraph.Walk.length_support]
      have ht0 : cr.support.tail[0]'(by omega) = cr.getVert 1 := by
        rw [List.getElem_tail, ← SimpleGraph.Walk.getVert_eq_support_getElem cr (by omega)]
      have htl : cr.support.tail[cr.length - 2]'(by omega) = cr.getVert (cr.length - 1) := by
        rw [List.getElem_tail, ← SimpleGraph.Walk.getVert_eq_support_getElem cr (by omega)]
        congr 1; omega
      have hinj := (List.Nodup.getElem_inj_iff hnd).1 (ht0.trans (heq_v.trans htl.symm))
      omega
    -- Lift `c` into `G`
    have hinl_all : ∀ z ∈ c.support, ∃ u : V, z = .inl u := by
      intro z hz
      cases z with
      | inl u => exact ⟨u, rfl⟩
      | inr xc =>
        have h0 := hall0 (.inr xc) hz
        have hd := blockerParent_depth_succ K k xc.2
        simp [dep] at h0; omega
    obtain ⟨v0, rfl⟩ := hinl_all v (SimpleGraph.Walk.start_mem_support c)
    let proj : V ⊕ V × BlockerVert K k → V := fun z => match z with
      | .inl u => u
      | .inr (u, _) => u
    have hlift_walk : ∀ {a b : V ⊕ V × BlockerVert K k} (q : G'.Walk a b),
        (∀ z ∈ q.support, ∃ u : V, z = .inl u) →
        ∃ qG : G.Walk (proj a) (proj b), qG.length = q.length ∧
          qG.support = q.support.map proj ∧ qG.edges = q.edges.map (Sym2.map proj) := by
      intro a b q
      induction q with
      | nil =>
        intro _
        exact ⟨.nil, rfl, rfl, rfl⟩
      | @cons x y z hxy r ih =>
        intro hall
        obtain ⟨ux, rfl⟩ := hall x (List.mem_cons_self ..)
        obtain ⟨uy, rfl⟩ := hall y (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support r))
        have hGxy : G.Adj ux uy := by
          dsimp only [G', attachBlockers] at hxy
          rw [SimpleGraph.fromRel_adj] at hxy
          rcases hxy.2 with h1 | h2
          · exact h1
          · exact h2.symm
        obtain ⟨rG, hr_len, hr_sup, hr_edg⟩ := ih (fun w hw => hall w (List.mem_cons_of_mem _ hw))
        refine ⟨.cons hGxy rG, by simp [hr_len], by simp [hr_sup, proj], by simp [hr_edg, proj]⟩
    obtain ⟨cG, hcG_len, hcG_sup, hcG_edg⟩ := hlift_walk c hinl_all
    have hcG_cyc : cG.IsCycle :=
      { edges_nodup := by
          rw [hcG_edg]
          refine hc.edges_nodup.map_on ?_
          intro e₁ he₁ e₂ he₂ hmap
          cases e₁ using Sym2.ind with
          | _ a₁ b₁ =>
            cases e₂ using Sym2.ind with
            | _ a₂ b₂ =>
              have ha₁ : a₁ ∈ c.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges c he₁
              have hb₁ : b₁ ∈ c.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges c he₁
              have ha₂ : a₂ ∈ c.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges c he₂
              have hb₂ : b₂ ∈ c.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges c he₂
              obtain ⟨ua₁, rfl⟩ := hinl_all _ ha₁
              obtain ⟨ub₁, rfl⟩ := hinl_all _ hb₁
              obtain ⟨ua₂, rfl⟩ := hinl_all _ ha₂
              obtain ⟨ub₂, rfl⟩ := hinl_all _ hb₂
              simp only [Sym2.map_mk, proj] at hmap
              rcases Sym2.eq_iff.1 hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap
        ne_nil := by
          intro hnil
          rw [hnil] at hcG_len
          simp only [SimpleGraph.Walk.length_nil] at hcG_len
          have h3 := hc.three_le_length
          omega
        support_nodup := by
          rw [hcG_sup, ← List.map_tail]
          refine hc.support_nodup.map_on ?_
          intro z₁ hz₁ z₂ hz₂ hmap
          obtain ⟨u₁, rfl⟩ := hinl_all z₁ (List.mem_of_mem_tail hz₁)
          obtain ⟨u₂, rfl⟩ := hinl_all z₂ (List.mem_of_mem_tail hz₂)
          simp only [proj] at hmap
          rw [hmap] }
    rw [← hcG_len]
    exact hcG_cyc.egirth_le_length

/-! ## Maximum degree of `G' = G + B_{K,k}` -/

private theorem exhaustionTree_eq_root_of_parent_none :
    ∀ (m : ℕ) (u : ExhaustionTreeVert m),
      exhaustionTreeParent m u = none → u = exhaustionTreeRoot m
  | 0, (), _ => rfl
  | _ + 1, none, _ => rfl
  | _ + 1, some _, h => by simp [exhaustionTreeParent] at h

private theorem exhaustionTree_root_has_child :
    ∀ (m : ℕ), 1 ≤ m → ∀ (u : ExhaustionTreeVert m),
      exhaustionTreeParent m u = none →
      ∃ c : ExhaustionTreeVert m, exhaustionTreeParent m c = some u
  | 0, hm, _, _ => by omega
  | m + 1, _, none, _ =>
    ⟨some (⟨0, by omega⟩, exhaustionTreeRoot m), exhaustionTreeParent_child m ⟨0, by omega⟩⟩
  | _ + 1, _, some _, h => by simp [exhaustionTreeParent] at h

/-- Exact number of children of a vertex `u` in `ExhaustionTreeVert m`. -/
theorem exhaustionTree_children_card :
    ∀ (m : ℕ) (u : ExhaustionTreeVert m),
      letI := Classical.decPred fun v : ExhaustionTreeVert m => exhaustionTreeParent m v = some u
      (Finset.univ.filter fun v : ExhaustionTreeVert m => exhaustionTreeParent m v = some u).card ≤ m
  | 0, () => by
    classical
    simp [exhaustionTreeParent]
  | m + 1, none => by
    classical
    let f : Fin (m + 1) → ExhaustionTreeVert (m + 1) := fun j => some (j, exhaustionTreeRoot m)
    have hsub : (Finset.univ.filter fun v : ExhaustionTreeVert (m + 1) =>
        exhaustionTreeParent (m + 1) v = some none) ⊆ Finset.univ.image f := by
      intro v hv
      rcases Finset.mem_filter.1 hv with ⟨_, hpar⟩
      cases v with
      | none => simp [exhaustionTreeParent] at hpar
      | some ju =>
        rcases ju with ⟨j, u⟩
        simp only [exhaustionTreeParent] at hpar
        have hpu : exhaustionTreeParent m u = none := by
          cases hp : exhaustionTreeParent m u with
          | none => rfl
          | some _ => rw [hp] at hpar; cases hpar
        have hu_root := exhaustionTree_eq_root_of_parent_none m u hpu
        subst hu_root
        exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩
    calc _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin (m + 1))).card := Finset.card_image_le
      _ = m + 1 := Fintype.card_fin (m + 1)
  | m + 1, some (j, u) => by
    classical
    let lift : ExhaustionTreeVert m → ExhaustionTreeVert (m + 1) := fun v => some (j, v)
    have hsub : (Finset.univ.filter fun v : ExhaustionTreeVert (m + 1) =>
        exhaustionTreeParent (m + 1) v = some (some (j, u))) ⊆
        (Finset.univ.filter fun v : ExhaustionTreeVert m =>
          exhaustionTreeParent m v = some u).image lift := by
      intro v hv
      rcases Finset.mem_filter.1 hv with ⟨_, hpar⟩
      cases v with
      | none => simp [exhaustionTreeParent] at hpar
      | some kw =>
        rcases kw with ⟨k', w⟩
        simp only [exhaustionTreeParent] at hpar
        cases hpw : exhaustionTreeParent m w with
        | none => rw [hpw] at hpar; cases hpar
        | some p =>
          rw [hpw] at hpar
          simp only [Option.map_some] at hpar
          rcases Prod.mk.inj (Option.some.inj (Option.some.inj hpar)) with ⟨rfl, rfl⟩
          exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hpw⟩, rfl⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter fun v : ExhaustionTreeVert m =>
            exhaustionTreeParent m v = some u).card := Finset.card_image_le
      _ ≤ m := by convert exhaustionTree_children_card m u
      _ ≤ m + 1 := Nat.le_succ m

theorem attachBlockers_maxDeg {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (K k : ℕ) (hk : 1 ≤ k) (hK : k < K) :
    maxDeg (attachBlockers G K k) = max (maxDeg G + 1) (K + 1) := by
  classical
  set G' := attachBlockers G K k
  -- Helper: degree of host vertex `.inl x` equals `G.degree x + 1`
  have hdeg_host : ∀ x : V, G'.degree (.inl x) = G.degree x + 1 := by
    intro x
    let zt : V ⊕ V × BlockerVert K k := .inr (x, .inl ⟨K - k, by omega⟩)
    have hnf : G'.neighborFinset (.inl x) =
        insert zt ((G.neighborFinset x).image Sum.inl) := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hu
        dsimp only [G', attachBlockers] at hu
        rw [SimpleGraph.fromRel_adj] at hu
        rcases hu.2 with h1 | h2
        · cases u with
          | inl y => exact Or.inr ⟨y, h1, rfl⟩
          | inr _ => exact False.elim h1
        · cases u with
          | inl y => exact Or.inr ⟨y, h2.symm, rfl⟩
          | inr yc =>
            rcases yc with ⟨y, c⟩
            dsimp only at h2
            cases hp : blockerParent K k c with
            | none =>
              rw [hp] at h2
              simp only [Option.elim_none, Sum.inl.injEq] at h2
              have hc : c = .inl ⟨K - k, by omega⟩ := by
                cases hc0 : c with
                | inl i =>
                  rw [hc0] at hp; simp only [blockerParent] at hp
                  split_ifs at hp with hi
                  exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
                | inr c' => rw [hc0] at hp; cases c' <;> simp [blockerParent] at hp
              exact Or.inl (by subst h2; subst hc; rfl)
            | some _ => rw [hp] at h2; cases h2
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · dsimp only [G', attachBlockers]
          rw [SimpleGraph.fromRel_adj]
          refine ⟨(by intro h; dsimp only [zt] at h; cases h), Or.inr ?_⟩
          simp [zt, blockerParent]
        · dsimp only [G', attachBlockers]
          rw [SimpleGraph.fromRel_adj]
          exact ⟨fun h => hy.ne (Sum.inl.inj h), Or.inl hy⟩
    have hnotmem : zt ∉ (G.neighborFinset x).image Sum.inl := by
      simp [zt]
    rw [SimpleGraph.degree, hnf, Finset.card_insert_of_notMem hnotmem,
      Finset.card_image_of_injective _ Sum.inl_injective, ← SimpleGraph.degree]
  -- Helper: degree of `z_0 = .inr (x, .inl ⟨0, _⟩)` equals `K + 1`
  have hdeg_z0 : ∀ x : V, G'.degree (.inr (x, .inl ⟨0, by omega⟩)) = K + 1 := by
    intro x
    let z0 : BlockerVert K k := .inl ⟨0, by omega⟩
    let s0 : Fin (K - k) := ⟨0, by omega⟩
    let par0 : V ⊕ V × BlockerVert K k := .inr (x, .inl ⟨1, by omega⟩)
    let leaf0 : V ⊕ V × BlockerVert K k := .inr (x, .inr (.inl s0))
    let troot : Fin (K - 1) → V ⊕ V × BlockerVert K k :=
      fun j => .inr (x, .inr (.inr ⟨s0, j, exhaustionTreeRoot (K - 0)⟩))
    have hnf : G'.neighborFinset (.inr (x, z0)) =
        insert par0 (insert leaf0 (Finset.univ.image troot)) := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · intro hu
        dsimp only [G', attachBlockers] at hu
        rw [SimpleGraph.fromRel_adj] at hu
        rcases hu.2 with h1 | h2
        · subst h1
          left
          simp [z0, par0, blockerParent, show (0 : ℕ) + 1 < K - k + 1 by omega]
        · cases u with
          | inl _ => exact False.elim h2
          | inr yc =>
            rcases yc with ⟨y, c⟩
            dsimp only at h2
            cases hp : blockerParent K k c with
            | none => rw [hp] at h2; cases h2
            | some p =>
              rw [hp] at h2
              simp only [Option.elim_some, Sum.inr.injEq, Prod.mk.injEq] at h2
              rcases h2 with ⟨rfl, rfl⟩
              cases hc : c with
              | inl i =>
                rw [hc] at hp; simp only [blockerParent] at hp
                split_ifs at hp with hi
                have := Fin.ext_iff.1 (Sum.inl.inj (Option.some.inj hp))
                simp at this
              | inr c' =>
                cases c' with
                | inl s' =>
                  rw [hc] at hp
                  dsimp only [z0] at hp
                  simp only [blockerParent, Option.some.injEq, Sum.inl.injEq] at hp
                  have hs' : s' = s0 := Fin.ext (by have := Fin.ext_iff.1 hp; simpa [s0] using this)
                  subst hs'
                  exact Or.inr (Or.inl rfl)
                | inr triple =>
                  rcases triple with ⟨s', j', u'⟩
                  rw [hc] at hp; simp only [blockerParent] at hp
                  cases hpu : exhaustionTreeParent (K - s'.1) u' with
                  | none =>
                    rw [hpu] at hp
                    dsimp only [z0] at hp
                    simp only [Option.elim_none, Option.some.injEq, Sum.inl.injEq] at hp
                    have hs' : s' = s0 := Fin.ext (by
                      have := Fin.ext_iff.1 hp; simpa [s0] using this)
                    subst hs'
                    have hu_root := exhaustionTree_eq_root_of_parent_none (K - s0.1) u' hpu
                    subst hu_root
                    exact Or.inr (Or.inr ⟨j', rfl⟩)
                  | some _ => rw [hpu] at hp; simp at hp
      · rintro (rfl | rfl | ⟨j, rfl⟩)
        · dsimp only [G', attachBlockers]
          rw [SimpleGraph.fromRel_adj]
          refine ⟨(by intro h; have := Fin.ext_iff.1 (Sum.inl.inj (Prod.mk.inj (Sum.inr.inj h)).2); simp at this), Or.inl ?_⟩
          simp [z0, par0, blockerParent, show (0 : ℕ) + 1 < K - k + 1 by omega]
        · dsimp only [G', attachBlockers]
          rw [SimpleGraph.fromRel_adj]
          refine ⟨(by intro h; dsimp only [z0, leaf0] at h; cases (Prod.mk.inj (Sum.inr.inj h)).2), Or.inr ?_⟩
          simp [z0, leaf0, s0, blockerParent]
        · dsimp only [G', attachBlockers]
          rw [SimpleGraph.fromRel_adj]
          refine ⟨(by intro h; dsimp only [z0, troot] at h; cases (Prod.mk.inj (Sum.inr.inj h)).2), Or.inr ?_⟩
          simp [z0, troot, s0, blockerParent, exhaustionTreeParent_root]
    have htroot_inj : Function.Injective troot := by
      intro j₁ j₂ h
      have h1 := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj (Prod.mk.inj (Sum.inr.inj h)).2))).2
      exact (Prod.mk.inj h1).1
    have hnot1 : par0 ∉ insert leaf0 (Finset.univ.image troot) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or]
      refine ⟨(by intro h; cases (Prod.mk.inj (Sum.inr.inj h)).2), ?_⟩
      rintro ⟨j, h⟩; cases (Prod.mk.inj (Sum.inr.inj h)).2
    have hnot2 : leaf0 ∉ Finset.univ.image troot := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨j, h⟩; cases Sum.inr.inj (Prod.mk.inj (Sum.inr.inj h)).2
    rw [SimpleGraph.degree, hnf, Finset.card_insert_of_notMem hnot1,
      Finset.card_insert_of_notMem hnot2, Finset.card_image_of_injective _ htroot_inj,
      Finset.card_univ, Fintype.card_fin]
    omega
  -- Helper: every blocker vertex has degree `≤ K + 1`
  have hdeg_blk_le : ∀ (x : V) (c : BlockerVert K k), G'.degree (.inr (x, c)) ≤ K + 1 := by
    intro x c
    let par : V ⊕ V × BlockerVert K k := (blockerParent K k c).elim (.inl x) fun p => .inr (x, p)
    let ch : Finset (BlockerVert K k) :=
      Finset.univ.filter fun d => blockerParent K k d = some c
    let nb : Finset (V ⊕ V × BlockerVert K k) := Finset.univ.filter (G'.Adj (.inr (x, c)))
    let chImg : Finset (V ⊕ V × BlockerVert K k) := ch.image fun d => .inr (x, d)
    let rhs : Finset (V ⊕ V × BlockerVert K k) := insert par chImg
    have hnf_sub : nb ⊆ rhs := by
      intro u hu
      have hu' : G'.Adj (.inr (x, c)) u := (Finset.mem_filter.1 hu).2
      dsimp only [G', attachBlockers] at hu'
      rw [SimpleGraph.fromRel_adj] at hu'
      dsimp only [rhs, chImg]
      rw [Finset.mem_insert, Finset.mem_image]
      rcases hu'.2 with h1 | h2
      · exact Or.inl h1
      · cases u with
        | inl _ => exact False.elim h2
        | inr yd =>
          rcases yd with ⟨y, d⟩
          dsimp only at h2
          cases hp : blockerParent K k d with
          | none => rw [hp] at h2; cases h2
          | some p =>
            rw [hp] at h2
            simp only [Option.elim_some, Sum.inr.injEq, Prod.mk.injEq] at h2
            rcases h2 with ⟨rfl, rfl⟩
            exact Or.inr ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩, rfl⟩
    have hch_le : ch.card ≤ K := by
      cases c with
      | inl i =>
        by_cases hi : i.1 = K - k
        · -- `z_t`: only child is `z_{t-1}` (`≤ 1 ≤ K`)
          have hsub : ch ⊆ {.inl ⟨K - k - 1, by omega⟩} := by
            intro d hd
            have hpd := (Finset.mem_filter.1 hd).2
            rw [Finset.mem_singleton]
            cases d with
            | inl i' =>
              simp only [blockerParent] at hpd
              split_ifs at hpd with hi'
              have hv := Fin.ext_iff.1 (Sum.inl.inj (Option.some.inj hpd))
              dsimp only at hv
              exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
            | inr c' =>
              cases c' with
              | inl s' =>
                simp only [blockerParent, Option.some.injEq, Sum.inl.injEq] at hpd
                have := Fin.ext_iff.1 hpd; simp at this; omega
              | inr tr =>
                rcases tr with ⟨s', j', u'⟩
                simp only [blockerParent] at hpd
                cases hpu : exhaustionTreeParent (K - s'.1) u' with
                | none =>
                  rw [hpu] at hpd
                  simp only [Option.elim_none, Option.some.injEq, Sum.inl.injEq] at hpd
                  have := Fin.ext_iff.1 hpd; simp at this; omega
                | some _ => rw [hpu] at hpd; simp at hpd
          exact le_trans (Finset.card_le_card hsub) (by simp; omega)
        · -- `z_s` (`s = i.1 < K - k`): children are `y_s`, `T`-roots (`K - (s+1)`), and possibly `z_{s-1}`
          let s : Fin (K - k) := ⟨i.1, by omega⟩
          let troots : Finset (BlockerVert K k) :=
            Finset.univ.image fun j : Fin (K - (s.1 + 1)) =>
              .inr (.inr ⟨s, j, exhaustionTreeRoot (K - s.1)⟩)
          let prev : Finset (BlockerVert K k) :=
            if h0 : 0 < i.1 then {.inl ⟨i.1 - 1, by omega⟩} else ∅
          have hsub : ch ⊆ insert (.inr (.inl s)) (prev ∪ troots) := by
            intro d hd
            have hpd := (Finset.mem_filter.1 hd).2
            rw [Finset.mem_insert, Finset.mem_union]
            cases d with
            | inl i' =>
              right; left
              simp only [blockerParent] at hpd
              split_ifs at hpd with hi'
              have hv := Fin.ext_iff.1 (Sum.inl.inj (Option.some.inj hpd))
              dsimp only at hv
              have h0 : 0 < i.1 := by omega
              simp only [prev, h0, ↓reduceDIte, Finset.mem_singleton]
              exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
            | inr c' =>
              cases c' with
              | inl s' =>
                left
                simp only [blockerParent, Option.some.injEq, Sum.inl.injEq] at hpd
                have hs' : s' = s := Fin.ext (by have := Fin.ext_iff.1 hpd; simpa [s] using this)
                rw [hs']
              | inr tr =>
                right; right
                rcases tr with ⟨s', j', u'⟩
                simp only [blockerParent] at hpd
                cases hpu : exhaustionTreeParent (K - s'.1) u' with
                | none =>
                  rw [hpu] at hpd
                  simp only [Option.elim_none, Option.some.injEq, Sum.inl.injEq] at hpd
                  have hs' : s' = s := Fin.ext (by have := Fin.ext_iff.1 hpd; simpa [s] using this)
                  subst hs'
                  have hu_root := exhaustionTree_eq_root_of_parent_none (K - s.1) u' hpu
                  subst hu_root
                  exact Finset.mem_image.2 ⟨j', Finset.mem_univ j', rfl⟩
                | some _ => rw [hpu] at hpd; simp at hpd
          have hcard1 : ch.card ≤ 1 + prev.card + troots.card := by
            calc ch.card ≤ (insert (.inr (.inl s)) (prev ∪ troots)).card := Finset.card_le_card hsub
              _ ≤ 1 + (prev ∪ troots).card := by
                have := Finset.card_insert_le (.inr (.inl s)) (prev ∪ troots); omega
              _ ≤ 1 + (prev.card + troots.card) := by
                have := Finset.card_union_le prev troots; omega
              _ = 1 + prev.card + troots.card := by omega
          have ht_le : troots.card ≤ K - (s.1 + 1) :=
            le_trans Finset.card_image_le (by simp)
          have hprev_le : prev.card ≤ if 0 < i.1 then 1 else 0 := by
            dsimp only [prev]; split_ifs <;> simp
          dsimp only [s] at ht_le
          split_ifs at hprev_le <;> omega
      | inr c' =>
        cases c' with
        | inl s =>
          -- Leaf `y_s` has 0 children
          have hemp : ch = ∅ := by
            ext d; simp only [ch, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro hpd
            cases d with
            | inl _ => simp only [blockerParent] at hpd; split_ifs at hpd; cases hpd
            | inr c'' =>
              cases c'' with
              | inl _ => simp [blockerParent] at hpd
              | inr tr =>
                rcases tr with ⟨s', j', u'⟩; simp only [blockerParent] at hpd
                cases hpu : exhaustionTreeParent (K - s'.1) u' <;> simp [hpu] at hpd
          simp [hemp]
        | inr triple =>
          rcases triple with ⟨s, j, u⟩
          -- Children of `u` inside `T_{K - s.1}`: at most `K - s.1 ≤ K`
          let lift : ExhaustionTreeVert (K - s.1) → BlockerVert K k :=
            fun v => .inr (.inr ⟨s, j, v⟩)
          have hsub : ch ⊆ (Finset.univ.filter fun v : ExhaustionTreeVert (K - s.1) =>
              exhaustionTreeParent (K - s.1) v = some u).image lift := by
            intro d hd
            have hpd := (Finset.mem_filter.1 hd).2
            cases d with
            | inl _ => simp only [blockerParent] at hpd; split_ifs at hpd; cases hpd
            | inr c'' =>
              cases c'' with
              | inl _ => simp [blockerParent] at hpd
              | inr tr =>
                rcases tr with ⟨s', j', v⟩
                simp only [blockerParent] at hpd
                cases hpv : exhaustionTreeParent (K - s'.1) v with
                | none => rw [hpv] at hpd; simp at hpd
                | some p =>
                  rw [hpv] at hpd
                  simp only [Option.elim_some, Option.some.injEq, Sum.inr.injEq] at hpd
                  have hs' : s' = s := (Sigma.mk.inj hpd).1
                  subst hs'
                  have hpj := Prod.mk.inj (eq_of_heq (Sigma.mk.inj hpd).2)
                  rcases hpj with ⟨rfl, rfl⟩
                  exact Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hpv⟩, rfl⟩
          calc ch.card ≤ _ := Finset.card_le_card hsub
            _ ≤ (Finset.univ.filter fun v : ExhaustionTreeVert (K - s.1) =>
                  exhaustionTreeParent (K - s.1) v = some u).card := Finset.card_image_le
            _ ≤ K - s.1 := by convert exhaustionTree_children_card (K - s.1) u
            _ ≤ K := Nat.sub_le K s.1
    have hnf_eq : G'.neighborFinset (.inr (x, c)) = nb := by
      ext w; simp [nb, SimpleGraph.mem_neighborFinset]
    rw [SimpleGraph.degree, hnf_eq]
    calc nb.card
        ≤ rhs.card := Finset.card_le_card hnf_sub
      _ ≤ chImg.card + 1 := Finset.card_insert_le par chImg
      _ ≤ ch.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ K + 1 := Nat.add_le_add_right hch_le 1
  have hmd_eq : G'.maxDegree = max (G.maxDegree + 1) (K + 1) := by
    apply le_antisymm
    · apply SimpleGraph.maxDegree_le_of_forall_degree_le
      intro v
      cases v with
      | inl x =>
        rw [hdeg_host x]
        exact le_trans (Nat.add_le_add_right (SimpleGraph.degree_le_maxDegree G x) 1) (le_max_left _ _)
      | inr xc =>
        exact le_trans (hdeg_blk_le xc.1 xc.2) (le_max_right _ _)
    · apply max_le
      · obtain ⟨v0, hv0⟩ := SimpleGraph.exists_maximal_degree_vertex G
        rw [hv0, ← hdeg_host v0]
        exact SimpleGraph.degree_le_maxDegree G' (.inl v0)
      · let x0 : V := Classical.arbitrary V
        rw [← hdeg_z0 x0]
        exact SimpleGraph.degree_le_maxDegree G' (.inr (x0, .inl ⟨0, by omega⟩))
  unfold maxDeg
  convert hmd_eq using 1

/-! ## Strong twin-freeness of `G' = G + B_{K,k}` -/

/-- No vertex of `ExhaustionTreeVert m` has two distinct leaf children. -/
theorem exhaustionTree_no_two_leaf_children :
    ∀ (m : ℕ) (v₁ v₂ u : ExhaustionTreeVert m),
      exhaustionTreeParent m v₁ = some u →
      exhaustionTreeParent m v₂ = some u →
      (∀ w, exhaustionTreeParent m w ≠ some v₁) →
      (∀ w, exhaustionTreeParent m w ≠ some v₂) →
      v₁ = v₂
  | 0, (), (), _, h1, _, _, _ => rfl
  | m + 1, none, _, _, h1, _, _, _ => by simp [exhaustionTreeParent] at h1
  | m + 1, _, none, _, _, h2, _, _ => by simp [exhaustionTreeParent] at h2
  | m + 1, some (j₁, u₁), some (j₂, u₂), u, h1, h2, hleaf1, hleaf2 => by
    simp only [exhaustionTreeParent] at h1 h2
    cases hp1 : exhaustionTreeParent m u₁ with
    | none =>
      rw [hp1] at h1; simp only [Option.map_none] at h1
      have hu_eq : none = u := Option.some.inj h1; subst hu_eq
      cases hp2 : exhaustionTreeParent m u₂ with
      | none =>
        cases m with
        | zero =>
          have hj : j₁ = j₂ := Fin.ext (by have := j₁.isLt; have := j₂.isLt; omega)
          have hu : u₁ = u₂ := by
            change Unit at u₁ u₂
            exact Subsingleton.elim u₁ u₂
          rw [hj, hu]
        | succ m' =>
          exfalso
          have hu1 : u₁ = none := exhaustionTree_eq_root_of_parent_none (m' + 1) u₁ hp1
          subst hu1
          let ch : ExhaustionTreeVert (m' + 2) :=
            some (j₁, some (⟨0, by omega⟩, exhaustionTreeRoot m'))
          apply hleaf1 ch
          simp [ch, exhaustionTreeParent, exhaustionTreeParent_root]
          rfl
      | some _ => rw [hp2] at h2; cases h2
    | some q1 =>
      rw [hp1] at h1; simp only [Option.map_some] at h1
      have hu_eq : some (j₁, q1) = u := Option.some.inj h1; subst hu_eq
      cases hp2 : exhaustionTreeParent m u₂ with
      | none => rw [hp2] at h2; cases h2
      | some q2 =>
        rw [hp2] at h2; simp only [Option.map_some] at h2
        obtain ⟨hj, hq⟩ := Prod.mk.inj (Option.some.inj (Option.some.inj h2))
        subst hj; subst hq
        have h1' : ∀ w, exhaustionTreeParent m w ≠ some u₁ := fun w hw =>
          hleaf1 (some (j₂, w)) (by simp [exhaustionTreeParent, hw])
        have h2' : ∀ w, exhaustionTreeParent m w ≠ some u₂ := fun w hw =>
          hleaf2 (some (j₂, w)) (by simp [exhaustionTreeParent, hw])
        have heq := exhaustionTree_no_two_leaf_children m u₁ u₂ q2 hp1 hp2 h1' h2'
        rw [heq]

theorem attachBlockers_twinFree {V : Type*} (G : SimpleGraph V) (K k : ℕ)
    (hk : 1 ≤ k) (hK : k < K) :
    TwinFree (attachBlockers G K k) := by
  set G' := attachBlockers G K k
  let zt : V → V ⊕ V × BlockerVert K k := fun x => .inr (x, .inl ⟨K - k, by omega⟩)
  have hzt_adj : ∀ x : V, G'.Adj (.inl x) (zt x) := by
    intro x
    dsimp only [G', attachBlockers]
    rw [SimpleGraph.fromRel_adj]
    refine ⟨(by intro h; cases h), Or.inr ?_⟩
    simp [zt, blockerParent]
  have hblk_par_adj : ∀ (x : V) (c : BlockerVert K k),
      G'.Adj (.inr (x, c)) ((blockerParent K k c).elim (.inl x) fun p => .inr (x, p)) := by
    intro x c
    dsimp only [G', attachBlockers]
    rw [SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl rfl⟩
    cases hp : blockerParent K k c with
    | none => simp
    | some p =>
      simp only [Option.elim_some, ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and]
      intro h; subst h; exact blockerParent_ne_self K k c hp
  intro a b hN
  have hiff : ∀ z, G'.Adj a z ↔ G'.Adj b z := fun z => Set.ext_iff.1 hN z
  cases a with
  | inl x =>
    cases b with
    | inl y =>
      have h := (hiff (zt x)).1 (hzt_adj x)
      dsimp only [G', attachBlockers] at h
      rw [SimpleGraph.fromRel_adj] at h
      rcases h.2 with h1 | h2
      · exact False.elim h1
      · simp only [zt, blockerParent, lt_self_iff_false, ↓reduceDIte,
          Option.elim_none, Sum.inl.injEq] at h2
        rw [h2]
    | inr yc =>
      rcases yc with ⟨y, c⟩
      exfalso
      have h := (hiff (zt x)).1 (hzt_adj x)
      dsimp only [G', attachBlockers] at h
      rw [SimpleGraph.fromRel_adj] at h
      have hpar_zt : blockerParent K k (.inl ⟨K - k, by omega⟩) = none := by
        simp [blockerParent]
      rcases h.2 with h1 | h2
      · dsimp only at h1
        cases hp : blockerParent K k c with
        | none => rw [hp] at h1; cases h1
        | some p =>
          rw [hp] at h1
          simp only [zt, Option.elim_some, Sum.inr.injEq, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩
          have hc_eq : c = .inl ⟨K - k - 1, by omega⟩ := by
            cases hc0 : c with
            | inl i =>
              rw [hc0] at hp; simp only [blockerParent] at hp
              split_ifs at hp with hi
              have hv := Fin.ext_iff.1 (Sum.inl.inj (Option.some.inj hp))
              dsimp only at hv
              exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
            | inr c' =>
              rw [hc0] at hp
              cases c' with
              | inl s' =>
                simp only [blockerParent, Option.some.injEq, Sum.inl.injEq] at hp
                have := Fin.ext_iff.1 hp; simp at this; omega
              | inr tr =>
                rcases tr with ⟨s', j', u'⟩; simp only [blockerParent] at hp
                cases hpu : exhaustionTreeParent (K - s'.1) u' with
                | none =>
                  rw [hpu] at hp; simp only [Option.elim_none, Option.some.injEq, Sum.inl.injEq] at hp
                  have := Fin.ext_iff.1 hp; simp at this; omega
                | some _ => rw [hpu] at hp; simp at hp
          let sLast : Fin (K - k) := ⟨K - k - 1, by omega⟩
          let yLast : V ⊕ V × BlockerVert K k := .inr (x, .inr (.inl sLast))
          have hadj_y : G'.Adj (.inr (x, c)) yLast := by
            dsimp only [G', attachBlockers]
            rw [SimpleGraph.fromRel_adj]
            refine ⟨(by intro heq; rw [hc_eq] at heq; dsimp only [yLast] at heq; cases (Prod.mk.inj (Sum.inr.inj heq)).2), Or.inr ?_⟩
            simp [yLast, blockerParent, hc_eq, sLast]
          have hbad := (hiff yLast).2 hadj_y
          dsimp only [G', attachBlockers] at hbad
          rw [SimpleGraph.fromRel_adj] at hbad
          rcases hbad.2 with h1' | h2'
          · exact False.elim h1'
          · simp [yLast, blockerParent] at h2'
      · simp only [zt, hpar_zt, Option.elim_none] at h2; cases h2
  | inr xc =>
    cases b with
    | inl y =>
      rcases xc with ⟨x, c⟩
      exfalso
      have h := (hiff (zt y)).2 (hzt_adj y)
      dsimp only [G', attachBlockers] at h
      rw [SimpleGraph.fromRel_adj] at h
      have hpar_zt : blockerParent K k (.inl ⟨K - k, by omega⟩) = none := by
        simp [blockerParent]
      rcases h.2 with h1 | h2
      · dsimp only at h1
        cases hp : blockerParent K k c with
        | none => rw [hp] at h1; cases h1
        | some p =>
          rw [hp] at h1
          simp only [zt, Option.elim_some, Sum.inr.injEq, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩
          have hc_eq : c = .inl ⟨K - k - 1, by omega⟩ := by
            cases hc0 : c with
            | inl i =>
              rw [hc0] at hp; simp only [blockerParent] at hp
              split_ifs at hp with hi
              have hv := Fin.ext_iff.1 (Sum.inl.inj (Option.some.inj hp))
              dsimp only at hv
              exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
            | inr c' =>
              rw [hc0] at hp
              cases c' with
              | inl s' =>
                simp only [blockerParent, Option.some.injEq, Sum.inl.injEq] at hp
                have := Fin.ext_iff.1 hp; simp at this; omega
              | inr tr =>
                rcases tr with ⟨s', j', u'⟩; simp only [blockerParent] at hp
                cases hpu : exhaustionTreeParent (K - s'.1) u' with
                | none =>
                  rw [hpu] at hp; simp only [Option.elim_none, Option.some.injEq, Sum.inl.injEq] at hp
                  have := Fin.ext_iff.1 hp; simp at this; omega
                | some _ => rw [hpu] at hp; simp at hp
          let sLast : Fin (K - k) := ⟨K - k - 1, by omega⟩
          let yLast : V ⊕ V × BlockerVert K k := .inr (y, .inr (.inl sLast))
          have hadj_y : G'.Adj (.inr (y, c)) yLast := by
            dsimp only [G', attachBlockers]
            rw [SimpleGraph.fromRel_adj]
            refine ⟨(by intro heq; rw [hc_eq] at heq; dsimp only [yLast] at heq; cases (Prod.mk.inj (Sum.inr.inj heq)).2), Or.inr ?_⟩
            simp [yLast, blockerParent, hc_eq, sLast]
          have hbad := (hiff yLast).1 hadj_y
          dsimp only [G', attachBlockers] at hbad
          rw [SimpleGraph.fromRel_adj] at hbad
          rcases hbad.2 with h1' | h2'
          · exact False.elim h1'
          · simp [yLast, blockerParent] at h2'
      · simp only [zt, hpar_zt, Option.elim_none] at h2; cases h2
    | inr yd =>
      rcases xc with ⟨x, c₁⟩
      rcases yd with ⟨y, c₂⟩
      have hxy : x = y := by
        let p₁ : V ⊕ V × BlockerVert K k := (blockerParent K k c₁).elim (.inl x) fun p => .inr (x, p)
        have hp₁_b : G'.Adj (.inr (y, c₂)) p₁ := (hiff p₁).1 (hblk_par_adj x c₁)
        dsimp only [G', attachBlockers] at hp₁_b
        rw [SimpleGraph.fromRel_adj] at hp₁_b
        rcases hp₁_b.2 with h1 | h2
        · cases hp1 : blockerParent K k c₁ <;> cases hp2 : blockerParent K k c₂ <;>
            simp [p₁, hp1, hp2] at h1
          · exact h1
          · exact h1.1
        · cases hp1 : blockerParent K k c₁ with
          | none => simp [p₁, hp1] at h2
          | some p =>
            simp only [p₁, hp1, Option.elim_some] at h2
            cases hpp : blockerParent K k p with
            | none => rw [hpp] at h2; cases h2
            | some q =>
              rw [hpp] at h2
              simp only [Option.elim_some, Sum.inr.injEq, Prod.mk.injEq] at h2
              exact h2.1.symm
      subst hxy
      congr 1; congr 1
      have hpar_eq : blockerParent K k c₁ = blockerParent K k c₂ := by
        let p₁ : V ⊕ V × BlockerVert K k := (blockerParent K k c₁).elim (.inl x) fun p => .inr (x, p)
        let p₂ : V ⊕ V × BlockerVert K k := (blockerParent K k c₂).elim (.inl x) fun p => .inr (x, p)
        have h12 : G'.Adj (.inr (x, c₂)) p₁ := (hiff p₁).1 (hblk_par_adj x c₁)
        have h21 : G'.Adj (.inr (x, c₁)) p₂ := (hiff p₂).2 (hblk_par_adj x c₂)
        have hd1 := blockerParent_depth_succ K k c₁
        have hd2 := blockerParent_depth_succ K k c₂
        have hstep : ∀ (a b : BlockerVert K k),
            G'.Adj (.inr (x, b)) ((blockerParent K k a).elim (.inl x) fun p => .inr (x, p)) →
            blockerParent K k a = blockerParent K k b ∨
            blockerHostDepth K k (some b) + 2 = blockerHostDepth K k (some a) := by
          intro a b hab
          dsimp only [G', attachBlockers] at hab
          rw [SimpleGraph.fromRel_adj] at hab
          rcases hab.2 with h1 | h2
          · left
            cases hpa : blockerParent K k a <;> cases hpb : blockerParent K k b <;>
              simp [hpa, hpb] at h1 ⊢
            exact h1
          · right
            cases hpa : blockerParent K k a with
            | none => rw [hpa] at h2; exact False.elim h2
            | some pa =>
              rw [hpa] at h2; simp only [Option.elim_some] at h2
              cases hpp : blockerParent K k pa with
              | none => rw [hpp] at h2; cases h2
              | some q =>
                rw [hpp] at h2
                simp only [Option.elim_some, Sum.inr.injEq, Prod.mk.injEq] at h2
                have hda := blockerParent_depth_succ K k a
                have hdpa := blockerParent_depth_succ K k pa
                rw [hpa] at hda; rw [hpp, ← h2.2] at hdpa
                omega
        rcases hstep c₁ c₂ h12 with h | h
        · exact h
        · rcases hstep c₂ c₁ h21 with h' | h'
          · exact h'.symm
          · omega
      have hleaf : ∀ c a b : BlockerVert K k,
          (∀ z, G'.Adj (.inr (x, a)) z ↔ G'.Adj (.inr (x, b)) z) →
          blockerParent K k a = blockerParent K k b →
          blockerParent K k c = some a → a = b := by
        intro c a b hi hpeq hpc
        have hadj_a : G'.Adj (.inr (x, a)) (.inr (x, c)) := by
          have := hblk_par_adj x c
          rw [hpc] at this; exact this.symm
        have hadj_b := (hi (.inr (x, c))).1 hadj_a
        dsimp only [G', attachBlockers] at hadj_b
        rw [SimpleGraph.fromRel_adj] at hadj_b
        rcases hadj_b.2 with h1 | h2
        · dsimp only at h1
          cases hpb : blockerParent K k b with
          | none => rw [hpb] at h1; cases h1
          | some pb =>
            rw [hpb] at h1
            simp only [Option.elim_some, Sum.inr.injEq, Prod.mk.injEq] at h1
            rw [h1.2] at hpc
            exact absurd hpc (blockerParent_ne_symm K k a pb (by rw [hpeq, hpb]))
        · dsimp only at h2
          rw [hpc] at h2
          simp only [Option.elim_some, Sum.inr.injEq, Prod.mk.injEq] at h2
          exact h2.2.symm
      by_cases hch1 : ∃ d, blockerParent K k d = some c₁
      · obtain ⟨d, hd⟩ := hch1
        exact hleaf d c₁ c₂ hiff hpar_eq hd
      by_cases hch2 : ∃ d, blockerParent K k d = some c₂
      · obtain ⟨d, hd⟩ := hch2
        exact (hleaf d c₂ c₁ (fun z => (hiff z).symm) hpar_eq.symm hd).symm
      push Not at hch1 hch2
      have hnot_inl : ∀ (i : Fin (K - k + 1)), ¬(∀ d, blockerParent K k d ≠ some (.inl i)) := by
        intro i hno
        by_cases hi : i.1 < K - k
        · exact hno (.inr (.inl ⟨i.1, hi⟩)) (by simp [blockerParent])
        · exact hno (.inl ⟨K - k - 1, by omega⟩) (by
            simp only [blockerParent, show K - k - 1 + 1 < K - k + 1 by omega, ↓reduceDIte]
            congr 2; exact Fin.ext (by simp; omega))
      have hnot_Troot : ∀ (s : Fin (K - k)) (j : Fin (K - (s.1 + 1))) (u : ExhaustionTreeVert (K - s.1)),
          exhaustionTreeParent (K - s.1) u = none →
          ¬(∀ d, blockerParent K k d ≠ some (.inr (.inr ⟨s, j, u⟩))) := by
        intro s j u hpu hno
        obtain ⟨u_ch, hch_par⟩ := exhaustionTree_root_has_child (K - s.1) (by have := s.isLt; omega) u hpu
        exact hno (.inr (.inr ⟨s, j, u_ch⟩)) (by simp [blockerParent, hch_par])
      -- Now match `c₁, c₂`: neither can be `inl` or a T-root!
      cases c₁ with
      | inl i => exact absurd hch1 (hnot_inl i)
      | inr c₁' =>
        cases c₂ with
        | inl i => exact absurd hch2 (hnot_inl i)
        | inr c₂' =>
          cases c₁' with
          | inl s₁ =>
            cases c₂' with
            | inl s₂ =>
              simp only [blockerParent, Option.some.injEq, Sum.inl.injEq] at hpar_eq
              have hs : s₁ = s₂ := Fin.ext (by have := Fin.ext_iff.1 hpar_eq; simpa using this)
              rw [hs]
            | inr tr₂ =>
              rcases tr₂ with ⟨s₂, j₂, u₂⟩
              cases hpu₂ : exhaustionTreeParent (K - s₂.1) u₂ with
              | none => exact absurd hch2 (hnot_Troot s₂ j₂ u₂ hpu₂)
              | some _ => simp [blockerParent, hpu₂] at hpar_eq
          | inr tr₁ =>
            rcases tr₁ with ⟨s₁, j₁, u₁⟩
            cases hpu₁ : exhaustionTreeParent (K - s₁.1) u₁ with
            | none => exact absurd hch1 (hnot_Troot s₁ j₁ u₁ hpu₁)
            | some q₁ =>
              cases c₂' with
              | inl s₂ => simp [blockerParent, hpu₁] at hpar_eq
              | inr tr₂ =>
                rcases tr₂ with ⟨s₂, j₂, u₂⟩
                cases hpu₂ : exhaustionTreeParent (K - s₂.1) u₂ with
                | none => exact absurd hch2 (hnot_Troot s₂ j₂ u₂ hpu₂)
                | some q₂ =>
                  simp only [blockerParent, hpu₁, hpu₂, Option.elim_some, Option.some.injEq,
                    Sum.inr.injEq] at hpar_eq
                  have hs : s₁ = s₂ := (Sigma.mk.inj hpar_eq).1
                  subst hs
                  have hjp := Prod.mk.inj (eq_of_heq (Sigma.mk.inj hpar_eq).2)
                  rcases hjp with ⟨rfl, rfl⟩
                  have hl1 : ∀ w, exhaustionTreeParent (K - s₁.1) w ≠ some u₁ := fun w hw =>
                    hch1 (.inr (.inr ⟨s₁, j₁, w⟩)) (by simp [blockerParent, hw])
                  have hl2 : ∀ w, exhaustionTreeParent (K - s₁.1) w ≠ some u₂ := fun w hw =>
                    hch2 (.inr (.inr ⟨s₁, j₁, w⟩)) (by simp [blockerParent, hw])
                  have hu := exhaustionTree_no_two_leaf_children (K - s₁.1) u₁ u₂ q₁ hpu₁ hpu₂ hl1 hl2
                  rw [hu]

/-- Lemma P (properties of `G' = G + B_{K,k}`): complete statement matching `Challenge.lean`. -/
theorem lemmaP_aux {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (side : V → Bool)
    (K k : ℕ) (hk : 1 ≤ k) (hK : k < K) (hb : IsBip G side) :
    (∃ s', ExtendsBip G side K k s') ∧
    ((attachBlockers G K k).Connected ↔ G.Connected) ∧
    (attachBlockers G K k).egirth = G.egirth ∧
    maxDeg (attachBlockers G K k) = max (maxDeg G + 1) (K + 1) ∧
    Fintype.card (V ⊕ V × BlockerVert K k) = Fintype.card V * (1 + blockerSize K k) ∧
    Fintype.card (BlockerVert K k) = blockerSize K k ∧
    TwinFree (attachBlockers G K k) :=
  ⟨⟨attachBip side K k, attachBlockers_extendsBip G side K k hb⟩,
   attachBlockers_connected_iff G K k,
   attachBlockers_egirth G K k,
   attachBlockers_maxDeg G K k hk hK,
   attachBlockers_vert_card K k,
   blockerVert_card K k,
   attachBlockers_twinFree G K k hk hK⟩

end ReadabilityFixedKBipartiteReduction
