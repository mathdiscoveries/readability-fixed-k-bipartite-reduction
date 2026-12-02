/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityFixedKBipartiteReduction.Overlap

set_option autoImplicit false

/-! Section 3.1 labeling construction invariants (for any C4-free bipartite graph with a PR
weighting) and Lemma 3 (forests). -/

@[expose] public section

namespace ReadabilityFixedKBipartiteReduction

theorem c4Free_of_isAcyclic {V : Type*} {G : SimpleGraph V} (hf : G.IsAcyclic) : C4Free G :=
  c4Free_of_egirth_ge (by rw [hf.egirth_eq_top]; exact le_top)

/-! ## Prefix subgraph and Section 3.1 construction invariants -/

/-- The undirected graph whose edges are the pairs listed in `pref`. -/
def edgeListGraph {V : Type*} (pref : List (V × V)) : SimpleGraph V :=
  SimpleGraph.fromRel fun a b => (a, b) ∈ pref

theorem edgeListGraph_adj_iff {V : Type*} (pref : List (V × V)) {x y : V}
    (hno : ∀ e ∈ pref, e.1 ≠ e.2) :
    (edgeListGraph pref).Adj x y ↔ (x, y) ∈ pref ∨ (y, x) ∈ pref := by
  rw [edgeListGraph, SimpleGraph.fromRel_adj]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    rcases h with h | h <;> exact hno _ h rfl

theorem edgeListGraph_le_of_edgeOrder {V : Type*} {G : SimpleGraph V} {side : V → Bool}
    {w : Sym2 V → ℕ} {order pref : List (V × V)}
    (ho : IsEdgeOrder G side w order) (hsub : ∀ e ∈ pref, e ∈ order) :
    edgeListGraph pref ≤ G := by
  intro x y hxy
  rw [edgeListGraph, SimpleGraph.fromRel_adj] at hxy
  rcases hxy.2 with h | h
  · exact (ho.1 _ (hsub _ h)).2.2
  · exact (ho.1 _ (hsub _ h)).2.2.symm

theorem edgeListGraph_eq_of_edgeOrder {V : Type*} {G : SimpleGraph V} {side : V → Bool}
    (hb : IsBip G side) {w : Sym2 V → ℕ} {order : List (V × V)}
    (ho : IsEdgeOrder G side w order) :
    edgeListGraph order = G := by
  ext x y
  constructor
  · exact fun h => edgeListGraph_le_of_edgeOrder ho (fun _ h => h) h
  · intro hxy
    rw [edgeListGraph, SimpleGraph.fromRel_adj]
    refine ⟨hxy.ne, ?_⟩
    rcases hb.mem_of_adj hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl (ho.2.1 x y hx hy hxy)
    · exact Or.inr (ho.2.1 y x hy hx hxy.symm)

/-- Basic structural invariants of `buildLabeling w pref` for any prefix `pref` of an admissible
edge order `order` on a C4-free bipartite graph with a PR weighting. -/
theorem buildLabeling_prefix_invariants {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {side : V → Bool} (hb : IsBip G side) (h4 : C4Free G)
    {w : Sym2 V → ℕ} (_hw : IsWeighting G w) (hpr : SatisfiesPR G w)
    {order : List (V × V)} (ho : IsEdgeOrder G side w order) :
    ∀ n ≤ order.length,
      let pref := order.take n
      let ℓ := buildLabeling w pref
      (∀ x, (∀ e ∈ pref, x ≠ e.1 ∧ x ≠ e.2) → ℓ x = []) ∧
      (∀ x, (∃ e ∈ pref, x = e.1 ∨ x = e.2) →
        ∃ e ∈ pref, (x = e.1 ∨ x = e.2) ∧ (ℓ x).length = w s(e.1, e.2)) ∧
      (∀ x e' i, (e', i) ∈ ℓ x → ∃ e ∈ pref, s(e.1, e.2) = e') := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [buildLabeling]
  | succ m ih =>
    intro hm
    have hm' : m ≤ order.length := by omega
    obtain ⟨hno, hlen, hsym⟩ := ih hm'
    have hmlt : m < order.length := by omega
    set pref := order.take m
    set e := order[m]'hmlt
    have htake : order.take (m + 1) = pref ++ [e] := List.take_succ_eq_append_getElem hmlt
    have hfold : buildLabeling w (order.take (m + 1)) = stepLabel w (buildLabeling w pref) e := by
      simp [buildLabeling, htake, List.foldl_append]
    have he_mem : e ∈ order := List.getElem_mem hmlt
    have he_ok := ho.1 e he_mem
    have he_ne : e.1 ≠ e.2 := he_ok.2.2.ne
    have hpref_sub : ∀ e' ∈ pref, e' ∈ order := fun e' h => List.mem_of_mem_take h
    have hpref_le : ∀ e' ∈ pref, w s(e'.1, e'.2) ≤ w s(e.1, e.2) := by
      intro e' he'
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he'
      have hidx_m : idx < m := by
        have hlen_p : pref.length = m := List.length_take_of_le hm'
        omega
      have hget : pref[idx]'hidx = order[idx]'(by omega) := List.getElem_take
      rw [hget]
      exact (List.pairwise_iff_getElem.1 ho.2.2.2) idx m (by omega) hmlt hidx_m
    have hpref_ne : ∀ e' ∈ pref, e' ≠ e := by
      intro e' he' heq
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he'
      have hlen_p : pref.length = m := List.length_take_of_le hm'
      have hget : pref[idx]'hidx = order[idx]'(by omega) := List.getElem_take
      rw [hget] at heq
      have hinj := (List.Nodup.getElem_inj_iff ho.2.2.1).1 heq
      omega
    -- Bound lengths of `ℓ e.1` and `ℓ e.2` before processing `e`
    set ℓ := buildLabeling w pref
    have hsum_le : (ℓ e.1).length + (ℓ e.2).length ≤ w s(e.1, e.2) := by
      by_cases h1 : ∃ e1 ∈ pref, e.1 = e1.1 ∨ e.1 = e1.2
      · by_cases h2 : ∃ e2 ∈ pref, e.2 = e2.1 ∨ e.2 = e2.2
        · obtain ⟨e1, he1, hx1, hlen1⟩ := hlen e.1 h1
          obtain ⟨e2, he2, hx2, hlen2⟩ := hlen e.2 h2
          have he1_ok := ho.1 e1 (hpref_sub e1 he1)
          have he2_ok := ho.1 e2 (hpref_sub e2 he2)
          have he1_eq : e1.1 = e.1 := by
            rcases hx1 with h | h
            · exact h.symm
            · rw [← h, he_ok.1] at he1_ok; exact absurd he1_ok.2.1 (by decide)
          have he2_eq : e2.2 = e.2 := by
            rcases hx2 with h | h
            · rw [← h, he_ok.2.1] at he2_ok; exact absurd he2_ok.1 (by decide)
            · exact h.symm
          have hne1 : e1.2 ≠ e.2 := by
            intro h; apply hpref_ne e1 he1; exact Prod.ext he1_eq h
          have hne2 : e2.1 ≠ e.1 := by
            intro h; apply hpref_ne e2 he2; exact Prod.ext h he2_eq
          have hle1 : w s(e1.2, e.1) ≤ w s(e.1, e.2) := by
            conv_lhs => rw [Sym2.eq_swap, ← he1_eq]
            exact hpref_le e1 he1
          have hle2 : w s(e.2, e2.1) ≤ w s(e.1, e.2) := by
            conv_lhs => rw [Sym2.eq_swap, ← he2_eq]
            exact hpref_le e2 he2
          have hadj1 : G.Adj e1.2 e.1 := by rw [← he1_eq]; exact he1_ok.2.2.symm
          have hadj2 : G.Adj e.2 e2.1 := by rw [← he2_eq]; exact he2_ok.2.2.symm
          have hpr_app := satisfiesPR_apply_c4Free hb h4 hpr hne1 hne2.symm hadj1 he_ok.2.2 hadj2
            hle1 hle2
          have hs1 : s(e1.2, e.1) = s(e1.1, e1.2) := by rw [Sym2.eq_swap, ← he1_eq]
          have hs2 : s(e.2, e2.1) = s(e2.1, e2.2) := by rw [Sym2.eq_swap, ← he2_eq]
          rw [hs1, hs2] at hpr_app
          rw [hlen1, hlen2]
          exact hpr_app
        · push Not at h2
          have h2nil : ℓ e.2 = [] := hno e.2 h2
          obtain ⟨e1, he1, _, hlen1⟩ := hlen e.1 h1
          rw [h2nil, List.length_nil, add_zero, hlen1]
          exact hpref_le e1 he1
      · push Not at h1
        have h1nil : ℓ e.1 = [] := hno e.1 h1
        by_cases h2 : ∃ e2 ∈ pref, e.2 = e2.1 ∨ e.2 = e2.2
        · obtain ⟨e2, he2, _, hlen2⟩ := hlen e.2 h2
          rw [h1nil, List.length_nil, zero_add, hlen2]
          exact hpref_le e2 he2
        · push Not at h2
          rw [h1nil, hno e.2 h2]
          simp
    have hstep_len : (stepLabel w ℓ e e.1).length = w s(e.1, e.2) := by
      simp only [stepLabel, true_or, ↓reduceIte, List.length_append, List.length_map,
        List.length_range']
      omega
    have hstep_len2 : (stepLabel w ℓ e e.2).length = w s(e.1, e.2) := by
      simp only [stepLabel, or_true, ↓reduceIte, List.length_append, List.length_map,
        List.length_range']
      omega
    dsimp only
    rw [hfold]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hxe1 : x ≠ e.1 := (hx e (by rw [htake]; simp)).1
      have hxe2 : x ≠ e.2 := (hx e (by rw [htake]; simp)).2
      simp only [stepLabel, hxe1, hxe2, or_self, ↓reduceIte]
      exact hno x (fun e' he' => hx e' (by rw [htake]; exact List.mem_append_left _ he'))
    · intro x hx
      by_cases hxe : x = e.1 ∨ x = e.2
      · refine ⟨e, by rw [htake]; simp, hxe, ?_⟩
        rcases hxe with rfl | rfl
        · exact hstep_len
        · exact hstep_len2
      · push Not at hxe
        simp only [stepLabel, hxe.1, hxe.2, or_self, ↓reduceIte]
        have hx' : ∃ e' ∈ pref, x = e'.1 ∨ x = e'.2 := by
          rcases hx with ⟨e', he', hx'⟩
          rw [htake, List.mem_append, List.mem_singleton] at he'
          rcases he' with he' | rfl
          · exact ⟨e', he', hx'⟩
          · exact absurd hx' (by push Not; exact hxe)
        obtain ⟨e', he', h1', h2'⟩ := hlen x hx'
        exact ⟨e', by rw [htake]; exact List.mem_append_left _ he', h1', h2'⟩
    · intro x e' i hmem
      by_cases hxe : x = e.1 ∨ x = e.2
      · simp only [stepLabel, hxe, ↓reduceIte, List.mem_append, List.mem_map] at hmem
        rcases hmem with (hb' | ⟨j, _, hj⟩) | ha'
        · obtain ⟨e0, he0, heq⟩ := hsym e.2 e' i hb'
          exact ⟨e0, by rw [htake]; exact List.mem_append_left _ he0, heq⟩
        · have heq : s(e.1, e.2) = e' := (Prod.mk.inj hj).1
          exact ⟨e, by rw [htake]; simp, heq⟩
        · obtain ⟨e0, he0, heq⟩ := hsym e.1 e' i ha'
          exact ⟨e0, by rw [htake]; exact List.mem_append_left _ he0, heq⟩
      · simp only [stepLabel, hxe, ↓reduceIte] at hmem
        obtain ⟨e0, he0, heq⟩ := hsym x e' i hmem
        exact ⟨e0, by rw [htake]; exact List.mem_append_left _ he0, heq⟩

/-- Every label produced by `buildLabeling` on a C4-free bipartite graph with a PR weighting
into `[k]` has length at most `k`. -/
theorem buildLabeling_length_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {side : V → Bool} (hb : IsBip G side) (h4 : C4Free G)
    {k : ℕ} {w : Sym2 V → ℕ} (hw : IntoK G w k) (hpr : SatisfiesPR G w)
    {order : List (V × V)} (ho : IsEdgeOrder G side w order) (x : V) :
    (buildLabeling w order x).length ≤ k := by
  have hw1 : IsWeighting G w := fun u v h => (hw u v h).1
  obtain ⟨hno, hlen, _⟩ := buildLabeling_prefix_invariants hb h4 hw1 hpr ho order.length le_rfl
  rw [List.take_length] at hno hlen
  by_cases hx : ∃ e ∈ order, x = e.1 ∨ x = e.2
  · obtain ⟨e, he, _, hle⟩ := hlen x hx
    rw [hle]
    exact (hw e.1 e.2 (ho.1 e he).2.2).2
  · push Not at hx
    rw [hno x hx]
    simp

/-- Helper for the copy case in Lemma 3: if vertex `y` is untouched after edge `e'`, and `e'` was
the last edge at `y` and the ONLY edge in `pref` at the other endpoint `x'`, then `ℓ x' = ℓ y`. -/
private theorem buildLabeling_eq_endpoints_of_last_only {V : Type*} [DecidableEq V]
    (w : Sym2 V → ℕ) (pref p s : List (V × V)) (e' : V × V)
    (hsplit : pref = p ++ e' :: s)
    (hs : ∀ f ∈ s, e'.1 ≠ f.1 ∧ e'.1 ≠ f.2 ∧ e'.2 ≠ f.1 ∧ e'.2 ≠ f.2) :
    buildLabeling w pref e'.1 = buildLabeling w pref e'.2 := by
  subst hsplit
  simp only [buildLabeling, List.foldl_append, List.foldl_cons]
  have heq0 : stepLabel w (p.foldl (stepLabel w) (fun _ => [])) e' e'.1 =
      stepLabel w (p.foldl (stepLabel w) (fun _ => [])) e' e'.2 := by
    simp [stepLabel]
  set ℓ0 := stepLabel w (p.foldl (stepLabel w) (fun _ => [])) e'
  have hpres : ∀ (l : List (V × V)) (ℓ : V → List (Sym2 V × ℕ)),
      ℓ e'.1 = ℓ e'.2 →
      (∀ f ∈ l, e'.1 ≠ f.1 ∧ e'.1 ≠ f.2 ∧ e'.2 ≠ f.1 ∧ e'.2 ≠ f.2) →
      l.foldl (stepLabel w) ℓ e'.1 = l.foldl (stepLabel w) ℓ e'.2 := by
    intro l
    induction l with
    | nil => intro ℓ h _; exact h
    | cons f fs ih =>
      intro ℓ h hf
      simp only [List.foldl_cons]
      apply ih
      · have hf0 := hf f (List.mem_cons_self ..)
        simp only [stepLabel, hf0.1, hf0.2.1, hf0.2.2.1, hf0.2.2.2, or_self, ↓reduceIte]
        exact h
      · exact fun g hg => hf g (List.mem_cons_of_mem f hg)
  exact hpres s ℓ0 heq0 hs

/-- Helper: in an acyclic graph `G`, if `H ≤ G` and `¬H.Adj u v` while `G.Adj u v`, then `u` and
`v` are not reachable from each other in `H`. -/
theorem not_reachable_of_isAcyclic {V : Type*} {H G : SimpleGraph V}
    (hf : G.IsAcyclic) (hle : H ≤ G) {u v : V} (hG : G.Adj u v) (hH : ¬H.Adj u v) :
    ¬H.Reachable u v := by
  classical
  intro hr
  obtain ⟨p⟩ := hr
  let q := p.toPath
  let qG : G.Path u v := ⟨q.1.mapLe hle, q.2.mapLe hle⟩
  let eG : G.Path u v := ⟨SimpleGraph.Walk.cons hG .nil, SimpleGraph.Walk.IsPath.cons
    SimpleGraph.Walk.IsPath.nil (by simp [hG.ne])⟩
  have heq : qG = eG := (hf.subsingleton_path u v).elim qG eG
  have hmem : s(u, v) ∈ (q.1.mapLe hle).edges := by
    have := congrArg (fun x : G.Path u v => x.1.edges) heq
    simp [qG, eG] at this
    simp [this]
  simp only [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.edges_map, SimpleGraph.Hom.coe_ofLE,
    Sym2.map_id, List.map_id_fun, id_eq] at hmem
  exact hH (SimpleGraph.Walk.edges_subset_edgeSet q.1 hmem)

/-- Lemma 3 (forests): on a bipartite forest with a PR weighting and admissible edge order,
the Section 3.1 construction produces an overlap labeling with exact edge weights `w`. -/
theorem lemma3_forests_aux {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (side : V → Bool) (hb : IsBip G side) (hf : G.IsAcyclic) (w : Sym2 V → ℕ)
    (hw : IsWeighting G w) (hpr : SatisfiesPR G w) (order : List (V × V))
    (ho : IsEdgeOrder G side w order) :
    ∀ u v, side u = false → side v = true →
      (G.Adj u v → ov (buildLabeling w order u) (buildLabeling w order v) = w s(u, v)) ∧
      (¬G.Adj u v → ov (buildLabeling w order u) (buildLabeling w order v) = 0) := by
  have h4 : C4Free G := c4Free_of_isAcyclic hf
  have hinv : ∀ n ≤ order.length,
      let pref := order.take n
      let ℓ := buildLabeling w pref
      let H := edgeListGraph pref
      (∀ x, (ℓ x).Nodup) ∧
      (∀ x y sym, sym ∈ ℓ x → sym ∈ ℓ y → H.Reachable x y) ∧
      (∀ u v, side u = false → side v = true →
        (H.Adj u v → ov (ℓ u) (ℓ v) = w s(u, v)) ∧
        (¬H.Adj u v → ov (ℓ u) (ℓ v) = 0)) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun _ => List.nodup_nil, (fun _ _ _ h _ => by cases h), ?_⟩
      intro u v _ _
      refine ⟨fun h => by simp [edgeListGraph] at h, fun _ => by simp [buildLabeling, ov]⟩
    | succ m ih =>
      intro hm
      have hm' : m ≤ order.length := by omega
      obtain ⟨hJ1, hJ2, hJ3⟩ := ih hm'
      have hmlt : m < order.length := by omega
      set pref := order.take m
      set e := order[m]'hmlt
      set u := e.1
      set v := e.2
      set ℓ := buildLabeling w pref
      set H := edgeListGraph pref
      have htake : order.take (m + 1) = pref ++ [e] := List.take_succ_eq_append_getElem hmlt
      have hfold : buildLabeling w (order.take (m + 1)) = stepLabel w ℓ e := by
        simp [buildLabeling, htake, List.foldl_append, ℓ]
      set H' := edgeListGraph (order.take (m + 1))
      have hpref_sub : ∀ e' ∈ pref, e' ∈ order := fun e' h => List.mem_of_mem_take h
      have hH_le : H ≤ G := edgeListGraph_le_of_edgeOrder ho hpref_sub
      have hH_le_H' : H ≤ H' := by
        intro x y hxy
        dsimp only [H, H', edgeListGraph] at hxy ⊢
        rw [SimpleGraph.fromRel_adj] at hxy ⊢
        refine ⟨hxy.1, ?_⟩
        rcases hxy.2 with h | h
        · exact Or.inl (by rw [htake]; exact List.mem_append_left _ h)
        · exact Or.inr (by rw [htake]; exact List.mem_append_left _ h)
      have he_mem : e ∈ order := List.getElem_mem hmlt
      have he_ok := ho.1 e he_mem
      have hu_side : side u = false := he_ok.1
      have hv_side : side v = true := he_ok.2.1
      have huv_G : G.Adj u v := he_ok.2.2
      have hpref_ne : ∀ e' ∈ pref, e' ≠ e := by
        intro e' he' heq
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he'
        have hlen_p : pref.length = m := List.length_take_of_le hm'
        have hget : pref[idx]'hidx = order[idx]'(by omega) := List.getElem_take
        rw [hget] at heq
        have hinj := (List.Nodup.getElem_inj_iff ho.2.2.1).1 heq
        omega
      have hnot_H_uv : ¬H.Adj u v := by
        intro hadj
        dsimp only [H, edgeListGraph] at hadj
        rw [SimpleGraph.fromRel_adj] at hadj
        rcases hadj.2 with h | h
        · exact hpref_ne (u, v) h rfl
        · have hv0 := (ho.1 (v, u) (hpref_sub _ h)).1
          rw [hv_side] at hv0; exact Bool.noConfusion hv0
      have hnot_reach : ¬H.Reachable u v := not_reachable_of_isAcyclic hf hH_le huv_G hnot_H_uv
      have hH'_uv : H'.Adj u v := by
        dsimp only [H', edgeListGraph]
        rw [SimpleGraph.fromRel_adj]
        exact ⟨huv_G.ne, Or.inl (by rw [htake]; simp [u, v])⟩
      -- Get prefix invariants for `pref` and `order.take (m+1)`
      obtain ⟨hno_p, hlen_p, hsym_p⟩ := buildLabeling_prefix_invariants hb h4 hw hpr ho m hm'
      obtain ⟨_, hlen_next, _⟩ := buildLabeling_prefix_invariants hb h4 hw hpr ho (m + 1) hm
      set a := ℓ u
      set b := ℓ v
      set w_e := w s(u, v)
      set filler := (List.range' 1 (w_e - (a.length + b.length))).map (s(u, v), ·)
      set N := b ++ filler ++ a
      have hstep_eq : ∀ z, stepLabel w ℓ e z = if z = u ∨ z = v then N else ℓ z := fun _ => rfl
      have hpref_len : pref.length = m := List.length_take_of_le hm'
      have hN_len : N.length = w_e := by
        have hx : ∃ e0 ∈ order.take (m + 1), u = e0.1 ∨ u = e0.2 :=
          ⟨e, by rw [htake]; simp, Or.inl rfl⟩
        -- directly from `hsum_le`:
        have hsum_le : a.length + b.length ≤ w_e := by
          have hpref_le' : ∀ e' ∈ pref, w s(e'.1, e'.2) ≤ w_e := by
            intro e' he'
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he'
            have hlm : pref.length = m := List.length_take_of_le hm'
            have hget : pref[idx]'hidx = order[idx]'(by omega) := List.getElem_take
            rw [hget]
            exact (List.pairwise_iff_getElem.1 ho.2.2.2) idx m (by omega) hmlt (by omega)
          by_cases h1 : ∃ e1 ∈ pref, u = e1.1 ∨ u = e1.2
          · by_cases h2 : ∃ e2 ∈ pref, v = e2.1 ∨ v = e2.2
            · obtain ⟨e1, he1, hx1, hlen1⟩ := hlen_p u h1
              obtain ⟨e2, he2, hx2, hlen2⟩ := hlen_p v h2
              have he1_ok := ho.1 e1 (hpref_sub e1 he1)
              have he2_ok := ho.1 e2 (hpref_sub e2 he2)
              have he1_eq : e1.1 = u := by
                rcases hx1 with h | h
                · exact h.symm
                · rw [← h, hu_side] at he1_ok; exact absurd he1_ok.2.1 (by decide)
              have he2_eq : e2.2 = v := by
                rcases hx2 with h | h
                · rw [← h, hv_side] at he2_ok; exact absurd he2_ok.1 (by decide)
                · exact h.symm
              have hne1 : e1.2 ≠ v := fun h => hpref_ne e1 he1 (Prod.ext he1_eq h)
              have hne2 : e2.1 ≠ u := fun h => hpref_ne e2 he2 (Prod.ext h he2_eq)
              have hle1 : w s(e1.2, u) ≤ w s(u, v) := by
                conv_lhs => rw [Sym2.eq_swap, ← he1_eq]
                exact hpref_le' e1 he1
              have hle2 : w s(v, e2.1) ≤ w s(u, v) := by
                conv_lhs => rw [Sym2.eq_swap, ← he2_eq]
                exact hpref_le' e2 he2
              have hadj1 : G.Adj e1.2 u := by rw [← he1_eq]; exact he1_ok.2.2.symm
              have hadj2 : G.Adj v e2.1 := by rw [← he2_eq]; exact he2_ok.2.2.symm
              have hpr_app := satisfiesPR_apply_c4Free hb h4 hpr hne1 hne2.symm hadj1 huv_G hadj2
                hle1 hle2
              have hs1 : s(e1.2, u) = s(e1.1, e1.2) := by rw [Sym2.eq_swap, ← he1_eq]
              have hs2 : s(v, e2.1) = s(e2.1, e2.2) := by rw [Sym2.eq_swap, ← he2_eq]
              rw [hs1, hs2] at hpr_app
              rw [show a.length = w s(e1.1, e1.2) from hlen1,
                show b.length = w s(e2.1, e2.2) from hlen2]
              exact hpr_app
            · push Not at h2
              rw [show b = [] from hno_p v h2, List.length_nil, add_zero]
              obtain ⟨e1, he1, _, hlen1⟩ := hlen_p u h1
              rw [show a.length = w s(e1.1, e1.2) from hlen1]
              exact hpref_le' e1 he1
          · push Not at h1
            rw [show a = [] from hno_p u h1, List.length_nil, zero_add]
            by_cases h2 : ∃ e2 ∈ pref, v = e2.1 ∨ v = e2.2
            · obtain ⟨e2, he2, _, hlen2⟩ := hlen_p v h2
              rw [show b.length = w s(e2.1, e2.2) from hlen2]
              exact hpref_le' e2 he2
            · push Not at h2
              rw [show b = [] from hno_p v h2]
              simp
        simp only [N, filler, List.length_append, List.length_map, List.length_range']
        omega
      -- Freshness of `filler` symbols
      have hfiller_fresh : ∀ z sym, sym ∈ filler → sym ∉ ℓ z := by
        intro z ⟨e', i⟩ hmem hℓz
        simp only [filler, List.mem_map] at hmem
        rcases hmem with ⟨k, _, hk⟩
        have heq : s(u, v) = e' := (Prod.mk.inj hk).1
        obtain ⟨e0, he0, he0eq⟩ := hsym_p z e' i hℓz
        rw [← heq] at he0eq
        have he0_ok := ho.1 e0 (hpref_sub e0 he0)
        rcases Sym2.eq_iff.1 he0eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hpref_ne e0 he0 (Prod.ext h1 h2)
        · rw [h1, hv_side] at he0_ok; exact Bool.noConfusion he0_ok.1
      -- Disjointness of `a` and `b`
      have hab_disj : ∀ sym, sym ∈ a → sym ∉ b := by
        intro sym ha hb'
        exact hnot_reach (hJ2 u v sym ha hb')
      have hfiller_nodup : filler.Nodup :=
        List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) List.nodup_range'
      have hN_nodup : N.Nodup := by
        rw [show N = b ++ (filler ++ a) by simp [N, List.append_assoc]]
        rw [List.nodup_append, List.nodup_append]
        refine ⟨hJ1 v, ⟨hfiller_nodup, hJ1 u, ?_⟩, ?_⟩
        · intro x hx y hy hxy
          subst hxy
          exact hfiller_fresh u x hx hy
        · intro x hx y hy hxy
          subst hxy
          rw [List.mem_append] at hy
          rcases hy with hf' | ha'
          · exact hfiller_fresh v x hf' hx
          · exact hab_disj x ha' hx
      dsimp only
      rw [hfold]
      refine ⟨?_, ?_, ?_⟩
      · -- (J1)
        intro x
        rw [hstep_eq]
        by_cases hx : x = u ∨ x = v
        · simp only [hx, ↓reduceIte]; exact hN_nodup
        · simp only [hx, ↓reduceIte]; exact hJ1 x
      · -- (J2)
        intro x y sym hx hy
        have hfrom : ∀ z, sym ∈ stepLabel w ℓ e z →
            (sym ∈ ℓ z ∧ H'.Reachable z z) ∨
            ((z = u ∨ z = v) ∧ (sym ∈ a ∨ sym ∈ b ∨ sym ∈ filler)) := by
          intro z hz
          rw [hstep_eq] at hz
          by_cases hzu : z = u ∨ z = v
          · right
            simp only [hzu, ↓reduceIte, N, List.mem_append] at hz
            refine ⟨hzu, ?_⟩
            rcases hz with (hb' | hf') | ha'
            · exact Or.inr (Or.inl hb')
            · exact Or.inr (Or.inr hf')
            · exact Or.inl ha'
          · left
            simp only [hzu, ↓reduceIte] at hz
            exact ⟨hz, SimpleGraph.Reachable.refl z⟩
        have hreach_uv : H'.Reachable u v := hH'_uv.reachable
        have hto_u : ∀ z, (z = u ∨ z = v) → H'.Reachable z u := by
          rintro z (rfl | rfl)
          · exact SimpleGraph.Reachable.refl u
          · exact hreach_uv.symm
        have hsym_reach : ∀ z, sym ∈ stepLabel w ℓ e z →
            (sym ∈ filler → H'.Reachable z u) ∧
            (sym ∉ filler → ∃ w0, sym ∈ ℓ w0 ∧ H'.Reachable z w0) := by
          intro z hz
          rcases hfrom z hz with ⟨hzℓ, _⟩ | ⟨hzu, hcase⟩
          · refine ⟨fun hf' => absurd hzℓ (hfiller_fresh z sym hf'),
              fun _ => ⟨z, hzℓ, SimpleGraph.Reachable.refl z⟩⟩
          · refine ⟨fun _ => hto_u z hzu, fun hnf => ?_⟩
            rcases hcase with ha' | hb' | hf'
            · exact ⟨u, ha', hto_u z hzu⟩
            · exact ⟨v, hb', (hto_u z hzu).trans hreach_uv⟩
            · exact absurd hf' hnf
        by_cases hsf : sym ∈ filler
        · exact ((hsym_reach x hx).1 hsf).trans ((hsym_reach y hy).1 hsf).symm
        · obtain ⟨wx, hwx, hrx⟩ := (hsym_reach x hx).2 hsf
          obtain ⟨wy, hwy, hry⟩ := (hsym_reach y hy).2 hsf
          exact hrx.trans (((hJ2 wx wy sym hwx hwy).mono hH_le_H').trans hry.symm)
      · -- (J3)
        intro x y hx hy
        have hxv : x ≠ v := by intro h; subst h; rw [hx] at hv_side; exact Bool.noConfusion hv_side
        have hyu : y ≠ u := by intro h; subst h; rw [hy] at hu_side; exact Bool.noConfusion hu_side
        have hH'_iff : H'.Adj x y ↔ H.Adj x y ∨ (x = u ∧ y = v) := by
          dsimp only [H, H', edgeListGraph]
          rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj]
          have hxy_ne : x ≠ y := by intro h; subst h; rw [hx] at hy; exact Bool.noConfusion hy
          simp only [htake, List.mem_append, List.mem_singleton, hxy_ne, true_and, ne_eq, not_false_eq_true]
          constructor
          · rintro ((h | h) | (h | h))
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Prod.mk.inj h)
            · exact Or.inl (Or.inr h)
            · rcases Prod.mk.inj h with ⟨h1, h2⟩
              exact absurd h2 hxv
          · rintro ((h | h) | ⟨rfl, rfl⟩)
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Or.inl h)
            · exact Or.inl (Or.inr rfl)
        rw [hstep_eq x, hstep_eq y]
        by_cases hxu : x = u <;> by_cases hyv : y = v
        · -- Case (u, v)
          subst x; subst y
          simp only [true_or, or_true, ↓reduceIte]
          refine ⟨fun _ => ?_, fun h => absurd hH'_uv h⟩
          have hpos : 1 ≤ w_e := hw u v huv_G
          have hne : N ≠ [] := by intro h; rw [h] at hN_len; simp at hN_len; omega
          rw [ov_self_of_nodup N hne hN_nodup, hN_len]
        · -- Case (u, y) with y ≠ v
          subst x
          simp only [true_or, ↓reduceIte, hyu, hyv, or_self]
          have hH'_eq : H'.Adj u y ↔ H.Adj u y := by rw [hH'_iff]; simp [hyv]
          -- Show no overlap of length > a.length between N and ℓ y
          have hno_long : ∀ i, a.length < i → ¬OverlapsBy N (ℓ y) i := by
            intro i hi hov
            have hile : i ≤ N.length := le_trans ((overlapsBy_iff_take _ _ _).1 hov).2.1 (Nat.min_le_left _ _)
            by_cases hfe : filler = []
            · -- `filler = []`, so `N = b ++ a` and `a.length + b.length = w_e`
              have hN_ba : N = b ++ a := by simp [N, hfe]
              by_cases ha_ne : a = []
              · -- Copy case: `a = []`, `b.length = w_e`, `N = b`
                have hN_b : N = b := by simp [hN_ba, ha_ne]
                have hb_len : b.length = w_e := by rw [← hN_b]; exact hN_len
                -- Find the last edge `e'` in `pref` incident to `v`
                have hv_in : ∃ f ∈ pref, v = f.1 ∨ v = f.2 := by
                  by_contra hno_v
                  push Not at hno_v
                  have hb0 : b = [] := hno_p v hno_v
                  rw [hb0] at hb_len
                  have := hw u v huv_G
                  simp at hb_len; omega
                -- Pick the LAST index `k < m` in `pref` with `v` as endpoint
                have hex_last : ∃ k, ∃ hkm : k < m, (pref[k]'(by omega)).2 = v ∧
                    ∀ j, k < j → ∀ hjm : j < m,
                      (pref[j]'(by omega)).1 ≠ v ∧
                      (pref[j]'(by omega)).2 ≠ v := by
                  set S := (Finset.range m).filter fun j =>
                    ∃ hj : j < pref.length, (pref[j]'hj).1 = v ∨ (pref[j]'hj).2 = v
                  have hSne : S.Nonempty := by
                    obtain ⟨f, hf, hvf⟩ := hv_in
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
                    have hjm : j < m := by omega
                    refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hjm, hj, ?_⟩⟩
                    rcases hvf with h | h
                    · exact Or.inl h.symm
                    · exact Or.inr h.symm
                  let k := S.max' hSne
                  have hk_mem := Finset.mem_filter.1 (Finset.max'_mem S hSne)
                  have hkm : k < m := Finset.mem_range.1 hk_mem.1
                  obtain ⟨hk_len, hkv⟩ := hk_mem.2
                  refine ⟨k, hkm, ?_, ?_⟩
                  · rcases hkv with h1 | h2
                    · have hfk := ho.1 (pref[k]'hk_len) (hpref_sub _ (List.getElem_mem hk_len))
                      rw [h1, hv_side] at hfk; exact absurd hfk.1 (by decide)
                    · exact h2
                  · intro j hkj hjm
                    by_contra hbad
                    push Not at hbad
                    have hj_len : j < pref.length := by omega
                    have hjS : j ∈ S := by
                      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hjm, hj_len, ?_⟩
                      by_cases h1 : (pref[j]'hj_len).1 = v
                      · exact Or.inl h1
                      · exact Or.inr (hbad h1)
                    have hjk := Finset.le_max' S j hjS
                    omega
                obtain ⟨k, hkm, hkv, hlast⟩ := hex_last
                have hk_len : k < pref.length := by omega
                set e' := pref[k]'hk_len
                have he'_mem : e' ∈ pref := List.getElem_mem hk_len
                have he'_ok := ho.1 e' (hpref_sub e' he'_mem)
                have htake_k : pref = order.take (k + 1) ++ pref.drop (k + 1) := by
                  have h1 : pref = pref.take (k + 1) ++ pref.drop (k + 1) := (List.take_append_drop _ _).symm
                  have h2 : pref.take (k + 1) = order.take (k + 1) := by
                    simp [pref, List.take_take, Nat.min_eq_left (by omega : k + 1 ≤ m)]
                  rwa [h2] at h1
                have hdrop_no_v : ∀ f ∈ pref.drop (k + 1), v ≠ f.1 ∧ v ≠ f.2 := by
                  intro f hf'
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf'
                  rw [List.getElem_drop]
                  have hjm : k + 1 + j < m := by simp at hj; omega
                  have hne := hlast (k + 1 + j) (by omega) hjm
                  exact ⟨hne.1.symm, hne.2.symm⟩
                -- Show `w s(e'.1, v) = w_e`
                have hw_e' : w s(e'.1, v) = w_e := by
                  have hfold_drop : ∀ (l : List (V × V)) (ℓ0 : V → List (Sym2 V × ℕ)),
                      (∀ f ∈ l, v ≠ f.1 ∧ v ≠ f.2) → l.foldl (stepLabel w) ℓ0 v = ℓ0 v := by
                    intro l
                    induction l with
                    | nil => intro ℓ0 _; rfl
                    | cons f fs ih =>
                      intro ℓ0 hl
                      simp only [List.foldl_cons]
                      rw [ih _ (fun g hg => hl g (List.mem_cons_of_mem f hg))]
                      have hf0 := hl f (List.mem_cons_self ..)
                      simp [stepLabel, hf0.1, hf0.2]
                  have hb_eq : b = buildLabeling w (order.take (k + 1)) v := by
                    show buildLabeling w pref v = _
                    conv_lhs => rw [htake_k]
                    simp only [buildLabeling, List.foldl_append]
                    exact hfold_drop _ _ hdrop_no_v
                  obtain ⟨_, hlen_k1, _⟩ :=
                    buildLabeling_prefix_invariants hb h4 hw hpr ho (k + 1) (by omega)
                  have hv_k1 : ∃ f ∈ order.take (k + 1), v = f.1 ∨ v = f.2 := by
                    have htk : order.take (k + 1) = order.take k ++ [e'] := by
                      have h1 := List.take_succ_eq_append_getElem (i := k) (l := order) (by omega)
                      have he'_eq_ord : e' = order[k]'(by omega) := List.getElem_take
                      rwa [← he'_eq_ord] at h1
                    exact ⟨e', by rw [htk]; simp, Or.inr hkv.symm⟩
                  obtain ⟨f0, hf0, _, hlf0⟩ := hlen_k1 v hv_k1
                  have hle_f0 : w s(f0.1, f0.2) ≤ w s(e'.1, e'.2) := by
                    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hf0
                    have hlen_tk : (order.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
                    have hget : (order.take (k + 1))[idx]'hidx = order[idx]'(by omega) := List.getElem_take
                    have he'_eq_ord : e' = order[k]'(by omega) := List.getElem_take
                    rw [hget, he'_eq_ord]
                    by_cases hik : idx = k
                    · subst hik; exact le_rfl
                    · exact (List.pairwise_iff_getElem.1 ho.2.2.2) idx k (by omega) (by omega) (by omega)
                  have hle_e' : w s(e'.1, e'.2) ≤ w_e := by
                    have he'_eq_ord : e' = order[k]'(by omega) := List.getElem_take
                    rw [he'_eq_ord]
                    exact (List.pairwise_iff_getElem.1 ho.2.2.2) k m (by omega) hmlt hkm
                  rw [← hb_eq, hb_len] at hlf0
                  rw [← hkv]; omega
                -- Now by F1 at `v` (edges `e = (u, v)` and `e' = (e'.1, v)` of equal weight `w_e`),
                -- every other edge at `e'.1` in `G` has weight `> w_e`, so NO other edge in `pref` touches `e'.1`!
                have he'1_ne_u : e'.1 ≠ u := fun h => hpref_ne e' he'_mem (Prod.ext h hkv)
                have hno_other_e'1 : ∀ f ∈ pref, f ≠ e' → e'.1 ≠ f.1 ∧ e'.1 ≠ f.2 := by
                  intro f hf' hfne
                  have hf_ok := ho.1 f (hpref_sub f hf')
                  have hwf_le : w s(f.1, f.2) ≤ w_e := by
                    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hf'
                    have hget : pref[idx]'hidx = order[idx]'(by omega) := List.getElem_take
                    rw [hget]
                    exact (List.pairwise_iff_getElem.1 ho.2.2.2) idx m (by omega) hmlt (by omega)
                  refine ⟨?_, ?_⟩
                  · intro h1
                    have hf2_ne_v : f.2 ≠ v := fun h2 => hfne (Prod.ext h1.symm (h2.trans hkv.symm))
                    have hgt := pr_F1 hb h4 hw hpr
                      (x := v) (y := e'.1) (y' := u) (z := f.2)
                      (by rw [← hkv]; exact he'_ok.2.2.symm) huv_G.symm he'1_ne_u
                      (by rw [Sym2.eq_swap, Sym2.eq_swap (a := v), hw_e'])
                      (by rw [h1]; exact hf_ok.2.2) hf2_ne_v
                    rw [Sym2.eq_swap (a := v), hw_e', h1] at hgt
                    omega
                  · intro h2
                    rw [← h2, he'_ok.1] at hf_ok
                    exact Bool.noConfusion hf_ok.2.1
                -- Therefore `ℓ e'.1 = ℓ v = b`!
                have hℓ_eq : ℓ e'.1 = b := by
                  have hsplit_e' : pref = order.take k ++ e' :: pref.drop (k + 1) := by
                    have htk : order.take (k + 1) = order.take k ++ [e'] := by
                      have h1 := List.take_succ_eq_append_getElem (i := k) (l := order) (by omega)
                      have he'_eq_ord : e' = order[k]'(by omega) := List.getElem_take
                      rwa [← he'_eq_ord] at h1
                    conv_lhs => rw [htake_k, htk, List.append_assoc]
                    rfl
                  have htw := buildLabeling_eq_endpoints_of_last_only w pref (order.take k)
                    (pref.drop (k + 1)) e' hsplit_e' (by
                      intro f hf'
                      have hf_in : f ∈ pref := by rw [hsplit_e']; simp [hf']
                      have hpf_nodup : pref.Nodup := ho.2.2.1.take
                      have hfne : f ≠ e' := by
                        rw [hsplit_e'] at hpf_nodup
                        have hnd2 := (List.nodup_append.1 hpf_nodup).2.1
                        intro heq; subst heq; exact (List.nodup_cons.1 hnd2).1 hf'
                      have h1 := hno_other_e'1 f hf_in hfne
                      have h2 := hdrop_no_v f hf'
                      exact ⟨h1.1, h1.2, by rw [hkv]; exact h2.1, by rw [hkv]; exact h2.2⟩)
                  rwa [hkv] at htw
                -- And `¬H.Adj e'.1 y` (since `y ≠ v` and `e'` is the ONLY edge of `pref` at `e'.1`)
                have hnot_H_e'1y : ¬H.Adj e'.1 y := by
                  intro hadj
                  dsimp only [H, edgeListGraph] at hadj
                  rw [SimpleGraph.fromRel_adj] at hadj
                  rcases hadj.2 with h | h
                  · have hne' : (e'.1, y) ≠ e' := fun heq =>
                      hyv ((Prod.mk.inj heq).2.trans hkv)
                    exact (hno_other_e'1 (e'.1, y) h hne').1 rfl
                  · have hne' : (y, e'.1) ≠ e' := fun heq => by
                      have h1 : y = e'.1 := (Prod.mk.inj heq).1
                      rw [← h1, hy] at he'_ok; exact Bool.noConfusion he'_ok.1
                    exact (hno_other_e'1 (y, e'.1) h hne').2 rfl
                have hov0 : ov b (ℓ y) = 0 := by
                  rw [← hℓ_eq]
                  exact (hJ3 e'.1 y he'_ok.1 hy).2 hnot_H_e'1y
                rw [hN_b] at hov
                exact (ov_eq_zero_iff b (ℓ y)).1 hov0 i hov
              · -- `filler = []`, `a ≠ []`
                by_cases hb_ne : b = []
                · rw [hb_ne, List.nil_append] at hN_ba
                  rw [hN_ba] at hile
                  omega
                · rcases hov with ⟨_, z, rfl, hs, hp⟩
                  rw [hN_ba] at hs
                  rcases hs with ⟨t, ht⟩
                  have ht_lt : t.length < b.length := by
                    have := congrArg List.length ht; simp at this; omega
                  have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha_ne
                  have hb_pos : 0 < b.length := List.length_pos_of_ne_nil hb_ne
                  have hb_mem_z : b[b.length - 1]'(by omega) ∈ z := by
                    have h1 : (b ++ a)[b.length - 1]? = some (b[b.length - 1]'(by omega)) := by
                      rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
                    have h2 : (t ++ z)[b.length - 1]? = some (b[b.length - 1]'(by omega)) := by
                      rw [ht]; exact h1
                    rw [List.getElem?_append_right (by omega)] at h2
                    exact List.mem_of_getElem? h2
                  have ha_mem_z : a[0]'ha_pos ∈ z := by
                    have h1 : (b ++ a)[b.length]? = some (a[0]'ha_pos) := by
                      rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_eq_getElem ha_pos]
                    have h2 : (t ++ z)[b.length]? = some (a[0]'ha_pos) := by
                      rw [ht]; exact h1
                    rw [List.getElem?_append_right (by omega)] at h2
                    exact List.mem_of_getElem? h2
                  have hrv : H.Reachable v y := hJ2 v y _ (List.getElem_mem _) (hp.subset hb_mem_z)
                  have hru : H.Reachable u y := hJ2 u y _ (List.getElem_mem _) (hp.subset ha_mem_z)
                  exact hnot_reach (hru.trans hrv.symm)
            · -- `filler ≠ []`: last element of `filler` lies in suffix of length `i > a.length`
              rcases hov with ⟨_, z, rfl, hs, hp⟩
              rcases hs with ⟨t, ht⟩
              have hf_pos : 0 < filler.length := List.length_pos_of_ne_nil hfe
              have ht_lt : t.length < (b ++ filler).length := by
                have := congrArg List.length ht; simp [N] at this; simp; omega
              have h1 : N[(b ++ filler).length - 1]? = some (filler[filler.length - 1]'(by omega)) := by
                simp only [N]
                rw [List.getElem?_append_left (by simp; omega),
                  List.getElem?_append_right (by simp; omega),
                  List.getElem?_eq_getElem (by simp; omega)]
                congr 2; simp; omega
              have h2 : (t ++ z)[(b ++ filler).length - 1]? =
                  some (filler[filler.length - 1]'(by omega)) := by rw [ht]; exact h1
              rw [List.getElem?_append_right (by omega)] at h2
              exact hfiller_fresh y _ (List.getElem_mem _) (hp.subset (List.mem_of_getElem? h2))
          -- Hence `ov N (ℓ y) = ov a (ℓ y)`
          have hov_eq : ov N (ℓ y) = ov a (ℓ y) := by
            have hiff : ∀ i, OverlapsBy N (ℓ y) i ↔ OverlapsBy a (ℓ y) i := by
              intro i
              constructor
              · intro hov
                have hle : i ≤ a.length := by
                  by_contra hgt; exact hno_long i (by omega) hov
                rcases hov with ⟨hi1, z, rfl, hs, hp⟩
                refine ⟨hi1, z, rfl, ?_, hp⟩
                rw [eq_reverse_take_reverse_of_suffix hs]
                simp only [N, List.reverse_append, List.append_assoc]
                rw [List.take_append_of_le_length (by simp; exact hle)]
                exact suffix_reverse_take_reverse a z.length
              · rintro ⟨hi1, z, rfl, hs, hp⟩
                exact ⟨hi1, z, rfl, hs.trans (List.suffix_append (b ++ filler) a), hp⟩
            by_cases hpos : 0 < ov a (ℓ y)
            · have hspec := ov_spec a (ℓ y) hpos
              rw [ov_eq_iff _ _ _ hpos]
              exact ⟨(hiff _).2 hspec.1, fun j hj => hspec.2 j ((hiff j).1 hj)⟩
            · have h0 : ov a (ℓ y) = 0 := by omega
              rw [h0, ov_eq_zero_iff]
              intro i hi
              exact (ov_eq_zero_iff _ _).1 h0 i ((hiff i).1 hi)
          rw [hov_eq, hH'_eq]
          exact hJ3 u y hx hy
        · -- Case (x, v) with x ≠ u (symmetric to (u, y))
          subst y
          simp only [hxu, hxv, or_self, or_true, ↓reduceIte]
          have hH'_eq : H'.Adj x v ↔ H.Adj x v := by rw [hH'_iff]; simp [hxu]
          have hno_long : ∀ i, b.length < i → ¬OverlapsBy (ℓ x) N i := by
            intro i hi hov
            have hile : i ≤ N.length := le_trans ((overlapsBy_iff_take _ _ _).1 hov).2.1 (Nat.min_le_right _ _)
            by_cases hfe : filler = []
            · have hN_ba : N = b ++ a := by simp [N, hfe]
              by_cases hb_ne : b = []
              · -- Copy case: `b = []`, `a.length = w_e`, `N = a`
                have hN_a : N = a := by simp [hN_ba, hb_ne]
                have ha_len : a.length = w_e := by rw [← hN_a]; exact hN_len
                have hu_in : ∃ f ∈ pref, u = f.1 ∨ u = f.2 := by
                  by_contra hno_u
                  push Not at hno_u
                  have ha0 : a = [] := hno_p u hno_u
                  rw [ha0] at ha_len
                  have := hw u v huv_G
                  simp at ha_len; omega
                have hex_last : ∃ k, ∃ hkm : k < m, (pref[k]'(by omega)).1 = u ∧
                    ∀ j, k < j → ∀ hjm : j < m,
                      (pref[j]'(by omega)).1 ≠ u ∧
                      (pref[j]'(by omega)).2 ≠ u := by
                  set S := (Finset.range m).filter fun j =>
                    ∃ hj : j < pref.length, (pref[j]'hj).1 = u ∨ (pref[j]'hj).2 = u
                  have hSne : S.Nonempty := by
                    obtain ⟨f, hf, huf⟩ := hu_in
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
                    have hjm : j < m := by omega
                    refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hjm, hj, ?_⟩⟩
                    rcases huf with h | h
                    · exact Or.inl h.symm
                    · exact Or.inr h.symm
                  let k := S.max' hSne
                  have hk_mem := Finset.mem_filter.1 (Finset.max'_mem S hSne)
                  have hkm : k < m := Finset.mem_range.1 hk_mem.1
                  obtain ⟨hk_len, hku⟩ := hk_mem.2
                  refine ⟨k, hkm, ?_, ?_⟩
                  · rcases hku with h1 | h2
                    · exact h1
                    · have hfk := ho.1 (pref[k]'hk_len) (hpref_sub _ (List.getElem_mem hk_len))
                      rw [h2, hu_side] at hfk; exact absurd hfk.2.1 (by decide)
                  · intro j hkj hjm
                    by_contra hbad
                    push Not at hbad
                    have hj_len : j < pref.length := by omega
                    have hjS : j ∈ S := by
                      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hjm, hj_len, ?_⟩
                      by_cases h1 : (pref[j]'hj_len).1 = u
                      · exact Or.inl h1
                      · exact Or.inr (hbad h1)
                    have hjk := Finset.le_max' S j hjS
                    omega
                obtain ⟨k, hkm, hku, hlast⟩ := hex_last
                have hk_len : k < pref.length := by omega
                set e' := pref[k]'hk_len
                have he'_mem : e' ∈ pref := List.getElem_mem hk_len
                have he'_ok := ho.1 e' (hpref_sub e' he'_mem)
                have htake_k : pref = order.take (k + 1) ++ pref.drop (k + 1) := by
                  have h1 : pref = pref.take (k + 1) ++ pref.drop (k + 1) := (List.take_append_drop _ _).symm
                  have h2 : pref.take (k + 1) = order.take (k + 1) := by
                    simp [pref, List.take_take, Nat.min_eq_left (by omega : k + 1 ≤ m)]
                  rwa [h2] at h1
                have hdrop_no_u : ∀ f ∈ pref.drop (k + 1), u ≠ f.1 ∧ u ≠ f.2 := by
                  intro f hf'
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf'
                  rw [List.getElem_drop]
                  have hjm : k + 1 + j < m := by simp at hj; omega
                  have hne := hlast (k + 1 + j) (by omega) hjm
                  exact ⟨hne.1.symm, hne.2.symm⟩
                have hw_e' : w s(u, e'.2) = w_e := by
                  have hfold_drop : ∀ (l : List (V × V)) (ℓ0 : V → List (Sym2 V × ℕ)),
                      (∀ f ∈ l, u ≠ f.1 ∧ u ≠ f.2) → l.foldl (stepLabel w) ℓ0 u = ℓ0 u := by
                    intro l
                    induction l with
                    | nil => intro ℓ0 _; rfl
                    | cons f fs ih =>
                      intro ℓ0 hl
                      simp only [List.foldl_cons]
                      rw [ih _ (fun g hg => hl g (List.mem_cons_of_mem f hg))]
                      have hf0 := hl f (List.mem_cons_self ..)
                      simp [stepLabel, hf0.1, hf0.2]
                  have ha_eq : a = buildLabeling w (order.take (k + 1)) u := by
                    show buildLabeling w pref u = _
                    conv_lhs => rw [htake_k]
                    simp only [buildLabeling, List.foldl_append]
                    exact hfold_drop _ _ hdrop_no_u
                  obtain ⟨_, hlen_k1, _⟩ :=
                    buildLabeling_prefix_invariants hb h4 hw hpr ho (k + 1) (by omega)
                  have hu_k1 : ∃ f ∈ order.take (k + 1), u = f.1 ∨ u = f.2 := by
                    have htk : order.take (k + 1) = order.take k ++ [e'] := by
                      have h1 := List.take_succ_eq_append_getElem (i := k) (l := order) (by omega)
                      have he'_eq_ord : e' = order[k]'(by omega) := List.getElem_take
                      rwa [← he'_eq_ord] at h1
                    exact ⟨e', by rw [htk]; simp, Or.inl hku.symm⟩
                  obtain ⟨f0, hf0, _, hlf0⟩ := hlen_k1 u hu_k1
                  have hle_f0 : w s(f0.1, f0.2) ≤ w s(e'.1, e'.2) := by
                    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hf0
                    have hlen_tk : (order.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
                    have hget : (order.take (k + 1))[idx]'hidx = order[idx]'(by omega) := List.getElem_take
                    have he'_eq_ord : e' = order[k]'(by omega) := List.getElem_take
                    rw [hget, he'_eq_ord]
                    by_cases hik : idx = k
                    · subst hik; exact le_rfl
                    · exact (List.pairwise_iff_getElem.1 ho.2.2.2) idx k (by omega) (by omega) (by omega)
                  have hle_e' : w s(e'.1, e'.2) ≤ w_e := by
                    have he'_eq_ord : e' = order[k]'(by omega) := List.getElem_take
                    rw [he'_eq_ord]
                    exact (List.pairwise_iff_getElem.1 ho.2.2.2) k m (by omega) hmlt hkm
                  rw [← ha_eq, ha_len] at hlf0
                  rw [← hku]; omega
                have he'2_ne_v : e'.2 ≠ v := fun h => hpref_ne e' he'_mem (Prod.ext hku h)
                have hno_other_e'2 : ∀ f ∈ pref, f ≠ e' → e'.2 ≠ f.1 ∧ e'.2 ≠ f.2 := by
                  intro f hf' hfne
                  have hf_ok := ho.1 f (hpref_sub f hf')
                  have hwf_le : w s(f.1, f.2) ≤ w_e := by
                    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hf'
                    have hget : pref[idx]'hidx = order[idx]'(by omega) := List.getElem_take
                    rw [hget]
                    exact (List.pairwise_iff_getElem.1 ho.2.2.2) idx m (by omega) hmlt (by omega)
                  refine ⟨?_, ?_⟩
                  · intro h1
                    rw [← h1, he'_ok.2.1] at hf_ok
                    exact Bool.noConfusion hf_ok.1
                  · intro h2
                    have hf1_ne_u : f.1 ≠ u := fun h1 => hfne (Prod.ext (h1.trans hku.symm) h2.symm)
                    have hgt := pr_F1 hb h4 hw hpr
                      (x := u) (y := e'.2) (y' := v) (z := f.1)
                      (by rw [← hku]; exact he'_ok.2.2) huv_G he'2_ne_v
                      (by rw [hw_e'])
                      (by rw [h2]; exact hf_ok.2.2.symm) hf1_ne_u
                    rw [hw_e', Sym2.eq_swap (a := e'.2), h2] at hgt
                    omega
                have hℓ_eq : a = ℓ e'.2 := by
                  have hsplit_e' : pref = order.take k ++ e' :: pref.drop (k + 1) := by
                    have htk : order.take (k + 1) = order.take k ++ [e'] := by
                      have h1 := List.take_succ_eq_append_getElem (i := k) (l := order) (by omega)
                      have he'_eq_ord : e' = order[k]'(by omega) := List.getElem_take
                      rwa [← he'_eq_ord] at h1
                    conv_lhs => rw [htake_k, htk, List.append_assoc]
                    rfl
                  have htw := buildLabeling_eq_endpoints_of_last_only w pref (order.take k)
                    (pref.drop (k + 1)) e' hsplit_e' (by
                      intro f hf'
                      have hf_in : f ∈ pref := by rw [hsplit_e']; simp [hf']
                      have hpf_nodup : pref.Nodup := ho.2.2.1.take
                      have hfne : f ≠ e' := by
                        rw [hsplit_e'] at hpf_nodup
                        have hnd2 := (List.nodup_append.1 hpf_nodup).2.1
                        intro heq; subst heq; exact (List.nodup_cons.1 hnd2).1 hf'
                      have h2 := hno_other_e'2 f hf_in hfne
                      have h1 := hdrop_no_u f hf'
                      exact ⟨by rw [hku]; exact h1.1, by rw [hku]; exact h1.2, h2.1, h2.2⟩)
                  rwa [hku] at htw
                have hnot_H_xe'2 : ¬H.Adj x e'.2 := by
                  intro hadj
                  dsimp only [H, edgeListGraph] at hadj
                  rw [SimpleGraph.fromRel_adj] at hadj
                  rcases hadj.2 with h | h
                  · have hne' : (x, e'.2) ≠ e' := fun heq =>
                      hxu ((Prod.mk.inj heq).1.trans hku)
                    exact (hno_other_e'2 (x, e'.2) h hne').2 rfl
                  · have hne' : (e'.2, x) ≠ e' := fun heq => by
                      have h2 : x = e'.2 := (Prod.mk.inj heq).2
                      rw [← h2, hx] at he'_ok; exact Bool.noConfusion he'_ok.2.1
                    exact (hno_other_e'2 (e'.2, x) h hne').1 rfl
                have hov0 : ov (ℓ x) a = 0 := by
                  rw [hℓ_eq]
                  exact (hJ3 x e'.2 hx he'_ok.2.1).2 hnot_H_xe'2
                rw [hN_a] at hov
                exact (ov_eq_zero_iff (ℓ x) a).1 hov0 i hov
              · by_cases ha_ne : a = []
                · rw [ha_ne, List.append_nil] at hN_ba
                  rw [hN_ba] at hile
                  omega
                · rcases hov with ⟨_, z, rfl, hs, hp⟩
                  rw [hN_ba] at hp
                  rcases hp with ⟨t, ht⟩
                  have hb_pos : 0 < b.length := List.length_pos_of_ne_nil hb_ne
                  have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha_ne
                  have hb_mem_z : b[0]'hb_pos ∈ z := by
                    have h1 : (b ++ a)[0]? = some (b[0]'hb_pos) := by
                      rw [List.getElem?_append_left hb_pos, List.getElem?_eq_getElem hb_pos]
                    have h2 : (z ++ t)[0]? = some (b[0]'hb_pos) := by rw [ht]; exact h1
                    rw [List.getElem?_append_left (by omega)] at h2
                    exact List.mem_of_getElem? h2
                  have ha_mem_z : a[0]'ha_pos ∈ z := by
                    have h1 : (b ++ a)[b.length]? = some (a[0]'ha_pos) := by
                      rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_eq_getElem ha_pos]
                    have h2 : (z ++ t)[b.length]? = some (a[0]'ha_pos) := by rw [ht]; exact h1
                    rw [List.getElem?_append_left (by omega)] at h2
                    exact List.mem_of_getElem? h2
                  have hrv : H.Reachable x v := hJ2 x v _ (hs.subset hb_mem_z) (List.getElem_mem _)
                  have hru : H.Reachable x u := hJ2 x u _ (hs.subset ha_mem_z) (List.getElem_mem _)
                  exact hnot_reach (hru.symm.trans hrv)
            · rcases hov with ⟨_, z, rfl, hs, hp⟩
              rcases hp with ⟨t, ht⟩
              have hf_pos : 0 < filler.length := List.length_pos_of_ne_nil hfe
              have h1 : N[b.length]? = some (filler[0]'hf_pos) := by
                simp only [N, List.append_assoc]
                rw [List.getElem?_append_right (le_refl _), Nat.sub_self,
                  List.getElem?_append_left hf_pos, List.getElem?_eq_getElem hf_pos]
              have h2 : (z ++ t)[b.length]? = some (filler[0]'hf_pos) := by rw [ht]; exact h1
              rw [List.getElem?_append_left (by omega)] at h2
              exact hfiller_fresh x _ (List.getElem_mem _) (hs.subset (List.mem_of_getElem? h2))
          have hov_eq : ov (ℓ x) N = ov (ℓ x) b := by
            have hiff : ∀ i, OverlapsBy (ℓ x) N i ↔ OverlapsBy (ℓ x) b i := by
              intro i
              constructor
              · intro hov
                have hle : i ≤ b.length := by
                  by_contra hgt; exact hno_long i (by omega) hov
                rcases hov with ⟨hi1, z, rfl, hs, hp⟩
                refine ⟨hi1, z, rfl, hs, ?_⟩
                rw [eq_take_of_prefix hp]
                have hN' : N = b ++ (filler ++ a) := by simp [N, List.append_assoc]
                rw [hN', List.take_append_of_le_length hle]
                exact List.take_prefix z.length b
              · rintro ⟨hi1, z, rfl, hs, hp⟩
                exact ⟨hi1, z, rfl, hs, hp.trans (by
                  rw [show N = b ++ (filler ++ a) by simp [N, List.append_assoc]]
                  exact List.prefix_append _ _)⟩
            by_cases hpos : 0 < ov (ℓ x) b
            · have hspec := ov_spec (ℓ x) b hpos
              rw [ov_eq_iff _ _ _ hpos]
              exact ⟨(hiff _).2 hspec.1, fun j hj => hspec.2 j ((hiff j).1 hj)⟩
            · have h0 : ov (ℓ x) b = 0 := by omega
              rw [h0, ov_eq_zero_iff]
              intro i hi
              exact (ov_eq_zero_iff _ _).1 h0 i ((hiff i).1 hi)
          rw [hov_eq, hH'_eq]
          exact hJ3 x v hx hy
        · -- Case (x, y) with x ≠ u, y ≠ v
          simp only [hxu, hxv, hyu, hyv, or_self, ↓reduceIte]
          have hH'_eq : H'.Adj x y ↔ H.Adj x y := by rw [hH'_iff]; simp [hxu]
          rw [hH'_eq]
          exact hJ3 x y hx hy
  obtain ⟨_, _, hJ3⟩ := hinv order.length le_rfl
  rw [List.take_length, edgeListGraph_eq_of_edgeOrder hb ho] at hJ3
  exact hJ3

end ReadabilityFixedKBipartiteReduction
