/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityFixedKBipartiteReduction.Forest

set_option autoImplicit false

/-! Lemma 4 (locality): descending-walk determinism of `buildLabeling`, symbol provenance in
`DescLastEdges`, and the `k + 1` length bound on descending walks. -/

@[expose] public section

namespace ReadabilityFixedKBipartiteReduction

/-- A sublist of a duplicate-free list `l` containing exactly the elements satisfying `p` equals
`l.filter p`. -/
theorem sublist_eq_filter_of_nodup {α : Type*} {l l' : List α} (p : α → Bool)
    (hnd : l.Nodup) (hsub : l'.Sublist l) (hmem : ∀ a, a ∈ l' ↔ a ∈ l ∧ p a = true) :
    l' = l.filter p := by
  induction hsub with
  | slnil => simp
  | @cons l₁ l₂ a h ih =>
    rcases List.nodup_cons.1 hnd with ⟨hna, hnd₂⟩
    have hna₁ : a ∉ l₁ := fun hm => hna (h.subset hm)
    have hp : p a = false := by
      cases hpa : p a with
      | false => rfl
      | true =>
        have hm := (hmem a).2 ⟨List.mem_cons_self .., hpa⟩
        exact absurd hm hna₁
    simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
    refine ih hnd₂ (fun x => ?_)
    constructor
    · intro hx
      have hx' := (hmem x).1 hx
      have hxa : x ≠ a := fun heq => hna₁ (heq ▸ hx)
      exact ⟨(List.mem_cons.1 hx'.1).resolve_left hxa, hx'.2⟩
    · rintro ⟨hx, hpx⟩
      exact (hmem x).2 ⟨List.mem_cons_of_mem a hx, hpx⟩
  | @cons_cons l₁ l₂ a h ih =>
    rcases List.nodup_cons.1 hnd with ⟨hna, hnd₂⟩
    have hna₁ : a ∉ l₁ := fun hm => hna (h.subset hm)
    have hp : p a = true := ((hmem a).1 (List.mem_cons_self ..)).2
    simp only [List.filter_cons, hp, ↓reduceIte]
    congr 1
    refine ih hnd₂ (fun x => ?_)
    constructor
    · intro hx
      have hx' := (hmem x).1 (List.mem_cons_of_mem a hx)
      have hxa : x ≠ a := fun heq => hna₁ (heq ▸ hx)
      exact ⟨(List.mem_cons.1 hx'.1).resolve_left hxa, hx'.2⟩
    · rintro ⟨hx, hpx⟩
      have hxa : x ≠ a := fun heq => hna (heq ▸ hx)
      exact (List.mem_cons.1 ((hmem x).2 ⟨List.mem_cons_of_mem a hx, hpx⟩)).resolve_left hxa

theorem edgeBefore_of_lt_index {V : Type*} (order : List (V × V))
    {i j : ℕ} (hi : i < order.length) (hj : j < order.length) (hij : i < j) :
    EdgeBefore order s((order[i]'hi).1, (order[i]'hi).2) s((order[j]'hj).1, (order[j]'hj).2) :=
  ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, rfl, rfl⟩

theorem edgeBefore_weight_le {V : Type*} {G : SimpleGraph V} {side : V → Bool}
    {w : Sym2 V → ℕ} {order : List (V × V)} (ho : IsEdgeOrder G side w order)
    {e₁ e₂ : Sym2 V} (hb : EdgeBefore order e₁ e₂) :
    w e₁ ≤ w e₂ := by
  rcases hb with ⟨i, j, hij, rfl, rfl⟩
  exact (List.pairwise_iff_getElem.1 ho.2.2.2) i.1 j.1 i.2 j.2 hij

theorem edgeBefore_ne {V : Type*} {G : SimpleGraph V} {side : V → Bool}
    {w : Sym2 V → ℕ} {order : List (V × V)} (ho : IsEdgeOrder G side w order)
    {e₁ e₂ : Sym2 V} (hb : EdgeBefore order e₁ e₂) :
    e₁ ≠ e₂ := by
  rcases hb with ⟨i, j, hij, rfl, rfl⟩
  intro heq
  have hi_ok := ho.1 (order.get i) (List.get_mem _ _)
  have hj_ok := ho.1 (order.get j) (List.get_mem _ _)
  rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hpair : order.get i = order.get j := Prod.ext h1 h2
    have := (List.Nodup.get_inj_iff ho.2.2.1).1 hpair
    omega
  · rw [h1, hj_ok.2.1] at hi_ok
    exact Bool.noConfusion hi_ok.1

/-- Extending a descending walk whose edges all appear at index `≥ m + 1` in `order` by one edge
at index `m` yields a descending walk whose last edge is that edge. -/
private theorem concat_descending {V : Type*} {G : SimpleGraph V}
    {order : List (V × V)} {x y z : V} {m : ℕ} (hm : m < order.length)
    (p : G.Walk x y) (hp : IsDescending order p)
    (hafter : ∀ e ∈ p.edges, ∃ idx : Fin order.length, m < idx.1 ∧
      s((order.get idx).1, (order.get idx).2) = e)
    (hyz : G.Adj y z)
    (heq : s((order[m]'hm).1, (order[m]'hm).2) = s(y, z)) :
    IsDescending order (p.concat hyz) ∧
    (p.concat hyz).edges.getLast? = some s(y, z) ∧
    ∀ e ∈ (p.concat hyz).edges, ∃ idx : Fin order.length, m ≤ idx.1 ∧
      s((order.get idx).1, (order.get idx).2) = e := by
  have hedges : (p.concat hyz).edges = p.edges ++ [s(y, z)] := by
    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [IsDescending, hedges, List.pairwise_append]
    refine ⟨hp, List.pairwise_singleton _ _, ?_⟩
    intro e₁ he₁ e₂ he₂
    simp only [List.mem_singleton] at he₂
    subst he₂
    obtain ⟨idx, hlt, rfl⟩ := hafter e₁ he₁
    exact ⟨⟨m, hm⟩, idx, hlt, heq, rfl⟩
  · rw [hedges, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  · intro e he
    rw [hedges, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · obtain ⟨idx, hlt, h⟩ := hafter e he
      exact ⟨idx, by omega, h⟩
    · exact ⟨⟨m, hm⟩, le_rfl, heq⟩

/-- Parts (a) and (b) of Lemma 4 proved jointly by induction on `n ≤ order.length`. -/
private theorem lemma4_ab_prefix {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {side : V → Bool} {w : Sym2 V → ℕ}
    {order : List (V × V)} (ho : IsEdgeOrder G side w order) (x : V) :
    ∀ n ≤ order.length, ∀ y : V,
      (∃ p : G.Walk x y, IsDescending order p ∧
        ∀ e ∈ p.edges, ∃ idx : Fin order.length, n ≤ idx.1 ∧
          s((order.get idx).1, (order.get idx).2) = e) →
      (∀ (H : SimpleGraph V) [DecidableRel H.Adj],
        H ≤ G → DescLastEdges G order x ⊆ H.edgeSet →
        buildLabeling w ((order.take n).filter fun e => decide (H.Adj e.1 e.2)) y =
          buildLabeling w (order.take n) y) ∧
      (∀ e' i, (e', i) ∈ buildLabeling w (order.take n) y → e' ∈ DescLastEdges G order x) := by
  intro n
  induction n with
  | zero =>
    intro _ y _
    exact ⟨fun _ _ _ _ => rfl, fun _ _ h => by simp [buildLabeling] at h⟩
  | succ m ih =>
    intro hm y ⟨p, hp_desc, hp_after⟩
    have hm' : m ≤ order.length := by omega
    have hmlt : m < order.length := by omega
    set e := order[m]'hmlt
    have htake : order.take (m + 1) = order.take m ++ [e] := List.take_succ_eq_append_getElem hmlt
    have hwalk_m : ∃ p' : G.Walk x y, IsDescending order p' ∧
        ∀ f ∈ p'.edges, ∃ idx : Fin order.length, m ≤ idx.1 ∧
          s((order.get idx).1, (order.get idx).2) = f :=
      ⟨p, hp_desc, fun f hf => by
        obtain ⟨idx, hle, h⟩ := hp_after f hf
        exact ⟨idx, by omega, h⟩⟩
    have hstep_full : buildLabeling w (order.take (m + 1)) =
        stepLabel w (buildLabeling w (order.take m)) e := by
      simp [buildLabeling, htake, List.foldl_append]
    by_cases hye : y = e.1 ∨ y = e.2
    · -- `y` is an endpoint of `e = order[m]`; extend `p` by `e` to the other endpoint `y'`
      have he_adj : G.Adj e.1 e.2 := (ho.1 e (List.getElem_mem hmlt)).2.2
      have hdesc_e : s(e.1, e.2) ∈ DescLastEdges G order x ∧
          (∃ p1 : G.Walk x e.1, IsDescending order p1 ∧
            ∀ f ∈ p1.edges, ∃ idx : Fin order.length, m ≤ idx.1 ∧
              s((order.get idx).1, (order.get idx).2) = f) ∧
          (∃ p2 : G.Walk x e.2, IsDescending order p2 ∧
            ∀ f ∈ p2.edges, ∃ idx : Fin order.length, m ≤ idx.1 ∧
              s((order.get idx).1, (order.get idx).2) = f) := by
        rcases hye with rfl | rfl
        · obtain ⟨hcd, hlast, hca⟩ := concat_descending hmlt p hp_desc hp_after he_adj rfl
          exact ⟨⟨e.2, p.concat he_adj, hcd, hlast⟩, hwalk_m, ⟨p.concat he_adj, hcd, hca⟩⟩
        · obtain ⟨hcd, hlast, hca⟩ :=
            concat_descending hmlt p hp_desc hp_after he_adj.symm Sym2.eq_swap
          rw [Sym2.eq_swap] at hlast
          exact ⟨⟨e.1, p.concat he_adj.symm, hcd, hlast⟩, ⟨p.concat he_adj.symm, hcd, hca⟩, hwalk_m⟩
      obtain ⟨he_in_D, hw1, hw2⟩ := hdesc_e
      obtain ⟨hA1, hB1⟩ := ih hm' e.1 hw1
      obtain ⟨hA2, hB2⟩ := ih hm' e.2 hw2
      refine ⟨?_, ?_⟩
      · intro H instH hHG hDH
        have he_H : H.Adj e.1 e.2 := hDH he_in_D
        have hfilt : (order.take (m + 1)).filter (fun f => decide (H.Adj f.1 f.2)) =
            (order.take m).filter (fun f => decide (H.Adj f.1 f.2)) ++ [e] := by
          rw [htake, List.filter_append, List.filter_cons, decide_eq_true he_H]
          rfl
        have hstep_app : ∀ (L : List (V × V)),
            buildLabeling w (L ++ [e]) = stepLabel w (buildLabeling w L) e := fun L => by
          simp [buildLabeling, List.foldl_append]
        rw [hfilt, hstep_app, hstep_full]
        simp only [stepLabel, hye, ↓reduceIte]
        rw [hA1 H hHG hDH, hA2 H hHG hDH]
      · intro e' i hmem
        rw [hstep_full] at hmem
        simp only [stepLabel, hye, ↓reduceIte, List.mem_append, List.mem_map] at hmem
        rcases hmem with (hb' | ⟨j, _, hj⟩) | ha'
        · exact hB2 e' i hb'
        · have heq : s(e.1, e.2) = e' := (Prod.mk.inj hj).1
          rwa [← heq]
        · exact hB1 e' i ha'
    · -- `y` is neither endpoint of `e`: unchanged in both `order` and filtered `order`
      obtain ⟨hA, hB⟩ := ih hm' y hwalk_m
      refine ⟨?_, ?_⟩
      · intro H instH hHG hDH
        have hstep_app : ∀ (L : List (V × V)),
            buildLabeling w (L ++ [e]) = stepLabel w (buildLabeling w L) e := fun L => by
          simp [buildLabeling, List.foldl_append]
        conv_lhs => rw [htake, List.filter_append]
        by_cases heH : H.Adj e.1 e.2
        · have hfilt : [e].filter (fun f => decide (H.Adj f.1 f.2)) = [e] := by
            simp [heH]
          rw [hfilt, hstep_app, hstep_full]
          simp only [stepLabel, hye, ↓reduceIte]
          exact hA H hHG hDH
        · have hfilt : [e].filter (fun f => decide (H.Adj f.1 f.2)) = [] := by
            simp [heH]
          rw [hfilt, List.append_nil, hstep_full]
          simp only [stepLabel, hye, ↓reduceIte]
          exact hA H hHG hDH
      · intro e' i hmem
        rw [hstep_full] at hmem
        simp only [stepLabel, hye, ↓reduceIte] at hmem
        exact hB e' i hmem

/-- Part (c) of Lemma 4: along a descending walk in a C4-free bipartite graph with a PR weighting
into `[k]`, edge weights are strictly decreasing except possibly at the very last step, so the
walk has at most `k + 1` edges. -/
theorem descending_walk_length_le {V : Type*}
    {G : SimpleGraph V} {side : V → Bool} {k : ℕ}
    (hb : IsBip G side) (h4 : C4Free G) {w : Sym2 V → ℕ}
    (hw : IntoK G w k) (hpr : SatisfiesPR G w)
    {order : List (V × V)} (ho : IsEdgeOrder G side w order)
    {x y : V} (p : G.Walk x y) (hp : IsDescending order p) :
    p.length ≤ k + 1 := by
  have hw1 : IsWeighting G w := fun u v h => (hw u v h).1
  by_cases hlen2 : p.length ≤ 1
  · omega
  -- For `i + 2 < p.length`, `w(es[i + 1]) < w(es[i])`
  have hstrict : ∀ i, ∀ hi : i + 2 < p.length,
      w (p.edges[i + 1]'(by simp; omega)) < w (p.edges[i]'(by simp; omega)) := by
    intro i hi
    have hle01 : w (p.edges[i + 1]'(by simp; omega)) ≤ w (p.edges[i]'(by simp; omega)) :=
      edgeBefore_weight_le ho
        ((List.pairwise_iff_getElem.1 hp) i (i + 1) (by simp; omega) (by simp; omega) (by omega))
    have hle12 : w (p.edges[i + 2]'(by simp; omega)) ≤ w (p.edges[i + 1]'(by simp; omega)) :=
      edgeBefore_weight_le ho
        ((List.pairwise_iff_getElem.1 hp) (i + 1) (i + 2) (by simp; omega) (by simp; omega) (by omega))
    have hne01 : p.edges[i + 1]'(by simp; omega) ≠ p.edges[i]'(by simp; omega) :=
      edgeBefore_ne ho
        ((List.pairwise_iff_getElem.1 hp) i (i + 1) (by simp; omega) (by simp; omega) (by omega))
    have hne12 : p.edges[i + 2]'(by simp; omega) ≠ p.edges[i + 1]'(by simp; omega) :=
      edgeBefore_ne ho
        ((List.pairwise_iff_getElem.1 hp) (i + 1) (i + 2) (by simp; omega) (by simp; omega) (by omega))
    -- Express the 3 consecutive edges in terms of `p.getVert`
    have he0 : p.edges[i]'(by simp; omega) = s(p.getVert i, p.getVert (i + 1)) :=
      SimpleGraph.Walk.getElem_edges (p := p) (by simp; omega)
    have he1 : p.edges[i + 1]'(by simp; omega) = s(p.getVert (i + 1), p.getVert (i + 2)) :=
      SimpleGraph.Walk.getElem_edges (p := p) (by simp; omega)
    have he2 : p.edges[i + 2]'(by simp; omega) = s(p.getVert (i + 2), p.getVert (i + 3)) :=
      SimpleGraph.Walk.getElem_edges (p := p) (by simp; omega)
    have ha0 : G.Adj (p.getVert i) (p.getVert (i + 1)) :=
      SimpleGraph.Walk.adj_getVert_succ p (by omega)
    have ha1 : G.Adj (p.getVert (i + 1)) (p.getVert (i + 2)) :=
      SimpleGraph.Walk.adj_getVert_succ p (by omega)
    have ha2 : G.Adj (p.getVert (i + 2)) (p.getVert (i + 3)) :=
      SimpleGraph.Walk.adj_getVert_succ p (by omega)
    have hv02 : p.getVert i ≠ p.getVert (i + 2) := by
      intro h
      apply hne01
      rw [he0, he1, h, Sym2.eq_swap]
    have hv13 : p.getVert (i + 3) ≠ p.getVert (i + 1) := by
      intro h
      apply hne12
      rw [he1, he2, h, Sym2.eq_swap]
    by_contra hnotlt
    have heq : w (p.edges[i + 1]'(by simp; omega)) = w (p.edges[i]'(by simp; omega)) := by omega
    rw [he0, he1] at heq
    have hgt := pr_F1 hb h4 hw1 hpr
      (x := p.getVert (i + 1)) (y := p.getVert (i + 2)) (y' := p.getVert i) (z := p.getVert (i + 3))
      ha1 ha0.symm hv02.symm (by rw [Sym2.eq_swap (a := p.getVert (i + 1)), ← heq]) ha2 hv13
    rw [he1, he2] at hle12
    omega
  -- By induction on `i < p.length - 1`, `w(es[i]) + i ≤ w(es[0])`
  have hind : ∀ i, ∀ hi : i + 1 < p.length,
      w (p.edges[i]'(by simp; omega)) + i ≤ w (p.edges[0]'(by simp; omega)) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hstrict j (by omega)
      omega
  have hlast := hind (p.length - 2) (by omega)
  have h0_le : w (p.edges[0]'(by simp; omega)) ≤ k := by
    rw [SimpleGraph.Walk.getElem_edges (p := p) (by simp; omega)]
    exact (hw _ _ (SimpleGraph.Walk.adj_getVert_succ p (by omega))).2
  have hl_ge : 1 ≤ w (p.edges[p.length - 2]'(by simp; omega)) := by
    rw [SimpleGraph.Walk.getElem_edges (p := p) (by simp; omega)]
    exact (hw _ _ (SimpleGraph.Walk.adj_getVert_succ p (by omega))).1
  omega

/-- Lemma 4 (locality): complete statement matching `Challenge.lean`. -/
theorem lemma4_locality_aux {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (side : V → Bool) (k : ℕ) (hb : IsBip G side) (h4 : C4Free G) (w : Sym2 V → ℕ)
    (hw : IntoK G w k) (hpr : SatisfiesPR G w) (order : List (V × V))
    (ho : IsEdgeOrder G side w order) (x : V) :
    (∀ (H : SimpleGraph V) (orderH : List (V × V)),
      H ≤ G → DescLastEdges G order x ⊆ H.edgeSet → IsRestrictedOrder H order orderH →
        buildLabeling w orderH x = buildLabeling w order x) ∧
    (∀ (e : Sym2 V) (i : ℕ), (e, i) ∈ buildLabeling w order x → e ∈ DescLastEdges G order x) ∧
    (∀ (y : V) (p : G.Walk x y), IsDescending order p → p.length ≤ k + 1) := by
  have hw_end : ∃ p : G.Walk x x, IsDescending order p ∧
      ∀ e ∈ p.edges, ∃ idx : Fin order.length, order.length ≤ idx.1 ∧
        s((order.get idx).1, (order.get idx).2) = e :=
    ⟨.nil, List.Pairwise.nil, fun _ h => by cases h⟩
  obtain ⟨hA, hB⟩ := lemma4_ab_prefix ho x order.length le_rfl x hw_end
  rw [List.take_length] at hA hB
  refine ⟨?_, hB, fun y p hp => descending_walk_length_le hb h4 hw hpr ho p hp⟩
  intro H orderH hHG hDH hrest
  classical
  have hfilt_eq : orderH = order.filter (fun e => decide (H.Adj e.1 e.2)) :=
    sublist_eq_filter_of_nodup _ ho.2.2.1 hrest.1 (fun e => by
      simp [hrest.2 e])
  rw [hfilt_eq]
  exact hA H hHG hDH

end ReadabilityFixedKBipartiteReduction
