/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityFixedKBipartiteReduction.Locality

set_option autoImplicit false

/-! Theorem A (girth `≥ 6k + 6` or forest) and Proposition A' (girth `≥ 4k + 6` or forest). -/

@[expose] public section

namespace ReadabilityFixedKBipartiteReduction

/-! ## Existence of an admissible edge order and encoding `Sym2 V × ℕ ↪ ℕ` -/

/-- Every finite bipartite graph with any weighting `w` admits an admissible processing order
`order` (`IsEdgeOrder G side w order`). -/
theorem exists_edgeOrder {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (w : Sym2 V → ℕ) : ∃ order : List (V × V), IsEdgeOrder G side w order := by
  classical
  let raw : List (V × V) :=
    (Finset.univ.filter fun p : V × V => side p.1 = false ∧ side p.2 = true ∧ G.Adj p.1 p.2).toList
  let order : List (V × V) := raw.mergeSort (fun e₁ e₂ => decide (w s(e₁.1, e₁.2) ≤ w s(e₂.1, e₂.2)))
  have hperm : order.Perm raw := List.mergeSort_perm raw _
  have hmem_iff : ∀ e, e ∈ order ↔ side e.1 = false ∧ side e.2 = true ∧ G.Adj e.1 e.2 := by
    intro e
    rw [hperm.mem_iff]
    simp [raw]
  refine ⟨order, ?_, ?_, ?_, ?_⟩
  · intro e he; exact (hmem_iff e).1 he
  · intro u v hu hv huv; exact (hmem_iff (u, v)).2 ⟨hu, hv, huv⟩
  · exact hperm.nodup_iff.2 (Finset.nodup_toList _)
  · have hsorted := List.pairwise_mergeSort
      (le := fun e₁ e₂ : V × V => decide (w s(e₁.1, e₁.2) ≤ w s(e₂.1, e₂.2)))
      (by intro a b c h1 h2; simp only [decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h1 h2)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      raw
    exact hsorted.imp (fun h => by simpa only [decide_eq_true_eq] using h)

/-- An explicit injection `Sym2 V × ℕ → ℕ` for any finite `V`. -/
theorem exists_sym2_nat_inj {V : Type*} [Fintype V] :
    ∃ f : Sym2 V × ℕ → ℕ, Function.Injective f := by
  let n : ℕ := Fintype.card (Sym2 V)
  let e : Sym2 V ≃ Fin n := Fintype.equivFin (Sym2 V)
  refine ⟨fun p => (n + 1) * p.2 + (e p.1).1, ?_⟩
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  dsimp only at h
  have h1 : (e a₁).1 < n + 1 := Nat.lt_succ_of_lt (e a₁).2
  have h2 : (e a₂).1 < n + 1 := Nat.lt_succ_of_lt (e a₂).2
  have hdiv := congrArg (· / (n + 1)) h
  have hmod := congrArg (· % (n + 1)) h
  rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, add_zero, add_zero] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
  exact Prod.ext (e.injective (Fin.ext hmod)) hdiv

/-! ## Descending-edge subgraph `descGraph` and acyclicity of `descGraph u ⊔ descGraph v` -/

/-- The subgraph of `G` whose edges are `DescLastEdges G order x`. -/
def descGraph {V : Type*} (G : SimpleGraph V) (order : List (V × V)) (x : V) : SimpleGraph V :=
  SimpleGraph.fromRel fun a b => s(a, b) ∈ DescLastEdges G order x

theorem descGraph_le {V : Type*} (G : SimpleGraph V) (order : List (V × V)) (x : V) :
    descGraph G order x ≤ G := by
  intro a b hab
  rw [descGraph, SimpleGraph.fromRel_adj] at hab
  rcases hab.2 with h | h
  · rcases h with ⟨y, p, _, hlast⟩
    exact SimpleGraph.Walk.edges_subset_edgeSet p (List.mem_of_getLast? hlast)
  · rcases h with ⟨y, p, _, hlast⟩
    rw [Sym2.eq_swap] at hlast
    exact SimpleGraph.Walk.edges_subset_edgeSet p (List.mem_of_getLast? hlast)

theorem descGraph_adj_iff {V : Type*} (G : SimpleGraph V) (order : List (V × V)) (x a b : V) :
    (descGraph G order x).Adj a b ↔ s(a, b) ∈ DescLastEdges G order x := by
  rw [descGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rwa [Sym2.eq_swap] at h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rcases h with ⟨y, p, _, hlast⟩
    have hadj : G.Adj a b := SimpleGraph.Walk.edges_subset_edgeSet p (List.mem_of_getLast? hlast)
    exact hadj.ne

/-- Every prefix of a descending walk is descending. -/
theorem isDescending_take {V : Type*} {G : SimpleGraph V} {order : List (V × V)}
    {x y : V} (p : G.Walk x y) (hp : IsDescending order p) (n : ℕ) :
    IsDescending order (p.take n) := by
  rw [IsDescending, SimpleGraph.Walk.edges_take]
  exact hp.sublist (List.take_sublist n p.edges)

/-- Every edge of a descending walk starting at `x` lies in `descGraph G order x`. -/
theorem descending_edges_in_descGraph {V : Type*} {G : SimpleGraph V} {order : List (V × V)}
    {x y : V} (p : G.Walk x y) (hp : IsDescending order p) :
    ∀ e ∈ p.edges, e ∈ (descGraph G order x).edgeSet := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hilt : i < p.length := by simpa using hi
  have htake_desc : IsDescending order (p.take (i + 1)) := isDescending_take p hp (i + 1)
  have htake_edges : (p.take (i + 1)).edges = p.edges.take (i + 1) :=
    SimpleGraph.Walk.edges_take p (i + 1)
  have hlast : (p.take (i + 1)).edges.getLast? = some (p.edges[i]'hi) := by
    rw [htake_edges, List.take_succ_eq_append_getElem hi,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  have hmemD : p.edges[i]'hi ∈ DescLastEdges G order x :=
    ⟨p.getVert (i + 1), p.take (i + 1), htake_desc, hlast⟩
  rw [SimpleGraph.Walk.getElem_edges (p := p) hi] at hmemD ⊢
  exact (descGraph_adj_iff G order x _ _).2 hmemD

private theorem getVert_transfer_eq {V : Type*} {G H : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (hp : ∀ e ∈ p.edges, e ∈ H.edgeSet) (n : ℕ),
      (p.transfer H hp).getVert n = p.getVert n
  | _, _, .nil, _, _ => rfl
  | _, _, .cons _ _q, _hp, 0 => rfl
  | _, _, .cons _ q, hp, n + 1 =>
    getVert_transfer_eq q (fun e he => hp e (List.mem_cons_of_mem _ he)) n

private theorem walk_cons_of_length_pos {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), 0 < p.length →
      ∃ w, ∃ h : G.Adj u w, ∃ q : G.Walk w v, p = .cons h q
  | _, _, .nil, h => by simp at h
  | _, _, .cons h q, _ => ⟨_, h, q, rfl⟩

/-- Every vertex incident to an edge of `descGraph G order x` is joined to `x` inside
`descGraph G order x` by a walk of length at most `k + 1`. -/
theorem descGraph_walk_to_root {V : Type*} {G : SimpleGraph V} {side : V → Bool} {k : ℕ}
    (hb : IsBip G side) (h4 : C4Free G) {w : Sym2 V → ℕ}
    (hw : IntoK G w k) (hpr : SatisfiesPR G w)
    {order : List (V × V)} (ho : IsEdgeOrder G side w order)
    {x a b : V} (hab : (descGraph G order x).Adj a b) :
    ∃ p : (descGraph G order x).Walk x a, p.length ≤ k + 1 := by
  have hmemD : s(a, b) ∈ DescLastEdges G order x := (descGraph_adj_iff G order x a b).1 hab
  rcases hmemD with ⟨y, p, hp_desc, hlast⟩
  have hp_len : p.length ≤ k + 1 := descending_walk_length_le hb h4 hw hpr ho p hp_desc
  have hp_tr : ∀ e ∈ p.edges, e ∈ (descGraph G order x).edgeSet :=
    descending_edges_in_descGraph p hp_desc
  set p' : (descGraph G order x).Walk x y := p.transfer (descGraph G order x) hp_tr
  have hp'_len : p'.length = p.length := SimpleGraph.Walk.length_transfer p hp_tr
  have hne_edges : p.edges ≠ [] := by intro h; rw [h] at hlast; simp at hlast
  have hp_pos : 0 < p.length := by
    have : 0 < p.edges.length := List.length_pos_of_ne_nil hne_edges
    simpa using this
  have hlast_eq : p.edges[p.length - 1]'(by simp; omega) = s(a, b) := by
    have h1 : p.edges.getLast? = some (p.edges[p.edges.length - 1]'(by simp; omega)) := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)]
    rw [h1] at hlast
    have h2 := Option.some.inj hlast
    simpa using h2
  rw [SimpleGraph.Walk.getElem_edges (p := p) (by simp; omega)] at hlast_eq
  have hgv_last : p.getVert p.length = y := SimpleGraph.Walk.getVert_length p
  have hgv_eq : p.getVert (p.length - 1 + 1) = y := by
    rw [show p.length - 1 + 1 = p.length by omega]; exact hgv_last
  rw [hgv_eq] at hlast_eq
  rcases Sym2.eq_iff.1 hlast_eq with ⟨ha_eq, _⟩ | ⟨_, ha_eq⟩
  · -- `a = p.getVert (p.length - 1)`
    have hgv_tr : p'.getVert (p.length - 1) = p.getVert (p.length - 1) :=
      getVert_transfer_eq p hp_tr (p.length - 1)
    let q := p'.take (p.length - 1)
    have hq_end : p'.getVert (p.length - 1) = a := hgv_tr.trans ha_eq
    refine ⟨q.copy rfl hq_end, ?_⟩
    simp [q, SimpleGraph.Walk.take_length, hp'_len]; omega
  · -- `a = y`
    exact ⟨p'.copy rfl ha_eq, by simp [hp'_len, hp_len]⟩

/-- `descGraph G order x` is acyclic whenever `((4 * k + 6 : ℕ) : ℕ∞) ≤ G.egirth`. -/
theorem descGraph_isAcyclic {V : Type*} {G : SimpleGraph V} {side : V → Bool} {k : ℕ}
    (hb : IsBip G side) (h4 : C4Free G) {w : Sym2 V → ℕ}
    (hw : IntoK G w k) (hpr : SatisfiesPR G w)
    {order : List (V × V)} (ho : IsEdgeOrder G side w order)
    (hg : ((4 * k + 6 : ℕ) : ℕ∞) ≤ G.egirth) (x : V) :
    (descGraph G order x).IsAcyclic := by
  classical
  set T := descGraph G order x
  set S : Set V := {z | T.Reachable x z}
  set Ts := T.induce S
  -- Every vertex in `S` has `Ts.edist ⟨x, _⟩ z ≤ k + 1`
  have hroot_mem : x ∈ S := SimpleGraph.Reachable.refl x
  have hedist_root : ∀ z : S, Ts.edist ⟨x, hroot_mem⟩ z ≤ (k + 1 : ℕ) := by
    rintro ⟨z, hz⟩
    by_cases hzx : z = x
    · subst hzx
      simp
    · have hz_mem : z ∈ S := hz
      obtain ⟨w0⟩ := hz
      have hpos : 0 < w0.length := by
        cases w0 with
        | nil => exact absurd rfl hzx
        | cons _ _ => simp
      have hadj : T.Adj (w0.getVert (w0.length - 1)) z := by
        have h := SimpleGraph.Walk.adj_getVert_succ w0 (by omega : w0.length - 1 < w0.length)
        have hlen : w0.length - 1 + 1 = w0.length := by omega
        rwa [hlen, SimpleGraph.Walk.getVert_length] at h
      obtain ⟨p, hplen⟩ := descGraph_walk_to_root hb h4 hw hpr ho hadj.symm
      -- Lift `p : T.Walk x z` into `Ts`
      have hmem_S : ∀ v ∈ p.support, v ∈ S := fun v hv =>
        ⟨p.takeUntil v hv⟩
      let pS : Ts.Walk ⟨x, hroot_mem⟩ ⟨z, hz_mem⟩ := p.induce S hmem_S
      have hle1 : Ts.edist ⟨x, hroot_mem⟩ ⟨z, hz_mem⟩ ≤ pS.length := SimpleGraph.edist_le pS
      have hplenS : pS.length = p.length := by
        have hm := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.map_induce p hmem_S)
        rw [SimpleGraph.Walk.length_map] at hm
        exact hm
      rw [hplenS] at hle1
      exact le_trans hle1 (by exact_mod_cast hplen)
  have hediam : Ts.ediam ≤ ((2 * k + 2 : ℕ) : ℕ∞) := by
    rw [SimpleGraph.ediam_le_iff]
    intro a b
    calc Ts.edist a b
        ≤ Ts.edist a ⟨x, hroot_mem⟩ + Ts.edist ⟨x, hroot_mem⟩ b := SimpleGraph.edist_triangle
      _ = Ts.edist ⟨x, hroot_mem⟩ a + Ts.edist ⟨x, hroot_mem⟩ b := by rw [SimpleGraph.edist_comm]
      _ ≤ (k + 1 : ℕ) + (k + 1 : ℕ) := add_le_add (hedist_root a) (hedist_root b)
      _ = ((2 * k + 2 : ℕ) : ℕ∞) := by norm_cast; omega
  have hTs_acyc : Ts.IsAcyclic := by
    by_contra hnot
    have h1 := SimpleGraph.egirth_le_two_mul_ediam_add_one hnot
    have hsub : SimpleGraph.IsContained Ts G :=
      ⟨⟨⟨Subtype.val, fun h => descGraph_le G order x h⟩, Subtype.val_injective⟩⟩
    have h2 : G.egirth ≤ Ts.egirth := SimpleGraph.IsContained.egirth_le hsub
    have h3 : Ts.egirth ≤ ((4 * k + 5 : ℕ) : ℕ∞) := by
      calc Ts.egirth
          ≤ 2 * Ts.ediam + 1 := h1
        _ ≤ 2 * ((2 * k + 2 : ℕ) : ℕ∞) + 1 := by gcongr
        _ = ((4 * k + 5 : ℕ) : ℕ∞) := by norm_cast; omega
    have h4' : ((4 * k + 6 : ℕ) : ℕ∞) ≤ ((4 * k + 5 : ℕ) : ℕ∞) :=
      le_trans hg (le_trans h2 h3)
    have h4'' : 4 * k + 6 ≤ 4 * k + 5 := by exact_mod_cast h4'
    omega
  intro v c hc
  have hpos : 0 < c.length := by have := hc.three_le_length; omega
  have hadj0 : T.Adj v (c.getVert 1) := by
    have := SimpleGraph.Walk.adj_getVert_succ c hpos
    simpa using this
  obtain ⟨pv, _⟩ := descGraph_walk_to_root hb h4 hw hpr ho hadj0
  have hvS : v ∈ S := ⟨pv⟩
  have hmem_S : ∀ z ∈ c.support, z ∈ S := fun z hz =>
    ⟨pv.append (c.takeUntil z hz)⟩
  have hmap_eq : (c.induce S hmem_S).map (SimpleGraph.Embedding.induce S).toHom = c :=
    SimpleGraph.Walk.map_induce c hmem_S
  have hcS : (c.induce S hmem_S).IsCycle := by
    refine
      { edges_nodup := ?_
        ne_nil := ?_
        support_nodup := ?_ }
    · have hnd : ((c.induce S hmem_S).edges.map (Sym2.map Subtype.val)).Nodup := by
        have he := congrArg SimpleGraph.Walk.edges hmap_eq
        rw [SimpleGraph.Walk.edges_map] at he
        change List.map (Sym2.map Subtype.val) (c.induce S hmem_S).edges = c.edges at he
        rw [he]
        exact hc.edges_nodup
      exact List.Nodup.of_map _ hnd
    · intro hnil
      have := congrArg SimpleGraph.Walk.length hmap_eq
      rw [SimpleGraph.Walk.length_map, hnil] at this
      simp at this; omega
    · have hnd : ((c.induce S hmem_S).support.tail.map Subtype.val).Nodup := by
        have hs := congrArg SimpleGraph.Walk.support hmap_eq
        rw [SimpleGraph.Walk.support_map] at hs
        change List.map Subtype.val (c.induce S hmem_S).support = c.support at hs
        have hst := congrArg List.tail hs
        rw [← List.map_tail] at hst
        rw [hst]
        exact hc.support_nodup
      exact List.Nodup.of_map _ hnd
  exact hTs_acyc _ hcS

/-- Cyclic transition helper: on a list of length `L ≥ 1` with one `true` and one `false`,
there exists `i < L` with `P i = true` and `P ((i + 1) % L) = false`. -/
private theorem exists_cyclic_transition {L : ℕ} (hL : 0 < L) (P : ℕ → Prop) [DecidablePred P]
    (ht : ∃ i < L, P i) (hf : ∃ j < L, ¬P j) :
    ∃ i < L, P i ∧ ¬P ((i + 1) % L) := by
  by_contra hno
  push Not at hno
  rcases ht with ⟨i₀, hi₀, hPi₀⟩
  have hall : ∀ d : ℕ, P ((i₀ + d) % L) := by
    intro d
    induction d with
    | zero => simpa [Nat.mod_eq_of_lt hi₀] using hPi₀
    | succ d ih =>
      have hlt : (i₀ + d) % L < L := Nat.mod_lt _ hL
      have hnext := hno ((i₀ + d) % L) hlt ih
      have hmod : ((i₀ + d) % L + 1) % L = (i₀ + (d + 1)) % L := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rwa [hmod] at hnext
  rcases hf with ⟨j, hj, hnj⟩
  have hd : (i₀ + (j + L - i₀)) % L = j := by
    rw [show i₀ + (j + L - i₀) = j + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have hPj := hall (j + L - i₀)
  rw [hd] at hPj
  exact hnj hPj

/-- The union `descGraph G order u ⊔ descGraph G order v` is acyclic whenever
`((4 * k + 6 : ℕ) : ℕ∞) ≤ G.egirth`. -/
theorem descGraph_sup_isAcyclic {V : Type*} {G : SimpleGraph V} {side : V → Bool} {k : ℕ}
    (hb : IsBip G side) (h4 : C4Free G) {w : Sym2 V → ℕ}
    (hw : IntoK G w k) (hpr : SatisfiesPR G w)
    {order : List (V × V)} (ho : IsEdgeOrder G side w order)
    (hg : ((4 * k + 6 : ℕ) : ℕ∞) ≤ G.egirth) (u v : V) :
    (descGraph G order u ⊔ descGraph G order v).IsAcyclic := by
  classical
  set Tu := descGraph G order u
  set Tv := descGraph G order v
  set H := Tu ⊔ Tv
  have hTu_acyc : Tu.IsAcyclic := descGraph_isAcyclic hb h4 hw hpr ho hg u
  have hTv_acyc : Tv.IsAcyclic := descGraph_isAcyclic hb h4 hw hpr ho hg v
  have hTu_le : Tu ≤ G := descGraph_le G order u
  have hTv_le : Tv ≤ G := descGraph_le G order v
  intro w0 c hc
  -- Every edge of `c` is in `Tu` or `Tv`; `c` cannot lie wholly in `Tu` or wholly in `Tv`
  have hex_not_Tv : ∃ e ∈ c.edges, e ∉ Tv.edgeSet := by
    by_contra hall
    push Not at hall
    exact hTv_acyc _ (hc.transfer hall)
  have hex_in_Tv : ∃ e ∈ c.edges, e ∈ Tv.edgeSet := by
    by_contra hnone
    push Not at hnone
    have hall_Tu : ∀ e ∈ c.edges, e ∈ Tu.edgeSet := by
      intro e he
      have hH : e ∈ H.edgeSet := SimpleGraph.Walk.edges_subset_edgeSet c he
      cases e using Sym2.ind with
      | _ x y =>
        rcases hH with h1 | h2
        · exact h1
        · exact absurd h2 (hnone s(x, y) he)
    exact hTu_acyc _ (hc.transfer hall_Tu)
  set L := c.length
  have hL3 : 3 ≤ L := hc.three_le_length
  have hLpos : 0 < L := by omega
  have hcedges_len : c.edges.length = L := SimpleGraph.Walk.length_edges c
  let P : ℕ → Prop := fun i => ∃ hi : i < c.edges.length, c.edges[i]'hi ∈ Tv.edgeSet
  have hPt : ∃ i < L, P i := by
    rcases hex_in_Tv with ⟨e, he, hev⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact ⟨i, by omega, hi, hev⟩
  have hPf : ∃ j < L, ¬P j := by
    rcases hex_not_Tv with ⟨e, he, hnev⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    exact ⟨j, by omega, fun ⟨_, hv'⟩ => hnev hv'⟩
  obtain ⟨i, hiL, ⟨hi_len, hi_Tv⟩, hnext_not_Tv⟩ := exists_cyclic_transition hLpos P hPt hPf
  -- Vertex `a := c.getVert ((i + 1) % L)` is incident to edge `i` (in `Tv`) and edge `(i+1)%L` (∉ `Tv`)
  set idx := (i + 1) % L
  have hidx_lt : idx < L := Nat.mod_lt _ hLpos
  have hidx_len : idx < c.edges.length := by omega
  have hidx_not_Tv : c.edges[idx]'hidx_len ∉ Tv.edgeSet := fun h => hnext_not_Tv ⟨hidx_len, h⟩
  set a : V := c.getVert idx
  have ha_mem : a ∈ c.support := SimpleGraph.Walk.getVert_mem_support c idx
  -- Show `a` is incident to an edge of `Tv` (namely `c.edges[i]`)
  have ha_inc_Tv : ∃ z, Tv.Adj a z := by
    have hei := SimpleGraph.Walk.getElem_edges (p := c) hi_len
    rw [hei] at hi_Tv
    have heq_a : c.getVert (i + 1) = a := by
      by_cases hlast : i + 1 = L
      · have hidx0 : idx = 0 := by simp [idx, hlast]
        rw [hlast, SimpleGraph.Walk.getVert_length, show a = c.getVert 0 by dsimp only [a]; rw [hidx0],
          SimpleGraph.Walk.getVert_zero]
      · have hidx_eq : idx = i + 1 := Nat.mod_eq_of_lt (by omega)
        simp [a, hidx_eq]
    rw [heq_a] at hi_Tv
    exact ⟨c.getVert i, hi_Tv.symm⟩
  -- Rotate `c` to start at `a`
  set cr : H.Walk a a := c.rotate a ha_mem
  have hcr_cyc : cr.IsCycle := (SimpleGraph.Walk.isCycle_rotate ha_mem).2 hc
  have hcr_len : cr.length = L := SimpleGraph.Walk.length_rotate c a ha_mem
  have hcr_edges_len : cr.edges.length = L := by rw [SimpleGraph.Walk.length_edges, hcr_len]
  -- The edge `c.edges[idx]` is incident to `a` and belongs to `cr.edges`!
  have hidx_mem_cr : c.edges[idx]'hidx_len ∈ cr.edges :=
    (SimpleGraph.Walk.rotate_edges c a ha_mem).perm.mem_iff.2 (List.getElem_mem hidx_len)
  have hidx_eq_a : c.edges[idx]'hidx_len = s(a, c.getVert (idx + 1)) :=
    SimpleGraph.Walk.getElem_edges (p := c) hidx_len
  -- Since `cr` is a cycle at `a`, any edge of `cr` containing `a` is either `cr.edges[0]` or `cr.edges[L-1]`
  have hcr_edge_at_a : ∀ j (hj : j < cr.edges.length), a ∈ cr.edges[j]'hj →
      j = 0 ∨ j = L - 1 := by
    intro j hj hamem
    rw [SimpleGraph.Walk.getElem_edges (p := cr) hj] at hamem
    simp only [Sym2.mem_iff] at hamem
    have hnd : cr.support.tail.Nodup := hcr_cyc.support_nodup
    have hsup_len : cr.support.length = L + 1 := by rw [SimpleGraph.Walk.length_support, hcr_len]
    have htail_len : cr.support.tail.length = L := by simp [hsup_len]
    have hget_sup : ∀ m (hm : m ≤ L), cr.support[m]'(by omega) = cr.getVert m := fun m hm =>
      (SimpleGraph.Walk.getVert_eq_support_getElem cr (by omega)).symm
    have hget_tail : ∀ m (hm : m < L), cr.support.tail[m]'(by omega) = cr.getVert (m + 1) := by
      intro m hm
      rw [List.getElem_tail, hget_sup (m + 1) (by omega)]
    have ha_end : cr.getVert L = a := by rw [← hcr_len]; exact SimpleGraph.Walk.getVert_length cr
    rcases hamem with h1 | h2
    · by_cases hj0 : j = 0
      · exact Or.inl hj0
      · exfalso
        have h_eq : cr.support.tail[j - 1]'(by omega) = cr.support.tail[L - 1]'(by omega) := by
          rw [hget_tail (j - 1) (by omega), hget_tail (L - 1) (by omega),
            show j - 1 + 1 = j by omega, show L - 1 + 1 = L by omega, ha_end]
          exact h1.symm
        have hinj := (List.Nodup.getElem_inj_iff hnd).1 h_eq
        omega
    · have h_eq : cr.support.tail[j]'(by omega) = cr.support.tail[L - 1]'(by omega) := by
        rw [hget_tail j (by omega), hget_tail (L - 1) (by omega),
          show L - 1 + 1 = L by omega, ha_end]
        exact h2.symm
      have hinj := (List.Nodup.getElem_inj_iff hnd).1 h_eq
      exact Or.inr hinj
  -- So `cr` (or `cr.reverse`) has its first edge `∉ Tv` and some edge `∈ Tv`!
  obtain ⟨j0, hj0, hj0_eq⟩ := List.getElem_of_mem hidx_mem_cr
  have hj0_case : j0 = 0 ∨ j0 = L - 1 :=
    hcr_edge_at_a j0 hj0 (by rw [hj0_eq, hidx_eq_a]; simp)
  -- Orient `c' : H.Walk a a` so `c'.edges[0] ∉ Tv.edgeSet`
  have hex_oriented : ∃ c' : H.Walk a a, c'.IsCycle ∧ ∃ hlen : c'.length = L,
      c'.edges[0]'(by rw [SimpleGraph.Walk.length_edges, hlen]; omega) ∉ Tv.edgeSet ∧
      ∃ e ∈ c'.edges, e ∈ Tv.edgeSet := by
    rcases hj0_case with rfl | rfl
    · refine ⟨cr, hcr_cyc, hcr_len, ?_, ?_⟩
      · rw [hj0_eq]; exact hidx_not_Tv
      · rcases hex_in_Tv with ⟨e, he, hev⟩
        exact ⟨e, (SimpleGraph.Walk.rotate_edges c a ha_mem).perm.mem_iff.2 he, hev⟩
    · refine ⟨cr.reverse, hcr_cyc.reverse, by simp [hcr_len], ?_, ?_⟩
      · have hrev_edges : cr.reverse.edges = cr.edges.reverse := SimpleGraph.Walk.edges_reverse cr
        have h0eq : cr.reverse.edges[0]'(by simp [SimpleGraph.Walk.length_edges, hcr_len]; omega) =
            cr.edges[L - 1]'hj0 := by
          simp only [hrev_edges, List.getElem_reverse, hcr_edges_len, Nat.sub_zero]
        rw [h0eq, hj0_eq]
        exact hidx_not_Tv
      · rcases hex_in_Tv with ⟨e, he, hev⟩
        have hmem_cr := (SimpleGraph.Walk.rotate_edges c a ha_mem).perm.mem_iff.2 he
        exact ⟨e, by rw [SimpleGraph.Walk.edges_reverse]; exact List.mem_reverse.2 hmem_cr, hev⟩
  obtain ⟨c', hc'_cyc, hc'_len, hc'0_not_Tv, hex_Tv'⟩ := hex_oriented
  have hc'_edges_len : c'.edges.length = L := by rw [SimpleGraph.Walk.length_edges, hc'_len]
  -- Pick the LEAST `j < L` such that `c'.edges[j] ∈ Tv.edgeSet` (must have `1 ≤ j < L`)
  set Jset := (Finset.range L).filter fun j =>
    ∃ hj : j < c'.edges.length, c'.edges[j]'hj ∈ Tv.edgeSet
  have hJne : Jset.Nonempty := by
    rcases hex_Tv' with ⟨e, he, hev⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hj, hev⟩⟩
  let j := Jset.min' hJne
  have hj_mem := Finset.mem_filter.1 (Finset.min'_mem Jset hJne)
  have hj_lt : j < L := Finset.mem_range.1 hj_mem.1
  obtain ⟨hj_len, hj_Tv⟩ := hj_mem.2
  have hj_pos : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    have hTv0 : c'.edges[0]'(by omega) ∈ Tv.edgeSet := by
      simpa only [show Jset.min' hJne = 0 from hj0] using hj_Tv
    exact hc'0_not_Tv hTv0
  have hlt_not_Tv : ∀ m, m < j → ∀ (hm : m < c'.edges.length), c'.edges[m]'hm ∉ Tv.edgeSet := by
    intro m hm hm_len hm_Tv
    have hmJ : m ∈ Jset := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hm_len, hm_Tv⟩
    have hjm := Finset.min'_le Jset m hmJ
    omega
  -- `p₁ := c'.take j` is a path in `Tu` from `a` to `b := c'.getVert j` of length `j ≥ 1`
  set b : V := c'.getVert j
  set p₁ : H.Walk a b := c'.take j
  have hp₁_path : p₁.IsPath := hc'_cyc.isPath_take (by omega)
  have hp₁_len : p₁.length = j := by simp [p₁, SimpleGraph.Walk.take_length, hc'_len]; omega
  have hp₁_Tu : ∀ e ∈ p₁.edges, e ∈ Tu.edgeSet := by
    intro e he
    have he_take : e ∈ c'.edges.take j := by rwa [SimpleGraph.Walk.edges_take] at he
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem he_take
    have hmlt : m < j := by
      have : (c'.edges.take j).length = j := List.length_take_of_le (by omega)
      omega
    have hget : (c'.edges.take j)[m]'hm = c'.edges[m]'(by omega) := List.getElem_take
    rw [hget]
    have hnotTv := hlt_not_Tv m hmlt (by omega)
    have hH : c'.edges[m]'(by omega) ∈ H.edgeSet :=
      SimpleGraph.Walk.edges_subset_edgeSet c' (List.getElem_mem _)
    generalize heq : c'.edges[m]'(by omega) = e0 at hnotTv hH ⊢
    cases e0 using Sym2.ind with
    | _ x y =>
      rcases hH with h1 | h2
      · exact h1
      · exact absurd h2 hnotTv
  set q₁ : Tu.Walk a b := p₁.transfer Tu hp₁_Tu
  have hq₁_path : q₁.IsPath := hp₁_path.transfer hp₁_Tu
  have hq₁_len : q₁.length = j := by rw [SimpleGraph.Walk.length_transfer, hp₁_len]
  -- Bound `q₁.length ≤ 2 * k + 2` via uniqueness of paths in the tree `Tu`
  have hq₁_le : q₁.length ≤ 2 * k + 2 := by
    -- Both `a` and `b` are incident to edges of `Tu` (the first and last edges of `q₁`)
    have ha_Tu : Tu.Adj a (q₁.getVert 1) := by
      have := SimpleGraph.Walk.adj_getVert_succ q₁ (by omega : 0 < q₁.length)
      simpa using this
    have hb_Tu : Tu.Adj (q₁.getVert (q₁.length - 1)) b := by
      have h := SimpleGraph.Walk.adj_getVert_succ q₁ (by omega : q₁.length - 1 < q₁.length)
      have hlen : q₁.length - 1 + 1 = q₁.length := by omega
      rwa [hlen, SimpleGraph.Walk.getVert_length] at h
    obtain ⟨pa, hpa⟩ := descGraph_walk_to_root hb h4 hw hpr ho ha_Tu
    obtain ⟨pb, hpb⟩ := descGraph_walk_to_root hb h4 hw hpr ho hb_Tu.symm
    let w_ab : Tu.Walk a b := pa.reverse.append pb
    let q_ab : Tu.Path a b := w_ab.toPath
    have huniq : (⟨q₁, hq₁_path⟩ : Tu.Path a b) = q_ab :=
      (hTu_acyc.subsingleton_path a b).elim ⟨q₁, hq₁_path⟩ q_ab
    have hlen_eq : q₁.length = q_ab.1.length := congrArg (fun p : Tu.Path a b => p.1.length) huniq
    have hle_w : q_ab.1.length ≤ w_ab.length := SimpleGraph.Walk.length_bypass_le_length w_ab
    have hw_len : w_ab.length = pa.length + pb.length := by simp [w_ab]
    omega
  -- Both `a` and `b` are incident to edges of `Tv`, giving a walk `p₂ : Tv.Walk b a` of length `≤ 2k + 2`
  have hb_inc_Tv : ∃ z, Tv.Adj b z := by
    rw [SimpleGraph.Walk.getElem_edges (p := c') hj_len] at hj_Tv
    exact ⟨c'.getVert (j + 1), hj_Tv⟩
  obtain ⟨za, hza⟩ := ha_inc_Tv
  obtain ⟨zb, hzb⟩ := hb_inc_Tv
  obtain ⟨pva, hpva⟩ := descGraph_walk_to_root hb h4 hw hpr ho hza
  obtain ⟨pvb, hpvb⟩ := descGraph_walk_to_root hb h4 hw hpr ho hzb
  let p₂ : Tv.Walk b a := pvb.reverse.append pva
  have hp₂_len : p₂.length ≤ 2 * k + 2 := by simp [p₂]; omega
  -- Split `q₁ = .cons h0 q₁'` where `h0 : Tu.Adj a a₁` and `s(a, a₁) ∉ Tv.edgeSet`, `s(a, a₁) ∉ q₁'.edges`
  obtain ⟨a₁, h0, q₁', hq₁_eq⟩ := walk_cons_of_length_pos q₁ (by omega)
  have h0_eq : s(a, a₁) = c'.edges[0]'(by omega) := by
    have h1 : q₁.edges[0]'(by rw [SimpleGraph.Walk.length_edges, hq₁_len]; omega) = s(a, a₁) := by
      simp [hq₁_eq]
    have h2 : q₁.edges = p₁.edges := SimpleGraph.Walk.edges_transfer p₁ hp₁_Tu
    have h3 : p₁.edges = c'.edges.take j := SimpleGraph.Walk.edges_take c' j
    rw [← h1]
    simp [h2, h3]
  have h0_not_Tv : s(a, a₁) ∉ Tv.edgeSet := by rw [h0_eq]; exact hc'0_not_Tv
  have h0_not_q₁' : s(a, a₁) ∉ q₁'.edges := by
    have hnd : q₁.edges.Nodup := hq₁_path.edges_nodup
    rw [hq₁_eq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
    exact hnd.1
  have hq₁'_len : q₁'.length ≤ 2 * k + 1 := by
    rw [hq₁_eq] at hq₁_le; simp at hq₁_le; omega
  let W : G.Walk a₁ a := (q₁'.mapLe hTu_le).append (p₂.mapLe hTv_le)
  have hW_len : W.length ≤ 4 * k + 3 := by simp [W]; omega
  have h0_not_W : s(a, a₁) ∉ W.edges := by
    intro hmem
    simp only [W, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.mapLe,
      SimpleGraph.Walk.edges_map, SimpleGraph.Hom.coe_ofLE, Sym2.map_id,
      List.map_id_fun, id_eq, List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact h0_not_q₁' h1
    · exact h0_not_Tv (SimpleGraph.Walk.edges_subset_edgeSet p₂ h2)
  let Q := W.toPath
  have h0_not_Q : s(a, a₁) ∉ Q.1.edges := fun hm =>
    h0_not_W (SimpleGraph.Walk.edges_toPath_subset_edges W hm)
  have hQ_len : Q.1.length ≤ 4 * k + 3 :=
    le_trans (SimpleGraph.Walk.length_bypass_le_length W) hW_len
  have hcycG : (SimpleGraph.Walk.cons (hTu_le h0) Q.1).IsCycle :=
    { edges_nodup := by
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
        exact ⟨h0_not_Q, Q.2.edges_nodup⟩
      ne_nil := by simp
      support_nodup := by
        rw [SimpleGraph.Walk.support_cons, List.tail_cons]
        exact Q.2.support_nodup }
  have hge_le : G.egirth ≤ ((4 * k + 4 : ℕ) : ℕ∞) := by
    have h1 := hcycG.egirth_le_length
    have h2 : (SimpleGraph.Walk.cons (hTu_le h0) Q.1).length ≤ 4 * k + 4 := by
      simp; omega
    exact le_trans h1 (by exact_mod_cast h2)
  have hbad : ((4 * k + 6 : ℕ) : ℕ∞) ≤ ((4 * k + 4 : ℕ) : ℕ∞) := le_trans hg hge_le
  have hbad' : 4 * k + 6 ≤ 4 * k + 4 := by exact_mod_cast hbad
  omega

/-! ## Proposition A' (girth `≥ 4k + 6`) and Theorem A (girth `≥ 6k + 6`) -/

/-- Proposition A' (smaller girth): for `k ≥ 1` and bipartite `G` of girth `≥ 4k + 6` (or a
forest), `r(G) ≤ k ↔ HasPRWeighting G k`, and every PR weighting into `[k]` is realized by an
exact length-`k` overlap labeling. -/
theorem propA_prime_aux {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (k : ℕ) (hk : 1 ≤ k) (hb : IsBip G side) (hg : ((4 * k + 6 : ℕ) : ℕ∞) ≤ G.egirth) :
    (ReadLe G side k ↔ HasPRWeighting G k) ∧
    (∀ w, IntoK G w k → SatisfiesPR G w →
      ∃ ℓ : V → List ℕ, (∀ x, (ℓ x).length = k) ∧ IsOverlapLabeling G side ℓ ∧
        ∀ u v, side u = false → side v = true → G.Adj u v → ov (ℓ u) (ℓ v) = w s(u, v)) := by
  classical
  have h4 : C4Free G := c4Free_of_egirth_ge (le_trans (by norm_cast; omega) hg)
  have hrealize : ∀ w, IntoK G w k → SatisfiesPR G w →
      ∃ ℓ : V → List ℕ, (∀ x, (ℓ x).length = k) ∧ IsOverlapLabeling G side ℓ ∧
        ∀ u v, side u = false → side v = true → G.Adj u v → ov (ℓ u) (ℓ v) = w s(u, v) := by
    intro w hw hpr
    obtain ⟨order, ho⟩ := exists_edgeOrder G side w
    set ℓs := buildLabeling w order
    have hsym_ov : ∀ u v, side u = false → side v = true →
        (G.Adj u v → ov (ℓs u) (ℓs v) = w s(u, v)) ∧
        (¬G.Adj u v → ov (ℓs u) (ℓs v) = 0) := by
      intro u v hu hv
      set H := descGraph G order u ⊔ descGraph G order v
      have hH_le : H ≤ G := sup_le (descGraph_le G order u) (descGraph_le G order v)
      have hH_acyc : H.IsAcyclic := descGraph_sup_isAcyclic hb h4 hw hpr ho hg u v
      have hH_bip : IsBip H side :=
        ⟨hb.disjoint, fun _ _ h => hb.mem_of_adj (hH_le h)⟩
      have hH_pr : SatisfiesPR H w := satisfiesPR_mono hb h4 hH_le hpr
      have hH_w : IsWeighting H w := fun a b h => (hw a b (hH_le h)).1
      let orderH : List (V × V) := order.filter fun e => decide (H.Adj e.1 e.2)
      have hrest : IsRestrictedOrder H order orderH := by
        refine ⟨List.filter_sublist, fun e => ?_⟩
        simp [orderH]
      have hoH : IsEdgeOrder H side w orderH := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro e he
          have he' := (hrest.2 e).1 he
          exact ⟨(ho.1 e he'.1).1, (ho.1 e he'.1).2.1, he'.2⟩
        · intro a b ha hb hab
          exact (hrest.2 (a, b)).2 ⟨ho.2.1 a b ha hb (hH_le hab), hab⟩
        · exact ho.2.2.1.sublist hrest.1
        · exact ho.2.2.2.sublist hrest.1
      have hDu : DescLastEdges G order u ⊆ H.edgeSet := by
        intro e he
        cases e using Sym2.ind with
        | _ a b => exact Or.inl ((descGraph_adj_iff G order u a b).2 he)
      have hDv : DescLastEdges G order v ⊆ H.edgeSet := by
        intro e he
        cases e using Sym2.ind with
        | _ a b => exact Or.inr ((descGraph_adj_iff G order v a b).2 he)
      have hloc_u := (lemma4_locality_aux G side k hb h4 w hw hpr order ho u).1 H orderH hH_le hDu hrest
      have hloc_v := (lemma4_locality_aux G side k hb h4 w hw hpr order ho v).1 H orderH hH_le hDv hrest
      have hf3 := lemma3_forests_aux H side hH_bip hH_acyc w hH_w hH_pr orderH hoH u v hu hv
      rw [hloc_u, hloc_v] at hf3
      have hadj_iff : H.Adj u v ↔ G.Adj u v := by
        constructor
        · exact fun h => hH_le h
        · intro huv
          left
          rw [descGraph_adj_iff]
          exact ⟨v, .cons huv .nil, by simp [IsDescending], rfl⟩
      rwa [hadj_iff] at hf3
    -- Map `Sym2 V × ℕ` injectively into `ℕ`
    obtain ⟨enc, henc⟩ := exists_sym2_nat_inj (V := V)
    let ℓ0 : V → List ℕ := fun x => (ℓs x).map enc
    have hlen0 : ∀ x, (ℓ0 x).length ≤ k := fun x => by
      simp only [ℓ0, List.length_map]
      exact buildLabeling_length_le hb h4 hw hpr ho x
    have hov0 : ∀ u v, side u = false → side v = true → ov (ℓ0 u) (ℓ0 v) = ov (ℓs u) (ℓs v) :=
      fun u v _ _ => ov_map_injective henc (ℓs u) (ℓs v)
    have hlab0 : IsOverlapLabeling G side ℓ0 := by
      intro u v hu hv
      rw [hov0 u v hu hv]
      have h := hsym_ov u v hu hv
      constructor
      · intro huv
        rw [h.1 huv]
        exact (hw u v huv).1
      · intro hpos
        by_contra hnot
        have h0 := h.2 hnot
        omega
    obtain ⟨ℓ', hlen', hlab', hov'⟩ := lemma1_padding_aux G side k ℓ0 hlen0 hlab0
    refine ⟨ℓ', hlen', hlab', ?_⟩
    intro u v hu hv huv
    rw [hov' u v hu hv, hov0 u v hu hv]
    exact (hsym_ov u v hu hv).1 huv
  refine ⟨⟨?_, ?_⟩, hrealize⟩
  · rintro ⟨L, hLk, ℓ, hlen, hlab⟩
    refine ⟨labelingWeight side ℓ, ?_, lemma2_necessity_aux G side hb ℓ hlab⟩
    intro u v huv
    rcases hb.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simp only [Set.mem_ofPred_eq] at hu hv
      rw [labelingWeight_eq_ov side ℓ hu hv]
      refine ⟨(hlab u v hu hv).1 huv, ?_⟩
      exact le_trans (ov_le_left _ _) (by rw [hlen u]; exact hLk)
    · simp only [Set.mem_ofPred_eq] at hu hv
      rw [labelingWeight_eq_ov_symm side ℓ hu hv]
      refine ⟨(hlab v u hv hu).1 huv.symm, ?_⟩
      exact le_trans (ov_le_left _ _) (by rw [hlen v]; exact hLk)
  · rintro ⟨w, hw, hpr⟩
    obtain ⟨ℓ, hlen, hlab, _⟩ := hrealize w hw hpr
    exact ⟨k, le_rfl, ℓ, hlen, hlab⟩

/-- Theorem A (characterization at girth `≥ 6k + 6`): direct corollary of Proposition A'. -/
theorem theoremA_aux {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (k : ℕ) (hk : 1 ≤ k) (hb : IsBip G side) (hg : ((6 * k + 6 : ℕ) : ℕ∞) ≤ G.egirth) :
    (ReadLe G side k ↔ HasPRWeighting G k) ∧
    (∀ w, IntoK G w k → SatisfiesPR G w →
      ∃ ℓ : V → List ℕ, (∀ x, (ℓ x).length = k) ∧ IsOverlapLabeling G side ℓ ∧
        ∀ u v, side u = false → side v = true → G.Adj u v → ov (ℓ u) (ℓ v) = w s(u, v)) :=
  propA_prime_aux G side k hk hb (le_trans (by norm_cast; omega) hg)

end ReadabilityFixedKBipartiteReduction
