/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityFixedKBipartiteReduction.Exhaustion

set_option autoImplicit false

/-! Blocker forcing and weighting transfer: Lemma G, Lemma C (plus top-edge `K + 1` variant for
Proposition 6.1), and Theorem B (cases B1 `K ≥ 2k - 1` and B2 `(K, k) = (4, 3)`). -/

@[expose] public section

namespace ReadabilityFixedKBipartiteReduction

/-! ## Depth helpers for `ExhaustionTreeVert` and `BlockerVert` -/

theorem exhaustionTreeDepth_eq_zero_of_parent_none :
    ∀ (m : ℕ) (u : ExhaustionTreeVert m),
      exhaustionTreeParent m u = none → exhaustionTreeDepth m u = 0
  | 0, (), _ => rfl
  | _ + 1, none, _ => rfl
  | _ + 1, some _, h => by simp [exhaustionTreeParent] at h

theorem exhaustionTreeDepth_parent_succ :
    ∀ (i : ℕ) (u p : ExhaustionTreeVert i),
      exhaustionTreeParent i u = some p →
      exhaustionTreeDepth i p + 1 = exhaustionTreeDepth i u
  | 0, (), _, h => by simp [exhaustionTreeParent] at h
  | i + 1, none, _, h => by simp [exhaustionTreeParent] at h
  | i + 1, some (j, u), p, h => by
    simp only [exhaustionTreeParent] at h
    have h' := Option.some.inj h
    cases hp : exhaustionTreeParent i u with
    | none =>
      rw [hp] at h'
      simp only [Option.map_none] at h'
      subst h'
      have hu0 := exhaustionTreeDepth_eq_zero_of_parent_none i u hp
      simp [exhaustionTreeDepth, hu0]
    | some q =>
      rw [hp] at h'
      simp only [Option.map_some] at h'
      subst h'
      have ih := exhaustionTreeDepth_parent_succ i u q hp
      simp [exhaustionTreeDepth, ih]

theorem exhaustionTreeDepth_le : ∀ (i : ℕ) (u : ExhaustionTreeVert i),
    exhaustionTreeDepth i u ≤ i
  | 0, () => le_rfl
  | _ + 1, none => Nat.zero_le _
  | i + 1, some (_, u) => Nat.succ_le_succ (exhaustionTreeDepth_le i u)

theorem exhaustionTreeDepth_pos_of_parent_some {i : ℕ} {u p : ExhaustionTreeVert i}
    (h : exhaustionTreeParent i u = some p) : 1 ≤ exhaustionTreeDepth i u := by
  have hd := exhaustionTreeDepth_parent_succ i u p h
  omega

/-- Distance of a vertex of `B_{K,k} + x` from the host vertex `none`. -/
def blockerHostDepth (K k : ℕ) : Option (BlockerVert K k) → ℕ
  | none => 0
  | some (.inl i) => (K - k) - i.1 + 1
  | some (.inr (.inl s)) => (K - k) - s.1 + 2
  | some (.inr (.inr ⟨s, _, u⟩)) => (K - k) - s.1 + 2 + exhaustionTreeDepth (K - s.1) u

theorem blockerParent_depth_succ (K k : ℕ) (c : BlockerVert K k) :
    blockerHostDepth K k (blockerParent K k c) + 1 = blockerHostDepth K k (some c) := by
  cases c with
  | inl i =>
    simp only [blockerParent]
    split_ifs with h
    · simp only [blockerHostDepth]; omega
    · have hi : i.1 = K - k := by omega
      simp [blockerHostDepth, hi]
  | inr c' =>
    cases c' with
    | inl s =>
      simp only [blockerParent, blockerHostDepth, Fin.val_castSucc]
    | inr x =>
      rcases x with ⟨s, j, u⟩
      simp only [blockerParent]
      cases hp : exhaustionTreeParent (K - s.1) u with
      | none =>
        have hu0 := exhaustionTreeDepth_eq_zero_of_parent_none (K - s.1) u hp
        simp [blockerHostDepth, hu0]
      | some p =>
        have ih := exhaustionTreeDepth_parent_succ (K - s.1) u p hp
        simp only [Option.elim_some, blockerHostDepth]
        omega

theorem blockerParent_ne_symm (K k : ℕ) (c₁ c₂ : BlockerVert K k)
    (h : blockerParent K k c₁ = some c₂) : blockerParent K k c₂ ≠ some c₁ := by
  intro h'
  have h1 := blockerParent_depth_succ K k c₁
  have h2 := blockerParent_depth_succ K k c₂
  rw [h] at h1
  rw [h'] at h2
  omega

theorem blockerParent_ne_self (K k : ℕ) (c : BlockerVert K k) :
    blockerParent K k c ≠ some c := by
  intro h
  have h1 := blockerParent_depth_succ K k c
  rw [h] at h1
  omega

/-! ## Bipartition, `C4`-freeness, and attached-blocker witnesses for `attachBlockers` -/

/-- Canonical bipartition of `G' = G + B_{K,k}` extending `side`: flips parity by blocker depth. -/
def attachBip {V : Type*} (side : V → Bool) (K k : ℕ) : V ⊕ V × BlockerVert K k → Bool
  | .inl x => side x
  | .inr (x, c) => xor (side x) (decide (blockerHostDepth K k (some c) % 2 = 1))

theorem attachBlockers_extendsBip {V : Type*} (G : SimpleGraph V) (side : V → Bool)
    (K k : ℕ) (hb : IsBip G side) :
    ExtendsBip G side K k (attachBip side K k) := by
  refine ⟨⟨?_, ?_⟩, fun _ => rfl⟩
  · rw [Set.disjoint_left]
    intro v h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [h1] at h2
    exact Bool.false_ne_true h2
  · intro a b hab
    rw [attachBlockers, SimpleGraph.fromRel_adj] at hab
    have hflip : ∀ (x : V) (c : BlockerVert K k),
        attachBip side K k (.inr (x, c)) ≠
        attachBip side K k ((blockerParent K k c).elim (.inl x) fun p => .inr (x, p)) := by
      intro x c
      have hd := blockerParent_depth_succ K k c
      cases hp : blockerParent K k c with
      | none =>
        have hd0 : blockerHostDepth K k none = 0 := rfl
        rw [hp, hd0] at hd
        have hpar : blockerHostDepth K k (some c) % 2 = 1 := by omega
        simp [attachBip, hpar]
      | some p =>
        rw [hp] at hd
        simp only [Option.elim_some, attachBip]
        have hne : decide (blockerHostDepth K k (some c) % 2 = 1) ≠
            decide (blockerHostDepth K k (some p) % 2 = 1) := by
          by_cases h1 : blockerHostDepth K k (some c) % 2 = 1 <;>
          by_cases h2 : blockerHostDepth K k (some p) % 2 = 1 <;> simp_all <;> omega
        cases side x <;> simp_all
    have hpair : ∀ u v, attachBip side K k u ≠ attachBip side K k v →
        (u ∈ {w | attachBip side K k w = false} ∧ v ∈ {w | attachBip side K k w = true}) ∨
        (u ∈ {w | attachBip side K k w = true} ∧ v ∈ {w | attachBip side K k w = false}) := by
      intro u v hne
      simp only [Set.mem_ofPred_eq]
      cases hu : attachBip side K k u <;> cases hv : attachBip side K k v <;> simp_all
    rcases hab.2 with h | h
    · cases a with
      | inl u =>
        cases b with
        | inl v =>
          rcases hb.mem_of_adj h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
        | inr _ => exact False.elim h
      | inr xc =>
        subst h
        exact hpair _ _ (hflip xc.1 xc.2)
    · cases b with
      | inl u =>
        cases a with
        | inl v =>
          rcases hb.mem_of_adj h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, h1⟩
        | inr _ => exact False.elim h
      | inr xc =>
        subst h
        exact hpair _ _ (hflip xc.1 xc.2).symm

theorem attachBlockers_c4Free {V : Type*} {G : SimpleGraph V} (h4 : C4Free G) (K k : ℕ) :
    C4Free (attachBlockers G K k) := by
  intro ⟨f⟩
  set G' := attachBlockers G K k
  let dep : V ⊕ V × BlockerVert K k → ℕ := fun z =>
    match z with
    | .inl _ => 0
    | .inr (_, c) => blockerHostDepth K k (some c)
  let par : V ⊕ V × BlockerVert K k → Option (V ⊕ V × BlockerVert K k) := fun z =>
    match z with
    | .inl _ => none
    | .inr (x, c) => some ((blockerParent K k c).elim (.inl x) fun p => .inr (x, p))
  have hpar_dep : ∀ z p, par z = some p → dep p < dep z := by
    intro z p hp
    cases z with
    | inl _ => simp [par] at hp
    | inr xc =>
      simp only [par, Option.some.injEq] at hp
      subst hp
      have hd := blockerParent_depth_succ K k xc.2
      cases hpc : blockerParent K k xc.2 with
      | none => rw [hpc] at hd; simp [dep, blockerHostDepth] at hd ⊢; omega
      | some q => rw [hpc] at hd; simp [dep] at hd ⊢; omega
  have hadj_par : ∀ a b, G'.Adj a b → (0 < dep a ∨ 0 < dep b) →
      par a = some b ∨ par b = some a := by
    intro a b hab hpos
    dsimp only [G', attachBlockers] at hab
    rw [SimpleGraph.fromRel_adj] at hab
    rcases hab.2 with h | h
    · cases a with
      | inl u =>
        cases b with
        | inl v => simp [dep] at hpos
        | inr _ => exact False.elim h
      | inr xc => exact Or.inl (by simp [par, h])
    · cases b with
      | inl u =>
        cases a with
        | inl v => simp [dep] at hpos
        | inr _ => exact False.elim h
      | inr xc => exact Or.inr (by simp [par, h])
  have h01 : G'.Adj (f 0) (f 1) := f.toHom.map_rel (by decide : (SimpleGraph.cycleGraph 4).Adj 0 1)
  have h12 : G'.Adj (f 1) (f 2) := f.toHom.map_rel (by decide : (SimpleGraph.cycleGraph 4).Adj 1 2)
  have h23 : G'.Adj (f 2) (f 3) := f.toHom.map_rel (by decide : (SimpleGraph.cycleGraph 4).Adj 2 3)
  have h30 : G'.Adj (f 3) (f 0) := f.toHom.map_rel (by decide : (SimpleGraph.cycleGraph 4).Adj 3 0)
  -- If any of the 4 vertices has positive depth, pick one of maximum depth: it has two distinct
  -- neighbors on the 4-cycle, both with strictly smaller depth, impossible since `par` is unique!
  by_cases hpos : ∃ i : Fin 4, 0 < dep (f i)
  · obtain ⟨i, _, himax⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin 4)) (fun i => dep (f i)) Finset.univ_nonempty
    have hi_pos : 0 < dep (f i) := by
      rcases hpos with ⟨j, hj⟩
      exact lt_of_lt_of_le hj (himax j (Finset.mem_univ j))
    have htwo : ∀ (j₁ j₂ : Fin 4), j₁ ≠ j₂ → G'.Adj (f i) (f j₁) → G'.Adj (f i) (f j₂) → False := by
      intro j₁ j₂ hne ha1 ha2
      have h1 : par (f i) = some (f j₁) := by
        rcases hadj_par _ _ ha1 (Or.inl hi_pos) with hp | hp
        · exact hp
        · have := hpar_dep _ _ hp; have := himax j₁ (Finset.mem_univ j₁); omega
      have h2 : par (f i) = some (f j₂) := by
        rcases hadj_par _ _ ha2 (Or.inl hi_pos) with hp | hp
        · exact hp
        · have := hpar_dep _ _ hp; have := himax j₂ (Finset.mem_univ j₂); omega
      exact hne (f.injective (Option.some.inj (h1.symm.trans h2)))
    fin_cases i
    · exact htwo 1 3 (by decide) h01 h30.symm
    · exact htwo 0 2 (by decide) h01.symm h12
    · exact htwo 1 3 (by decide) h12.symm h23
    · exact htwo 2 0 (by decide) h23.symm h30
  · -- All 4 vertices have depth 0, hence lie in `V` (`Sum.inl`), giving a `C4` in `G`!
    push Not at hpos
    have hinl : ∀ i : Fin 4, ∃ u : V, f i = .inl u := by
      intro i
      cases hfi : f i with
      | inl u => exact ⟨u, rfl⟩
      | inr xc =>
        have h0 := hpos i
        have hd := blockerParent_depth_succ K k xc.2
        rw [hfi] at h0; simp [dep] at h0; omega
    choose g hg using hinl
    apply h4
    refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
    · intro a b hab
      have h' : G'.Adj (f a) (f b) := f.toHom.map_rel hab
      rw [hg a, hg b] at h'
      dsimp only [G', attachBlockers] at h'
      rw [SimpleGraph.fromRel_adj] at h'
      rcases h'.2 with h1 | h2
      · exact h1
      · exact h2.symm
    · intro a b hab
      apply f.injective
      change f a = f b
      rw [hg a, hg b]
      exact congrArg Sum.inl hab

theorem hasAttachedBlocker_attachBlockers {V : Type*} (G : SimpleGraph V) (K k : ℕ) (x : V) :
    HasAttachedBlocker (attachBlockers G K k) K k (.inl x)
      (fun o => match o with | none => .inl x | some c => .inr (x, c)) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · intro a b hab
    cases a <;> cases b <;> simp at hab ⊢
    exact hab
  · intro a b
    rw [attachBlockers, blockerWithHost, SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj]
    cases a with
    | none =>
      cases b with
      | none => simp
      | some c =>
        simp only [ne_eq, Sum.inl_ne_inr, not_false_eq_true, true_and, false_or, reduceCtorEq]
        cases hp : blockerParent K k c <;> simp
    | some c =>
      cases b with
      | none =>
        simp only [ne_eq, Sum.inr_ne_inl, not_false_eq_true, true_and, or_false, reduceCtorEq]
        cases hp : blockerParent K k c <;> simp
      | some d =>
        simp only [ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and, Option.some.injEq]
        constructor
        · rintro ⟨hne, h | h⟩
          · refine ⟨hne, Or.inl ?_⟩
            cases hp : blockerParent K k c with
            | none => rw [hp] at h; cases h
            | some p => rw [hp] at h; simp at h; exact congrArg some h
          · refine ⟨hne, Or.inr ?_⟩
            cases hp : blockerParent K k d with
            | none => rw [hp] at h; cases h
            | some p => rw [hp] at h; simp at h; exact congrArg some h
        · rintro ⟨hne, h | h⟩
          · exact ⟨hne, Or.inl (by rw [← h]; rfl)⟩
          · exact ⟨hne, Or.inr (by rw [← h]; rfl)⟩
  · intro c u hcu
    rw [attachBlockers, SimpleGraph.fromRel_adj] at hcu
    rcases hcu.2 with h | h
    · subst h
      cases hp : blockerParent K k c with
      | none => exact ⟨none, rfl⟩
      | some p => exact ⟨some p, rfl⟩
    · cases u with
      | inl _ => exact False.elim h
      | inr yd =>
        dsimp only at h
        cases hp : blockerParent K k yd.2 with
        | none => rw [hp] at h; cases h
        | some p =>
          rw [hp] at h
          simp only [Option.elim_some, Sum.inr.injEq, Prod.mk.injEq] at h
          exact ⟨some yd.2, by rw [h.1]⟩

/-! ## Lemma G (blocker forcing) -/

/-- Lemma G (forcing): in a `C4`-free bipartite graph `G'` containing `B_{K,k}` (`K > k ≥ 1`)
attached at `x`, every PR weighting into `[K]` forces `w(z_{s-1} y_s) = w(f_s)` for all `s`,
`w(f_s) = s` for `1 ≤ s < t`, and `K - k ≤ w(f_t) < w(e) ≤ K` with `pred_{z_t}(e) = w(f_t)`. -/
theorem lemmaG_aux {V : Type*} [Fintype V] (G' : SimpleGraph V) (side : V → Bool)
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
      predAt G' w zt x = w s(ztm1, zt)) := by
  have hw1 : IsWeighting G' w := fun a b h => (hw a b h).1
  -- Adjacency helper from `hblk`
  have hadj_parent : ∀ c : BlockerVert K k,
      G'.Adj (φ (some c)) (φ (blockerParent K k c)) := by
    intro c
    rw [hblk.2.2.1, blockerWithHost, SimpleGraph.fromRel_adj]
    exact ⟨(blockerParent_ne_self K k c).symm, Or.inl rfl⟩
  -- Specific edges in the blocker
  have h_zs_ys : ∀ s : Fin (K - k),
      G'.Adj (φ (some (.inl s.castSucc))) (φ (some (.inr (.inl s)))) := fun s =>
    (hadj_parent (.inr (.inl s))).symm
  have h_zs_zsp1 : ∀ s : Fin (K - k),
      G'.Adj (φ (some (.inl s.castSucc))) (φ (some (.inl s.succ))) := by
    intro s
    have hp : blockerParent K k (.inl s.castSucc) = some (.inl s.succ) := by
      simp only [blockerParent, Fin.val_castSucc, Nat.add_lt_add_iff_right, s.isLt, ↓reduceDIte]
      rfl
    simpa [hp] using hadj_parent (.inl s.castSucc)
  have h_zs_Troot : ∀ (s : Fin (K - k)) (j : Fin (K - (s.1 + 1))),
      G'.Adj (φ (some (.inl s.castSucc)))
        (φ (some (.inr (.inr ⟨s, j, exhaustionTreeRoot (K - s.1)⟩)))) := by
    intro s j
    have hp : blockerParent K k (.inr (.inr ⟨s, j, exhaustionTreeRoot (K - s.1)⟩)) =
        some (.inl s.castSucc) := by
      simp [blockerParent, exhaustionTreeParent_root]
    simpa [hp] using (hadj_parent (.inr (.inr ⟨s, j, exhaustionTreeRoot (K - s.1)⟩))).symm
  -- Each T-child `(s, j)` gives a copy of `T_{K - s.1}` rooted at its root, not using its edge to `z_s`
  have hT_copy : ∀ (s : Fin (K - k)) (j : Fin (K - (s.1 + 1))),
      let φT : ExhaustionTreeVert (K - s.1) → V :=
        fun u => φ (some (.inr (.inr ⟨s, j, u⟩)))
      HasExhaustionTreeCopy G' (K - s.1) (φT (exhaustionTreeRoot (K - s.1))) φT ∧
      ∀ a b, (exhaustionTreeGraph (K - s.1)).Adj a b →
        s(φT a, φT b) ≠ s(φ (some (.inl s.castSucc)), φT (exhaustionTreeRoot (K - s.1))) := by
    intro s j φT
    refine ⟨⟨?_, rfl, ?_⟩, ?_⟩
    · intro a b hab
      have h1 := Option.some.inj (hblk.1 hab)
      have h2 := Sum.inr.inj (Sum.inr.inj h1)
      have h3 := eq_of_heq (Sigma.mk.inj h2).2
      exact (Prod.mk.inj h3).2
    · intro a b hab
      rw [hblk.2.2.1, blockerWithHost, SimpleGraph.fromRel_adj]
      rw [exhaustionTreeGraph, SimpleGraph.fromRel_adj] at hab
      refine ⟨fun heq => hab.1 (Prod.mk.inj (eq_of_heq (Sigma.mk.inj
        (Sum.inr.inj (Sum.inr.inj (Option.some.inj heq)))).2)).2, ?_⟩
      rcases hab.2 with h1 | h2
      · left; simp [blockerParent, h1]
      · right; simp [blockerParent, h2]
    · intro a b _ heq
      rcases Sym2.eq_iff.1 heq with ⟨h1, _⟩ | ⟨_, h2⟩
      · have := Option.some.inj (hblk.1 h1); cases this
      · have := Option.some.inj (hblk.1 h2); cases this
  -- Inductive statement over `n < K - k`
  have hind : ∀ n (hn : n < K - k),
      let s : Fin (K - k) := ⟨n, hn⟩
      w s(φ (some (.inl s.castSucc)), φ (some (.inr (.inl s)))) =
        w s(φ (some (.inl s.castSucc)), φ (some (.inl s.succ))) ∧
      n + 1 ≤ w s(φ (some (.inl s.castSucc)), φ (some (.inl s.succ))) ∧
      (∀ (hn' : 1 ≤ n),
        let sp : Fin (K - k) := ⟨n - 1, by omega⟩
        w s(φ (some (.inl sp.castSucc)), φ (some (.inl sp.succ))) = n) := by
    intro n
    induction n with
    | zero =>
      intro hn
      set s : Fin (K - k) := ⟨0, hn⟩
      set c := φ (some (.inl s.castSucc))
      set yv := φ (some (.inr (.inl s)))
      set zn := φ (some (.inl s.succ))
      let f : Fin (K - (0 + 1)) → ℕ :=
        fun j => w s(c, φ (some (.inr (.inr ⟨s, j, exhaustionTreeRoot (K - 0)⟩))))
      -- No T-child edge at `z_0` can share its weight with any other edge at `z_0`
      have hT_uniq : ∀ (j : Fin (K - (0 + 1))) (c' : V),
          G'.Adj c c' → c' ≠ φ (some (.inr (.inr ⟨s, j, exhaustionTreeRoot (K - 0)⟩))) →
          w s(c, c') ≠ f j := by
        intro j c' hcc' hne heq
        obtain ⟨hcopy, hnotuse⟩ := hT_copy s j
        have hce := corollaryE1_aux G' side K w (K - 0) (by omega) c
          (φ (some (.inr (.inr ⟨s, j, exhaustionTreeRoot (K - 0)⟩)))) c'
          (fun u => φ (some (.inr (.inr ⟨s, j, u⟩))))
          hb h4 hw hpr (h_zs_Troot s j) hcopy hnotuse hcc' hne heq
        have hpos : 1 ≤ w s(c, φ (some (.inr (.inr ⟨s, j, exhaustionTreeRoot (K - 0)⟩)))) :=
          (hw _ _ (h_zs_Troot s j)).1
        omega
      have hf_inj : Function.Injective f := by
        intro j₁ j₂ heq
        by_contra hne
        have hvne : φ (some (.inr (.inr ⟨s, j₁, exhaustionTreeRoot (K - 0)⟩))) ≠
            φ (some (.inr (.inr ⟨s, j₂, exhaustionTreeRoot (K - 0)⟩))) := by
          intro h
          have h1 := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj (Option.some.inj (hblk.1 h))))).2
          exact hne (Prod.mk.inj h1).1
        exact hT_uniq j₂ _ (h_zs_Troot s j₁) hvne heq
      set img := Finset.univ.image f
      set avail := Finset.Ioc 0 K
      have himg_sub : img ⊆ avail := by
        intro m hm
        rcases Finset.mem_image.1 hm with ⟨j, _, rfl⟩
        rw [Finset.mem_Ioc]
        have h1K := hw c _ (h_zs_Troot s j)
        exact ⟨by have := h1K.1; dsimp only [f, s] at this ⊢; omega,
          by have := h1K.2; dsimp only [f, s] at this ⊢; exact this⟩
      have hcard_diff : (avail \ img).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 himg_sub, Finset.card_image_of_injective _ hf_inj,
          Nat.card_Ioc, Finset.card_univ, Fintype.card_fin]
        omega
      have hy_in : w s(c, yv) ∈ avail \ img := by
        rw [Finset.mem_sdiff, Finset.mem_Ioc]
        have h1K := hw c yv (h_zs_ys s)
        refine ⟨⟨by omega, h1K.2⟩, ?_⟩
        intro hm
        rcases Finset.mem_image.1 hm with ⟨j, _, heq⟩
        exact hT_uniq j yv (h_zs_ys s) (fun h => by cases Option.some.inj (hblk.1 h)) heq.symm
      have hzn_in : w s(c, zn) ∈ avail \ img := by
        rw [Finset.mem_sdiff, Finset.mem_Ioc]
        have h1K := hw c zn (h_zs_zsp1 s)
        refine ⟨⟨by omega, h1K.2⟩, ?_⟩
        intro hm
        rcases Finset.mem_image.1 hm with ⟨j, _, heq⟩
        exact hT_uniq j zn (h_zs_zsp1 s) (fun h => by cases Option.some.inj (hblk.1 h)) heq.symm
      obtain ⟨v0, hv0⟩ := Finset.card_eq_one.1 hcard_diff
      rw [hv0, Finset.mem_singleton] at hy_in hzn_in
      refine ⟨hy_in.trans hzn_in.symm, (hw _ _ (h_zs_zsp1 s)).1, fun h => by omega⟩
    | succ m ih =>
      intro hn
      obtain ⟨hprev_eq, hprev_ge, _⟩ := ih (by omega)
      set sp : Fin (K - k) := ⟨m, by omega⟩
      set s : Fin (K - k) := ⟨m + 1, hn⟩
      set cp := φ (some (.inl sp.castSucc))
      set c := φ (some (.inl s.castSucc))
      set yv := φ (some (.inr (.inl s)))
      set zn := φ (some (.inl s.succ))
      have hc_eq : c = φ (some (.inl sp.succ)) := by
        dsimp only [c]; congr 2
      set lo := w s(cp, c)
      have hlo_ge : m + 1 ≤ lo := by dsimp only [lo]; rw [hc_eq]; exact hprev_ge
      -- By F1 at `cp` (equal edges `cp - c` and `cp - y_{m}`), every edge at `c` other than `c - cp`
      -- has weight `> lo ≥ m + 1`!
      have hgt_lo : ∀ v', G'.Adj c v' → v' ≠ cp → lo < w s(c, v') := by
        intro v' hcv' hne
        have hcp_c : G'.Adj cp c := by rw [hc_eq]; exact h_zs_zsp1 sp
        have hcp_yp : G'.Adj cp (φ (some (.inr (.inl sp)))) := h_zs_ys sp
        have hc_ne_yp : c ≠ φ (some (.inr (.inl sp))) := fun h => by
          cases Option.some.inj (hblk.1 h)
        have heq_p : w s(cp, φ (some (.inr (.inl sp)))) = lo := by
          dsimp only [lo]; rw [hc_eq]; exact hprev_eq
        exact pr_F1 hb h4 hw1 hpr hcp_c hcp_yp hc_ne_yp heq_p hcv' hne
      let f : Fin (K - (m + 1 + 1)) → ℕ :=
        fun j => w s(c, φ (some (.inr (.inr ⟨s, j, exhaustionTreeRoot (K - (m + 1))⟩))))
      have hT_gt : ∀ j : Fin (K - (m + 1 + 1)), lo < f j := fun j =>
        hgt_lo _ (h_zs_Troot s j) (fun h => by cases Option.some.inj (hblk.1 h))
      have hT_uniq : ∀ (j : Fin (K - (m + 1 + 1))) (c' : V),
          G'.Adj c c' → c' ≠ φ (some (.inr (.inr ⟨s, j, exhaustionTreeRoot (K - (m + 1))⟩))) →
          w s(c, c') ≠ f j := by
        intro j c' hcc' hne heq
        obtain ⟨hcopy, hnotuse⟩ := hT_copy s j
        have hce := corollaryE1_aux G' side K w (K - (m + 1)) (by omega) c
          (φ (some (.inr (.inr ⟨s, j, exhaustionTreeRoot (K - (m + 1))⟩)))) c'
          (fun u => φ (some (.inr (.inr ⟨s, j, u⟩))))
          hb h4 hw hpr (h_zs_Troot s j) hcopy hnotuse hcc' hne heq
        have hgt := hT_gt j
        dsimp only [f] at hgt
        omega
      have hf_inj : Function.Injective f := by
        intro j₁ j₂ heq
        by_contra hne
        have hvne : φ (some (.inr (.inr ⟨s, j₁, exhaustionTreeRoot (K - (m + 1))⟩))) ≠
            φ (some (.inr (.inr ⟨s, j₂, exhaustionTreeRoot (K - (m + 1))⟩))) := by
          intro h
          have h1 := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj (Option.some.inj (hblk.1 h))))).2
          exact hne (Prod.mk.inj h1).1
        exact hT_uniq j₂ _ (h_zs_Troot s j₁) hvne heq
      set img := Finset.univ.image f
      set avail := Finset.Ioc lo K
      have himg_sub : img ⊆ avail := by
        intro m' hm'
        rcases Finset.mem_image.1 hm' with ⟨j, _, rfl⟩
        rw [Finset.mem_Ioc]
        exact ⟨hT_gt j, (hw c _ (h_zs_Troot s j)).2⟩
      have hy_gt : lo < w s(c, yv) :=
        hgt_lo yv (h_zs_ys s) (fun h => by cases Option.some.inj (hblk.1 h))
      have hzn_gt : lo < w s(c, zn) :=
        hgt_lo zn (h_zs_zsp1 s) (fun h => by
          have h1 := Fin.ext_iff.1 (Sum.inl.inj (Option.some.inj (hblk.1 h)))
          simp [s, sp] at h1; omega)
      have hy_in : w s(c, yv) ∈ avail \ img := by
        rw [Finset.mem_sdiff, Finset.mem_Ioc]
        refine ⟨⟨hy_gt, (hw c yv (h_zs_ys s)).2⟩, ?_⟩
        intro hm'
        rcases Finset.mem_image.1 hm' with ⟨j, _, heq⟩
        exact hT_uniq j yv (h_zs_ys s) (fun h => by cases Option.some.inj (hblk.1 h)) heq.symm
      have hzn_in : w s(c, zn) ∈ avail \ img := by
        rw [Finset.mem_sdiff, Finset.mem_Ioc]
        refine ⟨⟨hzn_gt, (hw c zn (h_zs_zsp1 s)).2⟩, ?_⟩
        intro hm'
        rcases Finset.mem_image.1 hm' with ⟨j, _, heq⟩
        exact hT_uniq j zn (h_zs_zsp1 s) (fun h => by cases Option.some.inj (hblk.1 h)) heq.symm
      have hcard_pos : 1 ≤ (avail \ img).card := Finset.one_le_card.2 ⟨_, hzn_in⟩
      have hcard_eq : (avail \ img).card = (K - lo) - (K - (m + 1 + 1)) := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.2 himg_sub, Finset.card_image_of_injective _ hf_inj,
          Nat.card_Ioc, Finset.card_univ, Fintype.card_fin]
      have hlo_eq : lo = m + 1 := by omega
      have hcard_one : (avail \ img).card = 1 := by omega
      obtain ⟨v0, hv0⟩ := Finset.card_eq_one.1 hcard_one
      rw [hv0, Finset.mem_singleton] at hy_in hzn_in
      refine ⟨hy_in.trans hzn_in.symm, ?_, ?_⟩
      · have hzn_ge : m + 2 ≤ w s(c, zn) := by omega
        exact hzn_ge
      intro _
      show w s(cp, φ (some (.inl sp.succ))) = m + 1
      rw [← hc_eq]
      exact hlo_eq
  refine ⟨?_, ?_, ?_⟩
  · intro s; exact (hind s.1 s.isLt).1
  · intro s hs
    have hnext := (hind (s.1 + 1) hs).2.2 (by omega)
    have hsp : (⟨s.1 + 1 - 1, by omega⟩ : Fin (K - k)) = s := Fin.ext (by simp)
    simpa [hsp] using hnext
  · intro s hs
    obtain ⟨heq_t, hge_t, _⟩ := hind s.1 s.isLt
    set ztm1 := φ (some (.inl s.castSucc))
    set zt := φ (some (.inl s.succ))
    have hzt_par : blockerParent K k (.inl s.succ) = none := by
      simp [blockerParent, hs]
    have hzt_x : G'.Adj zt x := by
      rw [← hblk.2.1, ← hzt_par]
      exact hadj_parent (.inl s.succ)
    have hztm1_zt : G'.Adj ztm1 zt := h_zs_zsp1 s
    have hztm1_yt : G'.Adj ztm1 (φ (some (.inr (.inl s)))) := h_zs_ys s
    have hzt_ne_yt : zt ≠ φ (some (.inr (.inl s))) := fun h => by
      cases Option.some.inj (hblk.1 h)
    have hx_ne_ztm1 : x ≠ ztm1 := fun h => by
      rw [← hblk.2.1] at h; cases hblk.1 h
    have hlt_x : w s(ztm1, zt) < w s(zt, x) :=
      pr_F1 hb h4 hw1 hpr hztm1_zt hztm1_yt hzt_ne_yt heq_t hzt_x hx_ne_ztm1
    have hle_K : w s(zt, x) ≤ K := (hw zt x hzt_x).2
    -- Compute `predAt G' w zt x`: the only neighbors of `zt` in `G'` are `x` and `ztm1`!
    have hpred : predAt G' w zt x = w s(ztm1, zt) := by
      unfold predAt
      classical
      have hfilt : (Finset.univ.filter fun u => G'.Adj zt u ∧ u ≠ x ∧ w s(zt, u) ≤ w s(zt, x)) =
          {ztm1} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hzu, hux, _⟩
          obtain ⟨d, rfl⟩ := hblk.2.2.2 (.inl s.succ) u hzu
          dsimp only [zt] at hzu
          rw [hblk.2.2.1, blockerWithHost, SimpleGraph.fromRel_adj] at hzu
          rcases hzu.2 with h1 | h2
          · dsimp only at h1
            rw [hzt_par] at h1
            subst h1
            exact absurd hblk.2.1 hux
          · cases d with
            | none => exact False.elim h2
            | some c =>
              cases c with
              | inl i =>
                simp only [blockerParent] at h2
                split_ifs at h2 with hi
                have hi' := Fin.ext_iff.1 (Sum.inl.inj (Option.some.inj h2))
                have his : i = s.castSucc := Fin.ext (by simp at hi' ⊢; omega)
                rw [his]
              | inr c' =>
                cases c' with
                | inl s' =>
                  simp only [blockerParent, Option.some.injEq, Sum.inl.injEq] at h2
                  have := Fin.ext_iff.1 h2
                  simp at this; omega
                | inr triple =>
                  rcases triple with ⟨s', j', u'⟩
                  simp only [blockerParent] at h2
                  cases hp : exhaustionTreeParent (K - s'.1) u' with
                  | none =>
                    rw [hp] at h2
                    simp only [Option.elim_none, Option.some.injEq, Sum.inl.injEq] at h2
                    have := Fin.ext_iff.1 h2
                    simp at this; omega
                  | some p =>
                    rw [hp] at h2
                    simp at h2
        · rintro rfl
          refine ⟨hztm1_zt.symm, hx_ne_ztm1.symm, ?_⟩
          rw [Sym2.eq_swap]; omega
      rw [hfilt, Finset.sup_singleton, Sym2.eq_swap]
    exact ⟨by omega, hlt_x, hle_K, hpred⟩

/-! ## Lemma C (canonical blocker weighting, parameterized by top attaching weight `topW`) -/

/-- Variant of `blockerEdgeWeight` with customizable attaching-edge weight `topW` (`K` for Lemma C,
`K + 1` for Proposition 6.1). -/
def blockerEdgeWeightTop (K k topW : ℕ) : BlockerVert K k → ℕ
  | .inl i => if i.1 < K - k then i.1 + 1 else topW
  | .inr (.inl s) => s.1 + 1
  | .inr (.inr ⟨s, j, u⟩) =>
    match exhaustionTreeParent (K - s.1) u with
    | none => s.1 + 2 + j.1
    | some _ => exhaustionTreeDepth (K - s.1) u

def canonicalPairWeightTop {V : Type*} (K k topW : ℕ) (wG : Sym2 V → ℕ)
    (a b : V ⊕ V × BlockerVert K k) : ℕ :=
  match a, b with
  | .inl u, .inl v => wG s(u, v)
  | .inr (_, c), .inl _ => blockerEdgeWeightTop K k topW c
  | .inl _, .inr (_, c) => blockerEdgeWeightTop K k topW c
  | .inr (_, c₁), .inr (_, c₂) =>
    (if blockerParent K k c₁ = some c₂ then blockerEdgeWeightTop K k topW c₁ else 0) +
    (if blockerParent K k c₂ = some c₁ then blockerEdgeWeightTop K k topW c₂ else 0)

def canonicalBlockerWeightTop {V : Type*} (K k topW : ℕ) (wG : Sym2 V → ℕ) :
    Sym2 (V ⊕ V × BlockerVert K k) → ℕ :=
  Sym2.lift ⟨canonicalPairWeightTop K k topW wG, fun a b =>
    match a, b with
    | .inl _, .inl _ => congrArg wG Sym2.eq_swap
    | .inr _, .inl _ => rfl
    | .inl _, .inr _ => rfl
    | .inr _, .inr _ => Nat.add_comm _ _⟩

theorem blockerEdgeWeightTop_eq (K k : ℕ) (c : BlockerVert K k) :
    blockerEdgeWeightTop K k K c = blockerEdgeWeight K k c := by
  cases c with
  | inl _ => rfl
  | inr c' =>
    cases c' with
    | inl _ => rfl
    | inr tr => rcases tr with ⟨s, j, u⟩; rfl

theorem canonicalBlockerWeightTop_eq_canonical {V : Type*} (K k : ℕ) (wG : Sym2 V → ℕ) :
    canonicalBlockerWeightTop K k K wG = canonicalBlockerWeight K k wG := by
  ext e
  cases e using Sym2.ind with
  | _ a b =>
    cases a <;> cases b <;> simp [canonicalBlockerWeightTop, canonicalBlockerWeight,
      canonicalPairWeightTop, canonicalPairWeight, blockerEdgeWeightTop_eq]

theorem canonicalBlockerWeightTop_parent {V : Type*} (K k topW : ℕ) (wG : Sym2 V → ℕ)
    (x : V) (c : BlockerVert K k) :
    canonicalBlockerWeightTop K k topW wG
      s(.inr (x, c), (blockerParent K k c).elim (.inl x) fun p => .inr (x, p)) =
      blockerEdgeWeightTop K k topW c := by
  cases hp : blockerParent K k c with
  | none => rfl
  | some p =>
    have hne := blockerParent_ne_symm K k c p hp
    simp [canonicalBlockerWeightTop, canonicalPairWeightTop, hp, hne]

/-- Generalized Lemma C: if `wG` is a PR weighting of `G` into `[kG]` (`kG ≤ topW - (K - k)` and
`kG < topW`, `K ≤ topW`), then `canonicalBlockerWeightTop K k topW wG` is a PR weighting of
`G + B_{K,k}` into `[topW]`. Setting `topW = K, kG = k` gives Lemma C; setting
`k = 3, topW = K + 1, kG = 4` gives Proposition 6.1's upper bound. -/
theorem lemmaC_general {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (K k kG topW : ℕ) (hk : 1 ≤ k) (hK : k < K) (htop : K ≤ topW)
    (hkG : kG < topW) (hsum_top : (K - k) + kG ≤ topW)
    (hb : IsBip G side) (h4 : C4Free G)
    (wG : Sym2 V → ℕ) (hw : IntoK G wG kG) (hpr : SatisfiesPR G wG) :
    IntoK (attachBlockers G K k) (canonicalBlockerWeightTop K k topW wG) topW ∧
    SatisfiesPR (attachBlockers G K k) (canonicalBlockerWeightTop K k topW wG) ∧
    ∀ u v, G.Adj u v → canonicalBlockerWeightTop K k topW wG s(.inl u, .inl v) = wG s(u, v) := by
  set G' := attachBlockers G K k
  set w' := canonicalBlockerWeightTop K k topW wG
  have hwt_bound : ∀ c : BlockerVert K k,
      1 ≤ blockerEdgeWeightTop K k topW c ∧ blockerEdgeWeightTop K k topW c ≤ topW := by
    intro c
    cases c with
    | inl i =>
      simp only [blockerEdgeWeightTop]
      split_ifs with h <;> omega
    | inr c' =>
      cases c' with
      | inl s =>
        simp only [blockerEdgeWeightTop]
        have := s.isLt; omega
      | inr triple =>
        rcases triple with ⟨s, j, u⟩
        simp only [blockerEdgeWeightTop]
        cases hp : exhaustionTreeParent (K - s.1) u with
        | none =>
          dsimp only
          have hs := s.isLt
          have hj := j.isLt
          have hsub : s.1 + 1 + (K - (s.1 + 1)) = K := Nat.add_sub_of_le (by omega)
          omega
        | some p =>
          dsimp only
          have hs := s.isLt
          have hsub : s.1 + (K - s.1) = K := Nat.add_sub_of_le (by omega)
          have h1 := exhaustionTreeDepth_pos_of_parent_some hp
          have h2 := exhaustionTreeDepth_le (K - s.1) u
          omega
  have hinto : IntoK G' w' topW := by
    intro a b hab
    dsimp only [G', attachBlockers] at hab
    rw [SimpleGraph.fromRel_adj] at hab
    rcases hab.2 with h | h
    · cases a with
      | inl u =>
        cases b with
        | inl v =>
          have h1 := hw u v h
          change 1 ≤ wG s(u, v) ∧ wG s(u, v) ≤ topW
          exact ⟨h1.1, by omega⟩
        | inr _ => exact False.elim h
      | inr xc =>
        subst h
        dsimp only [w']
        rw [canonicalBlockerWeightTop_parent]
        exact hwt_bound xc.2
    · cases b with
      | inl u =>
        cases a with
        | inl v =>
          have h1 := hw u v h
          rw [Sym2.eq_swap]
          change 1 ≤ wG s(u, v) ∧ wG s(u, v) ≤ topW
          exact ⟨h1.1, by omega⟩
        | inr _ => exact False.elim h
      | inr xc =>
        subst h
        dsimp only [w']
        rw [Sym2.eq_swap, canonicalBlockerWeightTop_parent]
        exact hwt_bound xc.2
  -- Helper: weight of any blocker edge `(x, c) — parent`
  have hchild_adj : ∀ (x : V) (c : BlockerVert K k) (u : V ⊕ V × BlockerVert K k),
      G'.Adj (.inr (x, c)) u →
      u = (blockerParent K k c).elim (.inl x) (fun p => .inr (x, p)) ∨
      ∃ c', u = .inr (x, c') ∧ blockerParent K k c' = some c := by
    intro x c u hu
    dsimp only [G', attachBlockers] at hu
    rw [SimpleGraph.fromRel_adj] at hu
    rcases hu.2 with h | h
    · exact Or.inl h
    · cases u with
      | inl _ => exact False.elim h
      | inr yd =>
        dsimp only at h
        cases hp : blockerParent K k yd.2 with
        | none => rw [hp] at h; cases h
        | some p =>
          rw [hp] at h
          simp only [Option.elim_some, Sum.inr.injEq, Prod.mk.injEq] at h
          exact Or.inr ⟨yd.2, by rw [h.1], by rw [hp, h.2]⟩
  -- Prove PR by `satisfiesPR_of_pred` on every edge of `G'`!
  have hpr' : SatisfiesPR G' w' := by
    apply satisfiesPR_of_pred
    -- Prove for directed edges: either host-host or blocker-parent (and symmetric by `or_comm`!)
    have hdir : ∀ a b, G'.Adj a b →
        (∃ u v, a = .inl u ∧ b = .inl v ∧ G.Adj u v) ∨
        (∃ x c, a = .inr (x, c) ∧ b = (blockerParent K k c).elim (.inl x) fun p => .inr (x, p)) ∨
        (∃ x c, b = .inr (x, c) ∧ a = (blockerParent K k c).elim (.inl x) fun p => .inr (x, p)) := by
      intro a b hab
      dsimp only [G', attachBlockers] at hab
      rw [SimpleGraph.fromRel_adj] at hab
      rcases hab.2 with h | h
      · cases a with
        | inl u =>
          cases b with
          | inl v => exact Or.inl ⟨u, v, rfl, rfl, h⟩
          | inr _ => exact False.elim h
        | inr xc => exact Or.inr (Or.inl ⟨xc.1, xc.2, rfl, h⟩)
      · cases b with
        | inl u =>
          cases a with
          | inl v => exact Or.inl ⟨v, u, rfl, rfl, h.symm⟩
          | inr _ => exact False.elim h
        | inr xc => exact Or.inr (Or.inr ⟨xc.1, xc.2, rfl, h⟩)
    -- Helper for a single blocker-parent edge `(x, c) — parent(x, c)`
    have hblk_edge : ∀ (x : V) (c : BlockerVert K k),
        let p := (blockerParent K k c).elim (.inl x) fun q => .inr (x, q)
        predAt G' w' (.inr (x, c)) p = 0 ∨ predAt G' w' p (.inr (x, c)) = 0 ∨
        predAt G' w' (.inr (x, c)) p + predAt G' w' p (.inr (x, c)) ≤ w' s(.inr (x, c), p) := by
      intro x c
      set p : V ⊕ V × BlockerVert K k := (blockerParent K k c).elim (.inl x) fun q => .inr (x, q)
      have hwe : w' s(.inr (x, c), p) = blockerEdgeWeightTop K k topW c :=
        canonicalBlockerWeightTop_parent K k topW wG x c
      cases c with
      | inl i =>
        by_cases hi : i.1 < K - k
        · -- Spine edge `f_s = z_s - z_{s+1}` of weight `i.1 + 1`: `predAt p (.inr (x, .inl i)) = 0`!
          right; left
          apply predAt_eq_zero_of_forall_gt
          intro z hzp hzne
          have hp_eq : p = .inr (x, .inl ⟨i.1 + 1, by omega⟩) := by
            simp [p, blockerParent, hi]
          rw [Sym2.eq_swap, hwe]
          simp only [blockerEdgeWeightTop, hi, ↓reduceIte]
          rw [hp_eq] at hzp ⊢
          rcases hchild_adj x (.inl ⟨i.1 + 1, by omega⟩) z hzp with rfl | ⟨c', rfl, hc'p⟩
          · -- `z` is parent of `z_{i+1}` (weight `i.1 + 2` or `topW`)
            dsimp only [w']
            rw [canonicalBlockerWeightTop_parent]
            simp only [blockerEdgeWeightTop]
            split_ifs <;> omega
          · -- `z = (x, c')` is a child of `z_{i+1}` other than `z_i`
            have hwc' : w' s(.inr (x, .inl ⟨i.1 + 1, by omega⟩), .inr (x, c')) =
                blockerEdgeWeightTop K k topW c' := by
              rw [Sym2.eq_swap]
              simpa [hc'p] using canonicalBlockerWeightTop_parent K k topW wG x c'
            rw [hwc']
            cases c' with
            | inl i' =>
              simp only [blockerParent] at hc'p
              split_ifs at hc'p with hi'
              have := Fin.ext_iff.1 (Sum.inl.inj (Option.some.inj hc'p))
              have hi_eq : i' = i := Fin.ext (by simp at this; omega)
              exact absurd (congrArg (fun t => Sum.inr (x, (Sum.inl t : BlockerVert K k))) hi_eq) hzne
            | inr c'' =>
              cases c'' with
              | inl s' =>
                simp only [blockerParent, Option.some.injEq, Sum.inl.injEq] at hc'p
                have hval := Fin.ext_iff.1 hc'p
                simp only [Fin.val_castSucc] at hval
                simp only [blockerEdgeWeightTop]; omega
              | inr triple =>
                rcases triple with ⟨s', j', u'⟩
                simp only [blockerParent] at hc'p
                cases hpu : exhaustionTreeParent (K - s'.1) u' with
                | none =>
                  rw [hpu] at hc'p
                  simp only [Option.elim_none, Option.some.injEq, Sum.inl.injEq] at hc'p
                  have hval := Fin.ext_iff.1 hc'p
                  simp only [Fin.val_castSucc] at hval
                  simp only [blockerEdgeWeightTop, hpu]; omega
                | some _ => rw [hpu] at hc'p; simp at hc'p
        · -- Attaching edge `e = z_t - x` of weight `topW`: `predAt z_t x ≤ K - k`, `predAt x z_t ≤ kG`
          right; right
          have hp_eq : p = .inl x := by simp [p, blockerParent, hi]
          rw [hwe]
          simp only [blockerEdgeWeightTop, hi, ↓reduceIte]
          have hzt_le : predAt G' w' (.inr (x, .inl i)) p ≤ K - k := by
            unfold predAt; classical
            refine Finset.sup_le fun z hz => ?_
            rcases Finset.mem_filter.1 hz with ⟨_, hza, hzp, _⟩
            rcases hchild_adj x (.inl i) z hza with h1 | ⟨c', rfl, hc'p⟩
            · exact absurd h1 hzp
            · rw [Sym2.eq_swap]
              have hwc' : w' s(.inr (x, c'), .inr (x, .inl i)) = blockerEdgeWeightTop K k topW c' := by
                simpa [hc'p] using canonicalBlockerWeightTop_parent K k topW wG x c'
              rw [hwc']
              cases c' with
              | inl i' =>
                simp only [blockerParent] at hc'p
                split_ifs at hc'p with hi'
                have hi'' : i'.1 < K - k := by omega
                simp only [blockerEdgeWeightTop, hi'', ↓reduceIte]; omega
              | inr c'' =>
                cases c'' with
                | inl s' =>
                  simp only [blockerParent, Option.some.injEq, Sum.inl.injEq] at hc'p
                  have := Fin.ext_iff.1 hc'p; simp at this; omega
                | inr triple =>
                  rcases triple with ⟨s', j', u'⟩
                  simp only [blockerParent] at hc'p
                  cases hpu : exhaustionTreeParent (K - s'.1) u' with
                  | none =>
                    rw [hpu] at hc'p
                    simp only [Option.elim_none, Option.some.injEq, Sum.inl.injEq] at hc'p
                    have := Fin.ext_iff.1 hc'p; simp at this; omega
                  | some _ => rw [hpu] at hc'p; simp at hc'p
          have hx_le : predAt G' w' p (.inr (x, .inl i)) ≤ kG := by
            rw [hp_eq]
            unfold predAt; classical
            refine Finset.sup_le fun z hz => ?_
            rcases Finset.mem_filter.1 hz with ⟨_, hza, hzne, _⟩
            dsimp only [G', attachBlockers] at hza
            rw [SimpleGraph.fromRel_adj] at hza
            rcases hza.2 with h1 | h2
            · cases z with
              | inl y => exact (hw x y h1).2
              | inr _ => exact False.elim h1
            · cases z with
              | inl y => rw [Sym2.eq_swap]; exact (hw y x h2).2
              | inr yd =>
                dsimp only at h2
                cases hpd : blockerParent K k yd.2 with
                | none =>
                  rw [hpd] at h2
                  simp only [Option.elim_none, Sum.inl.injEq] at h2
                  -- `yd.2` has `blockerParent = none`, so `yd.2 = .inl i`!
                  have hyd_eq : yd.2 = .inl i := by
                    cases hc2 : yd.2 with
                    | inl i' =>
                      rw [hc2] at hpd; simp only [blockerParent] at hpd
                      split_ifs at hpd with hi'
                      have h1 := i'.isLt; have h2 := i.isLt
                      exact congrArg Sum.inl (Fin.ext (by omega))
                    | inr c'' =>
                      rw [hc2] at hpd
                      cases c'' <;> simp [blockerParent] at hpd
                  exact absurd (congrArg Sum.inr (Prod.ext h2.symm hyd_eq)) hzne
                | some _ => rw [hpd] at h2; cases h2
          omega
      | inr c' =>
        cases c' with
        | inl s =>
          -- Pendant leaf `y_s`: only neighbor is `z_s = p`, so `predAt y_s p = 0`!
          left
          apply predAt_eq_zero_of_forall_gt
          intro z hza hzp
          rcases hchild_adj x (.inr (.inl s)) z hza with h1 | ⟨c2, _, hc2p⟩
          · exact absurd h1 hzp
          · cases c2 with
            | inl i' => simp only [blockerParent] at hc2p; split_ifs at hc2p; cases hc2p
            | inr c'' =>
              cases c'' with
              | inl _ => simp [blockerParent] at hc2p
              | inr triple =>
                rcases triple with ⟨s', j', u'⟩
                simp only [blockerParent] at hc2p
                cases hpu : exhaustionTreeParent (K - s'.1) u' <;> simp [hpu] at hc2p
        | inr triple =>
          rcases triple with ⟨s, j, u⟩
          cases hpu : exhaustionTreeParent (K - s.1) u with
          | none =>
            -- Root `r` of `T_{K - s.1}` joined to `z_s = p`, weight `a = s.1 + 2 + j.1`
            right; right
            have hwa : w' s(.inr (x, .inr (.inr ⟨s, j, u⟩)), p) = s.1 + 2 + j.1 := by
              rw [hwe]; simp [blockerEdgeWeightTop, hpu]
            rw [hwa]
            -- At `r`, every other neighbor is a child of `r` in `T_{K-s.1}` at depth `1` (weight `1`)
            have hr_le : predAt G' w' (.inr (x, .inr (.inr ⟨s, j, u⟩))) p ≤ 1 := by
              unfold predAt; classical
              refine Finset.sup_le fun z hz => ?_
              rcases Finset.mem_filter.1 hz with ⟨_, hza, hzp, _⟩
              rcases hchild_adj x (.inr (.inr ⟨s, j, u⟩)) z hza with h1 | ⟨c2, rfl, hc2p⟩
              · exact absurd h1 hzp
              · rw [Sym2.eq_swap]
                have hwc2 : w' s(.inr (x, c2), .inr (x, .inr (.inr ⟨s, j, u⟩))) =
                    blockerEdgeWeightTop K k topW c2 := by
                  simpa [hc2p] using canonicalBlockerWeightTop_parent K k topW wG x c2
                rw [hwc2]
                cases c2 with
                | inl _ => simp only [blockerParent] at hc2p; split_ifs at hc2p; cases hc2p
                | inr c'' =>
                  cases c'' with
                  | inl _ => simp [blockerParent] at hc2p
                  | inr tr2 =>
                    rcases tr2 with ⟨s2, j2, u2⟩
                    simp only [blockerParent] at hc2p
                    cases hpu2 : exhaustionTreeParent (K - s2.1) u2 with
                    | none => rw [hpu2] at hc2p; simp at hc2p
                    | some q =>
                      rw [hpu2] at hc2p
                      simp only [Option.elim_some, Option.some.injEq, Sum.inr.injEq] at hc2p
                      have hs2 : s2 = s := (Sigma.mk.inj hc2p).1
                      subst s2
                      have hq : q = u := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hc2p).2)).2
                      subst q
                      have hu0 := exhaustionTreeDepth_eq_zero_of_parent_none (K - s.1) u hpu
                      have hd := exhaustionTreeDepth_parent_succ (K - s.1) u2 u hpu2
                      simp only [blockerEdgeWeightTop, hpu2]
                      omega
            -- At `p = z_s`, every OTHER neighbor has weight `≠ s.1 + 2 + j.1` (so if `≤ a`, then `≤ a - 1`)
            have hp_le : predAt G' w' p (.inr (x, .inr (.inr ⟨s, j, u⟩))) ≤ s.1 + 1 + j.1 := by
              have hp_eq : p = .inr (x, .inl s.castSucc) := by simp [p, blockerParent, hpu]
              rw [hp_eq]
              unfold predAt; classical
              refine Finset.sup_le fun z hz => ?_
              rcases Finset.mem_filter.1 hz with ⟨_, hza, hzne, hwle⟩
              have hwe' : w' s(.inr (x, .inl s.castSucc), .inr (x, .inr (.inr ⟨s, j, u⟩))) =
                  s.1 + 2 + j.1 := by rw [Sym2.eq_swap, ← hp_eq, hwa]
              rw [hwe'] at hwle
              rcases hchild_adj x (.inl s.castSucc) z hza with rfl | ⟨c2, rfl, hc2p⟩
              · -- Parent of `z_s` is `z_{s+1}`, weight `s.1 + 1`
                dsimp only [w']
                rw [canonicalBlockerWeightTop_parent]
                simp only [blockerEdgeWeightTop, Fin.val_castSucc, s.isLt, ↓reduceIte]; omega
              · rw [Sym2.eq_swap]
                have hwc2 : w' s(.inr (x, c2), .inr (x, .inl s.castSucc)) =
                    blockerEdgeWeightTop K k topW c2 := by
                  simpa [hc2p] using canonicalBlockerWeightTop_parent K k topW wG x c2
                rw [Sym2.eq_swap] at hwle
                rw [hwc2] at hwle ⊢
                cases c2 with
                | inl i' =>
                  simp only [blockerParent] at hc2p
                  split_ifs at hc2p with hi'
                  have hi_eq := Fin.ext_iff.1 (Sum.inl.inj (Option.some.inj hc2p))
                  simp only [Fin.val_castSucc] at hi_eq
                  have hi'' : i'.1 < K - k := by omega
                  simp only [blockerEdgeWeightTop, hi'', ↓reduceIte]; omega
                | inr c'' =>
                  cases c'' with
                  | inl s' =>
                    simp only [blockerParent, Option.some.injEq, Sum.inl.injEq] at hc2p
                    have hs' : s' = s := Fin.ext (by
                      have := Fin.ext_iff.1 hc2p; simpa using this)
                    subst s'
                    simp only [blockerEdgeWeightTop]; omega
                  | inr tr2 =>
                    rcases tr2 with ⟨s2, j2, u2⟩
                    simp only [blockerParent] at hc2p
                    cases hpu2 : exhaustionTreeParent (K - s2.1) u2 with
                    | none =>
                      rw [hpu2] at hc2p
                      simp only [Option.elim_none, Option.some.injEq, Sum.inl.injEq] at hc2p
                      have hs2 : s2 = s := Fin.ext (by
                        have := Fin.ext_iff.1 hc2p; simpa using this)
                      subst s2
                      have hu2_eq : u2 = u := by
                        have hroot : ∀ (m : ℕ) (a b : ExhaustionTreeVert m),
                            exhaustionTreeParent m a = none → exhaustionTreeParent m b = none → a = b := by
                          intro m a b ha hb'
                          cases m with
                          | zero => cases a; cases b; rfl
                          | succ m' =>
                            cases a with
                            | none =>
                              cases b with
                              | none => rfl
                              | some _ => simp [exhaustionTreeParent] at hb'
                            | some _ => simp [exhaustionTreeParent] at ha
                        exact hroot (K - s.1) u2 u hpu2 hpu
                      subst u2
                      have hj2_ne : j2 ≠ j := fun h => hzne (by rw [h])
                      have hj2_val : j2.1 ≠ j.1 := fun h => hj2_ne (Fin.ext h)
                      simp only [blockerEdgeWeightTop, hpu2] at hwle ⊢
                      omega
                    | some _ => rw [hpu2] at hc2p; simp at hc2p
            omega
          | some q =>
            -- Internal edge of `T_{K - s.1}` at depth `d`: every child of `u` has depth `d + 1 > d`,
            -- so `predAt u p = 0`!
            left
            apply predAt_eq_zero_of_forall_gt
            intro z hza hzp
            rw [hwe]; simp only [blockerEdgeWeightTop, hpu]
            rcases hchild_adj x (.inr (.inr ⟨s, j, u⟩)) z hza with h1 | ⟨c2, rfl, hc2p⟩
            · exact absurd h1 hzp
            · rw [Sym2.eq_swap]
              have hwc2 : w' s(.inr (x, c2), .inr (x, .inr (.inr ⟨s, j, u⟩))) =
                  blockerEdgeWeightTop K k topW c2 := by
                simpa [hc2p] using canonicalBlockerWeightTop_parent K k topW wG x c2
              rw [hwc2]
              cases c2 with
              | inl _ => simp only [blockerParent] at hc2p; split_ifs at hc2p; cases hc2p
              | inr c'' =>
                cases c'' with
                | inl _ => simp [blockerParent] at hc2p
                | inr tr2 =>
                  rcases tr2 with ⟨s2, j2, u2⟩
                  simp only [blockerParent] at hc2p
                  cases hpu2 : exhaustionTreeParent (K - s2.1) u2 with
                  | none => rw [hpu2] at hc2p; simp at hc2p
                  | some q2 =>
                    rw [hpu2] at hc2p
                    simp only [Option.elim_some, Option.some.injEq, Sum.inr.injEq] at hc2p
                    have hs2 : s2 = s := (Sigma.mk.inj hc2p).1
                    subst s2
                    have hq2 : q2 = u := (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hc2p).2)).2
                    subst q2
                    have hd := exhaustionTreeDepth_parent_succ (K - s.1) u2 u hpu2
                    simp only [blockerEdgeWeightTop, hpu2]
                    omega
    -- Dispatch all edges of `G'`
    intro a b hab
    rcases hdir a b hab with ⟨u, v, rfl, rfl, huv⟩ | ⟨x, c, rfl, rfl⟩ | ⟨x, c, rfl, rfl⟩
    · -- Host edge `(.inl u, .inl v)` of weight `wG s(u, v) ≤ kG < topW`: blocker edges weigh `topW`
      -- and cannot enter `predAt`!
      have hpred_host : ∀ (x y : V), G.Adj x y →
          predAt G' w' (.inl x) (.inl y) = predAt G wG x y := by
        intro x y hxy
        have hwxy : w' s(.inl x, .inl y) = wG s(x, y) := rfl
        have hxy_lt : wG s(x, y) < topW := lt_of_le_of_lt (hw x y hxy).2 hkG
        apply le_antisymm
        · unfold predAt; classical
          refine Finset.sup_le fun z hz => ?_
          rcases Finset.mem_filter.1 hz with ⟨_, hza, hzne, hwle⟩
          rw [hwxy] at hwle
          dsimp only [G', attachBlockers] at hza
          rw [SimpleGraph.fromRel_adj] at hza
          rcases hza.2 with h1 | h2
          · cases z with
            | inl w0 =>
              have hne : w0 ≠ y := fun h => hzne (by rw [h])
              exact Finset.le_sup (f := fun z => wG s(x, z))
                (Finset.mem_filter.2 ⟨Finset.mem_univ w0, h1, hne, hwle⟩)
            | inr _ => exact False.elim h1
          · cases z with
            | inl w0 =>
              have hne : w0 ≠ y := fun h => hzne (by rw [h])
              exact Finset.le_sup (f := fun z => wG s(x, z))
                (Finset.mem_filter.2 ⟨Finset.mem_univ w0, h2.symm, hne, hwle⟩)
            | inr yd =>
              dsimp only at h2
              cases hpd : blockerParent K k yd.2 with
              | none =>
                rw [hpd] at h2
                have hwtop : w' s(.inl x, .inr yd) = topW := by
                  have h1 : yd.2 = .inl ⟨K - k, by omega⟩ := by
                    cases hc2 : yd.2 with
                    | inl i' =>
                      rw [hc2] at hpd; simp only [blockerParent] at hpd
                      split_ifs at hpd with hi'
                      have hi_lt := i'.isLt
                      have hi_eq : i'.1 = K - k := by omega
                      exact congrArg Sum.inl (Fin.ext hi_eq)
                    | inr c'' =>
                      rw [hc2] at hpd; cases c'' <;> simp [blockerParent] at hpd
                  simp [w', canonicalBlockerWeightTop, canonicalPairWeightTop, h1,
                    blockerEdgeWeightTop]
                rw [hwtop] at hwle; omega
              | some _ => rw [hpd] at h2; cases h2
        · unfold predAt; classical
          refine Finset.sup_le fun z hz => ?_
          rcases Finset.mem_filter.1 hz with ⟨_, hza, hzne, hwle⟩
          have hza' : G'.Adj (.inl x) (.inl z) := by
            dsimp only [G', attachBlockers]
            rw [SimpleGraph.fromRel_adj]
            exact ⟨fun h => hza.ne (Sum.inl.inj h), Or.inl hza⟩
          exact Finset.le_sup (f := fun z' => w' s(.inl x, z'))
            (Finset.mem_filter.2 ⟨Finset.mem_univ (.inl z : V ⊕ V × BlockerVert K k), hza',
              fun h => hzne (Sum.inl.inj h), hwle⟩)
      rw [hpred_host u v huv, hpred_host v u huv.symm]
      by_cases hu0 : predAt G wG u v = 0
      · exact Or.inl hu0
      · by_cases hv0 : predAt G wG v u = 0
        · exact Or.inr (Or.inl hv0)
        · right; right
          exact predAt_sum_le_of_pr hb h4 hpr huv (Nat.pos_of_ne_zero hu0) (Nat.pos_of_ne_zero hv0)
    · exact hblk_edge x c
    · rcases hblk_edge x c with h1 | h2 | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · right; right; rw [Sym2.eq_swap, Nat.add_comm]; exact h3
  exact ⟨hinto, hpr', fun _ _ _ => rfl⟩

/-- Lemma C (canonical weighting): a PR weighting `wG` of `G` into `[k]` extends via
`canonicalBlockerWeight` to a PR weighting of `G + B_{K,k}` into `[K]`. -/
theorem lemmaC_aux {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (K k : ℕ) (hk : 1 ≤ k) (hK : k < K) (hb : IsBip G side) (h4 : C4Free G)
    (wG : Sym2 V → ℕ) (hw : IntoK G wG k) (hpr : SatisfiesPR G wG) :
    IntoK (attachBlockers G K k) (canonicalBlockerWeight K k wG) K ∧
    SatisfiesPR (attachBlockers G K k) (canonicalBlockerWeight K k wG) ∧
    ∀ u v, G.Adj u v → canonicalBlockerWeight K k wG s(.inl u, .inl v) = wG s(u, v) := by
  have h := lemmaC_general G side K k k K hk hK le_rfl hK (by omega) hb h4 wG hw hpr
  rwa [canonicalBlockerWeightTop_eq_canonical] at h

/-! ## Theorem B (weighting transfer: B1 `2k ≤ K + 1` and B2 `(K, k) = (4, 3)`) -/

/-- Theorem B (weighting transfer): for `K > k ≥ 1`, C4-free bipartite `G`, and either
`2k ≤ K + 1` or `(K, k) = (4, 3)`, `G` has a PR weighting into `[k]` iff `G + B_{K,k}` has a
PR weighting into `[K]`. -/
theorem theoremB_aux {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (K k : ℕ) (hk : 1 ≤ k) (hK : k < K) (hb : IsBip G side) (h4 : C4Free G)
    (hKk : 2 * k ≤ K + 1 ∨ (K = 4 ∧ k = 3)) :
    HasPRWeighting G k ↔ HasPRWeighting (attachBlockers G K k) K := by
  constructor
  · rintro ⟨wG, hw, hpr⟩
    obtain ⟨h1, h2, _⟩ := lemmaC_aux G side K k hk hK hb h4 wG hw hpr
    exact ⟨canonicalBlockerWeight K k wG, h1, h2⟩
  · rintro ⟨w, hw, hpr⟩
    set G' := attachBlockers G K k
    have hb' : IsBip G' (attachBip side K k) := (attachBlockers_extendsBip G side K k hb).1
    have h4' : C4Free G' := attachBlockers_c4Free h4 K k
    have hw1 : IsWeighting G' w := fun a b h => (hw a b h).1
    -- Extract `(m_x, mu_x)` from Lemma G at every host vertex `x : V`
    let sLast : Fin (K - k) := ⟨K - k - 1, by omega⟩
    let zt : V → V ⊕ V × BlockerVert K k := fun x => .inr (x, .inl sLast.succ)
    let ztm1 : V → V ⊕ V × BlockerVert K k := fun x => .inr (x, .inl sLast.castSucc)
    have hG_at : ∀ x : V,
        G'.Adj (zt x) (.inl x) ∧
        K - k ≤ w s(ztm1 x, zt x) ∧
        w s(ztm1 x, zt x) < w s(zt x, .inl x) ∧
        w s(zt x, .inl x) ≤ K ∧
        predAt G' w (zt x) (.inl x) = w s(ztm1 x, zt x) := by
      intro x
      have hblk := hasAttachedBlocker_attachBlockers G K k x
      have hlg := (lemmaG_aux G' (attachBip side K k) K k hk hK (.inl x) _ hb' h4' hblk w hw hpr).2.2
        sLast (by simp [sLast]; omega)
      dsimp only at hlg
      have hadj : G'.Adj (zt x) (.inl x) := by
        dsimp only [G', attachBlockers]
        rw [SimpleGraph.fromRel_adj]
        refine ⟨(by intro h; cases h), Or.inl ?_⟩
        have hp : blockerParent K k (.inl sLast.succ) = none := by
          simp only [blockerParent, Fin.val_succ, sLast, dite_eq_right_iff]
          intro h; omega
        dsimp only [zt]; rw [hp]; rfl
      exact ⟨hadj, hlg.1, hlg.2.1, hlg.2.2.1, hlg.2.2.2⟩
    have hadj_host : ∀ u v : V, G.Adj u v → G'.Adj (.inl u) (.inl v) := by
      intro u v huv
      dsimp only [G', attachBlockers]
      rw [SimpleGraph.fromRel_adj]
      exact ⟨fun h => huv.ne (Sum.inl.inj h), Or.inl huv⟩
    -- Helper: F2 applied at `e_x = (.inl x, zt x)` gives: if `w(xa) ≤ m_x`, then `w(xa) + mu_x ≤ m_x`
    have hF2_host : ∀ x a : V, G.Adj x a → w s(.inl x, .inl a) ≤ w s(zt x, .inl x) →
        w s(.inl x, .inl a) + w s(ztm1 x, zt x) ≤ w s(zt x, .inl x) := by
      intro x a hxa hle
      obtain ⟨hadj_x, hmu_ge, _, _, hpred_x⟩ := hG_at x
      have hne : (.inl a : V ⊕ V × BlockerVert K k) ≠ zt x := fun h => by cases h
      have hle' : w s(.inl x, .inl a) ≤ w s(.inl x, zt x) := by
        rwa [Sym2.eq_swap (a := Sum.inl x) (b := zt x)]
      have hf2 := pr_F2 hb' h4' hw1 hpr hadj_x.symm (hadj_host x a hxa) hne
        (by rw [hpred_x]; omega) hle'
      rw [hpred_x, Sym2.eq_swap (a := Sum.inl x) (b := zt x)] at hf2
      exact hf2
    rcases hKk with hB1 | ⟨rfl, rfl⟩
    · -- Case B1 (`2 * k ≤ K + 1`): every host edge has weight `≤ k`
      let wG : Sym2 V → ℕ := fun e => w (Sym2.map Sum.inl e)
      have hwG_le : ∀ x a : V, G.Adj x a → w s(.inl x, .inl a) ≤ k := by
        intro x a hxa
        by_contra hgt
        obtain ⟨hadj_x, hmux_ge, hmux_lt, hmx_le, _⟩ := hG_at x
        obtain ⟨hadj_a, hmua_ge, hmua_lt, hma_le, _⟩ := hG_at a
        have hgt_mx : w s(zt x, .inl x) < w s(.inl x, .inl a) := by
          by_contra hle
          have hf2 := hF2_host x a hxa (by omega)
          omega
        have hgt_ma : w s(zt a, .inl a) < w s(.inl x, .inl a) := by
          by_contra hle
          have hf2 := hF2_host a x hxa.symm (by rw [Sym2.eq_swap]; omega)
          rw [Sym2.eq_swap] at hf2
          omega
        -- PR at host edge `(.inl x, .inl a)` with `zt x` and `zt a` gives `m_x + m_a ≤ w(xa) ≤ K`
        have hne1 : zt x ≠ .inl a := fun h => by cases h
        have hne2 : .inl x ≠ zt a := fun h => by cases h
        have hpr_xa := satisfiesPR_apply_c4Free hb' h4' hpr hne1 hne2
          hadj_x (hadj_host x a hxa) hadj_a.symm (by omega)
          (by rw [Sym2.eq_swap (a := Sum.inl a) (b := zt a)]; omega)
        have hle_K : w s(.inl x, .inl a) ≤ K := (hw _ _ (hadj_host x a hxa)).2
        rw [Sym2.eq_swap (a := Sum.inl a) (b := zt a)] at hpr_xa
        omega
      refine ⟨wG, ?_, ?_⟩
      · intro u v huv
        exact ⟨(hw _ _ (hadj_host u v huv)).1, hwG_le u v huv⟩
      · intro a b c d hac hbd _ hab hbc hcd _ _ _ h1 h2
        exact satisfiesPR_apply_c4Free hb' h4' hpr
          (fun h => hac (Sum.inl.inj h)) (fun h => hbd (Sum.inl.inj h))
          (hadj_host a b hab) (hadj_host b c hbc) (hadj_host c d hcd) h1 h2
    · -- Case B2 (`(K, k) = (4, 3)`): Fact alpha + truncation `w''(g) = min (w g) 3`
      have hFactAlpha : ∀ x a : V, G.Adj x a → w s(.inl x, .inl a) = 4 →
          w s(zt x, .inl x) = 2 ∧ w s(ztm1 x, zt x) = 1 ∧
          ∀ y : V, G.Adj x y → y ≠ a → w s(.inl x, .inl y) = 1 := by
        intro x a hxa hw4
        obtain ⟨hadj_x, hmux_ge, hmux_lt, hmx_le, _⟩ := hG_at x
        obtain ⟨hadj_a, hmua_ge, hmua_lt, hma_le, _⟩ := hG_at a
        have hmx_lt4 : w s(zt x, .inl x) < 4 := by
          by_contra hge
          have hf2 := hF2_host x a hxa (by omega)
          omega
        have hma_lt4 : w s(zt a, .inl a) < 4 := by
          by_contra hge
          have hf2 := hF2_host a x hxa.symm (by rw [Sym2.eq_swap]; omega)
          rw [Sym2.eq_swap] at hf2
          omega
        have hne1 : zt x ≠ .inl a := fun h => by cases h
        have hne2 : .inl x ≠ zt a := fun h => by cases h
        have hpr_xa := satisfiesPR_apply_c4Free hb' h4' hpr hne1 hne2
          hadj_x (hadj_host x a hxa) hadj_a.symm (by omega)
          (by rw [Sym2.eq_swap (a := Sum.inl a) (b := zt a)]; omega)
        rw [Sym2.eq_swap (a := Sum.inl a) (b := zt a)] at hpr_xa
        have hmx2 : w s(zt x, .inl x) = 2 := by omega
        have hmux1 : w s(ztm1 x, zt x) = 1 := by omega
        have hma2 : w s(zt a, .inl a) = 2 := by omega
        refine ⟨hmx2, hmux1, ?_⟩
        intro y hxy hya
        -- PR at `(.inl x, .inl a)` with `(.inl y, .inl x)` and `(.inl a, zt a)` gives `w(xy) ≤ 2`
        have hxy_le2 : w s(.inl x, .inl y) ≤ 2 := by
          have hwxy_le4 : w s(.inl y, .inl x) ≤ 4 := (hw _ _ (hadj_host y x hxy.symm)).2
          have hpr_y := satisfiesPR_apply_c4Free hb' h4' hpr
            (fun h => hya (Sum.inl.inj h)) hne2
            (hadj_host y x hxy.symm) (hadj_host x a hxa) hadj_a.symm
            (by omega) (by rw [Sym2.eq_swap (a := Sum.inl a) (b := zt a)]; omega)
          rw [Sym2.eq_swap (a := Sum.inl y) (b := Sum.inl x),
            Sym2.eq_swap (a := Sum.inl a) (b := zt a)] at hpr_y
          omega
        -- Then F2 at `e_x` (`m_x = 2`, `mu_x = 1`) forces `w(xy) + 1 ≤ 2`, i.e., `w(xy) = 1`!
        have hf2 := hF2_host x y hxy (by omega)
        have hwpos : 1 ≤ w s(.inl x, .inl y) := (hw _ _ (hadj_host x y hxy)).1
        omega
      let w'' : Sym2 V → ℕ := fun e => min (w (Sym2.map Sum.inl e)) 3
      refine ⟨w'', ?_, ?_⟩
      · intro u v huv
        have h1 := (hw _ _ (hadj_host u v huv)).1
        change 1 ≤ min (w s(Sum.inl u, Sum.inl v)) 3 ∧ min (w s(Sum.inl u, Sum.inl v)) 3 ≤ 3
        omega
      · intro a b c d hac hbd _ hab hbc hcd _ _ _ h1 h2
        have hbc_le4 : w s(.inl b, .inl c) ≤ 4 := (hw _ _ (hadj_host b c hbc)).2
        have hab_le4 : w s(.inl a, .inl b) ≤ 4 := (hw _ _ (hadj_host a b hab)).2
        have hcd_le4 : w s(.inl c, .inl d) ≤ 4 := (hw _ _ (hadj_host c d hcd)).2
        change min (w s(Sum.inl a, Sum.inl b)) 3 ≤ min (w s(Sum.inl b, Sum.inl c)) 3 at h1
        change min (w s(Sum.inl c, Sum.inl d)) 3 ≤ min (w s(Sum.inl b, Sum.inl c)) 3 at h2
        change min (w s(Sum.inl a, Sum.inl b)) 3 + min (w s(Sum.inl c, Sum.inl d)) 3 ≤
          min (w s(Sum.inl b, Sum.inl c)) 3
        by_cases hbc4 : w s(.inl b, .inl c) = 4
        · -- `w(bc) = 4`: Fact alpha forces `w(ab) = 1` and `w(cd) = 1`, so `1 + 1 ≤ 3`!
          have hba1 := (hFactAlpha b c hbc hbc4).2.2 a hab.symm hac
          have hcd1 := (hFactAlpha c b hbc.symm (by rwa [Sym2.eq_swap])).2.2 d hcd hbd.symm
          rw [Sym2.eq_swap] at hba1
          omega
        · by_cases hab4 : w s(.inl a, .inl b) = 4
          · -- `w(ab) = 4`: Fact alpha at `(b, a)` forces `w(bc) = 1`, contradicting `min 4 3 ≤ w(bc)`!
            have hbc1 := (hFactAlpha b a hab.symm (by rwa [Sym2.eq_swap])).2.2 c hbc hac.symm
            omega
          · by_cases hcd4 : w s(.inl c, .inl d) = 4
            · -- `w(cd) = 4`: Fact alpha at `(c, d)` forces `w(bc) = 1`, contradicting `min 4 3 ≤ w(bc)`!
              have hcb1 := (hFactAlpha c d hcd hcd4).2.2 b hbc.symm hbd
              rw [Sym2.eq_swap] at hcb1
              omega
            · -- None of `ab, bc, cd` has weight 4: all three are `≤ 3`, so `w'' = w` on all three!
              have hpr_orig := satisfiesPR_apply_c4Free hb' h4' hpr
                (fun h => hac (Sum.inl.inj h)) (fun h => hbd (Sum.inl.inj h))
                (hadj_host a b hab) (hadj_host b c hbc) (hadj_host c d hcd)
                (by omega) (by omega)
              omega

end ReadabilityFixedKBipartiteReduction
