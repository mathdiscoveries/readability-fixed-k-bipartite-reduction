/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Lattice.Nat

set_option autoImplicit false

/-! Statements for the high-girth P4-rule characterization and forcing-tree reductions
from `k = 3` bipartite readability to larger fixed-`k` bipartite and digraph overlap readability.

A finite simple bipartite graph `G = (V_s, V_p, E)` is represented as `G : SimpleGraph V` on
`[Fintype V]` with bipartition `side : V → Bool` (`false` for `V_s`, `true` for `V_p`). Strings
over an unrestricted alphabet are `List ℕ`; whole-string overlaps count for bipartite graphs, and
labels need not be distinct. For digraphs `D = (V, A)`, overlap labelings use one common length
`L`, distinct labels, and proper overlaps `0 < ov(ℓ(x), ℓ(y)) < L` over all ordered pairs `(x, y)`
including loops `x = y`.

Contents: `r(G) = 0 ↔ E = ∅`; Lemma 1 (padding); Lemma 2 (necessity, arXiv:1504.04616 Lemma 3.1);
Lemma 3 (forests, arXiv:1504.04616 Section 3.1 construction and Lemma 3.3 tree case); Lemma 4
(locality via descending walks); Theorem A (girth `≥ 6k + 6` or forest); Proposition A' (girth
`≥ 4k + 6` or forest); Lemma E and Corollary E1 (exhaustion trees of arXiv:1504.04616
Theorem 4.3); Lemma G (blocker forcing); Lemma C (canonical blocker weighting); Theorem B
(weighting transfer for `K ≥ 2k - 1` or `(K, k) = (4, 3)`); Lemma P (properties of `G + B_{K,k}`);
Theorem C (reduction from `3` to every `K ≥ 4`); Lemma D (digraph embedding `r(D_G) = r(G) + 1`,
`≥` direction arXiv:1504.04616 Lemma A.1); Proposition 6.1 (gap preservation); Section 8 item 4
(degree bound `r(G) ≤ 2^(Δ - 1)`); and the unconditional reduction cores and polynomial-size
certificate equivalences for Corollaries C1 and D1 (the NP-completeness wrappers and conditional
dependence on `readability-three` Theorem 2 stay outside Lean; arXiv:1805.04765 Theorem 4 gives
polynomial-time decision of `r(G) ≤ 2`). -/

@[expose] public section

namespace ReadabilityFixedKBipartiteReduction

/-! ## Strings, overlaps, and bipartite readability -/

/-- String `x` overlaps `y` by `i` (`1 ≤ i ≤ min(|x|, |y|)`): the suffix of `x` of length `i`
equals the prefix of `y` of length `i`. -/
def OverlapsBy {α : Type*} (x y : List α) (i : ℕ) : Prop :=
  1 ≤ i ∧ ∃ z : List α, z.length = i ∧ z <:+ x ∧ z <+: y

/-- `ov(x, y)`: the least `i` with `1 ≤ i ≤ min(|x|, |y|)` such that the length-`i` suffix of `x`
equals the length-`i` prefix of `y`, or `0` if there is none. -/
def ov {α : Type*} [DecidableEq α] (x y : List α) : ℕ :=
  ((List.range' 1 (min x.length y.length)).find? fun i =>
    decide ((x.reverse.take i).reverse = y.take i)).getD 0

/-- `G` is bipartite with parts `V_s = {v | side v = false}` and `V_p = {v | side v = true}`. -/
def IsBip {V : Type*} (G : SimpleGraph V) (side : V → Bool) : Prop :=
  G.IsBipartiteWith {v | side v = false} {v | side v = true}

/-- An overlap labeling of bipartite `(G, side)` over `ℕ`: for all `u ∈ V_s` and `v ∈ V_p`,
`uv ∈ E` iff `ov(ℓ(u), ℓ(v)) > 0`. Labels need not be distinct. -/
def IsOverlapLabeling {V : Type*} (G : SimpleGraph V) (side : V → Bool)
    (ℓ : V → List ℕ) : Prop :=
  ∀ u v, side u = false → side v = true → (G.Adj u v ↔ 0 < ov (ℓ u) (ℓ v))

/-- `G` admits an overlap labeling in which every vertex label has length exactly `L`. -/
def HasExactLabeling {V : Type*} (G : SimpleGraph V) (side : V → Bool) (L : ℕ) : Prop :=
  ∃ ℓ : V → List ℕ, (∀ x, (ℓ x).length = L) ∧ IsOverlapLabeling G side ℓ

/-- `r(G) ≤ k`: `G` admits an overlap labeling of some common length `L ≤ k`. -/
def ReadLe {V : Type*} (G : SimpleGraph V) (side : V → Bool) (k : ℕ) : Prop :=
  ∃ L ≤ k, HasExactLabeling G side L

/-- The bipartite readability `r(G)`: the least `L` admitting an overlap labeling with all
strings of length exactly `L`. -/
noncomputable def readability {V : Type*} (G : SimpleGraph V) (side : V → Bool) : ℕ :=
  sInf {L : ℕ | HasExactLabeling G side L}

/-- Strong twin-freeness: no two distinct vertices have the same open neighbourhood. -/
def TwinFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x y, G.neighborSet x = G.neighborSet y → x = y

/-- `G` contains no 4-cycle as a subgraph. -/
def C4Free {V : Type*} (G : SimpleGraph V) : Prop :=
  (SimpleGraph.cycleGraph 4).Free G

/-- Maximum degree `Δ(G)` of a finite simple graph (`0` if `V` is empty). -/
noncomputable def maxDeg {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  open Classical in G.maxDegree

/-! ## Edge weightings, P4-rule (PR), and predecessor weight -/

/-- A weighting assigns a positive integer (`≥ 1`) to every edge of `G`. -/
def IsWeighting {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℕ) : Prop :=
  ∀ u v, G.Adj u v → 1 ≤ w s(u, v)

/-- A weighting into `[k] = {1, ..., k}` assigns every edge of `G` a value in `1 .. k`. -/
def IntoK {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℕ) (k : ℕ) : Prop :=
  ∀ u v, G.Adj u v → 1 ≤ w s(u, v) ∧ w s(u, v) ≤ k

/-- P4-rule (PR): for every induced 4-vertex path `a - b - c - d`, if `w(bc) ≥ w(ab)` and
`w(bc) ≥ w(cd)`, then `w(bc) ≥ w(ab) + w(cd)`. -/
def SatisfiesPR {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℕ) : Prop :=
  ∀ a b c d, a ≠ c → b ≠ d → a ≠ d →
    G.Adj a b → G.Adj b c → G.Adj c d →
    ¬G.Adj a c → ¬G.Adj b d → ¬G.Adj a d →
    w s(a, b) ≤ w s(b, c) → w s(c, d) ≤ w s(b, c) →
    w s(a, b) + w s(c, d) ≤ w s(b, c)

/-- `G` admits a PR weighting into `[k]`. -/
def HasPRWeighting {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ w, IntoK G w k ∧ SatisfiesPR G w

/-- Symmetric overlap weight on ordered vertex pairs: `ov(ℓ(a), ℓ(b))` when `a ∈ V_s, b ∈ V_p`,
`ov(ℓ(b), ℓ(a))` when `b ∈ V_s, a ∈ V_p`, and `0` on same-side pairs. -/
def pairOverlapWeight {V : Type*} (side : V → Bool) (ℓ : V → List ℕ) (a b : V) : ℕ :=
  (if side a = false ∧ side b = true then ov (ℓ a) (ℓ b) else 0) +
  (if side b = false ∧ side a = true then ov (ℓ b) (ℓ a) else 0)

/-- The edge weighting `w_ℓ(uv) = ov(ℓ(u), ℓ(v))` (`u ∈ V_s, v ∈ V_p`) induced by `ℓ`. -/
def labelingWeight {V : Type*} (side : V → Bool) (ℓ : V → List ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨pairOverlapWeight side ℓ, fun _ _ => Nat.add_comm _ _⟩

/-- `pred_x(xy)`: the largest weight `≤ w(xy)` among edges incident to `x` other than `xy`, or `0`
if there is none. -/
noncomputable def predAt {V : Type*} [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℕ)
    (x y : V) : ℕ :=
  open Classical in
  (Finset.univ.filter fun z => G.Adj x z ∧ z ≠ y ∧ w s(x, z) ≤ w s(x, y)).sup
    (fun z => w s(x, z))

/-! ## Labeling construction of arXiv:1504.04616 Section 3.1 and descending walks -/

/-- An admissible processing order of `E(G)`: a duplicate-free list of all edges oriented
`V_s → V_p` in non-decreasing order of weight `w`. -/
def IsEdgeOrder {V : Type*} (G : SimpleGraph V) (side : V → Bool) (w : Sym2 V → ℕ)
    (order : List (V × V)) : Prop :=
  (∀ e ∈ order, side e.1 = false ∧ side e.2 = true ∧ G.Adj e.1 e.2) ∧
  (∀ u v, side u = false → side v = true → G.Adj u v → (u, v) ∈ order) ∧
  order.Nodup ∧
  order.Pairwise (fun e₁ e₂ => w s(e₁.1, e₁.2) ≤ w s(e₂.1, e₂.2))

/-- One step of the Section 3.1 labeling construction for edge `e = (u, v)` (`u ∈ V_s, v ∈ V_p`):
sets `ℓ(u) := ℓ(v) := b ++ A_e ++ a` where `A_e` consists of `w(e) - (|a| + |b|)` fresh symbols
`(s(u, v), 1), (s(u, v), 2), ...`. -/
def stepLabel {V : Type*} [DecidableEq V] (w : Sym2 V → ℕ)
    (ℓ : V → List (Sym2 V × ℕ)) (e : V × V) : V → List (Sym2 V × ℕ) :=
  let a := ℓ e.1
  let b := ℓ e.2
  let filler := (List.range' 1 (w s(e.1, e.2) - (a.length + b.length))).map (s(e.1, e.2), ·)
  let lbl := b ++ filler ++ a
  fun x => if x = e.1 ∨ x = e.2 then lbl else ℓ x

/-- The final labeling produced by the Section 3.1 construction starting from empty strings and
processing edges in `order`. -/
def buildLabeling {V : Type*} [DecidableEq V] (w : Sym2 V → ℕ)
    (order : List (V × V)) : V → List (Sym2 V × ℕ) :=
  order.foldl (stepLabel w) (fun _ => [])

/-- Edge `e₁` precedes edge `e₂` strictly in `order`. -/
def EdgeBefore {V : Type*} (order : List (V × V)) (e₁ e₂ : Sym2 V) : Prop :=
  ∃ i j : Fin order.length, i.1 < j.1 ∧
    s((order.get i).1, (order.get i).2) = e₁ ∧
    s((order.get j).1, (order.get j).2) = e₂

/-- A walk `x_0, ..., x_r` with edges `e_1, ..., e_r` is descending in `order` if
`e_1 > e_2 > ... > e_r` in the processing order. -/
def IsDescending {V : Type*} {G : SimpleGraph V} (order : List (V × V)) {x y : V}
    (p : G.Walk x y) : Prop :=
  p.edges.Pairwise (fun e₁ e₂ => EdgeBefore order e₂ e₁)

/-- `D(x)`: the set of edges that are the last edge of a nonempty descending walk starting at
`x`. -/
def DescLastEdges {V : Type*} (G : SimpleGraph V) (order : List (V × V)) (x : V) :
    Set (Sym2 V) :=
  {e | ∃ (y : V) (p : G.Walk x y), IsDescending order p ∧ p.edges.getLast? = some e}

/-- `orderH` is the restriction of processing order `order` to the edges of subgraph `H`. -/
def IsRestrictedOrder {V : Type*} (H : SimpleGraph V) (order orderH : List (V × V)) : Prop :=
  orderH.Sublist order ∧ ∀ e, e ∈ orderH ↔ e ∈ order ∧ H.Adj e.1 e.2

/-! ## Exhaustion trees `T_i`, blocker `B_{K,k}`, `G' = G + B_{K,k}`, and canonical weighting -/

/-- Vertex type of the exhaustion tree `T_i`: `T_0` is one vertex, and `T_{i+1}` is a root
(`none`) joined to the roots of `i + 1` disjoint copies of `T_i`. -/
def ExhaustionTreeVert : ℕ → Type
  | 0 => Unit
  | i + 1 => Option (Fin (i + 1) × ExhaustionTreeVert i)

instance exhaustionTreeVertFintype (i : ℕ) : Fintype (ExhaustionTreeVert i) :=
  Nat.rec (motive := fun i => Fintype (ExhaustionTreeVert i))
    (inferInstanceAs (Fintype Unit))
    (fun _ _ => inferInstanceAs (Fintype (Option (Fin _ × _)))) i

instance exhaustionTreeVertDecidableEq (i : ℕ) : DecidableEq (ExhaustionTreeVert i) :=
  Nat.rec (motive := fun i => DecidableEq (ExhaustionTreeVert i))
    (inferInstanceAs (DecidableEq Unit))
    (fun _ _ => inferInstanceAs (DecidableEq (Option (Fin _ × _)))) i

/-- Root vertex of the exhaustion tree `T_i`. -/
def exhaustionTreeRoot : (i : ℕ) → ExhaustionTreeVert i
  | 0 => ()
  | _ + 1 => none

/-- Parent map in `T_i` (`none` at the root). -/
def exhaustionTreeParent : (i : ℕ) → ExhaustionTreeVert i → Option (ExhaustionTreeVert i)
  | _ + 1, some (j, u) => some ((exhaustionTreeParent _ u).map (j, ·))
  | _, _ => none

/-- Depth of a vertex below the root in `T_i` (`0` at the root). -/
def exhaustionTreeDepth : (i : ℕ) → ExhaustionTreeVert i → ℕ
  | 0, () => 0
  | _ + 1, none => 0
  | _ + 1, some (_, u) => exhaustionTreeDepth _ u + 1

/-- The exhaustion tree `T_i` as a simple graph on `ExhaustionTreeVert i`. -/
def exhaustionTreeGraph (i : ℕ) : SimpleGraph (ExhaustionTreeVert i) :=
  SimpleGraph.fromRel fun a b => exhaustionTreeParent i a = some b

/-- Recursive vertex count `|T_i|`: `|T_0| = 1`, `|T_{i+1}| = 1 + (i + 1) |T_i|`. -/
def exhaustionTreeSize : ℕ → ℕ
  | 0 => 1
  | i + 1 => 1 + (i + 1) * exhaustionTreeSize i

/-- `φ` embeds a subgraph copy of `T_i` into `G` rooted at `v`. -/
def HasExhaustionTreeCopy {V : Type*} (G : SimpleGraph V) (i : ℕ) (v : V)
    (φ : ExhaustionTreeVert i → V) : Prop :=
  Function.Injective φ ∧ φ (exhaustionTreeRoot i) = v ∧
  ∀ a b, (exhaustionTreeGraph i).Adj a b → G.Adj (φ a) (φ b)

/-- Vertices of the blocker `B_{K,k}` other than its attachment vertex `x` (`t = K - k`):
`inl i` is spine vertex `z_i` (`0 ≤ i ≤ t`), `inr (inl s)` is pendant leaf `y_{s+1}` at `z_s`,
and `inr (inr ⟨s, j, u⟩)` is vertex `u` in the `j`-th of `K - (s + 1)` copies of `T_{K - s}`
joined at its root to `z_s`. -/
abbrev BlockerVert (K k : ℕ) :=
  Fin (K - k + 1) ⊕ Fin (K - k) ⊕
    Σ s : Fin (K - k), Fin (K - (s.1 + 1)) × ExhaustionTreeVert (K - s.1)

/-- Parent map inside `B_{K,k}` oriented toward the attachment vertex `x` (`none` at `z_t`). -/
def blockerParent (K k : ℕ) : BlockerVert K k → Option (BlockerVert K k)
  | .inl i => if h : i.1 + 1 < K - k + 1 then some (.inl ⟨i.1 + 1, h⟩) else none
  | .inr (.inl s) => some (.inl s.castSucc)
  | .inr (.inr ⟨s, j, u⟩) =>
    some ((exhaustionTreeParent (K - s.1) u).elim (.inl s.castSucc) fun p =>
      .inr (.inr ⟨s, j, p⟩))

/-- Formula for `|B_{K,k}| = 1 + ∑_{s=1..t} ((K - s) |T_{K-s+1}| + 2)` (indexed `s = 0..t-1`). -/
def blockerSize (K k : ℕ) : ℕ :=
  1 + ∑ s ∈ Finset.range (K - k), ((K - (s + 1)) * exhaustionTreeSize (K - s) + 2)

/-- The standalone tree `B_{K,k} + x` on `Option (BlockerVert K k)` with host vertex `none`. -/
def blockerWithHost (K k : ℕ) : SimpleGraph (Option (BlockerVert K k)) :=
  SimpleGraph.fromRel fun a b => match a, b with
    | none, _ => False
    | some c, d => d = blockerParent K k c

/-- `G'` contains a blocker `B_{K,k}` attached at `x` via `φ`, with non-`x` vertices having no
other neighbours in `G'`. -/
def HasAttachedBlocker {V : Type*} (G' : SimpleGraph V) (K k : ℕ) (x : V)
    (φ : Option (BlockerVert K k) → V) : Prop :=
  Function.Injective φ ∧ φ none = x ∧
  (∀ a b, G'.Adj (φ a) (φ b) ↔ (blockerWithHost K k).Adj a b) ∧
  (∀ (c : BlockerVert K k) (u : V), G'.Adj (φ (some c)) u → ∃ d, φ d = u)

/-- `G' = G + B_{K,k}`: host graph `G` with a separate blocker `B_{K,k}` attached at every host
vertex `x` (joining `z_t` to `x`). -/
def attachBlockers {V : Type*} (G : SimpleGraph V) (K k : ℕ) :
    SimpleGraph (V ⊕ V × BlockerVert K k) :=
  SimpleGraph.fromRel fun a b => match a, b with
    | .inl u, .inl v => G.Adj u v
    | .inl _, .inr _ => False
    | .inr (x, c), d => d = (blockerParent K k c).elim (.inl x) fun p => .inr (x, p)

/-- `s'` is a bipartition of `G' = G + B_{K,k}` extending `side` on the host vertices. -/
def ExtendsBip {V : Type*} (G : SimpleGraph V) (side : V → Bool) (K k : ℕ)
    (s' : V ⊕ V × BlockerVert K k → Bool) : Prop :=
  IsBip (attachBlockers G K k) s' ∧ ∀ x, s' (.inl x) = side x

/-- Canonical weight of the parent edge of blocker vertex `c` in `B_{K,k}`:
`f_s = z_{s-1} z_s` and `z_{s-1} y_s` get `s`; the `K - s` T-child edges at `z_{s-1}` get
`s + 1, ..., K`; an edge at depth `d` inside `T_{K-s+1}` gets `d`; and `e = z_t x` gets `K`. -/
def blockerEdgeWeight (K k : ℕ) : BlockerVert K k → ℕ
  | .inl i => if i.1 < K - k then i.1 + 1 else K
  | .inr (.inl s) => s.1 + 1
  | .inr (.inr ⟨s, j, u⟩) =>
    match exhaustionTreeParent (K - s.1) u with
    | none => s.1 + 2 + j.1
    | some _ => exhaustionTreeDepth (K - s.1) u

/-- Symmetric pair function for the canonical weighting extending `wG` to `G + B_{K,k}`. -/
def canonicalPairWeight {V : Type*} (K k : ℕ) (wG : Sym2 V → ℕ)
    (a b : V ⊕ V × BlockerVert K k) : ℕ :=
  match a, b with
  | .inl u, .inl v => wG s(u, v)
  | .inr (_, c), .inl _ => blockerEdgeWeight K k c
  | .inl _, .inr (_, c) => blockerEdgeWeight K k c
  | .inr (_, c₁), .inr (_, c₂) =>
    (if blockerParent K k c₁ = some c₂ then blockerEdgeWeight K k c₁ else 0) +
    (if blockerParent K k c₂ = some c₁ then blockerEdgeWeight K k c₂ else 0)

/-- The canonical weighting of `G' = G + B_{K,k}` extending host weighting `wG`. -/
def canonicalBlockerWeight {V : Type*} (K k : ℕ) (wG : Sym2 V → ℕ) :
    Sym2 (V ⊕ V × BlockerVert K k) → ℕ :=
  Sym2.lift ⟨canonicalPairWeight K k wG, fun a b =>
    match a, b with
    | .inl _, .inl _ => congrArg wG Sym2.eq_swap
    | .inr _, .inl _ => rfl
    | .inl _, .inr _ => rfl
    | .inr _, .inr _ => Nat.add_comm _ _⟩

/-! ## Source/sink digraph `D_G` and digraph readability -/

/-- `D_G`: the directed graph on `V_s ∪ V_p` with an arc `(u, v)` for each edge `uv ∈ E(G)` with
`u ∈ V_s` and `v ∈ V_p`. -/
def sourceSinkDigraph {V : Type*} (G : SimpleGraph V) (side : V → Bool) : V → V → Prop :=
  fun u v => G.Adj u v ∧ side u = false ∧ side v = true

/-- Digraph `(W, A)` admits an injective overlap labeling of common length `L`, where for all
ordered pairs `(x, y)` (including `x = y`), `(x, y) ∈ A ↔ 0 < ov(ℓ(x), ℓ(y)) < L`. -/
def HasDigraphLabeling {W : Type*} (A : W → W → Prop) (L : ℕ) : Prop :=
  ∃ ℓ : W → List ℕ, Function.Injective ℓ ∧ (∀ x, (ℓ x).length = L) ∧
    ∀ x y, A x y ↔ (0 < ov (ℓ x) (ℓ y) ∧ ov (ℓ x) (ℓ y) < L)

/-- `r(D) ≤ k`: digraph `(W, A)` admits an injective overlap labeling of some common length
`L ≤ k`. -/
def DReadLe {W : Type*} (A : W → W → Prop) (k : ℕ) : Prop :=
  ∃ L ≤ k, HasDigraphLabeling A L

/-- Digraph readability `r(D)`: the least `L` admitting an injective overlap labeling of `D`. -/
noncomputable def digraphReadability {W : Type*} (A : W → W → Prop) : ℕ :=
  sInf {L : ℕ | HasDigraphLabeling A L}

/-! ## Theorem statements -/

/-- Boundary property (Definitions): `r(G) = 0` iff `E(G)` is empty. -/
theorem readability_eq_zero_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (hb : IsBip G side) :
    readability G side = 0 ↔ ∀ u v, ¬G.Adj u v := by
  sorry

/-- Lemma 1 (padding): an overlap labeling with all strings of length `≤ L` (empty strings
allowed) yields one with all strings of length exactly `L` and the same weighting. -/
theorem lemma1_padding {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (_hb : IsBip G side) (L : ℕ) (ℓ : V → List ℕ)
    (hlen : ∀ x, (ℓ x).length ≤ L) (hlab : IsOverlapLabeling G side ℓ) :
    ∃ ℓ' : V → List ℕ, (∀ x, (ℓ' x).length = L) ∧ IsOverlapLabeling G side ℓ' ∧
      ∀ u v, side u = false → side v = true → ov (ℓ' u) (ℓ' v) = ov (ℓ u) (ℓ v) := by
  sorry

/-- Lemma 2 (necessity; arXiv:1504.04616 Lemma 3.1): the weighting of an overlap labeling
satisfies PR. -/
theorem lemma2_necessity {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (hb : IsBip G side) (ℓ : V → List ℕ) (hlab : IsOverlapLabeling G side ℓ) :
    SatisfiesPR G (labelingWeight side ℓ) := by
  sorry

/-- Lemma 3 (forests; re-proof of the tree case of arXiv:1504.04616 Lemma 3.3): on a bipartite
forest with a PR weighting, the Section 3.1 construction gives an overlap labeling whose weighting
is `w`. -/
theorem lemma3_forests {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (side : V → Bool) (hb : IsBip G side) (hf : G.IsAcyclic) (w : Sym2 V → ℕ)
    (hw : IsWeighting G w) (hpr : SatisfiesPR G w) (order : List (V × V))
    (ho : IsEdgeOrder G side w order) :
    ∀ u v, side u = false → side v = true →
      (G.Adj u v → ov (buildLabeling w order u) (buildLabeling w order v) = w s(u, v)) ∧
      (¬G.Adj u v → ov (buildLabeling w order u) (buildLabeling w order v) = 0) := by
  sorry

/-- Lemma 4 (locality): for a `C4`-free bipartite graph with a PR weighting into `[k]`,
(a) the final label at `x` depends only on `D(x)`, (b) symbol `(e, i)` occurs in `ℓ(x)` only if
`e ∈ D(x)`, and (c) every descending walk has at most `k + 1` edges. -/
theorem lemma4_locality {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (side : V → Bool) (k : ℕ) (hb : IsBip G side) (h4 : C4Free G) (w : Sym2 V → ℕ)
    (hw : IntoK G w k) (hpr : SatisfiesPR G w) (order : List (V × V))
    (ho : IsEdgeOrder G side w order) (x : V) :
    (∀ (H : SimpleGraph V) (orderH : List (V × V)),
      H ≤ G → DescLastEdges G order x ⊆ H.edgeSet → IsRestrictedOrder H order orderH →
        buildLabeling w orderH x = buildLabeling w order x) ∧
    (∀ (e : Sym2 V) (i : ℕ), (e, i) ∈ buildLabeling w order x → e ∈ DescLastEdges G order x) ∧
    (∀ (y : V) (p : G.Walk x y), IsDescending order p → p.length ≤ k + 1) := by
  sorry

/-- Theorem A (characterization): for `k ≥ 1` and bipartite `G` that is either a forest or of
girth `≥ 6k + 6`, `r(G) ≤ k` iff `E` has a PR weighting into `[k]`; moreover every PR weighting
into `[k]` is the weighting of an overlap labeling with all strings of length `k`. -/
theorem theoremA {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (k : ℕ) (hk : 1 ≤ k) (hb : IsBip G side) (hg : ((6 * k + 6 : ℕ) : ℕ∞) ≤ G.egirth) :
    (ReadLe G side k ↔ HasPRWeighting G k) ∧
    (∀ w, IntoK G w k → SatisfiesPR G w →
      ∃ ℓ : V → List ℕ, (∀ x, (ℓ x).length = k) ∧ IsOverlapLabeling G side ℓ ∧
        ∀ u v, side u = false → side v = true → G.Adj u v → ov (ℓ u) (ℓ v) = w s(u, v)) := by
  sorry

/-- Proposition A' (smaller girth): Theorem A holds with girth `≥ 4k + 6` in place of `6k + 6`. -/
theorem propA_prime {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (k : ℕ) (hk : 1 ≤ k) (hb : IsBip G side) (hg : ((4 * k + 6 : ℕ) : ℕ∞) ≤ G.egirth) :
    (ReadLe G side k ↔ HasPRWeighting G k) ∧
    (∀ w, IntoK G w k → SatisfiesPR G w →
      ∃ ℓ : V → List ℕ, (∀ x, (ℓ x).length = k) ∧ IsOverlapLabeling G side ℓ ∧
        ∀ u v, side u = false → side v = true → G.Adj u v → ov (ℓ u) (ℓ v) = w s(u, v)) := by
  sorry

/-- Lemma E (exhaustion trees): in a `C4`-free bipartite graph with a PR weighting into `[K]`, if
`T_i` (`i ≥ 1`) is rooted at `v` and `K - t₀ < i`, then not all `i` child edges of `v` in the copy
have weight `> t₀`. -/
theorem lemmaE {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (K : ℕ) (w : Sym2 V → ℕ) (i : ℕ) (hi : 1 ≤ i) (t₀ : ℤ) (v : V)
    (φ : ExhaustionTreeVert i → V)
    (hb : IsBip G side) (h4 : C4Free G) (hw : IntoK G w K) (hpr : SatisfiesPR G w)
    (ht : (K : ℤ) - t₀ < (i : ℤ)) (hcopy : HasExhaustionTreeCopy G i v φ) :
    ¬∀ u : ExhaustionTreeVert i,
      exhaustionTreeParent i u = some (exhaustionTreeRoot i) → t₀ < (w s(v, φ u) : ℤ) := by
  sorry

/-- Corollary E1 (exhaustion trees): in a `C4`-free bipartite graph with a PR weighting into `[K]`,
if `c` is joined by `cy` to the root `y` of a copy of `T_j` (`j ≥ 1`, not using `cy`) and another
edge `cc'` at `c` has the same weight `m` as `cy`, then `m ≤ K - j` (written `m + j ≤ K`). -/
theorem corollaryE1 {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (K : ℕ) (w : Sym2 V → ℕ) (j : ℕ) (hj : 1 ≤ j) (c y c' : V)
    (φ : ExhaustionTreeVert j → V)
    (hb : IsBip G side) (h4 : C4Free G) (hw : IntoK G w K) (hpr : SatisfiesPR G w)
    (hcy : G.Adj c y) (hcopy : HasExhaustionTreeCopy G j y φ)
    (hnotuse : ∀ a b, (exhaustionTreeGraph j).Adj a b → s(φ a, φ b) ≠ s(c, y))
    (hcc' : G.Adj c c') (hne : c' ≠ y) (heq : w s(c, c') = w s(c, y)) :
    w s(c, y) + j ≤ K := by
  sorry

/-- Lemma G (forcing): in a `C4`-free bipartite `G'` containing `B_{K,k}` (`K > k ≥ 1`,
`t = K - k`) attached at `x`, every PR weighting into `[K]` satisfies `w(z_{s-1} y_s) = w(f_s)`
for all `1 ≤ s ≤ t`, `w(f_s) = s` for `1 ≤ s < t`, and `K - k ≤ w(f_t) < w(e) ≤ K` with
`pred_{z_t}(e) = w(f_t)`. -/
theorem lemmaG {V : Type*} [Fintype V] (G' : SimpleGraph V) (side : V → Bool)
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
  sorry

/-- Lemma C (canonical weighting): a PR weighting `wG` of a `C4`-free bipartite `G` into `[k]`
extends by the canonical blocker weighting to a PR weighting of `G' = G + B_{K,k}` into `[K]`. -/
theorem lemmaC {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (K k : ℕ) (hk : 1 ≤ k) (hK : k < K) (hb : IsBip G side) (h4 : C4Free G)
    (wG : Sym2 V → ℕ) (hw : IntoK G wG k) (hpr : SatisfiesPR G wG) :
    IntoK (attachBlockers G K k) (canonicalBlockerWeight K k wG) K ∧
    SatisfiesPR (attachBlockers G K k) (canonicalBlockerWeight K k wG) ∧
    ∀ u v, G.Adj u v → canonicalBlockerWeight K k wG s(.inl u, .inl v) = wG s(u, v) := by
  sorry

/-- Theorem B (weighting transfer): for `K > k ≥ 1`, `C4`-free bipartite `G`, and `K ≥ 2k - 1`
(written `2k ≤ K + 1`) or `(K, k) = (4, 3)`, `G` has a PR weighting into `[k]` iff
`G' = G + B_{K,k}` has a PR weighting into `[K]`. -/
theorem theoremB {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (K k : ℕ) (hk : 1 ≤ k) (hK : k < K) (hb : IsBip G side) (h4 : C4Free G)
    (hKk : 2 * k ≤ K + 1 ∨ (K = 4 ∧ k = 3)) :
    HasPRWeighting G k ↔ HasPRWeighting (attachBlockers G K k) K := by
  sorry

/-- Lemma P (properties of `G'`): for bipartite `G` with `V(G)` nonempty and `K > k ≥ 1`,
`G' = G + B_{K,k}` is bipartite (extending `side`), connected iff `G` is, preserves girth, has
`Δ(G') = max(Δ(G) + 1, K + 1)`, has `|V(G')| = |V(G)| (1 + |B_{K,k}|)` with the closed-form
blocker size, and is strongly twin-free whether or not `G` is. -/
theorem lemmaP {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (side : V → Bool)
    (K k : ℕ) (hk : 1 ≤ k) (hK : k < K) (hb : IsBip G side) :
    (∃ s', ExtendsBip G side K k s') ∧
    ((attachBlockers G K k).Connected ↔ G.Connected) ∧
    (attachBlockers G K k).egirth = G.egirth ∧
    maxDeg (attachBlockers G K k) = max (maxDeg G + 1) (K + 1) ∧
    Fintype.card (V ⊕ V × BlockerVert K k) = Fintype.card V * (1 + blockerSize K k) ∧
    Fintype.card (BlockerVert K k) = blockerSize K k ∧
    TwinFree (attachBlockers G K k) := by
  sorry

/-- Theorem C (reduction from `3` to every `K ≥ 4`): for `K ≥ 4` and bipartite `G` of girth
`≥ 6K + 6` or a forest, `G + B_{K,3}` extends `side` to a bipartition `s'` and satisfies
`r(G) ≤ 3 ↔ r(G + B_{K,3}) ≤ K`. -/
theorem theoremC {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (K : ℕ) (hK : 4 ≤ K) (hb : IsBip G side) (hg : ((6 * K + 6 : ℕ) : ℕ∞) ≤ G.egirth) :
    (∃ s', ExtendsBip G side K 3 s') ∧
    ∀ s', ExtendsBip G side K 3 s' →
      (ReadLe G side 3 ↔ ReadLe (attachBlockers G K 3) s' K) := by
  sorry

/-- Lemma D (digraph embedding; `≥` direction arXiv:1504.04616 Lemma A.1): for bipartite `G` with
`E` nonempty, `r(D_G) = r(G) + 1`. -/
theorem lemmaD {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (hb : IsBip G side) (hE : ∃ u v, G.Adj u v) :
    digraphReadability (sourceSinkDigraph G side) = readability G side + 1 := by
  sorry

/-- Proposition 6.1 (the reduction keeps the gap at one): for `K ≥ 4` and bipartite `G` with
`V(G)` nonempty and girth `≥ 6K + 12`, `G' = G + B_{K,3}` has `r(G') ≥ K`,
`r(G') = K ↔ r(G) ≤ 3`, and `r(G') = K + 1` if `r(G) = 4`. -/
theorem prop6_1 {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (side : V → Bool)
    (K : ℕ) (hK : 4 ≤ K) (hb : IsBip G side) (hg : ((6 * K + 12 : ℕ) : ℕ∞) ≤ G.egirth) :
    (∃ s', ExtendsBip G side K 3 s') ∧
    ∀ s', ExtendsBip G side K 3 s' →
      K ≤ readability (attachBlockers G K 3) s' ∧
      (readability (attachBlockers G K 3) s' = K ↔ readability G side ≤ 3) ∧
      (readability G side = 4 → readability (attachBlockers G K 3) s' = K + 1) := by
  sorry

/-- Section 8 item 4 (degree bound): if `G` is bipartite with `Δ(G) ≥ 1` and is a forest or has
girth `≥ 6 · 2^(Δ - 1) + 6`, then `r(G) ≤ 2^(Δ - 1)`. -/
theorem sec8_degree_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (hb : IsBip G side) (hΔ : 1 ≤ maxDeg G)
    (hg : ((6 * 2 ^ (maxDeg G - 1) + 6 : ℕ) : ℕ∞) ≤ G.egirth) :
    ReadLe G side (2 ^ (maxDeg G - 1)) := by
  sorry

/-- Corollary C1 reduction core (unconditional; NP-completeness wrapper and `(H3)` stay outside
Lean): for `K ≥ 4` and `g : ℕ`, `G ↦ G + B_{K,3}` preserves connectedness, bipartiteness, and
twin-freeness, maps girth `≥ max(g, 6K + 6)` and `Δ ≤ 4` to girth `≥ g` and `Δ ≤ K + 1` with
linear size `|V(G)| (1 + |B_{K,3}|)`, and satisfies `r(G) ≤ 3 ↔ r(G + B_{K,3}) ≤ K`. -/
theorem c1_reduction_core {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (K g : ℕ) (hK : 4 ≤ K) (hb : IsBip G side) (hc : G.Connected) (ht : TwinFree G)
    (hg : ((max g (6 * K + 6) : ℕ) : ℕ∞) ≤ G.egirth) (hΔ : maxDeg G ≤ 4) :
    ∃ s', ExtendsBip G side K 3 s' ∧
      (attachBlockers G K 3).Connected ∧
      TwinFree (attachBlockers G K 3) ∧
      (g : ℕ∞) ≤ (attachBlockers G K 3).egirth ∧
      maxDeg (attachBlockers G K 3) ≤ K + 1 ∧
      Fintype.card (V ⊕ V × BlockerVert K 3) = Fintype.card V * (1 + blockerSize K 3) ∧
      (ReadLe G side 3 ↔ ReadLe (attachBlockers G K 3) s' K) := by
  sorry

/-- Corollary C1 NP membership certificate (unconditional): for fixed `K : ℕ`, `r(G) ≤ K` iff `G`
admits a length-`K` overlap labeling over at most `K |V|` symbols. -/
theorem c1_np_certificate {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (hb : IsBip G side) (K : ℕ) :
    ReadLe G side K ↔
      ∃ ℓ : V → List (Fin (K * Fintype.card V)),
        (∀ x, (ℓ x).length = K) ∧ IsOverlapLabeling G side (fun x => (ℓ x).map Fin.val) := by
  sorry

/-- Corollary D1 reduction core at `k = 4` (unconditional; uses girth `g' = max(g, 8)`):
for connected twin-free bipartite `G` of girth `≥ max(g, 8)` and `Δ(G) ≤ 4`, `G` has girth `≥ g`,
`Δ(G) ≤ 4`, and `r(G) ≤ 3 ↔ r(D_G) ≤ 4` (including the trivial case `E = ∅`). -/
theorem d1_reduction_core_four {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (g : ℕ) (hb : IsBip G side) (hc : G.Connected) (ht : TwinFree G)
    (hg : ((max g 8 : ℕ) : ℕ∞) ≤ G.egirth) (hΔ : maxDeg G ≤ 4) :
    (g : ℕ∞) ≤ G.egirth ∧ maxDeg G ≤ 4 ∧
      (ReadLe G side 3 ↔ DReadLe (sourceSinkDigraph G side) 4) := by
  sorry

/-- Corollary D1 reduction core at `k = K + 1 ≥ 5` (unconditional): for `K ≥ 4` and `g : ℕ`,
`G ↦ D_{G + B_{K,3}}` maps connected twin-free bipartite `G` of girth `≥ max(g, 6K + 6)` and
`Δ(G) ≤ 4` to `D_{G'}` with `G'` connected, twin-free, bipartite, girth `≥ g`, `Δ(G') ≤ K + 1`,
`|V(G')| = |V(G)| (1 + |B_{K,3}|)`, and `r(G) ≤ 3 ↔ r(D_{G'}) ≤ K + 1`. -/
theorem d1_reduction_core_ge_five {V : Type*} [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (K g : ℕ) (hK : 4 ≤ K) (hb : IsBip G side) (hc : G.Connected) (ht : TwinFree G)
    (hg : ((max g (6 * K + 6) : ℕ) : ℕ∞) ≤ G.egirth) (hΔ : maxDeg G ≤ 4) :
    ∃ s', ExtendsBip G side K 3 s' ∧
      (attachBlockers G K 3).Connected ∧
      TwinFree (attachBlockers G K 3) ∧
      (g : ℕ∞) ≤ (attachBlockers G K 3).egirth ∧
      maxDeg (attachBlockers G K 3) ≤ K + 1 ∧
      Fintype.card (V ⊕ V × BlockerVert K 3) = Fintype.card V * (1 + blockerSize K 3) ∧
      (ReadLe G side 3 ↔ DReadLe (sourceSinkDigraph (attachBlockers G K 3) s') (K + 1)) := by
  sorry

/-- Corollary D1 NP membership certificate (unconditional): for fixed `k : ℕ`, `r(D) ≤ k` iff `D`
admits an injective overlap labeling of some length `L ≤ k` over at most `L |W|` symbols. -/
theorem d1_np_certificate {W : Type*} [Fintype W] (A : W → W → Prop) (k : ℕ) :
    DReadLe A k ↔
      ∃ L ≤ k, ∃ ℓ : W → List (Fin (L * Fintype.card W)),
        Function.Injective ℓ ∧ (∀ x, (ℓ x).length = L) ∧
        ∀ x y, A x y ↔
          (0 < ov ((ℓ x).map Fin.val) ((ℓ y).map Fin.val) ∧
            ov ((ℓ x).map Fin.val) ((ℓ y).map Fin.val) < L) := by
  sorry

end ReadabilityFixedKBipartiteReduction
