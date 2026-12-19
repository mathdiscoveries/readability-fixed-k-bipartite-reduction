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

end ReadabilityFixedKBipartiteReduction
