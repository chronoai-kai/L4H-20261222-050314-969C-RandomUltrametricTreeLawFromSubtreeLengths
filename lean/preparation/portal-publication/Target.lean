import Mathlib

open Classical MeasureTheory

/-- The leaves of a graph on `Fin m`: the vertices with exactly one neighbour. -/
noncomputable def leafSet {m : ℕ} (G : SimpleGraph (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun v => (G.neighborSet v).ncard = 1

/-- The span length of a vertex set `A`: the total length of the edges `e` of `G` such that
`A` meets both components of `G` with `e` deleted, that is, the length of the smallest
subtree containing `A`. It is zero when `A` has at most one vertex. -/
noncomputable def spanLength {m : ℕ} (G : SimpleGraph (Fin m)) (len : Sym2 (Fin m) → ℝ)
    (A : Finset (Fin m)) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e : Sym2 (Fin m) =>
      e ∈ G.edgeSet ∧ ∃ a ∈ A, ∃ b ∈ A, ¬ (G.deleteEdges {e}).Reachable a b), len e

/-- `W k` for a listing `f` of the leaves: the span length of the first `k` listed leaves. -/
noncomputable def spanAfter {m n : ℕ} (G : SimpleGraph (Fin m)) (len : Sym2 (Fin m) → ℝ)
    (f : Fin n → Fin m) (k : ℕ) : ℝ :=
  spanLength G len ((Finset.univ.filter fun i : Fin n => i.val < k).image f)

/-- A reduced tree with positive edge lengths and at least two leaves: a tree with no vertex
of degree two, every edge of positive length. -/
def IsReducedWeightedTree {m : ℕ} (G : SimpleGraph (Fin m)) (len : Sym2 (Fin m) → ℝ) : Prop :=
  G.IsTree ∧ (∀ v, (G.neighborSet v).ncard ≠ 2) ∧ (∀ e ∈ G.edgeSet, 0 < len e) ∧
    2 ≤ (leafSet G).card

/-- An isomorphism of weighted trees: a bijection of the vertices that preserves adjacency in
both directions and the length of every edge. -/
def WeightedTreeIso {m m' : ℕ} (G : SimpleGraph (Fin m)) (len : Sym2 (Fin m) → ℝ)
    (G' : SimpleGraph (Fin m')) (len' : Sym2 (Fin m') → ℝ) : Prop :=
  ∃ φ : Fin m ≃ Fin m', (∀ u v, G'.Adj (φ u) (φ v) ↔ G.Adj u v) ∧
    ∀ u v, G.Adj u v → len' s(φ u, φ v) = len s(u, v)

/-- A finite weighted graph: a vertex count `m`, a simple graph on `Fin m` and a length for
every unordered pair of vertices, of which only the lengths of edges matter. A random weighted
tree is a probability measure on this space. Its measurable sets are the sets whose part with
`m` vertices is measurable for the discrete structure on graphs and the Borel structure on
lengths, for every `m`. -/
abbrev WeightedGraphData : Type := Σ m : ℕ, SimpleGraph (Fin m) × (Sym2 (Fin m) → ℝ)

/-- An ultrametric tree: the distances of its leaves satisfy
`d(i, j) ≤ max (d(i, k), d(j, k))` for all leaves `i`, `j` and `k`. The distance of two leaves
is the span length of the pair, the length of the path joining them. -/
def IsUltrametricTree {m : ℕ} (G : SimpleGraph (Fin m)) (len : Sym2 (Fin m) → ℝ) : Prop :=
  ∀ i ∈ leafSet G, ∀ j ∈ leafSet G, ∀ k ∈ leafSet G,
    spanLength G len {i, j} ≤ max (spanLength G len {i, k}) (spanLength G len {j, k})

/-- The orders of `n` distinct leaves: the injective maps from `Fin n` to the leaves. For a
tree with exactly `n` leaves these are the `n!` orders of all of its leaves. -/
noncomputable def leafOrders {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) :
    Finset (Fin n → Fin m) :=
  Finset.univ.filter fun f => Function.Injective f ∧ ∀ i, f i ∈ leafSet G

/-- The record `(W 2, ..., W n)` of an order `f` as a vector indexed by `Fin (n - 1)`: the
coordinate `j` is the span length of the first `j + 2` leaves. -/
noncomputable def recordVector {m n : ℕ} (G : SimpleGraph (Fin m)) (len : Sym2 (Fin m) → ℝ)
    (f : Fin n → Fin m) : Fin (n - 1) → ℝ :=
  fun j => spanAfter G len f (j.val + 2)

/-- The length law of a fixed weighted tree `T`: the probability that a uniformly random order
of `n` leaves gives a record in the set `B`. -/
noncomputable def recordProb (n : ℕ) (T : WeightedGraphData) (B : Set (Fin (n - 1) → ℝ)) :
    ENNReal :=
  (((leafOrders T.2.1 n).filter fun f => recordVector T.2.1 T.2.2 f ∈ B).card : ENNReal) /
    ((leafOrders T.2.1 n).card : ENNReal)

/-- A random reduced tree with `n` leaves and positive edge lengths: a probability measure
concentrated on reduced trees with exactly `n` leaves. -/
def IsRandomReducedTree (n : ℕ) (π : Measure WeightedGraphData) : Prop :=
  IsProbabilityMeasure π ∧
    ∀ᵐ T ∂π, IsReducedWeightedTree T.2.1 T.2.2 ∧ (leafSet T.2.1).card = n

/-- The law of the length sequence `(W 2, ..., W n)` when the tree is drawn from `π` and the
order of its leaves is then drawn uniformly at random: the mixture of the length laws. -/
noncomputable def recordLaw (n : ℕ) (π : Measure WeightedGraphData)
    (B : Set (Fin (n - 1) → ℝ)) : ENNReal :=
  ∫⁻ T, recordProb n T B ∂π

/-- A set of weighted graphs closed under isomorphisms of weighted trees. The law of the
isomorphism class of a random tree is its law on the measurable sets of this kind. -/
def IsIsoInvariant (S : Set WeightedGraphData) : Prop :=
  ∀ T T' : WeightedGraphData, WeightedTreeIso T.2.1 T.2.2 T'.2.1 T'.2.2 → (T ∈ S ↔ T' ∈ S)

/-- Theorem 5.1(b) of the selected edition, announced in the opening of Section 1: for
`n ≥ 3`, if a random reduced tree with `n` leaves and positive edge lengths is ultrametric
almost surely, then the law of its length sequence determines the law of its isomorphism
class among all random reduced trees with `n` leaves. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ π π' : Measure WeightedGraphData,
    IsRandomReducedTree n π → IsRandomReducedTree n π' →
      (∀ᵐ T ∂π, IsUltrametricTree T.2.1 T.2.2) →
      (∀ B : Set (Fin (n - 1) → ℝ), MeasurableSet B → recordLaw n π B = recordLaw n π' B) →
      ∀ S : Set WeightedGraphData, MeasurableSet S → IsIsoInvariant S → π S = π' S
