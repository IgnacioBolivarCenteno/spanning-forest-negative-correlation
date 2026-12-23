import Mathlib
import ForestCorrelations.Model

/-!
# The statements

This file contains the statements and all definitions that they need, apart from those of `ForestCorrelations/Model.lean`. The proofs are in
the other files. In every statement the numbers `n₀` and `C₀` are chosen before the graph.

* `Paper`: Theorem 1.1 (a) and Theorem 2.1 of the paper, with `<`, for simple weighted graphs. The words are those of Mathlib: `SimpleGraph`,
  `IsAcyclic`, and the eigenvalues of a symmetric matrix. Nothing from `ForestCorrelations` is used.
* `Dense`, first part: more general statements, also with `<`. Parallel edges are allowed, and edges other than `e` and `f` may have weight 0.
* `Dense`, second part: the same with `≤`, where `e` and `f` may have weight 0 as well.
-/

open Finset
open scoped Classical

/-! ## Theorems 1.1 (a) and 2.1 of the paper -/

namespace Paper
universe u
variable {V : Type u}

/-- A weighted graph on `V`: symmetric weights `w i j ≥ 0` with `w i i = 0`. The pair `ij` is an edge if `w i j > 0`. -/
structure WGraph (V : Type u) where
  w : V → V → ℝ
  symm : ∀ i j, w i j = w j i
  diag : ∀ i, w i i = 0
  nonneg : ∀ i j, 0 ≤ w i j

namespace WGraph
variable (G : WGraph V)

/-- The simple graph of the edges. -/
def gr : SimpleGraph V where
  Adj i j := 0 < G.w i j
  symm := ⟨fun i j h => by rw [G.symm]; exact h⟩
  loopless := ⟨fun i h => by rw [G.diag] at h; exact lt_irrefl _ h⟩

/-- The weight of the unordered pair `s(i, j)`. -/
def wt : Sym2 V → ℝ := Sym2.lift ⟨G.w, G.symm⟩

variable [Fintype V]

/-- The spanning forests: the sets of edges without a cycle. -/
noncomputable def forests : Finset (Finset (Sym2 V)) :=
  G.gr.edgeFinset.powerset.filter fun F => (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic

/-- `P A` is the probability that the random forest `F` satisfies `A`; the probability of `F` is proportional to the product of its weights. -/
noncomputable def P (A : Finset (Sym2 V) → Prop) : ℝ :=
  (∑ F ∈ G.forests.filter A, ∏ e ∈ F, G.wt e) / ∑ F ∈ G.forests, ∏ e ∈ F, G.wt e

/-- The weighted Laplace matrix. -/
noncomputable def L : Matrix V V ℝ := Matrix.of fun i j => if i = j then ∑ k, G.w i k else - G.w i j

theorem L_herm : G.L.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [L, Matrix.transpose_apply, Matrix.of_apply]
  by_cases h : i = j
  · subst h; rfl
  · simp only [h, Ne.symm h, if_false]; rw [G.symm]

/-- The second smallest eigenvalue `λ₂` of the Laplace matrix. Mathlib's list `eigenvalues₀` is decreasing, with multiplicities, and is
numbered from 0; so its last entry has the number `n - 1`, and the last but one has the number `n - 2`. -/
noncomputable def lam2 (h : 2 ≤ Fintype.card V) : ℝ := G.L_herm.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩

/-- The weights of the graph `H = G - e - f`. -/
noncomputable def H (e f : Sym2 V) (i j : V) : ℝ := if s(i, j) = e ∨ s(i, j) = f then 0 else G.w i j

end WGraph

/-- **Theorem 1.1 (a), first sentence.** The weights of the edges lie in `[m, M]`, and any two vertices have at least `δ n` common neighbours. Then any two
different edges `ab` and `cd` are strictly negatively correlated. -/
def Theorem_1_1_a : Prop :=
  ∀ δ m M : ℝ, 0 < δ → 0 < m → ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] (G : WGraph V), n₀ ≤ Fintype.card V →
    (∀ i j, 0 < G.w i j → m ≤ G.w i j ∧ G.w i j ≤ M) →
    (∀ x y, x ≠ y → δ * Fintype.card V ≤ ((univ.filter fun z => 0 < G.w x z ∧ 0 < G.w y z).card : ℝ)) →
    ∀ a b c d : V, 0 < G.w a b → 0 < G.w c d → s(a, b) ≠ s(c, d) →
    G.P (fun F => s(a, b) ∈ F ∧ s(c, d) ∈ F) < G.P (fun F => s(a, b) ∈ F) * G.P (fun F => s(c, d) ∈ F)

/-- **Theorem 1.1 (a), second sentence.** The same if every vertex has at least `(1/2 + δ) n` neighbours. -/
def Theorem_1_1_a_degree : Prop :=
  ∀ δ m M : ℝ, 0 < δ → 0 < m → ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] (G : WGraph V), n₀ ≤ Fintype.card V →
    (∀ i j, 0 < G.w i j → m ≤ G.w i j ∧ G.w i j ≤ M) →
    (∀ x, (1 / 2 + δ) * Fintype.card V ≤ ((univ.filter fun z => 0 < G.w x z).card : ℝ)) →
    ∀ a b c d : V, 0 < G.w a b → 0 < G.w c d → s(a, b) ≠ s(c, d) →
    G.P (fun F => s(a, b) ∈ F ∧ s(c, d) ∈ F) < G.P (fun F => s(a, b) ∈ F) * G.P (fun F => s(c, d) ∈ F)

/-- **Theorem 2.1.** The weights are at most `M`, and `λ₂ ≥ δ n`. If the different edges `ab` and `cd` have a common end, or if `n² wbar + κ ≥ C₀`,
then they are strictly negatively correlated. The two sums are `wbar` and `κ`, with the weights of `H = G - ab - cd`. -/
def Theorem_2_1 : Prop :=
  ∀ δ M : ℝ, 0 < δ → 0 < M → ∃ (n₀ : ℕ) (C₀ : ℝ), ∀ (V : Type u) [Fintype V] (G : WGraph V) (h2 : 2 ≤ Fintype.card V),
    n₀ ≤ Fintype.card V → (∀ i j, G.w i j ≤ M) → δ * Fintype.card V ≤ G.lam2 h2 →
    ∀ a b c d : V, 0 < G.w a b → 0 < G.w c d → s(a, b) ≠ s(c, d) →
    ((a = c ∨ a = d ∨ b = c ∨ b = d) ∨
      C₀ ≤ (Fintype.card V : ℝ) ^ 2 * (∑ i ∈ {a, b}, ∑ k ∈ {c, d}, G.H s(a, b) s(c, d) i k) +
        ∑ i ∈ {a, b}, ∑ k ∈ {c, d}, ∑ j, G.H s(a, b) s(c, d) i j * G.H s(a, b) s(c, d) j k) →
    G.P (fun F => s(a, b) ∈ F ∧ s(c, d) ∈ F) < G.P (fun F => s(a, b) ∈ F) * G.P (fun F => s(c, d) ∈ F)

end Paper

/-! ## General statements, with `<`

`Network V E` is a finite multigraph without loops, and `prob G w A` is the probability that the random spanning forest of `G` with the edge
weights `w` satisfies `A`; both are defined in `ForestCorrelations/Model.lean`. -/

open ForestCorrelations

namespace Dense
universe u v

/-- Strict negative correlation of the edges `e` and `f` in the random spanning forest. If `e` or `f` has weight 0, both sides are 0. -/
def SNC {V : Type u} {E : Type v} [Fintype E] (G : Network V E) (w : E → ℝ) (e f : E) : Prop :=
  prob G w (fun F => e ∈ F ∧ f ∈ F) < prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F)

/-- No two edges have the same two ends. -/
def Simple {V : Type u} {E : Type v} (G : Network V E) : Prop :=
  ∀ e f : E, Link G e (G.src f) (G.dst f) → e = f

/-- The number of edges at `x`. -/
noncomputable def deg {V : Type u} {E : Type v} [Fintype E] (G : Network V E) (x : V) : ℕ :=
  (univ.filter fun e => G.src e = x ∨ G.dst e = x).card

/-- Total weight of the edges between `x` and `y`. -/
noncomputable def wt {V : Type u} {E : Type v} [Fintype E] (G : Network V E) (w : E → ℝ) (x y : V) : ℝ :=
  ∑ e, if Link G e x y then w e else 0

/-- The weights with `e` and `f` deleted: the graph `H = G - e - f`. -/
noncomputable def del {E : Type v} (w : E → ℝ) (e f : E) : E → ℝ := Function.update (Function.update w e 0) f 0

/-- The edges `e` and `f` have a common end. -/
def Meet {V : Type u} {E : Type v} (G : Network V E) (e f : E) : Prop :=
  G.src e = G.src f ∨ G.src e = G.dst f ∨ G.dst e = G.src f ∨ G.dst e = G.dst f

/-- Dense simple graphs, weights 1: strict negative correlation for every two distinct edges. -/
def DenseStrict : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E), Simple G →
    n₀ ≤ Fintype.card V → (∀ x, (1 / 2 + δ) * Fintype.card V ≤ deg G x) →
    ∀ e f : E, e ≠ f → SNC G (fun _ => 1) e f

/-- Bounded weights: any two vertices have common weighted neighbours of total weight at least `δ n`. -/
def OverlapStrict : Prop :=
  ∀ δ M : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ),
    (∀ e, 0 ≤ w e) → (∀ x y, wt G w x y ≤ M) → n₀ ≤ Fintype.card V →
    (∀ x y, δ * Fintype.card V ≤ ∑ z, min (wt G w x z) (wt G w y z)) →
    ∀ e f : E, e ≠ f → 0 < w e → 0 < w f → SNC G w e f

/-- The criterion of Theorem 2.1 for multigraphs: weights of `G` at most `M`, and `λ₂(G) ≥ δ n`, written as an inequality for all vectors with sum 0.
The last hypothesis asks for a common end of `e` and `f`, or for edges between `e` and `f` in `H = G - e - f`, or for many weighted paths of length two. -/
def CriterionStrict : Prop :=
  ∀ δ M : ℝ, 0 < δ → ∃ (n₀ : ℕ) (C₀ : ℝ), ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ) (e f : E),
    (∀ g, 0 ≤ w g) → 0 < w e → 0 < w f → e ≠ f → (∀ x y, wt G w x y ≤ M) → n₀ ≤ Fintype.card V →
    (∀ x : V → ℝ, ∑ i, x i = 0 → δ * Fintype.card V * ∑ i, x i ^ 2 ≤ ∑ g, w g * (x (G.src g) - x (G.dst g)) ^ 2) →
    (Meet G e f ∨ C₀ ≤ (Fintype.card V : ℝ) ^ 2 * (∑ i ∈ {G.src e, G.dst e}, ∑ k ∈ {G.src f, G.dst f}, wt G (del w e f) k i) +
      ∑ i ∈ {G.src e, G.dst e}, ∑ k ∈ {G.src f, G.dst f}, ∑ j, wt G (del w e f) i j * wt G (del w e f) k j) →
    SNC G w e f

/-- The same with the bound `M` and the spectral gap asked of `H` in place of `G`; so `e` and `f` may have any positive weights. -/
def GapStrict : Prop :=
  ∀ δ M : ℝ, 0 < δ → ∃ (n₀ : ℕ) (C₀ : ℝ), ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ) (e f : E),
    (∀ g, 0 ≤ w g) → 0 < w e → 0 < w f → e ≠ f → (∀ x y, wt G (del w e f) x y ≤ M) → n₀ ≤ Fintype.card V →
    (∀ x : V → ℝ, ∑ i, x i = 0 → δ * Fintype.card V * ∑ i, x i ^ 2 ≤ ∑ g, del w e f g * (x (G.src g) - x (G.dst g)) ^ 2) →
    (Meet G e f ∨ C₀ ≤ (Fintype.card V : ℝ) ^ 2 * (∑ i ∈ {G.src e, G.dst e}, ∑ k ∈ {G.src f, G.dst f}, wt G (del w e f) k i) +
      ∑ i ∈ {G.src e, G.dst e}, ∑ k ∈ {G.src f, G.dst f}, ∑ j, wt G (del w e f) i j * wt G (del w e f) k j) →
    SNC G w e f

/-- Every finite multigraph, no condition on its size: two edges `e = ra` and `f = rb` of positive weight with a common end `r`, where `a = b` or a path of
edges of positive weight joins `a` to `b` without passing through `r` (`Reach G w {r} a b`). -/
def IncidentStrict : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ) (e f : E) (r a b : V),
    (∀ g, 0 ≤ w g) → 0 < w e → 0 < w f → e ≠ f → Link G e r a → Link G f r b → Reach G w {r} a b → SNC G w e f

/-! ## The statements with `≤` -/

/-- Negative correlation of the edges `e` and `f` in the random spanning forest. -/
def NC {V : Type u} {E : Type v} [Fintype E] (G : Network V E) (w : E → ℝ) (e f : E) : Prop :=
  prob G w (fun F => e ∈ F ∧ f ∈ F) ≤ prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F)

/-- `DenseStrict` with `≤`. -/
def DenseTheorem : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E), Simple G →
    n₀ ≤ Fintype.card V → (∀ x, (1 / 2 + δ) * Fintype.card V ≤ deg G x) →
    ∀ e f : E, e ≠ f → NC G (fun _ => 1) e f

/-- `OverlapStrict` with `≤`; `e` and `f` may have weight 0. -/
def OverlapTheorem : Prop :=
  ∀ δ M : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ),
    (∀ e, 0 ≤ w e) → (∀ x y, wt G w x y ≤ M) → n₀ ≤ Fintype.card V →
    (∀ x y, δ * Fintype.card V ≤ ∑ z, min (wt G w x z) (wt G w y z)) →
    ∀ e f : E, e ≠ f → NC G w e f

/-- `GapStrict` with `≤`, where the last hypothesis is asked also if `e` and `f` have a common end; `e` and `f` may have weight 0. -/
def GapTheorem : Prop :=
  ∀ δ M : ℝ, 0 < δ → ∃ (n₀ : ℕ) (C₀ : ℝ), ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ) (e f : E),
    (∀ g, 0 ≤ w g) → e ≠ f → (∀ x y, wt G (del w e f) x y ≤ M) → n₀ ≤ Fintype.card V →
    (∀ x : V → ℝ, ∑ i, x i = 0 → δ * Fintype.card V * ∑ i, x i ^ 2 ≤ ∑ g, del w e f g * (x (G.src g) - x (G.dst g)) ^ 2) →
    C₀ ≤ (Fintype.card V : ℝ) ^ 2 * (∑ i ∈ {G.src e, G.dst e}, ∑ k ∈ {G.src f, G.dst f}, wt G (del w e f) k i) +
      ∑ i ∈ {G.src e, G.dst e}, ∑ k ∈ {G.src f, G.dst f}, ∑ j, wt G (del w e f) i j * wt G (del w e f) k j →
    NC G w e f

end Dense
