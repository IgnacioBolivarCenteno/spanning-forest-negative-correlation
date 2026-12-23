import Dense.PaperForm

/-!
# Strict negative correlation of edges in random spanning forests of dense graphs

The theorems are written out here a second time, as the types of the `example`s; the names in the last lines are those of the proofs. What has to be read is this file,
the definitions in `Dense/Statements.lean`, and, for the second part, the definitions in `ForestCorrelations/Model.lean`. When the file is
compiled, it prints the axioms.
-/

open Finset ForestCorrelations
open scoped Classical

universe u v

/-! ## Theorems 1.1 (a) and 2.1 of the paper

`G : Paper.WGraph V` is a weighted graph with the vertex set `V`, `G.w i j` is the weight of the edge `ij`, or 0 if there is none, and `G.P` is the probability under the
random spanning forest `F`. -/

/-- **Theorem 1.1 (a), first sentence**: weights in `[m, M]`, any two vertices have at least `δ n` common neighbours. -/
example : ∀ δ m M : ℝ, 0 < δ → 0 < m → ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] (G : Paper.WGraph V), n₀ ≤ Fintype.card V →
    (∀ i j, 0 < G.w i j → m ≤ G.w i j ∧ G.w i j ≤ M) →
    (∀ x y, x ≠ y → δ * Fintype.card V ≤ ((univ.filter fun z => 0 < G.w x z ∧ 0 < G.w y z).card : ℝ)) →
    ∀ a b c d : V, 0 < G.w a b → 0 < G.w c d → s(a, b) ≠ s(c, d) →
      G.P (fun F => s(a, b) ∈ F ∧ s(c, d) ∈ F) < G.P (fun F => s(a, b) ∈ F) * G.P (fun F => s(c, d) ∈ F) :=
  Paper.theorem_1_1_a

/-- **Theorem 1.1 (a), second sentence**: weights in `[m, M]`, every vertex has at least `(1/2 + δ) n` neighbours. -/
example : ∀ δ m M : ℝ, 0 < δ → 0 < m → ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] (G : Paper.WGraph V), n₀ ≤ Fintype.card V →
    (∀ i j, 0 < G.w i j → m ≤ G.w i j ∧ G.w i j ≤ M) →
    (∀ x, (1 / 2 + δ) * Fintype.card V ≤ ((univ.filter fun z => 0 < G.w x z).card : ℝ)) →
    ∀ a b c d : V, 0 < G.w a b → 0 < G.w c d → s(a, b) ≠ s(c, d) →
      G.P (fun F => s(a, b) ∈ F ∧ s(c, d) ∈ F) < G.P (fun F => s(a, b) ∈ F) * G.P (fun F => s(c, d) ∈ F) :=
  Paper.theorem_1_1_a_degree

/-- **Theorem 2.1**: weights at most `M`, spectral gap `λ₂ ≥ δ n`; the edges `ab` and `cd` have a common end, or `n² wbar + κ ≥ C₀`. -/
example : ∀ δ M : ℝ, 0 < δ → 0 < M → ∃ (n₀ : ℕ) (C₀ : ℝ), ∀ (V : Type u) [Fintype V] (G : Paper.WGraph V) (h2 : 2 ≤ Fintype.card V),
    n₀ ≤ Fintype.card V → (∀ i j, G.w i j ≤ M) → δ * Fintype.card V ≤ G.lam2 h2 →
    ∀ a b c d : V, 0 < G.w a b → 0 < G.w c d → s(a, b) ≠ s(c, d) →
    ((a = c ∨ a = d ∨ b = c ∨ b = d) ∨
      C₀ ≤ (Fintype.card V : ℝ) ^ 2 * (∑ i ∈ {a, b}, ∑ k ∈ {c, d}, G.H s(a, b) s(c, d) i k) +
        ∑ i ∈ {a, b}, ∑ k ∈ {c, d}, ∑ j, G.H s(a, b) s(c, d) i j * G.H s(a, b) s(c, d) j k) →
      G.P (fun F => s(a, b) ∈ F ∧ s(c, d) ∈ F) < G.P (fun F => s(a, b) ∈ F) * G.P (fun F => s(c, d) ∈ F) :=
  Paper.theorem_2_1

/-! ## General statements

`G : Network V E` is a finite multigraph without loops with vertices `V` and edges `E`, `w` gives the weights, and `prob G w` is the probability under the random
spanning forest. The two edges `e` and `f` have positive weights, the others may have weight 0. -/

/-- Simple graphs, weights 1: every vertex has at least `(1/2 + δ) n` neighbours. -/
example : ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E), Dense.Simple G →
    n₀ ≤ Fintype.card V → (∀ x, (1 / 2 + δ) * Fintype.card V ≤ Dense.deg G x) →
    ∀ e f : E, e ≠ f →
      prob G (fun _ => 1) (fun F => e ∈ F ∧ f ∈ F) < prob G (fun _ => 1) (fun F => e ∈ F) * prob G (fun _ => 1) (fun F => f ∈ F) :=
  Dense.dense_strict

/-- Any two vertices have common neighbours of total weight at least `δ n`. -/
example : ∀ δ M : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ),
    (∀ e, 0 ≤ w e) → (∀ x y, Dense.wt G w x y ≤ M) → n₀ ≤ Fintype.card V →
    (∀ x y, δ * Fintype.card V ≤ ∑ z, min (Dense.wt G w x z) (Dense.wt G w y z)) →
    ∀ e f : E, e ≠ f → 0 < w e → 0 < w f →
      prob G w (fun F => e ∈ F ∧ f ∈ F) < prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F) :=
  Dense.overlap_strict

/-- One pair of edges, spectral gap of `G`: the criterion of Theorem 2.1 for multigraphs. -/
example : ∀ δ M : ℝ, 0 < δ → ∃ (n₀ : ℕ) (C₀ : ℝ), ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ)
    (e f : E), (∀ g, 0 ≤ w g) → 0 < w e → 0 < w f → e ≠ f → (∀ x y, Dense.wt G w x y ≤ M) → n₀ ≤ Fintype.card V →
    (∀ x : V → ℝ, ∑ i, x i = 0 → δ * Fintype.card V * ∑ i, x i ^ 2 ≤ ∑ g, w g * (x (G.src g) - x (G.dst g)) ^ 2) →
    (Dense.Meet G e f ∨
      C₀ ≤ (Fintype.card V : ℝ) ^ 2 * (∑ i ∈ {G.src e, G.dst e}, ∑ k ∈ {G.src f, G.dst f}, Dense.wt G (Dense.del w e f) k i) +
        ∑ i ∈ {G.src e, G.dst e}, ∑ k ∈ {G.src f, G.dst f}, ∑ j, Dense.wt G (Dense.del w e f) i j * Dense.wt G (Dense.del w e f) k j) →
      prob G w (fun F => e ∈ F ∧ f ∈ F) < prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F) :=
  Dense.criterion_strict

/-- One pair of edges, spectral gap of the graph `H` without `e` and `f`. -/
example : ∀ δ M : ℝ, 0 < δ → ∃ (n₀ : ℕ) (C₀ : ℝ), ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ)
    (e f : E), (∀ g, 0 ≤ w g) → 0 < w e → 0 < w f → e ≠ f → (∀ x y, Dense.wt G (Dense.del w e f) x y ≤ M) → n₀ ≤ Fintype.card V →
    (∀ x : V → ℝ, ∑ i, x i = 0 →
      δ * Fintype.card V * ∑ i, x i ^ 2 ≤ ∑ g, Dense.del w e f g * (x (G.src g) - x (G.dst g)) ^ 2) →
    (Dense.Meet G e f ∨
      C₀ ≤ (Fintype.card V : ℝ) ^ 2 * (∑ i ∈ {G.src e, G.dst e}, ∑ k ∈ {G.src f, G.dst f}, Dense.wt G (Dense.del w e f) k i) +
        ∑ i ∈ {G.src e, G.dst e}, ∑ k ∈ {G.src f, G.dst f}, ∑ j, Dense.wt G (Dense.del w e f) i j * Dense.wt G (Dense.del w e f) k j) →
      prob G w (fun F => e ∈ F ∧ f ∈ F) < prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F) :=
  Dense.gap_strict

/-- Every finite multigraph: `e = ra` and `f = rb`, and `a = b` or a path of edges of positive weight joins `a` to `b` without passing through `r`. -/
example : ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ) (e f : E) (r a b : V),
    (∀ g, 0 ≤ w g) → 0 < w e → 0 < w f → e ≠ f → Link G e r a → Link G f r b → Reach G w {r} a b →
      prob G w (fun F => e ∈ F ∧ f ∈ F) < prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F) :=
  Dense.incident_strict

/-! ## The statements with `≤`

`e` and `f` may have weight 0. The statements are in the last part of `Dense/Statements.lean`. -/

example : Dense.DenseTheorem.{u, v} := Dense.dense_theorem
example : Dense.OverlapTheorem.{u, v} := Dense.overlap_theorem
example : Dense.GapTheorem.{u, v} := Dense.gap_theorem

/-! ## An instance -/

/-- Large complete graphs with weights 1 satisfy the hypotheses; for more examples see `Dense/Examples.lean`. -/
theorem Dense.complete_snc : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ e f, e ≠ f → Dense.SNC (Dense.K n) (fun _ => 1) e f := by
  obtain ⟨n₀, h⟩ := Dense.dense_strict.{0, 0} (1 / 4) (by norm_num)
  exact ⟨max n₀ 4, fun n hn e f hef => h (Dense.K n) (Dense.K_simple n) (by simpa using (le_max_left _ _).trans hn)
    (Dense.K_deg n ((le_max_right _ _).trans hn)) e f hef⟩

#print axioms Paper.theorem_1_1_a
#print axioms Paper.theorem_1_1_a_degree
#print axioms Paper.theorem_2_1
#print axioms Dense.dense_strict
#print axioms Dense.overlap_strict
#print axioms Dense.criterion_strict
#print axioms Dense.gap_strict
#print axioms Dense.incident_strict
#print axioms Dense.dense_theorem
#print axioms Dense.overlap_theorem
#print axioms Dense.gap_theorem
#print axioms Dense.complete_snc
#print axioms MathlibForm.dense_strict
#print axioms Examples.K_snc
#print axioms Examples.B_snc
#print axioms Paper.one_hyp
