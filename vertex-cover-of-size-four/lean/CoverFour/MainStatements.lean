import CoverFour.Model
import ForestCorrelations

/-!
# The statements of the theorems

`Network V E`: a finite multigraph without loops. `prob G w P`: probability that the random forest `F`, chosen with
probability proportional to the product of the weights of its edges, satisfies `P`. Both are defined in
`ForestCorrelations/Model.lean`. Edges of weight 0 are allowed and count as absent, so only edges of positive
weight have to meet the cover.

`without G S` is the graph with the edges in `S` removed and all vertices kept, so that `G - e - f` is `without G {e, f}` and `G - f` is
`without G {f}`. Since `Covers` asks only for the edges of positive weight, the statements are slightly stronger than those of the paper,
where a cover has to meet the edges of weight 0 as well; for Theorem 1.2 the reading of the paper is `Theorem2AllEdges`.
-/

open ForestCorrelations Finset
open scoped Classical

namespace CoverFour
universe u v

/-- Negative correlation of the edges `e` and `f` in the random spanning forest. -/
def NC {V : Type u} {E : Type v} [Fintype E] (G : Network V E) (w : E → ℝ) (e f : E) : Prop :=
  prob G w (fun F => e ∈ F ∧ f ∈ F) ≤ prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F)

/-- `T` meets every edge of positive weight. -/
def Covers {V : Type u} {E : Type v} (G : Network V E) (w : E → ℝ) (T : Finset V) : Prop :=
  ∀ g, 0 < w g → G.src g ∈ T ∨ G.dst g ∈ T

/-- Theorem 1.1: a vertex cover of size at most 4 gives negative correlation for every two distinct edges. -/
def Theorem1 : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ), (∀ g, 0 ≤ w g) →
    ∀ T : Finset V, T.card ≤ 4 → Covers G w T → ∀ e f : E, e ≠ f → NC G w e f

/-- The graph without the edges in `S`; the vertices stay. -/
def without {V : Type u} {E : Type v} (G : Network V E) (S : Set E) : Network V {g : E // g ∉ S} where
  src g := G.src g
  dst g := G.dst g
  loopless g := G.loopless g

/-- Theorem 1.2: if `G - e - f` has a vertex cover of size at most 4 that contains an end of `e`, then `e` and `f` are
negatively correlated in the random forest of `G`. -/
def Theorem2 : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ), (∀ g, 0 ≤ w g) →
    ∀ e f : E, e ≠ f →
      (∃ T : Finset V, T.card ≤ 4 ∧ Covers (without G {e, f}) (fun g => w g) T ∧ (G.src e ∈ T ∨ G.dst e ∈ T)) →
      NC G w e f

/-- Theorem 1.2 with a cover that meets every edge other than `e` and `f`, also those of weight 0. -/
def Theorem2AllEdges : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ), (∀ g, 0 ≤ w g) →
    ∀ e f : E, e ≠ f →
      (∃ T : Finset V, T.card ≤ 4 ∧ (∀ g, g ≠ e → g ≠ f → G.src g ∈ T ∨ G.dst g ∈ T) ∧ (G.src e ∈ T ∨ G.dst e ∈ T)) →
      NC G w e f

/-- Corollary 1.3 (a): if `G - f` has a vertex cover of size at most 4, then `f` and every other edge `e` are negatively
correlated. -/
def CorollaryA : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ), (∀ g, 0 ≤ w g) →
    ∀ f : E, (∃ T : Finset V, T.card ≤ 4 ∧ Covers (without G {f}) (fun g => w g) T) → ∀ e : E, e ≠ f → NC G w e f

/-- Corollary 1.3 (b): if `G - e - f` has a vertex cover of size at most 3, then `e` and `f` are negatively correlated. -/
def CorollaryB : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ), (∀ g, 0 ≤ w g) →
    ∀ e f : E, e ≠ f → (∃ T : Finset V, T.card ≤ 3 ∧ Covers (without G {e, f}) (fun g => w g) T) → NC G w e f

/-- `T` covers `G - e - f`, spelled out. -/
theorem covers_without_two {V : Type u} {E : Type v} (G : Network V E) (w : E → ℝ) (e f : E) (T : Finset V) :
    Covers (without G {e, f}) (fun g => w g) T ↔ ∀ g, g ≠ e → g ≠ f → 0 < w g → G.src g ∈ T ∨ G.dst g ∈ T := by
  constructor
  · intro h g he hf hg
    exact h ⟨g, by simp [he, hf]⟩ hg
  · rintro h ⟨g, hS⟩ hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hS
    exact h g hS.1 hS.2 hg

/-- `T` covers `G - f`, spelled out. -/
theorem covers_without_one {V : Type u} {E : Type v} (G : Network V E) (w : E → ℝ) (f : E) (T : Finset V) :
    Covers (without G {f}) (fun g => w g) T ↔ ∀ g, g ≠ f → 0 < w g → G.src g ∈ T ∨ G.dst g ∈ T := by
  constructor
  · intro h g hf hg
    exact h ⟨g, by simp [hf]⟩ hg
  · rintro h ⟨g, hS⟩ hg
    exact h g (by simpa using hS) hg

end CoverFour
