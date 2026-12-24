import ThreeVertices.Defs

/-!
# The two theorems as propositions (Theorems 1.1 and 1.2 of the paper)

`Network V E`: a finite multigraph without loops; edge `g : E` joins `G.src g` and `G.dst g`.
`prob G w P`: probability that the random forest `F ⊆ E`, chosen with probability proportional to the product
of the weights of its edges, satisfies `P`. Both are defined in `ForestCorrelations/Model.lean`.
Edges of weight 0 are allowed and count as absent.
-/

open ForestCorrelations Finset
open scoped Classical

namespace Three
universe u v
variable {V : Type u} {E : Type v}

/-- The four ends of `e` and `f`. -/
noncomputable def ends (G : Network V E) (e f : E) : Finset V := {G.src e, G.dst e, G.src f, G.dst f}

/-- `x` and `y` lie outside `S` and are joined by a path of edges of positive weight that avoids `S`
(this is `ForestCorrelations.Reach`). So this is the vertex set of the component of `x` in `G - S`. -/
def component (G : Network V E) (w : E → ℝ) (S : Finset V) (x : V) : Set V := {y | Reach G w S x y}

/-- Some vertex of the component of `x` in `G - S` is joined to `a` by an edge of positive weight. -/
def AdjacentTo (G : Network V E) (w : E → ℝ) (S : Finset V) (x a : V) : Prop :=
  ∃ y ∈ component G w S x, ∃ g, 0 < w g ∧ Link G g y a

/-- Theorem 1.1: every component of `G` without the four ends has at most three vertices. -/
def Theorem1 : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ), (∀ g, 0 ≤ w g) →
    ∀ e f : E, [G.src e, G.dst e, G.src f, G.dst f].Nodup →
    (∀ x ∉ ends G e f, (component G w (ends G e f) x).ncard ≤ 3) →
    prob G w (fun F => e ∈ F ∧ f ∈ F) ≤ prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F)

/-- Theorem 1.2: every component that is adjacent to all four ends has at most three vertices. -/
def Theorem2 : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ), (∀ g, 0 ≤ w g) →
    ∀ e f : E, [G.src e, G.dst e, G.src f, G.dst f].Nodup →
    (∀ x ∉ ends G e f, (∀ a ∈ ends G e f, AdjacentTo G w (ends G e f) x a) →
      (component G w (ends G e f) x).ncard ≤ 3) →
    prob G w (fun F => e ∈ F ∧ f ∈ F) ≤ prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F)

theorem theorem1_of_theorem2 (h : Theorem2.{u, v}) : Theorem1.{u, v} := by
  intro V E _ _ G w hw e f hn hc
  exact h G w hw e f hn fun x hx _ => hc x hx

end Three
