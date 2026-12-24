import ForestCorrelations.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The statements

`ForestCorrelations.Model` defines the random forest. A `Network V E` is a finite graph without
loops, with vertices `V` and edges `E`; parallel edges are allowed. `IsForest G F` says that the set
`F` of edges has no cycle, `Conn G F i j` that `i` and `j` lie in the same tree of `F`,
`mass G w P` is the sum of `∏ e ∈ F, w e` over the forests `F` with the property `P`, and
`prob G w P = mass G w P / mass G w True` is the probability of `P` for the random forest.
-/

noncomputable section
open ForestCorrelations
namespace ThreeGaps
universe u v

section
variable {V : Type u} {E : Type v} (G : Network V E)

/-- `i` and `j` are connected in the graph that consists of `F` and one new edge `kl`. -/
def ConnWith (F : Finset E) (k l i j : V) : Prop :=
  Relation.EqvGen (fun x y => (∃ e ∈ F, Link G e x y) ∨ (x = k ∧ y = l)) i j

/-- A new edge `ij` and a new edge `kl` can both be added to the forest `F` without making a cycle:
the first joins two trees of `F`, and the second joins two trees of what results. -/
def CanAddBoth (F : Finset E) (i j k l : V) : Prop :=
  ¬ Conn G F i j ∧ ¬ ConnWith G F i j k l

variable [Fintype E] (w : E → ℝ)

/-- The probability that `i` and `j` lie in the same tree of the random forest. -/
def pConn (i j : V) : ℝ := prob G w (fun F => Conn G F i j)

/-- `P(ij can be added) P(kl can be added) - P(both can be added)`. -/
def gap (i j k l : V) : ℝ :=
  prob G w (fun F => ¬ Conn G F i j) * prob G w (fun F => ¬ Conn G F k l)
    - prob G w (fun F => CanAddBoth G F i j k l)

/-- `P(e in F) P(f in F) - P(e and f in F)`, for two edges `e`, `f` of the graph. -/
def deficit (e f : E) : ℝ :=
  prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F) - prob G w (fun F => e ∈ F ∧ f ∈ F)

/-- The right side: `(u-v)² + (v-t)² + (t-u)²` with `u = √(P(a~b) P(c~d))`, `v = √(P(a~c) P(b~d))`,
`t = √(P(a~d) P(b~c))`. -/
def spread (a b c d : V) : ℝ :=
  let u := Real.sqrt (pConn G w a b * pConn G w c d)
  let v := Real.sqrt (pConn G w a c * pConn G w b d)
  let t := Real.sqrt (pConn G w a d * pConn G w b c)
  (u - v) ^ 2 + (v - t) ^ 2 + (t - u) ^ 2

end

/-- Every finite graph with weights `≥ 0` and any four vertices, equal or not, adjacent or not. -/
def Theorem1 : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ),
    (∀ e, 0 ≤ w e) → ∀ a b c d : V,
    spread G w a b c d ≤ gap G w a b c d + gap G w a c b d + gap G w a d b c

/-- The same for six edges of the graph: `e₁, f₁` join `a, b` and `c, d`; `e₂, f₂` join `a, c` and
`b, d`; `e₃, f₃` join `a, d` and `b, c`. The probabilities are those of edges in the random forest. -/
def Theorem1Edges : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ),
    (∀ e, 0 < w e) → ∀ (a b c d : V) (e₁ f₁ e₂ f₂ e₃ f₃ : E),
    Link G e₁ a b → Link G f₁ c d → Link G e₂ a c → Link G f₂ b d → Link G e₃ a d → Link G f₃ b c →
    spread G w a b c d ≤ deficit G w e₁ f₁ / (w e₁ * w f₁) + deficit G w e₂ f₂ / (w e₂ * w f₂)
      + deficit G w e₃ f₃ / (w e₃ * w f₃)

/-- The average over the three pairings: if the three products of weights are equal to `m`, the sum of
`P(eᵢ and fᵢ in F)` is at most the sum of `P(eᵢ in F) P(fᵢ in F)`, minus `m` times the right side. -/
def Corollary2 : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ),
    (∀ e, 0 < w e) → ∀ (a b c d : V) (e₁ f₁ e₂ f₂ e₃ f₃ : E),
    Link G e₁ a b → Link G f₁ c d → Link G e₂ a c → Link G f₂ b d → Link G e₃ a d → Link G f₃ b c →
    ∀ m : ℝ, w e₁ * w f₁ = m → w e₂ * w f₂ = m → w e₃ * w f₃ = m →
    prob G w (fun F => e₁ ∈ F ∧ f₁ ∈ F) + prob G w (fun F => e₂ ∈ F ∧ f₂ ∈ F)
        + prob G w (fun F => e₃ ∈ F ∧ f₃ ∈ F) ≤
      prob G w (fun F => e₁ ∈ F) * prob G w (fun F => f₁ ∈ F)
        + prob G w (fun F => e₂ ∈ F) * prob G w (fun F => f₂ ∈ F)
        + prob G w (fun F => e₃ ∈ F) * prob G w (fun F => f₃ ∈ F) - m * spread G w a b c d

/-- For any four vertices one of the three gaps is positive, or all three are 0; in the second case
the three products of connection probabilities are equal. -/
def Corollary3 : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ),
    (∀ e, 0 ≤ w e) → ∀ a b c d : V,
    (0 < gap G w a b c d ∨ 0 < gap G w a c b d ∨ 0 < gap G w a d b c) ∨
    (gap G w a b c d = 0 ∧ gap G w a c b d = 0 ∧ gap G w a d b c = 0 ∧
      pConn G w a b * pConn G w c d = pConn G w a c * pConn G w b d ∧
      pConn G w a c * pConn G w b d = pConn G w a d * pConn G w b c)

/-- The bijections `φ` of the vertices and `ψ` of the edges form an automorphism of `G`: if `g` joins
`x` and `y`, then `ψ g` joins `φ x` and `φ y`. -/
def IsAut {V : Type u} {E : Type v} (G : Network V E) (φ : V ≃ V) (ψ : E ≃ E) : Prop :=
  ∀ g, Link G (ψ g) (φ (G.src g)) (φ (G.dst g))

/-- A weighted graph `G, w` with an automorphism `a → b → c → a` that fixes `d` and preserves `w`; two
edges `e = ad` and `f = bc`; any new weights on these two edges. They are not positively correlated. -/
def Corollary4 : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ),
    (∀ g, 0 ≤ w g) → ∀ (φ : V ≃ V) (ψ : E ≃ E), IsAut G φ ψ → (∀ g, w (ψ g) = w g) →
    ∀ a b c d : V, φ a = b → φ b = c → φ c = a → φ d = d → a ≠ b → a ≠ d →
    ∀ e f : E, Link G e a d → Link G f b c →
    ∀ w' : E → ℝ, (∀ g, 0 ≤ w' g) → (∀ g, g ≠ e → g ≠ f → w' g = w g) →
    prob G w' (fun F => e ∈ F ∧ f ∈ F) ≤ prob G w' (fun F => e ∈ F) * prob G w' (fun F => f ∈ F)

end ThreeGaps
