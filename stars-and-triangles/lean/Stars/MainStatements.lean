import ThreeVertices.MainStatements

/-!
# The main statement

`Network V E`: a finite multigraph without loops; edge `g : E` joins `G.src g` and `G.dst g`.
`prob G w P`: probability that the random forest `F ⊆ E`, chosen with probability proportional to the product
of the weights of its edges, satisfies `P` (`ForestCorrelations/Model.lean`).
`ends G e f`: the four ends of `e` and `f`. `component G w S x`: the vertex set of the component of `x` in `G - S`.
`AdjacentTo G w S x a`: some vertex of that component is joined to `a` (`ThreeVertices/MainStatements.lean`).
Edges of weight 0 are allowed and count as absent.
-/

open ForestCorrelations Finset
open scoped Classical

namespace Stars
open Three
universe u v
variable {V : Type u} {E : Type v}

/-- The edge `g` has positive weight and both ends in the component of `x` in `G - S`. -/
def Inside (G : Network V E) (w : E → ℝ) (S : Finset V) (x : V) (g : E) : Prop :=
  0 < w g ∧ G.src g ∈ component G w S x ∧ G.dst g ∈ component G w S x

/-- The edges `g` and `g'` have a common end. -/
def Meet (G : Network V E) (g g' : E) : Prop :=
  G.src g = G.src g' ∨ G.src g = G.dst g' ∨ G.dst g = G.src g' ∨ G.dst g = G.dst g'

/-- **The star theorem.** Let `e` and `f` have four different ends. If no component of `G` without the four ends that is
adjacent to all four of them contains two disjoint edges, then `e` and `f` are negatively correlated. -/
def StarTheorem : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ), (∀ g, 0 ≤ w g) →
    ∀ e f : E, [G.src e, G.dst e, G.src f, G.dst f].Nodup →
    (∀ x ∉ ends G e f, (∀ a ∈ ends G e f, AdjacentTo G w (ends G e f) x a) →
      ∀ g g', Inside G w (ends G e f) x g → Inside G w (ends G e f) x g' → Meet G g g') →
    prob G w (fun F => e ∈ F ∧ f ∈ F) ≤ prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F)

/-- The same with the shape of the components written out: each component that is adjacent to all four ends has at most
three vertices, or it has a vertex `c` that lies on all its edges. -/
def StarTheorem' : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ), (∀ g, 0 ≤ w g) →
    ∀ e f : E, [G.src e, G.dst e, G.src f, G.dst f].Nodup →
    (∀ x ∉ ends G e f, (∀ a ∈ ends G e f, AdjacentTo G w (ends G e f) x a) →
      (component G w (ends G e f) x).ncard ≤ 3 ∨
        ∃ c, ∀ g, Inside G w (ends G e f) x g → G.src g = c ∨ G.dst g = c) →
    prob G w (fun F => e ∈ F ∧ f ∈ F) ≤ prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F)

/-- Two edges inside a set with at most three vertices have a common end. -/
theorem meet_of_card [Fintype V] {G : Network V E} {w : E → ℝ} {S : Finset V} {x : V}
    (h : (component G w S x).ncard ≤ 3) {g g' : E} (hg : Inside G w S x g) (hg' : Inside G w S x g') : Meet G g g' := by
  by_contra hm
  simp only [Meet, not_or] at hm
  obtain ⟨h1, h2, h3, h4⟩ := hm
  have hs : (({G.src g, G.dst g, G.src g', G.dst g'} : Finset V) : Set V) ⊆ component G w S x := by
    intro y hy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    exacts [hg.2.1, hg.2.2, hg'.2.1, hg'.2.2]
  have hc := Set.ncard_le_ncard hs (Set.toFinite _)
  rw [Set.ncard_coe_finset] at hc
  have h5 : ({G.src g, G.dst g, G.src g', G.dst g'} : Finset V).card = 4 := by
    rw [card_insert_of_notMem (by simp [G.loopless g, h1, h2]), card_insert_of_notMem (by simp [h3, h4]),
      card_insert_of_notMem (by simp [G.loopless g']), card_singleton]
  omega

theorem starTheorem'_of (h : StarTheorem.{u, v}) : StarTheorem'.{u, v} := by
  intro V E _ _ G w hw e f hn hc
  refine h G w hw e f hn fun x hx ha g g' hg hg' => ?_
  rcases hc x hx ha with h3 | ⟨c, hstar⟩
  · exact meet_of_card h3 hg hg'
  · rcases hstar g hg with h1 | h1 <;> rcases hstar g' hg' with h2 | h2
    · exact Or.inl (h1.trans h2.symm)
    · exact Or.inr (Or.inl (h1.trans h2.symm))
    · exact Or.inr (Or.inr (Or.inl (h1.trans h2.symm)))
    · exact Or.inr (Or.inr (Or.inr (h1.trans h2.symm)))

/-- The theorem on components with at most three vertices is a special case. -/
theorem theorem2_of (h : StarTheorem.{u, v}) : Three.Theorem2.{u, v} := fun G w hw e f hn hc =>
  starTheorem'_of h G w hw e f hn fun x hx ha => Or.inl (hc x hx ha)

end Stars
