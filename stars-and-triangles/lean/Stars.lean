import Stars.MainFromSteps
import Stars.Graphs.Components
import Stars.Graphs.StarTable
import Stars.Graphs.IsolatedTerminal
import Stars.Graphs.NegativeCorrelation
import Stars.Certificates.Gluing
import Stars.Certificates.StarBound
import Stars.StarFormula.OneVertex
import Stars.BaseCases.NoLeaf
import Stars.BaseCases.OneLeaf
import Stars.BaseCases.TwoLeaves
import Stars.BaseCases.ThreeLeaves
import Stars.BaseCases.FourLeaves
import Stars.StarFormula.Induction
import Stars.StarCertificate.Result
import Stars.Triangle.Table
import Stars.Triangle.Formula
import Stars.Triangle.PointwiseBound
import Stars.Triangle.Moments
import ThreeVertices.Graphs.GraphGluing
import ThreeVertices.Graphs.PieceTables

/-!
# Negative correlation when the rest of the graph falls into stars and triangles

`star_theorem` is Theorem 1.1 of the paper. Its statement is defined in `Stars/MainStatements.lean` and is written out here a second
time, as the type of the `example`, so that this file and the definitions of `Network`, `Link`, `Conn`, `IsForest`, `Reach`, `mass` and
`prob` in `ForestCorrelations/Model.lean` are all that has to be read. `components_at_most_three` is the theorem on components with at most three
vertices, a special case. When the file is compiled, it prints the statements and the axioms.
-/

open ForestCorrelations Finset
open scoped Classical

namespace Stars
universe u v

/-- **Theorem 1.1.** If no component of `G` without the four ends that is adjacent to all four of them contains two disjoint edges,
then `e` and `f` are negatively correlated. -/
theorem star_theorem : StarTheorem.{u, v} :=
  main_of Three.tabOn_union_pf (fun G w t ht hw S I hI hd he => Three.SmallGraphAux.piece G w t ht hw S I hI hd he)
    shape_pf star_table_pf isolated_pf nc_pf sd_nonneg_pf glue_pf lower_pf vertex_pf quad_pf hub_add_pf base0_pf base1_pf base2_pf base3_pf
    base4_pf induction_pf star_cert_pf (three_cert_of tri_table_pf tri_formula_pf tri_lower_pf tri_moment_pf)

/-- The special case of components with at most three vertices. -/
theorem components_at_most_three : Three.Theorem2.{u, v} := theorem2_of star_theorem

/-- Theorem 1.1 written out. `S` is the set of the four ends, `Reach G w S x y` says that `x` and `y` lie in the same component of
`G - S`, and `Link G g y a` that the edge `g` joins `y` and `a`. -/
example {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ) (hw : ∀ g, 0 ≤ w g)
    (e f : E) (hn : [G.src e, G.dst e, G.src f, G.dst f].Nodup)
    (S : Finset V) (hS : S = {G.src e, G.dst e, G.src f, G.dst f})
    (hc : ∀ x ∉ S, (∀ a ∈ S, ∃ y, Reach G w S x y ∧ ∃ g, 0 < w g ∧ Link G g y a) →
      ∀ g g', 0 < w g → Reach G w S x (G.src g) → Reach G w S x (G.dst g) →
        0 < w g' → Reach G w S x (G.src g') → Reach G w S x (G.dst g') →
        G.src g = G.src g' ∨ G.src g = G.dst g' ∨ G.dst g = G.src g' ∨ G.dst g = G.dst g') :
    prob G w (fun F => e ∈ F ∧ f ∈ F) ≤ prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F) := by
  subst hS
  exact star_theorem G w hw e f hn fun x hx ha g g' hg hg' => hc x hx ha g g' hg.1 hg.2.1 hg.2.2 hg'.1 hg'.2.1 hg'.2.2

end Stars

#check @Stars.star_theorem
#print Stars.StarTheorem
#print Three.Theorem2
#print axioms Stars.star_theorem
#print axioms Stars.components_at_most_three
