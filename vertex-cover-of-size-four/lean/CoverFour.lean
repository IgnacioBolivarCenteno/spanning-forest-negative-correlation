import CoverFour.PathIdentities.Results
import CoverFour.Certificate.Result
import CoverFour.Positivity.ThreeSpecialVertices
import CoverFour.Positivity.Kernel
import CoverFour.Graphs.EdgesInTheCover
import CoverFour.Graphs.SmallModel
import CoverFour.Graphs.PendantVertex
import CoverFour.Graphs.NegativeCorrelation
import CoverFour.Graphs.ParallelEdges
import CoverFour.MainFromSteps

/-!
# Negative correlation in graphs with a vertex cover of size at most four

`main1` is Theorem 1.1, `main2` is Theorem 1.2, and `corollaryA`, `corollaryB` are the two parts of Corollary 1.3 of the paper. The
statements are defined in `CoverFour/MainStatements.lean` and are written out here a second time, as the types of the `example`s, so that
this file and the definitions of `Network`, `prob`, `Covers` and `without` are all that has to be read. When the file is compiled, it
prints the axioms.
-/

open ForestCorrelations Finset

namespace CoverFour
universe u v

/-- Theorem 1.2. -/
theorem main2 : Theorem2.{u, v} :=
  theorem2_of ident1_pf ident2_pf (E3_of_tri_pf tri_pf) psd_pf limit_pf model_pf pendant_pf symm_pf nc_of_mass_ineq_pf parallel_pf

/-- Theorem 1.2 for a cover that also meets the edges of weight 0. -/
theorem main2_all_edges : Theorem2AllEdges.{u, v} := theorem2AllEdges_of main2

/-- Corollary 1.3 (a). -/
theorem corollaryA : CorollaryA.{u, v} := corollaryA_of main2

/-- Corollary 1.3 (b). -/
theorem corollaryB : CorollaryB.{u, v} := corollaryB_of main2

/-- Theorem 1.1. -/
theorem main1 : Theorem1.{u, v} := theorem1_of main2

section
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ) (hw : ∀ g, 0 ≤ w g)
include hw

/-- Theorem 1.1: some four vertices meet every edge. -/
example (T : Finset V) (hT : T.card ≤ 4) (hcov : ∀ g, 0 < w g → G.src g ∈ T ∨ G.dst g ∈ T) (e f : E) (hef : e ≠ f) :
    prob G w (fun F => e ∈ F ∧ f ∈ F) ≤ prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F) :=
  main1 G w hw T hT hcov e f hef

/-- Theorem 1.2: some four vertices, among them an end of `e`, meet every edge other than `e` and `f`. -/
example (e f : E) (hef : e ≠ f) (T : Finset V) (hT : T.card ≤ 4)
    (hcov : ∀ g, g ≠ e → g ≠ f → 0 < w g → G.src g ∈ T ∨ G.dst g ∈ T) (he : G.src e ∈ T ∨ G.dst e ∈ T) :
    prob G w (fun F => e ∈ F ∧ f ∈ F) ≤ prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F) :=
  main2 G w hw e f hef ⟨T, hT, (covers_without_two G w e f T).2 hcov, he⟩

/-- Corollary 1.3 (a): some four vertices meet every edge other than `f`. -/
example (f : E) (T : Finset V) (hT : T.card ≤ 4) (hcov : ∀ g, g ≠ f → 0 < w g → G.src g ∈ T ∨ G.dst g ∈ T) (e : E) (hef : e ≠ f) :
    prob G w (fun F => e ∈ F ∧ f ∈ F) ≤ prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F) :=
  corollaryA G w hw f ⟨T, hT, (covers_without_one G w f T).2 hcov⟩ e hef

/-- Corollary 1.3 (b): some three vertices meet every edge other than `e` and `f`. -/
example (e f : E) (hef : e ≠ f) (T : Finset V) (hT : T.card ≤ 3)
    (hcov : ∀ g, g ≠ e → g ≠ f → 0 < w g → G.src g ∈ T ∨ G.dst g ∈ T) :
    prob G w (fun F => e ∈ F ∧ f ∈ F) ≤ prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F) :=
  corollaryB G w hw e f hef ⟨T, hT, (covers_without_two G w e f T).2 hcov⟩
end

end CoverFour

#print CoverFour.Theorem1
#print CoverFour.Theorem2
#print CoverFour.CorollaryA
#print CoverFour.CorollaryB
#print axioms CoverFour.main1
#print axioms CoverFour.main2
#print axioms CoverFour.main2_all_edges
#print axioms CoverFour.corollaryA
#print axioms CoverFour.corollaryB
