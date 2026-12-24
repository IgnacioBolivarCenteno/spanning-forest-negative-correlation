import ThreeGaps.Symmetry

/-! Checks that the theorems have the types defined in `ThreeGaps/Statement.lean`, and prints the axioms they use. -/

example : ThreeGaps.Theorem1 := ThreeGaps.theorem1
example : ThreeGaps.Theorem1Edges := ThreeGaps.theorem1_edges
example : ThreeGaps.Corollary2 := ThreeGaps.corollary2
example : ThreeGaps.Corollary3 := ThreeGaps.corollary3
example : ThreeGaps.Corollary4 := ThreeGaps.corollary4

#print axioms ThreeGaps.theorem1
#print axioms ThreeGaps.theorem1_edges
#print axioms ThreeGaps.corollary2
#print axioms ThreeGaps.corollary3
#print axioms ThreeGaps.corollary4
