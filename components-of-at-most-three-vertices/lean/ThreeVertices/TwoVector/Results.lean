import ThreeVertices.CubeStatements
import ThreeVertices.GluingStatements
import ThreeVertices.TableProduct
import ThreeVertices.TwoVector.Forms
import ThreeVertices.TwoVector.Inequality
import ThreeVertices.TwoVector.Retained

/-!
# Retained data and the two-vector inequality: the proved statements

The proofs are in `Forms.lean` (Gram determinant, frame), `Inequality.lean` (the inequality and its converse) and
`Retained.lean`.
-/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Three
universe u v

theorem retained_pf (h_nf : nf_st) : retained_st := TwoVectorAux.retained_main h_nf

theorem tv_pf : tv_st := TwoVectorAux.tv_main

theorem tv_conv_pf : tv_conv_st := TwoVectorAux.tv_conv_main

theorem gram_pf : gram_st := TwoVectorAux.gram_main

theorem gframe_pf : gframe_st := TwoVectorAux.gframe_main

end Three
