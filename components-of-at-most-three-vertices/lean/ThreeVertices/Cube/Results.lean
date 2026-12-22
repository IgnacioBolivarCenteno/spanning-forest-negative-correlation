import ThreeVertices.CubeStatements
import ThreeVertices.GluingStatements
import ThreeVertices.TableProduct
import ThreeVertices.Cube.CubeFamily

/-!
# Edge removal, and the facts (F1), (F2), (F3) about the cube family: the proved statements

The proofs are in `RunCalculus.lean`, `EdgeRemoval.lean`, `LinesInTheCube.lean` and `CubeFamily.lean`.
-/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Three
universe u v

theorem removal_id_pf : removal_id_st := CubeAux.removal_id

theorem removal2_pf (h_id : removal_id_st) (h_fibre : fibre2_st) : removal2_st := CubeAux.removal2 h_id h_fibre

theorem cube_side_pf (h_sum : sum_nonneg_st) (h_perm : perm_st) : cube_side_st := CubeAux.cube_side h_sum h_perm

theorem cube_deg_pf (h_perm : perm_st) (h_J : J_st) (h_iso : iso_scale_st) (h_o4 : order_four_st) : cube_deg_st :=
  CubeAux.cube_deg h_perm h_J h_iso h_o4

end Three
