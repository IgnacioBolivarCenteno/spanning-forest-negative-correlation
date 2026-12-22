import ThreeVertices.Graphs.GraphGluing
import ThreeVertices.Graphs.Results
import ThreeVertices.Correlation.Results
import ThreeVertices.NormalForm.Results
import ThreeVertices.TwoVector.Results
import ThreeVertices.Merge.Identities
import ThreeVertices.Merge.MergedInequality
import ThreeVertices.Path.PathLemma
import ThreeVertices.Hubs.Results
import ThreeVertices.Cube.Results
import ThreeVertices.Cube.Curve
import ThreeVertices.Cube.CubeEnd
import ThreeVertices.MainFromSteps

/-!
# The two theorems

`main1` is Theorem 1.1 and `main2` is Theorem 1.2; their statements are in `MainStatements.lean`.
-/

namespace Three
universe u v

theorem path' : path_st := path_pf nf_pf perm_pf
theorem pendant' : pendant_st := pendant_pf path' iso_scale_pf
theorem hubs2' : hubs2_st := hubs2_pf perm_pf J_pf iso_scale_pf order_four_pf path' pendant' fibre2_pf
theorem S1' : S1_st := S1_pf link_one_pf iso_scale_pf pendant'

theorem both : Theorem1.{u, v} ∧ Theorem2.{u, v} :=
  main_of tabOn_union_pf tabOn_insert_pf tabOn_piece_pf nc_of_good_pf (isolated_pf perm_pf)
    nf_pf dat_mul_pf (retained_pf nf_pf) tv_pf tv_conv_pf gframe_pf cov_pf
    (merge_pf m1_pf m2_pf key_pf s2_pf mix_pf master_pf) gram_pf
    perm_pf PT_perm_pf PT_nn_pf PT_cont_pf PT_adm_pf base_pf
    (reduction_of link_one_pf link_hubs_pf pendant' (two_hubs_pf hubs2'))
    (S2_pf link_hubs_pf hubs2' perm_pf PT_perm_pf) (D_pf link_hubs_pf hubs2' S1' PT_adm_pf)
    (removal2_pf removal_id_pf fibre2_pf)
    (cube_side_pf (sum_nonneg_pf nf_pf) perm_pf) (cube_deg_pf perm_pf J_pf iso_scale_pf order_four_pf) curve_pf
    (cube_end_pf path')

theorem main1 : Theorem1.{u, v} := both.1
theorem main2 : Theorem2.{u, v} := both.2

end Three
