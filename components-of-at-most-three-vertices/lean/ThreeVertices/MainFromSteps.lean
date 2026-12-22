import ThreeVertices.GraphInduction
import ThreeVertices.GluingTheorem
import ThreeVertices.ThreeInnerVertices

/-!
# Both theorems from the statements of the steps

The hypotheses of `main_of` are the statements `..._st`. `MainTheorems.lean` applies it to their proofs.
-/

open KGW KGW.PS ForestCorrelations

namespace Three
universe u v

theorem main_of
    -- graphs
    (h_union : tabOn_union_st.{u, v}) (h_insert : tabOn_insert_st.{u, v}) (h_piece : tabOn_piece_st.{u, v})
    (h_nc : nc_of_good_st.{u, v}) (h_iso : isolated_st.{u, v})
    -- gluing
    (h_nf : nf_st) (h_dat : dat_mul_st) (h_ret : retained_st) (h_tv : tv_st) (h_tvc : tv_conv_st)
    (h_frame : gframe_st) (h_cov : cov_st) (h_merge : merge_st) (h_gram : gram_st)
    -- small graphs
    (h_perm : perm_st) (h_PTperm : PT_perm_st) (h_nn : PT_nn_st) (h_cont : PT_cont_st) (h_adm : PT_adm_st)
    (h_base : base_st) (h_red : reduction_st) (h_S2 : S2_st) (h_D : D_st) (h_rem : removal2_st)
    -- cube
    (h_side : cube_side_st) (h_deg : cube_deg_st) (h_curve : curve_st) (h_end : cube_end_st) :
    Theorem1.{u, v} ∧ Theorem2.{u, v} := by
  have g : glue_st := glue_of h_nf h_dat h_ret h_tv h_tvc h_frame h_cov h_merge h_gram
  have p : pieces_st := pieces_of_cube h_PTperm h_perm h_red h_adm h_rem h_base h_D h_S2 h_cont h_nn
    (cube2_of h_side h_deg h_curve h_end)
  have t : Theorem2.{u, v} := theorem2_of h_union h_insert h_piece p h_iso g h_nc
  exact ⟨theorem1_of_theorem2 t, t⟩

end Three
