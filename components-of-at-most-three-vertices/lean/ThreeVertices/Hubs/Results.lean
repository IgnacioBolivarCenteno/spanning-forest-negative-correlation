import ThreeVertices.Hubs.SymmetryAndBase
import ThreeVertices.CubeStatements
import ThreeVertices.GluingStatements
import ThreeVertices.TableProduct
import ThreeVertices.Hubs.StrictPatterns

/-! # Two hubs, strict patterns, base graph: the proved statements -/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Three
universe u v

theorem hubs2_pf (h_perm : perm_st) (h_J : J_st) (h_iso : iso_scale_st) (h_o4 : order_four_st) (h_path : path_st) (h_pendant : pendant_st) (h_fibre : fibre2_st) : hubs2_st :=
  HubAux.hubs2_end h_perm h_J h_iso h_o4 h_path h_pendant h_fibre

theorem two_hubs_pf (h_hubs2 : hubs2_st) : two_hubs_st :=
  HubAux.two_hubs_end h_hubs2

theorem S1_pf (h_one : link_one_st) (h_iso : iso_scale_st) (h_pendant : pendant_st) : S1_st :=
  HubAux.S1_end h_one h_iso h_pendant

theorem S2_pf (h_hubs : link_hubs_st) (h_hubs2 : hubs2_st) (h_perm : perm_st) (h_PTperm : PT_perm_st) : S2_st :=
  HubAux.S2_end h_hubs h_hubs2 h_perm h_PTperm

theorem D_pf (h_hubs : link_hubs_st) (h_hubs2 : hubs2_st) (h_S1 : S1_st) (h_adm : PT_adm_st) : D_st :=
  HubAux.D_end h_hubs h_hubs2 h_S1 h_adm

end Three
