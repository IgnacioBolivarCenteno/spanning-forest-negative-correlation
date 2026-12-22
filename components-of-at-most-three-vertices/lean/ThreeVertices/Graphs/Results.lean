import ThreeVertices.CubeStatements
import ThreeVertices.GluingStatements
import ThreeVertices.TableProduct
import ThreeVertices.Graphs.OneVertexTwoHubs
import ThreeVertices.Graphs.PieceTables

/-! # Tables of small graphs: the proved statements -/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Three
universe u v

theorem tabOn_piece_pf : tabOn_piece_st.{u, v} := fun G w t ht hw S I hI hd he => SmallGraphAux.piece G w t ht hw S I hI hd he

theorem PT_perm_pf : PT_perm_st := ⟨SmallGraphAux.perm_inner, SmallGraphAux.perm_term⟩

theorem link_one_pf : link_one_st := fun a x y z => SmallGraphAux.one' a x y z _ (SmallGraphAux.star_tab a)

theorem link_hubs_pf : link_hubs_st := fun s r z h0 h1 => SmallGraphAux.hubs s r z h0 h1

theorem PT_nn_pf : PT_nn_st := SmallGraphAux.nn

theorem PT_cont_pf : PT_cont_st := SmallGraphAux.cont

theorem PT_adm_pf : PT_adm_st := SmallGraphAux.adm

end Three
