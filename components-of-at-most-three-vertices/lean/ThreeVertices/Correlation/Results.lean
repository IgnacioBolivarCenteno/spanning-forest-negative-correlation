import ThreeVertices.CubeStatements
import ThreeVertices.GluingStatements
import ThreeVertices.TableProduct
import ThreeVertices.Correlation.FibreConvexity
import ThreeVertices.Correlation.NegativeCorrelation
import ThreeVertices.Correlation.IsolatedTerminal

/-! # Fibre convexity, negative correlation, isolated terminal: the proved statements -/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Three
universe u v

theorem fibre2_pf : fibre2_st := CorrelationAux.fibre2_pf'

theorem nc_of_good_pf : nc_of_good_st.{u, v} := CorrelationAux.nc_of_good_pf'

theorem isolated_pf (h_perm : perm_st) : isolated_st.{u, v} := CorrelationAux.isolated_pf' h_perm

end Three
