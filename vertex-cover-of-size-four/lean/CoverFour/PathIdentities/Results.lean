import CoverFour.Statements
import CoverFour.PathIdentities.FromChain
import CoverFour.ThreeSpecial.Identity

/-!
# The two identities

(I1) `R(m) = K(m, m)` and (I2) `Z(0) A(m) = K(0, m)`. Each has its own certificate (`FirstCertificate`, `SecondCertificate`); the meaning
of the automaton is proved in the folder `Meaning`, and the polynomial identity for `E3` in the folder `ThreeSpecial`.
-/

open ForestCorrelations Finset
open scoped Classical

namespace CoverFour
universe u v

theorem chain_pf : Automaton.chain_st := fun y u v w => by
  have h1 : Automaton.k3s = ThreeSpecial.k3sp := rfl
  have h2 : Automaton.Formulas.g3 y = ThreeSpecial.g3 y := rfl
  rw [Automaton.ee3, h1, h2]
  exact (ThreeSpecial.E3_chain y u v w).symm

theorem ident1_pf : ident1_st := Automaton.ident1_of_chain chain_pf

theorem ident2_pf : ident2_st := Automaton.ident2_of_chain chain_pf

end CoverFour
