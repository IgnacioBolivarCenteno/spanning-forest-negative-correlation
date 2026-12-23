import CoverFour.PathIdentities.Reduction
import CoverFour.Meaning.TwoAutomata

/-!
# (I1) and (I2) from the polynomial identity for `E3`
-/

namespace CoverFour.Automaton

/-- `E3` is the chain of the tables `k30, k3s, k3s, y3`, for all weights over the reals. -/
def chain_st : Prop := ∀ y : Fin 3 → ℝ, ChainE3 y

theorem semR_of_chain (h : chain_st) : semR_st := fun _ x y m => semR_of (h y) x m
theorem semZ_of_chain (h : chain_st) : semZ_st := fun _ x y m => semZ_of (h y) x m
theorem ident1_of_chain (h : chain_st) : ident1_st := ident1_of_sem (semR_of_chain h)
theorem ident2_of_chain (h : chain_st) : ident2_st := ident2_of_sem (semZ_of_chain h)

end CoverFour.Automaton
