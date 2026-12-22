import Criterion.ClosedRegion

/-!
# The entries of a tilted table

The tilt keeps the seven numbers and makes every pair marginal small. It is used in `Criterion.Sufficiency`.
-/

namespace KGW.PS

set_option maxRecDepth 20000

open Filter Topology

/-- Nonnegative entries and a positive discrete weight. -/
def Nn (T : Table ℝ) : Prop := (∀ i, 0 ≤ T i) ∧ 0 < T 14

theorem tl_e1 (e : ℝ) (T : Table ℝ) : tl e T 1 = e^3 * ((1-e) * T 0 + T 1) := by
  simp [tl, mk, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, Wt, F1, F2, F3]; ring
theorem tl_e2 (e : ℝ) (T : Table ℝ) : tl e T 2 = e^3 * ((1-e) * T 0 + T 2) := by
  simp [tl, mk, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, Wt, F1, F2, F3]; ring
theorem tl_e5 (e : ℝ) (T : Table ℝ) : tl e T 5 = e^3 * ((1-e) * T 0 + T 5) := by
  simp [tl, mk, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, Wt, F1, F2, F3]; ring
theorem tl_e9 (e : ℝ) (T : Table ℝ) : tl e T 9 = e^3 * ((1-e) * T 0 + T 9) := by
  simp [tl, mk, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, Wt, F1, F2, F3]; ring
theorem tl_e0 (e : ℝ) (T : Table ℝ) : tl e T 0 = e^4 * T 0 := by
  simp [tl, mk, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, Wt, F1, F2, F3]
theorem tl_e3 (e : ℝ) (T : Table ℝ) : tl e T 3 = e^4 * T 3 := by
  simp [tl, mk, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, Wt, F1, F2, F3]
theorem tl_e6 (e : ℝ) (T : Table ℝ) : tl e T 6 = e^4 * T 6 := by
  simp [tl, mk, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, Wt, F1, F2, F3]
theorem tl_e8 (e : ℝ) (T : Table ℝ) : tl e T 8 = e^4 * T 8 := by
  simp [tl, mk, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, Wt, F1, F2, F3]
theorem tl_e4 (e : ℝ) (T : Table ℝ) : tl e T 4 = e^2 * ((1-e)^2 * P01 T
    + (e*(1-e)*(T 1 + T 2) + 2*e*(1-e)*T 3 + e*((1-e)+1)*T 4)) := by
  simp [tl, mk, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, Wt, F1, F2, F3]; ring
theorem tl_e7 (e : ℝ) (T : Table ℝ) : tl e T 7 = e^2 * ((1-e)^2 * P02 T
    + (e*(1-e)*(T 1 + T 5) + 2*e*(1-e)*T 6 + e*((1-e)+1)*T 7)) := by
  simp [tl, mk, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, Wt, F1, F2, F3]; ring
theorem tl_e10 (e : ℝ) (T : Table ℝ) : tl e T 10 = e^2 * ((1-e)^2 * P12 T
    + (e*(1-e)*(T 1 + T 9) + 2*e*(1-e)*T 8 + e*((1-e)+1)*T 10)) := by
  simp [tl, mk, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, Wt, F1, F2, F3]; ring
theorem tl_e11 (e : ℝ) (T : Table ℝ) : tl e T 11 = e^2 * ((1-e)^2 * P03 T
    + (e*(1-e)*(T 2 + T 5) + 2*e*(1-e)*T 8 + e*((1-e)+1)*T 11)) := by
  simp [tl, mk, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, Wt, F1, F2, F3]; ring
theorem tl_e12 (e : ℝ) (T : Table ℝ) : tl e T 12 = e^2 * ((1-e)^2 * P13 T
    + (e*(1-e)*(T 2 + T 9) + 2*e*(1-e)*T 6 + e*((1-e)+1)*T 12)) := by
  simp [tl, mk, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, Wt, F1, F2, F3]; ring
theorem tl_e13 (e : ℝ) (T : Table ℝ) : tl e T 13 = e^2 * ((1-e)^2 * P23 T
    + (e*(1-e)*(T 5 + T 9) + 2*e*(1-e)*T 3 + e*((1-e)+1)*T 13)) := by
  simp [tl, mk, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, Wt, F1, F2, F3]; ring
theorem tl_e14 (e : ℝ) (T : Table ℝ) : tl e T 14 = T 14 + ((1-e)*(1+e)*(T 4 + T 7 + T 10 + T 11 + T 12 + T 13)
    + (1-e)^2*(1+2*e)*(T 1 + T 2 + T 5 + T 9) + ((1-e)*(1+e))^2*(T 3 + T 6 + T 8)
    + (1-e)^3*(1+3*e)*T 0) := by
  simp [tl, mk, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, Wt, F1, F2, F3]; ring

end KGW.PS
