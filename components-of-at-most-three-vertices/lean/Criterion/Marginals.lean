import Criterion.Minors

/-!
# The quintic in marginal coordinates

`PhiP` is `Phi` as a polynomial in the total, the marginals and the numbers `l_k`; `CE` is its derivative along an added
edge between the terminals 2 and 3. `Omh` and `Mm` are the two functions that define the region of the criterion.
-/

namespace KGW.PS

/-- `Phi` as a polynomial in the marginal coordinates `Z, P_ij, H_i, l_k = W + 2 F_k - (F_1+F_2+F_3)`. -/
noncomputable def PhiP (Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3 : ℝ) : ℝ :=
  -Z^2*l1*l2*l3 - 16*Z*h0*h1*h2*h3 + 4*Z*h0*h1*l1*p01 + 4*Z*h0*h2*l2*p02 + 4*Z*h0*h3*l3*p03 +
    4*Z*h1*h2*l3*p12 + 4*Z*h1*h3*l2*p13 + 4*Z*h2*h3*l1*p23 - Z*l1^2*p01*p23 - Z*l1*l2*p01*p23 -
    Z*l1*l2*p02*p13 + Z*l1*l2*p03*p12 - Z*l1*l3*p01*p23 + Z*l1*l3*p02*p13 - Z*l1*l3*p03*p12 -
    Z*l2^2*p02*p13 + Z*l2*l3*p01*p23 - Z*l2*l3*p02*p13 - Z*l2*l3*p03*p12 - Z*l3^2*p03*p12 -
    4*h0^2*p01*p02*p03 - 4*h0*h1*p01^2*p23 + 4*h0*h1*p01*p02*p13 + 4*h0*h1*p01*p03*p12 +
    4*h0*h2*p01*p02*p23 - 4*h0*h2*p02^2*p13 + 4*h0*h2*p02*p03*p12 + 4*h0*h3*p01*p03*p23 +
    4*h0*h3*p02*p03*p13 - 4*h0*h3*p03^2*p12 - 4*h1^2*p01*p12*p13 + 4*h1*h2*p01*p12*p23 +
    4*h1*h2*p02*p12*p13 - 4*h1*h2*p03*p12^2 + 4*h1*h3*p01*p13*p23 - 4*h1*h3*p02*p13^2 +
    4*h1*h3*p03*p12*p13 - 4*h2^2*p02*p12*p23 - 4*h2*h3*p01*p23^2 + 4*h2*h3*p02*p13*p23 +
    4*h2*h3*p03*p12*p23 - 4*h3^2*p03*p13*p23 + l1*p01^2*p23^2 - 2*l1*p01*p02*p13*p23 -
    2*l1*p01*p03*p12*p23 + l1*p02^2*p13^2 - 2*l1*p02*p03*p12*p13 + l1*p03^2*p12^2 + l2*p01^2*p23^2 -
    2*l2*p01*p02*p13*p23 - 2*l2*p01*p03*p12*p23 + l2*p02^2*p13^2 - 2*l2*p02*p03*p12*p13 +
    l2*p03^2*p12^2 + l3*p01^2*p23^2 - 2*l3*p01*p02*p13*p23 - 2*l3*p01*p03*p12*p23 + l3*p02^2*p13^2 -
    2*l3*p02*p03*p12*p13 + l3*p03^2*p12^2

set_option maxHeartbeats 4000000 in
/-- Partial derivative of `PhiP` used in `CE`. -/
noncomputable def CZ (Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3 : ℝ) : ℝ :=
  4*Z*h2*h3*l1 - Z*l1^2*p01 - 2*Z*l1*l2*l3 - Z*l1*l2*p01 - Z*l1*l3*p01 + Z*l2*l3*p01 -
    16*h0*h1*h2*h3 + 4*h0*h1*l1*p01 - 4*h0*h1*p01^2 + 4*h0*h2*l2*p02 + 4*h0*h2*p01*p02 +
    4*h0*h3*l3*p03 + 4*h0*h3*p01*p03 + 4*h1*h2*l3*p12 + 4*h1*h2*p01*p12 + 4*h1*h3*l2*p13 +
    4*h1*h3*p01*p13 - 4*h2^2*p02*p12 + 4*h2*h3*l1*p23 - 8*h2*h3*p01*p23 + 4*h2*h3*p02*p13 +
    4*h2*h3*p03*p12 - 4*h3^2*p03*p13 - l1^2*p01*p23 - l1*l2*p01*p23 - l1*l2*p02*p13 + l1*l2*p03*p12
    - l1*l3*p01*p23 + l1*l3*p02*p13 - l1*l3*p03*p12 + 2*l1*p01^2*p23 - 2*l1*p01*p02*p13 -
    2*l1*p01*p03*p12 - l2^2*p02*p13 + l2*l3*p01*p23 - l2*l3*p02*p13 - l2*l3*p03*p12 + 2*l2*p01^2*p23
    - 2*l2*p01*p02*p13 - 2*l2*p01*p03*p12 - l3^2*p03*p12 + 2*l3*p01^2*p23 - 2*l3*p01*p02*p13 -
    2*l3*p01*p03*p12

set_option maxHeartbeats 4000000 in
/-- Partial derivative of `PhiP` used in `CE`. -/
noncomputable def Ca (Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3 : ℝ) : ℝ :=
  -16*Z*h0*h2*h3 + 4*Z*h0*h2*l2 + 4*Z*h0*h3*l3 + 4*Z*h0*l1*p01 + 4*Z*h2*l3*p12 + 4*Z*h3*l2*p13 +
    Z*l1*l2*p12 - Z*l1*l2*p13 - Z*l1*l3*p12 + Z*l1*l3*p13 - Z*l2^2*p13 - Z*l2*l3*p12 - Z*l2*l3*p13 -
    Z*l3^2*p12 - 4*h0^2*p01*p02 - 4*h0^2*p01*p03 + 4*h0*h1*p01*p12 + 4*h0*h1*p01*p13 +
    4*h0*h2*p01*p23 + 4*h0*h2*p02*p12 - 8*h0*h2*p02*p13 + 4*h0*h2*p03*p12 + 4*h0*h3*p01*p23 +
    4*h0*h3*p02*p13 - 8*h0*h3*p03*p12 + 4*h0*h3*p03*p13 - 4*h0*p01^2*p23 + 4*h0*p01*p02*p13 +
    4*h0*p01*p03*p12 - 4*h1*h2*p12^2 + 4*h1*h2*p12*p13 + 4*h1*h3*p12*p13 - 4*h1*h3*p13^2 -
    8*h1*p01*p12*p13 - 4*h2^2*p12*p23 + 4*h2*h3*p12*p23 + 4*h2*h3*p13*p23 + 4*h2*p01*p12*p23 +
    4*h2*p02*p12*p13 - 4*h2*p03*p12^2 - 4*h3^2*p13*p23 + 4*h3*p01*p13*p23 - 4*h3*p02*p13^2 +
    4*h3*p03*p12*p13 - 2*l1*p01*p12*p23 - 2*l1*p01*p13*p23 - 2*l1*p02*p12*p13 + 2*l1*p02*p13^2 +
    2*l1*p03*p12^2 - 2*l1*p03*p12*p13 - 2*l2*p01*p12*p23 - 2*l2*p01*p13*p23 - 2*l2*p02*p12*p13 +
    2*l2*p02*p13^2 + 2*l2*p03*p12^2 - 2*l2*p03*p12*p13 - 2*l3*p01*p12*p23 - 2*l3*p01*p13*p23 -
    2*l3*p02*p12*p13 + 2*l3*p02*p13^2 + 2*l3*p03*p12^2 - 2*l3*p03*p12*p13

set_option maxHeartbeats 4000000 in
/-- Partial derivative of `PhiP` used in `CE`. -/
noncomputable def Cb (Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3 : ℝ) : ℝ :=
  -16*Z*h1*h2*h3 + 4*Z*h1*h2*l3 + 4*Z*h1*h3*l2 + 4*Z*h1*l1*p01 + 4*Z*h2*l2*p02 + 4*Z*h3*l3*p03 -
    Z*l1*l2*p02 + Z*l1*l2*p03 + Z*l1*l3*p02 - Z*l1*l3*p03 - Z*l2^2*p02 - Z*l2*l3*p02 - Z*l2*l3*p03 -
    Z*l3^2*p03 + 4*h0*h1*p01*p02 + 4*h0*h1*p01*p03 - 4*h0*h2*p02^2 + 4*h0*h2*p02*p03 +
    4*h0*h3*p02*p03 - 4*h0*h3*p03^2 - 8*h0*p01*p02*p03 - 4*h1^2*p01*p12 - 4*h1^2*p01*p13 +
    4*h1*h2*p01*p23 + 4*h1*h2*p02*p12 + 4*h1*h2*p02*p13 - 8*h1*h2*p03*p12 + 4*h1*h3*p01*p23 -
    8*h1*h3*p02*p13 + 4*h1*h3*p03*p12 + 4*h1*h3*p03*p13 - 4*h1*p01^2*p23 + 4*h1*p01*p02*p13 +
    4*h1*p01*p03*p12 - 4*h2^2*p02*p23 + 4*h2*h3*p02*p23 + 4*h2*h3*p03*p23 + 4*h2*p01*p02*p23 -
    4*h2*p02^2*p13 + 4*h2*p02*p03*p12 - 4*h3^2*p03*p23 + 4*h3*p01*p03*p23 + 4*h3*p02*p03*p13 -
    4*h3*p03^2*p12 - 2*l1*p01*p02*p23 - 2*l1*p01*p03*p23 + 2*l1*p02^2*p13 - 2*l1*p02*p03*p12 -
    2*l1*p02*p03*p13 + 2*l1*p03^2*p12 - 2*l2*p01*p02*p23 - 2*l2*p01*p03*p23 + 2*l2*p02^2*p13 -
    2*l2*p02*p03*p12 - 2*l2*p02*p03*p13 + 2*l2*p03^2*p12 - 2*l3*p01*p02*p23 - 2*l3*p01*p03*p23 +
    2*l3*p02^2*p13 - 2*l3*p02*p03*p12 - 2*l3*p02*p03*p13 + 2*l3*p03^2*p12

set_option maxHeartbeats 4000000 in
/-- Partial derivative of `PhiP` used in `CE`. -/
noncomputable def Cm (Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3 : ℝ) : ℝ :=
  -2*Z^2*l1*l2 - 2*Z^2*l1*l3 - 16*Z*h0*h1*h2 - 16*Z*h0*h1*h3 + 8*Z*h0*h2*p02 + 8*Z*h0*h3*p03 +
    4*Z*h0*l2*p02 + 4*Z*h0*l3*p03 + 8*Z*h1*h2*p12 + 8*Z*h1*h3*p13 + 4*Z*h1*l2*p13 + 4*Z*h1*l3*p12 +
    4*Z*h2*l1*p23 + 4*Z*h3*l1*p23 - 4*Z*l1*p01*p23 + 2*Z*l2*p01*p23 - 6*Z*l2*p02*p13 -
    2*Z*l2*p03*p12 + 2*Z*l3*p01*p23 - 2*Z*l3*p02*p13 - 6*Z*l3*p03*p12 + 4*h0*p01*p02*p23 +
    4*h0*p01*p03*p23 - 4*h0*p02^2*p13 + 4*h0*p02*p03*p12 + 4*h0*p02*p03*p13 - 4*h0*p03^2*p12 +
    4*h1*p01*p12*p23 + 4*h1*p01*p13*p23 + 4*h1*p02*p12*p13 - 4*h1*p02*p13^2 - 4*h1*p03*p12^2 +
    4*h1*p03*p12*p13 - 4*h2*p01*p23^2 - 8*h2*p02*p12*p23 + 4*h2*p02*p13*p23 + 4*h2*p03*p12*p23 -
    4*h3*p01*p23^2 + 4*h3*p02*p13*p23 + 4*h3*p03*p12*p23 - 8*h3*p03*p13*p23 + 4*p01^2*p23^2 -
    8*p01*p02*p13*p23 - 8*p01*p03*p12*p23 + 4*p02^2*p13^2 - 8*p02*p03*p12*p13 + 4*p03^2*p12^2

set_option maxHeartbeats 4000000 in
/-- Partial derivative of `PhiP` used in `CE`. -/
noncomputable def Ck (Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3 : ℝ) : ℝ :=
  Z^2*l1*l2 + Z^2*l1*l3 - Z^2*l2*l3 + 4*Z*h0*h1*l1 + 4*Z*h0*h1*p01 - 4*Z*h0*h2*p02 - 4*Z*h0*h3*p03
    - 4*Z*h1*h2*p12 - 4*Z*h1*h3*p13 + 4*Z*h2*h3*p23 - Z*l1^2*p23 - Z*l1*l2*p23 - Z*l1*l3*p23 +
    Z*l2*l3*p23 - 2*Z*l2*p01*p23 + 2*Z*l2*p02*p13 + 2*Z*l2*p03*p12 - 2*Z*l3*p01*p23 + 2*Z*l3*p02*p13
    + 2*Z*l3*p03*p12 - 4*h0^2*p02*p03 - 8*h0*h1*p01*p23 + 4*h0*h1*p02*p13 + 4*h0*h1*p03*p12 +
    4*h0*h2*p02*p23 + 4*h0*h3*p03*p23 - 4*h1^2*p12*p13 + 4*h1*h2*p12*p23 + 4*h1*h3*p13*p23 -
    4*h2*h3*p23^2 + 2*l1*p01*p23^2 - 2*l1*p02*p13*p23 - 2*l1*p03*p12*p23 + 2*l2*p01*p23^2 -
    2*l2*p02*p13*p23 - 2*l2*p03*p12*p23 + 2*l3*p01*p23^2 - 2*l3*p02*p13*p23 - 2*l3*p03*p12*p23 -
    p01^2*p23^2 + 2*p01*p02*p13*p23 + 2*p01*p03*p12*p23 - p02^2*p13^2 + 2*p02*p03*p12*p13 -
    p03^2*p12^2

/-- The coefficient of `w` in `PhiP` when the terminal edge `23` of weight `w` is added. -/
noncomputable def CE (Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3 : ℝ) : ℝ :=
  (Z-p23) * CZ Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3
  + (p02+p03-2*h1) * Ca Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3
  + (p12+p13-2*h0) * Cb Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3
  + (h2+h3-l1-(l2+l3)/2) * Cm Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3
  + (p01-l1) * Ck Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3

set_option maxHeartbeats 4000000 in
theorem omegaCore_eq_PhiP (Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 w f1 f2 f3 : ℝ) :
    omegaCore Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 w f1 f2 f3
      = Z * PhiP Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 (w + 2 * f1 - (f1 + f2 + f3))
          (w + 2 * f2 - (f1 + f2 + f3)) (w + 2 * f3 - (f1 + f2 + f3)) := by
  simp only [omegaCore, PhiP]; ring

set_option maxHeartbeats 4000000 in
theorem PhiP_smul (t Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3 : ℝ) :
    PhiP (t*Z) (t*p01) (t*p02) (t*p03) (t*p12) (t*p13) (t*p23) (t*h0) (t*h1) (t*h2) (t*h3)
      (t*l1) (t*l2) (t*l3) = t^5 * PhiP Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3 := by
  simp only [PhiP]; ring

set_option maxHeartbeats 4000000 in
theorem CE_smul (t Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3 : ℝ) :
    CE (t*Z) (t*p01) (t*p02) (t*p03) (t*p12) (t*p13) (t*p23) (t*h0) (t*h1) (t*h2) (t*h3)
      (t*l1) (t*l2) (t*l3) = t^5 * CE Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3 := by
  simp only [CE, CZ, Ca, Cb, Cm, Ck]; ring

/-- The function `Omh` of the seven numbers, for which `Phi = 4 A_1 A_2 A_3 Omh / Z`. -/
noncomputable def Omh (h0 h1 h2 h3 c1 c2 c3 : ℝ) : ℝ :=
  1 - (c1^2 + c2^2 + c3^2) + 2*c1*c2*c3 - (h0^2 + h1^2 + h2^2 + h3^2)
    - 2*(h0*h1*c1 + h2*h3*c1 + h0*h2*c2 + h1*h3*c2 + h0*h3*c3 + h1*h2*c3) - 4*h0*h1*h2*h3

/-- `M(ij) = 1 - h_i^2 - h_j^2 - c^2 - 2 h_i h_j c`. -/
noncomputable def Mm (x y c : ℝ) : ℝ := 1 - x^2 - y^2 - c^2 - 2*x*y*c

end KGW.PS
