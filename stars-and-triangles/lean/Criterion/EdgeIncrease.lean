import Criterion.Marginals

/-! # Along an added terminal edge `Phi` increases on the region of the criterion -/

namespace KGW.PS

/-- `S^t adj(R) S`, `R` the symmetric matrix with unit diagonal and entries
`R12 = c`, `R13 = x`, `R23 = -y`. -/
def Gam (c x y a b d : ℝ) : ℝ :=
  (1 - y^2) * a^2 + (1 - x^2) * b^2 + (1 - c^2) * d^2
    + 2 * (-(x*y) - c) * a * b + 2 * (-(c*y) - x) * a * d + 2 * (c*x + y) * b * d

theorem Gam_nonneg (c x y a b d : ℝ) (hy : y^2 < 1) (hM : 0 < Mm x y c) :
    0 ≤ Gam c x y a b d := by
  have h1 : 0 < 1 - y^2 := by linarith
  have key : (1 - y^2) * Gam c x y a b d
      = ((1 - y^2) * a + (-(x*y) - c) * b + (-(c*y) - x) * d)^2
        + Mm x y c * ((b + y*d)^2 + (1 - y^2) * d^2) := by
    simp only [Gam, Mm]; ring
  have h2 : 0 ≤ (1 - y^2) * Gam c x y a b d := by
    rw [key]; positivity
  exact nonneg_of_mul_nonneg_right h2 h1

set_option maxHeartbeats 8000000 in
theorem edge_identity (p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 c1 c2 c3 : ℝ) :
    Mm h2 h3 c1 * CE 1 (p01^2) (p02^2) (p03^2) (p12^2) (p13^2) (p23^2)
      (h0*(p12*p13*p23)) (h1*(p02*p03*p23)) (h2*(p01*p03*p13)) (h3*(p01*p02*p12))
      (-2*c1*(p02*p13)*(p03*p12) + (p01*p23)^2 - (p02*p13)^2 - (p03*p12)^2)
      (-2*c2*(p01*p23)*(p03*p12) - (p01*p23)^2 + (p02*p13)^2 - (p03*p12)^2)
      (-2*c3*(p01*p23)*(p02*p13) - (p01*p23)^2 - (p02*p13)^2 + (p03*p12)^2)
    = 4 * ((p01*p02^2*p12*p13*p23 * (-(c1*c3*h3) - c1*h0 - c3*h2 - h0*h2*h3 + h1*h3^2 - h1)
          + p01*p03^2*p12*p13*p23 * (-(c1*c2*h2) - c1*h0 - c2*h3 - h0*h2*h3 + h1*h2^2 - h1)
          + p01*p02*p03*p12^2*p23 * (-(c1*c2*h3) - c1*h1 - c2*h2 + h0*h3^2 - h0 - h1*h2*h3)
          + p01*p02*p03*p13^2*p23 * (-(c1*c3*h2) - c1*h1 - c3*h3 + h0*h2^2 - h0 - h1*h2*h3)
          + p01*p02*p03*p12*p13*(1 + p23^2) * Mm h2 h3 c1
          + p02^2*p03*p12*p13^2*p23 * (-(c1^2*c3) + c1*h0*h2 + c1*h1*h3 + c3 + h0*h3 + h1*h2)
          + p02*p03^2*p12^2*p13*p23 * (-(c1^2*c2) + c1*h0*h3 + c1*h1*h2 + c2 + h0*h2 + h1*h3))^2
      + Gam c1 h2 h3
          (p01*p02^2*p12*p13*p23 * (c2 - c1*c3 + h0*h2 + h1*h3)
            - p01*p02*p03*p12^2*p23 * (c3 - c1*c2 + h0*h3 + h1*h2))
          (p01*p03^2*p12*p13*p23 * (c3 - c1*c2 + h0*h3 + h1*h2)
            - p01*p02*p03*p13^2*p23 * (c2 - c1*c3 + h0*h2 + h1*h3))
          (p02^2*p03*p12*p13^2*p23 * (c2 - c1*c3 + h0*h2 + h1*h3)
            - p02*p03^2*p12^2*p13*p23 * (c3 - c1*c2 + h0*h3 + h1*h2))
      + Omh h0 h1 h2 h3 c1 c2 c3 *
        (Gam c1 h2 h3 (p01*p02^2*p12*p13*p23 + c1*(p01*p02*p03*p12^2*p23))
            (-(p01*p02*p03*p13^2*p23) + c1*(-(p01*p03^2*p12*p13*p23)))
            (p02^2*p03*p12*p13^2*p23 + c1*(p02*p03^2*p12^2*p13*p23))
          + (1 - c1^2) * Gam c1 h2 h3 (p01*p02*p03*p12^2*p23) (-(p01*p03^2*p12*p13*p23))
              (p02*p03^2*p12^2*p13*p23)
          + Mm h2 h3 c1 * (1 - p23^2) * (p01*p02*p03*p12*p13*p23)^2)) := by
  simp only [Mm, CE, CZ, Ca, Cb, Cm, Ck, Gam, Omh]; ring

theorem Mm_c_lt (x y c : ℝ) (hx : x^2 < 1) (hy : y^2 < 1) (h : 0 < Mm x y c) : c^2 < 1 := by
  have e : Mm x y c = (1 - x^2) * (1 - y^2) - (c + x*y)^2 := by simp only [Mm]; ring
  have h2 : (c*x + y)^2 + (Mm x y c) = (1 - c^2) * (1 - x^2) := by simp only [Mm]; ring
  have h3 : 0 < (1 - c^2) * (1 - x^2) := by rw [← h2]; positivity
  have := (pos_iff_pos_of_mul_pos h3).2 (by linarith)
  linarith

theorem CE_pos_norm (p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 c1 c2 c3 : ℝ)
    (q01 : 0 < p01) (q02 : 0 < p02) (q03 : 0 < p03) (q12 : 0 < p12) (q13 : 0 < p13) (q23 : 0 < p23)
    (hz : p23^2 < 1) (k2 : h2^2 < 1) (k3 : h3^2 < 1) (hM : 0 < Mm h2 h3 c1)
    (hO : 0 < Omh h0 h1 h2 h3 c1 c2 c3) :
    0 < CE 1 (p01^2) (p02^2) (p03^2) (p12^2) (p13^2) (p23^2)
      (h0*(p12*p13*p23)) (h1*(p02*p03*p23)) (h2*(p01*p03*p13)) (h3*(p01*p02*p12))
      (-2*c1*(p02*p13)*(p03*p12) + (p01*p23)^2 - (p02*p13)^2 - (p03*p12)^2)
      (-2*c2*(p01*p23)*(p03*p12) - (p01*p23)^2 + (p02*p13)^2 - (p03*p12)^2)
      (-2*c3*(p01*p23)*(p02*p13) - (p01*p23)^2 - (p02*p13)^2 + (p03*p12)^2) := by
  have hc := Mm_c_lt h2 h3 c1 k2 k3 hM
  have h1c : 0 < 1 - c1^2 := by linarith
  have h1p : 0 < 1 - p23^2 := by linarith
  have g := fun a b d => Gam_nonneg c1 h2 h3 a b d k3 hM
  refine (pos_iff_pos_of_mul_pos (a := Mm h2 h3 c1) ?_).1 hM
  rw [edge_identity]
  have := g (p01*p02^2*p12*p13*p23 * (c2 - c1*c3 + h0*h2 + h1*h3)
            - p01*p02*p03*p12^2*p23 * (c3 - c1*c2 + h0*h3 + h1*h2))
          (p01*p03^2*p12*p13*p23 * (c3 - c1*c2 + h0*h3 + h1*h2)
            - p01*p02*p03*p13^2*p23 * (c2 - c1*c3 + h0*h2 + h1*h3))
          (p02^2*p03*p12*p13^2*p23 * (c2 - c1*c3 + h0*h2 + h1*h3)
            - p02*p03^2*p12^2*p13*p23 * (c3 - c1*c2 + h0*h3 + h1*h2))
  have t2 := g (p01*p02^2*p12*p13*p23 + c1*(p01*p02*p03*p12^2*p23))
            (-(p01*p02*p03*p13^2*p23) + c1*(-(p01*p03^2*p12*p13*p23)))
            (p02^2*p03*p12*p13^2*p23 + c1*(p02*p03^2*p12^2*p13*p23))
  have t3 := mul_nonneg h1c.le (g (p01*p02*p03*p12^2*p23) (-(p01*p03^2*p12*p13*p23))
              (p02*p03^2*p12^2*p13*p23))
  have t4 : 0 < Mm h2 h3 c1 * (1 - p23^2) * (p01*p02*p03*p12*p13*p23)^2 := by positivity
  have t5 := mul_pos hO (add_pos_of_nonneg_of_pos (add_nonneg t2 t3) t4)
  positivity

end KGW.PS
