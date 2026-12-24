import Criterion.Marginals

/-! # `PhiP` is affine in the weight of an added terminal edge `23` -/

namespace KGW.PS

set_option maxHeartbeats 8000000 in
/-- The affinity in coordinates in which the five increments `z, a, b, m, k` are variables. -/
theorem PhiP_edge_aux (w Z z p02 a h1 p12 b h0 l1 k h2 m l2 l3 : ℝ) :
    PhiP (Z + w*z) ((k+l1) + w*k) (p02 + w*a) ((a-p02+2*h1) + w*a)
      (p12 + w*b) ((b-p12+2*h0) + w*b) ((Z-z) + w*z)
      (h0 + w*b) (h1 + w*a) (h2 + w*m) ((m-h2+l1+(l2+l3)/2) + w*m) (l1 + w*k)
      (l2 + w*(2*m-k)) (l3 + w*(2*m-k))
      = PhiP Z (k+l1) p02 (a-p02+2*h1) p12 (b-p12+2*h0) (Z-z) h0 h1 h2 (m-h2+l1+(l2+l3)/2) l1 l2 l3
        + w * CE Z (k+l1) p02 (a-p02+2*h1) p12 (b-p12+2*h0) (Z-z) h0 h1 h2
            (m-h2+l1+(l2+l3)/2) l1 l2 l3 := by
  have e1 : Z - (Z - z) = z := by ring
  have e2 : p02 + (a-p02+2*h1) - 2*h1 = a := by ring
  have e3 : p12 + (b-p12+2*h0) - 2*h0 = b := by ring
  have e4 : h2 + (m-h2+l1+(l2+l3)/2) - l1 - (l2+l3)/2 = m := by ring
  have e5 : k + l1 - l1 = k := by ring
  rw [CE, e1, e2, e3, e4, e5]
  simp only [PhiP, CZ, Ca, Cb, Cm, Ck]; ring

theorem PhiP_edge (w Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3 : ℝ) :
    PhiP (Z + w*(Z-p23)) (p01 + w*(p01-l1)) (p02 + w*(p02+p03-2*h1)) (p03 + w*(p02+p03-2*h1))
      (p12 + w*(p12+p13-2*h0)) (p13 + w*(p12+p13-2*h0)) (p23 + w*(Z-p23))
      (h0 + w*(p12+p13-2*h0)) (h1 + w*(p02+p03-2*h1)) (h2 + w*(h2+h3-l1-(l2+l3)/2))
      (h3 + w*(h2+h3-l1-(l2+l3)/2)) (l1 + w*(p01-l1))
      (l2 + w*(2*(h2+h3-l1-(l2+l3)/2)-(p01-l1))) (l3 + w*(2*(h2+h3-l1-(l2+l3)/2)-(p01-l1)))
      = PhiP Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3
        + w * CE Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3 := by
  have key := PhiP_edge_aux w Z (Z-p23) p02 (p02+p03-2*h1) h1 p12 (p12+p13-2*h0) h0 l1 (p01-l1)
    h2 (h2+h3-l1-(l2+l3)/2) l2 l3
  have e1 : Z - (Z - p23) = p23 := by ring
  have e2 : p02+p03-2*h1 - p02 + 2*h1 = p03 := by ring
  have e3 : p12+p13-2*h0 - p12 + 2*h0 = p13 := by ring
  have e4 : h2+h3-l1-(l2+l3)/2 - h2 + l1 + (l2+l3)/2 = h3 := by ring
  have e5 : p01 - l1 + l1 = p01 := by ring
  rw [e1, e2, e3, e4, e5] at key
  exact key

end KGW.PS
