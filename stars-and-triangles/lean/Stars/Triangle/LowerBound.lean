import Stars.Triangle.ShiftIdentity

/-!
# The pointwise bound for the triangle, from the shift identity and Cauchy's inequality
-/

open Finset Matrix
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- `n_a · (t × n_c)`. -/
noncomputable def vv (n : Fin 3 → Fin 4 → ℝ) (t : Fin 3 → ℝ) (a c : Fin 4) : ℝ :=
  n 0 a * (t 1 * n 2 c - t 2 * n 1 c) + n 1 a * (t 2 * n 0 c - t 0 * n 2 c) + n 2 a * (t 0 * n 1 c - t 1 * n 0 c)

noncomputable def vec (f : Fin 4 → Fin 4 → ℝ) : Fin 4 → ℝ := ![f 0 2, f 0 3, f 1 2, f 1 3]

noncomputable def dot3 (a b : Fin 3 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

theorem pol_vv (n : Fin 3 → Fin 4 → ℝ) (t : Fin 3 → ℝ) (w : Fin 4 → ℝ) : pol w (vec (vv n t)) = -dot3 t (JJ n w) := by
  simp only [pol, vec, vv, dot3, JJ, kk, Matrix.cons_val]; ring

theorem det_vv (n : Fin 3 → Fin 4 → ℝ) (t : Fin 3 → ℝ) :
    det4 (vec (vv n t)) = dot3 t (crs n 2 3) * dot3 t (crs n 0 1) := by
  simp only [det4, vec, vv, dot3, crs, Matrix.cons_val]; ring

theorem thj_dot (S0 S1 S2 x y z : ℝ) (j j' : Fin 3 → ℝ) : dot3 (thj S0 S1 S2 x y z j) j' =
    x * b1 S2 y z j * b1 S2 y z j' + y * z * j 2 * j' 2 + y * b3 S1 x z j * b3 S1 x z j' + x * z * j 1 * j' 1
      + z * b5 S0 x y j * b5 S0 x y j' + x * y * j 0 * j' 0 := by
  simp only [dot3, thj, Matrix.cons_val]; simp only [b1, b3, b5]; ring

theorem JJ_lin (n : Fin 3 → Fin 4 → ℝ) (d : ℝ) (e f : Fin 4 → ℝ) (t : Fin 3 → ℝ) :
    dot3 t (JJ n fun i => d * e i + f i) = d * dot3 t (JJ n e) + dot3 t (JJ n f) := by
  simp only [dot3, JJ, kk, pol, Matrix.cons_val]; ring

/-- The linear part. -/
theorem triF_eq (E : Fin 4 → ℝ) (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (n : Fin 3 → Fin 4 → ℝ) (S0 S1 S2 x y z : ℝ)
    (h0 : S0 = 1 + tot (s 0)) (h1 : S1 = 1 + tot (s 1)) (h2 : S2 = 1 + tot (s 2)) (hx : x = r 2) (hy : y = r 1) (hz : z = r 0) :
    dd S0 S1 S2 x y z * triF E s r n = det4 (fun i => dd S0 S1 S2 x y z * E i + vec (dR S0 S1 S2 x y z n) i)
      - dot3 (thj S0 S1 S2 x y z (crs n 2 3)) (crs n 0 1) := by
  rw [thj_dot]
  simp only [triF, ← h0, ← h1, ← h2, ← hx, ← hy, ← hz]
  simp only [dd, det4, vec, dR, b1, b3, b5, crs, pol, cross, Pi.add_apply, Matrix.cons_val]
  ring

theorem RT_eq (E : Fin 4 → ℝ) (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (n : Fin 3 → Fin 4 → ℝ) (S0 S1 S2 x y z : ℝ)
    (h0 : S0 = 1 + tot (s 0)) (h1 : S1 = 1 + tot (s 1)) (h2 : S2 = 1 + tot (s 2)) (hx : x = r 2) (hy : y = r 1) (hz : z = r 0) :
    RT E s r n = triF E s r n ^ 2 + (x * (b1 S2 y z (JJ n E) + k1 n) ^ 2 + y * z * (JJ n E 2) ^ 2
      + y * (b3 S1 x z (JJ n E) + k3 n) ^ 2 + x * z * (JJ n E 1) ^ 2 + z * (b5 S0 x y (JJ n E) + k5 n) ^ 2
      + x * y * (JJ n E 0) ^ 2) := by
  have a1 : JJ n E 1 = -kk E (n 0) (n 2) := by simp only [JJ, kk, pol, Matrix.cons_val]; ring
  have a0 : kk E (n 2) (n 1) = -kk E (n 1) (n 2) := by simp only [kk, pol, Matrix.cons_val]; ring
  have a2 : kk E (n 1) (n 0) = -kk E (n 0) (n 1) := by simp only [kk, pol, Matrix.cons_val]; ring
  have b0 : JJ n E 0 = kk E (n 1) (n 2) := rfl
  have b2 : JJ n E 2 = kk E (n 0) (n 1) := rfl
  simp only [RT, triE, ← h0, ← h1, ← h2, ← hx, ← hy, ← hz, b1, b3, b5, k1, k3, k5, a0, a1, a2, b0, b2]
  ring

end Stars
