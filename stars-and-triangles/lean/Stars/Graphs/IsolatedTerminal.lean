import Stars.Statements
import ThreeVertices.Correlation.IsolatedTerminal

/-!
# A graph in which one terminal has no edge has a certificate with one point

The inequality for three vertices that is needed here is `three_ineq` in `ThreeVertices/Correlation/IsolatedTerminal.lean`.
-/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Stars
open Three Three.CorrelationAux
universe u v

/-- One point, `R = cr T / T 14`, `L = 0`. -/
theorem cert_point {T : Tab} (h14 : 0 < T 14) (hs : sg T = 0)
    (hE : ∀ E : Fin 4 → ℝ, T 14 ^ 2 * det4 (fun a => E a + cr T a / T 14) ^ 2 ≤ QE E T) : Cert T := by
  refine ⟨h14, Unit, inferInstance, fun _ => 1, fun _ a => cr T a / T 14, fun _ => 0, by simp, by simp,
    fun _ => PosSemidef.zero, by simp, ?_, by simp [hs], fun E => ?_⟩
  · simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, det4]
    field_simp
  · refine le_trans (le_of_eq ?_) (hE E)
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, sd, sdet, det4, Matrix.zero_apply, Pi.add_apply]
    ring

/-- The quadratic form behind the four cases. -/
theorem form_iso {x y z D Q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hD : 0 < D)
    (h : Q * (Q * D - (x * y + y * z + z * x)) ≤ x * y * z) (a b : ℝ) :
    0 ≤ D * (y * a ^ 2 + x * b ^ 2) - (Q * D - (x * y + y * z + z * x)) * (a + b) ^ 2 := by
  set k := Q * D - (x * y + y * z + z * x) with hk
  have h1 : 0 ≤ D * (y * a ^ 2 + x * b ^ 2) := by positivity
  rcases le_or_gt k 0 with h0 | h0
  · nlinarith [mul_nonneg (neg_nonneg.2 h0) (sq_nonneg (a + b))]
  · have h2 : k * (k + (x * y + y * z + z * x)) ≤ D * (x * y * z) := by
      have : k + (x * y + y * z + z * x) = Q * D := by rw [hk]; ring
      rw [this]; nlinarith [mul_le_mul_of_nonneg_left h hD.le]
    have hxyz : 0 < x * y * z := by
      by_contra hn
      have h3 : x * y * z = 0 := le_antisymm (not_lt.1 hn) (by positivity)
      rw [h3, mul_zero] at h2
      have : 0 < k * (k + (x * y + y * z + z * x)) := mul_pos h0 (by positivity)
      linarith
    have hz' : 0 < z := hz.lt_of_ne' (by rintro rfl; simp at hxyz)
    have hxy : 0 < x * y := (mul_nonneg hx hy).lt_of_ne' (fun e => by rw [e] at hxyz; simp at hxyz)
    have h4 : k * (x + y) ≤ D * (x * y) := by
      have : k * (x + y) * z ≤ D * (x * y) * z := by nlinarith [mul_pos h0 h0, mul_nonneg h0.le hxy.le]
      exact le_of_mul_le_mul_right this hz'
    have h5 : x * y * (a + b) ^ 2 ≤ (x + y) * (y * a ^ 2 + x * b ^ 2) := by nlinarith [sq_nonneg (y * a - x * b)]
    have h6 : k * (x * y * (a + b) ^ 2) ≤ D * (x * y) * (y * a ^ 2 + x * b ^ 2) :=
      (mul_le_mul_of_nonneg_left h5 h0.le).trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h4 (by positivity))
    have h7 : 0 ≤ x * y * (D * (y * a ^ 2 + x * b ^ 2) - k * (a + b) ^ 2) := by linarith
    exact (mul_nonneg_iff_of_pos_left hxy).1 h7

/-! The four tables with one terminal isolated. -/

set_option maxHeartbeats 400000

theorem cert_J0 {Q x y z D : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hD : 0 < D)
    (h : Q * (Q * D - (x * y + y * z + z * x)) ≤ x * y * z) :
    Cert ![0, 0, 0, 0, 0, 0, 0, 0, 0, Q, x, 0, y, z, D] := by
  refine cert_point (by simpa using hD) (by simp [sg]) fun E => ?_
  rw [← sub_nonneg]; refine (form_iso hx hy hz hD h (E 0) (E 1)).trans_eq ?_
  simp only [QE, det4, cr, Matrix.cons_val, mul_zero, zero_mul, add_zero, sub_zero, zero_div]
  field_simp
  ring

theorem cert_J1 {Q x y z D : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hD : 0 < D)
    (h : Q * (Q * D - (x * y + y * z + z * x)) ≤ x * y * z) :
    Cert ![0, 0, 0, 0, 0, Q, 0, x, 0, 0, 0, y, 0, z, D] := by
  refine cert_point (by simpa using hD) (by simp [sg]) fun E => ?_
  rw [← sub_nonneg]; refine (form_iso hx hy hz hD h (E 2) (E 3)).trans_eq ?_
  simp only [QE, det4, cr, Matrix.cons_val, mul_zero, zero_mul, add_zero, sub_zero, zero_div]
  field_simp
  ring

theorem cert_J2 {Q x y z D : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hD : 0 < D)
    (h : Q * (Q * D - (x * y + y * z + z * x)) ≤ x * y * z) :
    Cert ![0, 0, Q, 0, z, 0, 0, 0, 0, 0, 0, x, y, 0, D] := by
  refine cert_point (by simpa using hD) (by simp [sg]) fun E => ?_
  rw [← sub_nonneg]; refine (form_iso hx hy hz hD h (E 0) (E 2)).trans_eq ?_
  simp only [QE, det4, cr, Matrix.cons_val, mul_zero, zero_mul, add_zero, sub_zero, zero_div]
  field_simp
  ring

theorem cert_J3 {Q x y z D : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hD : 0 < D)
    (h : Q * (Q * D - (x * y + y * z + z * x)) ≤ x * y * z) :
    Cert ![0, Q, 0, 0, z, 0, 0, x, 0, 0, y, 0, 0, 0, D] := by
  refine cert_point (by simpa using hD) (by simp [sg]) fun E => ?_
  rw [← sub_nonneg]; refine (form_iso hx hy hz hD h (E 1) (E 3)).trans_eq ?_
  simp only [QE, det4, cr, Matrix.cons_val, mul_zero, zero_mul, add_zero, sub_zero, zero_div]
  field_simp
  ring

/-- Which entry of `T` stands at each place of `permT (swap 0 i) T`. -/
theorem patl_swap : ∀ (i : Fin 4) (k : Fin 15), patl id (rep k ∘ (Equiv.swap 0 i).symm) =
    (![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
      ![0, 1, 2, 3, 4, 9, 8, 10, 6, 5, 7, 12, 11, 13, 14],
      ![0, 1, 9, 8, 10, 5, 6, 7, 3, 2, 4, 13, 12, 11, 14],
      ![0, 9, 2, 6, 12, 5, 3, 13, 8, 1, 10, 11, 4, 7, 14]] : Fin 4 → Fin 15 → Fin 15) i k := by
  decide +kernel

theorem perm_Iz0 (Q x y z D : ℝ) : permT (Equiv.swap 0 0) (Iz Q x y z D) = ![0, 0, 0, 0, 0, 0, 0, 0, 0, Q, x, 0, y, z, D] := by
  funext k; rw [permT, patl_swap]; fin_cases k <;> simp [Iz]

theorem perm_Iz1 (Q x y z D : ℝ) : permT (Equiv.swap 0 1) (Iz Q x y z D) = ![0, 0, 0, 0, 0, Q, 0, x, 0, 0, 0, y, 0, z, D] := by
  funext k; rw [permT, patl_swap]; fin_cases k <;> simp [Iz]

theorem perm_Iz2 (Q x y z D : ℝ) : permT (Equiv.swap 0 2) (Iz Q x y z D) = ![0, 0, Q, 0, x, 0, 0, 0, 0, 0, 0, z, y, 0, D] := by
  funext k; rw [permT, patl_swap]; fin_cases k <;> simp [Iz]

theorem perm_Iz3 (Q x y z D : ℝ) : permT (Equiv.swap 0 3) (Iz Q x y z D) = ![0, Q, 0, 0, y, 0, 0, z, 0, 0, x, 0, 0, 0, D] := by
  funext k; rw [permT, patl_swap]; fin_cases k <;> simp [Iz]

theorem isolated_pf : isolated_st.{u, v} := by
  intro V E _ G w t ht hw L i hi
  have ht' : Function.Injective (t ∘ Equiv.swap 0 i) := ht.comp (Equiv.injective _)
  obtain ⟨Q, x, y, z, D, e⟩ := tab_iso G w L (t ∘ Equiv.swap 0 i) ht' (by
    intro e he; simpa using hi e he)
  have hN := tabOn_nn G w hw L _ ht'
  have hI := tab_ineq G w hw L (t ∘ Equiv.swap 0 i)
  rw [e] at hN hI
  have hx : 0 ≤ x := hN.1 10
  have hy : 0 ≤ y := hN.1 12
  have hz : 0 ≤ z := hN.1 13
  have hQ : 0 ≤ Q := hN.1 9
  have hD : 0 < D := hN.2
  simp only [Iz, Zt_eq, P12, P13, P23, H0, Matrix.cons_val] at hI
  have h : Q * (Q * D - (x * y + y * z + z * x)) ≤ x * y * z := by nlinarith
  have hT : tabOn G w L t = permT (Equiv.swap 0 i) (Iz Q x y z D) := by
    rw [← e, tabOn_perm]
    congr 1; funext j; simp
  rw [hT]
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    clear * -; revert i; decide
  · rw [perm_Iz0]; exact cert_J0 hx hy hz hD h
  · rw [perm_Iz1]; exact cert_J1 hx hy hz hD h
  · rw [perm_Iz2]; exact cert_J2 hz hy hx hD (by linarith)
  · rw [perm_Iz3]; exact cert_J3 hz hx hy hD (by linarith)

end Stars
