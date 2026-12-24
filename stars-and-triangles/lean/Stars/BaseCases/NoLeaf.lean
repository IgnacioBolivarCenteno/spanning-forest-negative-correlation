import Stars.Statements

/-!
# The star formula without leaves; first and second moments of the marks
-/

open KGW
namespace Stars

theorem mean1_quad {p : ℝ} (hp : 0 ≤ p) {f : ℝ → ℝ} (a b c : ℝ) (hf : ∀ x, f x = a + b * x + c * x ^ 2) :
    mean1 p f = a + b * p + c * (p ^ 2 + p) := by
  have : 1 + p ≠ 0 := by positivity
  simp only [mean1, hf]; field_simp; ring

/-- A sum of products over the marks: enough for every polynomial of degree at most 2 in each mark. -/
theorem mean_sq_form {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) (c e0 e1 e2 e3 : ℝ) :
    (mean p fun n => (c + (n 0 * n 2 * e0 + n 0 * n 3 * e1 + n 1 * n 2 * e2 + n 1 * n 3 * e3)) ^ 2) =
      c ^ 2 + 2 * c * (p 0 * p 2 * e0 + p 0 * p 3 * e1 + p 1 * p 2 * e2 + p 1 * p 3 * e3)
      + (p 0 ^ 2 + p 0) * ((p 2 ^ 2 + p 2) * e0 ^ 2 + 2 * p 2 * p 3 * e0 * e1 + (p 3 ^ 2 + p 3) * e1 ^ 2)
      + (p 1 ^ 2 + p 1) * ((p 2 ^ 2 + p 2) * e2 ^ 2 + 2 * p 2 * p 3 * e2 * e3 + (p 3 ^ 2 + p 3) * e3 ^ 2)
      + 2 * p 0 * p 1 * ((p 2 ^ 2 + p 2) * e0 * e2 + p 2 * p 3 * (e0 * e3 + e1 * e2) + (p 3 ^ 2 + p 3) * e1 * e3) := by
  have h0 : 1 + p 0 ≠ 0 := by have := hp 0; positivity
  have h1 : 1 + p 1 ≠ 0 := by have := hp 1; positivity
  have h2 : 1 + p 2 ≠ 0 := by have := hp 2; positivity
  have h3 : 1 + p 3 ≠ 0 := by have := hp 3; positivity
  simp only [mean, mean1, Matrix.cons_val]
  field_simp
  ring

theorem base0_pf : base0_st := by
  intro E q hq
  have h : (fun n => valOp ([] : List (Op ℝ)) Psi (hub E q n)) = fun n => ((1 + tot q) * det4 E +
      (n 0 * n 2 * E 3 + n 0 * n 3 * (-E 2) + n 1 * n 2 * (-E 1) + n 1 * n 3 * E 0)) ^ 2 := by
    funext n
    simp only [valOp, hub, Psi, Psi0, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  simp only [List.map_nil, rhs, h]
  rw [mean_sq_form hq]
  simp only [tabOp, QE, Lam, tot, det4, Matrix.cons_val]
  ring

end Stars
