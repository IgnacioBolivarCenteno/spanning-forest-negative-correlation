import Stars.Statements

/-!
# For fixed marks `Psi` has degree at most 2 in the probability of a leaf
-/

open KGW
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- `Psi0` written out. -/
theorem Psi0_eq (N : Fin 4 → ℝ) (H : ℝ) (Om : Fin 4 → Fin 4 → ℝ) : Psi0 N H Om =
    H ^ 2 * det4 N ^ 2 + 2 * H * det4 N * (N 3 * Om 0 2 - N 2 * Om 0 3 - N 1 * Om 1 2 + N 0 * Om 1 3)
    + 2 * det4 N * (Om 0 2 * Om 1 3 - Om 0 3 * Om 1 2)
    + (Om 0 0 * (N 3 ^ 2 * Om 2 2 - N 2 * N 3 * (Om 2 3 + Om 3 2) + N 2 ^ 2 * Om 3 3)
      + Om 0 1 * (-(N 1 * N 3 * Om 2 2) + N 0 * N 3 * Om 3 2 + N 1 * N 2 * Om 2 3 - N 0 * N 2 * Om 3 3)
      + Om 1 0 * (-(N 1 * N 3 * Om 2 2) + N 0 * N 3 * Om 2 3 + N 1 * N 2 * Om 3 2 - N 0 * N 2 * Om 3 3)
      + Om 1 1 * (N 1 ^ 2 * Om 2 2 - N 0 * N 1 * (Om 2 3 + Om 3 2) + N 0 ^ 2 * Om 3 3)) := by
  simp only [Psi0, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem quad_pf : quad_st := by
  intro s p n u hp
  have hr : 1 + tot p ≠ 0 := by
    have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3
    unfold tot; positivity
  obtain ⟨r, hr'⟩ : ∃ r, r = 1 + tot p := ⟨_, rfl⟩
  have ht : tot p = r - 1 := by rw [hr']; ring
  rw [← hr'] at hr
  simp only [Psi, Psi0_eq, St.shift, det4, cross, ht, Matrix.cons_val]
  have e : 1 + (r - 1) = r := by ring
  simp only [e]
  field_simp
  ring

end Stars
