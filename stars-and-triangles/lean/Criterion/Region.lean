import Criterion.EdgeIncrease
import Criterion.Sylvester

/-!
# The region of the seven numbers

`Reg` is an open set of vectors `(h0, h1, h2, h3, c1, c2, c3)`. It is closed inside the set `Omh > 0`: a point where the closed
conditions and `Omh > 0` hold lies in `Reg`. So a path on which `Omh > 0` cannot leave it.
-/

namespace KGW.PS

open Matrix
open scoped ComplexOrder

/-- `Omh` of a vector `v = (h0,h1,h2,h3,c1,c2,c3)`. -/
noncomputable def Omv (v : Fin 7 → ℝ) : ℝ := Omh (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)

/-- The region: all `h_i^2 < 1`, all six `M(ij) > 0`, and `Omh > 0`. -/
def Reg : Set (Fin 7 → ℝ) := {v | v 0^2 < 1 ∧ v 1^2 < 1 ∧ v 2^2 < 1 ∧ v 3^2 < 1 ∧
  0 < Mm (v 0) (v 1) (v 4) ∧ 0 < Mm (v 2) (v 3) (v 4) ∧ 0 < Mm (v 0) (v 2) (v 5) ∧
  0 < Mm (v 1) (v 3) (v 5) ∧ 0 < Mm (v 0) (v 3) (v 6) ∧ 0 < Mm (v 1) (v 2) (v 6) ∧ 0 < Omv v}

/-- The closed conditions. -/
def CReg : Set (Fin 7 → ℝ) := {v | v 0^2 ≤ 1 ∧ v 1^2 ≤ 1 ∧ v 2^2 ≤ 1 ∧ v 3^2 ≤ 1 ∧
  0 ≤ Mm (v 0) (v 1) (v 4) ∧ 0 ≤ Mm (v 2) (v 3) (v 4) ∧ 0 ≤ Mm (v 0) (v 2) (v 5) ∧
  0 ≤ Mm (v 1) (v 3) (v 5) ∧ 0 ≤ Mm (v 0) (v 3) (v 6) ∧ 0 ≤ Mm (v 1) (v 2) (v 6) ∧ 0 ≤ Omv v}

theorem isOpen_Reg : IsOpen Reg := by
  simp only [Reg, Omv, Omh, Mm, Set.setOf_and]
  repeat' apply IsOpen.inter
  all_goals apply isOpen_lt <;> fun_prop

theorem isClosed_CReg : IsClosed CReg := by
  simp only [CReg, Omv, Omh, Mm, Set.setOf_and]
  repeat' apply IsClosed.inter
  all_goals apply isClosed_le <;> fun_prop

theorem closure_Reg_subset : closure Reg ⊆ CReg := by
  refine closure_minimal ?_ isClosed_CReg
  rintro v ⟨a, b, c, d, e, f, g, h, i, j, k⟩
  exact ⟨a.le, b.le, c.le, d.le, e.le, f.le, g.le, h.le, i.le, j.le, k.le⟩

theorem Mm_eq (x y c : ℝ) : Mm x y c = (1 - x^2) * (1 - y^2) - (c + x*y)^2 := by
  simp only [Mm]; ring

theorem Mm_symm (x y c : ℝ) : Mm x y c = Mm y x c := by simp only [Mm]; ring

/-- At a unit `h0` the closed conditions force `Omh = 0`. -/
theorem h_lt_one (h0 h1 h2 h3 c1 c2 c3 : ℝ) (h : h0^2 ≤ 1) (m1 : 0 ≤ Mm h0 h1 c1)
    (m2 : 0 ≤ Mm h0 h2 c2) (m3 : 0 ≤ Mm h0 h3 c3) (hO : 0 < Omh h0 h1 h2 h3 c1 c2 c3) :
    h0^2 < 1 := by
  rcases h.lt_or_eq with h | h
  · exact h
  exfalso
  rw [Mm_eq, h] at m1 m2 m3
  have e1 : c1 = -(h0*h1) := by nlinarith [sq_nonneg (c1 + h0*h1)]
  have e2 : c2 = -(h0*h2) := by nlinarith [sq_nonneg (c2 + h0*h2)]
  have e3 : c3 = -(h0*h3) := by nlinarith [sq_nonneg (c3 + h0*h3)]
  have : Omh h0 h1 h2 h3 c1 c2 c3 = 0 := by
    rw [e1, e2, e3]; simp only [Omh]
    linear_combination (h1^2 + h2^2 + h3^2 - 1 - 2*h0*h1*h2*h3) * h
  linarith

/-- Condensation identity for two minors that share the label `0`. -/
theorem dodgson (h0 h1 h2 h3 c1 c2 c3 : ℝ) : Mm h0 h1 c1 * Mm h0 h2 c2
    = (c1*c2*h0 + c2*h1 + c1*h2 + h0*h1*h2 - h3*h0^2 + h3)^2
      + (1 - h0^2) * ((c3 - c1*c2 + h0*h3 + h1*h2)^2 + Omh h0 h1 h2 h3 c1 c2 c3) := by
  simp only [Mm, Omh]; ring

theorem prod_pos (h0 h1 h2 h3 c1 c2 c3 : ℝ) (h : h0^2 < 1)
    (hO : 0 < Omh h0 h1 h2 h3 c1 c2 c3) : 0 < Mm h0 h1 c1 * Mm h0 h2 c2 := by
  rw [dodgson h0 h1 h2 h3 c1 c2 c3]
  have : 0 < 1 - h0^2 := by linarith
  positivity

theorem both_pos {a b : ℝ} (h : 0 < a * b) (ha : 0 ≤ a) : 0 < a ∧ 0 < b := by
  rcases ha.lt_or_eq with h1 | h1
  · exact ⟨h1, (pos_iff_pos_of_mul_pos h).1 h1⟩
  · rw [← h1, zero_mul] at h; exact absurd h (lt_irrefl _)

theorem Omh_perm1 (h0 h1 h2 h3 c1 c2 c3 : ℝ) :
    Omh h1 h0 h3 h2 c1 c2 c3 = Omh h0 h1 h2 h3 c1 c2 c3 := by simp only [Omh]; ring
theorem Omh_perm2 (h0 h1 h2 h3 c1 c2 c3 : ℝ) :
    Omh h2 h3 h0 h1 c1 c2 c3 = Omh h0 h1 h2 h3 c1 c2 c3 := by simp only [Omh]; ring
theorem Omh_perm3 (h0 h1 h2 h3 c1 c2 c3 : ℝ) :
    Omh h3 h2 h1 h0 c1 c2 c3 = Omh h0 h1 h2 h3 c1 c2 c3 := by simp only [Omh]; ring
theorem Omh_swap12 (h0 h1 h2 h3 c1 c2 c3 : ℝ) :
    Omh h0 h2 h1 h3 c2 c1 c3 = Omh h0 h1 h2 h3 c1 c2 c3 := by simp only [Omh]; ring
theorem Omh_swap23 (h0 h1 h2 h3 c1 c2 c3 : ℝ) :
    Omh h0 h1 h3 h2 c1 c3 c2 = Omh h0 h1 h2 h3 c1 c2 c3 := by simp only [Omh]; ring

/-- One chain of leading minors at the terminal `0` gives the whole region. -/
theorem reg_of_chain (v : Fin 7 → ℝ) (h : v 0^2 < 1) (m : 0 < Mm (v 0) (v 3) (v 6))
    (hO : 0 < Omv v) : v ∈ Reg := by
  unfold Omv at hO
  have p1 : 0 < Mm (v 0) (v 3) (v 6) * Mm (v 0) (v 1) (v 4) := by
    have := prod_pos (v 0) (v 3) (v 1) (v 2) (v 6) (v 4) (v 5) h (by
      rw [show Omh (v 0) (v 3) (v 1) (v 2) (v 6) (v 4) (v 5)
        = Omh (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) by simp only [Omh]; ring]; exact hO)
    exact this
  have p2 : 0 < Mm (v 0) (v 3) (v 6) * Mm (v 0) (v 2) (v 5) := by
    have := prod_pos (v 0) (v 3) (v 2) (v 1) (v 6) (v 5) (v 4) h (by
      rw [show Omh (v 0) (v 3) (v 2) (v 1) (v 6) (v 5) (v 4)
        = Omh (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) by simp only [Omh]; ring]; exact hO)
    exact this
  have m1 := (both_pos p1 m.le).2
  have m2 := (both_pos p2 m.le).2
  have g : 0 < 1 - v 0^2 := by linarith
  have aux : ∀ y c : ℝ, 0 < Mm (v 0) y c → y^2 < 1 := by
    intro y c hh
    rw [Mm_eq] at hh
    have h3 : 0 < (1 - v 0^2) * (1 - y^2) := by nlinarith [sq_nonneg (c + v 0 * y)]
    have := (pos_iff_pos_of_mul_pos h3).1 g
    linarith
  have k1 := aux _ _ m1
  have k2 := aux _ _ m2
  have k3 := aux _ _ m
  have q12 : 0 < Mm (v 1) (v 0) (v 4) * Mm (v 1) (v 2) (v 6) :=
    prod_pos (v 1) (v 0) (v 2) (v 3) (v 4) (v 6) (v 5) k1 (by
      rw [show Omh (v 1) (v 0) (v 2) (v 3) (v 4) (v 6) (v 5)
        = Omh (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) by simp only [Omh]; ring]; exact hO)
  have q13 : 0 < Mm (v 1) (v 0) (v 4) * Mm (v 1) (v 3) (v 5) :=
    prod_pos (v 1) (v 0) (v 3) (v 2) (v 4) (v 5) (v 6) k1 (by
      rw [show Omh (v 1) (v 0) (v 3) (v 2) (v 4) (v 5) (v 6)
        = Omh (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) by simp only [Omh]; ring]; exact hO)
  have q23 : 0 < Mm (v 2) (v 0) (v 5) * Mm (v 2) (v 3) (v 4) :=
    prod_pos (v 2) (v 0) (v 3) (v 1) (v 5) (v 4) (v 6) k2 (by
      rw [show Omh (v 2) (v 0) (v 3) (v 1) (v 5) (v 4) (v 6)
        = Omh (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) by simp only [Omh]; ring]; exact hO)
  rw [Mm_symm (v 1) (v 0)] at q12 q13
  rw [Mm_symm (v 2) (v 0)] at q23
  exact ⟨h, k1, k2, k3, m1, (both_pos q23 m2.le).2, m2, (both_pos q13 m1.le).2, m,
    (both_pos q12 m1.le).2, hO⟩

theorem reg_of_CReg (v : Fin 7 → ℝ) (hv : v ∈ CReg) (hO : 0 < Omv v) : v ∈ Reg := by
  obtain ⟨a0, a1, a2, a3, m01, m23, m02, m13, m03, m12, -⟩ := hv
  have h0 := h_lt_one (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) a0 m01 m02 m03 hO
  have p1 : 0 < Mm (v 0) (v 3) (v 6) * Mm (v 0) (v 1) (v 4) :=
    prod_pos (v 0) (v 3) (v 1) (v 2) (v 6) (v 4) (v 5) h0 (by
      rw [show Omh (v 0) (v 3) (v 1) (v 2) (v 6) (v 4) (v 5)
        = Omv v by simp only [Omh, Omv]; ring]; exact hO)
  exact reg_of_chain v h0 (both_pos p1 m03).1 hO

/-- Along a preconnected set on which `Omh > 0` the region is never left. -/
theorem reg_connected {s : Set (Fin 7 → ℝ)} (hs : IsPreconnected s) (hO : ∀ v ∈ s, 0 < Omv v)
    {a b : Fin 7 → ℝ} (ha : a ∈ s) (hb : b ∈ s) (hR : a ∈ Reg) : b ∈ Reg := by
  refine hs.subset_of_closure_inter_subset isOpen_Reg ⟨a, ha, hR⟩ ?_ hb
  rintro v ⟨h1, h2⟩
  exact reg_of_CReg v (closure_Reg_subset h1) (hO v h2)

end KGW.PS
