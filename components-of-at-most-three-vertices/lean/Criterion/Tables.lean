import Criterion.Region
import Criterion.EdgeAffine

/-! # Tables: added terminal edges, marginals, and `Phi` as a polynomial without division -/

namespace KGW.PS

theorem Zt_eq (T : Table ℝ) : Zt T = T 0 + T 1 + T 2 + T 3 + T 4 + T 5 + T 6 + T 7 + T 8 + T 9
    + T 10 + T 11 + T 12 + T 13 + T 14 := by
  simp [Zt, Fin.sum_univ_succ]; ring

/-- The table with the terminal edge `(0, 1)` of weight `w` added. -/
def ed0 (w : ℝ) (T : Table ℝ) : Table ℝ :=
  ![T 0 + w*(T 5 + T 6 + T 8 + T 9), T 1 + w*(T 7 + T 10), T 2 + w*(T 11 + T 12), T 3 + w*(T 13),
    T 4 + w*(T 14), T 5, T 6, T 7,
    T 8, T 9, T 10, T 11,
    T 12, T 13, T 14]

theorem tmul_ed0 (w : ℝ) (T : Table ℝ) : tmul T (edgeUnit 0 w) = ed0 w T := by
  funext k; fin_cases k <;> simp [tmul, mulList, at15, edgeUnit, edgeIdx, ed0] <;> ring

/-- The table with the terminal edge `(0, 2)` of weight `w` added. -/
def ed1 (w : ℝ) (T : Table ℝ) : Table ℝ :=
  ![T 0 + w*(T 2 + T 3 + T 8 + T 9), T 1 + w*(T 4 + T 10), T 2, T 3,
    T 4, T 5 + w*(T 11 + T 13), T 6 + w*(T 12), T 7 + w*(T 14),
    T 8, T 9, T 10, T 11,
    T 12, T 13, T 14]

theorem tmul_ed1 (w : ℝ) (T : Table ℝ) : tmul T (edgeUnit 1 w) = ed1 w T := by
  funext k; fin_cases k <;> simp [tmul, mulList, at15, edgeUnit, edgeIdx, ed1] <;> ring

/-- The table with the terminal edge `(0, 3)` of weight `w` added. -/
def ed2 (w : ℝ) (T : Table ℝ) : Table ℝ :=
  ![T 0 + w*(T 1 + T 3 + T 6 + T 9), T 1, T 2 + w*(T 4 + T 12), T 3,
    T 4, T 5 + w*(T 7 + T 13), T 6, T 7,
    T 8 + w*(T 10), T 9, T 10, T 11 + w*(T 14),
    T 12, T 13, T 14]

theorem tmul_ed2 (w : ℝ) (T : Table ℝ) : tmul T (edgeUnit 2 w) = ed2 w T := by
  funext k; fin_cases k <;> simp [tmul, mulList, at15, edgeUnit, edgeIdx, ed2] <;> ring

/-- The table with the terminal edge `(1, 2)` of weight `w` added. -/
def ed3 (w : ℝ) (T : Table ℝ) : Table ℝ :=
  ![T 0 + w*(T 2 + T 3 + T 5 + T 6), T 1 + w*(T 4 + T 7), T 2, T 3,
    T 4, T 5, T 6, T 7,
    T 8 + w*(T 11), T 9 + w*(T 12 + T 13), T 10 + w*(T 14), T 11,
    T 12, T 13, T 14]

theorem tmul_ed3 (w : ℝ) (T : Table ℝ) : tmul T (edgeUnit 3 w) = ed3 w T := by
  funext k; fin_cases k <;> simp [tmul, mulList, at15, edgeUnit, edgeIdx, ed3] <;> ring

/-- The table with the terminal edge `(1, 3)` of weight `w` added. -/
def ed4 (w : ℝ) (T : Table ℝ) : Table ℝ :=
  ![T 0 + w*(T 1 + T 3 + T 5 + T 8), T 1, T 2 + w*(T 4 + T 11), T 3,
    T 4, T 5, T 6 + w*(T 7), T 7,
    T 8, T 9 + w*(T 10 + T 13), T 10, T 11,
    T 12 + w*(T 14), T 13, T 14]

theorem tmul_ed4 (w : ℝ) (T : Table ℝ) : tmul T (edgeUnit 4 w) = ed4 w T := by
  funext k; fin_cases k <;> simp [tmul, mulList, at15, edgeUnit, edgeIdx, ed4] <;> ring

/-- The table with the terminal edge `(2, 3)` of weight `w` added. -/
def ed5 (w : ℝ) (T : Table ℝ) : Table ℝ :=
  ![T 0 + w*(T 1 + T 2 + T 6 + T 8), T 1, T 2, T 3 + w*(T 4),
    T 4, T 5 + w*(T 7 + T 11), T 6, T 7,
    T 8, T 9 + w*(T 10 + T 12), T 10, T 11,
    T 12, T 13 + w*(T 14), T 14]

theorem tmul_ed5 (w : ℝ) (T : Table ℝ) : tmul T (edgeUnit 5 w) = ed5 w T := by
  funext k; fin_cases k <;> simp [tmul, mulList, at15, edgeUnit, edgeIdx, ed5] <;> ring

/-- All six terminal edges added, in the order `01, 02, 03, 12, 13, 23`. -/
def edAll (w0 w1 w2 w3 w4 w5 : ℝ) (T : Table ℝ) : Table ℝ :=
  ed5 w5 (ed4 w4 (ed3 w3 (ed2 w2 (ed1 w1 (ed0 w0 T)))))

/-- `l_k = W + 2 F_k - (F_1 + F_2 + F_3)`. -/
def L1 (T : Table ℝ) : ℝ := Wt T + 2 * F1 T - (F1 T + F2 T + F3 T)
def L2 (T : Table ℝ) : ℝ := Wt T + 2 * F2 T - (F1 T + F2 T + F3 T)
def L3 (T : Table ℝ) : ℝ := Wt T + 2 * F3 T - (F1 T + F2 T + F3 T)

/-- `Phi` of a table as a polynomial. -/
noncomputable def Ph (T : Table ℝ) : ℝ :=
  PhiP (Zt T) (P01 T) (P02 T) (P03 T) (P12 T) (P13 T) (P23 T) (H0 T) (H1 T) (H2 T) (H3 T)
    (L1 T) (L2 T) (L3 T)

theorem phi_eq_Ph (T : Table ℝ) (hZ : Zt T ≠ 0) : phi T = Ph T := by
  rw [phi, omega, omegaCore_eq_PhiP, mul_comm, mul_div_assoc, div_self hZ, mul_one]; rfl

/-- The coefficient of the weight of the edge `(0, 1)` in `Phi`. -/
noncomputable def cE0 (T : Table ℝ) : ℝ :=
  CE (Zt T) (P23 T) (P02 T) (P12 T) (P03 T) (P13 T) (P01 T) (H2 T) (H3 T) (H0 T) (H1 T) (L1 T) (L2 T) (L3 T)

theorem Ph_perm0 (T : Table ℝ) : Ph T = PhiP (Zt T) (P23 T) (P02 T) (P12 T) (P03 T) (P13 T) (P01 T) (H2 T) (H3 T) (H0 T) (H1 T) (L1 T) (L2 T) (L3 T) := by
  simp only [Ph, PhiP] <;> ring

theorem Ph_ed0 (w : ℝ) (T : Table ℝ) : Ph (ed0 w T) = Ph T + w * cE0 T := by
  rw [Ph_perm0 (ed0 w T), Ph_perm0 T, cE0, ← PhiP_edge]
  congr 1 <;>
    simp [ed0, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3] <;> ring

/-- The coefficient of the weight of the edge `(0, 2)` in `Phi`. -/
noncomputable def cE1 (T : Table ℝ) : ℝ :=
  CE (Zt T) (P13 T) (P01 T) (P12 T) (P03 T) (P23 T) (P02 T) (H1 T) (H3 T) (H0 T) (H2 T) (L2 T) (L1 T) (L3 T)

theorem Ph_perm1 (T : Table ℝ) : Ph T = PhiP (Zt T) (P13 T) (P01 T) (P12 T) (P03 T) (P23 T) (P02 T) (H1 T) (H3 T) (H0 T) (H2 T) (L2 T) (L1 T) (L3 T) := by
  simp only [Ph, PhiP] <;> ring

theorem Ph_ed1 (w : ℝ) (T : Table ℝ) : Ph (ed1 w T) = Ph T + w * cE1 T := by
  rw [Ph_perm1 (ed1 w T), Ph_perm1 T, cE1, ← PhiP_edge]
  congr 1 <;>
    simp [ed1, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3] <;> ring

/-- The coefficient of the weight of the edge `(0, 3)` in `Phi`. -/
noncomputable def cE2 (T : Table ℝ) : ℝ :=
  CE (Zt T) (P12 T) (P01 T) (P13 T) (P02 T) (P23 T) (P03 T) (H1 T) (H2 T) (H0 T) (H3 T) (L3 T) (L1 T) (L2 T)

theorem Ph_perm2 (T : Table ℝ) : Ph T = PhiP (Zt T) (P12 T) (P01 T) (P13 T) (P02 T) (P23 T) (P03 T) (H1 T) (H2 T) (H0 T) (H3 T) (L3 T) (L1 T) (L2 T) := by
  simp only [Ph, PhiP] <;> ring

theorem Ph_ed2 (w : ℝ) (T : Table ℝ) : Ph (ed2 w T) = Ph T + w * cE2 T := by
  rw [Ph_perm2 (ed2 w T), Ph_perm2 T, cE2, ← PhiP_edge]
  congr 1 <;>
    simp [ed2, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3] <;> ring

/-- The coefficient of the weight of the edge `(1, 2)` in `Phi`. -/
noncomputable def cE3 (T : Table ℝ) : ℝ :=
  CE (Zt T) (P03 T) (P01 T) (P02 T) (P13 T) (P23 T) (P12 T) (H0 T) (H3 T) (H1 T) (H2 T) (L3 T) (L1 T) (L2 T)

theorem Ph_perm3 (T : Table ℝ) : Ph T = PhiP (Zt T) (P03 T) (P01 T) (P02 T) (P13 T) (P23 T) (P12 T) (H0 T) (H3 T) (H1 T) (H2 T) (L3 T) (L1 T) (L2 T) := by
  simp only [Ph, PhiP] <;> ring

theorem Ph_ed3 (w : ℝ) (T : Table ℝ) : Ph (ed3 w T) = Ph T + w * cE3 T := by
  rw [Ph_perm3 (ed3 w T), Ph_perm3 T, cE3, ← PhiP_edge]
  congr 1 <;>
    simp [ed3, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3] <;> ring

/-- The coefficient of the weight of the edge `(1, 3)` in `Phi`. -/
noncomputable def cE4 (T : Table ℝ) : ℝ :=
  CE (Zt T) (P02 T) (P01 T) (P03 T) (P12 T) (P23 T) (P13 T) (H0 T) (H2 T) (H1 T) (H3 T) (L2 T) (L1 T) (L3 T)

theorem Ph_perm4 (T : Table ℝ) : Ph T = PhiP (Zt T) (P02 T) (P01 T) (P03 T) (P12 T) (P23 T) (P13 T) (H0 T) (H2 T) (H1 T) (H3 T) (L2 T) (L1 T) (L3 T) := by
  simp only [Ph, PhiP] <;> ring

theorem Ph_ed4 (w : ℝ) (T : Table ℝ) : Ph (ed4 w T) = Ph T + w * cE4 T := by
  rw [Ph_perm4 (ed4 w T), Ph_perm4 T, cE4, ← PhiP_edge]
  congr 1 <;>
    simp [ed4, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3] <;> ring

/-- The coefficient of the weight of the edge `(2, 3)` in `Phi`. -/
noncomputable def cE5 (T : Table ℝ) : ℝ :=
  CE (Zt T) (P01 T) (P02 T) (P03 T) (P12 T) (P13 T) (P23 T) (H0 T) (H1 T) (H2 T) (H3 T) (L1 T) (L2 T) (L3 T)

theorem Ph_perm5 (T : Table ℝ) : Ph T = PhiP (Zt T) (P01 T) (P02 T) (P03 T) (P12 T) (P13 T) (P23 T) (H0 T) (H1 T) (H2 T) (H3 T) (L1 T) (L2 T) (L3 T) := by
  simp only [Ph, PhiP] <;> ring

theorem Ph_ed5 (w : ℝ) (T : Table ℝ) : Ph (ed5 w T) = Ph T + w * cE5 T := by
  rw [Ph_perm5 (ed5 w T), Ph_perm5 T, cE5, ← PhiP_edge]
  congr 1 <;>
    simp [ed5, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3] <;> ring

end KGW.PS
