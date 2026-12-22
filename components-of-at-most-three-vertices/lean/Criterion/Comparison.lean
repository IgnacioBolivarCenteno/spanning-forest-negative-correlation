import Criterion.EdgeStep

/-! # Positivity of the pair marginals after any added terminal edges, and a table for comparison -/

namespace KGW.PS

/-- Every pair marginal is positive and smaller than the total. -/
def Bd (T : Table ℝ) : Prop := Pos T ∧ P01 T < Zt T ∧ P02 T < Zt T ∧ P03 T < Zt T ∧ P12 T < Zt T ∧
  P13 T < Zt T ∧ P23 T < Zt T

def Adm (T : Table ℝ) : Prop := ∀ w0 w1 w2 w3 w4 w5 : ℝ, 0 ≤ w0 → 0 ≤ w1 → 0 ≤ w2 → 0 ≤ w3 →
  0 ≤ w4 → 0 ≤ w5 → Bd (edAll w0 w1 w2 w3 w4 w5 T)

theorem ed0_mono {w : ℝ} (hw : 0 ≤ w) {S T : Table ℝ} (h : ∀ i, S i ≤ T i) (i : Fin 15) :
    ed0 w S i ≤ ed0 w T i := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9
  have h10 := h 10; have h11 := h 11; have h12 := h 12; have h13 := h 13; have h14 := h 14
  fin_cases i <;> simp only [ed0] <;>
    first
    | exact h _
    | exact add_le_add (h _) (mul_le_mul_of_nonneg_left (by linarith) hw)

theorem ed1_mono {w : ℝ} (hw : 0 ≤ w) {S T : Table ℝ} (h : ∀ i, S i ≤ T i) (i : Fin 15) :
    ed1 w S i ≤ ed1 w T i := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9
  have h10 := h 10; have h11 := h 11; have h12 := h 12; have h13 := h 13; have h14 := h 14
  fin_cases i <;> simp only [ed1] <;>
    first
    | exact h _
    | exact add_le_add (h _) (mul_le_mul_of_nonneg_left (by linarith) hw)

theorem ed2_mono {w : ℝ} (hw : 0 ≤ w) {S T : Table ℝ} (h : ∀ i, S i ≤ T i) (i : Fin 15) :
    ed2 w S i ≤ ed2 w T i := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9
  have h10 := h 10; have h11 := h 11; have h12 := h 12; have h13 := h 13; have h14 := h 14
  fin_cases i <;> simp only [ed2] <;>
    first
    | exact h _
    | exact add_le_add (h _) (mul_le_mul_of_nonneg_left (by linarith) hw)

theorem ed3_mono {w : ℝ} (hw : 0 ≤ w) {S T : Table ℝ} (h : ∀ i, S i ≤ T i) (i : Fin 15) :
    ed3 w S i ≤ ed3 w T i := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9
  have h10 := h 10; have h11 := h 11; have h12 := h 12; have h13 := h 13; have h14 := h 14
  fin_cases i <;> simp only [ed3] <;>
    first
    | exact h _
    | exact add_le_add (h _) (mul_le_mul_of_nonneg_left (by linarith) hw)

theorem ed4_mono {w : ℝ} (hw : 0 ≤ w) {S T : Table ℝ} (h : ∀ i, S i ≤ T i) (i : Fin 15) :
    ed4 w S i ≤ ed4 w T i := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9
  have h10 := h 10; have h11 := h 11; have h12 := h 12; have h13 := h 13; have h14 := h 14
  fin_cases i <;> simp only [ed4] <;>
    first
    | exact h _
    | exact add_le_add (h _) (mul_le_mul_of_nonneg_left (by linarith) hw)

theorem ed5_mono {w : ℝ} (hw : 0 ≤ w) {S T : Table ℝ} (h : ∀ i, S i ≤ T i) (i : Fin 15) :
    ed5 w S i ≤ ed5 w T i := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9
  have h10 := h 10; have h11 := h 11; have h12 := h 12; have h13 := h 13; have h14 := h 14
  fin_cases i <;> simp only [ed5] <;>
    first
    | exact h _
    | exact add_le_add (h _) (mul_le_mul_of_nonneg_left (by linarith) hw)

theorem edAll_mono {w0 w1 w2 w3 w4 w5 : ℝ} (g0 : 0 ≤ w0) (g1 : 0 ≤ w1) (g2 : 0 ≤ w2) (g3 : 0 ≤ w3) (g4 : 0 ≤ w4) (g5 : 0 ≤ w5)
    {S T : Table ℝ} (h : ∀ i, S i ≤ T i) (i : Fin 15) :
    edAll w0 w1 w2 w3 w4 w5 S i ≤ edAll w0 w1 w2 w3 w4 w5 T i :=
  ed5_mono g5 (ed4_mono g4 (ed3_mono g3 (ed2_mono g2 (ed1_mono g1 (ed0_mono g0 h))))) i

theorem Bd_mono {S T : Table ℝ} (h : ∀ i, S i ≤ T i) (hS : Bd S) : Bd T := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9
  have h10 := h 10; have h11 := h 11; have h12 := h 12; have h13 := h 13; have h14 := h 14
  obtain ⟨⟨a0, a1, a2, a3, a4, a5, a6⟩, b1, b2, b3, b4, b5, b6⟩ := hS
  simp only [Zt_eq, P01, P02, P03, P12, P13, P23] at *
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Zt_eq, P01, P02, P03, P12, P13, P23] <;> linarith

theorem Adm_mono {S T : Table ℝ} (h : ∀ i, S i ≤ T i) (hS : Adm S) : Adm T :=
  fun w0 w1 w2 w3 w4 w5 g0 g1 g2 g3 g4 g5 =>
    Bd_mono (edAll_mono g0 g1 g2 g3 g4 g5 h) (hS w0 w1 w2 w3 w4 w5 g0 g1 g2 g3 g4 g5)

/-- The comparison table: `15 e` on the discrete partition and the six single pairs, `-e` elsewhere. -/
noncomputable def Jt (e : ℝ) : Table ℝ :=
  ![-e, -e, -e, -e, 15*e, -e, -e, 15*e, -e, -e, 15*e, 15*e, 15*e, 15*e, 15*e]

set_option maxHeartbeats 4000000 in
theorem Adm_Jt {e : ℝ} (he : 0 < e) : Adm (Jt e) := by
  intro w0 w1 w2 w3 w4 w5 g0 g1 g2 g3 g4 g5
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [← sub_pos] <;>
    simp only [Zt_eq, P01, P02, P03, P12, P13, P23, edAll, ed0, ed1, ed2, ed3, ed4, ed5, Jt, Matrix.cons_val] <;>
    ring_nf <;> positivity

theorem suff_strict (T : Table ℝ) (hA : Adm T) (hR : inv7 T ∈ Reg) {w0 w1 w2 w3 w4 w5 : ℝ}
    (g0 : 0 ≤ w0) (g1 : 0 ≤ w1) (g2 : 0 ≤ w2) (g3 : 0 ≤ w3) (g4 : 0 ≤ w4) (g5 : 0 ≤ w5) :
    inv7 (edAll w0 w1 w2 w3 w4 w5 T) ∈ Reg := by
  have s0 : inv7 (ed0 w0 (T)) ∈ Reg := by
    refine step0 _ (fun w hw => ?_) ?_ hR w0 g0
    · have := (hA w 0 0 0 0 0 hw le_rfl le_rfl le_rfl le_rfl le_rfl).1
      simpa only [edAll, ed0_zero, ed1_zero, ed2_zero, ed3_zero, ed4_zero, ed5_zero] using this
    · have := (hA 0 0 0 0 0 0 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl).2
      simp only [edAll, ed0_zero, ed1_zero, ed2_zero, ed3_zero, ed4_zero, ed5_zero] at this
      exact this.1
  have s1 : inv7 (ed1 w1 (ed0 w0 (T))) ∈ Reg := by
    refine step1 _ (fun w hw => ?_) ?_ s0 w1 g1
    · have := (hA w0 w 0 0 0 0 g0 hw le_rfl le_rfl le_rfl le_rfl).1
      simpa only [edAll, ed0_zero, ed1_zero, ed2_zero, ed3_zero, ed4_zero, ed5_zero] using this
    · have := (hA w0 0 0 0 0 0 g0 le_rfl le_rfl le_rfl le_rfl le_rfl).2
      simp only [edAll, ed0_zero, ed1_zero, ed2_zero, ed3_zero, ed4_zero, ed5_zero] at this
      exact this.2.1
  have s2 : inv7 (ed2 w2 (ed1 w1 (ed0 w0 (T)))) ∈ Reg := by
    refine step2 _ (fun w hw => ?_) ?_ s1 w2 g2
    · have := (hA w0 w1 w 0 0 0 g0 g1 hw le_rfl le_rfl le_rfl).1
      simpa only [edAll, ed0_zero, ed1_zero, ed2_zero, ed3_zero, ed4_zero, ed5_zero] using this
    · have := (hA w0 w1 0 0 0 0 g0 g1 le_rfl le_rfl le_rfl le_rfl).2
      simp only [edAll, ed0_zero, ed1_zero, ed2_zero, ed3_zero, ed4_zero, ed5_zero] at this
      exact this.2.2.1
  have s3 : inv7 (ed3 w3 (ed2 w2 (ed1 w1 (ed0 w0 (T))))) ∈ Reg := by
    refine step3 _ (fun w hw => ?_) ?_ s2 w3 g3
    · have := (hA w0 w1 w2 w 0 0 g0 g1 g2 hw le_rfl le_rfl).1
      simpa only [edAll, ed0_zero, ed1_zero, ed2_zero, ed3_zero, ed4_zero, ed5_zero] using this
    · have := (hA w0 w1 w2 0 0 0 g0 g1 g2 le_rfl le_rfl le_rfl).2
      simp only [edAll, ed0_zero, ed1_zero, ed2_zero, ed3_zero, ed4_zero, ed5_zero] at this
      exact this.2.2.2.1
  have s4 : inv7 (ed4 w4 (ed3 w3 (ed2 w2 (ed1 w1 (ed0 w0 (T)))))) ∈ Reg := by
    refine step4 _ (fun w hw => ?_) ?_ s3 w4 g4
    · have := (hA w0 w1 w2 w3 w 0 g0 g1 g2 g3 hw le_rfl).1
      simpa only [edAll, ed0_zero, ed1_zero, ed2_zero, ed3_zero, ed4_zero, ed5_zero] using this
    · have := (hA w0 w1 w2 w3 0 0 g0 g1 g2 g3 le_rfl le_rfl).2
      simp only [edAll, ed0_zero, ed1_zero, ed2_zero, ed3_zero, ed4_zero, ed5_zero] at this
      exact this.2.2.2.2.1
  have s5 : inv7 (ed5 w5 (ed4 w4 (ed3 w3 (ed2 w2 (ed1 w1 (ed0 w0 (T))))))) ∈ Reg := by
    refine step5 _ (fun w hw => ?_) ?_ s4 w5 g5
    · have := (hA w0 w1 w2 w3 w4 w g0 g1 g2 g3 g4 hw).1
      simpa only [edAll, ed0_zero, ed1_zero, ed2_zero, ed3_zero, ed4_zero, ed5_zero] using this
    · have := (hA w0 w1 w2 w3 w4 0 g0 g1 g2 g3 g4 le_rfl).2
      simp only [edAll, ed0_zero, ed1_zero, ed2_zero, ed3_zero, ed4_zero, ed5_zero] at this
      exact this.2.2.2.2.2
  exact s5

end KGW.PS
