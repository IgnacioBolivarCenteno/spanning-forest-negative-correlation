import Criterion.Multiaffine

/-! # The 64 coefficients of a table are nonnegative iff `Phi ≥ 0` after any added terminal edges -/

namespace KGW.PS

set_option maxRecDepth 20000

open Filter Topology

/-! ### Vectors and tables -/

/-- The table stored in a vector. -/
def gv (v : Vector ℝ 15) : Table ℝ := fun k => v.get k

theorem gv_step0 (w : ℝ) (v : Vector ℝ 15) :
    gv (if w = 0 then v else Vector.ofFn (tmul (fun k => v.get k) (edgeUnit 0 w))) = ed0 w (gv v) := by
  split_ifs with h
  · rw [h, ed0_zero]
  · rw [← tmul_ed0]; funext k; simp [gv]; rfl

theorem Nn_ed0 {T : Table ℝ} (hT : Nn T) {w : ℝ} (hw : 0 ≤ w) :
    Nn (ed0 w T) ∧ ∀ i, T i ≤ ed0 w T i := by
  obtain ⟨h, h14⟩ := hT
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9
  have h10 := h 10; have h11 := h 11; have h12 := h 12; have h13 := h 13; have h14' := h 14
  refine ⟨⟨fun i => ?_, h14⟩, fun i => ?_⟩
  · fin_cases i <;> simp only [ed0] <;>
      first
      | exact h _
      | exact add_nonneg (h _) (mul_nonneg hw (by linarith))
  · fin_cases i <;> simp only [ed0] <;>
      first
      | exact le_rfl
      | exact le_add_of_nonneg_right (mul_nonneg hw (by linarith))

theorem ed0_add (u w : ℝ) (T : Table ℝ) : ed0 (u + w) T = ed0 u (ed0 w T) := by
  funext k; fin_cases k <;> simp only [ed0, Matrix.cons_val] <;> simp <;> ring

theorem gv_step1 (w : ℝ) (v : Vector ℝ 15) :
    gv (if w = 0 then v else Vector.ofFn (tmul (fun k => v.get k) (edgeUnit 1 w))) = ed1 w (gv v) := by
  split_ifs with h
  · rw [h, ed1_zero]
  · rw [← tmul_ed1]; funext k; simp [gv]; rfl

theorem Nn_ed1 {T : Table ℝ} (hT : Nn T) {w : ℝ} (hw : 0 ≤ w) :
    Nn (ed1 w T) ∧ ∀ i, T i ≤ ed1 w T i := by
  obtain ⟨h, h14⟩ := hT
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9
  have h10 := h 10; have h11 := h 11; have h12 := h 12; have h13 := h 13; have h14' := h 14
  refine ⟨⟨fun i => ?_, h14⟩, fun i => ?_⟩
  · fin_cases i <;> simp only [ed1] <;>
      first
      | exact h _
      | exact add_nonneg (h _) (mul_nonneg hw (by linarith))
  · fin_cases i <;> simp only [ed1] <;>
      first
      | exact le_rfl
      | exact le_add_of_nonneg_right (mul_nonneg hw (by linarith))

theorem ed1_add (u w : ℝ) (T : Table ℝ) : ed1 (u + w) T = ed1 u (ed1 w T) := by
  funext k; fin_cases k <;> simp only [ed1, Matrix.cons_val] <;> simp <;> ring

theorem gv_step2 (w : ℝ) (v : Vector ℝ 15) :
    gv (if w = 0 then v else Vector.ofFn (tmul (fun k => v.get k) (edgeUnit 2 w))) = ed2 w (gv v) := by
  split_ifs with h
  · rw [h, ed2_zero]
  · rw [← tmul_ed2]; funext k; simp [gv]; rfl

theorem Nn_ed2 {T : Table ℝ} (hT : Nn T) {w : ℝ} (hw : 0 ≤ w) :
    Nn (ed2 w T) ∧ ∀ i, T i ≤ ed2 w T i := by
  obtain ⟨h, h14⟩ := hT
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9
  have h10 := h 10; have h11 := h 11; have h12 := h 12; have h13 := h 13; have h14' := h 14
  refine ⟨⟨fun i => ?_, h14⟩, fun i => ?_⟩
  · fin_cases i <;> simp only [ed2] <;>
      first
      | exact h _
      | exact add_nonneg (h _) (mul_nonneg hw (by linarith))
  · fin_cases i <;> simp only [ed2] <;>
      first
      | exact le_rfl
      | exact le_add_of_nonneg_right (mul_nonneg hw (by linarith))

theorem ed2_add (u w : ℝ) (T : Table ℝ) : ed2 (u + w) T = ed2 u (ed2 w T) := by
  funext k; fin_cases k <;> simp only [ed2, Matrix.cons_val] <;> simp <;> ring

theorem gv_step3 (w : ℝ) (v : Vector ℝ 15) :
    gv (if w = 0 then v else Vector.ofFn (tmul (fun k => v.get k) (edgeUnit 3 w))) = ed3 w (gv v) := by
  split_ifs with h
  · rw [h, ed3_zero]
  · rw [← tmul_ed3]; funext k; simp [gv]; rfl

theorem Nn_ed3 {T : Table ℝ} (hT : Nn T) {w : ℝ} (hw : 0 ≤ w) :
    Nn (ed3 w T) ∧ ∀ i, T i ≤ ed3 w T i := by
  obtain ⟨h, h14⟩ := hT
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9
  have h10 := h 10; have h11 := h 11; have h12 := h 12; have h13 := h 13; have h14' := h 14
  refine ⟨⟨fun i => ?_, h14⟩, fun i => ?_⟩
  · fin_cases i <;> simp only [ed3] <;>
      first
      | exact h _
      | exact add_nonneg (h _) (mul_nonneg hw (by linarith))
  · fin_cases i <;> simp only [ed3] <;>
      first
      | exact le_rfl
      | exact le_add_of_nonneg_right (mul_nonneg hw (by linarith))

theorem ed3_add (u w : ℝ) (T : Table ℝ) : ed3 (u + w) T = ed3 u (ed3 w T) := by
  funext k; fin_cases k <;> simp only [ed3, Matrix.cons_val] <;> simp <;> ring

theorem gv_step4 (w : ℝ) (v : Vector ℝ 15) :
    gv (if w = 0 then v else Vector.ofFn (tmul (fun k => v.get k) (edgeUnit 4 w))) = ed4 w (gv v) := by
  split_ifs with h
  · rw [h, ed4_zero]
  · rw [← tmul_ed4]; funext k; simp [gv]; rfl

theorem Nn_ed4 {T : Table ℝ} (hT : Nn T) {w : ℝ} (hw : 0 ≤ w) :
    Nn (ed4 w T) ∧ ∀ i, T i ≤ ed4 w T i := by
  obtain ⟨h, h14⟩ := hT
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9
  have h10 := h 10; have h11 := h 11; have h12 := h 12; have h13 := h 13; have h14' := h 14
  refine ⟨⟨fun i => ?_, h14⟩, fun i => ?_⟩
  · fin_cases i <;> simp only [ed4] <;>
      first
      | exact h _
      | exact add_nonneg (h _) (mul_nonneg hw (by linarith))
  · fin_cases i <;> simp only [ed4] <;>
      first
      | exact le_rfl
      | exact le_add_of_nonneg_right (mul_nonneg hw (by linarith))

theorem ed4_add (u w : ℝ) (T : Table ℝ) : ed4 (u + w) T = ed4 u (ed4 w T) := by
  funext k; fin_cases k <;> simp only [ed4, Matrix.cons_val] <;> simp <;> ring

theorem gv_step5 (w : ℝ) (v : Vector ℝ 15) :
    gv (if w = 0 then v else Vector.ofFn (tmul (fun k => v.get k) (edgeUnit 5 w))) = ed5 w (gv v) := by
  split_ifs with h
  · rw [h, ed5_zero]
  · rw [← tmul_ed5]; funext k; simp [gv]; rfl

theorem Nn_ed5 {T : Table ℝ} (hT : Nn T) {w : ℝ} (hw : 0 ≤ w) :
    Nn (ed5 w T) ∧ ∀ i, T i ≤ ed5 w T i := by
  obtain ⟨h, h14⟩ := hT
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9
  have h10 := h 10; have h11 := h 11; have h12 := h 12; have h13 := h 13; have h14' := h 14
  refine ⟨⟨fun i => ?_, h14⟩, fun i => ?_⟩
  · fin_cases i <;> simp only [ed5] <;>
      first
      | exact h _
      | exact add_nonneg (h _) (mul_nonneg hw (by linarith))
  · fin_cases i <;> simp only [ed5] <;>
      first
      | exact le_rfl
      | exact le_add_of_nonneg_right (mul_nonneg hw (by linarith))

theorem ed5_add (u w : ℝ) (T : Table ℝ) : ed5 (u + w) T = ed5 u (ed5 w T) := by
  funext k; fin_cases k <;> simp only [ed5, Matrix.cons_val] <;> simp <;> ring

theorem addw_eq (T : Table ℝ) (ws : ℕ → ℝ) :
    addw T ws = edAll (ws 0) (ws 1) (ws 2) (ws 3) (ws 4) (ws 5) T := by
  have e0 : gv (Vector.ofFn T) = T := by funext k; simp [gv]
  have e1 : addw T ws = gv (addwV T ws) := rfl
  have e2 : List.range 6 = [0, 1, 2, 3, 4, 5] := by decide
  rw [e1, addwV, e2]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [gv_step5, gv_step4, gv_step3, gv_step2, gv_step1, gv_step0, e0]
  rfl

theorem Nn_edAll {T : Table ℝ} (hT : Nn T) {w0 w1 w2 w3 w4 w5 : ℝ} (g0 : 0 ≤ w0) (g1 : 0 ≤ w1) (g2 : 0 ≤ w2) (g3 : 0 ≤ w3) (g4 : 0 ≤ w4) (g5 : 0 ≤ w5) :
    Nn (edAll w0 w1 w2 w3 w4 w5 T) ∧ ∀ i, T i ≤ edAll w0 w1 w2 w3 w4 w5 T i := by
  have a0 := Nn_ed0 hT g0
  have a1 := Nn_ed1 a0.1 g1
  have a2 := Nn_ed2 a1.1 g2
  have a3 := Nn_ed3 a2.1 g3
  have a4 := Nn_ed4 a3.1 g4
  have a5 := Nn_ed5 a4.1 g5
  exact ⟨a5.1, fun i => (a0.2 i).trans ((a1.2 i).trans ((a2.2 i).trans ((a3.2 i).trans
    ((a4.2 i).trans (a5.2 i)))))⟩

theorem Pos_mono {S T : Table ℝ} (h : ∀ i, S i ≤ T i) (hS : Pos S) : Pos T := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9
  have h10 := h 10; have h11 := h 11; have h12 := h 12; have h13 := h 13; have h14 := h 14
  obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := hS
  simp only [Zt_eq, P01, P02, P03, P12, P13, P23] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Zt_eq, P01, P02, P03, P12, P13, P23] <;> linarith

theorem Pos_edAll {T : Table ℝ} (hT : Nn T) (hP : Pos T) {w0 w1 w2 w3 w4 w5 : ℝ} (g0 : 0 ≤ w0) (g1 : 0 ≤ w1) (g2 : 0 ≤ w2) (g3 : 0 ≤ w3) (g4 : 0 ≤ w4) (g5 : 0 ≤ w5) :
    Pos (edAll w0 w1 w2 w3 w4 w5 T) := Pos_mono (Nn_edAll hT g0 g1 g2 g3 g4 g5).2 hP

theorem Zt_pos {T : Table ℝ} (hT : Nn T) : 0 < Zt T := by
  obtain ⟨h, h14⟩ := hT
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9
  have h10 := h 10; have h11 := h 11; have h12 := h 12; have h13 := h 13
  rw [Zt_eq]; linarith

theorem maskW_nonneg (s b : ℕ) : (0:ℝ) ≤ maskW s b := by
  unfold maskW; split_ifs <;> norm_num

theorem coeff64_eq_cf (T : Table ℝ) (hT : Nn T) (m : ℕ) : coeff64 T m = cf (Fw T) m := by
  unfold coeff64 cf
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : phi (addw T (maskW s)) = Fw T (maskW s 0) (maskW s 1) (maskW s 2) (maskW s 3)
      (maskW s 4) (maskW s 5) := by
    rw [addw_eq, phi_eq_Ph _ (Zt_pos (Nn_edAll hT (maskW_nonneg s 0) (maskW_nonneg s 1)
      (maskW_nonneg s 2) (maskW_nonneg s 3) (maskW_nonneg s 4) (maskW_nonneg s 5)).1).ne']
    rfl
  rw [e]

/-- All 64 signs hold iff `Phi` is nonnegative after adding any nonnegative terminal edges. -/
theorem allSigns_iff (T : Table ℝ) (hT : Nn T) : AllSigns T ↔ NN (Fw T) := by
  rw [← cf_iff _ (MA_Fw T)]
  refine forall₂_congr fun m _ => ?_
  rw [coeff64_eq_cf T hT m]

theorem edAll_zero (T : Table ℝ) : edAll 0 0 0 0 0 0 T = T := by
  simp only [edAll, ed0_zero, ed1_zero, ed2_zero, ed3_zero, ed4_zero, ed5_zero]

theorem edAll_add (w0 w1 w2 w3 w4 w5 v0 v1 v2 v3 v4 v5 : ℝ) (T : Table ℝ) :
    edAll (w0 + v0) (w1 + v1) (w2 + v2) (w3 + v3) (w4 + v4) (w5 + v5) T = edAll w0 w1 w2 w3 w4 w5 (edAll v0 v1 v2 v3 v4 v5 T) := by
  simp only [edAll, ed0_add, ed1_add, ed2_add, ed3_add, ed4_add, ed5_add, comm01, comm02, comm03, comm04, comm05, comm12, comm13, comm14, comm15, comm23, comm24, comm25, comm34, comm35, comm45]

/-! ### Scaling -/

theorem q_scale (Z p c : ℝ) (hc : 0 < c) : q (c*Z) (c*p) = q Z p := by
  rw [q, q, mul_div_mul_left _ _ hc.ne']

theorem inv7_smul (T : Table ℝ) (h : Pos T) (c : ℝ) (hc : 0 < c) :
    Pos (fun i => c * T i) ∧ inv7 (fun i => c * T i) = inv7 T := by
  have mZt : Zt (fun i => c * T i) = c * Zt T := by simp only [Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3]; ring
  have mP01 : P01 (fun i => c * T i) = c * P01 T := by simp only [Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3]; ring
  have mP02 : P02 (fun i => c * T i) = c * P02 T := by simp only [Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3]; ring
  have mP03 : P03 (fun i => c * T i) = c * P03 T := by simp only [Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3]; ring
  have mP12 : P12 (fun i => c * T i) = c * P12 T := by simp only [Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3]; ring
  have mP13 : P13 (fun i => c * T i) = c * P13 T := by simp only [Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3]; ring
  have mP23 : P23 (fun i => c * T i) = c * P23 T := by simp only [Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3]; ring
  have mH0 : H0 (fun i => c * T i) = c * H0 T := by simp only [Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3]; ring
  have mH1 : H1 (fun i => c * T i) = c * H1 T := by simp only [Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3]; ring
  have mH2 : H2 (fun i => c * T i) = c * H2 T := by simp only [Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3]; ring
  have mH3 : H3 (fun i => c * T i) = c * H3 T := by simp only [Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3]; ring
  have mL1 : L1 (fun i => c * T i) = c * L1 T := by simp only [Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3]; ring
  have mL2 : L2 (fun i => c * T i) = c * L2 T := by simp only [Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3]; ring
  have mL3 : L3 (fun i => c * T i) = c * L3 T := by simp only [Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3]; ring
  obtain ⟨E0, E1, E2, E3, G1, G2, G3⟩ := base T h
  obtain ⟨hZ, k01, k02, k03, k12, k13, k23⟩ := h
  have hp : Pos (fun i => c * T i) := by
    unfold Pos; rw [mZt, mP01, mP02, mP03, mP12, mP13, mP23]
    exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity,
      by positivity⟩
  refine ⟨hp, inv7_unique _ hp _ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [mZt, mH0]
    simp only [mP01, mP02, mP03, mP12, mP13, mP23, q_scale _ _ _ hc, ll]
    linear_combination c * E0
  · rw [mZt, mH1]
    simp only [mP01, mP02, mP03, mP12, mP13, mP23, q_scale _ _ _ hc, ll]
    linear_combination c * E1
  · rw [mZt, mH2]
    simp only [mP01, mP02, mP03, mP12, mP13, mP23, q_scale _ _ _ hc, ll]
    linear_combination c * E2
  · rw [mZt, mH3]
    simp only [mP01, mP02, mP03, mP12, mP13, mP23, q_scale _ _ _ hc, ll]
    linear_combination c * E3
  · rw [mZt, mL1]
    simp only [mP01, mP02, mP03, mP12, mP13, mP23, q_scale _ _ _ hc, ll]
    linear_combination c * G1
  · rw [mZt, mL2]
    simp only [mP01, mP02, mP03, mP12, mP13, mP23, q_scale _ _ _ hc, ll]
    linear_combination c * G2
  · rw [mZt, mL3]
    simp only [mP01, mP02, mP03, mP12, mP13, mP23, q_scale _ _ _ hc, ll]
    linear_combination c * G3

theorem Ph_smul (c : ℝ) (T : Table ℝ) : Ph (fun i => c * T i) = c^5 * Ph T := by
  rw [Ph, Ph, ← PhiP_smul]
  congr 1 <;> simp only [Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3] <;> ring

theorem edAll_smul (c : ℝ) (w0 w1 w2 w3 w4 w5 : ℝ) (T : Table ℝ) :
    edAll w0 w1 w2 w3 w4 w5 (fun i => c * T i) = fun i => c * edAll w0 w1 w2 w3 w4 w5 T i := by
  have s0 : ∀ (w : ℝ) (T : Table ℝ), ed0 w (fun i => c * T i) = fun i => c * ed0 w T i := by
    intro w T; funext k; fin_cases k <;> simp only [ed0, Matrix.cons_val] <;> simp <;> ring
  have s1 : ∀ (w : ℝ) (T : Table ℝ), ed1 w (fun i => c * T i) = fun i => c * ed1 w T i := by
    intro w T; funext k; fin_cases k <;> simp only [ed1, Matrix.cons_val] <;> simp <;> ring
  have s2 : ∀ (w : ℝ) (T : Table ℝ), ed2 w (fun i => c * T i) = fun i => c * ed2 w T i := by
    intro w T; funext k; fin_cases k <;> simp only [ed2, Matrix.cons_val] <;> simp <;> ring
  have s3 : ∀ (w : ℝ) (T : Table ℝ), ed3 w (fun i => c * T i) = fun i => c * ed3 w T i := by
    intro w T; funext k; fin_cases k <;> simp only [ed3, Matrix.cons_val] <;> simp <;> ring
  have s4 : ∀ (w : ℝ) (T : Table ℝ), ed4 w (fun i => c * T i) = fun i => c * ed4 w T i := by
    intro w T; funext k; fin_cases k <;> simp only [ed4, Matrix.cons_val] <;> simp <;> ring
  have s5 : ∀ (w : ℝ) (T : Table ℝ), ed5 w (fun i => c * T i) = fun i => c * ed5 w T i := by
    intro w T; funext k; fin_cases k <;> simp only [ed5, Matrix.cons_val] <;> simp <;> ring
  simp only [edAll, s0, s1, s2, s3, s4, s5]

end KGW.PS
