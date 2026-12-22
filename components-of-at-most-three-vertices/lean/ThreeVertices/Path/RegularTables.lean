import ThreeVertices.Path.MatrixAlgebra
import ThreeVertices.CubeStatements

/-! # Regular tables at the pivot 0 (step 4 of `README.md`): the data of a table with edges added, and continuity -/

open KGW KGW.PS Finset Matrix Filter Topology

namespace Three.PathAux

set_option maxRecDepth 20000

/-- Regular at the pivot 0 (only the third diagonal entry of `cof U - r S rᵀ` is asked for). -/
def Rg (d : Dat) : Prop :=
  d.B.PosDef ∧ (d.gU 1).PosDef ∧ (d.gr * d.gS 1 * d.gr.transpose) 2 2 < cof (d.gU 1) 2 2

/-! ## The data of a table with edges added -/

def shA (d : Dat) (x : V3) : Dat := ⟨d.a, d.A + Matrix.diagonal x, d.B, d.D, d.Y⟩
def shB (d : Dat) (x : V3) : Dat := ⟨d.a, d.A, d.B + Matrix.diagonal x, d.D, d.Y⟩

theorem ad_entries (v : Fin 6 → ℝ) (T : Tab) (h1 : T 14 = 1) : ad v T 4 = T 4 + v 0 ∧ ad v T 7 = T 7 + v 1 ∧
    ad v T 11 = T 11 + v 2 ∧ ad v T 10 = T 10 + v 3 ∧ ad v T 12 = T 12 + v 4 ∧ ad v T 13 = T 13 + v 5 := by
  have a4 : ∀ (w : ℝ) (S : Tab), ed0 w S 4 = S 4 + w * S 14 ∧ ed1 w S 4 = S 4 ∧ ed2 w S 4 = S 4 ∧ ed3 w S 4 = S 4 ∧
      ed4 w S 4 = S 4 ∧ ed5 w S 4 = S 4 := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have a7 : ∀ (w : ℝ) (S : Tab), ed0 w S 7 = S 7 ∧ ed1 w S 7 = S 7 + w * S 14 ∧ ed2 w S 7 = S 7 ∧ ed3 w S 7 = S 7 ∧
      ed4 w S 7 = S 7 ∧ ed5 w S 7 = S 7 := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have a11 : ∀ (w : ℝ) (S : Tab), ed0 w S 11 = S 11 ∧ ed1 w S 11 = S 11 ∧ ed2 w S 11 = S 11 + w * S 14 ∧ ed3 w S 11 = S 11 ∧
      ed4 w S 11 = S 11 ∧ ed5 w S 11 = S 11 := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have a10 : ∀ (w : ℝ) (S : Tab), ed0 w S 10 = S 10 ∧ ed1 w S 10 = S 10 ∧ ed2 w S 10 = S 10 ∧ ed3 w S 10 = S 10 + w * S 14 ∧
      ed4 w S 10 = S 10 ∧ ed5 w S 10 = S 10 := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have a12 : ∀ (w : ℝ) (S : Tab), ed0 w S 12 = S 12 ∧ ed1 w S 12 = S 12 ∧ ed2 w S 12 = S 12 ∧ ed3 w S 12 = S 12 ∧
      ed4 w S 12 = S 12 + w * S 14 ∧ ed5 w S 12 = S 12 := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have a13 : ∀ (w : ℝ) (S : Tab), ed0 w S 13 = S 13 ∧ ed1 w S 13 = S 13 ∧ ed2 w S 13 = S 13 ∧ ed3 w S 13 = S 13 ∧
      ed4 w S 13 = S 13 ∧ ed5 w S 13 = S 13 + w * S 14 := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have a14 : ∀ (w : ℝ) (S : Tab), ed0 w S 14 = S 14 ∧ ed1 w S 14 = S 14 ∧ ed2 w S 14 = S 14 ∧ ed3 w S 14 = S 14 ∧
      ed4 w S 14 = S 14 ∧ ed5 w S 14 = S 14 := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [ad, edAll]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(a4 _ _).2.2.2.2.2, (a4 _ _).2.2.2.2.1, (a4 _ _).2.2.2.1, (a4 _ _).2.2.1, (a4 _ _).2.1, (a4 _ _).1, h1, mul_one]
  · rw [(a7 _ _).2.2.2.2.2, (a7 _ _).2.2.2.2.1, (a7 _ _).2.2.2.1, (a7 _ _).2.2.1, (a7 _ _).2.1, (a7 _ _).1, (a14 _ _).1, h1, mul_one]
  · rw [(a11 _ _).2.2.2.2.2, (a11 _ _).2.2.2.2.1, (a11 _ _).2.2.2.1, (a11 _ _).2.2.1, (a11 _ _).2.1, (a11 _ _).1,
      (a14 _ _).2.1, (a14 _ _).1, h1, mul_one]
  · rw [(a10 _ _).2.2.2.2.2, (a10 _ _).2.2.2.2.1, (a10 _ _).2.2.2.1, (a10 _ _).2.2.1, (a10 _ _).2.1, (a10 _ _).1,
      (a14 _ _).2.2.1, (a14 _ _).2.1, (a14 _ _).1, h1, mul_one]
  · rw [(a12 _ _).2.2.2.2.2, (a12 _ _).2.2.2.2.1, (a12 _ _).2.2.2.1, (a12 _ _).2.2.1, (a12 _ _).2.1, (a12 _ _).1,
      (a14 _ _).2.2.2.1, (a14 _ _).2.2.1, (a14 _ _).2.1, (a14 _ _).1, h1, mul_one]
  · rw [(a13 _ _).2.2.2.2.2, (a13 _ _).2.2.2.2.1, (a13 _ _).2.2.2.1, (a13 _ _).2.2.1, (a13 _ _).2.1, (a13 _ _).1,
      (a14 _ _).2.2.2.2.1, (a14 _ _).2.2.2.1, (a14 _ _).2.2.1, (a14 _ _).2.1, (a14 _ _).1, h1, mul_one]

attribute [local irreducible] ed0 ed1 ed2 ed3 ed4 ed5

theorem red_ad (v : Fin 6 → ℝ) (T : Tab) (h1 : T 14 = 1) : red (ad v T) = red T := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := ad_entries v T h1
  unfold red
  rw [e0, e1, e2, e3, e4, e5]
  unfold ad
  rw [← edAll_add]
  congr 1 <;> ring

theorem dat_ad (v : Fin 6 → ℝ) (T : Tab) (h1 : T 14 = 1) :
    dat (ad v T) = shA (shB (dat T) ![v 0, v 1, v 2]) ![v 5, v 4, v 3] := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := ad_entries v T h1
  unfold dat
  simp only [red_ad v T h1, e0, e1, e2, e3, e4, e5, shA, shB]
  generalize red T = R
  congr 1
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> ring

theorem datA_sym (T : Tab) (i j : Fin 3) : (dat T).A i j = (dat T).A j i := by
  unfold dat; generalize red T = R; fin_cases i <;> fin_cases j <;> rfl
theorem datB_sym (T : Tab) (i j : Fin 3) : (dat T).B i j = (dat T).B j i := by
  unfold dat; generalize red T = R; fin_cases i <;> fin_cases j <;> rfl

theorem gU_shA (d : Dat) (x j : V3) : (shA d x).gU j = d.gU j + Matrix.diagonal x := by
  show d.A + Matrix.diagonal x - d.gX * d.gS j * d.gX.transpose = d.A - d.gX * d.gS j * d.gX.transpose + Matrix.diagonal x
  abel
theorem gS_shA (d : Dat) (x j : V3) : (shA d x).gS j = d.gS j := rfl
theorem gr_shA (d : Dat) (x : V3) : (shA d x).gr = d.gr := rfl
theorem gPsi_shA (d : Dat) (x j : V3) :
    (shA d x).gPsi j = PsiF (d.gU j + Matrix.diagonal x) (d.gS j) d.gr (d.gh j) (d.gka j) := by
  rw [← gU_shA]; rfl
theorem B_shA (d : Dat) (x : V3) : (shA d x).B = d.B := rfl
theorem gPsi_def (d : Dat) (j : V3) : d.gPsi j = PsiF (d.gU j) (d.gS j) d.gr (d.gh j) (d.gka j) := rfl

/-! ## Symmetry and positivity -/

theorem tr_of_sym {M : M3} (h : ∀ i j, M i j = M j i) : M.transpose = M := by ext i j; exact h j i
theorem cof_tr (M : M3) : (cof M).transpose = cof M.transpose := by
  simp only [cof, Matrix.adjugate_transpose, Matrix.transpose_transpose]

theorem cof_pd {M : M3} (h : M.PosDef) : (cof M).PosDef := by
  have hs : M.transpose = M := tr_of_sym (sym_of_pd h.posSemidef)
  have e : cof M = M.det • M⁻¹ := by
    rw [cof, Matrix.adjugate_transpose, hs, Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ h.det_pos.ne', one_smul]
  rw [e]; exact h.inv.smul h.det_pos

theorem cof_dt (M : M3) : (cof M).det = M.det ^ 2 := by
  rw [cof, Matrix.det_transpose, Matrix.det_adjugate]; simp

theorem gDl_pd {d : Dat} (h : d.B.PosDef) (j : V3) : (d.gDl j).PosDef := by
  refine h.add_posSemidef ?_
  have := Matrix.posSemidef_vecMulVec_self_star (d.B *ᵥ j)
  simpa using this

theorem gS_pd {d : Dat} (h : d.B.PosDef) (j : V3) : (d.gS j).PosDef := cof_pd (gDl_pd h j)

theorem gU_sym {d : Dat} (hA : ∀ i j, d.A i j = d.A j i) (hB : ∀ i j, d.B i j = d.B j i) (v : V3) (i j : Fin 3) :
    d.gU v i j = d.gU v j i := by
  have h : (d.gU v).transpose = d.gU v := by
    have hD : (d.gDl v).transpose = d.gDl v := by
      rw [Dat.gDl, Matrix.transpose_add, tr_of_sym hB, Matrix.transpose_vecMulVec]
    have hS : (d.gS v).transpose = d.gS v := by rw [Dat.gS, cof_tr, hD]
    rw [Dat.gU, Matrix.transpose_sub, tr_of_sym hA, Matrix.transpose_mul, Matrix.transpose_mul, hS,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  exact congrFun (congrFun h j) i

theorem gU_le_A {d : Dat} (hB : d.B.PosDef) (v : V3) (i : Fin 3) : d.gU v i i ≤ d.A i i := by
  have h : (d.gX * d.gS v * d.gX.transpose).PosSemidef := by
    have := (gS_pd hB v).posSemidef.mul_mul_conjTranspose_same d.gX
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have := h.diag_nonneg (i := i)
  rw [Dat.gU, Matrix.sub_apply]; linarith

theorem Rg.psi_le {d : Dat} (h : Rg d) : d.gPsi 1 ≤ (d.gU 1).det := by
  rw [gPsi_def]
  exact psi_le_det h.2.1 (gS_pd h.1 1) (cof_dt _) h.2.2.le

theorem Rg.psi_le' {d : Dat} (h : Rg d) : d.gPsi 1 ≤ d.A 0 0 * d.A 1 1 * d.A 2 2 := by
  refine (h.psi_le).trans ((det_le_diag h.2.1).trans ?_)
  have h0 := (h.2.1.diag_pos (i := 0)).le
  have h1 := (h.2.1.diag_pos (i := 1)).le
  have h2 := (h.2.1.diag_pos (i := 2)).le
  have a0 := gU_le_A h.1 1 0
  have a1 := gU_le_A h.1 1 1
  have a2 := gU_le_A h.1 1 2
  exact mul_le_mul (mul_le_mul a0 a1 h1 (h0.trans a0)) a2 h2 (mul_nonneg (h0.trans a0) (h1.trans a1))

/-! ## Continuity -/

theorem red_cont : Continuous red := by
  have h : ∀ k : Fin 15, Continuous fun T : Tab => -T k := fun k => (continuous_apply k).neg
  unfold red edAll
  have c0 : Continuous fun T : Tab => ed0 (-T 4) T := continuous_ed0.comp ((h 4).prodMk continuous_id)
  have c1 : Continuous fun T : Tab => ed1 (-T 7) (ed0 (-T 4) T) := continuous_ed1.comp ((h 7).prodMk c0)
  have c2 : Continuous fun T : Tab => ed2 (-T 11) (ed1 (-T 7) (ed0 (-T 4) T)) := continuous_ed2.comp ((h 11).prodMk c1)
  have c3 : Continuous fun T : Tab => ed3 (-T 10) (ed2 (-T 11) (ed1 (-T 7) (ed0 (-T 4) T))) :=
    continuous_ed3.comp ((h 10).prodMk c2)
  have c4 : Continuous fun T : Tab => ed4 (-T 12) (ed3 (-T 10) (ed2 (-T 11) (ed1 (-T 7) (ed0 (-T 4) T)))) :=
    continuous_ed4.comp ((h 12).prodMk c3)
  exact continuous_ed5.comp ((h 13).prodMk c4)

theorem redk_cont (k : Fin 15) : Continuous fun T : Tab => red T k := (continuous_apply k).comp red_cont

theorem dat_cont : (Continuous fun T => (dat T).A) ∧ (Continuous fun T => (dat T).B) ∧ (Continuous fun T => (dat T).D) ∧
    (Continuous fun T => (dat T).Y) := by
  have r := redk_cont
  have t : ∀ k : Fin 15, Continuous fun T : Tab => T k := fun k => continuous_apply k
  have r0 := r 0; have r1 := r 1; have r2 := r 2; have r3 := r 3; have r5 := r 5; have r6 := r 6; have r8 := r 8; have r9 := r 9
  have t4 := t 4; have t7 := t 7; have t11 := t 11; have t10 := t 10; have t12 := t 12; have t13 := t 13
  clear r t
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [dat] <;> fun_prop
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [dat] <;> fun_prop
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [dat] <;> fun_prop
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [dat] <;> fun_prop

def uF (p : ℝ × M3 × M3 × M3 × M3) : M3 :=
  p.2.1 - (p.1 • (p.2.2.2.1 * p.2.2.1)) * cof (p.2.2.1 + Matrix.vecMulVec (p.2.2.1 *ᵥ 1) (p.2.2.1 *ᵥ 1))
    * (p.1 • (p.2.2.2.1 * p.2.2.1)).transpose
def mF (p : ℝ × M3 × M3 × M3 × M3) : M3 :=
  (p.1 • (cof p.2.2.2.1 + p.2.2.2.2 * p.2.2.1)) * cof (p.2.2.1 + Matrix.vecMulVec (p.2.2.1 *ᵥ 1) (p.2.2.1 *ᵥ 1))
    * (p.1 • (cof p.2.2.2.1 + p.2.2.2.2 * p.2.2.1)).transpose
theorem uF_cont : Continuous uF := by unfold uF cof; fun_prop
theorem mF_cont : Continuous mF := by unfold mF cof; fun_prop

theorem uF_eq (d : Dat) : d.gU 1 = uF ((d.B.det)⁻¹, d.A, d.B, d.D, d.Y) := rfl
theorem mF_eq (d : Dat) : d.gr * d.gS 1 * d.gr.transpose = mF ((d.B.det)⁻¹, d.A, d.B, d.D, d.Y) := rfl

attribute [local irreducible] dat uF mF

theorem arg_cont {T : Tab} (h : (dat T).B.det ≠ 0) :
    ContinuousAt (fun S => (((dat S).B.det)⁻¹, (dat S).A, (dat S).B, (dat S).D, (dat S).Y)) T := by
  obtain ⟨cA, cB, cD, cY⟩ := dat_cont
  exact (cB.matrix_det.continuousAt.inv₀ h).prodMk (cA.continuousAt.prodMk (cB.continuousAt.prodMk
    (cD.continuousAt.prodMk cY.continuousAt)))
theorem gU_cont {T : Tab} (h : (dat T).B.det ≠ 0) : ContinuousAt (fun S => (dat S).gU 1) T := by
  simp only [uF_eq]
  exact ContinuousAt.comp (g := uF) uF_cont.continuousAt (arg_cont h)
theorem gM_cont {T : Tab} (h : (dat T).B.det ≠ 0) :
    ContinuousAt (fun S => (dat S).gr * (dat S).gS 1 * (dat S).gr.transpose) T := by
  simp only [mF_eq]
  exact ContinuousAt.comp (g := mF) mF_cont.continuousAt (arg_cont h)

theorem elt_cont (i j : Fin 3) : Continuous fun M : M3 => M i j := continuous_id.matrix_elem i j
theorem m2_cont : Continuous fun M : M3 => M 0 0 * M 1 1 - M 0 1 ^ 2 := by
  have h0 := elt_cont 0 0; have h1 := elt_cont 1 1; have h2 := elt_cont 0 1
  fun_prop
theorem c22_cont : Continuous fun M : M3 => cof M 2 2 := by
  have h0 := elt_cont 0 0; have h1 := elt_cont 1 1; have h2 := elt_cont 0 1; have h3 := elt_cont 1 0
  simp only [cof22]; fun_prop
theorem det_cont : Continuous fun M : M3 => M.det := continuous_id.matrix_det

theorem pos_ev {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x : X} (hf : ContinuousAt f x) (h : 0 < f x) :
    ∀ᶠ y in 𝓝 x, 0 < f y := hf.eventually (lt_mem_nhds h)

theorem pd_open {X : Type*} [TopologicalSpace X] {f : X → M3} {x : X} (hf : ContinuousAt f x)
    (hs : ∀ y i j, f y i j = f y j i) (h : (f x).PosDef) : ∀ᶠ y in 𝓝 x, (f y).PosDef := by
  filter_upwards [pos_ev ((elt_cont 0 0).continuousAt.comp hf) (h.diag_pos (i := 0)),
    pos_ev (m2_cont.continuousAt.comp hf) (pd_minor h), pos_ev (det_cont.continuousAt.comp hf) h.det_pos] with y h1 h2 h3
  exact pd_of_minors (hs y) h1 h2 h3

end Three.PathAux
