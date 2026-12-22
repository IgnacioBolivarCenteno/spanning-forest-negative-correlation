import ThreeVertices.CubeStatements
import ThreeVertices.GluingStatements
import ThreeVertices.TableProduct
import ThreeVertices.Merge.KeyLemma
import ThreeVertices.Merge.MixedTerms
import ThreeVertices.Merge.MasterIdentity

/-! # The two-vector inequality for the sum of two data sets (step 9 of `README.md`) -/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Three.MergeAux

/-- The remaining terms of (MI), divided by `Th`, are `KK(N, Y)`. -/
theorem seven_one {rho : M3} (h : rho.transpose = rho) (hd : rho.det ≠ 0) (x₁ x₂ y₁ y₂ v₁ v₂ w j : V3) (nu : ℝ)
    (hc : crossProduct v₁ v₂ = nu • j) :
    KK rho (Matrix.vecMulVec x₁ v₂ - Matrix.vecMulVec x₂ v₁ + skw w)
      (Matrix.vecMulVec (cof rho *ᵥ y₁) v₂ - Matrix.vecMulVec (cof rho *ᵥ y₂) v₁) =
    MX 1 (S2of rho) x₁ x₂ v₁ v₂ + MX (cof rho) (S2of rho) y₁ y₂ v₁ v₂ + w ⬝ᵥ (S2of rho *ᵥ w)
      - 2 * nu * det3 x₁ x₂ (rho *ᵥ j) - 2 * nu * (rho.det * det3 y₁ y₂ j)
      - 2 * (w ⬝ᵥ (crossProduct (rho *ᵥ x₁ + cof rho *ᵥ y₁) v₂ - crossProduct (rho *ᵥ x₂ + cof rho *ᵥ y₂) v₁))
      + 2 * nu * (j ⬝ᵥ (crossProduct x₁ (cof rho *ᵥ y₂) - crossProduct x₂ (cof rho *ᵥ y₁))) := by
  have ht := tr_part x₁ x₂ v₁ v₂ w (cof rho *ᵥ y₁) (cof rho *ᵥ y₂)
  dsimp only at ht
  unfold KK
  rw [ht, I_part h, J_part h hd, hc]
  simp only [det3, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, map_add, LinearMap.add_apply, dotProduct_sub, dotProduct_add]
  ring

theorem wedge_S2 {rho : M3} (h : rho.transpose = rho) (J nu : ℝ) (v₁ v₂ : V3) (hc : crossProduct v₁ v₂ = nu • ![0, 0, J]) :
    (v₁ ⬝ᵥ (S2of rho *ᵥ v₁)) * (v₂ ⬝ᵥ (S2of rho *ᵥ v₂)) - (v₁ ⬝ᵥ (S2of rho *ᵥ v₂)) ^ 2 =
    nu^2 * ((rho *ᵥ ![0, 0, J]) ⬝ᵥ (rho *ᵥ ![0, 0, J]) + ![0, 0, J] ⬝ᵥ (cof rho *ᵥ ![0, 0, J])
      + ![0, 0, J] ⬝ᵥ ((rho * S2of rho) *ᵥ ![0, 0, J])) := by
  have hM : (S2of rho).transpose = S2of rho := by
    rw [S2of, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, h]
  rw [lagr hM, hc, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, cof_S2 h]; ring

theorem master_proof : master_st := by
  intro U₁ U₂ r₁ r₂ rho h₁ h₂ Th ga nu J e₁ e₂ e₃ x₁ x₂ x₃ y₁ y₂ y₃ v₁ v₂ w hU₁ hU₂ hr hd hJ j C S₂ Lam hv₁ hv₂ hc
    q t om p₁ p₂ phi x₃' y₃' mu N Y Z
  have h71 := seven_one hr hd x₁ x₂ y₁ y₂ v₁ v₂ w j nu hc
  have hSQ := SQ_eq hr hd x₁ x₂ y₁ y₂ (Th * nu + ga * (w ⬝ᵥ j)) J
  have hW := wedge_S2 hr J nu v₁ v₂ hc
  have hC : C.transpose = C := cof_symm hr
  have hp1 := phf_sub 1 r₁ h₁ 1 e₁ e₂ e₃ x₁ x₂ x₃ ((Th * nu) • (rho *ᵥ j))
  have hp2 := phf_sub C r₂ h₂ rho.det e₁ e₂ e₃ y₁ y₂ y₃ ((Th * nu) • j)
  have hq1 := qf_sub U₁ 1 Matrix.transpose_one e₃ x₃ ((Th * nu) • (rho *ᵥ j))
  have hq2 := qf_sub U₂ C hC e₃ y₃ ((Th * nu) • j)
  have hj1 : j ⬝ᵥ v₁ = 0 := by rw [dotProduct_comm]; exact hv₁
  have hj2 : j ⬝ᵥ v₂ = 0 := by rw [dotProduct_comm]; exact hv₂
  have hjw : j ⬝ᵥ w = w ⬝ᵥ j := dotProduct_comm _ _
  have hx3 : x₃ ⬝ᵥ (rho *ᵥ j) = (rho *ᵥ j) ⬝ᵥ x₃ := dotProduct_comm _ _
  have hy3 : y₃ ⬝ᵥ (C *ᵥ j) = (C *ᵥ j) ⬝ᵥ y₃ := dotProduct_comm _ _
  change (rho.det)⁻¹ * (Z * rho * Z.transpose).trace = _ at hSQ
  change KK rho N Y = _ at h71
  change phf 1 r₁ h₁ 1 (e₁, x₁) (e₂, x₂) (e₃, x₃') = _ at hp1
  change phf C r₂ h₂ rho.det (e₁, y₁) (e₂, y₂) (e₃, y₃') = _ at hp2
  change qf U₁ 1 (e₃, x₃') (e₃, x₃') = _ at hq1
  change qf U₂ C (e₃, y₃') (e₃, y₃') = _ at hq2
  simp only [q, phi, p₁, p₂]
  rw [h71, hSQ, hp1, hp2, hq1, hq2]
  clear h71 hSQ hp1 hp2 hq1 hq2
  simp only [wdg, qf, MX, det3, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, Matrix.one_mulVec, hj1, hj2, hjw, hx3, hy3]
  change _ - _ = nu^2 * ((rho *ᵥ j) ⬝ᵥ (rho *ᵥ j) + j ⬝ᵥ (C *ᵥ j) + j ⬝ᵥ ((rho * S₂) *ᵥ j)) at hW
  change (v₁ ⬝ᵥ (S₂ *ᵥ v₁)) * (v₂ ⬝ᵥ (S₂ *ᵥ v₂)) - (v₁ ⬝ᵥ (S₂ *ᵥ v₂)) ^ 2 = _ at hW
  linear_combination Th^2 * hW

theorem wdg_nonneg {U S r : M3} {h ka : ℝ} (hT : TV U S r h ka) (hS : S.PosDef) (g₁ g₂ : W6) : 0 ≤ wdg U S g₁ g₂ := by
  have h1 := hT g₁ g₂ (0, ![1, 0, 0])
  have h2 : 0 < qf U S (0, ![1, 0, 0]) (0, ![1, 0, 0]) := by
    have : (![1, 0, 0] : V3) ≠ 0 := fun h => by simpa using congrFun h 0
    simpa [qf] using qpos' hS this
  exact nonneg_of_mul_nonneg_left (le_trans (sq_nonneg _) h1) h2

theorem qf_nonneg {U S : M3} (hU : U.PosDef) (hS : S.PosDef) (g : W6) : 0 ≤ qf U S g g :=
  add_nonneg (qpos hU _) (qpos hS _)

theorem TV' {U S r : M3} {h ka : ℝ} (hT : TV U S r h ka) (hU : U.PosDef) (hS : S.PosDef) (g₁ g₂ g₃ : W6) :
    0 ≤ wdg U S g₁ g₂ + qf U S g₃ g₃ - 2 * phf S r h ka g₁ g₂ g₃ := by
  have h1 := hT g₁ g₂ g₃
  have h2 := wdg_nonneg hT hS g₁ g₂
  have h3 := qf_nonneg hU hS g₃
  have : (2 * phf S r h ka g₁ g₂ g₃)^2 ≤ (wdg U S g₁ g₂ + qf U S g₃ g₃)^2 := by
    nlinarith [sq_nonneg (wdg U S g₁ g₂ - qf U S g₃ g₃)]
  have := (abs_le.1 (abs_le_of_sq_le_sq this (by positivity))).2
  linarith

theorem one_pd : (1 : M3).PosDef := Matrix.PosDef.one

/-- `2 phi ≤ wedge + q` for the sum, in free parameters. -/
theorem merge_core (h_key : key_st) (h_s2 : s2_st) (h_mix : mix_st) (h_master : master_st)
    {U₁ U₂ r₁ r₂ rho : M3} {h₁ h₂ Th ga nu J : ℝ} (hU₁ : U₁.PosDef) (hU₂ : U₂.PosDef) (hr : rho.PosDef) (hTh : 0 < Th) (hJ : J ≠ 0)
    (hT₁ : TV U₁ 1 r₁ h₁ 1) (hT₂ : TV U₂ (cof rho) r₂ h₂ rho.det) (j : V3) (hj : j = ![0, 0, J])
    (e₁ e₂ e₃ x₁ x₂ x₃ y₁ y₂ y₃ v₁ v₂ w : V3) (hv₁ : v₁ ⬝ᵥ j = 0) (hv₂ : v₂ ⬝ᵥ j = 0) (hc : crossProduct v₁ v₂ = nu • j) :
    let q (e x y v e' x' y' v' : V3) : ℝ := qf U₁ 1 (e, x) (e', x') + qf U₂ (cof rho) (e, y) (e', y')
      + (Th * (v ⬝ᵥ (S2of rho *ᵥ v')) + ga ^ 2 * (j ⬝ᵥ ((rho * S2of rho) *ᵥ j)) * (j ⬝ᵥ v) * (j ⬝ᵥ v'))
    0 ≤ q e₁ x₁ y₁ v₁ e₁ x₁ y₁ v₁ * q e₂ x₂ y₂ v₂ e₂ x₂ y₂ v₂ - q e₁ x₁ y₁ v₁ e₂ x₂ y₂ v₂ ^ 2
      + q e₃ x₃ y₃ w e₃ x₃ y₃ w - 2 * (phf 1 r₁ h₁ 1 (e₁, x₁) (e₂, x₂) (e₃, x₃) + phf (cof rho) r₂ h₂ rho.det (e₁, y₁) (e₂, y₂) (e₃, y₃)
        + Th * nu * ((rho *ᵥ j) ⬝ᵥ x₃ + (cof rho *ᵥ j) ⬝ᵥ y₃)
        + Th * (w ⬝ᵥ (crossProduct (rho *ᵥ x₁ + cof rho *ᵥ y₁) v₂ - crossProduct (rho *ᵥ x₂ + cof rho *ᵥ y₂) v₁))
        + ga * (w ⬝ᵥ j) * (j ⬝ᵥ (crossProduct x₁ (cof rho *ᵥ y₂) - crossProduct x₂ (cof rho *ᵥ y₁)) - Th * (j ⬝ᵥ ((rho * S2of rho) *ᵥ j)) * nu)) := by
  subst hj
  intro q
  have hm := h_master U₁ U₂ r₁ r₂ rho h₁ h₂ Th ga nu J e₁ e₂ e₃ x₁ x₂ x₃ y₁ y₂ y₃ v₁ v₂ w (symT hU₁) (symT hU₂) (symT hr) hr.det_pos.ne' hJ
    hv₁ hv₂ hc
  dsimp only at hm
  dsimp only [q]
  rw [hm]
  clear hm
  have hC := cof_posDef hr
  obtain ⟨hS, s1, s2⟩ := h_s2 rho J nu v₁ v₂ hr hv₁ hv₂ hc
  have hv13 : v₁ 2 = 0 := by simpa [dotProduct, Fin.sum_univ_three, hJ] using hv₁
  have hv23 : v₂ 2 = 0 := by simpa [dotProduct, Fin.sum_univ_three, hJ] using hv₂
  have a1 := TV' hT₁ hU₁ one_pd (e₁, x₁) (e₂, x₂) (e₃, x₃ - (Th * nu) • (rho *ᵥ ![0, 0, J]))
  have a2 := TV' hT₂ hU₂ hC (e₁, y₁) (e₂, y₂) (e₃, y₃ - (Th * nu) • ![0, 0, J])
  have a3 := h_mix U₁ r₁ (S2of rho) 1 h₁ 1 nu e₁ e₂ v₁ v₂ (rho *ᵥ ![0, 0, J]) hU₁ hS one_pd hT₁ (by rw [Matrix.one_mulVec]; exact s1)
  rw [Matrix.one_mulVec] at a3
  have a4 := h_mix U₂ r₂ (S2of rho) (cof rho) h₂ rho.det nu e₁ e₂ v₁ v₂ ![0, 0, J] hU₂ hS hC hT₂ s2
  have a5 := MX_nonneg hU₁ hU₂ e₁ e₂ e₁ e₂
  have a6 := MX_nonneg hU₁ hC e₁ e₂ y₁ y₂
  have a7 := MX_nonneg one_pd hU₂ x₁ x₂ e₁ e₂
  have a8 : ∀ Z : M3, 0 ≤ (rho.det)⁻¹ * (Z * rho * Z.transpose).trace := by
    intro Z
    have := (hr.posSemidef.mul_mul_conjTranspose_same Z).trace_nonneg
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact mul_nonneg (inv_nonneg.2 hr.det_pos.le) this
  have a9 := h_key rho (Matrix.vecMulVec x₁ v₂ - Matrix.vecMulVec x₂ v₁ + skw w)
    (Matrix.vecMulVec (cof rho *ᵥ y₁) v₂ - Matrix.vecMulVec (cof rho *ᵥ y₂) v₁) hr
    (by simp [Matrix.vecMulVec_apply, skw, hv13, hv23]) (by intro i; simp [Matrix.vecMulVec_apply, hv13, hv23])
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg a1 a2) (mul_nonneg hTh.le a3)) (mul_nonneg hTh.le a4))
    (add_nonneg (add_nonneg a5 a6) a7)) (a8 _)) (mul_nonneg hTh.le a9)

theorem qf_smul (U S : M3) (l : ℝ) (e x : V3) : qf U S (l • e, l • x) (l • e, l • x) = l^2 * qf U S (e, x) (e, x) := by
  simp only [qf, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

theorem phf_smul (S r : M3) (h ka l : ℝ) (g₁ g₂ : W6) (e x : V3) : phf S r h ka g₁ g₂ (l • e, l • x) = l * phf S r h ka g₁ g₂ (e, x) := by
  simp only [phf, det3, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, map_smul, LinearMap.smul_apply]; ring

theorem gS_symm {d : Dat} (hB : d.B.PosDef) (j : V3) : (d.gS j).transpose = d.gS j := cof_symm (symT (gDl_posDef hB j))

theorem A_symm {d : Dat} (hB : d.B.PosDef) {j : V3} (hU : (d.gU j).PosDef) : d.A.transpose = d.A := by
  have h := symT hU
  have e : d.A = d.gU j + d.gX * d.gS j * d.gX.transpose := by rw [Dat.gU]; abel
  rw [e, Matrix.transpose_add, h, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, gS_symm hB, Matrix.mul_assoc]

theorem gU_symm {d : Dat} (hB : d.B.PosDef) (hA : d.A.transpose = d.A) (j : V3) : (d.gU j).transpose = d.gU j := by
  rw [Dat.gU, Matrix.transpose_sub, hA, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, gS_symm hB, Matrix.mul_assoc]

theorem merge_proof (h_m1 : m1_st) (h_m2 : m2_st) (h_key : key_st) (h_s2 : s2_st) (h_mix : mix_st) (h_master : master_st) : merge_st := by
  intro d₁ d₂ j J hF hU1 hU2 hT1 hT2
  obtain ⟨hTh, hrho, hLam, hM1⟩ := h_m1 d₁ d₂ j J hF
  have hM2 := h_m2 d₁ d₂ j J hF
  obtain ⟨hJ, hj, hB1, hB2, hD1⟩ := hF
  have hS1 : d₁.gS j = 1 := by simp [Dat.gS, hD1, cof]
  have hk1 : d₁.gka j = 1 := by simp [Dat.gka, hD1]
  have hT1 : TV (d₁.gU j) 1 d₁.gr (d₁.gh j) 1 := by
    have h : TV (d₁.gU j) (d₁.gS j) d₁.gr (d₁.gh j) (d₁.gka j) := hT1
    rwa [hS1, hk1] at h
  have hT2 : TV (d₂.gU j) (cof (mrho d₂ j)) d₂.gr (d₂.gh j) (mrho d₂ j).det := hT2
  have hL : mLam d₂ j = j ⬝ᵥ ((mrho d₂ j * S2of (mrho d₂ j)) *ᵥ j) := rfl
  have hk2 : d₂.gka j = (mrho d₂ j).det := rfl
  have hC2 : mC d₂ j = cof (mrho d₂ j) := rfl
  obtain ⟨G1, hG1⟩ : ∃ G1 : V3 → V3 → V3, ∀ e v, mg₁ d₁ d₂ j e v = (e, G1 e v) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ G2 : V3 → V3 → V3, ∀ e v, mg₂ d₁ d₂ j e v = (e, G2 e v) := ⟨_, fun _ _ => rfl⟩
  have hBs : (d₁.add d₂).B.PosDef := hB1.add hB2
  have hAs : (d₁.add d₂).A.transpose = (d₁.add d₂).A := by
    show (d₁.A + d₂.A).transpose = d₁.A + d₂.A
    rw [Matrix.transpose_add, A_symm hB1 hU1, A_symm hB2 hU2]
  have hUs := gU_symm hBs hAs j
  have hmc : ∀ e v, mc d₁ d₂ e v = (e, (d₁.add d₂).gX.transpose *ᵥ e + v) := fun _ _ => rfl
  simp only [hG1, hG2, hL, hk2, hC2, hmc] at hM1 hM2
  rw [hL] at hLam
  simp only [hmc]
  clear hG1 hG2 hL hk2 hC2 hmc hS1 hk1 hD1 hBs hAs hB1 hB2
  generalize (d₁.add d₂).gU j = U at *
  generalize (d₁.add d₂).gS j = S at *
  generalize (d₁.add d₂).gr = r at *
  generalize (d₁.add d₂).gh j = h at *
  generalize (d₁.add d₂).gka j = ka at *
  generalize (d₁.add d₂).gX = X at *
  generalize mrho d₂ j = rho at *
  generalize mTh d₁ d₂ j = Th at *
  generalize mga d₁ d₂ j = ga at *
  generalize d₁.gU j = U₁ at *
  generalize d₂.gU j = U₂ at *
  generalize d₁.gr = r₁ at *
  generalize d₂.gr = r₂ at *
  generalize d₁.gh j = h₁ at *
  generalize d₂.gh j = h₂ at *
  have hS2 := S2of_posDef hrho
  have hC := cof_posDef hrho
  constructor
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hUs]
    intro e he
    have h := hM1 e (-(X.transpose *ᵥ e)) e (-(X.transpose *ᵥ e))
    rw [add_neg_cancel] at h
    have h0 : star e ⬝ᵥ (U *ᵥ e) = qf U S (e, 0) (e, 0) := by
      simp [qf]
    rw [h0, h]
    generalize -(X.transpose *ᵥ e) = v
    have b1 : 0 < qf U₁ 1 (e, G1 e v) (e, G1 e v) := add_pos_of_pos_of_nonneg (qpos' hU1 he) (qpos one_pd _)
    have b2 := qf_nonneg hU2 hC (e, G2 e v)
    have b3 := mul_nonneg hTh.le (qpos hS2 v)
    have b4 := mul_nonneg (mul_nonneg (sq_nonneg ga) hLam.le) (mul_self_nonneg (j ⬝ᵥ v))
    rw [mul_assoc (ga^2 * _)]
    linarith
  · intro e₁ e₂ e₃ v₁ v₂ w hv₁ hv₂
    have hv13 : v₁ 2 = 0 := by rw [hj] at hv₁; simpa [dotProduct, Fin.sum_univ_three, hJ.ne'] using hv₁
    have hv23 : v₂ 2 = 0 := by rw [hj] at hv₂; simpa [dotProduct, Fin.sum_univ_three, hJ.ne'] using hv₂
    obtain ⟨nu, hc⟩ : ∃ nu : ℝ, crossProduct v₁ v₂ = nu • j := by
      refine ⟨(v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) / J, ?_⟩
      rw [hj, cross_apply, hv13, hv23]
      funext i; fin_cases i
      · simp
      · simp
      · simp [hJ.ne']
    have main : ∀ l : ℝ, 0 ≤ wdg U S (e₁, X.transpose *ᵥ e₁ + v₁) (e₂, X.transpose *ᵥ e₂ + v₂)
        + qf U S (l • e₃, X.transpose *ᵥ (l • e₃) + l • w) (l • e₃, X.transpose *ᵥ (l • e₃) + l • w)
        - 2 * phf S r h ka (e₁, X.transpose *ᵥ e₁ + v₁) (e₂, X.transpose *ᵥ e₂ + v₂) (l • e₃, X.transpose *ᵥ (l • e₃) + l • w) := by
      intro l
      have h := merge_core h_key h_s2 h_mix h_master (ga := ga) hU1 hU2 hrho hTh hJ.ne' hT1 hT2 j hj e₁ e₂ (l • e₃)
        (G1 e₁ v₁) (G1 e₂ v₂) (G1 (l • e₃) (l • w)) (G2 e₁ v₁) (G2 e₂ v₂) (G2 (l • e₃) (l • w)) v₁ v₂ (l • w) hv₁ hv₂ hc
      dsimp only at h
      have h2 := hM2 e₁ e₂ (l • e₃) v₁ v₂ (l • w) nu hv₁ hv₂ hc
      rw [h2, wdg, hM1, hM1, hM1, hM1]
      exact h
    have hl : ∀ l : ℝ, X.transpose *ᵥ (l • e₃) + l • w = l • (X.transpose *ᵥ e₃ + w) := by
      intro l; rw [Matrix.mulVec_smul, smul_add]
    simp only [hl, qf_smul, phf_smul] at main
    clear hM1 hM2
    generalize wdg U S _ _ = W at *
    generalize qf U S _ _ = Q at *
    generalize phf S r h ka _ _ _ = F at *
    have := discrim_le_zero (a := Q) (b := -2*F) (c := W) (fun l => by have := main l; linarith)
    unfold discrim at this
    nlinarith

end Three.MergeAux

namespace Three

theorem key_pf : key_st := MergeAux.key_proof

theorem s2_pf : s2_st := MergeAux.s2_proof

theorem mix_pf : mix_st := MergeAux.mix_proof

theorem master_pf : master_st := MergeAux.master_proof

theorem merge_pf (h_m1 : m1_st) (h_m2 : m2_st) (h_key : key_st) (h_s2 : s2_st) (h_mix : mix_st) (h_master : master_st) : merge_st :=
  MergeAux.merge_proof h_m1 h_m2 h_key h_s2 h_mix h_master

end Three
