import Criterion.SevenNumbers

/-! # Adding one terminal edge never leaves the region -/

namespace KGW.PS

set_option maxRecDepth 20000

theorem mem_Reg (v : Fin 7 → ℝ) : v ∈ Reg ↔ (v 0^2 < 1 ∧ v 1^2 < 1 ∧ v 2^2 < 1 ∧ v 3^2 < 1 ∧
  0 < Mm (v 0) (v 1) (v 4) ∧ 0 < Mm (v 2) (v 3) (v 4) ∧ 0 < Mm (v 0) (v 2) (v 5) ∧
  0 < Mm (v 1) (v 3) (v 5) ∧ 0 < Mm (v 0) (v 3) (v 6) ∧ 0 < Mm (v 1) (v 2) (v 6) ∧ 0 < Omv v) :=
  Iff.rfl

theorem Omv_pos {v : Fin 7 → ℝ} (h : v ∈ Reg) : 0 < Omv v :=
  ((mem_Reg v).1 h).2.2.2.2.2.2.2.2.2.2

theorem CE_pos' (Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3 x0 x1 x2 x3 y1 y2 y3 : ℝ)
    (hZ : 0 < Z) (k01 : 0 < p01) (k02 : 0 < p02) (k03 : 0 < p03) (k12 : 0 < p12) (k13 : 0 < p13)
    (k23 : 0 < p23) (hlt : p23 < Z)
    (E0 : h0 = Z * (x0 * (q Z p12 * q Z p13 * q Z p23)))
    (E1 : h1 = Z * (x1 * (q Z p02 * q Z p03 * q Z p23)))
    (E2 : h2 = Z * (x2 * (q Z p01 * q Z p03 * q Z p13)))
    (E3 : h3 = Z * (x3 * (q Z p01 * q Z p02 * q Z p12)))
    (G1 : l1 = Z * (-2*y1*(q Z p02*q Z p13)*(q Z p03*q Z p12) + (q Z p01*q Z p23)^2
      - (q Z p02*q Z p13)^2 - (q Z p03*q Z p12)^2))
    (G2 : l2 = Z * (-2*y2*(q Z p01*q Z p23)*(q Z p03*q Z p12) - (q Z p01*q Z p23)^2
      + (q Z p02*q Z p13)^2 - (q Z p03*q Z p12)^2))
    (G3 : l3 = Z * (-2*y3*(q Z p01*q Z p23)*(q Z p02*q Z p13) - (q Z p01*q Z p23)^2
      - (q Z p02*q Z p13)^2 + (q Z p03*q Z p12)^2))
    (r2 : x2^2 < 1) (r3 : x3^2 < 1) (rM : 0 < Mm x2 x3 y1) (rO : 0 < Omh x0 x1 x2 x3 y1 y2 y3) :
    0 < CE Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3 := by
  have hlt' : (q Z p23)^2 < 1 := by
    rw [q, Real.sq_sqrt (by positivity), div_lt_one hZ]; exact hlt
  have key := CE_pos_norm (q Z p01) (q Z p02) (q Z p03) (q Z p12) (q Z p13) (q Z p23)
    x0 x1 x2 x3 y1 y2 y3 (q_pos hZ k01) (q_pos hZ k02) (q_pos hZ k03) (q_pos hZ k12)
    (q_pos hZ k13) (q_pos hZ k23) hlt' r2 r3 rM rO
  have hs := mul_pos (pow_pos hZ 5) key
  rw [← CE_smul, mul_one, ← q_sq hZ k01, ← q_sq hZ k02, ← q_sq hZ k03, ← q_sq hZ k12,
    ← q_sq hZ k13, ← q_sq hZ k23, ← E0, ← E1, ← E2, ← E3, ← G1, ← G2, ← G3] at hs
  exact hs

theorem Phi_norm (p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 c1 c2 c3 : ℝ) :
    PhiP 1 (p01^2) (p02^2) (p03^2) (p12^2) (p13^2) (p23^2)
      (h0*(p12*p13*p23)) (h1*(p02*p03*p23)) (h2*(p01*p03*p13)) (h3*(p01*p02*p12))
      (-2*c1*(p02*p13)*(p03*p12) + (p01*p23)^2 - (p02*p13)^2 - (p03*p12)^2)
      (-2*c2*(p01*p23)*(p03*p12) - (p01*p23)^2 + (p02*p13)^2 - (p03*p12)^2)
      (-2*c3*(p01*p23)*(p02*p13) - (p01*p23)^2 - (p02*p13)^2 + (p03*p12)^2)
    = 4 * (p01*p02*p03*p12*p13*p23)^2 * Omh h0 h1 h2 h3 c1 c2 c3 := by
  simp only [PhiP, Omh]; ring

/-- `Phi = 4 A_1 A_2 A_3 Omh / Z` in normalised form. -/
theorem Ph_eq_Omv (T : Table ℝ) (h : Pos T) : Ph T = Zt T^5 * (4 * (q (Zt T) (P01 T)
    * q (Zt T) (P02 T) * q (Zt T) (P03 T) * q (Zt T) (P12 T) * q (Zt T) (P13 T)
    * q (Zt T) (P23 T))^2 * Omv (inv7 T)) := by
  obtain ⟨E0, E1, E2, E3, G1, G2, G3⟩ := base T h
  obtain ⟨hZ, k01, k02, k03, k12, k13, k23⟩ := h
  rw [Omv, ← Phi_norm, ← PhiP_smul, mul_one, ← q_sq hZ k01, ← q_sq hZ k02, ← q_sq hZ k03,
    ← q_sq hZ k12, ← q_sq hZ k13, ← q_sq hZ k23, ← E0, ← E1, ← E2, ← E3, ← G1, ← G2, ← G3, Ph]

theorem Ph_pos_iff (T : Table ℝ) (h : Pos T) : 0 < Ph T ↔ 0 < Omv (inv7 T) := by
  rw [Ph_eq_Omv T h]
  obtain ⟨hZ, k01, k02, k03, k12, k13, k23⟩ := h
  have q1 := q_pos hZ k01
  have q2 := q_pos hZ k02
  have q3 := q_pos hZ k03
  have q4 := q_pos hZ k12
  have q5 := q_pos hZ k13
  have q6 := q_pos hZ k23
  rw [← mul_assoc]
  exact mul_pos_iff_of_pos_left (by positivity)

theorem continuous_marg : Continuous (fun T : Table ℝ => Zt T) ∧
    Continuous (fun T : Table ℝ => P01 T) ∧
    Continuous (fun T : Table ℝ => P02 T) ∧
    Continuous (fun T : Table ℝ => P03 T) ∧
    Continuous (fun T : Table ℝ => P12 T) ∧
    Continuous (fun T : Table ℝ => P13 T) ∧
    Continuous (fun T : Table ℝ => P23 T) ∧
    Continuous (fun T : Table ℝ => H0 T) ∧
    Continuous (fun T : Table ℝ => H1 T) ∧
    Continuous (fun T : Table ℝ => H2 T) ∧
    Continuous (fun T : Table ℝ => H3 T) ∧
    Continuous (fun T : Table ℝ => L1 T) ∧
    Continuous (fun T : Table ℝ => L2 T) ∧
    Continuous (fun T : Table ℝ => L3 T) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Zt; fun_prop
  · unfold P01; fun_prop
  · unfold P02; fun_prop
  · unfold P03; fun_prop
  · unfold P12; fun_prop
  · unfold P13; fun_prop
  · unfold P23; fun_prop
  · unfold H0; fun_prop
  · unfold H1; fun_prop
  · unfold H2; fun_prop
  · unfold H3; fun_prop
  · unfold L1 Wt F1 F2 F3; fun_prop
  · unfold L2 Wt F1 F2 F3; fun_prop
  · unfold L3 Wt F1 F2 F3; fun_prop

theorem hh_cont {f g a b c : Table ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (T : Table ℝ)
    (pa : 0 < a T) (pb : 0 < b T) (pc : 0 < c T) :
    ContinuousAt (fun T => hh (f T) (g T) (a T) (b T) (c T)) T := by
  unfold hh
  refine hg.continuousAt.mul (Real.continuous_sqrt.continuousAt.comp ?_)
  exact hf.continuousAt.div ((ha.mul hb).mul hc).continuousAt (by positivity)

theorem cc_cont {f a b : Table ℝ → ℝ} (hf : Continuous f) (ha : Continuous a) (hb : Continuous b)
    (T : Table ℝ) (pa : 0 < a T) (pb : 0 < b T) :
    ContinuousAt (fun T => cc (f T) (a T) (b T)) T := by
  unfold cc
  have h1 : 0 < Real.sqrt (a T * b T) := Real.sqrt_pos.mpr (by positivity)
  exact hf.neg.continuousAt.div
    ((continuous_const.mul (Real.continuous_sqrt.comp (ha.mul hb))).continuousAt) (by positivity)

theorem inv7_contAt (T : Table ℝ) (h : Pos T) : ContinuousAt inv7 T := by
  obtain ⟨hZ, k01, k02, k03, k12, k13, k23⟩ := h
  obtain ⟨cZ, c01, c02, c03, c12, c13, c23, cH0, cH1, cH2, cH3, cL1, cL2, cL3⟩ := continuous_marg
  have a1 : Continuous A1 := by unfold A1; exact c01.mul c23
  have a2 : Continuous A2 := by unfold A2; exact c02.mul c13
  have a3 : Continuous A3 := by unfold A3; exact c03.mul c12
  have e1 : Continuous d1 := by
    unfold d1; exact (((a1.add a2).add a3).sub a1).sub (a1.sub (cZ.mul cL1))
  have e2 : Continuous d2 := by
    unfold d2; exact (((a1.add a2).add a3).sub a2).sub (a2.sub (cZ.mul cL2))
  have e3 : Continuous d3 := by
    unfold d3; exact (((a1.add a2).add a3).sub a3).sub (a3.sub (cZ.mul cL3))
  have p1 : 0 < A1 T := mul_pos k01 k23
  have p2 : 0 < A2 T := mul_pos k02 k13
  have p3 : 0 < A3 T := mul_pos k03 k12
  rw [continuousAt_pi]
  intro i
  fin_cases i
  · exact hh_cont cZ cH0 c12 c13 c23 T k12 k13 k23
  · exact hh_cont cZ cH1 c02 c03 c23 T k02 k03 k23
  · exact hh_cont cZ cH2 c01 c03 c13 T k01 k03 k13
  · exact hh_cont cZ cH3 c01 c02 c12 T k01 k02 k12
  · exact cc_cont e1 a2 a3 T p2 p3
  · exact cc_cont e2 a1 a3 T p1 p3
  · exact cc_cont e3 a1 a2 T p1 p2

/-- A path of tables with `Pos` and `Phi > 0` that starts in the region stays in it. -/
theorem reg_path {f : ℝ → Table ℝ} {s : Set ℝ} (hs : IsPreconnected s) (hc : ContinuousOn f s)
    (hP : ∀ t ∈ s, Pos (f t)) (hF : ∀ t ∈ s, 0 < Ph (f t)) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (hR : inv7 (f a) ∈ Reg) : inv7 (f b) ∈ Reg := by
  have hc' : ContinuousOn (fun t => inv7 (f t)) s := fun t ht =>
    (inv7_contAt (f t) (hP t ht)).comp_continuousWithinAt (hc t ht)
  refine reg_connected (hs.image _ hc') ?_ (Set.mem_image_of_mem _ ha)
    (Set.mem_image_of_mem _ hb) hR
  rintro v ⟨t, ht, rfl⟩
  exact (Ph_pos_iff _ (hP t ht)).1 (hF t ht)

theorem step_gen (f : ℝ → Table ℝ) (hc : Continuous f) (c : ℝ) (hf : ∀ w, Ph (f w) = Ph (f 0) + w * c)
    (hP : ∀ w, 0 ≤ w → Pos (f w)) (hR : inv7 (f 0) ∈ Reg) (hcp : 0 < c) :
    ∀ w, 0 ≤ w → inv7 (f w) ∈ Reg := by
  intro w hw
  have h0 : 0 < Ph (f 0) := (Ph_pos_iff _ (hP 0 le_rfl)).2 (Omv_pos hR)
  refine reg_path (s := Set.Ici 0) isPreconnected_Ici hc.continuousOn (fun t ht => hP t ht) ?_
    (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hw) hR
  intro t ht
  rw [hf t]
  have : 0 ≤ t * c := mul_nonneg ht hcp.le
  linarith

theorem cE0_pos (T : Table ℝ) (h : Pos T) (hlt : P01 T < Zt T) (hR : inv7 T ∈ Reg) :
    0 < cE0 T := by
  obtain ⟨H0_e, H1_e, H2_e, H3_e, L1_e, L2_e, L3_e⟩ := base T h
  obtain ⟨hZ, k01, k02, k03, k12, k13, k23⟩ := h
  obtain ⟨r0, r1, r2, r3, m01, m23, m02, m13, m03, m12, rO⟩ := (mem_Reg _).1 hR
  refine CE_pos' (Zt T) (P23 T) (P02 T) (P12 T) (P03 T) (P13 T) (P01 T) (H2 T) (H3 T) (H0 T) (H1 T) (L1 T) (L2 T) (L3 T)
    (inv7 T 2) (inv7 T 3) (inv7 T 0) (inv7 T 1) (inv7 T 4) (inv7 T 5) (inv7 T 6) hZ k23 k02 k12 k03 k13 k01 hlt
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ r0 r1 m01 ?_
  · refine (H2_e).trans ?_; ring
  · refine (H3_e).trans ?_; ring
  · refine (H0_e).trans ?_; ring
  · refine (H1_e).trans ?_; ring
  · refine (L1_e).trans ?_; ring
  · refine (L2_e).trans ?_; ring
  · refine (L3_e).trans ?_; ring
  · refine lt_of_lt_of_eq rO ?_
    simp only [Omv, Omh] <;> ring

theorem ed0_zero (T : Table ℝ) : ed0 0 T = T := by
  funext k; fin_cases k <;> simp [ed0]

theorem continuous_ed0 : Continuous (fun x : ℝ × Table ℝ => ed0 x.1 x.2) := by
  rw [continuous_pi_iff]
  intro i; fin_cases i <;> simp [ed0] <;> fun_prop

theorem step0 (T : Table ℝ) (hP : ∀ w, 0 ≤ w → Pos (ed0 w T)) (hlt : P01 T < Zt T)
    (hR : inv7 T ∈ Reg) (w : ℝ) (hw : 0 ≤ w) : inv7 (ed0 w T) ∈ Reg := by
  have h0 := hP 0 le_rfl
  rw [ed0_zero] at h0
  refine step_gen (fun w => ed0 w T)
    (continuous_ed0.comp (continuous_id.prodMk continuous_const)) (cE0 T) ?_ hP ?_
    (cE0_pos T h0 hlt hR) w hw
  · intro w; simp only [ed0_zero]; exact Ph_ed0 w T
  · simp only [ed0_zero]; exact hR

theorem cE1_pos (T : Table ℝ) (h : Pos T) (hlt : P02 T < Zt T) (hR : inv7 T ∈ Reg) :
    0 < cE1 T := by
  obtain ⟨H0_e, H1_e, H2_e, H3_e, L1_e, L2_e, L3_e⟩ := base T h
  obtain ⟨hZ, k01, k02, k03, k12, k13, k23⟩ := h
  obtain ⟨r0, r1, r2, r3, m01, m23, m02, m13, m03, m12, rO⟩ := (mem_Reg _).1 hR
  refine CE_pos' (Zt T) (P13 T) (P01 T) (P12 T) (P03 T) (P23 T) (P02 T) (H1 T) (H3 T) (H0 T) (H2 T) (L2 T) (L1 T) (L3 T)
    (inv7 T 1) (inv7 T 3) (inv7 T 0) (inv7 T 2) (inv7 T 5) (inv7 T 4) (inv7 T 6) hZ k13 k01 k12 k03 k23 k02 hlt
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ r0 r2 m02 ?_
  · refine (H1_e).trans ?_; ring
  · refine (H3_e).trans ?_; ring
  · refine (H0_e).trans ?_; ring
  · refine (H2_e).trans ?_; ring
  · refine (L2_e).trans ?_; ring
  · refine (L1_e).trans ?_; ring
  · refine (L3_e).trans ?_; ring
  · refine lt_of_lt_of_eq rO ?_
    simp only [Omv, Omh] <;> ring

theorem ed1_zero (T : Table ℝ) : ed1 0 T = T := by
  funext k; fin_cases k <;> simp [ed1]

theorem continuous_ed1 : Continuous (fun x : ℝ × Table ℝ => ed1 x.1 x.2) := by
  rw [continuous_pi_iff]
  intro i; fin_cases i <;> simp [ed1] <;> fun_prop

theorem step1 (T : Table ℝ) (hP : ∀ w, 0 ≤ w → Pos (ed1 w T)) (hlt : P02 T < Zt T)
    (hR : inv7 T ∈ Reg) (w : ℝ) (hw : 0 ≤ w) : inv7 (ed1 w T) ∈ Reg := by
  have h0 := hP 0 le_rfl
  rw [ed1_zero] at h0
  refine step_gen (fun w => ed1 w T)
    (continuous_ed1.comp (continuous_id.prodMk continuous_const)) (cE1 T) ?_ hP ?_
    (cE1_pos T h0 hlt hR) w hw
  · intro w; simp only [ed1_zero]; exact Ph_ed1 w T
  · simp only [ed1_zero]; exact hR

theorem cE2_pos (T : Table ℝ) (h : Pos T) (hlt : P03 T < Zt T) (hR : inv7 T ∈ Reg) :
    0 < cE2 T := by
  obtain ⟨H0_e, H1_e, H2_e, H3_e, L1_e, L2_e, L3_e⟩ := base T h
  obtain ⟨hZ, k01, k02, k03, k12, k13, k23⟩ := h
  obtain ⟨r0, r1, r2, r3, m01, m23, m02, m13, m03, m12, rO⟩ := (mem_Reg _).1 hR
  refine CE_pos' (Zt T) (P12 T) (P01 T) (P13 T) (P02 T) (P23 T) (P03 T) (H1 T) (H2 T) (H0 T) (H3 T) (L3 T) (L1 T) (L2 T)
    (inv7 T 1) (inv7 T 2) (inv7 T 0) (inv7 T 3) (inv7 T 6) (inv7 T 4) (inv7 T 5) hZ k12 k01 k13 k02 k23 k03 hlt
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ r0 r3 m03 ?_
  · refine (H1_e).trans ?_; ring
  · refine (H2_e).trans ?_; ring
  · refine (H0_e).trans ?_; ring
  · refine (H3_e).trans ?_; ring
  · refine (L3_e).trans ?_; ring
  · refine (L1_e).trans ?_; ring
  · refine (L2_e).trans ?_; ring
  · refine lt_of_lt_of_eq rO ?_
    simp only [Omv, Omh] <;> ring

theorem ed2_zero (T : Table ℝ) : ed2 0 T = T := by
  funext k; fin_cases k <;> simp [ed2]

theorem continuous_ed2 : Continuous (fun x : ℝ × Table ℝ => ed2 x.1 x.2) := by
  rw [continuous_pi_iff]
  intro i; fin_cases i <;> simp [ed2] <;> fun_prop

theorem step2 (T : Table ℝ) (hP : ∀ w, 0 ≤ w → Pos (ed2 w T)) (hlt : P03 T < Zt T)
    (hR : inv7 T ∈ Reg) (w : ℝ) (hw : 0 ≤ w) : inv7 (ed2 w T) ∈ Reg := by
  have h0 := hP 0 le_rfl
  rw [ed2_zero] at h0
  refine step_gen (fun w => ed2 w T)
    (continuous_ed2.comp (continuous_id.prodMk continuous_const)) (cE2 T) ?_ hP ?_
    (cE2_pos T h0 hlt hR) w hw
  · intro w; simp only [ed2_zero]; exact Ph_ed2 w T
  · simp only [ed2_zero]; exact hR

theorem cE3_pos (T : Table ℝ) (h : Pos T) (hlt : P12 T < Zt T) (hR : inv7 T ∈ Reg) :
    0 < cE3 T := by
  obtain ⟨H0_e, H1_e, H2_e, H3_e, L1_e, L2_e, L3_e⟩ := base T h
  obtain ⟨hZ, k01, k02, k03, k12, k13, k23⟩ := h
  obtain ⟨r0, r1, r2, r3, m01, m23, m02, m13, m03, m12, rO⟩ := (mem_Reg _).1 hR
  refine CE_pos' (Zt T) (P03 T) (P01 T) (P02 T) (P13 T) (P23 T) (P12 T) (H0 T) (H3 T) (H1 T) (H2 T) (L3 T) (L1 T) (L2 T)
    (inv7 T 0) (inv7 T 3) (inv7 T 1) (inv7 T 2) (inv7 T 6) (inv7 T 4) (inv7 T 5) hZ k03 k01 k02 k13 k23 k12 hlt
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ r1 r2 m12 ?_
  · refine (H0_e).trans ?_; ring
  · refine (H3_e).trans ?_; ring
  · refine (H1_e).trans ?_; ring
  · refine (H2_e).trans ?_; ring
  · refine (L3_e).trans ?_; ring
  · refine (L1_e).trans ?_; ring
  · refine (L2_e).trans ?_; ring
  · refine lt_of_lt_of_eq rO ?_
    simp only [Omv, Omh] <;> ring

theorem ed3_zero (T : Table ℝ) : ed3 0 T = T := by
  funext k; fin_cases k <;> simp [ed3]

theorem continuous_ed3 : Continuous (fun x : ℝ × Table ℝ => ed3 x.1 x.2) := by
  rw [continuous_pi_iff]
  intro i; fin_cases i <;> simp [ed3] <;> fun_prop

theorem step3 (T : Table ℝ) (hP : ∀ w, 0 ≤ w → Pos (ed3 w T)) (hlt : P12 T < Zt T)
    (hR : inv7 T ∈ Reg) (w : ℝ) (hw : 0 ≤ w) : inv7 (ed3 w T) ∈ Reg := by
  have h0 := hP 0 le_rfl
  rw [ed3_zero] at h0
  refine step_gen (fun w => ed3 w T)
    (continuous_ed3.comp (continuous_id.prodMk continuous_const)) (cE3 T) ?_ hP ?_
    (cE3_pos T h0 hlt hR) w hw
  · intro w; simp only [ed3_zero]; exact Ph_ed3 w T
  · simp only [ed3_zero]; exact hR

theorem cE4_pos (T : Table ℝ) (h : Pos T) (hlt : P13 T < Zt T) (hR : inv7 T ∈ Reg) :
    0 < cE4 T := by
  obtain ⟨H0_e, H1_e, H2_e, H3_e, L1_e, L2_e, L3_e⟩ := base T h
  obtain ⟨hZ, k01, k02, k03, k12, k13, k23⟩ := h
  obtain ⟨r0, r1, r2, r3, m01, m23, m02, m13, m03, m12, rO⟩ := (mem_Reg _).1 hR
  refine CE_pos' (Zt T) (P02 T) (P01 T) (P03 T) (P12 T) (P23 T) (P13 T) (H0 T) (H2 T) (H1 T) (H3 T) (L2 T) (L1 T) (L3 T)
    (inv7 T 0) (inv7 T 2) (inv7 T 1) (inv7 T 3) (inv7 T 5) (inv7 T 4) (inv7 T 6) hZ k02 k01 k03 k12 k23 k13 hlt
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ r1 r3 m13 ?_
  · refine (H0_e).trans ?_; ring
  · refine (H2_e).trans ?_; ring
  · refine (H1_e).trans ?_; ring
  · refine (H3_e).trans ?_; ring
  · refine (L2_e).trans ?_; ring
  · refine (L1_e).trans ?_; ring
  · refine (L3_e).trans ?_; ring
  · refine lt_of_lt_of_eq rO ?_
    simp only [Omv, Omh] <;> ring

theorem ed4_zero (T : Table ℝ) : ed4 0 T = T := by
  funext k; fin_cases k <;> simp [ed4]

theorem continuous_ed4 : Continuous (fun x : ℝ × Table ℝ => ed4 x.1 x.2) := by
  rw [continuous_pi_iff]
  intro i; fin_cases i <;> simp [ed4] <;> fun_prop

theorem step4 (T : Table ℝ) (hP : ∀ w, 0 ≤ w → Pos (ed4 w T)) (hlt : P13 T < Zt T)
    (hR : inv7 T ∈ Reg) (w : ℝ) (hw : 0 ≤ w) : inv7 (ed4 w T) ∈ Reg := by
  have h0 := hP 0 le_rfl
  rw [ed4_zero] at h0
  refine step_gen (fun w => ed4 w T)
    (continuous_ed4.comp (continuous_id.prodMk continuous_const)) (cE4 T) ?_ hP ?_
    (cE4_pos T h0 hlt hR) w hw
  · intro w; simp only [ed4_zero]; exact Ph_ed4 w T
  · simp only [ed4_zero]; exact hR

theorem cE5_pos (T : Table ℝ) (h : Pos T) (hlt : P23 T < Zt T) (hR : inv7 T ∈ Reg) :
    0 < cE5 T := by
  obtain ⟨H0_e, H1_e, H2_e, H3_e, L1_e, L2_e, L3_e⟩ := base T h
  obtain ⟨hZ, k01, k02, k03, k12, k13, k23⟩ := h
  obtain ⟨r0, r1, r2, r3, m01, m23, m02, m13, m03, m12, rO⟩ := (mem_Reg _).1 hR
  refine CE_pos' (Zt T) (P01 T) (P02 T) (P03 T) (P12 T) (P13 T) (P23 T) (H0 T) (H1 T) (H2 T) (H3 T) (L1 T) (L2 T) (L3 T)
    (inv7 T 0) (inv7 T 1) (inv7 T 2) (inv7 T 3) (inv7 T 4) (inv7 T 5) (inv7 T 6) hZ k01 k02 k03 k12 k13 k23 hlt
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ r2 r3 m23 ?_
  · refine (H0_e).trans ?_; ring
  · refine (H1_e).trans ?_; ring
  · refine (H2_e).trans ?_; ring
  · refine (H3_e).trans ?_; ring
  · refine (L1_e).trans ?_; ring
  · refine (L2_e).trans ?_; ring
  · refine (L3_e).trans ?_; ring
  · refine lt_of_lt_of_eq rO ?_
    simp only [Omv, Omh] <;> ring

theorem ed5_zero (T : Table ℝ) : ed5 0 T = T := by
  funext k; fin_cases k <;> simp [ed5]

theorem continuous_ed5 : Continuous (fun x : ℝ × Table ℝ => ed5 x.1 x.2) := by
  rw [continuous_pi_iff]
  intro i; fin_cases i <;> simp [ed5] <;> fun_prop

theorem step5 (T : Table ℝ) (hP : ∀ w, 0 ≤ w → Pos (ed5 w T)) (hlt : P23 T < Zt T)
    (hR : inv7 T ∈ Reg) (w : ℝ) (hw : 0 ≤ w) : inv7 (ed5 w T) ∈ Reg := by
  have h0 := hP 0 le_rfl
  rw [ed5_zero] at h0
  refine step_gen (fun w => ed5 w T)
    (continuous_ed5.comp (continuous_id.prodMk continuous_const)) (cE5 T) ?_ hP ?_
    (cE5_pos T h0 hlt hR) w hw
  · intro w; simp only [ed5_zero]; exact Ph_ed5 w T
  · simp only [ed5_zero]; exact hR

end KGW.PS
