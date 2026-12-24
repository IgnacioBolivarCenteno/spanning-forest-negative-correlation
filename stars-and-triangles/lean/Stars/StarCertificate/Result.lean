import Stars.Certificates.Gluing
import Stars.StarCertificate.FiniteSum

/-!
# The tables of stars have certificates

At a state with weight `H`, `R = N + Y / H` with `Y` = crossing part of `h hᵀ + B`. The mean of `R` comes from the differences of
third order in `E` of the star formula, the mean of `det R` from independence, and then the mean of `det Y` from the
mixed differences at `(a, 0, 0, b)` and `(0, a, b, 0)`.
-/

open KGW Finset
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Crossing part of `h hᵀ + B`. -/
noncomputable def St.crossPart (s : St ℝ) : Fin 4 → ℝ := ![s.marksMatrix 0 2, s.marksMatrix 0 3, s.marksMatrix 1 2, s.marksMatrix 1 3]

noncomputable def St.matrixR (s : St ℝ) (k : Fin 4) : ℝ := s.N k + s.crossPart k / s.H

/-! ## Differences in `E` -/

/-- Third order difference along `(a, b, c, d)`. -/
noncomputable def starCert_cub (f : (Fin 4 → ℝ) → ℝ) (a b c d : ℝ) : ℝ :=
  f ![2 * a, 2 * b, 2 * c, 2 * d] - 2 * f ![a, b, c, d] + 2 * f ![-a, -b, -c, -d] - f ![-(2 * a), -(2 * b), -(2 * c), -(2 * d)]

/-- Mixed differences: coefficient of `E 0 * E 3` minus coefficient of `E 1 * E 2`, times 4. -/
noncomputable def starCert_mix (f : (Fin 4 → ℝ) → ℝ) : ℝ :=
  (f ![1, 0, 0, 1] - f ![1, 0, 0, -1] - f ![-1, 0, 0, 1] + f ![-1, 0, 0, -1])
    - (f ![0, 1, 1, 0] - f ![0, 1, -1, 0] - f ![0, -1, 1, 0] + f ![0, -1, -1, 0])

theorem starCert_cub_sum {A : Type} [Fintype A] (c : A → ℝ) (F : A → (Fin 4 → ℝ) → ℝ) (a b c' d : ℝ) :
    starCert_cub (fun E => ∑ x, c x * F x E) a b c' d = ∑ x, c x * starCert_cub (F x) a b c' d := by
  simp only [starCert_cub, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

theorem starCert_mix_sum {A : Type} [Fintype A] (c : A → ℝ) (F : A → (Fin 4 → ℝ) → ℝ) :
    starCert_mix (fun E => ∑ x, c x * F x E) = ∑ x, c x * starCert_mix (F x) := by
  simp only [starCert_mix, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

theorem starCert_cub_QE (T : Three.Tab) (a b c d : ℝ) : starCert_cub (fun E => QE E T) a b c d =
    24 * T 14 * (a * d - b * c) * (a * T 12 - b * T 10 - c * T 11 + d * T 7) := by
  simp only [starCert_cub, QE, det4, Matrix.cons_val]; ring

theorem starCert_mix_QE (T : Three.Tab) (h : T 14 ≠ 0) : starCert_mix (fun E => QE E T) =
    8 * T 14 ^ 2 * sg T + 24 * det4 (cr T) := by
  simp only [starCert_mix, QE, sg, cr, det4, Matrix.cons_val]; field_simp; ring

/-- `Psi` with bundles. -/
theorem starCert_Psi_bun (s : St ℝ) (E : Fin 4 → ℝ) : Psi (s.addBundles E) = Psi0 (fun i => E i + s.N i) s.H s.marksMatrix := rfl

theorem starCert_cub_Psi (s : St ℝ) (h : s.H ≠ 0) (a b c d : ℝ) : starCert_cub (fun E => Psi (s.addBundles E)) a b c d =
    24 * s.H ^ 2 * (a * d - b * c) * (a * s.matrixR 3 - b * s.matrixR 2 - c * s.matrixR 1 + d * s.matrixR 0) := by
  simp only [starCert_cub, starCert_Psi_bun, Psi0_eq, det4, St.matrixR, St.crossPart, Matrix.cons_val]; field_simp; ring

theorem starCert_mix_Psi (s : St ℝ) (h : s.H ≠ 0) (h1 : s.marksMatrix 1 0 = s.marksMatrix 0 1) (h2 : s.marksMatrix 3 2 = s.marksMatrix 2 3) :
    starCert_mix (fun E => Psi (s.addBundles E)) = 24 * s.H ^ 2 * det4 s.matrixR - 8 * det4 s.crossPart := by
  simp only [starCert_mix, starCert_Psi_bun, Psi0_eq, det4, St.matrixR, St.crossPart, Matrix.cons_val, h1, h2]; field_simp; ring

/-! ## The pointwise bound -/

theorem starCert_Psi0_scale (N : Fin 4 → ℝ) {H : ℝ} (h : H ≠ 0) (Om : Fin 4 → Fin 4 → ℝ) :
    H ^ 2 * Psi0 N 1 (fun i j => H⁻¹ * Om i j) = Psi0 N H Om := by
  simp only [Psi0_eq]; field_simp

theorem starCert_lower (hlo : lower_st) (s : St ℝ) (h : 0 < s.H) (hO : (Matrix.of s.marksMatrix).PosSemidef) :
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ, L.PosSemidef ∧ L 0 3 - L 1 2 = det4 s.crossPart / s.H ^ 2 ∧
      ∀ E : Fin 4 → ℝ, s.H ^ 2 * sd (E + s.matrixR) L ≤ Psi (s.addBundles E) := by
  obtain ⟨L, h1, h2, h3⟩ := hlo (s.H⁻¹ • Matrix.of s.marksMatrix) (hO.smul (inv_pos.2 h).le)
  have e : ∀ i j, (s.H⁻¹ • Matrix.of s.marksMatrix : Matrix (Fin 4) (Fin 4) ℝ) i j = s.H⁻¹ * s.marksMatrix i j := fun _ _ => rfl
  refine ⟨L, h1, ?_, fun E => ?_⟩
  · rw [h2]; simp only [e, det4, St.crossPart, Matrix.cons_val]; field_simp
  · have h4 := mul_le_mul_of_nonneg_left (h3 fun i => E i + s.N i) (sq_nonneg s.H)
    rw [show Psi0 (fun i => E i + s.N i) 1 (s.H⁻¹ • Matrix.of s.marksMatrix) =
      Psi0 (fun i => E i + s.N i) 1 (fun i j => s.H⁻¹ * s.marksMatrix i j) from rfl, starCert_Psi0_scale _ h.ne'] at h4
    rw [starCert_Psi_bun]
    refine le_trans (le_of_eq ?_) h4
    congr 2
    funext i
    simp only [e, Pi.add_apply]
    fin_cases i <;> simp only [St.matrixR, St.crossPart, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-! ## The certificate for `T = tabOp` -/

theorem DependsOnTwo_R0 : DependsOnTwo 0 0 2 fun s => s.matrixR 0 := by
  intro s s' h1 h2 h3 h4 h5; simp only [St.matrixR, St.crossPart, St.marksMatrix, Matrix.cons_val, h1, h2, h3, h4, h5]
theorem DependsOnTwo_R1 : DependsOnTwo 1 0 3 fun s => s.matrixR 1 := by
  intro s s' h1 h2 h3 h4 h5; simp only [St.matrixR, St.crossPart, St.marksMatrix, Matrix.cons_val, h1, h2, h3, h4, h5]
theorem DependsOnTwo_R2 : DependsOnTwo 2 1 2 fun s => s.matrixR 2 := by
  intro s s' h1 h2 h3 h4 h5; simp only [St.matrixR, St.crossPart, St.marksMatrix, Matrix.cons_val, h1, h2, h3, h4, h5]
theorem DependsOnTwo_R3 : DependsOnTwo 3 1 3 fun s => s.matrixR 3 := by
  intro s s' h1 h2 h3 h4 h5; simp only [St.matrixR, St.crossPart, St.marksMatrix, Matrix.cons_val, h1, h2, h3, h4, h5]

theorem starCert_tabOp_14 : ∀ (l : List ((Fin 4 → ℝ) × ℝ)) (q : Fin 4 → ℝ), (∀ x ∈ l, ∀ i, 0 ≤ x.1 i) →
    tabOp (starCert_lv l) q 14 = 1 + tot q + starCert_lvH l
  | [], q, _ => by simp [starCert_lv, tabOp, Lam, starCert_lvH]
  | (p, u) :: l, q, hl => by
      have hr := (tot_pos (hl (p, u) (by simp))).ne'
      have h1 := starCert_tabOp_14 l q fun x hx => hl x (by simp [hx])
      have h2 := starCert_tabOp_14 l (q + p) fun x hx => hl x (by simp [hx])
      have h3 : tmul (Lam p) (tabOp (starCert_lv l) q) 14 = (1 + tot p) * tabOp (starCert_lv l) q 14 := by
        rw [Three.tmul_eq]; simp only [Matrix.cons_val]; rfl
      change (1 - u) / (1 + tot p) * tmul (Lam p) (tabOp (starCert_lv l) q) 14 + u * tabOp (starCert_lv l) (q + p) 14 = _
      rw [h3, h1, h2]
      have h4 : tot (q + p) = tot q + tot p := by simp only [tot, Pi.add_apply]; ring
      rw [h4]; simp only [starCert_lvH]; field_simp; ring

theorem starCert_lvH_nonneg : ∀ l : List ((Fin 4 → ℝ) × ℝ), (∀ x ∈ l, (∀ i, 0 ≤ x.1 i) ∧ 0 ≤ x.2 ∧ x.2 ≤ 1) → 0 ≤ starCert_lvH l
  | [], _ => le_rfl
  | (p, u) :: l, hl => by
      obtain ⟨hp, hu, -⟩ := hl (p, u) (by simp)
      have h := starCert_lvH_nonneg l fun x hx => hl x (by simp [hx])
      have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3
      simp only [starCert_lvH, tot]; positivity

theorem starCert_cert_tabOp (hf : formula_st) (hlo : lower_st) (l : List ((Fin 4 → ℝ) × ℝ))
    (hl : ∀ x ∈ l, (∀ i, 0 ≤ x.1 i) ∧ 0 ≤ x.2 ∧ x.2 ≤ 1) (q : Fin 4 → ℝ) (hq : ∀ i, 0 ≤ q i) : Cert (tabOp (starCert_lv l) q) := by
  have hl' : ∀ x ∈ l, ∀ i, 0 ≤ x.1 i := fun x hx => (hl x hx).1
  obtain ⟨A, _, c, D, hc, c1, hH, hO, hF⟩ := starCert_atoms l hl q hq
  have h14 := starCert_tabOp_14 l q hl'
  have hpos : 0 < 1 + tot q + starCert_lvH l := add_pos_of_pos_of_nonneg (tot_pos hq) (starCert_lvH_nonneg l hl)
  have form : ∀ E, QE E (tabOp (starCert_lv l) q) = ∑ x, c x * Psi ((D x).addBundles E) := fun E => by
    rw [← hF]; exact hf l hl' E q hq
  -- moments as means
  have b0 : ∀ s : St ℝ, s.addBundles 0 = s := fun s => by simp only [St.addBundles, Pi.zero_apply, zero_add]
  have hF0 : ∀ F : St ℝ → ℝ, (mean q fun n => valOp (starCert_lv l) F (hub 0 q n)) = ∑ x, c x * F (D x) := fun F => by
    rw [hF]; simp only [b0]
  set T := tabOp (starCert_lv l) q with hT
  generalize 1 + tot q + starCert_lvH l = H at hH h14 hpos
  have hne : ∀ x, (D x).H ≠ 0 := fun x => by rw [hH]; exact hpos.ne'
  have fe : (fun E => QE E T) = fun E => ∑ x, c x * (fun E => Psi ((D x).addBundles E)) E := funext form
  -- (ii) the mean of `R`
  have hcub : ∀ a b c' d : ℝ, 24 * H * (a * d - b * c') * (a * T 12 - b * T 10 - c' * T 11 + d * T 7) =
      24 * H ^ 2 * (a * d - b * c') * (a * (∑ x, c x * (D x).matrixR 3) - b * (∑ x, c x * (D x).matrixR 2)
        - c' * (∑ x, c x * (D x).matrixR 1) + d * ∑ x, c x * (D x).matrixR 0) := by
    intro a b c' d
    have h := starCert_cub_QE T a b c' d
    rw [fe, starCert_cub_sum, h14] at h
    rw [← h]
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [starCert_cub_Psi _ (hne x), hH]; ring
  have m1 := hcub 1 0 0 1
  have m2 := hcub 1 0 0 (-1)
  have m3 := hcub 0 1 1 0
  have m4 := hcub 0 1 (-1) 0
  have r0 : ∑ x, c x * (D x).matrixR 0 = T 7 / H := by
    field_simp; refine mul_left_cancel₀ hpos.ne' ?_; linear_combination (-m1 - m2) / 48
  have r3 : ∑ x, c x * (D x).matrixR 3 = T 12 / H := by
    field_simp; refine mul_left_cancel₀ hpos.ne' ?_; linear_combination (-m1 + m2) / 48
  have r1 : ∑ x, c x * (D x).matrixR 1 = T 11 / H := by
    field_simp; refine mul_left_cancel₀ hpos.ne' ?_; linear_combination (-m3 - m4) / 48
  have r2 : ∑ x, c x * (D x).matrixR 2 = T 10 / H := by
    field_simp; refine mul_left_cancel₀ hpos.ne' ?_; linear_combination (-m3 + m4) / 48
  -- (iii) the mean of `det R`
  have d03 : ∑ x, c x * ((D x).matrixR 0 * (D x).matrixR 3) = T 7 / H * (T 12 / H) := by
    rw [← r0, ← r3, ← hF0 fun s => s.matrixR 0 * s.matrixR 3, ← hF0 fun s => s.matrixR 0, ← hF0 fun s => s.matrixR 3]
    exact starCert_mean_mul starCert_indep_02_13 (fun _ => rfl) (fun _ => rfl) DependsOnTwo_R0 DependsOnTwo_R3 l hl' 0 q hq
  have d12 : ∑ x, c x * ((D x).matrixR 1 * (D x).matrixR 2) = T 11 / H * (T 10 / H) := by
    rw [← r1, ← r2, ← hF0 fun s => s.matrixR 1 * s.matrixR 2, ← hF0 fun s => s.matrixR 1, ← hF0 fun s => s.matrixR 2]
    exact starCert_mean_mul starCert_indep_03_12 (fun _ => rfl) (fun _ => rfl) DependsOnTwo_R1 DependsOnTwo_R2 l hl' 0 q hq
  have hdet : ∑ x, c x * det4 (D x).matrixR = det4 (cr T) / H ^ 2 := by
    simp only [det4, mul_sub, sum_sub_distrib, d03, d12, cr, Matrix.cons_val]; field_simp
  -- (iv) the mean of `det Y`
  have hY : ∑ x, c x * (det4 (D x).crossPart / H ^ 2) = -sg T := by
    have h := starCert_mix_QE T (by rw [h14]; exact hpos.ne')
    rw [fe, starCert_mix_sum, h14] at h
    have e : ∀ x, c x * starCert_mix (fun E => Psi ((D x).addBundles E)) =
        24 * H ^ 2 * (c x * det4 (D x).matrixR) - 8 * H ^ 2 * (c x * (det4 (D x).crossPart / H ^ 2)) := by
      intro x
      have sy : ∀ i j, (D x).marksMatrix j i = (D x).marksMatrix i j := fun i j => by simpa using (hO x).1.apply i j
      rw [starCert_mix_Psi _ (hne x) (sy 0 1) (sy 2 3), hH]; field_simp
    simp only [e, sum_sub_distrib, ← mul_sum, hdet] at h
    have h' : H ^ 2 * ∑ x, c x * (det4 (D x).crossPart / H ^ 2) = H ^ 2 * -sg T := by
      have : 24 * H ^ 2 * (det4 (cr T) / H ^ 2) = 24 * det4 (cr T) := by field_simp
      rw [this] at h; linarith
    exact mul_left_cancel₀ (pow_ne_zero 2 hpos.ne') h'
  refine cert_of_atoms (T := T) (by rw [h14]; exact hpos) c (fun x => (D x).matrixR) (fun x => det4 (D x).crossPart / H ^ 2)
    (fun E x => Psi ((D x).addBundles E)) hc c1 (fun a => ?_) (by rw [h14]; exact hdet) hY form (fun x => ?_)
  · rw [h14]; fin_cases a
    exacts [r0, r1, r2, r3]
  · have h := starCert_lower hlo (D x) (by rw [hH]; exact hpos) (hO x)
    rw [hH] at h; rw [h14]; exact h

/-! ## The tables `starT` -/

/-- The probability that a leaf joins the hub. -/
noncomputable def starCert_lu (x : (Fin 4 → ℝ) × ℝ) : (Fin 4 → ℝ) × ℝ := (x.1, x.2 / (1 + tot x.1 + x.2))

theorem starCert_starT_eq : ∀ l : List ((Fin 4 → ℝ) × ℝ), (∀ x ∈ l, (∀ i, 0 ≤ x.1 i) ∧ 0 ≤ x.2) →
    ∃ c : ℝ, 0 < c ∧ ∀ q, starT l q = c • tabOp (starCert_lv (l.map starCert_lu)) q
  | [], _ => ⟨1, one_pos, fun q => (one_smul ℝ _).symm⟩
  | (p, w) :: l, hl => by
      obtain ⟨hp, hw⟩ := hl (p, w) (by simp)
      obtain ⟨c, hc, h⟩ := starCert_starT_eq l fun x hx => hl x (by simp [hx])
      have hr := tot_pos hp
      have hr' : 0 < 1 + tot p + w := add_pos_of_pos_of_nonneg hr hw
      refine ⟨(1 + tot p + w) * c, mul_pos hr' hc, fun q => ?_⟩
      change tmul (Lam p) (starT l q) + w • starT l (q + p) = ((1 + tot p + w) * c) •
        (((1 - w / (1 + tot p + w)) / (1 + tot p)) • tmul (Lam p) (tabOp (starCert_lv (l.map starCert_lu)) q)
          + (w / (1 + tot p + w)) • tabOp (starCert_lv (l.map starCert_lu)) (q + p))
      rw [h q, h (q + p)]
      have e : tmul (Lam p) (c • tabOp (starCert_lv (l.map starCert_lu)) q) = c • tmul (Lam p) (tabOp (starCert_lv (l.map starCert_lu)) q) := by
        have := tmul_lin (Lam p) (tabOp (starCert_lv (l.map starCert_lu)) q) 0 c 0
        simpa using this
      rw [e]
      funext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring

/-- The tables of stars have certificates. -/
theorem star_cert_pf : star_cert_st := by
  intro hf hlo l q hl hq
  obtain ⟨c, hc, h⟩ := starCert_starT_eq l hl
  rw [h q]
  refine (starCert_cert_tabOp hf hlo (l.map starCert_lu) (fun x hx => ?_) q hq).smul hc
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨hp, hw⟩ := hl y hy
  have hr' : 0 < 1 + tot y.1 + y.2 := add_pos_of_pos_of_nonneg (tot_pos hp) hw
  refine ⟨hp, div_nonneg hw hr'.le, (div_le_one hr').2 ?_⟩
  have := tot_pos hp
  linarith

end Stars
