import ThreeVertices.Hubs.HubStructure
import ThreeVertices.Hubs.EvenPolynomials

/-! # The form of `Ph (TH T a b)` in the square (step 13 of `README.md`) -/

open KGW KGW.PS Finset

namespace Three.HubAux

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-! ## Algebra -/

/-- Even of degree at most 6. -/
def Ev6 (f : ℝ → ℝ → ℝ) : Prop := ∃ k00 k20 k11 k02 k40 k31 k22 k13 k04 k60 k51 k42 k33 k24 k15 k06 : ℝ, ∀ v w,
  f v w = k00 + (k20 * v ^ 2 + k11 * v * w + k02 * w ^ 2)
      + (k40 * v ^ 4 + k31 * v ^ 3 * w + k22 * v ^ 2 * w ^ 2 + k13 * v * w ^ 3 + k04 * w ^ 4)
      + (k60 * v ^ 6 + k51 * v ^ 5 * w + k42 * v ^ 4 * w ^ 2 + k33 * v ^ 3 * w ^ 3 + k24 * v ^ 2 * w ^ 4
        + k15 * v * w ^ 5 + k06 * w ^ 6)

theorem Ev6.sub {f g : ℝ → ℝ → ℝ} (hf : Ev6 f) (hg : Ev6 g) : Ev6 fun v w => f v w - g v w := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, ha⟩ := hf
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, hb⟩ := hg
  exact ⟨a1 - b1, a2 - b2, a3 - b3, a4 - b4, a5 - b5, a6 - b6, a7 - b7, a8 - b8, a9 - b9, a10 - b10, a11 - b11,
    a12 - b12, a13 - b13, a14 - b14, a15 - b15, a16 - b16, fun v w => by show f v w - g v w = _; rw [ha, hb]; ring⟩

theorem Ev6.prod (x0 x1 x2 x3 y0 y1 y2 y3 z0 z1 z2 z3 : ℝ) : Ev6 fun v w =>
    (x0 + x1 * v ^ 2 + x2 * v * w + x3 * w ^ 2) * (y0 + y1 * v ^ 2 + y2 * v * w + y3 * w ^ 2)
      * (z0 + z1 * v ^ 2 + z2 * v * w + z3 * w ^ 2) := by
  exact ⟨x0*y0*z0,
    x0*y0*z1 + x0*y1*z0 + x1*y0*z0,
    x0*y0*z2 + x0*y2*z0 + x2*y0*z0,
    x0*y0*z3 + x0*y3*z0 + x3*y0*z0,
    x0*y1*z1 + x1*y0*z1 + x1*y1*z0,
    x0*y1*z2 + x0*y2*z1 + x1*y0*z2 + x1*y2*z0 + x2*y0*z1 + x2*y1*z0,
    x0*y1*z3 + x0*y2*z2 + x0*y3*z1 + x1*y0*z3 + x1*y3*z0 + x2*y0*z2 + x2*y2*z0 + x3*y0*z1 + x3*y1*z0,
    x0*y2*z3 + x0*y3*z2 + x2*y0*z3 + x2*y3*z0 + x3*y0*z2 + x3*y2*z0,
    x0*y3*z3 + x3*y0*z3 + x3*y3*z0,
    x1*y1*z1,
    x1*y1*z2 + x1*y2*z1 + x2*y1*z1,
    x1*y1*z3 + x1*y2*z2 + x1*y3*z1 + x2*y1*z2 + x2*y2*z1 + x3*y1*z1,
    x1*y2*z3 + x1*y3*z2 + x2*y1*z3 + x2*y2*z2 + x2*y3*z1 + x3*y1*z2 + x3*y2*z1,
    x1*y3*z3 + x2*y2*z3 + x2*y3*z2 + x3*y1*z3 + x3*y2*z2 + x3*y3*z1,
    x2*y3*z3 + x3*y2*z3 + x3*y3*z2,
    x3*y3*z3,
    fun v w => by ring⟩

theorem poly7 {c0 c1 c2 c3 c4 c5 c6 : ℝ}
    (h : ∀ v : ℝ, c0 + c1 * v + c2 * v ^ 2 + c3 * v ^ 3 + c4 * v ^ 4 + c5 * v ^ 5 + c6 * v ^ 6 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0 ∧ c6 = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  have h3 := h 2
  have h4 := h (-2)
  have h5 := h 3
  have h6 := h (-3)
  norm_num at h0 h1 h2 h3 h4 h5 h6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem quot_form {R : ℝ → ℝ → ℝ} (hR : Ev6 R) (h1 : ∀ v, R v (-1 / 2) = 0) (h2 : ∀ w, R (-1 / 2) w = 0) :
    ∃ q0 A B D, ∀ v w, R v w = (1 / 4 - v ^ 2) * (1 / 4 - w ^ 2) * (q0 + A * v ^ 2 + B * v * w + D * w ^ 2) := by
  obtain ⟨k00, k20, k11, k02, k40, k31, k22, k13, k04, k60, k51, k42, k33, k24, k15, k06, hk⟩ := hR
  have e1 := poly7 (c0 := k00 + k02 / 4 + k04 / 16 + k06 / 64) (c1 := -k11 / 2 - k13 / 8 - k15 / 32)
    (c2 := k20 + k22 / 4 + k24 / 16) (c3 := -k31 / 2 - k33 / 8) (c4 := k40 + k42 / 4) (c5 := -k51 / 2) (c6 := k60)
    (fun v => by have := h1 v; rw [hk] at this; linear_combination this)
  have e2 := poly7 (c0 := k00 + k20 / 4 + k40 / 16 + k60 / 64) (c1 := -k11 / 2 - k31 / 8 - k51 / 32)
    (c2 := k02 + k22 / 4 + k42 / 16) (c3 := -k13 / 2 - k33 / 8) (c4 := k04 + k24 / 4) (c5 := -k15 / 2) (c6 := k06)
    (fun w => by have := h2 w; rw [hk] at this; linear_combination this)
  obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := e1
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := e2
  have x60 : k60 = 0 := a6
  have x06 : k06 = 0 := b6
  have x51 : k51 = 0 := by linarith
  have x15 : k15 = 0 := by linarith
  have x40 : k40 = -k42 / 4 := by linarith
  have x04 : k04 = -k24 / 4 := by linarith
  have x31 : k31 = -k33 / 4 := by linarith
  have x13 : k13 = -k33 / 4 := by linarith
  have x11 : k11 = k33 / 16 := by linarith
  have x20 : k20 = -k22 / 4 - k24 / 16 := by linarith
  have x02 : k02 = -k22 / 4 - k42 / 16 := by linarith
  have x00 : k00 = k22 / 16 + (k42 + k24) / 64 := by linarith
  refine ⟨k22 + (k42 + k24) / 4, k42, k33, k24, fun v w => ?_⟩
  rw [hk, x60, x06, x51, x15, x40, x04, x31, x13, x11, x20, x02, x00]; ring

/-- `d_i` and `t` of step 13, in the coordinates `v = x - 1/2`, `w = y - 1/2`. -/
noncomputable def dd (u v : ℝ) : ℝ := (1 / 4 - v ^ 2) / (1 + u)
noncomputable def tt (u u' v w : ℝ) : ℝ := dd u v + dd u' w + (v - w) ^ 2

theorem q_form {u u' q0 A B D : ℝ} (hu : 0 < u) (hu' : 0 < u')
    (h0 : q0 + A * (-1 / 2) ^ 2 + B * (-1 / 2) * (-1 / 2) + D * (-1 / 2) ^ 2 = 0)
    (h1 : q0 + A * (-1 / u - 1 / 2) ^ 2 + B * (-1 / u - 1 / 2) * (-1 / 2) + D * (-1 / 2) ^ 2 = 0)
    (h2 : q0 + A * (-1 / 2) ^ 2 + B * (-1 / 2) * (-1 / u' - 1 / 2) + D * (-1 / u' - 1 / 2) ^ 2 = 0) :
    ∃ l, ∀ v w, q0 + A * v ^ 2 + B * v * w + D * w ^ 2 = l * tt u u' v w := by
  have hv : (1 + u) ≠ 0 := by positivity
  have hv' : (1 + u') ≠ 0 := by positivity
  have e1 : A = -B / 2 * (u / (1 + u)) := by
    have : A * (1 / u ^ 2 + 1 / u) + B / (2 * u) = 0 := by linear_combination h1 - h0
    field_simp at this ⊢
    nlinarith [this]
  have e2 : D = -B / 2 * (u' / (1 + u')) := by
    have : D * (1 / u' ^ 2 + 1 / u') + B / (2 * u') = 0 := by linear_combination h2 - h0
    field_simp at this ⊢
    nlinarith [this]
  have e0 : q0 = -B / 2 * (1 / (1 + u) + 1 / (1 + u')) / 4 := by
    have : q0 = -(A + B + D) / 4 := by linear_combination h0
    rw [this, e1, e2]; field_simp; ring
  refine ⟨-B / 2, fun v w => ?_⟩
  rw [e0, e1, e2, tt, dd, dd]; field_simp; ring

/-! ## Limits -/

theorem eq_at_zero {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ s, s ≠ 0 → f s = g s) : f 0 = g 0 := by
  have := Continuous.ext_on (dense_compl_singleton (0:ℝ)) hf hg (fun s hs => h s hs)
  exact congrFun this 0

/-! ## `Ph` on the square -/

theorem Ph_smul' (c : ℝ) (T : Tab) : Ph (c • T) = c ^ 5 * Ph T := Ph_smul c T

theorem Ph_sw (h_perm : perm_st) (T : Tab) : Ph (sw T) = Ph T := by rw [← sw_eq]; exact (h_perm _ T).1

theorem Ph_iso (h_iso : iso_scale_st) {E D : Tab} (hE : iso0 E = E) (hD : iso0 D = 0) (l m : ℝ) :
    Ph (l • E + m • D) = l ^ 2 * m ^ 3 * Ph (E + D) := by
  have h := h_iso (E + D) l m
  rw [iso0_add, hE, hD, add_zero, add_sub_cancel_left] at h
  exact h

noncomputable def pp (T : Tab) (U U' v w : ℝ) : ℝ :=
  Ph (TH T ![U * (1 / 2 + v), U' * (1 / 2 + w)] ![U * (1 / 2 - v), U' * (1 / 2 - w)])

theorem pp_even (h_perm : perm_st) (T : Tab) (U U' v w : ℝ) : pp T U U' (-v) (-w) = pp T U U' v w := by
  unfold pp
  rw [← Ph_sw h_perm (TH T ![U * (1 / 2 + v), U' * (1 / 2 + w)] ![U * (1 / 2 - v), U' * (1 / 2 - w)]), ← TH_rev]
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]

theorem pp_swap (T : Tab) (U U' v w : ℝ) : pp (sw T) U' U w v = pp T U U' v w := by
  unfold pp; rw [TH_sw]

theorem pp_poly (T : Tab) (U U' : ℝ) : ∃ P : MvPolynomial (Fin 2) ℝ, ∀ v w, MvPolynomial.eval ![v, w] P = pp T U U' v w := by
  have h : IsPoly fun x => Ph (TH T ![U * (1 / 2 + x 0), U' * (1 / 2 + x 1)] ![U * (1 / 2 - x 0), U' * (1 / 2 - x 1)]) := by
    apply IsPoly.ph
    intro k
    simp only [TH_eq]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
      repeat' first
        | with_reducible exact IsPoly.const _
        | with_reducible exact IsPoly.var _
        | with_reducible apply IsPoly.sub
        | with_reducible apply IsPoly.add
        | with_reducible apply IsPoly.mul
  obtain ⟨P, hP⟩ := h
  exact ⟨P, fun v w => by rw [hP]; rfl⟩

theorem pp_line (h_J : J_st) (h_o4 : order_four_st) (T : Tab) (U U' v w : ℝ) :
    ∃ c : Fin 7 → ℝ, ∀ n : ℝ, n ≠ 0 → pp T U U' (n * v) (n * w) = ∑ i, c i * n ^ (6 - (i : ℕ)) := by
  obtain ⟨a9, a8, a10, a12, a13, a14⟩ := dV_anti T U U' (U * v) (U' * w)
  obtain ⟨s9, s8, s10, s12⟩ := dS_symm T U U'
  obtain ⟨c, hc⟩ := h_o4 (dU T U U' (U * v) (U' * w)) (dV T U U' (U * v) (U' * w)) (dS T U U')
    (dU_supp T _ _ _ _) (dV_supp T _ _ _ _) a9 a8 a10 a12 a13 a14 s9 s8 s10 s12
  refine ⟨c, fun n hn => ?_⟩
  have e : TH T ![U * (1 / 2 + n * v), U' * (1 / 2 + n * w)] ![U * (1 / 2 - n * v), U' * (1 / 2 - n * w)] =
      n ^ 2 • (dU T U U' (U * v) (U' * w) + n⁻¹ • dV T U U' (U * v) (U' * w) + n⁻¹ ^ 2 • dS T U U')
        + (n ^ 2 * (U * v * (U' * w) * (T 6 + T 8))) • Jd := by
    have h := TH_dec T U U' (U * v) (U' * w) n
    have e1 : U * (1 / 2 + n * v) = U / 2 + n * (U * v) := by ring
    have e2 : U' * (1 / 2 + n * w) = U' / 2 + n * (U' * w) := by ring
    have e3 : U * (1 / 2 - n * v) = U / 2 - n * (U * v) := by ring
    have e4 : U' * (1 / 2 - n * w) = U' / 2 - n * (U' * w) := by ring
    rw [e1, e2, e3, e4, h, smul_add, smul_add, smul_smul, smul_smul]
    have e5 : n ^ 2 * n⁻¹ = n := by field_simp
    have e6 : n ^ 2 * n⁻¹ ^ 2 = 1 := by field_simp
    rw [e5, e6, one_smul]
    abel
  unfold pp
  rw [e]
  have hJ := h_J (n ^ 2 • (dU T U U' (U * v) (U' * w) + n⁻¹ • dV T U U' (U * v) (U' * w) + n⁻¹ ^ 2 • dS T U U'))
    (n ^ 2 * (U * v * (U' * w) * (T 6 + T 8)))
  rw [show (![-1, 1, 1, -1, 0, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0] : Tab) = Jd from rfl] at hJ
  rw [hJ, Ph_smul', hc, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (i : ℕ) ≤ 6 := by omega
  have e7 : n ^ (6 - (i : ℕ)) = n ^ 6 * n⁻¹ ^ (i : ℕ) := by
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hn), ← pow_add, Nat.sub_add_cancel hi]
  have e8 : (n ^ 2) ^ 5 * n⁻¹ ^ 4 = n ^ 6 := by field_simp
  rw [e7, e8]; ring

theorem pp_ev6 (h_perm : perm_st) (h_J : J_st) (h_o4 : order_four_st) (T : Tab) (U U' : ℝ) : Ev6 (pp T U U') := by
  obtain ⟨k, hk⟩ := even6 (pp_poly T U U') (pp_line h_J h_o4 T U U') (pp_even h_perm T U U')
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hk⟩

attribute [local irreducible] Ph iso0 E0 Xh ed0 TH sw

/-! ## The sides -/

/-- `Ph` at the base table of a side: terminal 1 pendant at the hub 2. -/
theorem Ph_Sa (h_perm : perm_st) (h_iso : iso_scale_st) (T : Tab) (c : ℝ) :
    ∃ B, ∀ b, Ph (Sa T b c) = (1 + c) ^ 2 * c ^ 3 * Ph T + b * B := by
  refine ⟨cE0 (sw (iso0 (sw T) + c • sw T)), fun b => ?_⟩
  unfold Sa
  rw [Ph_ed0, Ph_sw h_perm, ← Ph_sw h_perm T, ← h_iso (sw T) (1 + c) c]
  congr 2
  rw [add_smul, one_smul, smul_sub]; abel

theorem Ph_side (h_iso : iso_scale_st) (T : Tab) (a b c : ℝ) :
    Ph (TH T ![a, 0] ![b, c]) = (1 + a) ^ 2 * a ^ 3 * Ph (Sa T b c) := by
  rw [TH_side, ← h_iso (Sa T b c) (1 + a) a]
  congr 1
  rw [add_smul, one_smul, smul_sub]; abel

noncomputable def cc1 (T : Tab) (U U' : ℝ) : ℝ := (1 + U) ^ 3 * U ^ 3 * Ph (Sa T U U')
noncomputable def cc3 (T : Tab) (U U' : ℝ) : ℝ := (1 + U) ^ 2 * U ^ 3 * ((1 + U') ^ 2 * U' ^ 3 * Ph T)
noncomputable def FF (T : Tab) (U U' v w : ℝ) : ℝ := tt U U' v w * tt U U' v w *
  (cc1 T U U' * dd U v + cc1 (sw T) U' U * dd U' w + cc3 T U U' * (v - w) ^ 2)

theorem FF_swap (h_perm : perm_st) (T : Tab) (U U' v w : ℝ) : FF (sw T) U' U w v = FF T U U' v w := by
  unfold FF tt cc3; rw [sw_sw, Ph_sw h_perm]; ring

theorem FF_ev6 (T : Tab) (U U' : ℝ) : Ev6 (FF T U U') := by
  have h := Ev6.prod ((1 / 4) / (1 + U) + (1 / 4) / (1 + U')) (1 - 1 / (1 + U)) (-2) (1 - 1 / (1 + U'))
    ((1 / 4) / (1 + U) + (1 / 4) / (1 + U')) (1 - 1 / (1 + U)) (-2) (1 - 1 / (1 + U'))
    (cc1 T U U' * (1 / 4) / (1 + U) + cc1 (sw T) U' U * (1 / 4) / (1 + U')) (cc3 T U U' - cc1 T U U' / (1 + U))
    (-2 * cc3 T U U') (cc3 T U U' - cc1 (sw T) U' U / (1 + U'))
  have e : FF T U U' = fun v w => ((1 / 4) / (1 + U) + (1 / 4) / (1 + U') + (1 - 1 / (1 + U)) * v ^ 2 + (-2) * v * w + (1 - 1 / (1 + U')) * w ^ 2)
      * ((1 / 4) / (1 + U) + (1 / 4) / (1 + U') + (1 - 1 / (1 + U)) * v ^ 2 + (-2) * v * w + (1 - 1 / (1 + U')) * w ^ 2)
      * (cc1 T U U' * (1 / 4) / (1 + U) + cc1 (sw T) U' U * (1 / 4) / (1 + U') + (cc3 T U U' - cc1 T U U' / (1 + U)) * v ^ 2
        + (-2 * cc3 T U U') * v * w + (cc3 T U U' - cc1 (sw T) U' U / (1 + U')) * w ^ 2) := by
    funext v w
    unfold FF tt dd; ring
  rw [e]; exact h

theorem pp_side (h_perm : perm_st) (h_iso : iso_scale_st) (T : Tab) {U U' : ℝ} (hU : 0 < U) (v : ℝ) :
    pp T U U' v (-1 / 2) = FF T U U' v (-1 / 2) := by
  obtain ⟨B, hB⟩ := Ph_Sa h_perm h_iso T U'
  unfold pp
  rw [show U' * (1 / 2 + -1 / 2) = 0 by ring, Ph_side h_iso, show U' * (1 / 2 - -1 / 2) = U' by ring, hB]
  unfold FF tt dd cc1 cc3
  rw [hB]
  have : (1 + U) ≠ 0 := by positivity
  field_simp
  ring

attribute [local irreducible] Sa pp FF tt dd cc1 cc3

/-! ## Order 3 at the corner and order 2 at the pole -/

/-- The part of the table with terminal 0 isolated, and the rest divided by `s`, near the corner. -/
noncomputable def cE (T : Tab) (a a' s b c : ℝ) : Tab := (1 + s * a + s * a') • E0 T b c + (s ^ 2 * (a * a')) • iso0 (Xh T b c)
noncomputable def cD (T : Tab) (a a' s b c : ℝ) : Tab := a • (Sa T b c - E0 T b c) + a' • (Sa (sw T) c b - E0 T b c)
  + (s * (a * a')) • (Xh T b c - iso0 (Xh T b c))

theorem corner (h_iso : iso_scale_st) (T : Tab) (a a' s b c : ℝ) :
    Ph (TH T ![s * a, s * a'] ![b, c]) = s ^ 3 * Ph (cE T a a' s b c + cD T a a' s b c) := by
  have hE : iso0 (cE T a a' s b c) = cE T a a' s b c := by
    unfold cE; rw [iso0_add, iso0_smul, iso0_smul, iso0_iso0, iso0_E0]
  have hD : iso0 (cD T a a' s b c) = 0 := by
    unfold cD; rw [iso0_add, iso0_add, iso0_smul, iso0_smul, iso0_smul, iso0_sub, iso0_sub, iso0_sub, iso0_iso0, iso0_E0,
      iso0_Sa, iso0_Sb]; simp
  have h := Ph_iso h_iso hE hD 1 s
  rw [one_pow, one_mul, one_smul] at h
  have e : TH T ![s * a, s * a'] ![b, c] = cE T a a' s b c + s • cD T a a' s b c := by
    rw [TH_split]
    unfold cE cD
    funext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, h]

theorem corner_cont (T : Tab) (a a' : ℝ) {b c : ℝ → ℝ} (hb : Continuous b) (hc : Continuous c) :
    Continuous fun s => Ph (cE T a a' s (b s) (c s) + cD T a a' s (b s) (c s)) := by
  have h1 := E0_cont T hb hc
  have h2 := Sa_cont T hb hc
  have h3 := Sa_cont (sw T) hc hb
  have h4 := Xh_cont T hb hc
  have h5 : Continuous fun s => iso0 (Xh T (b s) (c s)) := by
    have hh : ∀ k, Continuous fun x => Xh T (b x) (c x) k := fun k => (continuous_apply k).comp h4
    apply continuous_pi; intro k; simp only [iso0]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop
  unfold cE cD
  exact continuous_Ph.comp (((Continuous.smul (f := fun s : ℝ => 1 + s * a + s * a') (by fun_prop) h1).add
      (Continuous.smul (f := fun s : ℝ => s ^ 2 * (a * a')) (by fun_prop) h5)).add
    (((Continuous.smul (f := fun _ : ℝ => a) continuous_const (h2.sub h1)).add
      (Continuous.smul (f := fun _ : ℝ => a') continuous_const (h3.sub h1))).add
      (Continuous.smul (f := fun s : ℝ => s * (a * a')) (by fun_prop) (h4.sub h5))))

theorem corner_zero (T : Tab) (a a' b c : ℝ) : cE T a a' 0 b c + cD T a a' 0 b c =
    E0 T b c + a • (Sa T b c - E0 T b c) + a' • (Sa (sw T) c b - E0 T b c) := by
  unfold cE cD; simp; abel

/-- Order 2 at the pole `x = -1/U`, along the second coordinate. -/
theorem pole (h_iso : iso_scale_st) (T : Tab) {U U' : ℝ} (hU : 0 < U) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ s, pp T U U' (-1 / U - 1 / 2) (-1 / 2 + s) = s ^ 2 * g s := by
  have hc : Continuous fun s : ℝ => U' * (1 - s) := by fun_prop
  have hb : Continuous fun _ : ℝ => U + 1 := continuous_const
  refine ⟨fun s => Ph (U' • (E0 T (U + 1) (U' * (1 - s)) - iso0 (Xh T (U + 1) (U' * (1 - s))))
    + ((-1 : ℝ) • (Sa T (U + 1) (U' * (1 - s)) - E0 T (U + 1) (U' * (1 - s)))
      + (s * U') • (Sa (sw T) (U' * (1 - s)) (U + 1) - E0 T (U + 1) (U' * (1 - s)))
      - (s * U') • (Xh T (U + 1) (U' * (1 - s)) - iso0 (Xh T (U + 1) (U' * (1 - s)))))), ?_, fun s => ?_⟩
  · have h1 := E0_cont T hb hc
    have h2 := Sa_cont T hb hc
    have h3 := Sa_cont (sw T) hc hb
    have h4 := Xh_cont T hb hc
    have h5 : Continuous fun s : ℝ => iso0 (Xh T (U + 1) (U' * (1 - s))) := by
      have hh : ∀ k, Continuous fun s : ℝ => Xh T (U + 1) (U' * (1 - s)) k := fun k => (continuous_apply k).comp h4
      apply continuous_pi; intro k; simp only [iso0]
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop
    exact continuous_Ph.comp ((Continuous.smul (f := fun _ : ℝ => U') continuous_const (h1.sub h5)).add
      (((Continuous.smul (f := fun _ : ℝ => (-1 : ℝ)) continuous_const (h2.sub h1)).add
        (Continuous.smul (f := fun s : ℝ => s * U') (by fun_prop) (h3.sub h1))).sub
        (Continuous.smul (f := fun s : ℝ => s * U') (by fun_prop) (h4.sub h5))))
  · have e1 : U * (1 / 2 + (-1 / U - 1 / 2)) = -1 := by field_simp; ring
    have e2 : U * (1 / 2 - (-1 / U - 1 / 2)) = U + 1 := by field_simp; ring
    have e3 : U' * (1 / 2 + (-1 / 2 + s)) = s * U' := by ring
    have e4 : U' * (1 / 2 - (-1 / 2 + s)) = U' * (1 - s) := by ring
    unfold pp
    rw [e1, e2, e3, e4]
    beta_reduce
    generalize U' * (1 - s) = c
    generalize U + 1 = b
    have h := Ph_iso h_iso (E := U' • (E0 T b c - iso0 (Xh T b c)))
      (D := (-1 : ℝ) • (Sa T b c - E0 T b c) + (s * U') • (Sa (sw T) c b - E0 T b c) - (s * U') • (Xh T b c - iso0 (Xh T b c)))
      (by rw [iso0_smul, iso0_sub, iso0_iso0, iso0_E0])
      (by rw [iso0_sub, iso0_add, iso0_smul, iso0_smul, iso0_smul, iso0_sub, iso0_sub, iso0_sub, iso0_iso0, iso0_E0,
            iso0_Sa, iso0_Sb]; simp) s 1
    rw [one_pow, mul_one, one_smul] at h
    have e : TH T ![-1, s * U'] ![b, c] = s • U' • (E0 T b c - iso0 (Xh T b c)) + ((-1 : ℝ) • (Sa T b c - E0 T b c)
        + (s * U') • (Sa (sw T) c b - E0 T b c) - (s * U') • (Xh T b c - iso0 (Xh T b c))) := by
      rw [TH_split]
      funext k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, h]

theorem dd_cont (u : ℝ) {f : ℝ → ℝ} (hf : Continuous f) : Continuous fun s => dd u (f s) := by
  unfold dd; fun_prop

/-- **The form of `Ph` on the square.** -/
theorem pp_form (h_perm : perm_st) (h_J : J_st) (h_iso : iso_scale_st) (h_o4 : order_four_st) (T : Tab) {U U' : ℝ}
    (hU : 0 < U) (hU' : 0 < U') : ∃ c0, ∀ v w, pp T U U' v w = c0 * tt U U' v w * dd U v * dd U' w + FF T U U' v w := by
  have hV : (1 + U) ≠ 0 := by positivity
  have hV' : (1 + U') ≠ 0 := by positivity
  obtain ⟨q0, A, B, D, hq⟩ := quot_form ((pp_ev6 h_perm h_J h_o4 T U U').sub (FF_ev6 T U U'))
    (fun v => by rw [pp_side h_perm h_iso T hU v, sub_self])
    (fun w => by rw [← pp_swap, ← FF_swap h_perm, pp_side h_perm h_iso (sw T) hU' w, sub_self])
  -- order 3 at the corner
  have z0 : q0 + A * (-1 / 2) ^ 2 + B * (-1 / 2) * (-1 / 2) + D * (-1 / 2) ^ 2 = 0 := by
    have hc := corner_cont T U U' (b := fun s => U * (1 - s)) (c := fun s => U' * (1 - s)) (by fun_prop) (by fun_prop)
    have h := eq_at_zero
      (f := fun s : ℝ => (1 - s) ^ 2 * (q0 + A * (-1 / 2 + s) ^ 2 + B * (-1 / 2 + s) * (-1 / 2 + s) + D * (-1 / 2 + s) ^ 2))
      (g := fun s : ℝ => s * (Ph (cE T U U' s (U * (1 - s)) (U' * (1 - s)) + cD T U U' s (U * (1 - s)) (U' * (1 - s)))
        - (1 - s) ^ 3 * (1 / (1 + U) + 1 / (1 + U')) ^ 2 * (cc1 T U U' / (1 + U) + cc1 (sw T) U' U / (1 + U'))))
      (by fun_prop) (continuous_id.mul (hc.sub (by fun_prop))) (fun s hs => by
        have h1 := hq (-1 / 2 + s) (-1 / 2 + s)
        have h2 : pp T U U' (-1 / 2 + s) (-1 / 2 + s) =
            s ^ 3 * Ph (cE T U U' s (U * (1 - s)) (U' * (1 - s)) + cD T U U' s (U * (1 - s)) (U' * (1 - s))) := by
          rw [← corner h_iso]; unfold pp
          rw [show U * (1 / 2 + (-1 / 2 + s)) = s * U by ring, show U' * (1 / 2 + (-1 / 2 + s)) = s * U' by ring,
            show U * (1 / 2 - (-1 / 2 + s)) = U * (1 - s) by ring, show U' * (1 / 2 - (-1 / 2 + s)) = U' * (1 - s) by ring]
        have h3 : FF T U U' (-1 / 2 + s) (-1 / 2 + s) = s ^ 3 * ((1 - s) ^ 3 * (1 / (1 + U) + 1 / (1 + U')) ^ 2 *
            (cc1 T U U' / (1 + U) + cc1 (sw T) U' U / (1 + U'))) := by
          unfold FF tt dd; ring
        rw [h2, h3] at h1
        have hs2 : s ^ 2 ≠ 0 := pow_ne_zero _ hs
        apply mul_left_cancel₀ hs2
        linear_combination -h1)
    simpa using h
  have pq : ∀ (T : Tab) (U U' : ℝ), 0 < U → 0 < U' → ∀ q0 A B D : ℝ,
      (∀ v w, pp T U U' v w - FF T U U' v w = (1 / 4 - v ^ 2) * (1 / 4 - w ^ 2) * (q0 + A * v ^ 2 + B * v * w + D * w ^ 2)) →
      q0 + A * (-1 / U - 1 / 2) ^ 2 + B * (-1 / U - 1 / 2) * (-1 / 2) + D * (-1 / 2) ^ 2 = 0 := by
    intro T U U' hU hU' q0 A B D hq
    obtain ⟨g, hg, hg2⟩ := pole h_iso T (U' := U') hU
    have hV : (1 + U) ≠ 0 := by positivity
    have hV' : (1 + U') ≠ 0 := by positivity
    have h := eq_at_zero
      (f := fun s : ℝ => -((1 + U) / U ^ 2) * (1 - s) * (q0 + A * (-1 / U - 1 / 2) ^ 2 + B * (-1 / U - 1 / 2) * (-1 / 2 + s) + D * (-1 / 2 + s) ^ 2))
      (g := fun s : ℝ => s * (g s - ((1 - s) / (1 + U') + 2 / U + s) ^ 2 *
        (cc1 T U U' * dd U (-1 / U - 1 / 2) + cc1 (sw T) U' U * dd U' (-1 / 2 + s) + cc3 T U U' * ((-1 / U - 1 / 2) - (-1 / 2 + s)) ^ 2)))
      (by fun_prop) (by have := dd_cont U' (f := fun s => -1 / 2 + s) (by fun_prop); fun_prop) (fun s hs => by
        have h1 := hq (-1 / U - 1 / 2) (-1 / 2 + s)
        rw [hg2] at h1
        have ht : tt U U' (-1 / U - 1 / 2) (-1 / 2 + s) = s * ((1 - s) / (1 + U') + 2 / U + s) := by
          unfold tt dd; field_simp; ring
        have h3 : FF T U U' (-1 / U - 1 / 2) (-1 / 2 + s) = s ^ 2 * (((1 - s) / (1 + U') + 2 / U + s) ^ 2 *
            (cc1 T U U' * dd U (-1 / U - 1 / 2) + cc1 (sw T) U' U * dd U' (-1 / 2 + s) + cc3 T U U' * ((-1 / U - 1 / 2) - (-1 / 2 + s)) ^ 2)) := by
          unfold FF; rw [ht]; ring
        rw [h3] at h1
        have e : (1 / 4 - (-1 / U - 1 / 2) ^ 2) = -((1 + U) / U ^ 2) := by field_simp; ring
        rw [e] at h1
        apply mul_left_cancel₀ hs
        linear_combination -h1)
    have h' : -((1 + U) / U ^ 2) * (q0 + A * (-1 / U - 1 / 2) ^ 2 + B * (-1 / U - 1 / 2) * (-1 / 2) + D * (-1 / 2) ^ 2) = 0 := by
      simpa using h
    exact (mul_eq_zero.1 h').resolve_left (neg_ne_zero.2 (by positivity))
  have z1 := pq T U U' hU hU' q0 A B D hq
  have z2 := pq (sw T) U' U hU' hU q0 D B A (fun v w => by
    rw [pp_swap, FF_swap h_perm, hq]; ring)
  obtain ⟨l, hl⟩ := q_form hU hU' z0 z1 (by linear_combination z2)
  refine ⟨l * ((1 + U) * (1 + U')), fun v w => ?_⟩
  have h := hq v w
  rw [hl] at h
  rw [← sub_eq_iff_eq_add, h]
  unfold dd; field_simp

end Three.HubAux
