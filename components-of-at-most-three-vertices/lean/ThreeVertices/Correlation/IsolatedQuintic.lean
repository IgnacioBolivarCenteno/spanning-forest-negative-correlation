import ThreeVertices.GoodTables

/-!
# Tables with terminal 0 isolated

With entry 14 equal to 1, such a table is `ad ![0, 0, 0, e3, e2, e1] (Iz t 0 0 0 1)`, and
`Ph (ad x (Iz t 0 0 0 1)) = 4 x0 x1 x2 (x3 x4 x5 - t (x3 x4 + x3 x5 + x4 x5) - t^2)`; compare equation (10.2). Both sides
are affine in each `x_i`, so 64 values with one free number `t` prove it.
-/

open KGW KGW.PS

namespace Three.CorrelationAux

set_option maxRecDepth 20000

/-- Table with terminal 0 isolated. -/
def Iz (Q E3 E2 E1 D : ℝ) : Tab := ![0, 0, 0, 0, 0, 0, 0, 0, 0, Q, E3, 0, E2, E1, D]

theorem It0 (x0 t : ℝ) : ed0 x0 (Iz t 0 0 0 1) =
    ![t*x0, 0, 0, 0, x0, 0, 0, 0, 0, t, 0, 0, 0, 0, 1] := by
  funext k; fin_cases k <;> simp [ed0, Iz]; ring

theorem It1 (x0 x1 t : ℝ) : ed1 x1 (![t*x0, 0, 0, 0, x0, 0, 0, 0, 0, t, 0, 0, 0, 0, 1] : Tab) =
    ![t*x0 + t*x1, x0*x1, 0, 0, x0, 0, 0, x1, 0, t, 0, 0, 0, 0, 1] := by
  funext k; fin_cases k <;> simp [ed1] <;> ring

theorem It2 (x0 x1 x2 t : ℝ) : ed2 x2 (![t*x0 + t*x1, x0*x1, 0, 0, x0, 0, 0, x1, 0, t, 0, 0, 0, 0, 1] : Tab) =
    ![t*x0 + t*x1 + t*x2 + x0*x1*x2, x0*x1, x0*x2, 0, x0, x1*x2, 0, x1, 0, t, 0, x2, 0, 0, 1] := by
  funext k; fin_cases k <;> simp [ed2] <;> ring

theorem It3 (x0 x1 x2 x3 t : ℝ) : ed3 x3 (![t*x0 + t*x1 + t*x2 + x0*x1*x2, x0*x1, x0*x2, 0, x0, x1*x2, 0, x1, 0, t,
    0, x2, 0, 0, 1] : Tab) =
    ![t*x0 + t*x1 + t*x2 + x0*x1*x2 + x0*x2*x3 + x1*x2*x3, x0*x1 + x0*x3 + x1*x3, x0*x2, 0, x0, x1*x2, 0, x1, x2*x3,
    t, x3, x2, 0, 0, 1] := by
  funext k; fin_cases k <;> simp [ed3] <;> ring

theorem It4 (x0 x1 x2 x3 x4 t : ℝ) : ed4 x4 (![t*x0 + t*x1 + t*x2 + x0*x1*x2 + x0*x2*x3 + x1*x2*x3, x0*x1 + x0*x3 +
    x1*x3, x0*x2, 0, x0, x1*x2, 0, x1, x2*x3, t, x3, x2, 0, 0, 1] : Tab) =
    ![t*x0 + t*x1 + t*x2 + x0*x1*x2 + x0*x1*x4 + x0*x2*x3 + x0*x3*x4 + x1*x2*x3 + x1*x2*x4 + x1*x3*x4 + x2*x3*x4,
    x0*x1 + x0*x3 + x1*x3, x0*x2 + x0*x4 + x2*x4, 0, x0, x1*x2, x1*x4, x1, x2*x3, t + x3*x4, x3, x2, x4, 0, 1] := by
  funext k; fin_cases k <;> simp [ed4] <;> ring

theorem It5 (x0 x1 x2 x3 x4 x5 t : ℝ) : ed5 x5 (![t*x0 + t*x1 + t*x2 + x0*x1*x2 + x0*x1*x4 + x0*x2*x3 + x0*x3*x4 +
    x1*x2*x3 + x1*x2*x4 + x1*x3*x4 + x2*x3*x4, x0*x1 + x0*x3 + x1*x3, x0*x2 + x0*x4 + x2*x4, 0, x0, x1*x2, x1*x4,
    x1, x2*x3, t + x3*x4, x3, x2, x4, 0, 1] : Tab) =
    ![t*x0 + t*x1 + t*x2 + x0*x1*x2 + x0*x1*x4 + x0*x1*x5 + x0*x2*x3 + x0*x2*x5 + x0*x3*x4 + x0*x3*x5 + x0*x4*x5 +
    x1*x2*x3 + x1*x2*x4 + x1*x3*x4 + x1*x3*x5 + x1*x4*x5 + x2*x3*x4 + x2*x3*x5 + x2*x4*x5, x0*x1 + x0*x3 + x1*x3,
    x0*x2 + x0*x4 + x2*x4, x0*x5, x0, x1*x2 + x1*x5 + x2*x5, x1*x4, x1, x2*x3, t + x3*x4 + x3*x5 + x4*x5, x3, x2,
    x4, x5, 1] := by
  funext k; fin_cases k <;> simp [ed5] <;> ring

/-- `Iz t 0 0 0 1` with all six terminal edges. -/
def Vz (x0 x1 x2 x3 x4 x5 t : ℝ) : Tab :=
    ![t*x0 + t*x1 + t*x2 + x0*x1*x2 + x0*x1*x4 + x0*x1*x5 + x0*x2*x3 + x0*x2*x5 + x0*x3*x4 + x0*x3*x5 + x0*x4*x5 +
    x1*x2*x3 + x1*x2*x4 + x1*x3*x4 + x1*x3*x5 + x1*x4*x5 + x2*x3*x4 + x2*x3*x5 + x2*x4*x5, x0*x1 + x0*x3 + x1*x3,
    x0*x2 + x0*x4 + x2*x4, x0*x5, x0, x1*x2 + x1*x5 + x2*x5, x1*x4, x1, x2*x3, t + x3*x4 + x3*x5 + x4*x5, x3, x2,
    x4, x5, 1]

theorem edAll_Iz (x0 x1 x2 x3 x4 x5 t : ℝ) : edAll x0 x1 x2 x3 x4 x5 (Iz t 0 0 0 1) = Vz x0 x1 x2 x3 x4 x5 t := by
  rw [edAll, It0, It1, It2, It3, It4, It5]; rfl

def bz : Bool → ℝ
  | true => 1
  | false => 0

theorem MA_ext {F G : Fn6} (hF : MA F) (hG : MA G)
    (h : ∀ b0 b1 b2 b3 b4 b5 : Bool, F (bz b0) (bz b1) (bz b2) (bz b3) (bz b4) (bz b5)
      = G (bz b0) (bz b1) (bz b2) (bz b3) (bz b4) (bz b5)) :
    ∀ x0 x1 x2 x3 x4 x5 : ℝ, F x0 x1 x2 x3 x4 x5 = G x0 x1 x2 x3 x4 x5 := by
  obtain ⟨f0, f1, f2, f3, f4, f5⟩ := hF
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := hG
  have k5 : ∀ (b0 b1 b2 b3 b4 : Bool) (x5 : ℝ), F (bz b0) (bz b1) (bz b2) (bz b3) (bz b4) x5
      = G (bz b0) (bz b1) (bz b2) (bz b3) (bz b4) x5 := by
    intro b0 b1 b2 b3 b4 x5
    have a := h b0 b1 b2 b3 b4 false; have b := h b0 b1 b2 b3 b4 true
    change F _ _ _ _ _ 0 = G _ _ _ _ _ 0 at a; change F _ _ _ _ _ 1 = G _ _ _ _ _ 1 at b
    rw [f5 _ _ _ _ _ x5, g5 _ _ _ _ _ x5, a, b]
  have k4 : ∀ (b0 b1 b2 b3 : Bool) (x4 x5 : ℝ), F (bz b0) (bz b1) (bz b2) (bz b3) x4 x5
      = G (bz b0) (bz b1) (bz b2) (bz b3) x4 x5 := by
    intro b0 b1 b2 b3 x4 x5
    have a := k5 b0 b1 b2 b3 false x5; have b := k5 b0 b1 b2 b3 true x5
    change F _ _ _ _ 0 _ = G _ _ _ _ 0 _ at a; change F _ _ _ _ 1 _ = G _ _ _ _ 1 _ at b
    rw [f4 _ _ _ _ x4 _, g4 _ _ _ _ x4 _, a, b]
  have k3 : ∀ (b0 b1 b2 : Bool) (x3 x4 x5 : ℝ), F (bz b0) (bz b1) (bz b2) x3 x4 x5
      = G (bz b0) (bz b1) (bz b2) x3 x4 x5 := by
    intro b0 b1 b2 x3 x4 x5
    have a := k4 b0 b1 b2 false x4 x5; have b := k4 b0 b1 b2 true x4 x5
    change F _ _ _ 0 _ _ = G _ _ _ 0 _ _ at a; change F _ _ _ 1 _ _ = G _ _ _ 1 _ _ at b
    rw [f3 _ _ _ x3 _ _, g3 _ _ _ x3 _ _, a, b]
  have k2 : ∀ (b0 b1 : Bool) (x2 x3 x4 x5 : ℝ), F (bz b0) (bz b1) x2 x3 x4 x5 = G (bz b0) (bz b1) x2 x3 x4 x5 := by
    intro b0 b1 x2 x3 x4 x5
    have a := k3 b0 b1 false x3 x4 x5; have b := k3 b0 b1 true x3 x4 x5
    change F _ _ 0 _ _ _ = G _ _ 0 _ _ _ at a; change F _ _ 1 _ _ _ = G _ _ 1 _ _ _ at b
    rw [f2 _ _ x2 _ _ _, g2 _ _ x2 _ _ _, a, b]
  have k1 : ∀ (b0 : Bool) (x1 x2 x3 x4 x5 : ℝ), F (bz b0) x1 x2 x3 x4 x5 = G (bz b0) x1 x2 x3 x4 x5 := by
    intro b0 x1 x2 x3 x4 x5
    have a := k2 b0 false x2 x3 x4 x5; have b := k2 b0 true x2 x3 x4 x5
    change F _ 0 _ _ _ _ = G _ 0 _ _ _ _ at a; change F _ 1 _ _ _ _ = G _ 1 _ _ _ _ at b
    rw [f1 _ x1 _ _ _ _, g1 _ x1 _ _ _ _, a, b]
  intro x0 x1 x2 x3 x4 x5
  have a := k1 false x1 x2 x3 x4 x5; have b := k1 true x1 x2 x3 x4 x5
  change F 0 _ _ _ _ _ = G 0 _ _ _ _ _ at a; change F 1 _ _ _ _ _ = G 1 _ _ _ _ _ at b
  rw [f0 x0 _ _ _ _ _, g0 x0 _ _ _ _ _, a, b]

/-- The value of `Ph`. -/
def Gz (t : ℝ) : Fn6 := fun x0 x1 x2 x3 x4 x5 =>
  4 * (x0 * x1 * x2) * (x3 * x4 * x5 - t * (x3 * x4 + x3 * x5 + x4 * x5) - t ^ 2)

theorem MA_Gz (t : ℝ) : MA (Gz t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x0 x1 x2 x3 x4 x5 <;> simp only [Gz] <;> ring

set_option maxHeartbeats 6000000 in
theorem corner (t : ℝ) (b0 b1 b2 b3 b4 b5 : Bool) :
    Ph (Vz (bz b0) (bz b1) (bz b2) (bz b3) (bz b4) (bz b5) t) = Gz t (bz b0) (bz b1) (bz b2) (bz b3) (bz b4) (bz b5) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
  · simp only [bz, Vz, Gz, Ph, PhiP, Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3,
      Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    ring

theorem Ph_edAll_Iz (x0 x1 x2 x3 x4 x5 t : ℝ) : Ph (edAll x0 x1 x2 x3 x4 x5 (Iz t 0 0 0 1)) = Gz t x0 x1 x2 x3 x4 x5 :=
  MA_ext (MA_Fw (Iz t 0 0 0 1)) (MA_Gz t) (fun b0 b1 b2 b3 b4 b5 => by
    rw [Fw, edAll_Iz]; exact corner t b0 b1 b2 b3 b4 b5) x0 x1 x2 x3 x4 x5

theorem Iz_eq (q e3 e2 e1 : ℝ) : Iz q e3 e2 e1 1 = ad ![0, 0, 0, e3, e2, e1] (Iz (q - (e3 * e2 + e3 * e1 + e2 * e1)) 0 0 0 1) := by
  simp only [ad, Matrix.cons_val]
  rw [edAll_Iz]
  funext k; fin_cases k <;> simp [Iz, Vz]; ring

theorem tri_mono {t a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : 0 ≤ a * b * c - t * (a * b + a * c + b * c) - t ^ 2) :
    0 ≤ (a + d) * b * c - t * ((a + d) * b + (a + d) * c + b * c) - t ^ 2 := by
  have e : (a + d) * b * c - t * ((a + d) * b + (a + d) * c + b * c) - t ^ 2 =
      (a * b * c - t * (a * b + a * c + b * c) - t ^ 2) + d * (b * c - t * (b + c)) := by ring
  have k : 0 ≤ b * c - t * (b + c) := by
    rcases le_or_gt t 0 with ht | ht
    · have := mul_nonneg hb hc
      have := mul_nonneg (neg_nonneg.2 ht) (add_nonneg hb hc)
      linarith
    · have e2 : a * (b * c - t * (b + c)) = (a * b * c - t * (a * b + a * c + b * c) - t ^ 2) + t * (b * c) + t ^ 2 := by
        ring
      have p : 0 < a * (b * c - t * (b + c)) := by
        rw [e2]; have := mul_nonneg ht.le (mul_nonneg hb hc); have := pow_pos ht 2; linarith
      exact (pos_of_mul_pos_right p ha).le
  rw [e]; exact add_nonneg h (mul_nonneg hd k)

theorem good_Iz_one {q e3 e2 e1 : ℝ} (h1 : 0 ≤ e1) (h2 : 0 ≤ e2) (h3 : 0 ≤ e3)
    (h : 0 ≤ e1 * e2 * e3 + q * (e1 * e2 + e1 * e3 + e2 * e3) - q ^ 2) : Good (Iz q e3 e2 e1 1) := by
  rw [good_iff]
  refine ⟨one_pos, fun v hv => ?_⟩
  rw [Iz_eq, ← ad_add]
  set t := q - (e3 * e2 + e3 * e1 + e2 * e1) with ht
  have h' : 0 ≤ e3 * e2 * e1 - t * (e3 * e2 + e3 * e1 + e2 * e1) - t ^ 2 := by
    have : e3 * e2 * e1 - t * (e3 * e2 + e3 * e1 + e2 * e1) - t ^ 2 =
      e1 * e2 * e3 + q * (e1 * e2 + e1 * e3 + e2 * e3) - q ^ 2 := by rw [ht]; ring
    rw [this]; exact h
  have e : Ph (ad (v + ![0, 0, 0, e3, e2, e1]) (Iz t 0 0 0 1)) = Gz t (v 0) (v 1) (v 2) (e3 + v 3) (e2 + v 4) (e1 + v 5) := by
    rw [ad, Ph_edAll_Iz]; simp [add_comm]
  rw [e]
  have k1 := tri_mono h3 h2 h1 (hv 3) h'
  have p3 := add_nonneg h3 (hv 3)
  have p2 := add_nonneg h2 (hv 4)
  generalize e3 + v 3 = a at *
  have k2 : 0 ≤ (e2 + v 4) * a * e1 - t * ((e2 + v 4) * a + (e2 + v 4) * e1 + a * e1) - t ^ 2 :=
    tri_mono h2 p3 h1 (hv 4) (by linarith)
  generalize e2 + v 4 = b at *
  have k3 := tri_mono h1 p3 p2 (hv 5) (by linarith : 0 ≤ e1 * a * b - t * (e1 * a + e1 * b + a * b) - t ^ 2)
  generalize e1 + v 5 = c at *
  unfold Gz
  refine mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (hv 0) (hv 1)) (hv 2))) ?_
  linarith

theorem good_Iz {Q E3 E2 E1 D : ℝ} (hD : 0 < D) (h1 : 0 ≤ E1) (h2 : 0 ≤ E2) (h3 : 0 ≤ E3)
    (h : 0 ≤ E1 * E2 * E3 + Q * (E1 * E2 + E1 * E3 + E2 * E3) - Q ^ 2 * D) : Good (Iz Q E3 E2 E1 D) := by
  have hg : Good (Iz (Q / D) (E3 / D) (E2 / D) (E1 / D) 1) := by
    refine good_Iz_one (div_nonneg h1 hD.le) (div_nonneg h2 hD.le) (div_nonneg h3 hD.le) ?_
    have : E1 / D * (E2 / D) * (E3 / D) + Q / D * (E1 / D * (E2 / D) + E1 / D * (E3 / D) + E2 / D * (E3 / D)) - (Q / D) ^ 2
        = (E1 * E2 * E3 + Q * (E1 * E2 + E1 * E3 + E2 * E3) - Q ^ 2 * D) / D ^ 3 := by field_simp
    rw [this]; exact div_nonneg h (by positivity)
  have e : D • Iz (Q / D) (E3 / D) (E2 / D) (E1 / D) 1 = Iz Q E3 E2 E1 D := by
    funext k; fin_cases k <;> simp [Iz, mul_div_cancel₀ _ hD.ne']
  rw [← e]; exact hg.smul hD

end Three.CorrelationAux
