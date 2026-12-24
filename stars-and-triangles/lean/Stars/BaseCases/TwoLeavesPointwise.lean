import Stars.BaseCases.TwoLeavesLists

/-!
# The base identity with two leaves, pointwise in the marks

Pointwise in the marks the coefficient of `u² v²` is a difference of squares of the brackets (`top2`); its mean is compared
with the left side monomial by monomial in the bundles and the hub spokes (`twoLeaves_coeff_j`, in the files `TwoLeavesPart..`).
-/

open KGW
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- `Psi` at a hub with two leaves. -/
theorem psi2 (E q k a b n m : Fin 4 → ℝ) (u v : ℝ) {t1 t2 b1 b2 : ℝ}
    (h1 : t1 = (1 - u) / (1 + tot a)) (h2 : t2 = (1 - v) / (1 + tot b))
    (k1 : b1 = u * (1 - u) / (1 + tot a)) (k2 : b2 = v * (1 - v) / (1 + tot b)) :
    Psi (((hub E q k).shift a u n).shift b v m) =
    ((1 + tot q + u * tot a + v * tot b) * (det4 E + t1 * ka E n n + t2 * ka E m m + t1 * t2 * (dx n m * dy n m))
        + (ka E k k + u * (ka E k n + ka E n k) + v * (ka E k m + ka E m k) + u ^ 2 * ka E n n + v ^ 2 * ka E m m
            + u * v * (ka E n m + ka E m n) + t1 * ((dx k n - v * dx n m) * (dy k n - v * dy n m))
            + t2 * ((dx k m + u * dx n m) * (dy k m + u * dy n m)))
        + b1 * (ka E n n + t2 * (dx n m * dy n m)) + b2 * (ka E m m + t1 * (dx n m * dy n m))) ^ 2
      + b1 * (ka E k n - ka E n k + v * (ka E m n - ka E n m)
          + t2 * ((dx k m + u * dx n m) * dy n m - dx n m * (dy k m + u * dy n m))) ^ 2
      + b2 * (ka E k m - ka E m k + u * (ka E n m - ka E m n)
          + t1 * (dx n m * (dy k n - v * dy n m) - (dx k n - v * dx n m) * dy n m)) ^ 2
      + b1 * b2 * (ka E n m - ka E m n) ^ 2 := by
  have e : ((hub E q k).shift a u n).shift b v m =
      ⟨fun i => E i + t1 * cross n i + t2 * cross m i, 1 + tot q + u * tot a + v * tot b,
        fun i => k i + u * n i + v * m i,
        fun i j => b1 * (n i * n j) + b2 * (m i * m j) + 0 * ((0 : Fin 4 → ℝ) i * (0 : Fin 4 → ℝ) j)⟩ := by
    subst h1 h2 k1 k2
    simp only [hub, St.shift, St.mk.injEq, true_and]
    funext i j; ring
  have hk : ∀ x y : Fin 4 → ℝ, ka (fun i => E i + t1 * cross n i + t2 * cross m i) x y =
      ka E x y + t1 * (dx x n * dy y n) + t2 * (dx x m * dy y m) := by
    intro x y; simp only [ka, dx, dy, cross, Matrix.cons_val]; ring
  have hd : det4 (fun i => E i + t1 * cross n i + t2 * cross m i) =
      det4 E + t1 * ka E n n + t2 * ka E m m + t1 * t2 * (dx n m * dy n m) := by
    simp only [det4, ka, dx, dy, cross, Matrix.cons_val]; ring
  have hl : ∀ y : Fin 4 → ℝ, ka E (fun i => k i + u * n i + v * m i) y = ka E k y + u * ka E n y + v * ka E m y :=
      by
    intro y; simp only [ka]; ring
  have hr : ∀ y : Fin 4 → ℝ, ka E y (fun i => k i + u * n i + v * m i) = ka E y k + u * ka E y n + v * ka E y m :=
      by
    intro y; simp only [ka]; ring
  have hx : ∀ y : Fin 4 → ℝ, dx (fun i => k i + u * n i + v * m i) y = dx k y + u * dx n y + v * dx m y := by
    intro y; simp only [dx]; ring
  have hy : ∀ y : Fin 4 → ℝ, dy (fun i => k i + u * n i + v * m i) y = dy k y + u * dy n y + v * dy m y := by
    intro y; simp only [dy]; ring
  have xa : dx m n = -dx n m := by simp only [dx]; ring
  have ya : dy m n = -dy n m := by simp only [dy]; ring
  have x0 : ∀ x : Fin 4 → ℝ, dx x x = 0 := by intro x; simp only [dx]; ring
  have y0 : ∀ x : Fin 4 → ℝ, dy x x = 0 := by intro x; simp only [dy]; ring
  rw [e, Psi_rk, hd]
  simp only [hk, hl, hr, hx, hy, x0, y0, xa, ya]
  ring

/-- The coefficient of `u² v²`, as a list. -/
theorem top2 (E q k n m : Fin 4 → ℝ) {a b : Fin 4 → ℝ} (ha : 1 + tot a ≠ 0) (hb : 1 + tot b ≠ 0)
    {G : ℝ → ℝ → ℝ} (hG : ∀ u v, G u v = Psi (((hub E q k).shift a u n).shift b v m)) :
    ((G 2 2 - 2 * G 2 1 + G 2 0) / 2 - 2 * ((G 1 2 - 2 * G 1 1 + G 1 0) / 2) + (G 0 2 - 2 * G 0 1 + G 0 0) / 2) / 2
      =
    ((((1 + tot a) * (1 + tot b) * (ka E n m + ka E m n) - (1 + tot b - 1) * (1 + tot b) * ka E n n
        - (1 + tot a - 1) * (1 + tot a) * ka E m m + (1 + tot q - (1 + tot a) - (1 + tot b)) * (dx n m * dy n m)
        + (1 + tot b) * (dx k n * dy n m + dx n m * dy k n) - (1 + tot a) * (dx k m * dy n m + dx n m * dy k m)) ^ 2
      + (1 + tot a) * (1 + tot b) * (ka E n m - ka E m n) ^ 2
      - (1 + tot a) * ((1 + tot b) * (ka E n m - ka E m n) + (dx k m * dy n m - dx n m * dy k m)) ^ 2
      - (1 + tot b) * ((1 + tot a) * (ka E n m - ka E m n) + (dx k n * dy n m - dx n m * dy k n)) ^ 2))
      / ((1 + tot a) * (1 + tot b)) ^ 2 := by
  have hG' := fun u v => (hG u v).trans (psi2 E q k a b n m u v rfl rfl rfl rfl)
  simp only [hG']
  clear hG' hG
  obtain ⟨r, hr⟩ : ∃ r, r = 1 + tot a := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 1 + tot b := ⟨_, rfl⟩
  have hr' : tot a = r - 1 := by rw [hr]; ring
  have hs' : tot b = s - 1 := by rw [hs]; ring
  rw [← hr] at ha ⊢
  rw [← hs] at hb ⊢
  rw [hr', hs']
  generalize dx n m = x
  generalize dx k n = x1
  generalize dx k m = x2
  generalize dy n m = y
  generalize dy k n = y1
  generalize dy k m = y2
  generalize ka E k k = k00
  generalize ka E k n = k01
  generalize ka E n k = k10
  generalize ka E k m = k02
  generalize ka E m k = k20
  generalize ka E n n = k11
  generalize ka E m m = k22
  generalize ka E n m = k12
  generalize ka E m n = k21
  generalize det4 E = D
  generalize tot q = Q
  field_simp
  ring

theorem twoLeavesRight_eq (E k n m : Fin 4 → ℝ) (w r s : ℝ) :
    (r * s * (ka E n m + ka E m n) - (s - 1) * s * ka E n n
        - (r - 1) * r * ka E m m + w * (dx n m * dy n m)
        + s * (dx k n * dy n m + dx n m * dy k n) - r * (dx k m * dy n m + dx n m * dy k m)) ^ 2
      + r * s * (ka E n m - ka E m n) ^ 2
      - r * (s * (ka E n m - ka E m n) + (dx k m * dy n m - dx n m * dy k m)) ^ 2
      - s * (r * (ka E n m - ka E m n) + (dx k n * dy n m - dx n m * dy k n)) ^ 2 = evv (twoLeavesRight E k w r s) n m := by
  simp only [twoLeavesRight, evv, ev, pw, ka, dx, dy, twoLeavesMonos_0, twoLeavesMonos_1, twoLeavesMonos_2, twoLeavesMonos_3, twoLeavesMonos_4, twoLeavesMonos_5, twoLeavesMonos_6, twoLeavesMonos_7, twoLeavesMonos_8, twoLeavesMonos_9, twoLeavesMonos_10, twoLeavesMonos_11,
      twoLeavesMonos_12, twoLeavesMonos_13, twoLeavesMonos_14, twoLeavesMonos_15, twoLeavesMonos_16, twoLeavesMonos_17, twoLeavesMonos_18, twoLeavesMonos_19, twoLeavesMonos_20, twoLeavesMonos_21, twoLeavesMonos_22, twoLeavesMonos_23, twoLeavesMonos_24, twoLeavesMonos_25, twoLeavesMonos_26,
      twoLeavesMonos_27, twoLeavesMonos_28, twoLeavesMonos_29, twoLeavesMonos_30, twoLeavesMonos_31, twoLeavesMonos_32, twoLeavesMonos_33, twoLeavesMonos_34, twoLeavesMonos_35, twoLeavesMonos_36, twoLeavesMonos_37, twoLeavesMonos_38, twoLeavesMonos_39, twoLeavesMonos_40, twoLeavesMonos_41,
      twoLeavesMonos_42, twoLeavesMonos_43, twoLeavesMonos_44]
  ring

theorem mean_quad4 {q : Fin 4 → ℝ} (hq : ∀ i, 0 ≤ q i) (c c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 : ℝ) :
    (mean q fun k => c + c0 * (k 0) + c1 * (k 1) + c2 * (k 2) + c3 * (k 3) + c4 * (k 0 ^ 2) + c5 * (k 0 * k 1) + c6
      * (k 0 * k 2) + c7 * (k 0 * k 3) + c8 * (k 1 ^ 2) + c9 * (k 1 * k 2) + c10 * (k 1 * k 3) + c11 * (k 2 ^ 2) +
      c12 * (k 2 * k 3) + c13 * (k 3 ^ 2)) =
      c + c0 * (q 0) + c1 * (q 1) + c2 * (q 2) + c3 * (q 3) + c4 * ((q 0 ^ 2 + q 0)) + c5 * (q 0 * q 1) + c6 * (q 0
      * q 2) + c7 * (q 0 * q 3) + c8 * ((q 1 ^ 2 + q 1)) + c9 * (q 1 * q 2) + c10 * (q 1 * q 3) + c11 * ((q 2 ^ 2 +
      q 2)) + c12 * (q 2 * q 3) + c13 * ((q 3 ^ 2 + q 3)) := by
  have h0 : 1 + q 0 ≠ 0 := by have := hq 0; positivity
  have h1 : 1 + q 1 ≠ 0 := by have := hq 1; positivity
  have h2 : 1 + q 2 ≠ 0 := by have := hq 2; positivity
  have h3 : 1 + q 3 ≠ 0 := by have := hq 3; positivity
  simp only [mean, mean1, Matrix.cons_val]
  field_simp
  ring

/-- The mean over the marks at the hub. -/
theorem twoLeaves_hub {q : Fin 4 → ℝ} (hq : ∀ i, 0 ≤ q i) (E a b : Fin 4 → ℝ) (w r s : ℝ) {g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
      g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29 g30 g31 g32 g33 g34 g35 g36 g37
      g38 g39 g40 g41 g42 g43 g44 : ℝ}
    (h0 : mv (twoLeavesMonos_0 r s) a b = g0) (h1 : mv (twoLeavesMonos_1 r s) a b = g1) (h2 : mv (twoLeavesMonos_2 r s) a b = g2) (h3 : mv (twoLeavesMonos_3 r s) a
      b = g3) (h4 : mv (twoLeavesMonos_4 r s) a b = g4) (h5 : mv (twoLeavesMonos_5 r s) a b = g5) (h6 : mv (twoLeavesMonos_6 r s) a b = g6) (h7 : mv
      (twoLeavesMonos_7 r s) a b = g7) (h8 : mv (twoLeavesMonos_8 r s) a b = g8) (h9 : mv (twoLeavesMonos_9 r s) a b = g9) (h10 : mv (twoLeavesMonos_10 r s) a b =
      g10) (h11 : mv (twoLeavesMonos_11 r s) a b = g11) (h12 : mv (twoLeavesMonos_12 r s) a b = g12) (h13 : mv (twoLeavesMonos_13 r s) a b = g13) (h14
      : mv (twoLeavesMonos_14 r s) a b = g14) (h15 : mv (twoLeavesMonos_15 r s) a b = g15) (h16 : mv (twoLeavesMonos_16 r s) a b = g16) (h17 : mv
      (twoLeavesMonos_17 r s) a b = g17) (h18 : mv (twoLeavesMonos_18 r s) a b = g18) (h19 : mv (twoLeavesMonos_19 r s) a b = g19) (h20 : mv (twoLeavesMonos_20 r
      s) a b = g20) (h21 : mv (twoLeavesMonos_21 r s) a b = g21) (h22 : mv (twoLeavesMonos_22 r s) a b = g22) (h23 : mv (twoLeavesMonos_23 r s) a b =
      g23) (h24 : mv (twoLeavesMonos_24 r s) a b = g24) (h25 : mv (twoLeavesMonos_25 r s) a b = g25) (h26 : mv (twoLeavesMonos_26 r s) a b = g26) (h27
      : mv (twoLeavesMonos_27 r s) a b = g27) (h28 : mv (twoLeavesMonos_28 r s) a b = g28) (h29 : mv (twoLeavesMonos_29 r s) a b = g29) (h30 : mv
      (twoLeavesMonos_30 r s) a b = g30) (h31 : mv (twoLeavesMonos_31 r s) a b = g31) (h32 : mv (twoLeavesMonos_32 r s) a b = g32) (h33 : mv (twoLeavesMonos_33 r
      s) a b = g33) (h34 : mv (twoLeavesMonos_34 r s) a b = g34) (h35 : mv (twoLeavesMonos_35 r s) a b = g35) (h36 : mv (twoLeavesMonos_36 r s) a b =
      g36) (h37 : mv (twoLeavesMonos_37 r s) a b = g37) (h38 : mv (twoLeavesMonos_38 r s) a b = g38) (h39 : mv (twoLeavesMonos_39 r s) a b = g39) (h40
      : mv (twoLeavesMonos_40 r s) a b = g40) (h41 : mv (twoLeavesMonos_41 r s) a b = g41) (h42 : mv (twoLeavesMonos_42 r s) a b = g42) (h43 : mv
      (twoLeavesMonos_43 r s) a b = g43) (h44 : mv (twoLeavesMonos_44 r s) a b = g44) :
    (mean q fun k => mvv (twoLeavesRight E k w r s) a b) =
      (E 0 ^ 2 * g0 + E 0 * E 1 * g1 + E 0 * E 2 * g2 + E 0 * E 3 * g3 + E 0 * w * g4 + E 1 ^ 2 * g9 + E 1 * E 2 *
      g10 + E 1 * E 3 * g11 + E 1 * w * g12 + E 2 ^ 2 * g17 + E 2 * E 3 * g18 + E 2 * w * g19 + E 3 ^ 2 * g24 + E 3
      * w * g25 + w ^ 2 * g30) * (1) + (E 0 * g5 + E 1 * g13 + E 2 * g20 + E 3 * g26 + w * g31) * (q 0) + (E 0 * g6
      + E 1 * g14 + E 2 * g21 + E 3 * g27 + w * g32) * (q 1) + (E 0 * g7 + E 1 * g15 + E 2 * g22 + E 3 * g28 + w *
      g33) * (q 2) + (E 0 * g8 + E 1 * g16 + E 2 * g23 + E 3 * g29 + w * g34) * (q 3) + (1 * g35) * ((q 0 ^ 2 + q
      0)) + (1 * g36) * (q 0 * q 1) + (1 * g37) * (q 0 * q 2) + (1 * g38) * (q 0 * q 3) + (1 * g39) * ((q 1 ^ 2 + q
      1)) + (1 * g40) * (q 1 * q 2) + (1 * g41) * (q 1 * q 3) + (1 * g42) * ((q 2 ^ 2 + q 2)) + (1 * g43) * (q 2 *
      q 3) + (1 * g44) * ((q 3 ^ 2 + q 3)) := by
  have e : ∀ k : Fin 4 → ℝ, mvv (twoLeavesRight E k w r s) a b =
      (E 0 ^ 2 * g0 + E 0 * E 1 * g1 + E 0 * E 2 * g2 + E 0 * E 3 * g3 + E 0 * w * g4 + E 1 ^ 2 * g9 + E 1 * E 2 *
      g10 + E 1 * E 3 * g11 + E 1 * w * g12 + E 2 ^ 2 * g17 + E 2 * E 3 * g18 + E 2 * w * g19 + E 3 ^ 2 * g24 + E 3
      * w * g25 + w ^ 2 * g30) + (E 0 * g5 + E 1 * g13 + E 2 * g20 + E 3 * g26 + w * g31) * (k 0) + (E 0 * g6 + E 1
      * g14 + E 2 * g21 + E 3 * g27 + w * g32) * (k 1) + (E 0 * g7 + E 1 * g15 + E 2 * g22 + E 3 * g28 + w * g33) *
      (k 2) + (E 0 * g8 + E 1 * g16 + E 2 * g23 + E 3 * g29 + w * g34) * (k 3) + (1 * g35) * (k 0 ^ 2) + (1 * g36)
      * (k 0 * k 1) + (1 * g37) * (k 0 * k 2) + (1 * g38) * (k 0 * k 3) + (1 * g39) * (k 1 ^ 2) + (1 * g40) * (k 1
      * k 2) + (1 * g41) * (k 1 * k 3) + (1 * g42) * (k 2 ^ 2) + (1 * g43) * (k 2 * k 3) + (1 * g44) * (k 3 ^ 2) :=
      by
    intro k
    simp only [twoLeavesRight, mvv, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41,
      h42, h43, h44]
    ring
  simp only [e]
  rw [mean_quad4 hq]
  ring

theorem twoLeaves_left (E a b q : Fin 4 → ℝ) : QE E (Z2 a b q) =
    E 0 ^ 2 * coeffLeft_0 a b + E 0 * E 1 * coeffLeft_1 a b + E 0 * E 2 * coeffLeft_2 a b + E 0 * E 3 * coeffLeft_3 a b + E 0 * q 0 * coeffLeft_4 a b
      + E 0 * q 1 * coeffLeft_5 a b + E 0 * q 2 * coeffLeft_6 a b + E 0 * q 3 * coeffLeft_7 a b + E 0 * coeffLeft_8 a b + E 1 ^ 2 * coeffLeft_9 a b +
      E 1 * E 2 * coeffLeft_10 a b + E 1 * E 3 * coeffLeft_11 a b + E 1 * q 0 * coeffLeft_12 a b + E 1 * q 1 * coeffLeft_13 a b + E 1 * q 2 *
      coeffLeft_14 a b + E 1 * q 3 * coeffLeft_15 a b + E 1 * coeffLeft_16 a b + E 2 ^ 2 * coeffLeft_17 a b + E 2 * E 3 * coeffLeft_18 a b + E 2 * q 0
      * coeffLeft_19 a b + E 2 * q 1 * coeffLeft_20 a b + E 2 * q 2 * coeffLeft_21 a b + E 2 * q 3 * coeffLeft_22 a b + E 2 * coeffLeft_23 a b + E 3 ^
      2 * coeffLeft_24 a b + E 3 * q 0 * coeffLeft_25 a b + E 3 * q 1 * coeffLeft_26 a b + E 3 * q 2 * coeffLeft_27 a b + E 3 * q 3 * coeffLeft_28 a b
      + E 3 * coeffLeft_29 a b + q 0 ^ 2 * coeffLeft_30 a b + q 0 * q 1 * coeffLeft_31 a b + q 0 * q 2 * coeffLeft_32 a b + q 0 * q 3 * coeffLeft_33 a
      b + q 0 * coeffLeft_34 a b + q 1 ^ 2 * coeffLeft_35 a b + q 1 * q 2 * coeffLeft_36 a b + q 1 * q 3 * coeffLeft_37 a b + q 1 * coeffLeft_38 a b +
      q 2 ^ 2 * coeffLeft_39 a b + q 2 * q 3 * coeffLeft_40 a b + q 2 * coeffLeft_41 a b + q 3 ^ 2 * coeffLeft_42 a b + q 3 * coeffLeft_43 a b + 1 *
      coeffLeft_44 a b := by
  simp only [QE, det4, Z2, Matrix.cons_val, coeffLeft_0, coeffLeft_1, coeffLeft_2, coeffLeft_3, coeffLeft_4, coeffLeft_5, coeffLeft_6, coeffLeft_7, coeffLeft_8, coeffLeft_9, coeffLeft_10,
      coeffLeft_11, coeffLeft_12, coeffLeft_13, coeffLeft_14, coeffLeft_15, coeffLeft_16, coeffLeft_17, coeffLeft_18, coeffLeft_19, coeffLeft_20, coeffLeft_21, coeffLeft_22, coeffLeft_23, coeffLeft_24, coeffLeft_25,
      coeffLeft_26, coeffLeft_27, coeffLeft_28, coeffLeft_29, coeffLeft_30, coeffLeft_31, coeffLeft_32, coeffLeft_33, coeffLeft_34, coeffLeft_35, coeffLeft_36, coeffLeft_37, coeffLeft_38, coeffLeft_39, coeffLeft_40,
      coeffLeft_41, coeffLeft_42, coeffLeft_43, coeffLeft_44, cp_0, cq_0, ce_0, cf_0, cg_0, ch_0, ca_0, cb_0, cc_0, cd_0, cn_0, cx_0, cx_1,
      cx_2, cx_3, cx_4, cy_0, cy_1, cy_2, cy_3, cy_4, cs_0, cs_1, cs_2, cs_3, cs_4, ct_0, ct_1, ct_2, ct_3, ct_4,
      cu_0, cu_1, cu_2, cu_3, cu_4, cv_0, cv_1, cv_2, cv_3, cv_4, cw_0, cw_1, cw_2, cw_3, cw_4, cz_0, cz_1, cz_2,
      cz_3, cz_4, cr_0, cr_1, cr_2, cr_3, cr_4, cr_5, cr_6, cr_7, cr_8, cr_9, cr_10]
  ring

end Stars
