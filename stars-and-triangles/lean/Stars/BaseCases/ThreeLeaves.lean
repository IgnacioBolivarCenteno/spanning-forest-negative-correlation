import Stars.BaseCases.TwoLeavesTable
import Stars.BaseCases.FourLeaves

/-!
# The base identity with three leaves

Both sides are free of the bundles and of the hub spokes. Pointwise in the marks the right side is
`(X·BX) (Y·BY)` by Lagrange's identity, where `X`, `Y` are cross products over the three leaves of the marks at 0, 1 and at 2, 3,
and `B = r rᵀ - diag r`. The two factors have different marks, and the left side is a product of two sums of entries.
-/

open KGW
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-! ## Right side -/

theorem V.eq_const {n : ℕ} {F : St ℝ → ℝ} (h : V n F) (hn : n = 1) : ∀ s s', F s = F s' := by
  induction h with
  | zero n => intro s s'; rfl
  | const n c => intro s s'; rfl
  | N i h _ => intro s s'; simp only [h.eq_zero (by omega), mul_zero]
  | H h _ => intro s s'; simp only [h.eq_zero (by omega), mul_zero]
  | h i h _ => intro s s'; simp only [h.eq_zero (by omega), mul_zero]
  | B i j _ _ => omega
  | add _ _ h1 h2 => intro s s'; simp only [h1 hn s s', h2 hn s s']

/-- The state 0. -/
noncomputable def st0 : St ℝ := ⟨fun _ => 0, 0, fun _ => 0, fun _ _ => 0⟩

theorem psi3 (a b c n1 n2 n3 : Fin 4 → ℝ) (u v w : ℝ) {t1 t2 t3 b1 b2 b3 : ℝ}
    (h1 : t1 = (1 - u) / (1 + tot a)) (h2 : t2 = (1 - v) / (1 + tot b)) (h3 : t3 = (1 - w) / (1 + tot c))
    (k1 : b1 = u * (1 - u) / (1 + tot a)) (k2 : b2 = v * (1 - v) / (1 + tot b)) (k3 : b3 = w * (1 - w) / (1 + tot
      c)) :
    Psi (((st0.shift a u n1).shift b v n2).shift c w n3) =
    ((u * tot a + v * tot b + w * tot c) * (t1 * t2 * (dx n1 n2 * dy n1 n2) + t1 * t3 * (dx n1 n3 * dy n1 n3)
          + t2 * t3 * (dx n2 n3 * dy n2 n3))
        + (t1 * ((v * dx n1 n2 + w * dx n1 n3) * (v * dy n1 n2 + w * dy n1 n3))
          + t2 * ((u * dx n1 n2 - w * dx n2 n3) * (u * dy n1 n2 - w * dy n2 n3))
          + t3 * ((u * dx n1 n3 + v * dx n2 n3) * (u * dy n1 n3 + v * dy n2 n3)))
        + b1 * (t2 * (dx n1 n2 * dy n1 n2) + t3 * (dx n1 n3 * dy n1 n3))
        + b2 * (t1 * (dx n1 n2 * dy n1 n2) + t3 * (dx n2 n3 * dy n2 n3))
        + b3 * (t1 * (dx n1 n3 * dy n1 n3) + t2 * (dx n2 n3 * dy n2 n3))) ^ 2
      + b1 * (t2 * ((u * dx n1 n2 - w * dx n2 n3) * dy n1 n2 - dx n1 n2 * (u * dy n1 n2 - w * dy n2 n3))
          + t3 * ((u * dx n1 n3 + v * dx n2 n3) * dy n1 n3 - dx n1 n3 * (u * dy n1 n3 + v * dy n2 n3))) ^ 2
      + b2 * (t1 * ((v * dx n1 n2 + w * dx n1 n3) * dy n1 n2 - dx n1 n2 * (v * dy n1 n2 + w * dy n1 n3))
          + t3 * ((u * dx n1 n3 + v * dx n2 n3) * dy n2 n3 - dx n2 n3 * (u * dy n1 n3 + v * dy n2 n3))) ^ 2
      + b3 * (t1 * ((v * dx n1 n2 + w * dx n1 n3) * dy n1 n3 - dx n1 n3 * (v * dy n1 n2 + w * dy n1 n3))
          + t2 * (-(u * dx n1 n2 - w * dx n2 n3) * dy n2 n3 + dx n2 n3 * (u * dy n1 n2 - w * dy n2 n3))) ^ 2
      + b1 * b2 * (t3 * (dx n1 n3 * dy n2 n3 - dx n2 n3 * dy n1 n3)) ^ 2
      + b1 * b3 * (t2 * (dx n1 n2 * dy n2 n3 - dx n2 n3 * dy n1 n2)) ^ 2
      + b2 * b3 * (t1 * (dx n1 n2 * dy n1 n3 - dx n1 n3 * dy n1 n2)) ^ 2 := by
  have e : ((st0.shift a u n1).shift b v n2).shift c w n3 =
      ⟨fun i => t1 * cross n1 i + t2 * cross n2 i + t3 * cross n3 i, u * tot a + v * tot b + w * tot c,
        fun i => u * n1 i + v * n2 i + w * n3 i,
        fun i j => b1 * (n1 i * n1 j) + b2 * (n2 i * n2 j) + b3 * (n3 i * n3 j)⟩ := by
    subst h1 h2 h3 k1 k2 k3
    simp only [st0, St.shift, St.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext i; ring
    · ring
    · funext i; ring
    · funext i j; ring
  have hk : ∀ x y : Fin 4 → ℝ, ka (fun i => t1 * cross n1 i + t2 * cross n2 i + t3 * cross n3 i) x y =
      t1 * (dx x n1 * dy y n1) + t2 * (dx x n2 * dy y n2) + t3 * (dx x n3 * dy y n3) := by
    intro x y; simp only [ka, dx, dy, cross, Matrix.cons_val]; ring
  have hd : det4 (fun i => t1 * cross n1 i + t2 * cross n2 i + t3 * cross n3 i) =
      t1 * t2 * (dx n1 n2 * dy n1 n2) + t1 * t3 * (dx n1 n3 * dy n1 n3) + t2 * t3 * (dx n2 n3 * dy n2 n3) := by
    simp only [det4, dx, dy, cross, Matrix.cons_val]; ring
  have hx : ∀ y : Fin 4 → ℝ, dx (fun i => u * n1 i + v * n2 i + w * n3 i) y = u * dx n1 y + v * dx n2 y + w * dx n3
      y := by
    intro y; simp only [dx]; ring
  have hy : ∀ y : Fin 4 → ℝ, dy (fun i => u * n1 i + v * n2 i + w * n3 i) y = u * dy n1 y + v * dy n2 y + w * dy n3
      y := by
    intro y; simp only [dy]; ring
  have xa : ∀ x y : Fin 4 → ℝ, dx x y = -dx y x := by intro x y; simp only [dx]; ring
  have ya : ∀ x y : Fin 4 → ℝ, dy x y = -dy y x := by intro x y; simp only [dy]; ring
  have x0 : ∀ x : Fin 4 → ℝ, dx x x = 0 := by intro x; simp only [dx]; ring
  have y0 : ∀ x : Fin 4 → ℝ, dy x x = 0 := by intro x; simp only [dy]; ring
  rw [e, Psi_rk, hd]
  simp only [hk, hx, hy, x0, y0]
  rw [xa n2 n1, xa n3 n1, xa n3 n2, ya n2 n1, ya n3 n1, ya n3 n2]
  ring

/-- One factor of the right side: a quadratic form in the cross product of the marks `(x_i)`, `(y_i)`. -/
def FX (r1 r2 r3 x1 y1 x2 y2 x3 y3 : ℝ) : ℝ :=
  (r1 * (x2 * y3 - y2 * x3) - r2 * (x1 * y3 - y1 * x3) + r3 * (x1 * y2 - y1 * x2)) ^ 2
    - r1 * (x2 * y3 - y2 * x3) ^ 2 - r2 * (x1 * y3 - y1 * x3) ^ 2 - r3 * (x1 * y2 - y1 * x2) ^ 2

theorem top3 {a b c : Fin 4 → ℝ} (ha : 1 + tot a ≠ 0) (hb : 1 + tot b ≠ 0) (hc : 1 + tot c ≠ 0) (n1 n2 n3 : Fin 4 →
      ℝ)
    {G : ℝ → ℝ → ℝ → ℝ} (hG : ∀ u v w, G u v w = Psi (((st0.shift a u n1).shift b v n2).shift c w n3)) :
    (((G 2 2 2 - 2 * G 2 2 1 + G 2 2 0) / 2 - 2 * ((G 2 1 2 - 2 * G 2 1 1 + G 2 1 0) / 2) + (G 2 0 2 - 2 * G 2 0 1
      + G 2 0 0) / 2) / 2
      - 2 * (((G 1 2 2 - 2 * G 1 2 1 + G 1 2 0) / 2 - 2 * ((G 1 1 2 - 2 * G 1 1 1 + G 1 1 0) / 2) + (G 1 0 2 - 2 *
      G 1 0 1 + G 1 0 0) / 2) / 2)
      + ((G 0 2 2 - 2 * G 0 2 1 + G 0 2 0) / 2 - 2 * ((G 0 1 2 - 2 * G 0 1 1 + G 0 1 0) / 2) + (G 0 0 2 - 2 * G 0 0
      1 + G 0 0 0) / 2) / 2) / 2 =
    FX (1 + tot a) (1 + tot b) (1 + tot c) (n1 0) (n1 1) (n2 0) (n2 1) (n3 0) (n3 1) *
      FX (1 + tot a) (1 + tot b) (1 + tot c) (n1 2) (n1 3) (n2 2) (n2 3) (n3 2) (n3 3)
      / ((1 + tot a) * (1 + tot b) * (1 + tot c)) ^ 2 := by
  have eX : FX (1 + tot a) (1 + tot b) (1 + tot c) (n1 0) (n1 1) (n2 0) (n2 1) (n3 0) (n3 1) =
      ((1 + tot a) * dx n2 n3 - (1 + tot b) * dx n1 n3 + (1 + tot c) * dx n1 n2) ^ 2
        - (1 + tot a) * dx n2 n3 ^ 2 - (1 + tot b) * dx n1 n3 ^ 2 - (1 + tot c) * dx n1 n2 ^ 2 := by
    simp only [FX, dx]
  have eY : FX (1 + tot a) (1 + tot b) (1 + tot c) (n1 2) (n1 3) (n2 2) (n2 3) (n3 2) (n3 3) =
      ((1 + tot a) * dy n2 n3 - (1 + tot b) * dy n1 n3 + (1 + tot c) * dy n1 n2) ^ 2
        - (1 + tot a) * dy n2 n3 ^ 2 - (1 + tot b) * dy n1 n3 ^ 2 - (1 + tot c) * dy n1 n2 ^ 2 := by
    simp only [FX, dy]
  rw [eX, eY]
  have hG' := fun u v w => (hG u v w).trans (psi3 a b c n1 n2 n3 u v w rfl rfl rfl rfl rfl rfl)
  simp only [hG']
  obtain ⟨r, hr⟩ : ∃ r, r = 1 + tot a := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 1 + tot b := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 1 + tot c := ⟨_, rfl⟩
  have hr' : tot a = r - 1 := by rw [hr]; ring
  have hs' : tot b = s - 1 := by rw [hs]; ring
  have ht' : tot c = t - 1 := by rw [ht]; ring
  rw [← hr] at ha ⊢
  rw [← hs] at hb ⊢
  rw [← ht] at hc ⊢
  rw [hr', hs', ht']
  clear hG' hG eX eY
  generalize dx n1 n2 = x3
  generalize dx n1 n3 = x2
  generalize dx n2 n3 = x1
  generalize dy n1 n2 = y3
  generalize dy n1 n3 = y2
  generalize dy n2 n3 = y1
  field_simp
  ring

/-! ## The mean -/

noncomputable def mx (p q : ℝ) (f : ℝ → ℝ → ℝ) : ℝ := mean1 p fun x => mean1 q fun y => f x y

theorem mean_split (p : Fin 4 → ℝ) (f g : ℝ → ℝ → ℝ) :
    (mean p fun n => f (n 0) (n 1) * g (n 2) (n 3)) = mx (p 0) (p 1) f * mx (p 2) (p 3) g := by
  simp only [mean, mx, mean1, div_eq_mul_inv, Matrix.cons_val]; ring

noncomputable def M3 (r1 r2 r3 a0 a1 b0 b1 c0 c1 : ℝ) : ℝ :=
  mx a0 a1 fun x y => mx b0 b1 fun x' y' => mx c0 c1 fun x'' y'' => FX r1 r2 r3 x y x' y' x'' y''

theorem poly_mean3 (a b c : Fin 4 → ℝ) (r1 r2 r3 : ℝ) :
    (mean a fun n1 => mean b fun n2 => mean c fun n3 => FX r1 r2 r3 (n1 0) (n1 1) (n2 0) (n2 1) (n3 0) (n3 1) *
      FX r1 r2 r3 (n1 2) (n1 3) (n2 2) (n2 3) (n3 2) (n3 3)) =
    M3 r1 r2 r3 (a 0) (a 1) (b 0) (b 1) (c 0) (c 1) * M3 r1 r2 r3 (a 2) (a 3) (b 2) (b 3) (c 2) (c 3) := by
  have s3 := fun n1 n2 : Fin 4 → ℝ => mean_split c (fun x y => FX r1 r2 r3 (n1 0) (n1 1) (n2 0) (n2 1) x y)
    (fun x y => FX r1 r2 r3 (n1 2) (n1 3) (n2 2) (n2 3) x y)
  have s2 := fun n1 : Fin 4 → ℝ => mean_split b (fun x' y' => mx (c 0) (c 1) fun x y => FX r1 r2 r3 (n1 0) (n1 1)
      x' y' x y)
    (fun x' y' => mx (c 2) (c 3) fun x y => FX r1 r2 r3 (n1 2) (n1 3) x' y' x y)
  have s1 := mean_split a (fun x'' y'' => mx (b 0) (b 1) fun x' y' => mx (c 0) (c 1) fun x y => FX r1 r2 r3 x'' y''
      x' y' x y)
    (fun x'' y'' => mx (b 2) (b 3) fun x' y' => mx (c 2) (c 3) fun x y => FX r1 r2 r3 x'' y'' x' y' x y)
  simp only [s3, s2, s1, M3]

noncomputable def threeLeavesLeft (r1 r2 r3 : ℝ) : List Mono :=
   [(r1 ^ 2 - r1, (.z, .z, .z, .t), (.t, .z, .z, .z)),
    (- 2 * r1 ^ 2 + 2 * r1, (.z, .z, .o, .o), (.o, .o, .z, .z)),
    (r1 ^ 2 - r1, (.z, .z, .t, .z), (.z, .t, .z, .z)),
    (- 2 * r1 * r2, (.z, .o, .z, .o), (.t, .z, .z, .z)),
    (2 * r1 * r2, (.z, .o, .o, .z), (.o, .o, .z, .z)),
    (2 * r1 * r3, (.z, .o, .o, .o), (.o, .z, .z, .z)),
    (- 2 * r1 * r3, (.z, .o, .t, .z), (.z, .o, .z, .z)),
    (r2 ^ 2 - r2, (.z, .t, .z, .z), (.t, .z, .z, .z)),
    (- 2 * r2 * r3, (.z, .t, .o, .z), (.o, .z, .z, .z)),
    (r3 ^ 2 - r3, (.z, .t, .t, .z), (.z, .z, .z, .z)),
    (2 * r1 * r2, (.o, .z, .z, .o), (.o, .o, .z, .z)),
    (- 2 * r1 * r3, (.o, .z, .z, .t), (.o, .z, .z, .z)),
    (- 2 * r1 * r2, (.o, .z, .o, .z), (.z, .t, .z, .z)),
    (2 * r1 * r3, (.o, .z, .o, .o), (.z, .o, .z, .z)),
    (- 2 * r2 ^ 2 + 2 * r2, (.o, .o, .z, .z), (.o, .o, .z, .z)),
    (2 * r2 * r3, (.o, .o, .z, .o), (.o, .z, .z, .z)),
    (2 * r2 * r3, (.o, .o, .o, .z), (.z, .o, .z, .z)),
    (- 2 * r3 ^ 2 + 2 * r3, (.o, .o, .o, .o), (.z, .z, .z, .z)),
    (r2 ^ 2 - r2, (.t, .z, .z, .z), (.z, .t, .z, .z)),
    (- 2 * r2 * r3, (.t, .z, .z, .o), (.z, .o, .z, .z)),
    (r3 ^ 2 - r3, (.t, .z, .z, .t), (.z, .z, .z, .z))]

theorem mean1_zero (f : ℝ → ℝ) : mean1 0 f = f 0 := by simp [mean1]

theorem M3_eq (r1 r2 r3 : ℝ) {a0 a1 b0 b1 c0 c1 : ℝ} (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ b0) (h3 : 0 ≤ b1)
    (h4 : 0 ≤ c0) (h5 : 0 ≤ c1) : M3 r1 r2 r3 a0 a1 b0 b1 c0 c1 = mv (threeLeavesLeft r1 r2 r3) ![a0, a1, b0, b1] ![c0, c1, 0,
      0] := by
  have hp : ∀ i, 0 ≤ ![a0, a1, b0, b1] i := by intro i; fin_cases i <;> simpa
  have hq : ∀ i, 0 ≤ ![c0, c1, 0, 0] i := by intro i; fin_cases i <;> simp [h4, h5]
  have e : ∀ n m : Fin 4 → ℝ, ev (threeLeavesLeft r1 r2 r3) n m = FX r1 r2 r3 (n 0) (n 1) (n 2) (n 3) (m 0) (m 1) := by
    intro n m; simp only [threeLeavesLeft, ev, pw, FX]; ring
  rw [← mean_ev hp hq]
  simp only [e, mean, Matrix.cons_val, mean1_zero, M3, mx]

/-! ## Left side -/

/-- Table of three `top`s, times the three factors `1 + tot`. -/
noncomputable def Z3 (a b c q : Fin 4 → ℝ) : Three.Tab := (1 + tot a) • Z2 b c (q + a) - tmul (Lam a) (Z2 b c q)

theorem tabOp3 {a b c : Fin 4 → ℝ} (ha : 1 + tot a ≠ 0) (hb : 1 + tot b ≠ 0) (hc : 1 + tot c ≠ 0) (q : Fin 4 → ℝ) :
    tabOp [Op.top a, Op.top b, Op.top c] q = (1 / ((1 + tot a) * (1 + tot b) * (1 + tot c))) • Z3 a b c q := by
  change tabOp [Op.top b, Op.top c] (q + a) - (1 / (1 + tot a)) • tmul (Lam a) (tabOp [Op.top b, Op.top c] q) = _
  rw [tabOp2 hb hc, tabOp2 hb hc, Z3, tmul_smul_right, smul_sub, smul_smul, smul_smul,
    show 1 / ((1 + tot a) * (1 + tot b) * (1 + tot c)) * (1 + tot a) = 1 / ((1 + tot b) * (1 + tot c)) by
      field_simp,
    show 1 / (1 + tot a) * (1 / ((1 + tot b) * (1 + tot c))) = 1 / ((1 + tot a) * (1 + tot b) * (1 + tot c)) by
      field_simp]

theorem QE_top {T : Three.Tab} (E : Fin 4 → ℝ) (h14 : T 14 = 0) (h4 : T 4 = 0) (h7 : T 7 = 0) (h10 : T 10 = 0)
    (h11 : T 11 = 0) (h12 : T 12 = 0) (h13 : T 13 = 0) :
    QE E T = (T 1 + T 2 + T 6 + T 8) * (T 5 + T 9 + T 6 + T 8) := by
  simp only [QE, h14, h4, h7, h10, h11, h12, h13]; ring

theorem Z3_14 (a b c q : Fin 4 → ℝ) : Z3 a b c q 14 = 0 := by
  rw [Z3, Three.tmul_eq]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Z2, Lam, tot, Matrix.cons_val, y0_0, y0_1,
      y0_2, y0_3, y0_4, y0_5, y0_6, y0_7, y0_8, y0_9, y0_10, y1_0, y1_1, y1_2, y1_3, y1_4, y2_0, y2_1, y2_2, y2_3,
      y2_4, y3_0, y3_1, y3_2, y3_3, y3_4, y4_0, y5_0, y5_1, y5_2, y5_3, y5_4, y6_0, y6_1, y6_2, y6_3, y6_4, y7_0,
      y8_0, y8_1, y8_2, y8_3, y8_4, y9_0, y9_1, y9_2, y9_3, y9_4, y10_0, y11_0, y12_0, y13_0]
  ring

theorem Z3_4 (a b c q : Fin 4 → ℝ) : Z3 a b c q 4 = 0 := by
  rw [Z3, Three.tmul_eq]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Z2, Lam, tot, Matrix.cons_val, y0_0, y0_1,
      y0_2, y0_3, y0_4, y0_5, y0_6, y0_7, y0_8, y0_9, y0_10, y1_0, y1_1, y1_2, y1_3, y1_4, y2_0, y2_1, y2_2, y2_3,
      y2_4, y3_0, y3_1, y3_2, y3_3, y3_4, y4_0, y5_0, y5_1, y5_2, y5_3, y5_4, y6_0, y6_1, y6_2, y6_3, y6_4, y7_0,
      y8_0, y8_1, y8_2, y8_3, y8_4, y9_0, y9_1, y9_2, y9_3, y9_4, y10_0, y11_0, y12_0, y13_0]
  ring

theorem Z3_7 (a b c q : Fin 4 → ℝ) : Z3 a b c q 7 = 0 := by
  rw [Z3, Three.tmul_eq]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Z2, Lam, tot, Matrix.cons_val, y0_0, y0_1,
      y0_2, y0_3, y0_4, y0_5, y0_6, y0_7, y0_8, y0_9, y0_10, y1_0, y1_1, y1_2, y1_3, y1_4, y2_0, y2_1, y2_2, y2_3,
      y2_4, y3_0, y3_1, y3_2, y3_3, y3_4, y4_0, y5_0, y5_1, y5_2, y5_3, y5_4, y6_0, y6_1, y6_2, y6_3, y6_4, y7_0,
      y8_0, y8_1, y8_2, y8_3, y8_4, y9_0, y9_1, y9_2, y9_3, y9_4, y10_0, y11_0, y12_0, y13_0]
  ring

theorem Z3_10 (a b c q : Fin 4 → ℝ) : Z3 a b c q 10 = 0 := by
  rw [Z3, Three.tmul_eq]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Z2, Lam, tot, Matrix.cons_val, y0_0, y0_1,
      y0_2, y0_3, y0_4, y0_5, y0_6, y0_7, y0_8, y0_9, y0_10, y1_0, y1_1, y1_2, y1_3, y1_4, y2_0, y2_1, y2_2, y2_3,
      y2_4, y3_0, y3_1, y3_2, y3_3, y3_4, y4_0, y5_0, y5_1, y5_2, y5_3, y5_4, y6_0, y6_1, y6_2, y6_3, y6_4, y7_0,
      y8_0, y8_1, y8_2, y8_3, y8_4, y9_0, y9_1, y9_2, y9_3, y9_4, y10_0, y11_0, y12_0, y13_0]
  ring

theorem Z3_11 (a b c q : Fin 4 → ℝ) : Z3 a b c q 11 = 0 := by
  rw [Z3, Three.tmul_eq]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Z2, Lam, tot, Matrix.cons_val, y0_0, y0_1,
      y0_2, y0_3, y0_4, y0_5, y0_6, y0_7, y0_8, y0_9, y0_10, y1_0, y1_1, y1_2, y1_3, y1_4, y2_0, y2_1, y2_2, y2_3,
      y2_4, y3_0, y3_1, y3_2, y3_3, y3_4, y4_0, y5_0, y5_1, y5_2, y5_3, y5_4, y6_0, y6_1, y6_2, y6_3, y6_4, y7_0,
      y8_0, y8_1, y8_2, y8_3, y8_4, y9_0, y9_1, y9_2, y9_3, y9_4, y10_0, y11_0, y12_0, y13_0]
  ring

theorem Z3_12 (a b c q : Fin 4 → ℝ) : Z3 a b c q 12 = 0 := by
  rw [Z3, Three.tmul_eq]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Z2, Lam, tot, Matrix.cons_val, y0_0, y0_1,
      y0_2, y0_3, y0_4, y0_5, y0_6, y0_7, y0_8, y0_9, y0_10, y1_0, y1_1, y1_2, y1_3, y1_4, y2_0, y2_1, y2_2, y2_3,
      y2_4, y3_0, y3_1, y3_2, y3_3, y3_4, y4_0, y5_0, y5_1, y5_2, y5_3, y5_4, y6_0, y6_1, y6_2, y6_3, y6_4, y7_0,
      y8_0, y8_1, y8_2, y8_3, y8_4, y9_0, y9_1, y9_2, y9_3, y9_4, y10_0, y11_0, y12_0, y13_0]
  ring

theorem Z3_13 (a b c q : Fin 4 → ℝ) : Z3 a b c q 13 = 0 := by
  rw [Z3, Three.tmul_eq]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Z2, Lam, tot, Matrix.cons_val, y0_0, y0_1,
      y0_2, y0_3, y0_4, y0_5, y0_6, y0_7, y0_8, y0_9, y0_10, y1_0, y1_1, y1_2, y1_3, y1_4, y2_0, y2_1, y2_2, y2_3,
      y2_4, y3_0, y3_1, y3_2, y3_3, y3_4, y4_0, y5_0, y5_1, y5_2, y5_3, y5_4, y6_0, y6_1, y6_2, y6_3, y6_4, y7_0,
      y8_0, y8_1, y8_2, y8_3, y8_4, y9_0, y9_1, y9_2, y9_3, y9_4, y10_0, y11_0, y12_0, y13_0]
  ring

theorem Z3_al (a b c q : Fin 4 → ℝ) : Z3 a b c q 1 + Z3 a b c q 2 + Z3 a b c q 6 + Z3 a b c q 8 =
    mv (threeLeavesLeft (1 + tot a) (1 + tot b) (1 + tot c)) ![a 0, a 1, b 0, b 1] ![c 0, c 1, 0, 0] := by
  rw [Z3, Three.tmul_eq]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Z2, Lam, tot, Matrix.cons_val, threeLeavesLeft, mv, mo,
      y0_0, y0_1, y0_2, y0_3, y0_4, y0_5, y0_6, y0_7, y0_8, y0_9, y0_10, y1_0, y1_1, y1_2, y1_3, y1_4, y2_0, y2_1,
      y2_2, y2_3, y2_4, y3_0, y3_1, y3_2, y3_3, y3_4, y4_0, y5_0, y5_1, y5_2, y5_3, y5_4, y6_0, y6_1, y6_2, y6_3,
      y6_4, y7_0, y8_0, y8_1, y8_2, y8_3, y8_4, y9_0, y9_1, y9_2, y9_3, y9_4, y10_0, y11_0, y12_0, y13_0]
  ring

theorem Z3_be (a b c q : Fin 4 → ℝ) : Z3 a b c q 5 + Z3 a b c q 9 + Z3 a b c q 6 + Z3 a b c q 8 =
    mv (threeLeavesLeft (1 + tot a) (1 + tot b) (1 + tot c)) ![a 2, a 3, b 2, b 3] ![c 2, c 3, 0, 0] := by
  rw [Z3, Three.tmul_eq]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Z2, Lam, tot, Matrix.cons_val, threeLeavesLeft, mv, mo,
      y0_0, y0_1, y0_2, y0_3, y0_4, y0_5, y0_6, y0_7, y0_8, y0_9, y0_10, y1_0, y1_1, y1_2, y1_3, y1_4, y2_0, y2_1,
      y2_2, y2_3, y2_4, y3_0, y3_1, y3_2, y3_3, y3_4, y4_0, y5_0, y5_1, y5_2, y5_3, y5_4, y6_0, y6_1, y6_2, y6_3,
      y6_4, y7_0, y8_0, y8_1, y8_2, y8_3, y8_4, y9_0, y9_1, y9_2, y9_3, y9_4, y10_0, y11_0, y12_0, y13_0]
  ring

theorem base3_pf : base3_st := by
  intro a b c pa pb pc E q hq
  have ha := one_tot_ne pa
  have hb := one_tot_ne pb
  have hc := one_tot_ne pc
  have w := weight_tops V_Psi [a, b, c]
  have h : ∀ s, valOp ([a, b, c].map Op.top) Psi s = valOp ([a, b, c].map Op.top) Psi st0 := fun s => w.eq_const
      rfl s st0
  have h' : valOp ([a, b, c].map Op.top) Psi st0 = (mean a fun n1 => mean b fun n2 => mean c fun n3 =>
      FX (1 + tot a) (1 + tot b) (1 + tot c) (n1 0) (n1 1) (n2 0) (n2 1) (n3 0) (n3 1) *
      FX (1 + tot a) (1 + tot b) (1 + tot c) (n1 2) (n1 3) (n2 2) (n2 3) (n3 2) (n3 3)
      / ((1 + tot a) * (1 + tot b) * (1 + tot c)) ^ 2) := by
    simp only [List.map_cons, List.map_nil, valOp, poly_mean_sd]
    refine congrArg _ (funext fun n1 => congrArg _ (funext fun n2 => congrArg _ (funext fun n3 => ?_)))
    exact top3 ha hb hc n1 n2 n3 (G := fun u v w => Psi (((st0.shift a u n1).shift b v n2).shift c w n3)) fun _ _ _
      => rfl
  simp only [rhs, h, mean_const hq]
  rw [h']
  simp only [mean_div]
  rw [poly_mean3, M3_eq _ _ _ (pa 0) (pa 1) (pb 0) (pb 1) (pc 0) (pc 1), M3_eq _ _ _ (pa 2) (pa 3) (pb 2) (pb 3)
      (pc 2) (pc 3)]
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, tabOp3 ha hb hc, poly_QE_smul,
    QE_top E (Z3_14 a b c q) (Z3_4 a b c q) (Z3_7 a b c q) (Z3_10 a b c q) (Z3_11 a b c q) (Z3_12 a b c q) (Z3_13 a
      b c q),
    Z3_al, Z3_be]
  field_simp

end Stars
