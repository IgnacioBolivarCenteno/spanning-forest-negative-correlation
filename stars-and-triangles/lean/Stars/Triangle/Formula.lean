import Stars.Triangle.Definitions
import Stars.StarFormula.Induction

/-!
# The triangle formula from the star formula with two leaves

`x = r 2`, `y = r 1`, `z = r 0` are the weights of the edges 01, 02, 12 and `m = xy + yz + zx`. Both sides are linear
combinations of the 14 functions `1, x, y, z, x², y², z², xy, xz, yz, xm, ym, zm, m²` (`TriType`): the left side because `QE`
is a quadratic form and the table is `T0 + x T1 + y T2 + z T3 + m T4`, the right side pointwise in the marks. Two such
functions that agree whenever one of the weights is 0 are equal, and for a weight 0 the triangle is a path, that is, a star
with two leaves. For a path the right side of the star formula is a sum of four squares (`triFormula_sos`).
-/

open KGW Finset
namespace Stars

set_option maxHeartbeats 1000000

/-! ## The 14 functions of the weights -/

/-- The combination of the 14 functions with coefficients `c`. -/
def triFormula_ev (c : Fin 14 → ℝ) (x y z : ℝ) : ℝ :=
  c 0 + c 1 * x + c 2 * y + c 3 * z + c 4 * x ^ 2 + c 5 * y ^ 2 + c 6 * z ^ 2 + c 7 * (x * y) + c 8 * (x * z) + c 9 * (y * z)
    + c 10 * (x * (x * y + y * z + z * x)) + c 11 * (y * (x * y + y * z + z * x)) + c 12 * (z * (x * y + y * z + z * x))
    + c 13 * (x * y + y * z + z * x) ^ 2

def TriType (f : ℝ → ℝ → ℝ → ℝ) : Prop := ∃ c : Fin 14 → ℝ, ∀ x y z, f x y z = triFormula_ev c x y z

theorem triFormula_nine (a b c d e f g h k : ℝ) (H : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
    a + b * x + c * y + d * x ^ 2 + e * y ^ 2 + f * (x * y) + g * (x ^ 2 * y) + h * (x * y ^ 2) + k * (x ^ 2 * y ^ 2) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 ∧ k = 0 := by
  have h00 := H 0 0 (by norm_num) (by norm_num)
  have h10 := H 1 0 (by norm_num) (by norm_num)
  have h20 := H 2 0 (by norm_num) (by norm_num)
  have h01 := H 0 1 (by norm_num) (by norm_num)
  have h02 := H 0 2 (by norm_num) (by norm_num)
  have h11 := H 1 1 (by norm_num) (by norm_num)
  have h12 := H 1 2 (by norm_num) (by norm_num)
  have h21 := H 2 1 (by norm_num) (by norm_num)
  have h22 := H 2 2 (by norm_num) (by norm_num)
  norm_num at h00 h10 h20 h01 h02 h11 h12 h21 h22
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Two functions of this type that agree when one of the weights is 0 are equal. -/
theorem triFormula_eq_of_paths {f g : ℝ → ℝ → ℝ → ℝ} (hf : TriType f) (hg : TriType g)
    (h1 : ∀ x y, 0 ≤ x → 0 ≤ y → f x y 0 = g x y 0) (h2 : ∀ x z, 0 ≤ x → 0 ≤ z → f x 0 z = g x 0 z)
    (h3 : ∀ y z, 0 ≤ y → 0 ≤ z → f 0 y z = g 0 y z) (x y z : ℝ) : f x y z = g x y z := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  simp only [hc, hd, triFormula_ev] at h1 h2 h3 ⊢
  obtain ⟨a0, a1, a2, a4, a5, a7, a10, a11, a13⟩ := triFormula_nine (c 0 - d 0) (c 1 - d 1) (c 2 - d 2) (c 4 - d 4) (c 5 - d 5)
    (c 7 - d 7) (c 10 - d 10) (c 11 - d 11) (c 13 - d 13) fun x y hx hy => by linear_combination h1 x y hx hy
  obtain ⟨-, -, a3, -, a6, a8, -, a12, -⟩ := triFormula_nine (c 0 - d 0) (c 1 - d 1) (c 3 - d 3) (c 4 - d 4) (c 6 - d 6)
    (c 8 - d 8) (c 10 - d 10) (c 12 - d 12) (c 13 - d 13) fun x y hx hy => by linear_combination h2 x y hx hy
  obtain ⟨-, -, -, -, -, a9, -, -, -⟩ := triFormula_nine (c 0 - d 0) (c 2 - d 2) (c 3 - d 3) (c 5 - d 5) (c 6 - d 6)
    (c 9 - d 9) (c 11 - d 11) (c 12 - d 12) (c 13 - d 13) fun x y hx hy => by linear_combination h3 x y hx hy
  rw [sub_eq_zero] at a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  rw [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]

theorem triFormula_Ty_mean (s : Fin 3 → Fin 4 → ℝ) {F : (Fin 3 → Fin 4 → ℝ) → ℝ → ℝ → ℝ → ℝ} (h : ∀ n, TriType (F n)) :
    TriType fun x y z => mean3 s fun n => F n x y z := by
  choose c hc using h
  refine ⟨fun i => mean3 s fun n => c n i, fun x y z => ?_⟩
  simp only [mean3_wt3, hc, triFormula_ev, mul_add, sum_add_distrib, sum_mul, mul_assoc]

/-! ## The left side -/

/-- The bilinear form of `QE`. -/
noncomputable def triFormula_B (E : Fin 4 → ℝ) (T S : Three.Tab) : ℝ := QE E (T + S) - QE E T - QE E S

theorem triFormula_QE_add (E : Fin 4 → ℝ) (T S : Three.Tab) (a : ℝ) :
    QE E (T + a • S) = QE E T + a * triFormula_B E T S + a ^ 2 * QE E S := by
  simp only [triFormula_B, QE, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem triFormula_B_add (E : Fin 4 → ℝ) (T S U : Three.Tab) (a : ℝ) : triFormula_B E (T + a • S) U = triFormula_B E T U + a * triFormula_B E S U := by
  simp only [triFormula_B, QE, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem triFormula_Ty_QE (E : Fin 4 → ℝ) (T0 T1 T2 T3 T4 : Three.Tab) :
    TriType fun x y z => QE E (T0 + x • T1 + y • T2 + z • T3 + (x * y + y * z + z * x) • T4) := by
  refine ⟨![QE E T0, triFormula_B E T0 T1, triFormula_B E T0 T2, triFormula_B E T0 T3, QE E T1, QE E T2, QE E T3,
    triFormula_B E T0 T4 + triFormula_B E T1 T2, triFormula_B E T0 T4 + triFormula_B E T1 T3, triFormula_B E T0 T4 + triFormula_B E T2 T3,
    triFormula_B E T1 T4, triFormula_B E T2 T4, triFormula_B E T3 T4, QE E T4], fun x y z => ?_⟩
  simp only [triFormula_QE_add, triFormula_B_add, triFormula_ev, Matrix.cons_val]
  ring

/-! ## The right side -/

theorem triFormula_kk_anti (e v w : Fin 4 → ℝ) : kk e w v = -kk e v w := by
  simp only [kk, pol, Matrix.cons_val]; ring

theorem triFormula_triF (E : Fin 4 → ℝ) (s n : Fin 3 → Fin 4 → ℝ) : ∃ F0 F1 F2 F3 F4 : ℝ, ∀ x y z : ℝ,
    triF E s ![z, y, x] n = F0 + x * F1 + y * F2 + z * F3 + (x * y + y * z + z * x) * F4 :=
  ⟨_, _, _, _, _, fun _ _ _ => rfl⟩

theorem triFormula_Ty_RT (E : Fin 4 → ℝ) (s n : Fin 3 → Fin 4 → ℝ) : TriType fun x y z => RT E s ![z, y, x] n := by
  obtain ⟨F0, F1, F2, F3, F4, hF⟩ := triFormula_triF E s n
  have key : ∀ a b c k0 k1 k2 S0 S1 S2 : ℝ, TriType fun x y z =>
      (F0 + x * F1 + y * F2 + z * F3 + (x * y + y * z + z * x) * F4) ^ 2
        + (x * ((S2 + y + z) * a + k2 + z * b + y * -c) ^ 2 + y * z * a ^ 2)
        + (y * ((S1 + x + z) * b + k1 + z * a + x * c) ^ 2 + x * z * b ^ 2)
        + (z * ((S0 + x + y) * c + k0 + y * -a + x * b) ^ 2 + x * y * c ^ 2) := by
    intro a b c k0 k1 k2 S0 S1 S2
    refine ⟨![F0 ^ 2, 2 * F0 * F1 + (S2 * a + k2) ^ 2, 2 * F0 * F2 + (S1 * b + k1) ^ 2, 2 * F0 * F3 + (S0 * c + k0) ^ 2,
      F1 ^ 2, F2 ^ 2, F3 ^ 2,
      2 * F0 * F4 + 2 * F1 * F2 + 2 * (S2 * a + k2) * (a - c) + 2 * (S1 * b + k1) * (b + c) + c ^ 2,
      2 * F0 * F4 + 2 * F1 * F3 + 2 * (S2 * a + k2) * (a + b) + 2 * (S0 * c + k0) * (b + c) + b ^ 2,
      2 * F0 * F4 + 2 * F2 * F3 + 2 * (S1 * b + k1) * (a + b) - 2 * (S0 * c + k0) * (a - c) + a ^ 2,
      2 * F1 * F4 + (b + c) ^ 2, 2 * F2 * F4 + (a - c) ^ 2, 2 * F3 * F4 + (a + b) ^ 2, F4 ^ 2], fun x y z => ?_⟩
    simp only [triFormula_ev, Matrix.cons_val]
    ring
  have := key (kk E (n 0) (n 1)) (kk E (n 0) (n 2)) (kk E (n 1) (n 2)) (kk (cross (n 0)) (n 1) (n 2))
    (kk (cross (n 1)) (n 0) (n 2)) (kk (cross (n 2)) (n 0) (n 1)) (1 + tot (s 0)) (1 + tot (s 1)) (1 + tot (s 2))
  simpa only [RT, hF, triE, triFormula_kk_anti E (n 0) (n 1), triFormula_kk_anti E (n 1) (n 2), Matrix.cons_val] using this

/-! ## The path -/

/-- `Psi` with two leaves is a sum of four squares. -/
theorem triFormula_sos (N h b c : Fin 4 → ℝ) (H g k : ℝ) (B : Fin 4 → Fin 4 → ℝ)
    (hB : ∀ i j, B i j = g * (b i * b j) + k * (c i * c j)) : Psi ⟨N, H, h, B⟩ =
    (H * det4 N + pol N (cross h) + g * pol N (cross b) + k * pol N (cross c)) ^ 2
      + g * kk N h b ^ 2 + k * kk N h c ^ 2 + g * k * kk N b c ^ 2 := by
  simp only [Psi, Psi0, hB, Fin.sum_univ_two, det4, pol, cross, kk, Matrix.cons_val]
  ring

theorem triFormula_kk1 (E a b c : Fin 4 → ℝ) (x y p q : ℝ) (hq : q ≠ 0) :
    q * kk (fun i => E i + 1 / p * cross b i + 1 / q * cross c i) (fun i => a i + x / p * b i + y / q * c i) b
      = q * kk E a b + kk (cross c) a b + y * kk E c b := by
  simp only [div_eq_mul_inv, one_mul]
  have h : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  generalize p⁻¹ = P at *
  generalize q⁻¹ = Q at *
  simp only [kk, pol, cross, Matrix.cons_val]
  linear_combination ((c 0 * c 2) * (a 1 * b 3 - b 1 * a 3) + (c 1 * c 3) * (a 0 * b 2 - b 0 * a 2)
    - (c 0 * c 3) * (a 1 * b 2 - b 1 * a 2) - (c 1 * c 2) * (a 0 * b 3 - b 0 * a 3)
    + y * (E 0 * (c 1 * b 3 - b 1 * c 3) + E 3 * (c 0 * b 2 - b 0 * c 2) - E 1 * (c 1 * b 2 - b 1 * c 2)
      - E 2 * (c 0 * b 3 - b 0 * c 3))) * h

theorem triFormula_kk2 (E b c : Fin 4 → ℝ) (P Q : ℝ) : kk (fun i => E i + P * cross b i + Q * cross c i) b c = kk E b c := by
  simp only [kk, pol, cross, Matrix.cons_val]; ring

theorem triFormula_lin (E a b c : Fin 4 → ℝ) (S0 S1 S2 x y : ℝ) (hp : S1 + x ≠ 0) (hq : S2 + y ≠ 0) :
    (S1 + x) * (S2 + y) * ((S0 + x / (S1 + x) * (S1 - 1) + y / (S2 + y) * (S2 - 1)) *
        det4 (fun i => E i + 1 / (S1 + x) * cross b i + 1 / (S2 + y) * cross c i)
      + pol (fun i => E i + 1 / (S1 + x) * cross b i + 1 / (S2 + y) * cross c i)
          (cross fun i => a i + x / (S1 + x) * b i + y / (S2 + y) * c i)
      + x / (S1 + x) ^ 2 * pol (fun i => E i + 1 / (S1 + x) * cross b i + 1 / (S2 + y) * cross c i) (cross b)
      + y / (S2 + y) ^ 2 * pol (fun i => E i + 1 / (S1 + x) * cross b i + 1 / (S2 + y) * cross c i) (cross c)) =
    det4 E * (S0 * S1 * S2) + pol E (cross a) * (S1 * S2) + pol E (cross b) * (S0 * S2) + pol E (cross c) * (S0 * S1)
      + pol (cross a) (cross b) * S2 + pol (cross a) (cross c) * S1 + pol (cross b) (cross c) * S0
      + x * (det4 E * ((S0 + S1 - 1) * S2) + pol E (cross (a + b)) * S2 + pol E (cross c) * (S0 + S1 - 1)
        + pol (cross (a + b)) (cross c))
      + y * (det4 E * ((S0 + S2 - 1) * S1) + pol E (cross (a + c)) * S1 + pol E (cross b) * (S0 + S2 - 1)
        + pol (cross (a + c)) (cross b))
      + x * y * (det4 E * (S0 + S1 + S2 - 2) + pol E (cross (a + b + c))) := by
  obtain ⟨p, rfl⟩ : ∃ p, S1 = p - x := ⟨S1 + x, by ring⟩
  obtain ⟨q, rfl⟩ : ∃ q, S2 = q - y := ⟨S2 + y, by ring⟩
  simp only [sub_add_cancel] at hp hq ⊢
  simp only [det4, pol, cross, Matrix.cons_val, Pi.add_apply]
  field_simp
  ring

/-- Pointwise in the marks: `RT` without the edge 12 is the right side of the star formula with two leaves. -/
theorem triFormula_point (E p0 p1 p2 a b c : Fin 4 → ℝ) (x y : ℝ) (h1 : 1 + tot p1 ≠ 0) (h2 : 1 + tot p2 ≠ 0)
    (hp : 1 + tot p1 + x ≠ 0) (hq : 1 + tot p2 + y ≠ 0) :
    ((1 + tot p1 + x) * (1 + tot p2 + y)) ^ 2 *
      Psi (((hub E p0 a).shift p1 (x / (1 + tot p1 + x)) b).shift p2 (y / (1 + tot p2 + y)) c) =
    RT E ![p0, p1, p2] ![0, y, x] ![a, b, c] := by
  have e : ((hub E p0 a).shift p1 (x / (1 + tot p1 + x)) b).shift p2 (y / (1 + tot p2 + y)) c =
      ⟨fun i => E i + 1 / (1 + tot p1 + x) * cross b i + 1 / (1 + tot p2 + y) * cross c i,
        (1 + tot p0) + x / (1 + tot p1 + x) * ((1 + tot p1) - 1) + y / (1 + tot p2 + y) * ((1 + tot p2) - 1),
        fun i => a i + x / (1 + tot p1 + x) * b i + y / (1 + tot p2 + y) * c i,
        fun i j => x / (1 + tot p1 + x) ^ 2 * (b i * b j) + y / (1 + tot p2 + y) ^ 2 * (c i * c j)⟩ := by
    have g : ∀ S w : ℝ, S ≠ 0 → S + w ≠ 0 → (1 - w / (S + w)) / S = 1 / (S + w) := by
      intro S w hS hw; field_simp; ring
    have g' : ∀ S w : ℝ, S ≠ 0 → S + w ≠ 0 → w / (S + w) * (1 - w / (S + w)) / S = w / (S + w) ^ 2 := by
      intro S w hS hw; field_simp; ring
    simp only [hub, St.shift, g _ _ h1 hp, g _ _ h2 hq, g' _ _ h1 hp, g' _ _ h2 hq, zero_add, add_sub_cancel_left]
  rw [e, triFormula_sos _ _ b c _ (x / (1 + tot p1 + x) ^ 2) (y / (1 + tot p2 + y) ^ 2) _ fun _ _ => rfl]
  have l1 := triFormula_lin E a b c (1 + tot p0) (1 + tot p1) (1 + tot p2) x y hp hq
  have l2 := triFormula_kk1 E a b c x y (1 + tot p1 + x) (1 + tot p2 + y) hq
  have l3 := triFormula_kk1 E a c b y x (1 + tot p2 + y) (1 + tot p1 + x) hp
  have l4 := triFormula_kk2 E b c (1 / (1 + tot p1 + x)) (1 / (1 + tot p2 + y))
  have c1 : (fun i => E i + 1 / (1 + tot p2 + y) * cross c i + 1 / (1 + tot p1 + x) * cross b i) =
      fun i => E i + 1 / (1 + tot p1 + x) * cross b i + 1 / (1 + tot p2 + y) * cross c i := by funext i; ring
  have c2 : (fun i => a i + y / (1 + tot p2 + y) * c i + x / (1 + tot p1 + x) * b i) =
      fun i => a i + x / (1 + tot p1 + x) * b i + y / (1 + tot p2 + y) * c i := by funext i; ring
  rw [c1, c2] at l3
  have r : RT E ![p0, p1, p2] ![0, y, x] ![a, b, c] =
      triF E ![p0, p1, p2] ![0, y, x] ![a, b, c] ^ 2
      + x * ((1 + tot p2 + y) * kk E a b + kk (cross c) a b + y * kk E c b) ^ 2
      + y * ((1 + tot p1 + x) * kk E a c + kk (cross b) a c + x * kk E b c) ^ 2 + x * y * kk E b c ^ 2 := by
    simp only [RT, triE, Matrix.cons_val]; ring
  have f := l1.trans (b := _) (c := triF E ![p0, p1, p2] ![0, y, x] ![a, b, c]) (by
    simp only [triF, Matrix.cons_val]; ring)
  have k : ∀ p q X k1 k2 k3 : ℝ, p ≠ 0 → q ≠ 0 →
      (p * q) ^ 2 * (X ^ 2 + x / p ^ 2 * k1 ^ 2 + y / q ^ 2 * k2 ^ 2 + x / p ^ 2 * (y / q ^ 2) * k3 ^ 2) =
        (p * q * X) ^ 2 + x * (q * k1) ^ 2 + y * (p * k2) ^ 2 + x * y * k3 ^ 2 := by
    intro p q X k1 k2 k3 hp hq; field_simp
  rw [k _ _ _ _ _ _ hp hq, f, l2, l3, l4, r]

theorem triFormula_tmul_comm (T S : Three.Tab) : tmul T S = tmul S T := by
  rw [Three.tmul_eq T, Three.tmul_eq S]
  funext k
  fin_cases k <;> simp only [Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem triFormula_mean_mul (p : Fin 4 → ℝ) (c : ℝ) (f : (Fin 4 → ℝ) → ℝ) : (mean p fun n => c * f n) = c * mean p f := by
  simp only [mean, mean1, div_eq_mul_inv]; ring

/-- The star formula with two leaves, for the triangle without the edge 12. -/
theorem triFormula_path (hf : formula_st) (E p0 p1 p2 : Fin 4 → ℝ) (x y : ℝ) (h0 : ∀ i, 0 ≤ p0 i) (h1 : ∀ i, 0 ≤ p1 i)
    (h2 : ∀ i, 0 ≤ p2 i) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    QE E (triT ![p0, p1, p2] ![0, y, x]) =
      mean p0 fun a => mean p1 fun b => mean p2 fun c => RT E ![p0, p1, p2] ![0, y, x] ![a, b, c] := by
  have t : ∀ p : Fin 4 → ℝ, (∀ i, 0 ≤ p i) → 0 < 1 + tot p := by
    intro p hp
    have a0 := hp 0; have a1 := hp 1; have a2 := hp 2; have a3 := hp 3
    unfold tot; positivity
  have s1 := t p1 h1
  have s2 := t p2 h2
  have hp : 1 + tot p1 + x ≠ 0 := by positivity
  have hq : 1 + tot p2 + y ≠ 0 := by positivity
  have g : ∀ S w : ℝ, S ≠ 0 → S + w ≠ 0 → (1 - w / (S + w)) / S = 1 / (S + w) := by
    intro S w hS hw; field_simp; ring
  have key := hf [(p1, x / (1 + tot p1 + x)), (p2, y / (1 + tot p2 + y))]
    (by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      exacts [h1, h2]) E p0 h0
  have hT : triT ![p0, p1, p2] ![0, y, x] = ((1 + tot p1 + x) * (1 + tot p2 + y)) •
      tabOp ([(p1, x / (1 + tot p1 + x)), (p2, y / (1 + tot p2 + y))].map fun v => Op.leaf v.1 v.2) p0 := by
    simp only [List.map_cons, List.map_nil, tabOp, g _ _ s1.ne' hp, g _ _ s2.ne' hq, tmul_lin, triT, Matrix.cons_val]
    have e1 : tmul (tmul (Lam p0) (Lam p1)) (Lam p2) = tmul (Lam p1) (tmul (Lam p2) (Lam p0)) := by
      rw [triFormula_tmul_comm _ (Lam p2), triFormula_tmul_comm (Lam p0), tmul_left_comm]
    rw [e1, triFormula_tmul_comm (Lam (p0 + p1)), triFormula_tmul_comm (Lam (p0 + p2))]
    match_scalars <;> field_simp
    ring
  rw [hT, QE_smul, key, rhs, ← triFormula_mean_mul]
  refine mean_congr fun a => ?_
  simp only [List.map_cons, List.map_nil, valOp]
  rw [← triFormula_mean_mul]
  refine mean_congr fun b => ?_
  rw [← triFormula_mean_mul]
  exact mean_congr fun c => triFormula_point E p0 p1 p2 a b c x y s1.ne' s2.ne' hp hq

/-! ## Exchange of two inner vertices -/

theorem triFormula_triT_swap1 (p0 p1 p2 : Fin 4 → ℝ) (x y z : ℝ) :
    triT ![p1, p0, p2] ![y, z, x] = triT ![p0, p1, p2] ![z, y, x] := by
  simp only [triT, Matrix.cons_val]
  rw [triFormula_tmul_comm (Lam p1) (Lam p0), add_comm p1 p0]
  module

theorem triFormula_triT_swap2 (p0 p1 p2 : Fin 4 → ℝ) (x y z : ℝ) :
    triT ![p0, p2, p1] ![z, x, y] = triT ![p0, p1, p2] ![z, y, x] := by
  simp only [triT, Matrix.cons_val]
  have e : tmul (tmul (Lam p0) (Lam p2)) (Lam p1) = tmul (tmul (Lam p0) (Lam p1)) (Lam p2) := by
    rw [triFormula_tmul_comm (tmul (Lam p0) (Lam p2)) (Lam p1), triFormula_tmul_comm (Lam p0) (Lam p2),
      tmul_left_comm (Lam p1) (Lam p2) (Lam p0), triFormula_tmul_comm (Lam p1) (Lam p0), triFormula_tmul_comm (Lam p2)]
  rw [e, add_comm p2 p1, add_right_comm p0 p2 p1]
  module

theorem triFormula_triF_swap1 (E p0 p1 p2 a b c : Fin 4 → ℝ) (x y z : ℝ) :
    triF E ![p1, p0, p2] ![y, z, x] ![b, a, c] = triF E ![p0, p1, p2] ![z, y, x] ![a, b, c] := by
  simp only [triF, Matrix.cons_val, det4, pol, cross, Pi.add_apply]; ring

theorem triFormula_triF_swap2 (E p0 p1 p2 a b c : Fin 4 → ℝ) (x y z : ℝ) :
    triF E ![p0, p2, p1] ![z, x, y] ![a, c, b] = triF E ![p0, p1, p2] ![z, y, x] ![a, b, c] := by
  simp only [triF, Matrix.cons_val, det4, pol, cross, Pi.add_apply]; ring

theorem triFormula_RT_swap1 (E p0 p1 p2 a b c : Fin 4 → ℝ) (x y z : ℝ) :
    RT E ![p1, p0, p2] ![y, z, x] ![b, a, c] = RT E ![p0, p1, p2] ![z, y, x] ![a, b, c] := by
  simp only [RT, triFormula_triF_swap1 E p0 p1 p2 a b c x y z, triE, Matrix.cons_val, triFormula_kk_anti _ a b, triFormula_kk_anti _ b c,
    triFormula_kk_anti _ a c]
  ring

theorem triFormula_RT_swap2 (E p0 p1 p2 a b c : Fin 4 → ℝ) (x y z : ℝ) :
    RT E ![p0, p2, p1] ![z, x, y] ![a, c, b] = RT E ![p0, p1, p2] ![z, y, x] ![a, b, c] := by
  simp only [RT, triFormula_triF_swap2 E p0 p1 p2 a b c x y z, triE, Matrix.cons_val, triFormula_kk_anti _ a b, triFormula_kk_anti _ b c,
    triFormula_kk_anti _ a c]
  ring

/-! ## The triangle -/

/-- The triangle formula. -/
theorem tri_formula_pf : tri_formula_st := by
  intro hf s r hn E
  have h0 := hn.1 0
  have h1 := hn.1 1
  have h2 := hn.1 2
  have hs : s = ![s 0, s 1, s 2] := by funext i; fin_cases i <;> rfl
  have hr : r = ![r 0, r 1, r 2] := by funext i; fin_cases i <;> rfl
  rw [hs, hr]
  generalize s 0 = p0 at *
  generalize s 1 = p1 at *
  generalize s 2 = p2 at *
  refine triFormula_eq_of_paths (f := fun x y z => QE E (triT ![p0, p1, p2] ![z, y, x]))
    (g := fun x y z => mean3 ![p0, p1, p2] fun n => RT E ![p0, p1, p2] ![z, y, x] n) (triFormula_Ty_QE E _ _ _ _ _)
    (triFormula_Ty_mean _ fun n => triFormula_Ty_RT E _ n) (fun x y hx hy => ?_) (fun x z hx hz => ?_) (fun y z hy hz => ?_)
    (r 2) (r 1) (r 0)
  · exact triFormula_path hf E p0 p1 p2 x y h0 h1 h2 hx hy
  · have h := triFormula_path hf E p1 p0 p2 x z h1 h0 h2 hx hz
    rw [triFormula_triT_swap1, mean_comm] at h
    simp only [triFormula_RT_swap1] at h
    exact h
  · have h := triFormula_path hf E p2 p0 p1 y z h2 h0 h1 hy hz
    rw [triFormula_triT_swap1, triFormula_triT_swap2, mean_comm] at h
    simp only [triFormula_RT_swap1, triFormula_RT_swap2] at h
    exact h.trans (mean_congr fun a => mean_comm _ _ _)

end Stars
