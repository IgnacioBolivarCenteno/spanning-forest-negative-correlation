import Stars.Statements

/-!
# Three inner vertices: definitions, statements of the four parts, and the certificate from them

`s i` = spokes of the inner vertex `i`, `r k` = weight of the edge joining the two inner vertices other than `k`.
`n i` = marks of the inner vertex `i`.
-/

open KGW Finset
namespace Stars

section Algebra
variable {K : Type*} [Field K]

/-- The table, as a sum over the forests on the three inner vertices. -/
def triT (s : Fin 3 → Fin 4 → K) (r : Fin 3 → K) : Table K :=
  tmul (tmul (Lam (s 0)) (Lam (s 1))) (Lam (s 2)) + r 2 • tmul (Lam (s 0 + s 1)) (Lam (s 2))
    + r 1 • tmul (Lam (s 0 + s 2)) (Lam (s 1)) + r 0 • tmul (Lam (s 1 + s 2)) (Lam (s 0))
    + (r 2 * r 1 + r 1 * r 0 + r 0 * r 2) • Lam (s 0 + s 1 + s 2)

/-- `⟨cof N, e⟩`. -/
def pol (N e : Fin 4 → K) : K := N 0 * e 3 + N 3 * e 0 - N 1 * e 2 - N 2 * e 1

/-- `⟨cof e, v wᵀ - w vᵀ⟩`, crossing part. -/
def kk (e : Fin 4 → K) (v w : Fin 4 → K) : K :=
  pol e ![v 0 * w 2 - w 0 * v 2, v 0 * w 3 - w 0 * v 3, v 1 * w 2 - w 1 * v 2, v 1 * w 3 - w 1 * v 3]

/-- The linear part of the right side. -/
def triF (E : Fin 4 → K) (s : Fin 3 → Fin 4 → K) (r : Fin 3 → K) (n : Fin 3 → Fin 4 → K) : K :=
  let S := fun i => 1 + tot (s i)
  let two := fun (a b : K) (u v : Fin 4 → K) => det4 E * (a * b) + pol E (cross u) * b + pol E (cross v) * a
    + pol (cross u) (cross v)
  (det4 E * (S 0 * S 1 * S 2) + pol E (cross (n 0)) * (S 1 * S 2) + pol E (cross (n 1)) * (S 0 * S 2)
      + pol E (cross (n 2)) * (S 0 * S 1) + pol (cross (n 0)) (cross (n 1)) * S 2 + pol (cross (n 0)) (cross (n 2)) * S 1
      + pol (cross (n 1)) (cross (n 2)) * S 0)
    + r 2 * two (S 0 + S 1 - 1) (S 2) (n 0 + n 1) (n 2) + r 1 * two (S 0 + S 2 - 1) (S 1) (n 0 + n 2) (n 1)
    + r 0 * two (S 1 + S 2 - 1) (S 0) (n 1 + n 2) (n 0)
    + (r 2 * r 1 + r 1 * r 0 + r 0 * r 2) * (det4 E * (S 0 + S 1 + S 2 - 2) + pol E (cross (n 0 + n 1 + n 2)))

/-- The right side for one edge `uv` with weight `x`, third vertex `k` with edges of weight `y` (to `u`), `z` (to `v`). -/
def triE (E : Fin 4 → K) (Sk x y z : K) (nu nv nk : Fin 4 → K) : K :=
  x * ((Sk + y + z) * kk E nu nv + kk (cross nk) nu nv + z * kk E nu nk + y * kk E nk nv) ^ 2 + y * z * kk E nu nv ^ 2

/-- The right side of the triangle formula. -/
def RT (E : Fin 4 → K) (s : Fin 3 → Fin 4 → K) (r : Fin 3 → K) (n : Fin 3 → Fin 4 → K) : K :=
  triF E s r n ^ 2 + triE E (1 + tot (s 2)) (r 2) (r 1) (r 0) (n 0) (n 1) (n 2)
    + triE E (1 + tot (s 1)) (r 1) (r 2) (r 0) (n 0) (n 2) (n 1) + triE E (1 + tot (s 0)) (r 0) (r 2) (r 1) (n 1) (n 2) (n 0)

/-- The entry 14 of `triT`: the weight of all forests of the piece without the ends. -/
def tri14 (s : Fin 3 → Fin 4 → K) (r : Fin 3 → K) : K :=
  let S := fun i => 1 + tot (s i)
  S 0 * S 1 * S 2 + r 2 * (S 0 + S 1 - 1) * S 2 + r 1 * (S 0 + S 2 - 1) * S 1 + r 0 * (S 1 + S 2 - 1) * S 0
    + (r 2 * r 1 + r 1 * r 0 + r 0 * r 2) * (S 0 + S 1 + S 2 - 2)

/-- `tri14` times the rooted forest matrix. -/
def triG (s : Fin 3 → Fin 4 → K) (r : Fin 3 → K) : Fin 3 → Fin 3 → K :=
  let S := fun i => 1 + tot (s i)
  let m := r 2 * r 1 + r 1 * r 0 + r 0 * r 2
  ![![S 1 * S 2 + r 2 * S 2 + r 1 * S 1 + r 0 * (S 1 + S 2 - 1) + m, r 2 * S 2 + m, r 1 * S 1 + m],
    ![r 2 * S 2 + m, S 0 * S 2 + r 2 * S 2 + r 1 * (S 0 + S 2 - 1) + r 0 * S 0 + m, r 0 * S 0 + m],
    ![r 1 * S 1 + m, r 0 * S 0 + m, S 0 * S 1 + r 2 * (S 0 + S 1 - 1) + r 1 * S 1 + r 0 * S 0 + m]]

/-- `R = n_aᵀ g n_c` at the crossing pairs. -/
def triR (s : Fin 3 → Fin 4 → K) (r : Fin 3 → K) (n : Fin 3 → Fin 4 → K) : Fin 4 → K :=
  let e := fun a c => (∑ i, ∑ j, n i a * triG s r i j * n j c) / tri14 s r
  ![e 0 2, e 0 3, e 1 2, e 1 3]

/-- `Θ = cof g - C / T 14`. -/
def triTh (s : Fin 3 → Fin 4 → K) (r : Fin 3 → K) : Fin 3 → Fin 3 → K :=
  let S := fun i => 1 + tot (s i)
  let C : Fin 3 → Fin 3 → K := ![![S 0 + r 2 + r 1, -r 2, -r 1], ![-r 2, S 1 + r 2 + r 0, -r 0], ![-r 1, -r 0, S 2 + r 1 + r 0]]
  fun i j => (triG s r (i + 1) (j + 1) * triG s r (i + 2) (j + 2) - triG s r (i + 1) (j + 2) * triG s r (i + 2) (j + 1))
    / tri14 s r ^ 2 - C i j / tri14 s r

/-- `(n_a × n_b) · Θ (n_c × n_d)`, the value of `L 0 3 - L 1 2`. -/
def triK (s : Fin 3 → Fin 4 → K) (r : Fin 3 → K) (n : Fin 3 → Fin 4 → K) : K :=
  ∑ i : Fin 3, ∑ j : Fin 3, (n (i + 1) 0 * n (i + 2) 1 - n (i + 2) 0 * n (i + 1) 1) * triTh s r i j *
    (n (j + 1) 2 * n (j + 2) 3 - n (j + 2) 2 * n (j + 1) 3)

/-- Mean over the marks of the three inner vertices. -/
def mean3 (s : Fin 3 → Fin 4 → K) (f : (Fin 3 → Fin 4 → K) → K) : K :=
  mean (s 0) fun a => mean (s 1) fun b => mean (s 2) fun c => f ![a, b, c]

end Algebra

/-- (`Table.lean`) Deletion and contraction of the three inner edges. -/
def tri_table_st : Prop := ∀ (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ), Three.PT s r = triT s r ∧ triT s r 14 = tri14 s r

/-- (`Formula.lean`) The triangle formula: pointwise in the marks, `RT` is a combination of values of the right side of the star
formula with two leaves (the three paths). -/
def tri_formula_st : Prop := formula_st → ∀ (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ), Three.NnG s r → ∀ E : Fin 4 → ℝ,
  QE E (triT s r) = mean3 s fun n => RT E s r n

/-- (`PointwiseBound.lean`) The pointwise bound. -/
def tri_lower_st : Prop := ∀ (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (n : Fin 3 → Fin 4 → ℝ), Three.NnG s r →
  (∀ i a, 0 ≤ n i a) → ∃ L : Matrix (Fin 4) (Fin 4) ℝ, L.PosSemidef ∧ L 0 3 - L 1 2 = triK s r n ∧
    ∀ E : Fin 4 → ℝ, tri14 s r ^ 2 * sd (E + triR s r n) L ≤ RT E s r n

/-- (`Moments.lean`) The moments. -/
def tri_moment_st : Prop := ∀ (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ), Three.NnG s r →
  (∀ a, mean3 s (fun n => triR s r n a) = cr (triT s r) a / tri14 s r) ∧
  mean3 s (fun n => det4 (triR s r n)) = det4 (cr (triT s r)) / tri14 s r ^ 2 ∧
  mean3 s (triK s r) = -sg (triT s r)

/-! ## The certificate from the four parts -/

/-- The probability space of four marks: which of them are not 0. -/
def Mks : Type := Bool × Bool × Bool × Bool

instance : Fintype Mks := inferInstanceAs (Fintype (Bool × Bool × Bool × Bool))

theorem sum_bool4 (g : Bool × Bool × Bool × Bool → ℝ) :
    ∑ x, g x = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, g (a, b, c, d) := by
  simp only [Fintype.sum_prod_type]

theorem sum_Mks (f : Mks → ℝ) : ∑ x, f x = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, f (a, b, c, d) := sum_bool4 f

noncomputable def wt (p : Fin 4 → ℝ) (x : Mks) : ℝ :=
  let g := fun (a : ℝ) (b : Bool) => if b then a / (1 + a) else 1 / (1 + a)
  g (p 0) x.1 * g (p 1) x.2.1 * g (p 2) x.2.2.1 * g (p 3) x.2.2.2

noncomputable def mk (p : Fin 4 → ℝ) (x : Mks) : Fin 4 → ℝ :=
  let g := fun (a : ℝ) (b : Bool) => if b then 1 + a else 0
  ![g (p 0) x.1, g (p 1) x.2.1, g (p 2) x.2.2.1, g (p 3) x.2.2.2]

theorem mean_eq_sum (p : Fin 4 → ℝ) (f : (Fin 4 → ℝ) → ℝ) : mean p f = ∑ x, wt p x * f (mk p x) := by
  simp only [sum_Mks, Fintype.sum_bool, wt, mk, mean, mean1, ite_true, Bool.false_eq_true, ite_false]
  ring

theorem wt_nonneg {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) (x) : 0 ≤ wt p x := by
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3
  have g : ∀ (a : ℝ) (b : Bool), 0 ≤ a → 0 ≤ if b then a / (1 + a) else 1 / (1 + a) := by
    intro a b ha; split <;> positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg (g _ _ h0) (g _ _ h1)) (g _ _ h2)) (g _ _ h3)

theorem mk_nonneg {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) (x) (a : Fin 4) : 0 ≤ mk p x a := by
  have g : ∀ (a : ℝ) (b : Bool), 0 ≤ a → 0 ≤ if b then 1 + a else 0 := by
    intro a b ha; split <;> positivity
  fin_cases a
  exacts [g _ _ (hp 0), g _ _ (hp 1), g _ _ (hp 2), g _ _ (hp 3)]

theorem mean_one {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) : (mean p fun _ => 1) = 1 := by
  have h : ∀ a : ℝ, 0 ≤ a → mean1 a (fun _ => 1) = 1 := by
    intro a ha; have : 1 + a ≠ 0 := by positivity
    simp only [mean1]; field_simp
  simp only [mean, h _ (hp 0), h _ (hp 1), h _ (hp 2), h _ (hp 3)]

theorem sum_three {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (u : A → ℝ) (v : B → ℝ) (w : C → ℝ) (F : A → B → C → ℝ) :
    ∑ a, u a * ∑ b, v b * ∑ c, w c * F a b c = ∑ x : A × B × C, u x.1 * v x.2.1 * w x.2.2 * F x.1 x.2.1 x.2.2 := by
  simp only [mul_sum, Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring

/-- The atoms of three inner vertices. -/
theorem mean3_eq_sum (s : Fin 3 → Fin 4 → ℝ) (f : (Fin 3 → Fin 4 → ℝ) → ℝ) : mean3 s f =
    ∑ x : Mks × Mks × Mks,
      wt (s 0) x.1 * wt (s 1) x.2.1 * wt (s 2) x.2.2 * f ![mk (s 0) x.1, mk (s 1) x.2.1, mk (s 2) x.2.2] := by
  simp only [mean3, mean_eq_sum]
  exact sum_three (wt (s 0)) (wt (s 1)) (wt (s 2)) fun a b c => f ![mk (s 0) a, mk (s 1) b, mk (s 2) c]

/-- A certificate from atoms with a pointwise bound for the right side of a formula for `QE`. -/
theorem cert_of_atoms {T : Three.Tab} (h14 : 0 < T 14) {A : Type} [Fintype A] (q : A → ℝ) (R : A → Fin 4 → ℝ) (k : A → ℝ)
    (F : (Fin 4 → ℝ) → A → ℝ) (hq : ∀ x, 0 ≤ q x) (h1 : ∑ x, q x = 1) (hR : ∀ a, ∑ x, q x * R x a = cr T a / T 14)
    (hd : ∑ x, q x * det4 (R x) = det4 (cr T) / T 14 ^ 2) (hk : ∑ x, q x * k x = -sg T)
    (hF : ∀ E, QE E T = ∑ x, q x * F E x)
    (hL : ∀ x, ∃ L : Matrix (Fin 4) (Fin 4) ℝ, L.PosSemidef ∧ L 0 3 - L 1 2 = k x ∧
      ∀ E : Fin 4 → ℝ, T 14 ^ 2 * sd (E + R x) L ≤ F E x) : Cert T := by
  choose L hL1 hL2 hL3 using hL
  refine ⟨h14, A, inferInstance, q, R, L, hq, h1, hL1, hR, hd, by simpa only [hL2] using hk, fun E => ?_⟩
  rw [hF, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have := mul_le_mul_of_nonneg_left (hL3 x E) (hq x)
  exact le_trans (le_of_eq (by ring)) this

theorem tri14_pos {s : Fin 3 → Fin 4 → ℝ} {r : Fin 3 → ℝ} (hn : Three.NnG s r) : 0 < tri14 s r := by
  have hS : ∀ i, 1 ≤ 1 + tot (s i) := by
    intro i
    have h0 := hn.1 i 0; have h1 := hn.1 i 1; have h2 := hn.1 i 2; have h3 := hn.1 i 3
    unfold tot; linarith
  have b0 := hn.2 0; have b1 := hn.2 1; have b2 := hn.2 2
  have key : ∀ a b c x y z : ℝ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 0 ≤ x → 0 ≤ y → 0 ≤ z →
      0 < a * b * c + z * (a + b - 1) * c + y * (a + c - 1) * b + x * (b + c - 1) * a + (z * y + y * x + x * z) * (a + b + c - 2) := by
    intro a b c x y z ha hb hc hx hy hz
    have h1 : 0 ≤ a + b - 1 := by linarith
    have h2 : 0 ≤ a + c - 1 := by linarith
    have h3 : 0 ≤ b + c - 1 := by linarith
    have h4 : 0 ≤ a + b + c - 2 := by linarith
    have a0 : 0 < a := by linarith
    have b0 : 0 < b := by linarith
    have c0 : 0 < c := by linarith
    positivity
  exact key _ _ _ _ _ _ (hS 0) (hS 1) (hS 2) b0 b1 b2

/-- The atom `x`. -/
noncomputable def mk3 (s : Fin 3 → Fin 4 → ℝ) (x : Mks × Mks × Mks) : Fin 3 → Fin 4 → ℝ :=
  ![mk (s 0) x.1, mk (s 1) x.2.1, mk (s 2) x.2.2]

noncomputable def wt3 (s : Fin 3 → Fin 4 → ℝ) (x : Mks × Mks × Mks) : ℝ := wt (s 0) x.1 * wt (s 1) x.2.1 * wt (s 2) x.2.2

theorem mean3_wt3 (s : Fin 3 → Fin 4 → ℝ) (f : (Fin 3 → Fin 4 → ℝ) → ℝ) : mean3 s f = ∑ x, wt3 s x * f (mk3 s x) :=
  mean3_eq_sum s f

theorem mk3_nonneg {s : Fin 3 → Fin 4 → ℝ} (h : ∀ i a, 0 ≤ s i a) (x : Mks × Mks × Mks) (i : Fin 3) (a : Fin 4) :
    0 ≤ mk3 s x i a := by
  fin_cases i
  exacts [mk_nonneg (h 0) _ _, mk_nonneg (h 1) _ _, mk_nonneg (h 2) _ _]

theorem three_cert_of (h1 : tri_table_st) (h2 : tri_formula_st) (h3 : tri_lower_st) (h4 : tri_moment_st) : three_cert_st := by
  intro hf s r hn
  obtain ⟨m1, m2, m3⟩ := h4 s r hn
  obtain ⟨e, e14⟩ := h1 s r
  rw [e]
  refine cert_of_atoms (T := triT s r) (by rw [e14]; exact tri14_pos hn) (wt3 s) (fun x => triR s r (mk3 s x))
    (fun x => triK s r (mk3 s x)) (fun E x => RT E s r (mk3 s x))
    (fun x => mul_nonneg (mul_nonneg (wt_nonneg (hn.1 0) _) (wt_nonneg (hn.1 1) _)) (wt_nonneg (hn.1 2) _))
    ?_ (fun a => ?_) ?_ ?_ (fun E => ?_) (fun x => ?_)
  · have h := mean3_wt3 s fun _ => 1
    simp only [mul_one] at h
    rw [← h]; simp only [mean3, mean_one (hn.1 0), mean_one (hn.1 1), mean_one (hn.1 2)]
  · rw [e14, ← m1 a]; exact (mean3_wt3 s fun n => triR s r n a).symm
  · rw [e14, ← m2]; exact (mean3_wt3 s fun n => det4 (triR s r n)).symm
  · rw [← m3]; exact (mean3_wt3 s (triK s r)).symm
  · rw [h2 hf s r hn E]; exact mean3_wt3 s fun n => RT E s r n
  · rw [e14]; exact h3 s r (mk3 s x) hn (mk3_nonneg hn.1 x)

end Stars
