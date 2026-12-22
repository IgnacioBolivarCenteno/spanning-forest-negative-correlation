import ThreeVertices.CubeStatements
import ThreeVertices.GluingStatements
import ThreeVertices.TableProduct

/-!
# The end of the cube theorem (step 17 of `README.md`)

The roles `i j k` are any three distinct indices. Points `y` of the line are used directly; the conditions on `tau` are
written with the sign of `cP`. The cubic is read as a polynomial `D l` in each coordinate `y l`. The regions (A) and (B) and
the statement (O) are those of step 17.
-/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Three

namespace CE

theorem third : ∀ {i j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k → (j = i + 1 ∧ k = i + 2) ∨ (j = i + 2 ∧ k = i + 1) := by
  decide

theorem fin_ne : ∀ i : Fin 3, i ≠ i + 1 ∧ i + 1 ≠ i + 2 ∧ i ≠ i + 2 := by decide
theorem fin_e1 : ∀ i : Fin 3, i + 1 + 1 = i + 2 := by decide
theorem fin_e2 : ∀ i : Fin 3, i + 1 + 2 = i := by decide
theorem fin_e3 : ∀ i : Fin 3, i + 2 + 1 = i := by decide
theorem fin_e4 : ∀ i : Fin 3, i + 2 + 2 = i + 1 := by decide
theorem fin_or : ∀ i l : Fin 3, l = i ∨ l = i + 1 ∨ l = i + 2 := by decide

theorem sum3 {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (f : Fin 3 → ℝ) :
    ∑ l, f l = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  rcases third hij hjk hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> simp <;> ring

variable {V m y : Fin 3 → ℝ}

theorem line_y (h : OnLine V m y) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    y i + y j + y k = 0 := by rw [← sum3 hij hjk hik]; exact h.1

theorem line_m (h : OnLine V m y) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    m i * y i + m j * y j + m k * y k = 1 - (V i + V j + V k) := by
  rw [← sum3 hij hjk hik, ← sum3 hij hjk hik (fun l => m l * y l)]; exact h.2

theorem line_P (h : OnLine V m y) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    cP V m y i + cP V m y j + cP V m y k = 1 := by
  have := line_m h hij hjk hik
  simp only [cP]; linarith

theorem cal01 (h : OnLine V m y) : cal V m y 0 - cal V m y 1 = y 2 ∧ cal V m y 1 - cal V m y 2 = y 0 ∧
    cal V m y 0 + cal V m y 1 = y 0 * cP V m y 1 - y 1 * cP V m y 0 ∧
    cal V m y 1 + cal V m y 2 = y 1 * cP V m y 2 - y 2 * cP V m y 1 := by
  have hy := line_y h (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have hP := line_P h (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  simp only [cal, csi, Fin.isValue, Fin.reduceAdd, zero_add]
  generalize cP V m y 0 = p0 at *
  generalize cP V m y 1 = p1 at *
  generalize cP V m y 2 = p2 at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination y 2 * hP - p2 * hy
  · linear_combination y 0 * hP - p0 * hy
  · ring
  · ring

theorem cTh_eq0 (h : OnLine V m y) (i : Fin 3) :
    cTh V m y = cal V m y i ^ 2 + y (i + 1) * y (i + 2) * cP V m y i := by
  obtain ⟨h1, h2, h3, h4⟩ := cal01 h
  have hy := line_y h (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have e1 : cal V m y 0 ^ 2 + y 1 * y 2 * cP V m y 0 = cal V m y 1 ^ 2 + y 2 * y 0 * cP V m y 1 := by
    linear_combination (cal V m y 0 + cal V m y 1) * h1 + y 2 * h3
  have e2 : cal V m y 1 ^ 2 + y 2 * y 0 * cP V m y 1 = cal V m y 2 ^ 2 + y 0 * y 1 * cP V m y 2 := by
    linear_combination (cal V m y 1 + cal V m y 2) * h2 + y 0 * h4
  unfold cTh
  fin_cases i
  · rfl
  · exact e1
  · exact e1.trans e2

theorem cTh_eq (h : OnLine V m y) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    cTh V m y = cal V m y i ^ 2 + y j * y k * cP V m y i := by
  rw [cTh_eq0 h i]
  rcases third hij hjk hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring

/-- The point of the cube space for the sign `κ`. -/
noncomputable def XX (V m : Fin 3 → ℝ) (κ : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => 1 / 2 + κ / (2 * √(cTh V m y)) * cal V m y i

theorem c_sq {κ : ℝ} (hκ : κ ^ 2 = 1) (hT : 0 < cTh V m y) :
    (κ / (2 * √(cTh V m y))) ^ 2 * (4 * cTh V m y) = 1 := by
  rw [div_pow, mul_pow, Real.sq_sqrt hT.le, hκ]; field_simp; norm_num

theorem X_id (h : OnLine V m y) {κ : ℝ} (hκ : κ ^ 2 = 1) (hT : 0 < cTh V m y)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    XX V m κ y i * (1 - XX V m κ y i) = (κ / (2 * √(cTh V m y))) ^ 2 * (y j * y k * cP V m y i) := by
  have h1 := c_sq hκ hT
  have h2 := cTh_eq h hij hjk hik
  simp only [XX]
  generalize κ / (2 * √(cTh V m y)) = c at *
  linear_combination (-1/4) * h1 + c ^ 2 * h2

/-- At `y i = 0` the point is `q_i` or `1 - q_i`. -/
theorem pole {U : Fin 3 → ℝ} (h : OnLine (fun i => 1 + U i) m y) {κ : ℝ} (hκ : κ ^ 2 = 1)
    (i : Fin 3) (hi : y i = 0) (hj : y (i + 1) ≠ 0) (hU : 0 < U i) :
    0 < cTh (fun i => 1 + U i) m y ∧
    (XX (fun i => 1 + U i) m κ y = qpt U i ∨ XX (fun i => 1 + U i) m κ y = 1 - qpt U i) := by
  set V : Fin 3 → ℝ := fun i => 1 + U i with hV
  obtain ⟨d1, d2, d3⟩ := fin_ne i
  have hy := line_y h d1 d2 d3
  have hP := line_P h d1 d2 d3
  have hPi : cP V m y i = 1 + U i := by simp [cP, hi, hV]
  have c1 : cal V m y (i + 1) = - U i * y (i + 1) / 2 := by
    have : cal V m y (i + 1) = (csi V m y (i + 2) + csi V m y i - csi V m y (i + 1)) / 2 := by
      unfold cal; rw [fin_e1, fin_e2]
    rw [this]; unfold csi
    rw [fin_e1, fin_e2, fin_e3, fin_e4]
    have hk : y (i + 2) = - y (i + 1) := by linarith
    have hP2 : cP V m y (i + 2) = - U i - cP V m y (i + 1) := by linarith
    rw [hk, hP2, hPi, hi]; ring
  have c2 : cal V m y (i + 2) = - U i * y (i + 1) / 2 := by
    have hk : y (i + 2) = - y (i + 1) := by linarith
    have hP2 : cP V m y (i + 2) = - U i - cP V m y (i + 1) := by linarith
    unfold cal csi
    simp only [fin_e1, fin_e2, fin_e3, fin_e4]
    rw [hk, hP2, hPi, hi]; ring
  have c0 : cal V m y i = - (2 + U i) * y (i + 1) / 2 := by
    have hk : y (i + 2) = - y (i + 1) := by linarith
    have hP2 : cP V m y (i + 2) = - U i - cP V m y (i + 1) := by linarith
    unfold cal csi
    simp only [fin_e1, fin_e2, fin_e3, fin_e4]
    rw [hk, hP2, hPi, hi]; ring
  have hTh : cTh V m y = (U i * y (i + 1)) ^ 2 / 4 := by
    rw [cTh_eq h d1.symm d3 d2, c1, hi]; ring
  have hTp : 0 < cTh V m y := by rw [hTh]; positivity
  refine ⟨hTp, ?_⟩
  have hc := c_sq hκ hTp
  unfold XX
  generalize κ / (2 * √(cTh V m y)) = c at *
  rw [hTh] at hc
  have hs : (c * (U i * y (i + 1)) - 1) * (c * (U i * y (i + 1)) + 1) = 0 := by linear_combination hc
  have hUne := hU.ne'
  have key := fin_or i
  rcases mul_eq_zero.1 hs with e | e
  · left
    have hcy : c * y (i + 1) = 1 / U i := by field_simp; linarith
    funext l
    rcases key l with rfl | rfl | rfl
    · rw [c0]; simp only [qpt, ite_true]
      have : c * (-(2 + U l) * y (l + 1) / 2) = -(2 + U l) / 2 * (c * y (l + 1)) := by ring
      rw [this, hcy]; field_simp; ring
    · rw [c1]; simp only [qpt, ite_eq_right d1.symm]; linarith
    · rw [c2]; simp only [qpt, ite_eq_right d3.symm]; linarith
  · right
    have hcy : c * y (i + 1) = -1 / U i := by field_simp; linarith
    funext l
    rcases key l with rfl | rfl | rfl
    · rw [c0]; simp only [qpt, Pi.sub_apply, Pi.one_apply, ite_true]
      have : c * (-(2 + U l) * y (l + 1) / 2) = -(2 + U l) / 2 * (c * y (l + 1)) := by ring
      rw [this, hcy]; field_simp; ring
    · rw [c1]; simp only [qpt, Pi.sub_apply, Pi.one_apply, ite_eq_right d1.symm]; linarith
    · rw [c2]; simp only [qpt, Pi.sub_apply, Pi.one_apply, ite_eq_right d3.symm]; linarith

/-! ## Cubics -/

theorem quad_factor {D : Polynomial ℝ} (hD : D.natDegree ≤ 3) {a e : ℝ} (hae : a ≠ e) (ha : D.eval a = 0)
    (he : D.eval e = 0) : ∃ p q : ℝ, ∀ x, D.eval x = (x - a) * (x - e) * (p * x + q) := by
  by_cases h0 : D = 0
  · exact ⟨0, 0, fun x => by simp [h0]⟩
  obtain ⟨D1, h1⟩ := Polynomial.dvd_iff_isRoot.2 (show D.IsRoot a from ha)
  have he1 : D1.eval e = 0 := by
    rw [h1] at he
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at he
    exact (mul_eq_zero.1 he).resolve_left (sub_ne_zero.2 hae.symm)
  obtain ⟨L, h2⟩ := Polynomial.dvd_iff_isRoot.2 (show D1.IsRoot e from he1)
  have hL : L ≠ 0 := by rintro rfl; apply h0; rw [h1, h2]; simp
  have hdeg : L.natDegree ≤ 1 := by
    have : D.natDegree = 1 + (1 + L.natDegree) := by
      rw [h1, h2, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a)
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero e) hL),
        Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero e) hL, Polynomial.natDegree_X_sub_C,
        Polynomial.natDegree_X_sub_C]
    omega
  obtain ⟨p, q, hpq⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hdeg
  refine ⟨p, q, fun x => ?_⟩
  rw [h1, h2, hpq]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_add]
  ring

theorem K1 {D : Polynomial ℝ} (hD : D.natDegree ≤ 3) {a b x d e : ℝ} (hab : a < b) (hbx : b ≤ x) (hxd : x ≤ d)
    (hde : d < e) (ha : D.eval a = 0) (he : D.eval e = 0) (hb : 0 < D.eval b) (hd : 0 < D.eval d) :
    0 < D.eval x := by
  obtain ⟨p, q, h⟩ := quad_factor hD (by linarith : a < e).ne ha he
  rw [h] at hb hd ⊢
  have key : ∀ z, a < z → z < e → 0 < (z - a) * (z - e) * (p * z + q) → p * z + q < 0 := by
    intro z h1 h2 h3
    by_contra h4
    rw [not_lt] at h4
    have : (z - a) * (z - e) ≤ 0 := by nlinarith
    nlinarith [mul_nonneg h4 (neg_nonneg.2 this)]
  have k1 := key b hab (by linarith) hb
  have k2 := key d (by linarith) hde hd
  have k3 : p * x + q < 0 := by
    rcases le_total 0 p with hp | hp <;> nlinarith
  have k4 : (x - a) * (x - e) < 0 := by nlinarith
  exact mul_pos_of_neg_of_neg k4 k3

theorem K2 {D : Polynomial ℝ} (hD : D.natDegree ≤ 3) {d r1 r2 r3 x : ℝ} (h1 : d < r1) (h2 : d < r2) (h3 : d < r3)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3) (e1 : D.eval r1 = 0) (e2 : D.eval r2 = 0) (e3 : D.eval r3 = 0)
    (hd : 0 < D.eval d) (hx : x ≤ d) : 0 < D.eval x := by
  obtain ⟨p, q, h⟩ := quad_factor hD h12 e1 e2
  have hL : p * r3 + q = 0 := by
    rw [h] at e3
    exact (mul_eq_zero.1 e3).resolve_left (mul_ne_zero (sub_ne_zero.2 h13.symm) (sub_ne_zero.2 h23.symm))
  have hq : q = - p * r3 := by linarith
  have h' : ∀ z, D.eval z = - p * ((r1 - z) * (r2 - z) * (r3 - z)) := by intro z; rw [h, hq]; ring
  rw [h'] at hd ⊢
  have pp : 0 < (r1 - d) * (r2 - d) * (r3 - d) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have : 0 < -p := pos_of_mul_pos_left hd pp.le
  exact mul_pos this (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))

end CE

namespace CE

set_option maxRecDepth 20000
attribute [local irreducible] Ph

variable {V m y z : Fin 3 → ℝ}

/-- The point between `y` and `z`. -/
def seg (y z : Fin 3 → ℝ) (r : ℝ) : Fin 3 → ℝ := fun l => y l + r * (z l - y l)

theorem seg_zero (y z : Fin 3 → ℝ) : seg y z 0 = y := by funext l; simp [seg]
theorem seg_one (y z : Fin 3 → ℝ) : seg y z 1 = z := by funext l; simp [seg]

theorem seg_line (h : OnLine V m y) (h' : OnLine V m z) (r : ℝ) : OnLine V m (seg y z r) := by
  obtain ⟨a1, a2⟩ := h
  obtain ⟨b1, b2⟩ := h'
  unfold OnLine
  simp only [seg, Fin.sum_univ_three] at *
  exact ⟨by linear_combination (1 - r) * a1 + r * b1, by linear_combination (1 - r) * a2 + r * b2⟩

theorem seg_P (V m y z : Fin 3 → ℝ) (r : ℝ) (l : Fin 3) :
    cP V m (seg y z r) l = cP V m y l + r * (cP V m z l - cP V m y l) := by simp only [cP, seg]; ring

structure Ctx (U : Fin 3 → ℝ) (T : (Fin 3 → ℝ) → Tab) (m : Fin 3 → ℝ) (D : Fin 3 → Polynomial ℝ) : Prop where
  hU : ∀ i, 0 < U i
  hT : Continuous T
  h14 : ∀ x, 0 < T x 14
  hq : ∀ i, ¬ Good (T (qpt U i)) ∧ ¬ Good (T (1 - qpt U i))
  hface : ∀ x, OpenFace x → Strict (T x)
  hdeg : ∀ l, (D l).natDegree ≤ 3
  hD : ∀ y, OnLine (fun i => 1 + U i) m y → ∀ l, (D l).eval (y l) = (D 0).eval (y 0)
  hcur : ∀ y, OnLine (fun i => 1 + U i) m y → ∀ κ : ℝ, κ ^ 2 = 1 → 0 < cTh (fun i => 1 + U i) m y →
    64 * cTh (fun i => 1 + U i) m y ^ 3 * Ph (T (XX (fun i => 1 + U i) m κ y)) =
      (y 0 * y 1 * y 2) ^ 2 * (D 0).eval (y 0)

theorem cont_Th (V m y z : Fin 3 → ℝ) : Continuous fun r => cTh V m (seg y z r) := by
  unfold cTh cal csi cP seg; fun_prop

theorem cont_XX (V m y z : Fin 3 → ℝ) (κ : ℝ) {S : Set ℝ} (h : ∀ r ∈ S, 0 < cTh V m (seg y z r)) :
    ContinuousOn (fun r => XX V m κ (seg y z r)) S := by
  refine continuousOn_pi.2 fun i => ?_
  have h2 : Continuous fun r => cal V m (seg y z r) i := by unfold cal csi cP seg; fun_prop
  unfold XX
  refine continuousOn_const.add (ContinuousOn.mul (ContinuousOn.div continuousOn_const
    (continuousOn_const.mul (cont_Th V m y z).sqrt.continuousOn) fun r hr => ?_) h2.continuousOn)
  exact mul_ne_zero two_ne_zero (Real.sqrt_pos.2 (h r hr)).ne'

section
variable {U : Fin 3 → ℝ} {T : (Fin 3 → ℝ) → Tab} {D : Fin 3 → Polynomial ℝ}

local notation "Vv" => (fun i : Fin 3 => 1 + U i)

theorem Ctx.ph_pos (H : Ctx U T m D) (hy : OnLine Vv m y) {κ : ℝ} (hκ : κ ^ 2 = 1) (hT : 0 < cTh Vv m y)
    (h0 : ∀ l, y l ≠ 0) (hC : 0 < (D 0).eval (y 0)) : 0 < Ph (T (XX Vv m κ y)) := by
  have h := H.hcur y hy κ hκ hT
  have h1 : 0 < (y 0 * y 1 * y 2) ^ 2 * (D 0).eval (y 0) := by
    have : y 0 * y 1 * y 2 ≠ 0 := mul_ne_zero (mul_ne_zero (h0 0) (h0 1)) (h0 2)
    positivity
  rw [← h] at h1
  exact pos_of_mul_pos_right h1 (by positivity)

theorem Ctx.C_pos (H : Ctx U T m D) (hy : OnLine Vv m y) {κ : ℝ} (hκ : κ ^ 2 = 1) (hT : 0 < cTh Vv m y)
    (hP : 0 < Ph (T (XX Vv m κ y))) : 0 < (D 0).eval (y 0) := by
  have h := H.hcur y hy κ hκ hT
  have h1 : 0 < 64 * cTh Vv m y ^ 3 * Ph (T (XX Vv m κ y)) := by positivity
  rw [h] at h1
  exact pos_of_mul_pos_right h1 (sq_nonneg _)

/-- The path lemma along a segment of the line; the end point may be a pole. -/
theorem Ctx.path (h_path : path_st) (H : Ctx U T m D) (hy : OnLine Vv m y) (hz : OnLine Vv m z) {κ : ℝ}
    (hκ : κ ^ 2 = 1) (hTh : ∀ r ∈ Set.Icc (0:ℝ) 1, 0 < cTh Vv m (seg y z r))
    (h0 : ∀ r ∈ Set.Ico (0:ℝ) 1, ∀ l, seg y z r l ≠ 0)
    (hC : ∀ r ∈ Set.Ico (0:ℝ) 1, 0 < (D 0).eval (seg y z r 0)) (hg : Good (T (XX Vv m κ y))) :
    Good (T (XX Vv m κ z)) := by
  have hc := H.hT.comp_continuousOn (cont_XX Vv m y z κ hTh)
  have step : ∀ r ∈ Set.Ico (0:ℝ) 1, Good (T (XX Vv m κ (seg y z r))) := by
    intro r hr
    have hm : ∀ s ∈ Set.Icc (0:ℝ) 1, s * r ∈ Set.Ico (0:ℝ) 1 := fun s hs =>
      ⟨mul_nonneg hs.1 hr.1, by nlinarith [hs.1, hs.2, hr.1, hr.2]⟩
    have := h_path (fun s => T (XX Vv m κ (seg y z (s * r))))
      (hc.comp (f := fun s : ℝ => s * r) (by fun_prop) fun s hs => Set.Ico_subset_Icc_self (hm s hs))
      (fun s _ => H.h14 _)
      (fun s hs => H.ph_pos (seg_line hy hz _) hκ (hTh _ (Set.Ico_subset_Icc_self (hm s hs))) (h0 _ (hm s hs))
        (hC _ (hm s hs)))
      (by simpa only [zero_mul, seg_zero] using hg) 1 (Set.right_mem_Icc.2 zero_le_one)
    simpa only [one_mul] using this
  have hl := (hc 1 (Set.right_mem_Icc.2 zero_le_one)).mono Set.Ico_subset_Icc_self
  have := right_nhdsWithin_Ico_neBot (zero_lt_one' ℝ)
  have := good_of_tendsto hl (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr => step r hr) (H.h14 _)
  simpa only [Function.comp, seg_one] using this

variable {i j k : Fin 3}

/-- `Th > 0` in the region (B). -/
theorem thB (hU : ∀ i, 0 < U i) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hy : OnLine Vv m y) (hmj : 0 < m j)
    (hi : y i ≤ 0) (hj : cP Vv m y j < 0) : 0 < cTh Vv m y ∧ y j < 0 ∧ 0 < y k := by
  have h1 := line_y hy hij hjk hik
  have hyj : y j < 0 := by
    simp only [cP] at hj
    by_contra h
    rw [not_lt] at h
    linarith [hU j, mul_nonneg hmj.le h]
  have hyk : 0 < y k := by linarith
  refine ⟨?_, hyj, hyk⟩
  rcases hi.lt_or_eq with h | h
  · rw [cTh_eq hy hij.symm hik hjk]
    have : 0 < y i * y k * cP Vv m y j := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h hyk) hj
    positivity
  · refine (pole hy (κ := 1) (by norm_num) i h ?_ (hU i)).1
    rcases third hij hjk hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hyj.ne
    · exact hyk.ne'

theorem in01 {t : ℝ} (h : 0 < t * (1 - t)) : 0 < t ∧ t < 1 := by
  constructor <;> by_contra h' <;> rw [not_lt] at h' <;> nlinarith

/-- An end of (A) lies on an open face. -/
theorem Ctx.endpt (H : Ctx U T m D) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hy : OnLine Vv m y) (hmi : 0 < m i)
    (hmj : 0 < m j) (hi : cP Vv m y i = 0) (hj : cP Vv m y j < 0) :
    y i < 0 ∧ 0 < (D 0).eval (y 0) ∧ ∀ κ : ℝ, κ ^ 2 = 1 → Good (T (XX Vv m κ y)) := by
  have hyi : y i < 0 := by
    simp only [cP] at hi
    by_contra h
    rw [not_lt] at h
    linarith [H.hU i, mul_nonneg hmi.le h]
  obtain ⟨hT, hyj, hyk⟩ := thB H.hU hij hjk hik hy hmj hyi.le hj
  have hPk : 0 < cP Vv m y k := by linarith [line_P hy hij hjk hik]
  have key : ∀ κ : ℝ, κ ^ 2 = 1 → Strict (T (XX Vv m κ y)) := by
    intro κ hκ
    apply H.hface
    have hc : 0 < (κ / (2 * √(cTh Vv m y))) ^ 2 := by
      have := c_sq hκ hT
      by_contra h
      have h' : (κ / (2 * √(cTh Vv m y))) ^ 2 = 0 := le_antisymm (not_lt.1 h) (sq_nonneg _)
      rw [h'] at this; simp at this
    have ei := X_id hy hκ hT hij hjk hik
    have ej := X_id hy hκ hT hij.symm hik hjk
    have ek := X_id hy hκ hT hik.symm hij hjk.symm
    refine ⟨i, ?_, ?_⟩
    · rw [hi, mul_zero, mul_zero] at ei
      rcases mul_eq_zero.1 ei with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · intro l hl
      have : l = j ∨ l = k := by
        rcases fin_or i l with h | h | h
        · exact absurd h hl
        · rcases third hij hjk hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h]
        · rcases third hij hjk hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h]
      apply in01
      rcases this with rfl | rfl
      · rw [ej]
        exact mul_pos hc (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hyi hyk) hj)
      · rw [ek]
        exact mul_pos hc (mul_pos (mul_pos_of_neg_of_neg hyi hyj) hPk)
  exact ⟨hyi, H.C_pos hy (κ := 1) (by norm_num) hT (key 1 (by norm_num)).2, fun κ hκ => (key κ hκ).1⟩

/-- A zero of the cubic on a segment from an end of (A) to the pole beyond it. -/
theorem Ctx.zero (h_path : path_st) (H : Ctx U T m D) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hy : OnLine Vv m y) (hz : OnLine Vv m z) (hmi : 0 < m i) (hmj : 0 < m j)
    (hi : cP Vv m y i = 0) (hj : cP Vv m y j < 0) (hzi : z i = 0) (hzj : cP Vv m z j < 0) :
    ∃ w, OnLine Vv m w ∧ (D 0).eval (w 0) = 0 ∧ y i < w i ∧ w i < 0 ∧ cP Vv m w j < 0 := by
  obtain ⟨hyi, hC, hg⟩ := H.endpt hij hjk hik hy hmi hmj hi hj
  have hPj : ∀ r ∈ Set.Icc (0:ℝ) 1, cP Vv m (seg y z r) j < 0 := by
    intro r hr
    rw [seg_P]
    have h1 := hr.1
    have h2 := hr.2
    rcases h2.lt_or_eq with h | h
    · nlinarith [mul_nonneg h1 (neg_nonneg.2 hzj.le), mul_pos (sub_pos.2 h) (neg_pos.2 hj)]
    · rw [h]; linarith
  have hsi : ∀ r, seg y z r i = (1 - r) * y i := by intro r; simp only [seg, hzi]; ring
  by_contra hno
  have hno' : ∀ r ∈ Set.Ioo (0:ℝ) 1, (D 0).eval (seg y z r 0) ≠ 0 := by
    intro r hr h
    refine hno ⟨_, seg_line hy hz r, h, ?_, ?_, hPj r (Set.Ioo_subset_Icc_self hr)⟩
    · rw [hsi]; nlinarith [hr.1, hr.2]
    · rw [hsi]; nlinarith [hr.1, hr.2]
  have hB : ∀ r ∈ Set.Icc (0:ℝ) 1, _ := fun r hr => thB H.hU hij hjk hik (seg_line hy hz r) hmj
    (by rw [hsi]; nlinarith [hr.1, hr.2]) (hPj r hr)
  have hpos : ∀ r ∈ Set.Ico (0:ℝ) 1, 0 < (D 0).eval (seg y z r 0) := by
    intro r hr
    by_contra h
    rw [not_lt] at h
    have hcf : Continuous fun r => (D 0).eval (seg y z r 0) := by unfold seg; fun_prop
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hr.1 hcf.continuousOn
      ⟨h, by rw [seg_zero]; exact hC.le⟩
    have hs1 : s ≠ 0 := by
      rintro rfl
      simp only [seg_zero] at hs0
      exact hC.ne' hs0
    exact hno' s ⟨lt_of_le_of_ne hs.1 hs1.symm, lt_of_le_of_lt hs.2 hr.2⟩ hs0
  have hgz := H.path h_path hy hz (κ := 1) (by norm_num) (fun r hr => (hB r hr).1) ?_ hpos (hg 1 (by norm_num))
  · have hz1 := hB 1 (Set.right_mem_Icc.2 zero_le_one)
    rw [seg_one] at hz1
    have hne : z (i + 1) ≠ 0 := by
      rcases third hij hjk hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hz1.2.1.ne
      · exact hz1.2.2.ne'
    rcases (pole hz (κ := 1) (by norm_num) i hzi hne (H.hU i)).2 with h | h
    · rw [h] at hgz; exact (H.hq i).1 hgz
    · rw [h] at hgz; exact (H.hq i).2 hgz
  · intro r hr l
    have hb := hB r (Set.Ico_subset_Icc_self hr)
    have hii : seg y z r i ≠ 0 := by
      rw [hsi]; exact mul_ne_zero (sub_ne_zero.2 hr.2.ne') hyi.ne
    have : l = i ∨ l = j ∨ l = k := by
      rcases third hij hjk hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases fin_or i l with h | h | h <;> simp [h]
    rcases this with rfl | rfl | rfl
    · exact hii
    · exact hb.2.1.ne
    · exact hb.2.2.ne'

/-- The last path: from an end of (A) to a point inside (A). -/
theorem Ctx.last (h_path : path_st) (H : Ctx U T m D) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hy : OnLine Vv m y) (hz : OnLine Vv m z) (hmi : 0 < m i) (hmj : 0 < m j)
    (hi : cP Vv m y i = 0) (hj : cP Vv m y j < 0) (hzi : cP Vv m z i < 0) (hzj : cP Vv m z j < 0)
    (hC : ∀ r ∈ Set.Ico (0:ℝ) 1, 0 < (D 0).eval (seg y z r 0)) {κ : ℝ} (hκ : κ ^ 2 = 1) :
    Good (T (XX Vv m κ z)) := by
  obtain ⟨hyi, -, hg⟩ := H.endpt hij hjk hik hy hmi hmj hi hj
  have hPj : ∀ r ∈ Set.Icc (0:ℝ) 1, cP Vv m (seg y z r) j < 0 := by
    intro r hr
    rw [seg_P]
    have h1 := hr.1
    have h2 := hr.2
    rcases h2.lt_or_eq with h | h
    · nlinarith [mul_nonneg h1 (neg_nonneg.2 hzj.le), mul_pos (sub_pos.2 h) (neg_pos.2 hj)]
    · rw [h]; linarith
  have hzi' : z i < 0 := by
    simp only [cP] at hzi
    by_contra h
    rw [not_lt] at h
    linarith [H.hU i, mul_nonneg hmi.le h]
  have hsi : ∀ r ∈ Set.Icc (0:ℝ) 1, seg y z r i < 0 := by
    intro r hr
    simp only [seg]
    have h1 := hr.1
    have h2 := hr.2
    rcases h2.lt_or_eq with h | h
    · nlinarith [mul_nonneg h1 (neg_nonneg.2 hzi'.le), mul_pos (sub_pos.2 h) (neg_pos.2 hyi)]
    · rw [h]; linarith
  have hB : ∀ r ∈ Set.Icc (0:ℝ) 1, _ := fun r hr => thB H.hU hij hjk hik (seg_line hy hz r) hmj
    (hsi r hr).le (hPj r hr)
  refine H.path h_path hy hz hκ (fun r hr => (hB r hr).1) ?_ hC (hg κ hκ)
  intro r hr l
  have hb := hB r (Set.Ico_subset_Icc_self hr)
  have : l = i ∨ l = j ∨ l = k := by
    rcases third hij hjk hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases fin_or i l with h | h | h <;> simp [h]
  rcases this with rfl | rfl | rfl
  · exact (hsi r (Set.Ico_subset_Icc_self hr)).ne
  · exact hb.2.1.ne
  · exact hb.2.2.ne'

end

end CE

namespace CE

set_option maxRecDepth 20000
attribute [local irreducible] Ph

variable {V m y z : Fin 3 → ℝ}

theorem exists_pt (V m : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hm : m j ≠ m k) (t : ℝ) :
    ∃ y, OnLine V m y ∧ y i = t := by
  set A : ℝ := (1 - (V i + V j + V k) - m i * t + m k * t) / (m j - m k) with hA
  have hd : m j - m k ≠ 0 := sub_ne_zero.2 hm
  have hA' : A * (m j - m k) = 1 - (V i + V j + V k) - m i * t + m k * t := div_mul_cancel₀ _ hd
  refine ⟨fun l => if l = i then t else if l = j then A else -t - A, ⟨?_, ?_⟩, by simp⟩
  · rw [sum3 hij hjk hik]
    simp only [ite_true, ite_eq_right hij.symm, ite_eq_right hik.symm, ite_eq_right hjk.symm]; ring
  · rw [sum3 hij hjk hik, sum3 hij hjk hik]
    simp only [ite_true, ite_eq_right hij.symm, ite_eq_right hik.symm, ite_eq_right hjk.symm]; linear_combination hA'

section
variable {U : Fin 3 → ℝ} {T : (Fin 3 → ℝ) → Tab} {D : Fin 3 → Polynomial ℝ}

local notation "Vv" => (fun i : Fin 3 => 1 + U i)

variable {i j k : Fin 3}

/-- The line in the coordinates of `i` and `j`. -/
theorem line_ij (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hy : OnLine Vv m y) :
    (m i - m k) * y i + (m j - m k) * y j = - (2 + U i + U j + U k) := by
  have h1 := line_y hy hij hjk hik
  have h2 := line_m hy hij hjk hik
  linear_combination h2 - m k * h1

/-- The statement (O): one end of the segment and the zero beyond it. -/
theorem Ctx.beyond (h_path : path_st) (H : Ctx U T m D) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hmi : 0 < m i) (hmj : 0 < m j) (hik' : m k < m i) (hjk' : m k < m j)
    (hN : - (2 + U i + U j + U k) < (m i - m k) * (-((1 + U i) / m i)) + (m j - m k) * (-((1 + U j) / m j))) :
    ∃ y w, OnLine Vv m y ∧ OnLine Vv m w ∧ y i = -((1 + U i) / m i) ∧ cP Vv m y j < 0 ∧ 0 < (D 0).eval (y 0) ∧
      (D 0).eval (w 0) = 0 ∧ y i < w i ∧ w i < 0 ∧ cP Vv m w j < 0 := by
  obtain ⟨y, hy, hyi⟩ := exists_pt Vv m hij hjk hik hjk'.ne' (-((1 + U i) / m i))
  obtain ⟨z, hz, hzi⟩ := exists_pt Vv m hij hjk hik hjk'.ne' 0
  have hPi : cP Vv m y i = 0 := by simp only [cP, hyi]; field_simp; ring
  have ly := line_ij hij hjk hik hy
  have lz := line_ij hij hjk hik hz
  have hdj : 0 < m j - m k := sub_pos.2 hjk'
  have hdi : 0 < m i - m k := sub_pos.2 hik'
  have aux : ∀ t : ℝ, t < -((1 + U j) / m j) → 1 + U j + m j * t < 0 := by
    intro t ht
    have := mul_lt_mul_of_pos_left ht hmj
    have e : m j * -((1 + U j) / m j) = - (1 + U j) := by field_simp
    linarith
  have hyj : y j < -((1 + U j) / m j) := by
    rw [hyi] at ly
    exact lt_of_mul_lt_mul_left (by linarith) hdj.le
  have hyi0 : y i < 0 := by
    have : 0 < (1 + U i) / m i := div_pos (by linarith [H.hU i]) hmi
    rw [hyi]; linarith
  have hzj : z j < y j := by
    rw [hzi] at lz
    have : (m i - m k) * y i < 0 := mul_neg_of_pos_of_neg hdi hyi0
    exact lt_of_mul_lt_mul_left (by linarith) hdj.le
  have hPj : cP Vv m y j < 0 := aux _ hyj
  have hPzj : cP Vv m z j < 0 := aux _ (hzj.trans hyj)
  obtain ⟨w, hw, hw0, h1, h2, h3⟩ := H.zero h_path hij hjk hik hy hz hmi hmj hPi hPj hzi hPzj
  exact ⟨y, w, hy, hw, hyi, hPj, (H.endpt hij hjk hik hy hmi hmj hPi hPj).2.1, hw0, h1, h2, h3⟩

theorem lt_of_P {t : ℝ} {i : Fin 3} (hmi : 0 < m i) (h : 1 + U i + m i * t < 0) : t < -((1 + U i) / m i) := by
  have e : m i * -((1 + U i) / m i) = - (1 + U i) := by field_simp
  exact lt_of_mul_lt_mul_left (by linarith) hmi.le

theorem P_of_eq {i : Fin 3} (hmi : 0 < m i) (h : y i = -((1 + U i) / m i)) : cP Vv m y i = 0 := by
  simp only [cP, h]; field_simp; ring

/-- Case 1: `m k` is the smallest. -/
theorem Ctx.case1 (h_path : path_st) (H : Ctx U T m D) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hmi : 0 < m i) (hmj : 0 < m j) (hik' : m k < m i) (hjk' : m k < m j)
    (hx : OnLine Vv m z) (hxi : cP Vv m z i < 0) (hxj : cP Vv m z j < 0) {κ : ℝ} (hκ : κ ^ 2 = 1) :
    Good (T (XX Vv m κ z)) := by
  have hdj : 0 < m j - m k := sub_pos.2 hjk'
  have hdi : 0 < m i - m k := sub_pos.2 hik'
  have lx := line_ij hij hjk hik hx
  have hzi := lt_of_P (U := U) hmi hxi
  have hzj := lt_of_P (U := U) hmj hxj
  have hN : - (2 + U i + U j + U k) < (m i - m k) * (-((1 + U i) / m i)) + (m j - m k) * (-((1 + U j) / m j)) := by
    rw [← lx]
    exact add_lt_add (mul_lt_mul_of_pos_left hzi hdi) (mul_lt_mul_of_pos_left hzj hdj)
  obtain ⟨y1, w1, hy1, hw1, e1, P1, C1, Z1, a1, b1, -⟩ := H.beyond h_path hij hjk hik hmi hmj hik' hjk' hN
  obtain ⟨y2, w2, hy2, hw2, e2, P2, C2, Z2, a2, b2, -⟩ := H.beyond h_path hij.symm hik hjk hmj hmi hjk' hik'
    (by linarith)
  have ly2 := line_ij hij hjk hik hy2
  have lw2 := line_ij hij hjk hik hw2
  have o1 : w2 i < y2 i := by
    have := mul_lt_mul_of_pos_left a2 hdj
    exact lt_of_mul_lt_mul_left (by linarith) hdi.le
  have o2 : y2 i < z i := by
    rw [e2] at ly2
    have := mul_lt_mul_of_pos_left hzj hdj
    exact lt_of_mul_lt_mul_left (by linarith) hdi.le
  have o3 : z i < y1 i := by rw [e1]; exact hzi
  refine H.last h_path hij hjk hik hy1 hx hmi hmj (P_of_eq hmi e1) P1 hxi hxj ?_ hκ
  intro r hr
  rw [← H.hD _ (seg_line hy1 hx r) i]
  have hs : seg y1 z r i = y1 i - r * (y1 i - z i) := by simp only [seg]; ring
  have r0 := hr.1
  have r1 := hr.2.le
  refine K1 (H.hdeg i) o1 (d := y1 i) ?_ ?_ a1 ?_ ?_ ?_ ?_
  · rw [hs]; nlinarith
  · rw [hs]; nlinarith
  · rw [H.hD _ hw2 i]; exact Z2
  · rw [H.hD _ hw1 i]; exact Z1
  · rw [H.hD _ hy2 i]; exact C2
  · rw [H.hD _ hy1 i]; exact C1

/-- Case 2: `m k` is between the two others. -/
theorem Ctx.case2 (h_path : path_st) (H : Ctx U T m D) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hmj : 0 < m j) (hik' : m k < m i) (hjk' : m j < m k)
    (hx : OnLine Vv m z) (hxi : cP Vv m z i < 0) (hxj : cP Vv m z j < 0) {κ : ℝ} (hκ : κ ^ 2 = 1) :
    Good (T (XX Vv m κ z)) := by
  have hmk : 0 < m k := hmj.trans hjk'
  have hmi : 0 < m i := hmk.trans hik'
  have hUi := H.hU i
  have hUj := H.hU j
  have hUk := H.hU k
  have hdj : 0 < m k - m j := sub_pos.2 hjk'
  have hdi : 0 < m i - m k := sub_pos.2 hik'
  have hzj := lt_of_P (U := U) hmj hxj
  have hj0 : 0 < (1 + U j) / m j := by positivity
  have hi0 : 0 < (1 + U i) / m i := by positivity
  have hk0 : 0 < (1 + U k) / m k := by positivity
  -- `P i < 0` whenever `y j ≤ 0`
  have hPi : ∀ y, OnLine Vv m y → y j ≤ 0 → cP Vv m y i < 0 := by
    intro y hy hyj
    have l := line_ij hij hjk hik hy
    have h1 : (m k - m j) * y j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hdj.le hyj
    have h2 : (m i - m k) * y i ≤ - (2 + U i + U j + U k) := by linarith
    have h3 : y i < 0 := by
      by_contra h
      rw [not_lt] at h
      linarith [mul_nonneg hdi.le h]
    have h4 : m k * y i < 0 := mul_neg_of_pos_of_neg hmk h3
    simp only [cP]
    linarith
  obtain ⟨y0, hy0, e0⟩ := exists_pt Vv m hij.symm hik hjk hik'.ne' (-((1 + U j) / m j))
  obtain ⟨p, hp, ep⟩ := exists_pt Vv m hij.symm hik hjk hik'.ne' 0
  have Q0 : cP Vv m y0 j = 0 := P_of_eq hmj e0
  have P0 := hPi y0 hy0 (by rw [e0]; linarith)
  obtain ⟨-, C0, -⟩ := H.endpt hij.symm hik hjk hy0 hmj hmi Q0 P0
  obtain ⟨w0, hw0, Z0, a0, b0, -⟩ := H.zero h_path hij.symm hik hjk hy0 hp hmj hmi Q0 P0 ep (hPi p hp ep.le)
  have hN : - (2 + U i + U k + U j) < (m i - m j) * (-((1 + U i) / m i)) + (m k - m j) * (-((1 + U k) / m k)) := by
    have e1 : m i * ((1 + U i) / m i) = 1 + U i := by field_simp
    have e2 : m k * ((1 + U k) / m k) = 1 + U k := by field_simp
    have := mul_pos hmj hi0
    have := mul_pos hmj hk0
    linarith
  obtain ⟨y1, w1, hy1, hw1, e1, P1, C1, Z1, a1, b1, c1⟩ := H.beyond h_path hik hjk.symm hij hmi hmk (hjk'.trans hik')
    hjk' hN
  obtain ⟨y2, w2, hy2, hw2, e2, P2, C2, Z2, a2, b2, c2⟩ := H.beyond h_path hik.symm hij hjk.symm hmk hmi hjk'
    (hjk'.trans hik') (by linarith)
  have w1k := lt_of_P (U := U) hmk c1
  have w2i := lt_of_P (U := U) hmi c2
  have s1 := line_y hw1 hij hjk hik
  have s2 := line_y hw2 hij hjk hik
  have hne : w1 j ≠ w2 j := by
    intro h
    have l1 := line_ij hij hjk hik hw1
    have l2 := line_ij hij hjk hik hw2
    rw [h] at l1
    have : (m i - m k) * (w1 i - w2 i) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  refine H.last h_path hij.symm hik hjk hy0 hx hmj hmi Q0 P0 hxj hxi ?_ hκ
  intro r hr
  rw [← H.hD _ (seg_line hy0 hx r) j]
  have hs : seg y0 z r j = y0 j - r * (y0 j - z j) := by simp only [seg]; ring
  refine K2 (H.hdeg j) (d := y0 j) a0 (r2 := w1 j) (r3 := w2 j) (by linarith) (by linarith) (by linarith) (by linarith)
    hne ?_ ?_ ?_ ?_ ?_
  · rw [H.hD _ hw0 j]; exact Z0
  · rw [H.hD _ hw1 j]; exact Z1
  · rw [H.hD _ hw2 j]; exact Z2
  · rw [H.hD _ hy0 j]; exact C0
  · rw [hs]
    have := mul_nonneg hr.1 (by linarith : 0 ≤ y0 j - z j)
    linarith

theorem Ctx.core (h_path : path_st) (H : Ctx U T m D) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hmi : 0 < m i) (hmj : 0 < m j) (hik' : m i ≠ m k) (hjk' : m j ≠ m k)
    (hx : OnLine Vv m z) (hxi : cP Vv m z i < 0) (hxj : cP Vv m z j < 0) {κ : ℝ} (hκ : κ ^ 2 = 1) :
    Good (T (XX Vv m κ z)) := by
  rcases lt_or_gt_of_ne hik' with h1 | h1 <;> rcases lt_or_gt_of_ne hjk' with h2 | h2
  · exfalso
    have l := line_ij hij hjk hik hx
    have hzi := lt_of_P (U := U) hmi hxi
    have hzj := lt_of_P (U := U) hmj hxj
    have hj0 : 0 < (1 + U j) / m j := div_pos (by linarith [H.hU j]) hmj
    have hi0 : 0 < (1 + U i) / m i := div_pos (by linarith [H.hU i]) hmi
    have := mul_pos_of_neg_of_neg (sub_neg.2 h1) (by linarith : z i < 0)
    have := mul_pos_of_neg_of_neg (sub_neg.2 h2) (by linarith : z j < 0)
    linarith [H.hU i, H.hU j, H.hU k]
  · exact H.case2 h_path hij.symm hik hjk hmi h2 h1 hx hxj hxi hκ
  · exact H.case2 h_path hij hjk hik hmj h1 h2 hx hxi hxj hκ
  · exact H.case1 h_path hij hjk hik hmi hmj h1 h2 hx hxi hxj hκ

end

end CE

namespace CE

set_option maxRecDepth 20000
attribute [local irreducible] Ph

/-- The hypotheses of `cube_end_st` on the curve, for one choice of `m`. -/
theorem mk_ctx {U : Fin 3 → ℝ} {T : (Fin 3 → ℝ) → Tab} (hU : ∀ i, 0 < U i) (hT : Continuous T)
    (h14 : ∀ x, 0 < T x 14) (hq : ∀ i, ¬ Good (T (qpt U i)) ∧ ¬ Good (T (1 - qpt U i)))
    (hface : ∀ x, OpenFace x → Strict (T x)) {m y0 : Fin 3 → ℝ} (h01 : m 0 ≠ m 1) (h12 : m 1 ≠ m 2) (h20 : m 2 ≠ m 0)
    (hy0 : OnLine (fun i => 1 + U i) m y0) {C : Polynomial ℝ} (hC : C.natDegree ≤ 3)
    (h : ∀ s c : ℝ, let y : Fin 3 → ℝ := fun i => y0 i + s * (m (i + 1) - m (i + 2))
      0 < cTh (fun i => 1 + U i) m y → c ^ 2 * (4 * cTh (fun i => 1 + U i) m y) = 1 →
      64 * cTh (fun i => 1 + U i) m y ^ 3 * Ph (T fun i => 1 / 2 + c * cal (fun i => 1 + U i) m y i) =
        (y 0 * y 1 * y 2) ^ 2 * C.eval s) : ∃ D, Ctx U T m D := by
  have hη : ∀ l : Fin 3, m (l + 1) - m (l + 2) ≠ 0 := by
    intro l
    apply sub_ne_zero.2
    fin_cases l
    · exact h12
    · exact h20
    · exact h01
  have hs : ∀ y, OnLine (fun i => 1 + U i) m y → ∃ s, ∀ l, y l = y0 l + s * (m (l + 1) - m (l + 2)) := by
    intro y hy
    obtain ⟨a1, a2⟩ := hy0
    obtain ⟨b1, b2⟩ := hy
    simp only [Fin.sum_univ_three] at a1 a2 b1 b2
    have hd : m 1 - m 2 ≠ 0 := sub_ne_zero.2 h12
    set s : ℝ := (y 0 - y0 0) / (m 1 - m 2) with hsdef
    have hs : s * (m 1 - m 2) = y 0 - y0 0 := div_mul_cancel₀ _ hd
    have q1 : (y 1 - y0 1 - s * (m 2 - m 0)) * (m 1 - m 2) = 0 := by
      linear_combination b2 - a2 - m 2 * (b1 - a1) - (m 2 - m 0) * hs
    have q1' := (mul_eq_zero.1 q1).resolve_right hd
    refine ⟨s, fun l => ?_⟩
    fin_cases l
    · show y 0 = y0 0 + s * (m 1 - m 2)
      linarith
    · show y 1 = y0 1 + s * (m 2 - m 0)
      linarith
    · show y 2 = y0 2 + s * (m 0 - m 1)
      linarith
  let D : Fin 3 → Polynomial ℝ := fun l =>
    C.comp (Polynomial.C (m (l + 1) - m (l + 2))⁻¹ * (Polynomial.X - Polynomial.C (y0 l)))
  have hDe : ∀ l s, (D l).eval (y0 l + s * (m (l + 1) - m (l + 2))) = C.eval s := by
    intro l s
    simp only [D, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    congr 1
    have := hη l
    field_simp
    ring
  refine ⟨D, hU, hT, h14, hq, hface, ?_, ?_, ?_⟩
  · intro l
    simp only [D]
    rw [Polynomial.natDegree_comp]
    have : (Polynomial.C (m (l + 1) - m (l + 2))⁻¹ * (Polynomial.X - Polynomial.C (y0 l))).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C_le _)
    calc _ ≤ 3 * 1 := Nat.mul_le_mul hC this
      _ = 3 := rfl
  · intro y hy l
    obtain ⟨s, hs⟩ := hs y hy
    rw [hs l, hs 0, hDe, hDe]
  · intro y hy κ hκ hTh
    obtain ⟨s, hs⟩ := hs y hy
    have hyf : y = fun i => y0 i + s * (m (i + 1) - m (i + 2)) := funext hs
    have h' := h s (κ / (2 * √(cTh (fun i => 1 + U i) m y)))
    simp only at h'
    rw [← hyf] at h'
    have h2 := h' hTh (c_sq hκ hTh)
    have e : (D 0).eval (y 0) = C.eval s := by rw [hs 0, hDe]
    rw [e, hs 0, hs 1, hs 2]
    exact h2

/-! ## The curve through a generic point of the cube -/

def ee (x : Fin 3 → ℝ) (l : Fin 3) : ℝ := (x l - x (l + 1)) * (x l - x (l + 2))
def mm (U x : Fin 3 → ℝ) (l : Fin 3) : ℝ := x l * (1 - x l) + (1 + U l) * ee x l
noncomputable def ys (x : Fin 3 → ℝ) (l : Fin 3) : ℝ := - 1 / ee x l

theorem ee_eq (x : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ee x i = (x i - x j) * (x i - x k) := by
  unfold ee
  rcases third hij hjk hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring

section
variable {U x : Fin 3 → ℝ} (h01 : x 0 ≠ x 1) (h12 : x 1 ≠ x 2) (h20 : x 2 ≠ x 0)
include h01 h12 h20

theorem ys_P (l : Fin 3) : cP (fun i => 1 + U i) (mm U x) (ys x) l = x l * (1 - x l) * ys x l := by
  have : ee x l ≠ 0 := by
    unfold ee
    fin_cases l
    · exact mul_ne_zero (sub_ne_zero.2 h01) (sub_ne_zero.2 h20.symm)
    · exact mul_ne_zero (sub_ne_zero.2 h12) (sub_ne_zero.2 h01.symm)
    · exact mul_ne_zero (sub_ne_zero.2 h20) (sub_ne_zero.2 h12.symm)
  unfold cP mm ys
  field_simp
  ring

omit h01 h12 h20 in
theorem ys_vals : ys x 0 = -1 / ((x 0 - x 1) * (x 0 - x 2)) ∧ ys x 1 = -1 / ((x 1 - x 2) * (x 1 - x 0)) ∧
    ys x 2 = -1 / ((x 2 - x 0) * (x 2 - x 1)) := ⟨rfl, rfl, rfl⟩

theorem ys_line : OnLine (fun i => 1 + U i) (mm U x) (ys x) := by
  have d1 := sub_ne_zero.2 h01
  have d2 := sub_ne_zero.2 h12
  have d3 := sub_ne_zero.2 h20
  have d1' := sub_ne_zero.2 h01.symm
  have d2' := sub_ne_zero.2 h12.symm
  have d3' := sub_ne_zero.2 h20.symm
  obtain ⟨v0, v1, v2⟩ := ys_vals (x := x)
  have e1 : ys x 0 + ys x 1 + ys x 2 = 0 := by
    rw [v0, v1, v2]
    have a : x 0 - x 2 = -(x 2 - x 0) := by ring
    have b : x 1 - x 0 = -(x 0 - x 1) := by ring
    have c : x 2 - x 1 = -(x 1 - x 2) := by ring
    rw [a, b, c]
    field_simp
    ring
  have e2 : x 0 * (1 - x 0) * ys x 0 + x 1 * (1 - x 1) * ys x 1 + x 2 * (1 - x 2) * ys x 2 = 1 := by
    rw [v0, v1, v2]
    have a : x 0 - x 2 = -(x 2 - x 0) := by ring
    have b : x 1 - x 0 = -(x 0 - x 1) := by ring
    have c : x 2 - x 1 = -(x 1 - x 2) := by ring
    rw [a, b, c]
    field_simp
    ring
  constructor
  · rw [Fin.sum_univ_three]; exact e1
  · have p0 := ys_P (U := U) h01 h12 h20 0
    have p1 := ys_P (U := U) h01 h12 h20 1
    have p2 := ys_P (U := U) h01 h12 h20 2
    simp only [cP] at p0 p1 p2
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    linarith

theorem ys_cal (l : Fin 3) : cal (fun i => 1 + U i) (mm U x) (ys x) l =
    (x l - 1 / 2) / ((x 1 - x 2) * (x 2 - x 0) * (x 0 - x 1)) := by
  have d1 := sub_ne_zero.2 h01
  have d2 := sub_ne_zero.2 h12
  have d3 := sub_ne_zero.2 h20
  obtain ⟨v0, v1, v2⟩ := ys_vals (x := x)
  have p0 := ys_P (U := U) h01 h12 h20 0
  have p1 := ys_P (U := U) h01 h12 h20 1
  have p2 := ys_P (U := U) h01 h12 h20 2
  have a : x 0 - x 2 = -(x 2 - x 0) := by ring
  have b : x 1 - x 0 = -(x 0 - x 1) := by ring
  have c : x 2 - x 1 = -(x 1 - x 2) := by ring
  rw [a] at v0
  rw [b] at v1
  rw [c] at v2
  have s0 : csi (fun i => 1 + U i) (mm U x) (ys x) 0 = (1 - x 1 - x 2) * (-1 / ((x 1 - x 2) * (x 2 - x 0) * (x 0 - x 1))) := by
    show ys x 1 * cP _ _ _ 2 - ys x 2 * cP _ _ _ 1 = _
    rw [p1, p2, v1, v2]; field_simp; ring
  have s1 : csi (fun i => 1 + U i) (mm U x) (ys x) 1 = (1 - x 2 - x 0) * (-1 / ((x 1 - x 2) * (x 2 - x 0) * (x 0 - x 1))) := by
    show ys x 2 * cP _ _ _ 0 - ys x 0 * cP _ _ _ 2 = _
    rw [p0, p2, v0, v2]; field_simp; ring
  have s2 : csi (fun i => 1 + U i) (mm U x) (ys x) 2 = (1 - x 0 - x 1) * (-1 / ((x 1 - x 2) * (x 2 - x 0) * (x 0 - x 1))) := by
    show ys x 0 * cP _ _ _ 1 - ys x 1 * cP _ _ _ 0 = _
    rw [p0, p1, v0, v1]; field_simp; ring
  fin_cases l
  · show (csi _ _ _ 1 + csi _ _ _ 2 - csi _ _ _ 0) / 2 = _
    rw [s0, s1, s2]; simp only [Fin.zero_eta]; ring
  · show (csi _ _ _ 2 + csi _ _ _ 0 - csi _ _ _ 1) / 2 = _
    rw [s0, s1, s2]; simp only [Fin.mk_one]; ring
  · show (csi _ _ _ 0 + csi _ _ _ 1 - csi _ _ _ 2) / 2 = _
    rw [s0, s1, s2]; simp only [Fin.reduceFinMk]; ring

theorem ys_Th : cTh (fun i => 1 + U i) (mm U x) (ys x) =
    1 / (4 * ((x 1 - x 2) * (x 2 - x 0) * (x 0 - x 1)) ^ 2) := by
  have d1 := sub_ne_zero.2 h01
  have d2 := sub_ne_zero.2 h12
  have d3 := sub_ne_zero.2 h20
  obtain ⟨v0, v1, v2⟩ := ys_vals (x := x)
  unfold cTh
  rw [ys_cal h01 h12 h20, ys_P h01 h12 h20, v0, v1, v2]
  have a : x 0 - x 2 = -(x 2 - x 0) := by ring
  have b : x 1 - x 0 = -(x 0 - x 1) := by ring
  have c : x 2 - x 1 = -(x 1 - x 2) := by ring
  rw [a, b, c]
  field_simp
  ring

theorem ys_XX : ∃ κ : ℝ, κ ^ 2 = 1 ∧ XX (fun i => 1 + U i) (mm U x) κ (ys x) = x := by
  have d1 := sub_ne_zero.2 h01
  have d2 := sub_ne_zero.2 h12
  have d3 := sub_ne_zero.2 h20
  have hc : (x 1 - x 2) * (x 2 - x 0) * (x 0 - x 1) ≠ 0 := mul_ne_zero (mul_ne_zero d2 d3) d1
  have hT := ys_Th (U := U) h01 h12 h20
  have hC := ys_cal (U := U) h01 h12 h20
  generalize (x 1 - x 2) * (x 2 - x 0) * (x 0 - x 1) = c at *
  have hac : 0 < |c| := abs_pos.2 hc
  refine ⟨c / |c|, by rw [div_pow, sq_abs]; field_simp, ?_⟩
  have hs : √(cTh (fun i => 1 + U i) (mm U x) (ys x)) = 1 / (2 * |c|) := by
    rw [hT, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have : |c| * |c| = c ^ 2 := by rw [← sq, sq_abs]
    rw [div_mul_div_comm, ← this]; ring
  funext l
  unfold XX
  rw [hs, hC]
  field_simp
  ring

end

theorem middle {x : Fin 3 → ℝ} (h01 : x 0 ≠ x 1) (h12 : x 1 ≠ x 2) (h20 : x 2 ≠ x 0) :
    ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ x i < x k ∧ x k < x j := by
  rcases lt_or_gt_of_ne h01 with a | a <;> rcases lt_or_gt_of_ne h12 with b | b <;>
    rcases lt_or_gt_of_ne h20 with c | c
  · linarith
  · exact ⟨0, 2, 1, by decide, by decide, by decide, a, b⟩
  · exact ⟨2, 1, 0, by decide, by decide, by decide, c, a⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, c, b⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, b, c⟩
  · exact ⟨1, 2, 0, by decide, by decide, by decide, a, c⟩
  · exact ⟨2, 0, 1, by decide, by decide, by decide, b, a⟩
  · linarith

end CE

namespace CE

set_option maxRecDepth 20000
attribute [local irreducible] Ph

/-- Generic points of the open cube. -/
def Gen (U x : Fin 3 → ℝ) : Prop := (∀ i, 0 < x i ∧ x i < 1) ∧ (x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 2 ≠ x 0) ∧
  (mm U x 0 ≠ mm U x 1 ∧ mm U x 1 ≠ mm U x 2 ∧ mm U x 2 ≠ mm U x 0)

/-- `a + b ε + c ε ^ 2` with `c ≠ 0` does not vanish for small `ε > 0`. -/
theorem quad_ne {a b c : ℝ} (hc : c ≠ 0) : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), a + b * ε + c * ε ^ 2 ≠ 0 := by
  have h0 : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), ε ≠ 0 :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun ε h => ne_of_gt h
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · filter_upwards [h0] with ε h
      rw [ha, hb]; simpa using ⟨hc, h⟩
    · have : ∀ᶠ ε in nhds (0:ℝ), b + c * ε ≠ 0 :=
        (by fun_prop : Continuous fun ε : ℝ => b + c * ε).continuousAt.eventually_ne (by simpa using hb)
      filter_upwards [h0, nhdsWithin_le_nhds this] with ε h1 h2
      have : a + b * ε + c * ε ^ 2 = ε * (b + c * ε) := by rw [ha]; ring
      rw [this]; exact mul_ne_zero h1 h2
  · exact nhdsWithin_le_nhds
      ((by fun_prop : Continuous fun ε : ℝ => a + b * ε + c * ε ^ 2).continuousAt.eventually_ne (by simpa using ha))

theorem lin_ne {a b : ℝ} (hb : b ≠ 0) : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), a + b * ε ≠ 0 := by
  have h0 : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), ε ≠ 0 :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun ε h => ne_of_gt h
  by_cases ha : a = 0
  · filter_upwards [h0] with ε h
    rw [ha]; simpa using ⟨hb, h⟩
  · exact nhdsWithin_le_nhds
      ((by fun_prop : Continuous fun ε : ℝ => a + b * ε).continuousAt.eventually_ne (by simpa using ha))

/-- The direction in which every point becomes generic. -/
def dir (t : ℝ) : Fin 3 → ℝ := ![0, 1, -t]

/-- Leading coefficient of `mm` along `dir t`. -/
def lead (U : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![-(1 + U 0) * t, U 1 + (1 + U 1) * t, U 2 * t ^ 2 + (1 + U 2) * t]

theorem mm_dir (U x : Fin 3 → ℝ) (t : ℝ) (l : Fin 3) : ∃ a b : ℝ, ∀ ε : ℝ,
    mm U (x + ε • dir t) l = a + b * ε + lead U t l * ε ^ 2 := by
  have e0 : ∀ ε : ℝ, (x + ε • dir t) 0 = x 0 := by intro ε; simp [dir]
  have e1 : ∀ ε : ℝ, (x + ε • dir t) 1 = x 1 + ε := by intro ε; simp [dir]
  have e2 : ∀ ε : ℝ, (x + ε • dir t) 2 = x 2 - ε * t := by intro ε; simp [dir]; ring
  fin_cases l
  · refine ⟨x 0 * (1 - x 0) + (1 + U 0) * ((x 0 - x 1) * (x 0 - x 2)), (1 + U 0) * ((x 0 - x 1) * t - (x 0 - x 2)),
      fun ε => ?_⟩
    show (x + ε • dir t) 0 * (1 - (x + ε • dir t) 0) + (1 + U 0) * (((x + ε • dir t) 0 - (x + ε • dir t) 1) *
      ((x + ε • dir t) 0 - (x + ε • dir t) 2)) = _
    rw [e0, e1, e2]
    show _ = _ + -(1 + U 0) * t * ε ^ 2
    ring
  · refine ⟨x 1 * (1 - x 1) + (1 + U 1) * ((x 1 - x 2) * (x 1 - x 0)),
      1 - 2 * x 1 + (1 + U 1) * ((x 1 - x 2) + (1 + t) * (x 1 - x 0)), fun ε => ?_⟩
    show (x + ε • dir t) 1 * (1 - (x + ε • dir t) 1) + (1 + U 1) * (((x + ε • dir t) 1 - (x + ε • dir t) 2) *
      ((x + ε • dir t) 1 - (x + ε • dir t) 0)) = _
    rw [e0, e1, e2]
    show _ = _ + (U 1 + (1 + U 1) * t) * ε ^ 2
    ring
  · refine ⟨x 2 * (1 - x 2) + (1 + U 2) * ((x 2 - x 0) * (x 2 - x 1)),
      -t * (1 - 2 * x 2) + (1 + U 2) * (-(1 + t) * (x 2 - x 0) - t * (x 2 - x 1)), fun ε => ?_⟩
    show (x + ε • dir t) 2 * (1 - (x + ε • dir t) 2) + (1 + U 2) * (((x + ε • dir t) 2 - (x + ε • dir t) 0) *
      ((x + ε • dir t) 2 - (x + ε • dir t) 1)) = _
    rw [e0, e1, e2]
    show _ = _ + (U 2 * t ^ 2 + (1 + U 2) * t) * ε ^ 2
    ring

theorem mm_ne (U x : Fin 3 → ℝ) (t : ℝ) {k l : Fin 3} (h : lead U t k - lead U t l ≠ 0) :
    ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), mm U (x + ε • dir t) k ≠ mm U (x + ε • dir t) l := by
  obtain ⟨a, b, h1⟩ := mm_dir U x t k
  obtain ⟨a', b', h2⟩ := mm_dir U x t l
  filter_upwards [quad_ne (a := a - a') (b := b - b') h] with ε hε h3
  rw [h1, h2] at h3
  apply hε
  linear_combination h3

theorem gen_dense {U x : Fin 3 → ℝ} (hU : ∀ i, 0 < U i) (hx : ∀ i, 0 < x i ∧ x i < 1) : ∃ t : ℝ,
    ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), Gen U (x + ε • dir t) := by
  have h0 := hU 0
  have h1 := hU 1
  have h2 := hU 2
  obtain ⟨t, ht1, ht⟩ : ∃ t : ℝ, 1 ≤ t ∧ 1 + 2 * U 1 < U 2 * t := by
    refine ⟨1 + (1 + 2 * U 1) / U 2, by linarith [div_pos (by linarith : 0 < 1 + 2 * U 1) h2], ?_⟩
    have : U 2 * (1 + (1 + 2 * U 1) / U 2) = U 2 + (1 + 2 * U 1) := by field_simp
    linarith
  have ht0 : 0 < t := by linarith
  have l0 : lead U t 0 = -(1 + U 0) * t := rfl
  have l1 : lead U t 1 = U 1 + (1 + U 1) * t := rfl
  have l2 : lead U t 2 = U 2 * t ^ 2 + (1 + U 2) * t := rfl
  have q0 : lead U t 0 < 0 := by rw [l0]; nlinarith
  have q1 : 0 < lead U t 1 := by rw [l1]; positivity
  have q2 : lead U t 1 < lead U t 2 := by
    rw [l1, l2]
    nlinarith [mul_lt_mul_of_pos_right ht ht0, mul_pos h2 ht0, mul_le_mul_of_nonneg_left ht1 h1.le]
  have e0 : ∀ ε : ℝ, (x + ε • dir t) 0 = x 0 := by intro ε; simp [dir]
  have e1 : ∀ ε : ℝ, (x + ε • dir t) 1 = x 1 + ε := by intro ε; simp [dir]
  have e2 : ∀ ε : ℝ, (x + ε • dir t) 2 = x 2 - ε * t := by intro ε; simp [dir]; ring
  refine ⟨t, ?_⟩
  have ho : ∀ i, ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < (x + ε • dir t) i ∧ (x + ε • dir t) i < 1 := by
    intro i
    have hc : ContinuousAt (fun ε : ℝ => (x + ε • dir t) i) 0 := by
      have : (fun ε : ℝ => (x + ε • dir t) i) = fun ε => x i + ε * dir t i := by funext ε; simp
      rw [this]; fun_prop
    have h3 : (fun ε : ℝ => (x + ε • dir t) i) 0 = x i := by simp
    refine nhdsWithin_le_nhds (hc.eventually (p := fun z => 0 < z ∧ z < 1) ?_)
    rw [h3]
    exact Ioo_mem_nhds (hx i).1 (hx i).2
  filter_upwards [ho 0, ho 1, ho 2, lin_ne (a := x 0 - x 1) (b := -1) (by norm_num),
    lin_ne (a := x 1 - x 2) (b := 1 + t) (by positivity), lin_ne (a := x 2 - x 0) (b := -t) (by linarith [ht0] |> fun h : -t < 0 => h.ne),
    mm_ne U x t (k := 0) (l := 1) (by linarith [q0, q1] |> fun h : lead U t 0 - lead U t 1 < 0 => h.ne),
    mm_ne U x t (k := 1) (l := 2) (by linarith [q2] |> fun h : lead U t 1 - lead U t 2 < 0 => h.ne),
    mm_ne U x t (k := 2) (l := 0) (by linarith [q0, q1, q2] |> fun h : 0 < lead U t 2 - lead U t 0 => h.ne')]
    with ε a0 a1 a2 b0 b1 b2 c0 c1 c2
  refine ⟨?_, ⟨?_, ?_, ?_⟩, c0, c1, c2⟩
  · intro i; fin_cases i <;> assumption
  · rw [e0, e1]; intro h; apply b0; linarith
  · rw [e1, e2]; intro h; apply b1; linarith
  · rw [e0, e2]; intro h; apply b2; linarith

end CE

open CE in
theorem cube_end_pf (h_path : path_st) : cube_end_st := by
  intro U T hU hT h14 hq hcurve hface x hx
  have hgen : ∀ x, Gen U x → Good (T x) := by
    rintro x ⟨hx, ⟨h01, h12, h20⟩, m01, m12, m20⟩
    obtain ⟨C, hC, h⟩ := hcurve (mm U x) (ys x) m01 m12 m20 (ys_line h01 h12 h20)
    obtain ⟨D, H⟩ := mk_ctx hU hT h14 hq hface m01 m12 m20 (ys_line h01 h12 h20) hC h
    obtain ⟨κ, hκ, hX⟩ := ys_XX (U := U) h01 h12 h20
    obtain ⟨i, j, k, hij, hjk, hik, a, b⟩ := middle h01 h12 h20
    have ei : 0 < ee x i := by
      rw [ee_eq x hij hjk hik]; exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have ej : 0 < ee x j := by
      rw [ee_eq x hij.symm hik hjk]; exact mul_pos (by linarith) (by linarith)
    have mpos : ∀ l, 0 < ee x l → 0 < mm U x l := by
      intro l hl
      have h1 := mul_pos (hx l).1 (sub_pos.2 (hx l).2)
      have h2 := mul_pos (by linarith [hU l] : 0 < 1 + U l) hl
      unfold mm; linarith
    have Pneg : ∀ l, 0 < ee x l → cP (fun i => 1 + U i) (mm U x) (ys x) l < 0 := by
      intro l hl
      rw [ys_P h01 h12 h20]
      refine mul_neg_of_pos_of_neg (mul_pos (hx l).1 (sub_pos.2 (hx l).2)) ?_
      unfold ys
      exact div_neg_of_neg_of_pos (by norm_num) hl
    have hne : ∀ a b : Fin 3, a ≠ b → mm U x a ≠ mm U x b := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        first | exact absurd rfl hab | exact m01 | exact m12 | exact m20 | exact m01.symm | exact m12.symm | exact m20.symm
    rw [← hX]
    exact H.core h_path hij hjk hik (mpos i ei) (mpos j ej) (hne i k hik) (hne j k hjk) (ys_line h01 h12 h20)
      (Pneg i ei) (Pneg j ej) hκ
  obtain ⟨t, ht⟩ := gen_dense hU hx
  have hc : ContinuousAt (fun ε : ℝ => T (x + ε • dir t)) 0 := by
    have : Continuous fun ε : ℝ => T (x + ε • dir t) := hT.comp (by fun_prop)
    exact this.continuousAt
  have hl : Filter.Tendsto (fun ε : ℝ => T (x + ε • dir t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (T x)) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    simpa using this
  exact good_of_tendsto hl (ht.mono fun ε h => hgen _ h) (h14 x)

end Three
