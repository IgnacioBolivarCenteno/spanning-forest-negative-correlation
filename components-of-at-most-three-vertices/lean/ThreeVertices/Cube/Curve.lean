import ThreeVertices.CubeStatements
import ThreeVertices.GluingStatements
import ThreeVertices.TableProduct
import ThreeVertices.Cube.CurveTools

/-! # The curve and its cubic (step 16 of `README.md`) -/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Three
universe u v

open Asymptotics Filter Topology

namespace CurveAux

theorem cal_0 (V m y : Fin 3 → ℝ) : cal V m y 0 = ((y 2 * cP V m y 0 - y 0 * cP V m y 2)
    + (y 0 * cP V m y 1 - y 1 * cP V m y 0) - (y 1 * cP V m y 2 - y 2 * cP V m y 1)) / 2 := rfl
theorem cal_1 (V m y : Fin 3 → ℝ) : cal V m y 1 = ((y 0 * cP V m y 1 - y 1 * cP V m y 0)
    + (y 1 * cP V m y 2 - y 2 * cP V m y 1) - (y 2 * cP V m y 0 - y 0 * cP V m y 2)) / 2 := rfl
theorem cal_2 (V m y : Fin 3 → ℝ) : cal V m y 2 = ((y 1 * cP V m y 2 - y 2 * cP V m y 1)
    + (y 2 * cP V m y 0 - y 0 * cP V m y 2) - (y 0 * cP V m y 1 - y 1 * cP V m y 0)) / 2 := rfl

/-- Homogeneity: the data at `s y` in terms of the data at `y` with `V / s`. -/
theorem cal_hom (V m y : Fin 3 → ℝ) (u s : ℝ) (h : s * u = 1) (l : Fin 3) :
    cal V m (fun i => s * y i) l = s ^ 2 * cal (fun i => u * V i) m y l := by
  have e : ∀ i, cP V m (fun i => s * y i) i = s * cP (fun i => u * V i) m y i := by
    intro i; simp only [cP]; linear_combination (-V i) * h
  fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cal_0, cal_1, cal_2, e] <;> ring

/-! ## The polynomials on the line -/

section Poly
open Polynomial
variable (V m y0 : Fin 3 → ℝ)

/-- The line as a polynomial. -/
noncomputable def lY (i : Fin 3) : ℝ[X] := C (y0 i) + X * C (m (i + 1) - m (i + 2))
noncomputable def lP (i : Fin 3) : ℝ[X] := C (V i) + C (m i) * lY m y0 i
noncomputable def lS (i : Fin 3) : ℝ[X] := lY m y0 (i + 1) * lP V m y0 (i + 2) - lY m y0 (i + 2) * lP V m y0 (i + 1)
noncomputable def lA (i : Fin 3) : ℝ[X] := C (1 / 2) * (lS V m y0 (i + 1) + lS V m y0 (i + 2) - lS V m y0 i)
noncomputable def lT : ℝ[X] := lA V m y0 0 ^ 2 + lY m y0 1 * lY m y0 2 * lP V m y0 0

theorem eval_lA (s : ℝ) (i : Fin 3) :
    (lA V m y0 i).eval s = cal V m (fun i => y0 i + s * (m (i + 1) - m (i + 2))) i := by
  simp only [lA, lS, lP, lY, cal, csi, cP, eval_add, eval_sub, eval_mul, eval_C, eval_X]; ring

theorem eval_lT (s : ℝ) :
    (lT V m y0).eval s = cTh V m (fun i => y0 i + s * (m (i + 1) - m (i + 2))) := by
  simp only [lT, eval_add, eval_mul, eval_pow, eval_lA, cTh, cP]
  simp only [lP, lY, eval_add, eval_mul, eval_C, eval_X]

/-- `64 Th^3 p(x(y))` as a polynomial on the line. -/
noncomputable def lG (f : Fin 4 → MvPolynomial (Fin 3) ℝ) : ℝ[X] :=
  ∑ k, (C 4 * lT V m y0) ^ (3 - k.val) * MvPolynomial.aeval (lA V m y0) (f k)

theorem eval_lG (f : Fin 4 → MvPolynomial (Fin 3) ℝ) (hf : ∀ k, (f k).IsHomogeneous (2 * k.val)) (p : (Fin 3 → ℝ) → ℝ)
    (hp : ∀ x : Fin 3 → ℝ, p x = ∑ k, MvPolynomial.eval (fun i => x i - 1 / 2) (f k)) (s c : ℝ)
    (hc : c ^ 2 * (4 * (lT V m y0).eval s) = 1) :
    64 * (lT V m y0).eval s ^ 3 * p (fun i => 1 / 2 + c * (lA V m y0 i).eval s) = (lG V m y0 f).eval s := by
  have e : ∀ g : MvPolynomial (Fin 3) ℝ, (MvPolynomial.aeval (lA V m y0) g).eval s =
      MvPolynomial.eval (fun i => (lA V m y0 i).eval s) g := by
    intro g
    have h1 := DFunLike.congr_fun (MvPolynomial.comp_aeval (lA V m y0) (Polynomial.aeval (R := ℝ) s)) g
    simpa [Polynomial.coe_aeval_eq_eval, MvPolynomial.aeval_eq_eval] using h1
  have e2 : ∀ k, MvPolynomial.eval (fun i => 1 / 2 + c * (lA V m y0 i).eval s - 1 / 2) (f k) =
      c ^ (2 * k.val) * MvPolynomial.eval (fun i => (lA V m y0 i).eval s) (f k) := by
    intro k
    have := (hf k).eval_smul c (fun i => (lA V m y0 i).eval s)
    rw [← this]; congr 2; funext i; simp
  rw [hp]
  simp only [e2]
  simp only [lG, eval_add, eval_mul, eval_pow, eval_C, e, Fin.sum_univ_four]
  generalize (lT V m y0).eval s = t at *
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  generalize MvPolynomial.eval _ (f 0) = f0
  generalize MvPolynomial.eval _ (f 1) = f1
  generalize MvPolynomial.eval _ (f 2) = f2
  generalize MvPolynomial.eval _ (f 3) = f3
  norm_num
  linear_combination (16 * t ^ 2 * f1 + (4 * t * f2) * (c ^ 2 * (4 * t) + 1)
    + f3 * ((c ^ 2 * (4 * t)) ^ 2 + c ^ 2 * (4 * t) + 1)) * hc

end Poly

theorem sign_exists (x : ℝ) (hx : x ≠ 0) : ∃ κ : ℝ, κ ^ 2 = 1 ∧ κ * x < 0 := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨1, by norm_num, by linarith⟩
  · exact ⟨-1, by norm_num, by linarith⟩

/-- The values at a pole. -/
theorem pole_values (U m y : Fin 3 → ℝ) (hU : ∀ i, 0 < U i) (hy : OnLine (fun i => 1 + U i) m y) (i : Fin 3)
    (h0 : y i = 0) :
    y (i + 1) ≠ 0 ∧ cTh (fun i => 1 + U i) m y = (U i * y (i + 1) / 2) ^ 2 ∧
    cal (fun i => 1 + U i) m y i = - (U i + 2) * y (i + 1) / 2 ∧
    cal (fun i => 1 + U i) m y (i + 1) = - U i * y (i + 1) / 2 ∧
    cal (fun i => 1 + U i) m y (i + 2) = - U i * y (i + 1) / 2 := by
  obtain ⟨h1, h2⟩ := hy
  rw [Fin.sum_univ_three] at h1
  simp only [Fin.sum_univ_three] at h2
  have u0 := hU 0; have u1 := hU 1; have u2 := hU 2
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, zero_add] at h0 ⊢
    have h3 : y 2 = - y 1 := by linarith
    rw [h0, h3] at h2
    have c0 : cal (fun i => 1 + U i) m y 0 = - (U 0 + 2) * y 1 / 2 := by
      simp only [cal_0, cP]; rw [h0, h3]; linear_combination (-(y 1) / 2) * h2
    refine ⟨?_, ?_, c0, ?_, ?_⟩
    · intro h4; rw [h4] at h2; linarith
    · rw [cTh, c0, cP, h0, h3]; ring
    · simp only [cal_1, cP]; rw [h0, h3]; linear_combination ((y 1) / 2) * h2
    · simp only [cal_2, cP]; rw [h0, h3]; linear_combination ((y 1) / 2) * h2
  · simp only [Fin.mk_one, Fin.isValue, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl] at h0 ⊢
    have h3 : y 0 = - y 2 := by linarith
    rw [h0, h3] at h2
    have c0 : cal (fun i => 1 + U i) m y 0 = - U 1 * y 2 / 2 := by
      simp only [cal_0, cP]; rw [h0, h3]; linear_combination ((y 2) / 2) * h2
    refine ⟨?_, ?_, ?_, ?_, c0⟩
    · intro h4; rw [h4] at h2; linarith
    · rw [cTh, c0, h0]; ring
    · simp only [cal_1, cP]; rw [h0, h3]; linear_combination (-(y 2) / 2) * h2
    · simp only [cal_2, cP]; rw [h0, h3]; linear_combination ((y 2) / 2) * h2
  · simp only [Fin.reduceFinMk, Fin.isValue, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at h0 ⊢
    have h3 : y 1 = - y 0 := by linarith
    rw [h0, h3] at h2
    have c0 : cal (fun i => 1 + U i) m y 0 = - U 2 * y 0 / 2 := by
      simp only [cal_0, cP]; rw [h0, h3]; linear_combination ((y 0) / 2) * h2
    refine ⟨?_, ?_, ?_, c0, ?_⟩
    · intro h4; rw [h4] at h2; linarith
    · rw [cTh, c0, h0]; ring
    · simp only [cal_2, cP]; rw [h0, h3]; linear_combination (-(y 0) / 2) * h2
    · simp only [cal_1, cP]; rw [h0, h3]; linear_combination ((y 0) / 2) * h2

theorem pole_facts (U m y : Fin 3 → ℝ) (hU : ∀ i, 0 < U i) (hy : OnLine (fun i => 1 + U i) m y) (i : Fin 3)
    (h0 : y i = 0) : y (i + 1) ≠ 0 ∧ 0 < cTh (fun i => 1 + U i) m y ∧
    ∀ l, (∃ e, 0 < e ∧ cal (fun i => 1 + U i) m y l = - e * y (i + 1)) ∧
      1 / 4 - cal (fun i => 1 + U i) m y l ^ 2 / (4 * cTh (fun i => 1 + U i) m y) = qpt U i l * (1 - qpt U i l) := by
  obtain ⟨hY, hT, h1, h2, h3⟩ := pole_values U m y hU hy i h0
  have hu := hU i
  have hu' := hu.ne'
  have n1 : ∀ i : Fin 3, i + 1 ≠ i := by decide
  have n2 : ∀ i : Fin 3, i + 2 ≠ i := by decide
  have hl : ∀ i l : Fin 3, l = i ∨ l = i + 1 ∨ l = i + 2 := by decide
  refine ⟨hY, ?_, fun l => ?_⟩
  · rw [hT]; exact pow_two_pos_of_ne_zero (div_ne_zero (mul_ne_zero hu' hY) two_ne_zero)
  · rcases hl i l with rfl | rfl | rfl
    · refine ⟨⟨(U l + 2) / 2, by positivity, by rw [h1]; ring⟩, ?_⟩
      rw [h1, hT]; simp only [qpt, ite_true]; field_simp; ring
    · refine ⟨⟨U i / 2, by positivity, by rw [h2]; ring⟩, ?_⟩
      rw [h2, hT]; simp only [qpt, ite_eq_right (n1 i)]; field_simp; ring
    · refine ⟨⟨U i / 2, by positivity, by rw [h3]; ring⟩, ?_⟩
      rw [h3, hT]; simp only [qpt, ite_eq_right (n2 i)]; field_simp; ring

theorem pole_order (U m y0 : Fin 3 → ℝ) (p : (Fin 3 → ℝ) → ℝ) (hU : ∀ i, 0 < U i)
    (hy : OnLine (fun i => 1 + U i) m y0)
    (F3 : ∀ i, ∃ K : ℝ, ∀ y : Fin 3 → ℝ, (∀ k, |y k| ≤ 1) → |p (qpt U i + y)| ≤ K * (∑ k, |y k|) ^ 2)
    (G : Polynomial ℝ)
    (hG : ∀ s c, 0 < (lT (fun i => 1 + U i) m y0).eval s → c ^ 2 * (4 * (lT (fun i => 1 + U i) m y0).eval s) = 1 →
      64 * (lT (fun i => 1 + U i) m y0).eval s ^ 3 * p (fun i => 1 / 2 + c * (lA (fun i => 1 + U i) m y0 i).eval s)
        = G.eval s) (i : Fin 3) (s0 : ℝ) (hs : y0 i + s0 * (m (i + 1) - m (i + 2)) = 0) :
    (fun s => G.eval s) =O[𝓝 s0] fun s => (s - s0) ^ 2 := by
  have hy1 : OnLine (fun i => 1 + U i) m (fun i => y0 i + s0 * (m (i + 1) - m (i + 2))) := by
    obtain ⟨h1, h2⟩ := hy
    simp only [OnLine, Fin.sum_univ_three, Fin.isValue, zero_add, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at h1 h2 ⊢
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  obtain ⟨hY, hT, hl⟩ := pole_facts U m _ hU hy1 i hs
  simp only [← eval_lA, ← eval_lT] at hT hl
  generalize y0 (i + 1) + s0 * (m (i + 1 + 1) - m (i + 1 + 2)) = Y at hY hl
  generalize lT (fun i => 1 + U i) m y0 = T at *
  generalize lA (fun i => 1 + U i) m y0 = A at *
  obtain ⟨κ, hκ, hκY⟩ := sign_exists (-Y) (neg_ne_zero.2 hY)
  have hTe : ∀ᶠ s in 𝓝 s0, 0 < T.eval s := (T.continuous.tendsto s0).eventually (lt_mem_nhds hT)
  have key := curve_core (l := 𝓝 s0) p (qpt U i) (fun j => by
      unfold qpt; split_ifs
      · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (hU i).le
      · exact le_rfl) 2 (F3 i) (fun s => T.eval s) (fun j s => (A j).eval s) (fun s => s - s0)
    (by have : Continuous fun s : ℝ => s - s0 := by fun_prop
        simpa using this.tendsto s0) κ hκ hTe (fun j => by
      obtain ⟨⟨e, he, h1⟩, _⟩ := hl j
      have h2 : κ * (A j).eval s0 < 0 := by rw [h1]; nlinarith
      have h3 : Continuous fun s => κ * (A j).eval s := (A j).continuous.const_mul κ |> fun h => by simpa using h
      filter_upwards [(h3.tendsto s0).eventually (gt_mem_nhds h2)] with s hs using hs.le) (fun j => by
      have hd : DifferentiableAt ℝ (fun s => 1 / 4 - (A j).eval s ^ 2 / (4 * T.eval s)) s0 :=
        (differentiableAt_const _).sub (((A j).differentiableAt.pow 2).div (T.differentiableAt.const_mul 4)
          (mul_pos four_pos hT).ne')
      have h1 := hd.isBigO_sub
      simp only [(hl j).2] at h1
      exact h1) (fun s => G.eval s) hG
  refine key.trans ?_
  have h1 : (fun s => T.eval s ^ 3) =O[𝓝 s0] fun _ => (1 : ℝ) :=
    ((T.continuous.pow 3).tendsto s0).isBigO_one ℝ
  simpa using h1.mul (isBigO_refl (fun s => (s - s0) ^ 2) (𝓝 s0))

theorem inf_order (V m y0 : Fin 3 → ℝ) (p : (Fin 3 → ℝ) → ℝ)
    (h01 : m 0 ≠ m 1) (h12 : m 1 ≠ m 2) (h20 : m 2 ≠ m 0)
    (F2 : ∃ K : ℝ, ∀ x : Fin 3 → ℝ, (∀ i, |x i| ≤ 1) → |p x| ≤ K * (∑ i, |x i|) ^ 3)
    (G : Polynomial ℝ)
    (hG : ∀ s c, 0 < (lT V m y0).eval s → c ^ 2 * (4 * (lT V m y0).eval s) = 1 →
      64 * (lT V m y0).eval s ^ 3 * p (fun i => 1 / 2 + c * (lA V m y0 i).eval s) = G.eval s) :
    (fun s => G.eval s) =O[atTop] fun s => s ^ 9 := by
  let z : ℝ → Fin 3 → ℝ := fun u i => (m (i + 1) - m (i + 2)) + u * y0 i
  let A : Fin 3 → ℝ → ℝ := fun l u => cal (fun i => u * V i) m (z u) l
  let B : ℝ → ℝ := fun u => A 0 u ^ 2 + u * (z u 1 * z u 2 * cP (fun i => u * V i) m (z u) 0)
  have hA : ∀ l s, s ≠ 0 → (lA V m y0 l).eval s = s ^ 2 * A l s⁻¹ := by
    intro l s hs
    rw [eval_lA, ← cal_hom V m (z s⁻¹) s⁻¹ s (mul_inv_cancel₀ hs)]
    congr 1; funext i; simp only [z]; field_simp; ring
  have hB : ∀ s, s ≠ 0 → (lT V m y0).eval s = s ^ 4 * B s⁻¹ := by
    intro s hs
    have h1 := hA 0 s hs
    rw [eval_lA] at h1
    rw [eval_lT, cTh, h1]
    simp only [B, z, cP]; field_simp; ring
  have hA0 : ∀ l, A l 0 = -((m 1 - m 2) * (m 2 - m 0) * (m 0 - m 1)) / 2 := by
    intro l
    fin_cases l <;>
    simp only [A, z, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cal_0, cal_1, cal_2, cP, Fin.isValue, zero_add,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl] <;> ring
  have hk : (m 1 - m 2) * (m 2 - m 0) * (m 0 - m 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.2 h12) (sub_ne_zero.2 h20)) (sub_ne_zero.2 h01)
  generalize (m 1 - m 2) * (m 2 - m 0) * (m 0 - m 1) = k at hA0 hk
  have hB0 : B 0 = k ^ 2 / 4 := by simp only [B, hA0]; ring
  have hB0' : 0 < B 0 := by rw [hB0]; positivity
  have dA : ∀ l, Differentiable ℝ (A l) := by
    intro l
    fin_cases l <;> simp only [A, z, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cal_0, cal_1, cal_2, cP] <;> fun_prop
  have dB : Differentiable ℝ B := by
    have := dA 0
    simp only [B, z, cP]; fun_prop
  obtain ⟨κ, hκ, hκY⟩ := sign_exists (-k) (neg_ne_zero.2 hk)
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have key := curve_core (l := atTop) p 0 (fun j => le_rfl) 3 (by simpa using F2)
    (fun s => (lT V m y0).eval s) (fun j s => (lA V m y0 j).eval s) (fun s => s⁻¹) hi κ hκ
    (by
      filter_upwards [eventually_gt_atTop 0,
        (((dB.continuous.tendsto 0).comp hi).eventually (lt_mem_nhds hB0'))] with s hs h1
      rw [hB s hs.ne']; exact mul_pos (by positivity) h1)
    (fun j => by
      have h2 : κ * A j 0 < 0 := by rw [hA0]; linarith
      have h3 : Continuous fun s => κ * A j s := continuous_const.mul (dA j).continuous
      filter_upwards [eventually_gt_atTop 0,
        (((h3.tendsto 0).comp hi).eventually (gt_mem_nhds h2))] with s hs h1
      rw [hA j s hs.ne']
      simp only [Function.comp] at h1
      have : 0 < s ^ 2 := by positivity
      nlinarith)
    (fun j => by
      have hd : DifferentiableAt ℝ (fun u => 1 / 4 - A j u ^ 2 / (4 * B u)) 0 :=
        (differentiableAt_const _).sub (((dA j 0).pow 2).div ((dB 0).const_mul 4) (mul_pos four_pos hB0').ne')
      have h1 := hd.isBigO_sub.comp_tendsto hi
      refine h1.congr' ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with s hs
        have hs' := hs.ne'
        simp only [Function.comp, hA j s hs', hB s hs', hA0, hB0, Pi.zero_apply]
        have e1 : (s ^ 2 * A j s⁻¹) ^ 2 / (4 * (s ^ 4 * B s⁻¹)) = A j s⁻¹ ^ 2 / (4 * B s⁻¹) := by
          rw [show (s ^ 2 * A j s⁻¹) ^ 2 = s ^ 4 * A j s⁻¹ ^ 2 by ring,
            show 4 * (s ^ 4 * B s⁻¹) = s ^ 4 * (4 * B s⁻¹) by ring, mul_div_mul_left _ _ (by positivity)]
        have e2 : (-k / 2) ^ 2 / (4 * (k ^ 2 / 4)) = 1 / 4 := by field_simp; norm_num
        rw [e1, e2]; ring
      · filter_upwards with s; simp)
    (fun s => G.eval s) hG
  refine key.trans ?_
  have h1 : (fun s => B s⁻¹ ^ 3) =O[atTop] fun _ => (1 : ℝ) :=
    (((dB.continuous.pow 3).tendsto 0).comp hi).isBigO_one ℝ
  have h2 := h1.mul (isBigO_refl (fun s : ℝ => s ^ 9) atTop)
  refine h2.congr' ?_ (by filter_upwards with s; ring)
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [hB s hs.ne']; field_simp

end CurveAux

open CurveAux

theorem curve_pf : curve_st := by
  intro U m y0 p hU h01 h12 h20 hy ⟨f, hf, hp⟩ F2 F3
  set V : Fin 3 → ℝ := fun i => 1 + U i with hV
  have hG := fun s c (_ : 0 < (lT V m y0).eval s) hc => eval_lG V m y0 f hf p hp s c hc
  let η : Fin 3 → ℝ := fun i => m (i + 1) - m (i + 2)
  have hη : ∀ i, η i ≠ 0 := by
    intro i; fin_cases i
    · exact sub_ne_zero.2 h12
    · exact sub_ne_zero.2 h20
    · exact sub_ne_zero.2 h01
  have hd : ∀ i j, i ≠ j → y0 i * η j ≠ y0 j * η i := by
    obtain ⟨h1, h2⟩ := hy
    simp only [Fin.sum_univ_three, hV] at h1 h2
    have u0 := hU 0; have u1 := hU 1; have u2 := hU 2
    have e01 : y0 1 * η 0 - y0 0 * η 1 = -(2 + U 0 + U 1 + U 2) := by
      change y0 1 * (m 1 - m 2) - y0 0 * (m 2 - m 0) = _; linear_combination h2 - m 2 * h1
    have e12 : y0 2 * η 1 - y0 1 * η 2 = -(2 + U 0 + U 1 + U 2) := by
      change y0 2 * (m 2 - m 0) - y0 1 * (m 0 - m 1) = _; linear_combination h2 - m 0 * h1
    have e20 : y0 0 * η 2 - y0 2 * η 0 = -(2 + U 0 + U 1 + U 2) := by
      change y0 0 * (m 0 - m 1) - y0 2 * (m 1 - m 2) = _; linear_combination h2 - m 1 * h1
    intro i j hij h
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h; linarith)
  obtain ⟨Q, hQ, hQe⟩ := exists_cubic (lG V m y0 f) y0 η hη hd
    (fun i => dvd_of_isBigO_sq _ _ (pole_order U m y0 p hU hy F3 _ hG i _ (by
      have := hη i; simp only [η] at this ⊢; field_simp; ring)))
    (natDegree_le_of_growth _ _ (inf_order V m y0 p h01 h12 h20 F2 _ hG))
  refine ⟨Q, hQ, fun s c => ?_⟩
  intro y hT hc
  have h1 := hG s c (by rw [eval_lT]; exact hT) (by rw [eval_lT]; exact hc)
  rw [hQe s] at h1
  simp only [eval_lT, eval_lA] at h1
  exact h1

end Three
