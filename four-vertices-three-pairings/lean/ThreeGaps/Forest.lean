import ForestCorrelations.Matrix.PolyStability
import ForestCorrelations.Forest.Mass
import ThreeGaps.Inequality

/-!
# From forests to the inequality for four variables

The forest polynomial at a diagonal matrix supported on four vertices has the probabilities
"the vertices of `A` lie in different trees" as coefficients (`polynomial_marks`). The stability
theorem `forestPolynomial_Rayleigh` of the library gives the Rayleigh inequalities, and
`rayleigh_four` the result (`sum_explicit`).
-/

noncomputable section
open Matrix ForestCorrelations
open scoped Classical
namespace ThreeGaps
universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] (G : Network V E)

/-- Indicator of a proposition. -/
def ind (p : Prop) : ℝ := if p then 1 else 0

/-- Diagonal matrix with entries `x i` at the marks. -/
def markDiag (m : Fin 4 → V) (x : Fin 4 → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun z => ∑ i, if z = m i then x i else 0)

omit [Fintype E] in
lemma partitionDet_marks (F : Finset E) (m : Fin 4 → V) (x : Fin 4 → ℝ) :
    partitionDet G F (markDiag m x) =
      (1 + Matrix.of (fun i j => ind (Conn G F (m i) (m j)) * x j)).det := by
  have h : markDiag m x = (Matrix.of fun z i => if z = m i then x i else 0) *
      (Matrix.of fun i z => if z = m i then (1 : ℝ) else 0) := by
    ext z z'
    simp only [markDiag, Matrix.diagonal_apply, Matrix.mul_apply, Matrix.of_apply]
    by_cases hz : z = z'
    · subst hz
      simp only [ite_true]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    · rw [ite_eq_right hz]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      by_cases h1 : z = m i
      · have : z' ≠ m i := fun h2 => hz (h1.trans h2.symm)
        simp [this]
      · simp [h1]
  rw [partitionDet, h, Matrix.mul_assoc, Matrix.det_one_add_mul_comm]
  congr 2
  ext i j
  have h2 : ∀ z, (if z = m i then (1 : ℝ) else 0) * connMatrix G F z (m j) =
      if z = m i then ind (Conn G F (m i) (m j)) else 0 := by
    intro z
    by_cases h3 : z = m i
    · simp [h3, connMatrix, ind]
    · simp [h3]
  have h4 : ∀ z, connMatrix (R := ℝ) G F (m i) z * (if z = m j then x j else 0) =
      if z = m j then ind (Conn G F (m i) (m j)) * x j else 0 := by
    intro z
    by_cases h3 : z = m j
    · simp [h3, connMatrix, ind]
    · simp [h3]
  rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.of_apply]
  have h5 : ∀ z, (if z = m i then (1 : ℝ) else 0) *
      ((connMatrix G F * (Matrix.of fun z i => if z = m i then x i else 0) : Matrix V (Fin 4) ℝ) z j) =
      if z = m i then ind (Conn G F (m i) (m j)) * x j else 0 := by
    intro z
    by_cases h3 : z = m i
    · subst h3
      simp only [Matrix.mul_apply, Matrix.of_apply, h4]
      simp
    · simp [h3]
  simp only [Matrix.of_apply] at h5 ⊢
  simp only [h5]
  simp

lemma det_four (a b d e f g x0 x1 x2 x3 : ℝ) :
    (!![1 + x0, a * x1, b * x2, d * x3; a * x0, 1 + x1, e * x2, f * x3;
       b * x0, e * x1, 1 + x2, g * x3; d * x0, f * x1, g * x2, 1 + x3] : Matrix (Fin 4) (Fin 4) ℝ).det =
      1 + x0 + x1 + x2 + x3 + (1 - a ^ 2) * (x0 * x1) + (1 - b ^ 2) * (x0 * x2)
      + (1 - d ^ 2) * (x0 * x3) + (1 - e ^ 2) * (x1 * x2) + (1 - f ^ 2) * (x1 * x3)
      + (1 - g ^ 2) * (x2 * x3)
      + (1 + 2 * a * b * e - a ^ 2 - b ^ 2 - e ^ 2) * (x0 * x1 * x2)
      + (1 + 2 * a * d * f - a ^ 2 - d ^ 2 - f ^ 2) * (x0 * x1 * x3)
      + (1 + 2 * b * d * g - b ^ 2 - d ^ 2 - g ^ 2) * (x0 * x2 * x3)
      + (1 + 2 * e * f * g - e ^ 2 - f ^ 2 - g ^ 2) * (x1 * x2 * x3)
      + (1 - (a ^ 2 + b ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2)
        + 2 * (a * b * e + a * d * f + b * d * g + e * f * g)
        + a ^ 2 * g ^ 2 + b ^ 2 * f ^ 2 + d ^ 2 * e ^ 2
        - 2 * (a * b * f * g + a * e * g * d + b * d * e * f)) * (x0 * x1 * x2 * x3) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

lemma one_ind (a : Prop) : 1 - ind a ^ 2 = ind (¬ a) := by
  by_cases ha : a <;> simp [ha, ind]

lemma tri_ind (a b e : Prop) (h1 : a → b → e) (h2 : a → e → b) (h3 : b → e → a) :
    1 + 2 * ind a * ind b * ind e - ind a ^ 2 - ind b ^ 2 - ind e ^ 2 = ind (¬ a ∧ ¬ b ∧ ¬ e) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases he : e <;> simp_all [ind]
  norm_num

set_option maxHeartbeats 1600000 in
lemma quad_ind (a b d e f g : Prop) (t1 : a → e → b) (t2 : a → f → d) (t3 : b → g → d)
    (t4 : e → g → f) (t5 : b → e → a) (t6 : a → b → e) (t7 : d → f → a) (t8 : a → d → f)
    (t9 : d → g → b) (t10 : b → d → g) (t11 : f → g → e) (t12 : e → f → g) :
    1 - (ind a ^ 2 + ind b ^ 2 + ind d ^ 2 + ind e ^ 2 + ind f ^ 2 + ind g ^ 2)
        + 2 * (ind a * ind b * ind e + ind a * ind d * ind f + ind b * ind d * ind g
          + ind e * ind f * ind g)
        + ind a ^ 2 * ind g ^ 2 + ind b ^ 2 * ind f ^ 2 + ind d ^ 2 * ind e ^ 2
        - 2 * (ind a * ind b * ind f * ind g + ind a * ind e * ind g * ind d
          + ind b * ind d * ind e * ind f)
      = ind (¬ a ∧ ¬ b ∧ ¬ d ∧ ¬ e ∧ ¬ f ∧ ¬ g) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hd : d <;> simp_all [ind]
  all_goals by_cases he : e <;> by_cases hf : f <;> by_cases hg : g <;> simp_all
  all_goals norm_num

omit [Fintype V] [Fintype E] [DecidableEq V] in
/-- The table of separation indicators of one forest. -/
lemma det_marks (F : Finset E) (m : Fin 4 → V) (x : Fin 4 → ℝ) :
    let c := fun i j => Conn G F (m i) (m j)
    (1 + Matrix.of (fun i j => ind (Conn G F (m i) (m j)) * x j)).det =
      1 + x 0 + x 1 + x 2 + x 3
      + ind (¬ c 0 1) * (x 0 * x 1) + ind (¬ c 0 2) * (x 0 * x 2) + ind (¬ c 0 3) * (x 0 * x 3)
      + ind (¬ c 1 2) * (x 1 * x 2) + ind (¬ c 1 3) * (x 1 * x 3) + ind (¬ c 2 3) * (x 2 * x 3)
      + ind (¬ c 0 1 ∧ ¬ c 0 2 ∧ ¬ c 1 2) * (x 0 * x 1 * x 2)
      + ind (¬ c 0 1 ∧ ¬ c 0 3 ∧ ¬ c 1 3) * (x 0 * x 1 * x 3)
      + ind (¬ c 0 2 ∧ ¬ c 0 3 ∧ ¬ c 2 3) * (x 0 * x 2 * x 3)
      + ind (¬ c 1 2 ∧ ¬ c 1 3 ∧ ¬ c 2 3) * (x 1 * x 2 * x 3)
      + ind (¬ c 0 1 ∧ ¬ c 0 2 ∧ ¬ c 0 3 ∧ ¬ c 1 2 ∧ ¬ c 1 3 ∧ ¬ c 2 3) * (x 0 * x 1 * x 2 * x 3) := by
  intro c
  have E := conn_equivalence G F
  have r : ∀ i, c i i := fun i => E.refl _
  have s : ∀ i j, c i j ↔ c j i := fun i j => ⟨fun h => E.symm h, fun h => E.symm h⟩
  have t : ∀ i j k, c i j → c j k → c i k := fun i j k h h' => E.trans h h'
  have hM : (1 + Matrix.of (fun i j => ind (Conn G F (m i) (m j)) * x j)) =
      !![1 + x 0, ind (c 0 1) * x 1, ind (c 0 2) * x 2, ind (c 0 3) * x 3;
         ind (c 0 1) * x 0, 1 + x 1, ind (c 1 2) * x 2, ind (c 1 3) * x 3;
         ind (c 0 2) * x 0, ind (c 1 2) * x 1, 1 + x 2, ind (c 2 3) * x 3;
         ind (c 0 3) * x 0, ind (c 1 3) * x 1, ind (c 2 3) * x 2, 1 + x 3] := by
    ext i j
    have h1 : ∀ i j, Conn G F (m i) (m j) = c i j := fun _ _ => rfl
    fin_cases i <;> fin_cases j <;>
      simp [h1, r, ind, s 1 0, s 2 0, s 3 0, s 2 1, s 3 1, s 3 2]
  rw [hM, det_four]
  have t1 := t 0 1 2; have t2 := t 0 1 3; have t3 := t 0 2 3; have t4 := t 1 2 3
  have t5 : c 0 2 → c 1 2 → c 0 1 := fun h h' => t 0 2 1 h ((s 1 2).1 h')
  have t6 : c 0 1 → c 0 2 → c 1 2 := fun h h' => t 1 0 2 ((s 0 1).1 h) h'
  have t7 : c 0 3 → c 1 3 → c 0 1 := fun h h' => t 0 3 1 h ((s 1 3).1 h')
  have t8 : c 0 1 → c 0 3 → c 1 3 := fun h h' => t 1 0 3 ((s 0 1).1 h) h'
  have t9 : c 0 3 → c 2 3 → c 0 2 := fun h h' => t 0 3 2 h ((s 2 3).1 h')
  have t10 : c 0 2 → c 0 3 → c 2 3 := fun h h' => t 2 0 3 ((s 0 2).1 h) h'
  have t11 : c 1 3 → c 2 3 → c 1 2 := fun h h' => t 1 3 2 h ((s 2 3).1 h')
  have t12 : c 1 2 → c 1 3 → c 2 3 := fun h h' => t 2 1 3 ((s 1 2).1 h) h'
  rw [one_ind, one_ind, one_ind, one_ind, one_ind, one_ind, tri_ind _ _ _ t6 t1 t5,
    tri_ind _ _ _ t8 t2 t7, tri_ind _ _ _ t10 t3 t9, tri_ind _ _ _ t12 t4 t11,
    quad_ind _ _ _ _ _ _ t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12]

omit [Fintype V] [DecidableEq V] in
/-- Sum over all forests of weight times indicator. -/
lemma mass_ind (w : E → ℝ) (p : Finset E → Prop) :
    mass G w p = ∑ F ∈ (Finset.univ : Finset E).powerset.filter (IsForest G),
      (∏ e ∈ F, w e) * ind (p F) := by
  rw [mass, ← Finset.filter_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun F _ => ?_
  by_cases h : p F <;> simp [h, ind]

lemma polynomial_marks (w : E → ℝ) (m : Fin 4 → V) (x : Fin 4 → ℝ) :
    let c := fun (i j : Fin 4) (F : Finset E) => Conn G F (m i) (m j)
    forestPolynomial G Finset.univ w (markDiag m x) =
      mass G w (fun _ => True) * (1 + x 0 + x 1 + x 2 + x 3)
      + mass G w (fun F => ¬ c 0 1 F) * (x 0 * x 1) + mass G w (fun F => ¬ c 0 2 F) * (x 0 * x 2)
      + mass G w (fun F => ¬ c 0 3 F) * (x 0 * x 3) + mass G w (fun F => ¬ c 1 2 F) * (x 1 * x 2)
      + mass G w (fun F => ¬ c 1 3 F) * (x 1 * x 3) + mass G w (fun F => ¬ c 2 3 F) * (x 2 * x 3)
      + mass G w (fun F => ¬ c 0 1 F ∧ ¬ c 0 2 F ∧ ¬ c 1 2 F) * (x 0 * x 1 * x 2)
      + mass G w (fun F => ¬ c 0 1 F ∧ ¬ c 0 3 F ∧ ¬ c 1 3 F) * (x 0 * x 1 * x 3)
      + mass G w (fun F => ¬ c 0 2 F ∧ ¬ c 0 3 F ∧ ¬ c 2 3 F) * (x 0 * x 2 * x 3)
      + mass G w (fun F => ¬ c 1 2 F ∧ ¬ c 1 3 F ∧ ¬ c 2 3 F) * (x 1 * x 2 * x 3)
      + mass G w (fun F => ¬ c 0 1 F ∧ ¬ c 0 2 F ∧ ¬ c 0 3 F ∧ ¬ c 1 2 F ∧ ¬ c 1 3 F ∧ ¬ c 2 3 F)
        * (x 0 * x 1 * x 2 * x 3) := by
  intro c
  simp only [mass_ind, forestPolynomial, partitionDet_marks, det_marks, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun F _ => ?_
  have h : ind True = 1 := by simp [ind]
  rw [h]; ring

omit [Fintype V] in
lemma markDiag_single (m : Fin 4 → V) (x : Fin 4 → ℝ) (a : Fin 4) :
    markDiag m x + Matrix.vecMulVec (Pi.single (m a) (1 : ℝ)) (Pi.single (m a) 1) =
      markDiag m (x + Pi.single a 1) := by
  ext z z'
  simp only [markDiag, Matrix.add_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, Pi.add_apply,
    Pi.single_apply]
  by_cases hz : z = z'
  · subst hz
    have h : ∀ i, (if z = m i then x i + (if i = a then (1 : ℝ) else 0) else 0) =
        (if z = m i then x i else 0) + (if i = a then (if z = m a then 1 else 0) else 0) := by
      intro i
      by_cases h1 : i = a
      · subst h1; by_cases h2 : z = m i <;> simp [h2]
      · simp [h1]
    simp only [ite_true, h, Finset.sum_add_distrib]
    by_cases h2 : z = m a <;> simp [h2]
  · by_cases h2 : z = m a
    · have : z' ≠ m a := fun h3 => hz (h2.trans h3.symm)
      simp [hz, this]
    · simp [hz, h2]

/-- The Rayleigh inequality for two marks at a real diagonal point. -/
lemma rayleigh_marks (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (m : Fin 4 → V) (x : Fin 4 → ℝ) (a b : Fin 4) :
    let p := fun y => forestPolynomial G Finset.univ w (markDiag m y)
    p x * (p (x + Pi.single a 1 + Pi.single b 1) - p (x + Pi.single a 1) - p (x + Pi.single b 1) + p x)
      ≤ (p (x + Pi.single a 1) - p x) * (p (x + Pi.single b 1) - p x) := by
  intro p
  have h := forestPolynomial_Rayleigh G Finset.univ w (fun e _ => hw e) (markDiag m x)
    (by unfold markDiag; exact Matrix.isSymm_diagonal _) (Pi.single (m a) 1) (Pi.single (m b) 1)
  simp only [markDiag_single] at h
  exact h

lemma count_ind (a b d e f g : Prop) (t1 : a → e → b) (t2 : a → f → d) (t3 : b → g → d)
    (t4 : e → g → f) (t5 : b → e → a) (t6 : a → b → e) (t7 : d → f → a) (t8 : a → d → f)
    (t9 : d → g → b) (t10 : b → d → g) (t11 : f → g → e) (t12 : e → f → g) :
    ind (¬ a ∧ ¬ g ∧ ¬ (b ∧ f) ∧ ¬ (d ∧ e)) + ind (¬ b ∧ ¬ f ∧ ¬ (a ∧ g) ∧ ¬ (d ∧ e))
      + ind (¬ d ∧ ¬ e ∧ ¬ (a ∧ g) ∧ ¬ (b ∧ f)) =
    ind (¬ a ∧ ¬ b ∧ ¬ e) + ind (¬ a ∧ ¬ d ∧ ¬ f) + ind (¬ b ∧ ¬ d ∧ ¬ g) + ind (¬ e ∧ ¬ f ∧ ¬ g)
      - ind (¬ a ∧ ¬ b ∧ ¬ d ∧ ¬ e ∧ ¬ f ∧ ¬ g) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hd : d <;> simp_all [ind]
  by_cases he : e <;> by_cases hf : f <;> by_cases hg : g <;> simp_all

lemma divide_rayleigh {Z A B C D P Q R S T P' Q' c d : ℝ} (hZ : 0 < Z)
    (h : (Z * (1 + c + d) + T * c * d) * (P + Q * c + R * d + S * c * d) ≤
      (Z + A * c + B * d + C * c * d) * (Z + D * c + P' * d + Q' * c * d)) :
    (1 + c + d + T / Z * c * d) * (P / Z + Q / Z * c + R / Z * d + S / Z * c * d) ≤
      (1 + A / Z * c + B / Z * d + C / Z * c * d) * (1 + D / Z * c + P' / Z * d + Q' / Z * c * d) := by
  rw [← sub_nonneg] at h ⊢
  refine le_of_le_of_eq (div_nonneg h (sq_nonneg Z)) ?_
  field_simp

/-- Weight of the forests to which an edge `ij` and an edge `kl` can both be added. -/
def addableMass (w : E → ℝ) (i j k l : V) : ℝ :=
  mass G w (fun F => ¬ Conn G F i j ∧ ¬ Conn G F k l ∧ ¬ (Conn G F i k ∧ Conn G F j l) ∧
    ¬ (Conn G F i l ∧ Conn G F j k))

/-- The gap of `ij` and `kl`, with "both can be added" written out. -/
def gapExplicit (w : E → ℝ) (i j k l : V) : ℝ :=
  prob G w (fun F => ¬ Conn G F i j) * prob G w (fun F => ¬ Conn G F k l)
    - addableMass G w i j k l / mass G w (fun _ => True)

omit [Fintype V] [DecidableEq V] in
lemma sep_eq (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (i j : V) :
    1 - prob G w (fun F => ¬ Conn G F i j) = τ G w i j := by
  have hZ := total_mass_pos G w hw
  have h : mass G w (fun F => ¬ Conn G F i j) + mass G w (fun F => Conn G F i j) =
      mass G w (fun _ => True) := by
    simp only [mass_ind, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases h : Conn G F i j <;> simp [h, ind]
  unfold τ prob
  rw [← h] at hZ ⊢
  field_simp
  ring

lemma gaps_aux (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (a b c d : V) :
    let S := gapExplicit G w a b c d + gapExplicit G w a c b d + gapExplicit G w a d b c
    let u := Real.sqrt (τ G w a b * τ G w c d)
    let v := Real.sqrt (τ G w a c * τ G w b d)
    let t := Real.sqrt (τ G w a d * τ G w b c)
    0 ≤ S ∧ (u ≤ v + t → (u - v) ^ 2 + (v - t) ^ 2 + (t - u) ^ 2 ≤ S) := by
  intro S u v t
  have hZ := total_mass_pos G w hw
  have hle : ∀ i j, prob G w (fun F => ¬ Conn G F i j) ≤ 1 := fun i j => by
    have h1 := sep_eq G w hw i j
    have h2 : 0 ≤ τ G w i j := div_nonneg (mass_nonneg G w hw _) hZ.le
    linarith
  let m : Fin 4 → V := ![a, b, c, d]
  have P := fun y => polynomial_marks G w m y
  have m0 : m 0 = a := rfl
  have m1 : m 1 = b := rfl
  have m2 : m 2 = c := rfl
  have m3 : m 3 = d := rfl
  simp only [m0, m1, m2, m3] at P
  have r01 := fun x y => rayleigh_marks G w hw m ![0, 0, x, y] 0 1
  have r23 := fun x y => rayleigh_marks G w hw m ![x, y, 0, 0] 2 3
  have s1 : ∀ x y : ℝ, (![0, 0, x, y] + Pi.single 0 1 : Fin 4 → ℝ) = ![1, 0, x, y] := fun x y => by
    ext i; fin_cases i <;> simp
  have s2 : ∀ x y : ℝ, (![0, 0, x, y] + Pi.single 1 1 : Fin 4 → ℝ) = ![0, 1, x, y] := fun x y => by
    ext i; fin_cases i <;> simp
  have s3 : ∀ x y : ℝ, (![1, 0, x, y] + Pi.single 1 1 : Fin 4 → ℝ) = ![1, 1, x, y] := fun x y => by
    ext i; fin_cases i <;> simp
  have s4 : ∀ x y : ℝ, (![x, y, 0, 0] + Pi.single 2 1 : Fin 4 → ℝ) = ![x, y, 1, 0] := fun x y => by
    ext i; fin_cases i <;> simp
  have s5 : ∀ x y : ℝ, (![x, y, 0, 0] + Pi.single 3 1 : Fin 4 → ℝ) = ![x, y, 0, 1] := fun x y => by
    ext i; fin_cases i <;> simp
  have s6 : ∀ x y : ℝ, (![x, y, 1, 0] + Pi.single 3 1 : Fin 4 → ℝ) = ![x, y, 1, 1] := fun x y => by
    ext i; fin_cases i <;> simp
  have v0 : ∀ p q r s : ℝ, (![p, q, r, s] : Fin 4 → ℝ) 0 = p := fun _ _ _ _ => rfl
  have v1 : ∀ p q r s : ℝ, (![p, q, r, s] : Fin 4 → ℝ) 1 = q := fun _ _ _ _ => rfl
  have v2 : ∀ p q r s : ℝ, (![p, q, r, s] : Fin 4 → ℝ) 2 = r := fun _ _ _ _ => rfl
  have v3 : ∀ p q r s : ℝ, (![p, q, r, s] : Fin 4 → ℝ) 3 = s := fun _ _ _ _ => rfl
  simp only [s1, s2, s3, P, v0, v1, v2, v3] at r01
  simp only [s4, s5, s6, P, v0, v1, v2, v3] at r23
  have hn : ∀ p, prob G w p = mass G w p / mass G w (fun _ => True) := fun _ => rfl
  have H := rayleigh_four (hle a b) (hle a c) (hle a d) (hle b c) (hle b d) (hle c d)
    (n012 := prob G w (fun F => ¬ Conn G F a b ∧ ¬ Conn G F a c ∧ ¬ Conn G F b c))
    (n013 := prob G w (fun F => ¬ Conn G F a b ∧ ¬ Conn G F a d ∧ ¬ Conn G F b d))
    (n023 := prob G w (fun F => ¬ Conn G F a c ∧ ¬ Conn G F a d ∧ ¬ Conn G F c d))
    (n123 := prob G w (fun F => ¬ Conn G F b c ∧ ¬ Conn G F b d ∧ ¬ Conn G F c d))
    (n0123 := prob G w (fun F => ¬ Conn G F a b ∧ ¬ Conn G F a c ∧ ¬ Conn G F a d ∧
      ¬ Conn G F b c ∧ ¬ Conn G F b d ∧ ¬ Conn G F c d))
    (fun x y => by
      have h := r01 x y
      simp only [hn]
      exact divide_rayleigh hZ (by ring_nf at h ⊢; linarith))
    (fun x y => by
      have h := r23 x y
      simp only [hn]
      exact divide_rayleigh hZ (by ring_nf at h ⊢; linarith))
  have hc : addableMass G w a b c d + addableMass G w a c b d + addableMass G w a d b c =
      mass G w (fun F => ¬ Conn G F a b ∧ ¬ Conn G F a c ∧ ¬ Conn G F b c)
      + mass G w (fun F => ¬ Conn G F a b ∧ ¬ Conn G F a d ∧ ¬ Conn G F b d)
      + mass G w (fun F => ¬ Conn G F a c ∧ ¬ Conn G F a d ∧ ¬ Conn G F c d)
      + mass G w (fun F => ¬ Conn G F b c ∧ ¬ Conn G F b d ∧ ¬ Conn G F c d)
      - mass G w (fun F => ¬ Conn G F a b ∧ ¬ Conn G F a c ∧ ¬ Conn G F a d ∧
        ¬ Conn G F b c ∧ ¬ Conn G F b d ∧ ¬ Conn G F c d) := by
    simp only [addableMass, mass_ind, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun F _ => ?_
    have E := conn_equivalence G F
    have s : ∀ {i j}, Conn G F i j → Conn G F j i := fun h => E.symm h
    have t : ∀ {i j k}, Conn G F i j → Conn G F j k → Conn G F i k := fun h h' => E.trans h h'
    have hcomm1 : Conn G F c b ↔ Conn G F b c := ⟨s, s⟩
    have hcomm2 : Conn G F d b ↔ Conn G F b d := ⟨s, s⟩
    have hcomm3 : Conn G F d c ↔ Conn G F c d := ⟨s, s⟩
    have h := count_ind (Conn G F a b) (Conn G F a c) (Conn G F a d) (Conn G F b c)
      (Conn G F b d) (Conn G F c d) (fun h h' => t h h') (fun h h' => t h h') (fun h h' => t h h')
      (fun h h' => t h h') (fun h h' => t h (s h')) (fun h h' => t (s h) h')
      (fun h h' => t h (s h')) (fun h h' => t (s h) h') (fun h h' => t h (s h'))
      (fun h h' => t (s h) h') (fun h h' => t h (s h')) (fun h h' => t (s h) h')
    simp only [hcomm1, hcomm2, hcomm3] at h ⊢
    rw [← mul_add, ← mul_add, h]
    ring
  have hS : S = prob G w (fun F => ¬ Conn G F a b) * prob G w (fun F => ¬ Conn G F c d)
      + prob G w (fun F => ¬ Conn G F a c) * prob G w (fun F => ¬ Conn G F b d)
      + prob G w (fun F => ¬ Conn G F a d) * prob G w (fun F => ¬ Conn G F b c)
      - (addableMass G w a b c d + addableMass G w a c b d + addableMass G w a d b c)
        / mass G w (fun _ => True) := by
    simp only [S, gapExplicit]; ring
  rw [hc] at hS
  simp only [sep_eq G w hw] at H
  have e : S = _ := hS
  refine ⟨?_, fun hu => ?_⟩
  · have := H.1
    rw [hS]; refine le_of_le_of_eq this ?_
    simp only [hn]; ring
  · have := H.2 hu
    rw [hS]; refine le_of_le_of_eq this ?_
    simp only [hn]; ring

/-- For every finite graph with weights `≥ 0` and any four vertices, the sum of the three gaps is
at least `(u-v)^2 + (v-t)^2 + (t-u)^2`; in particular it is nonnegative. -/
theorem sum_explicit (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (a b c d : V) :
    let u := Real.sqrt (τ G w a b * τ G w c d)
    let v := Real.sqrt (τ G w a c * τ G w b d)
    let t := Real.sqrt (τ G w a d * τ G w b c)
    (u - v) ^ 2 + (v - t) ^ 2 + (t - u) ^ 2 ≤
      gapExplicit G w a b c d + gapExplicit G w a c b d + gapExplicit G w a d b c := by
  intro u v t
  by_cases h : u ≤ v + t
  · exact (gaps_aux G w hw a b c d).2 h
  · have hτ : ∀ i j, τ G w i j = τ G w j i := fun i j => by
      unfold τ prob
      rw [mass_congr G w _ _ (fun F _ => ⟨(conn_equivalence G F).symm, (conn_equivalence G F).symm⟩)]
    have hp : ∀ i j, prob G w (fun F => ¬ Conn G F i j) = prob G w (fun F => ¬ Conn G F j i) :=
      fun i j => by rw [← sub_right_inj (a := (1 : ℝ)), sep_eq G w hw, sep_eq G w hw, hτ]
    have h1 := (gaps_aux G w hw a c b d).2
    have e1 : gapExplicit G w a d c b = gapExplicit G w a d b c := by
      unfold gapExplicit addableMass
      rw [hp c b]
      congr 2
      refine mass_congr G w _ _ fun F _ => ?_
      have : Conn G F c b ↔ Conn G F b c :=
        ⟨(conn_equivalence G F).symm, (conn_equivalence G F).symm⟩
      tauto
    rw [hτ c b, e1] at h1
    have hv : 0 ≤ t := Real.sqrt_nonneg _
    have h2 := h1 (by change v ≤ u + t; linarith)
    change (v - u) ^ 2 + (u - t) ^ 2 + (t - v) ^ 2 ≤ _ at h2
    linarith

end ThreeGaps
