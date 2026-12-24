import Stars.StarFormula.Induction
import Stars.Triangle.Definitions

/-!
# The right side of the star formula as a finite sum, and the independence of the marks

`St.addLeaves` adds the contributions of the leaves to a state. `starCert_atoms` writes the right side of the star formula, for every
function of the state, as a sum over atoms; the weight `H` is the same at all atoms and `B` is positive semidefinite.
`starCert_valOp_mul`: functions of the marks at the ends `a, c` and functions of the marks at the other two ends are independent.
-/

open KGW Finset
namespace Stars

/-- The leaves of a star as operators. -/
def starCert_lv (l : List ((Fin 4 → ℝ) × ℝ)) : List (Op ℝ) := l.map fun x => Op.leaf x.1 x.2

/-- The part of `H` that comes from the leaves. -/
noncomputable def starCert_lvH : List ((Fin 4 → ℝ) × ℝ) → ℝ
  | [] => 0
  | x :: l => x.2 * tot x.1 + starCert_lvH l

/-- Sum of two states. -/
def St.addLeaves (s t : St ℝ) : St ℝ where
  N := fun i => s.N i + t.N i
  H := s.H + t.H
  h := fun i => s.h i + t.h i
  B := fun i j => s.B i j + t.B i j

/-- The state with bundles `E` added. -/
def St.addBundles (E : Fin 4 → ℝ) (s : St ℝ) : St ℝ := { s with N := fun i => E i + s.N i }

theorem starCert_shift_add (s t : St ℝ) (p n : Fin 4 → ℝ) (u : ℝ) : (s.shift p u n).addLeaves t = s.addLeaves (t.shift p u n) := by
  simp only [St.shift, St.addLeaves, St.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i; ring
  · ring
  · funext i; ring
  · funext i j; ring

theorem starCert_atoms_leaves : ∀ l : List ((Fin 4 → ℝ) × ℝ), (∀ x ∈ l, (∀ i, 0 ≤ x.1 i) ∧ 0 ≤ x.2 ∧ x.2 ≤ 1) →
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (D : A → St ℝ), (∀ a, 0 ≤ q a) ∧ ∑ a, q a = 1 ∧ (∀ a, (D a).H = starCert_lvH l) ∧
      (∀ a, (Matrix.of (D a).B).PosSemidef) ∧ ∀ (F : St ℝ → ℝ) (s : St ℝ), valOp (starCert_lv l) F s = ∑ a, q a * F (s.addLeaves (D a))
  | [], _ => by
      refine ⟨Unit, inferInstance, fun _ => 1, fun _ => ⟨0, 0, 0, 0⟩, by simp, by simp, fun _ => rfl, fun _ => ?_, fun F s => ?_⟩
      · exact Matrix.PosSemidef.zero
      · simp [starCert_lv, valOp, St.addLeaves]
  | (p, u) :: l, hl => by
      obtain ⟨hp, hu0, hu1⟩ := hl (p, u) (by simp)
      obtain ⟨A, _, q, D, hq, h1, hH, hB, hF⟩ := starCert_atoms_leaves l fun x hx => hl x (by simp [hx])
      have hr := tot_pos hp
      refine ⟨Mks × A, inferInstance, fun x => wt p x.1 * q x.2, fun x => (D x.2).shift p u (mk p x.1),
        fun x => mul_nonneg (wt_nonneg hp _) (hq _), ?_, fun x => ?_, fun x => ?_, fun F s => ?_⟩
      · rw [Fintype.sum_prod_type]
        simp only [← mul_sum, h1, mul_one]
        have h := mean_eq_sum p fun _ => 1
        simp only [mul_one] at h
        rw [← h]; exact mean_one hp
      · simp only [St.shift, starCert_lvH, hH]; ring
      · have hc : 0 ≤ u * (1 - u) / (1 + tot p) := div_nonneg (mul_nonneg hu0 (by linarith)) hr.le
        have hv : (Matrix.vecMulVec (mk p x.1) (mk p x.1)).PosSemidef := by
          simpa using Matrix.posSemidef_vecMulVec_self_star (mk p x.1)
        have h := (hB x.2).add (hv.smul hc)
        have e : Matrix.of ((D x.2).shift p u (mk p x.1)).B =
            Matrix.of (D x.2).B + (u * (1 - u) / (1 + tot p)) • Matrix.vecMulVec (mk p x.1) (mk p x.1) := by
          ext i j; rfl
        rw [e]; exact h
      · change (mean p fun n => valOp (starCert_lv l) F (s.shift p u n)) = _
        rw [mean_eq_sum, Fintype.sum_prod_type]
        refine sum_congr rfl fun m _ => ?_
        rw [hF, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [starCert_shift_add]; ring

/-- The matrix `h hᵀ + B` of a state. -/
def St.marksMatrix (s : St ℝ) (i j : Fin 4) : ℝ := s.h i * s.h j + s.B i j

/-- The atoms of a star. -/
theorem starCert_atoms (l : List ((Fin 4 → ℝ) × ℝ)) (hl : ∀ x ∈ l, (∀ i, 0 ≤ x.1 i) ∧ 0 ≤ x.2 ∧ x.2 ≤ 1) (q : Fin 4 → ℝ)
    (hq : ∀ i, 0 ≤ q i) :
    ∃ (A : Type) (_ : Fintype A) (c : A → ℝ) (D : A → St ℝ), (∀ a, 0 ≤ c a) ∧ ∑ a, c a = 1 ∧
      (∀ a, (D a).H = 1 + tot q + starCert_lvH l) ∧ (∀ a, (Matrix.of (D a).marksMatrix).PosSemidef) ∧
      ∀ (F : St ℝ → ℝ) (E : Fin 4 → ℝ), (mean q fun n => valOp (starCert_lv l) F (hub E q n)) = ∑ a, c a * F ((D a).addBundles E) := by
  obtain ⟨A, _, c, D, hc, h1, hH, hB, hF⟩ := starCert_atoms_leaves l hl
  refine ⟨Mks × A, inferInstance, fun x => wt q x.1 * c x.2, fun x => (hub 0 q (mk q x.1)).addLeaves (D x.2),
    fun x => mul_nonneg (wt_nonneg hq _) (hc _), ?_, fun x => ?_, fun x => ?_, fun F E => ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← mul_sum, h1, mul_one]
    have h := mean_eq_sum q fun _ => 1
    simp only [mul_one] at h
    rw [← h]; exact mean_one hq
  · simp only [St.addLeaves, hub, hH]
  · have hv : (Matrix.vecMulVec (fun i => mk q x.1 i + (D x.2).h i) (fun i => mk q x.1 i + (D x.2).h i)).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star (fun i => mk q x.1 i + (D x.2).h i)
    have h := hv.add (hB x.2)
    have e : Matrix.of ((hub 0 q (mk q x.1)).addLeaves (D x.2)).marksMatrix =
        Matrix.vecMulVec (fun i => mk q x.1 i + (D x.2).h i) (fun i => mk q x.1 i + (D x.2).h i) + Matrix.of (D x.2).B := by
      ext i j
      change (mk q x.1 i + (D x.2).h i) * (mk q x.1 j + (D x.2).h j) + (0 + (D x.2).B i j) =
        (mk q x.1 i + (D x.2).h i) * (mk q x.1 j + (D x.2).h j) + (D x.2).B i j
      ring
    rw [e]; exact h
  · rw [mean_eq_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun m _ => ?_
    rw [hF, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have e : (hub E q (mk q m)).addLeaves (D a) = ((hub 0 q (mk q m)).addLeaves (D a)).addBundles E := by
      simp only [St.addLeaves, St.addBundles, hub, Pi.zero_apply, zero_add]
    rw [e]; ring

/-! ## Independence -/

/-- `f` depends only on the entry `k` of `N`, on `H`, and on the ends `a` and `c`. -/
def DependsOnTwo (k a c : Fin 4) (f : St ℝ → ℝ) : Prop := ∀ s s' : St ℝ, s.N k = s'.N k → s.H = s'.H → s.h a = s'.h a →
  s.h c = s'.h c → s.B a c = s'.B a c → f s = f s'

theorem DependsOnTwo.shift {k a c : Fin 4} (hk : ∀ n : Fin 4 → ℝ, cross n k = n a * n c) {f : St ℝ → ℝ} (h : DependsOnTwo k a c f)
    (s : St ℝ) (p : Fin 4 → ℝ) (u : ℝ) (n n' : Fin 4 → ℝ) (ha : n a = n' a) (hc : n c = n' c) :
    f (s.shift p u n) = f (s.shift p u n') := by
  apply h <;> simp only [St.shift, hk, ha, hc]

theorem DependsOnTwo.valOp {k a c : Fin 4} (hk : ∀ n : Fin 4 → ℝ, cross n k = n a * n c) {f : St ℝ → ℝ} (h : DependsOnTwo k a c f) :
    ∀ l : List ((Fin 4 → ℝ) × ℝ), DependsOnTwo k a c (valOp (starCert_lv l) f)
  | [] => h
  | (p, u) :: l => by
      intro s s' h1 h2 h3 h4 h5
      refine mean_congr fun n => ?_
      apply DependsOnTwo.valOp hk h l <;> simp only [St.shift, h1, h2, h3, h4, h5]

/-- Independence of the marks at the ends `a, c` and at the ends `b, d`. -/
def IndependentMeans (a c b d : Fin 4) : Prop := ∀ (p : Fin 4 → ℝ) (f g : (Fin 4 → ℝ) → ℝ), (∀ i, 0 ≤ p i) →
  (∀ n n', n a = n' a → n c = n' c → f n = f n') → (∀ n n', n b = n' b → n d = n' d → g n = g n') →
  (mean p fun n => f n * g n) = mean p f * mean p g

theorem starCert_indep_02_13 : IndependentMeans 0 2 1 3 := by
  intro p f g hp hf hg
  have h0 : 1 + p 0 ≠ 0 := by have := hp 0; positivity
  have h1 : 1 + p 1 ≠ 0 := by have := hp 1; positivity
  have h2 : 1 + p 2 ≠ 0 := by have := hp 2; positivity
  have h3 : 1 + p 3 ≠ 0 := by have := hp 3; positivity
  have ef : f = fun n => (fun x y => f ![x, 0, y, 0]) (n 0) (n 2) := funext fun n => hf _ _ rfl rfl
  have eg : g = fun n => (fun x y => g ![0, x, 0, y]) (n 1) (n 3) := funext fun n => hg _ _ rfl rfl
  generalize (fun x y => f ![x, 0, y, 0]) = f' at ef
  generalize (fun x y => g ![0, x, 0, y]) = g' at eg
  subst ef eg
  simp only [mean, mean1, Matrix.cons_val]
  field_simp

theorem starCert_indep_03_12 : IndependentMeans 0 3 1 2 := by
  intro p f g hp hf hg
  have h0 : 1 + p 0 ≠ 0 := by have := hp 0; positivity
  have h1 : 1 + p 1 ≠ 0 := by have := hp 1; positivity
  have h2 : 1 + p 2 ≠ 0 := by have := hp 2; positivity
  have h3 : 1 + p 3 ≠ 0 := by have := hp 3; positivity
  have ef : f = fun n => (fun x y => f ![x, 0, 0, y]) (n 0) (n 3) := funext fun n => hf _ _ rfl rfl
  have eg : g = fun n => (fun x y => g ![0, x, y, 0]) (n 1) (n 2) := funext fun n => hg _ _ rfl rfl
  generalize (fun x y => f ![x, 0, 0, y]) = f' at ef
  generalize (fun x y => g ![0, x, y, 0]) = g' at eg
  subst ef eg
  simp only [mean, mean1, Matrix.cons_val]
  field_simp

theorem starCert_valOp_mul {k k' a c b d : Fin 4} (hi : IndependentMeans a c b d) (hk : ∀ n : Fin 4 → ℝ, cross n k = n a * n c)
    (hk' : ∀ n : Fin 4 → ℝ, cross n k' = n b * n d) {f g : St ℝ → ℝ} (hf : DependsOnTwo k a c f) (hg : DependsOnTwo k' b d g) :
    ∀ l : List ((Fin 4 → ℝ) × ℝ), (∀ x ∈ l, ∀ i, 0 ≤ x.1 i) → ∀ s,
      valOp (starCert_lv l) (fun s => f s * g s) s = valOp (starCert_lv l) f s * valOp (starCert_lv l) g s
  | [], _, _ => rfl
  | (p, u) :: l, hl, s => by
      change (mean p fun n => valOp (starCert_lv l) (fun s => f s * g s) (s.shift p u n)) =
        (mean p fun n => valOp (starCert_lv l) f (s.shift p u n)) * mean p fun n => valOp (starCert_lv l) g (s.shift p u n)
      rw [mean_congr fun n => starCert_valOp_mul hi hk hk' hf hg l (fun x hx => hl x (by simp [hx])) (s.shift p u n)]
      exact hi p _ _ (hl (p, u) (by simp)) (fun n n' h1 h2 => (hf.valOp hk l).shift hk s p u n n' h1 h2)
        (fun n n' h1 h2 => (hg.valOp hk' l).shift hk' s p u n n' h1 h2)

/-- The mean of a product of two independent functions, with the marks of the hub. -/
theorem starCert_mean_mul {k k' a c b d : Fin 4} (hi : IndependentMeans a c b d) (hk : ∀ n : Fin 4 → ℝ, cross n k = n a * n c)
    (hk' : ∀ n : Fin 4 → ℝ, cross n k' = n b * n d) {f g : St ℝ → ℝ} (hf : DependsOnTwo k a c f) (hg : DependsOnTwo k' b d g)
    (l : List ((Fin 4 → ℝ) × ℝ)) (hl : ∀ x ∈ l, ∀ i, 0 ≤ x.1 i) (E q : Fin 4 → ℝ) (hq : ∀ i, 0 ≤ q i) :
    (mean q fun n => valOp (starCert_lv l) (fun s => f s * g s) (hub E q n)) =
      (mean q fun n => valOp (starCert_lv l) f (hub E q n)) * mean q fun n => valOp (starCert_lv l) g (hub E q n) := by
  rw [mean_congr fun n => starCert_valOp_mul hi hk hk' hf hg l hl (hub E q n)]
  refine hi q _ _ hq (fun n n' h1 h2 => ?_) (fun n n' h1 h2 => ?_)
  · apply hf.valOp hk l <;> simp only [hub, h1, h2]
  · apply hg.valOp hk' l <;> simp only [hub, h1, h2]

end Stars
