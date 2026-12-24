import ThreeVertices.GoodTables

/-!
# Statements for graphs with at most three inner vertices (steps 11 to 18 of `README.md`)

Tables with negative entries occur in the cube part, so everything is stated with the polynomial `Ph` and with `Good`,
not with the 64 coefficients.
-/

open KGW KGW.PS Finset Matrix

namespace Three

/-- Good with `Ph > 0`. -/
def Strict (T : Tab) : Prop := Good T ∧ 0 < Ph T

/-! ## Tables of small graphs -/

/-- `PT` depends continuously on the weights. -/
def PT_cont_st : Prop := Continuous fun p : (Fin 3 → Fin 4 → ℝ) × (Fin 3 → ℝ) => PT p.1 p.2

/-- All six pairs of terminals are connected with positive weight if every terminal shares an inner neighbour
with the terminal `c`. -/
def PT_adm_st : Prop := ∀ s r, NnG s r → (∃ c, ∀ a, ∃ i, 0 < s i a ∧ 0 < s i c) → Admissible (PT s r)

/-- Step 11, the base graph. Inner vertex `i` is joined to the terminal 3 and to the two terminals other than `i` in
`{0, 1, 2}`; no inner edges, any terminal edges. -/
def base_st : Prop := ∀ (s : Fin 3 → Fin 4 → ℝ) (v : Fin 6 → ℝ), (∀ i a, a.val = i.val → s i a = 0) →
  (∀ i a, a.val ≠ i.val → 0 < s i a) → (∀ k, 0 ≤ v k) → 0 < PT s 0 14 ∧ 0 < Ph (ad v (PT s 0))

/-- Step 12. The tables of the list are admissible (so none is of the form `iso0 T`), one of positive weight is strict. -/
def fibre2_st : Prop := ∀ (n : ℕ) (T : Tab) (Ts : Fin n → Tab) (mu : Fin n → ℝ), Admissible T →
  (∀ a, Admissible (Ts a)) → (∀ a, Good (Ts a)) → (∀ a, iso0 (Ts a) = iso0 T) → (∀ a, 0 ≤ mu a) →
  T - iso0 T = ∑ a, mu a • (Ts a - iso0 T) → (∃ a, 0 < mu a ∧ 0 < Ph (Ts a)) → Strict T

/-- Step 13. -/
def hubs2_st : Prop := ∀ (β : Tab) (a b : Fin 2 → ℝ), Admissible β → Strict β → (∀ i, 0 < a i) → (∀ i, 0 < b i) →
  Strict (TH β a b)

/-- The graph `S1` of step 18: one inner vertex joined to all terminals; the terminals 0, 1, 3 are pairwise joined. -/
def S1_st : Prop := ∀ (a : Fin 4 → ℝ) (v : Fin 6 → ℝ), (∀ i, 0 < a i) → (∀ k, 0 ≤ v k) → 0 < v 0 → 0 < v 2 → 0 < v 4 →
  Strict (ad v (PT ![a, 0, 0] 0))

/-- The graph `S2` of step 18: two joined inner vertices, both joined to all terminals, and the terminals 0, 3 are joined. -/
def S2_st : Prop := ∀ (a b : Fin 4 → ℝ) (c : ℝ) (v : Fin 6 → ℝ), (∀ i, 0 < a i) → (∀ i, 0 < b i) → 0 < c →
  (∀ k, 0 ≤ v k) → 0 < v 2 → Strict (ad v (PT ![a, b, 0] ![0, 0, c]))

/-- Patterns `D`, `D'`: terminals 0 and 1 miss the inner vertex 2; terminal 2 may miss the inner vertex 0. -/
def D_st : Prop := ∀ s r, NnG s r → (∀ k, 0 < r k) → s 2 0 = 0 → s 2 1 = 0 →
  (∀ i a, ¬ (i = 2 ∧ (a = 0 ∨ a = 1)) → ¬ (i = 0 ∧ a = 2) → 0 < s i a) → Strict (PT s r)

/-! ## Edge removal (step 14) -/

/-- `Γ_i`: terminal 0 is placed at the inner vertex 0, the inner vertices 1 and 2 stay; `e` is the new weight between them. -/
def Gi (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (e : ℝ) : Tab :=
  ad ![s 0 1, s 0 2, s 0 3, 0, 0, 0] (PT ![![e, s 1 1, s 1 2, s 1 3], ![r 1, s 2 1, s 2 2, s 2 3], 0] ![0, 0, r 0])
/-- `Γ_j`: the same with the inner vertex 1. -/
def Gj (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (e : ℝ) : Tab :=
  ad ![s 1 1, s 1 2, s 1 3, 0, 0, 0] (PT ![![e, s 0 1, s 0 2, s 0 3], ![r 0, s 2 1, s 2 2, s 2 3], 0] ![0, 0, r 1])
/-- `Γ'`: new weights `a, b` of the two edges at the terminal 0, and no edge between the inner vertices 0 and 1. -/
def Gp (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (a b : ℝ) : Tab :=
  PT ![![a, s 0 1, s 0 2, s 0 3], ![b, s 1 1, s 1 2, s 1 3], s 2] ![r 0, r 1, 0]

/-- The identity of step 14 (compare Lemma 8.1): the parameters are `a, b > 0` and `θ > 1`. -/
def removal_id_st : Prop := ∀ (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (a b th : ℝ), 0 < a → 0 < b → 1 < th →
  let S' := 1 + a + b; let ui := a / S' / th; let uj := b / S' / th; let S := (1 - ui - uj)⁻¹; let e := a * b / S'
  let ka := 1 - 1 / th
  s 2 0 = 0 → s 0 0 = S * ui → s 1 0 = S * uj → r 2 = e - s 0 0 * s 1 0 / S →
  let T := S⁻¹ • PT s r
  iso0 (Gi s r e) = iso0 T ∧ iso0 (Gj s r e) = iso0 T ∧ iso0 (S'⁻¹ • Gp s r a b) = iso0 T ∧
  T - iso0 T = (th ^ 2)⁻¹ • (S'⁻¹ • Gp s r a b - iso0 T) + (ka * ui) • (Gi s r e - iso0 T)
    + (ka * uj) • (Gj s r e - iso0 T)

/-- Step 14 (compare Proposition 8.2). -/
def removal2_st : Prop := ∀ s r, NnG s r → s 2 0 = 0 → 0 < s 0 0 → 0 < s 1 0 → 0 < r 2 → Admissible (PT s r) →
  ∃ e a b, 0 < e ∧ 0 < a ∧ 0 < b ∧ (Admissible (Gi s r e) → Good (Gi s r e) → Admissible (Gj s r e) → Good (Gj s r e) →
    Admissible (Gp s r a b) → Good (Gp s r a b) → (0 < Ph (Gi s r e) ∨ 0 < Ph (Gp s r a b)) → Strict (PT s r))

/-! ## The cube (steps 15 to 17) -/

/-- The facts (F1), (F2), (F3) of step 15 for the cube family. `f k` is homogeneous of degree `2 k`. -/
def cube_deg_st : Prop := ∀ U s2 s3 r : Fin 3 → ℝ, (∀ i, 0 < U i) → (∀ i, 0 ≤ s2 i) → (∀ i, 0 ≤ s3 i) →
  (∀ i, 0 ≤ r i) →
  (∃ f : Fin 4 → MvPolynomial (Fin 3) ℝ, (∀ k, (f k).IsHomogeneous (2 * k.val)) ∧
    ∀ x : Fin 3 → ℝ, Ph (CT U s2 s3 r x) = ∑ k, MvPolynomial.eval (fun i => x i - 1 / 2) (f k)) ∧
  (∃ K : ℝ, ∀ x : Fin 3 → ℝ, (∀ i, |x i| ≤ 1) → |Ph (CT U s2 s3 r x)| ≤ K * (∑ i, |x i|) ^ 3) ∧
  (∀ i, ∃ K : ℝ, ∀ y : Fin 3 → ℝ, (∀ k, |y k| ≤ 1) → |Ph (CT U s2 s3 r (qpt U i + y))| ≤ K * (∑ k, |y k|) ^ 2)

/-- The curve of step 16 for the parameters `V, m, N`: the point `y`, its `P`, `α`, `Θ`. -/
def cP (V m y : Fin 3 → ℝ) (i : Fin 3) : ℝ := V i + m i * y i
def csi (V m y : Fin 3 → ℝ) (i : Fin 3) : ℝ := y (i + 1) * cP V m y (i + 2) - y (i + 2) * cP V m y (i + 1)
noncomputable def cal (V m y : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (csi V m y (i + 1) + csi V m y (i + 2) - csi V m y i) / 2
noncomputable def cTh (V m y : Fin 3 → ℝ) : ℝ := cal V m y 0 ^ 2 + y 1 * y 2 * cP V m y 0
/-- The line of step 16. -/
def OnLine (V m y : Fin 3 → ℝ) : Prop := ∑ i, y i = 0 ∧ ∑ i, m i * y i = 1 - ∑ i, V i

/-- Step 16, for any function `p` with (F1), (F2), (F3). The line is `y0 + s η`. -/
def curve_st : Prop := ∀ (U m y0 : Fin 3 → ℝ) (p : (Fin 3 → ℝ) → ℝ), (∀ i, 0 < U i) →
  m 0 ≠ m 1 → m 1 ≠ m 2 → m 2 ≠ m 0 → OnLine (fun i => 1 + U i) m y0 →
  (∃ f : Fin 4 → MvPolynomial (Fin 3) ℝ, (∀ k, (f k).IsHomogeneous (2 * k.val)) ∧
    ∀ x : Fin 3 → ℝ, p x = ∑ k, MvPolynomial.eval (fun i => x i - 1 / 2) (f k)) →
  (∃ K : ℝ, ∀ x : Fin 3 → ℝ, (∀ i, |x i| ≤ 1) → |p x| ≤ K * (∑ i, |x i|) ^ 3) →
  (∀ i, ∃ K : ℝ, ∀ y : Fin 3 → ℝ, (∀ k, |y k| ≤ 1) → |p (qpt U i + y)| ≤ K * (∑ k, |y k|) ^ 2) →
  ∃ C : Polynomial ℝ, C.natDegree ≤ 3 ∧ ∀ s c : ℝ,
    let y : Fin 3 → ℝ := fun i => y0 i + s * (m (i + 1) - m (i + 2))
    0 < cTh (fun i => 1 + U i) m y → c ^ 2 * (4 * cTh (fun i => 1 + U i) m y) = 1 →
    64 * cTh (fun i => 1 + U i) m y ^ 3 * p (fun i => 1 / 2 + c * cal (fun i => 1 + U i) m y i) =
      (y 0 * y 1 * y 2) ^ 2 * C.eval s

/-- Step 17, for a continuous family `T` with (F1), (F2), (F3) replaced by the conclusion of `curve_st`. -/
def cube_end_st : Prop := ∀ (U : Fin 3 → ℝ) (T : (Fin 3 → ℝ) → Tab), (∀ i, 0 < U i) → Continuous T →
  (∀ x, 0 < T x 14) → (∀ i, ¬ Good (T (qpt U i)) ∧ ¬ Good (T (1 - qpt U i))) →
  (∀ m y0 : Fin 3 → ℝ, m 0 ≠ m 1 → m 1 ≠ m 2 → m 2 ≠ m 0 → OnLine (fun i => 1 + U i) m y0 →
    ∃ C : Polynomial ℝ, C.natDegree ≤ 3 ∧ ∀ s c : ℝ,
      let y : Fin 3 → ℝ := fun i => y0 i + s * (m (i + 1) - m (i + 2))
      0 < cTh (fun i => 1 + U i) m y → c ^ 2 * (4 * cTh (fun i => 1 + U i) m y) = 1 →
      64 * cTh (fun i => 1 + U i) m y ^ 3 * Ph (T fun i => 1 / 2 + c * cal (fun i => 1 + U i) m y i) =
        (y 0 * y 1 * y 2) ^ 2 * C.eval s) →
  (∀ x, OpenFace x → Strict (T x)) → ∀ x, (∀ i, 0 < x i ∧ x i < 1) → Good (T x)

/-- Steps 15 to 17 for the cube family. -/
def cube2_st : Prop := ∀ U s2 s3 r : Fin 3 → ℝ, (∀ i, 0 < U i) → (∀ i, 0 ≤ s2 i) → (∀ i, 0 ≤ s3 i) →
  (∀ i, 0 ≤ r i) → (∀ x, OpenFace x → Strict (CT U s2 s3 r x)) →
  ∀ x, (∀ i, 0 < x i ∧ x i < 1) → Good (CT U s2 s3 r x)

theorem cube2_of (hside : cube_side_st) (hdeg : cube_deg_st) (hcur : curve_st) (hend : cube_end_st) : cube2_st := by
  intro U s2 s3 r hU h2 h3 hr hf x hx
  obtain ⟨hc, h14, hq⟩ := hside U s2 s3 r hU h2 h3 hr
  obtain ⟨F1, F2, F3⟩ := hdeg U s2 s3 r hU h2 h3 hr
  exact hend U (CT U s2 s3 r) hU hc h14 hq
    (fun m y0 h01 h12 h20 hy => hcur U m y0 (fun x => Ph (CT U s2 s3 r x)) hU h01 h12 h20 hy F1 F2 F3) hf x hx

end Three
