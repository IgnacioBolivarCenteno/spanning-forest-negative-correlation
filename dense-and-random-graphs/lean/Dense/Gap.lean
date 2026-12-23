import Dense.Coef
import Dense.Border

/-!
# The exact formula with two marked edges

`Gh` is the Gram matrix of the potentials: index `inl i` for a vertex, `inr 0`, `inr 1` for the marked edges `ab`, `cd`. For all
weights `x`, `y` of the marked edges, `Z(x,y) = T (q0 + x qe + y qf + x y qef)` with explicit sums over sets of vertices.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Matrix

namespace Dense
universe u v

section
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {κ : Type v} [Fintype κ] [DecidableEq κ]

theorem pm_sub (A : Matrix ι ι ℝ) (U : Finset ι) : pm A U = (Matrix.of fun i j : U => A i j).det := by
  have h1 : ∀ i, ¬ i ∈ U → ∀ j, j ∈ U → mk A U i j = 0 := by
    intro i hi j hj
    simp only [mk, if_neg hi]
    exact Matrix.one_apply_ne (fun h => hi (h ▸ hj))
  rw [pm, Matrix.twoBlockTriangular_det (mk A U) (fun i => i ∈ U) h1]
  have h2 : (toSquareBlockProp (mk A U) fun i => ¬ i ∈ U) = 1 := by
    ext i j
    change mk A U i j = _
    simp only [mk, if_neg i.2, Matrix.one_apply, Subtype.ext_iff]
  rw [h2, det_one, mul_one]
  have h3 : (toSquareBlockProp (mk A U) fun i => i ∈ U) = Matrix.of fun i j : U => A i j := by
    ext i j
    change mk A U i j = _
    simp only [mk, if_pos i.2]; rfl
  rw [h3]
  congr!

theorem pm_submatrix (A : Matrix ι ι ℝ) (f : κ ↪ ι) (U : Finset κ) : pm (A.submatrix f f) U = pm A (U.map f) := by
  let e : U ≃ (U.map f) := Equiv.ofBijective (fun x => ⟨f x, Finset.mem_map_of_mem f x.2⟩) ⟨fun x y h => by
      have := f.injective (congrArg Subtype.val h); exact Subtype.ext this, fun y => by
      obtain ⟨x, hx, hy⟩ := Finset.mem_map.1 y.2; exact ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
  rw [pm_sub, pm_sub, ← Matrix.det_submatrix_equiv_self e]
  rfl

theorem pm_dep3 {A : Matrix ι ι ℝ} {U : Finset ι} {x y z : ι} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hzx : z ≠ x) (hzy : z ≠ y)
    (h : ∀ j, A z j = A x j - A y j) : pm A U = 0 := by
  rw [pm, ← Matrix.exists_vecMul_eq_zero_iff]
  refine ⟨Pi.single z 1 - Pi.single x 1 + Pi.single y 1, ?_, ?_⟩
  · intro h0
    have := congrFun h0 z
    simp [Pi.single_apply, hzx, hzy] at this
  · funext j
    simp [Matrix.add_vecMul, Matrix.sub_vecMul, mk, hx, hy, hz, h]
end

section
variable {V : Type u} [DecidableEq V] [Fintype V]

/-- The incidence vectors of the marked edges. -/
def mB (a b c d : V) : Matrix (Option V) (Fin 2) ℝ := fun i ρ => if ρ = 0 then bv (some a) (some b) i else bv (some c) (some d) i

/-- The Gram matrix on the vertices and the two marked edges. -/
def Gh (h : Matrix (Option V) (Option V) ℝ) (a b c d : V) : Matrix (V ⊕ Fin 2) (V ⊕ Fin 2) ℝ :=
  (bord h (h * mB a b c d) ((mB a b c d)ᵀ * h * mB a b c d)).submatrix (Sum.map some id) (Sum.map some id)

theorem mul_bv (h : Matrix (Option V) (Option V) ℝ) (a b c d : V) (i : Option V) :
    (h * mB a b c d) i 0 = h i (some a) - h i (some b) ∧ (h * mB a b c d) i 1 = h i (some c) - h i (some d) := by
  constructor <;> simp [Matrix.mul_apply, mB, bv, mul_sub, Finset.sum_sub_distrib, Pi.single_apply]

theorem bv_mul {α : Type*} [Fintype α] (M : Matrix (Option V) α ℝ) (a b c d : V) (j : α) :
    ((mB a b c d)ᵀ * M) 0 j = M (some a) j - M (some b) j ∧ ((mB a b c d)ᵀ * M) 1 j = M (some c) j - M (some d) j := by
  constructor <;> simp [Matrix.mul_apply, mB, bv, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

theorem Gh_row (h : Matrix (Option V) (Option V) ℝ) (hs : hᵀ = h) (a b c d : V) (j : V ⊕ Fin 2) :
    Gh h a b c d (.inr 0) j = Gh h a b c d (.inl a) j - Gh h a b c d (.inl b) j ∧
    Gh h a b c d (.inr 1) j = Gh h a b c d (.inl c) j - Gh h a b c d (.inl d) j := by
  have h1 : ∀ i j, h i j = h j i := fun i j => (congrFun (congrFun hs j) i)
  rcases j with j | ρ
  · simp only [Gh, Matrix.submatrix_apply, Sum.map_inl, Sum.map_inr, id, bord_rl, bord_ll, (mul_bv h a b c d _).1, (mul_bv h a b c d _).2]
    exact ⟨by rw [h1 (some j), h1 (some j)], by rw [h1 (some j), h1 (some j)]⟩
  · simp only [Gh, Matrix.submatrix_apply, Sum.map_inl, Sum.map_inr, id, bord_rr, bord_lr, Matrix.mul_assoc]
    exact bv_mul (h * mB a b c d) a b c d ρ

/-- The minor on the vertices `S` and the marked edges `R`. -/
def Dt (h : Matrix (Option V) (Option V) ℝ) (a b c d : V) (S : Finset V) (R : Finset (Fin 2)) : ℝ := pm (Gh h a b c d) (S.disjSum R)

section
variable (r : ℕ) (p : V → ℝ) (L : List (Ed V)) (h : Matrix (Option V) (Option V) ℝ) (a b c d : V)
noncomputable def q0 : ℝ := ∑ S : Finset V, co 2 p L S * Dt h a b c d S ∅
noncomputable def qe : ℝ := ∑ S : Finset V, (co 2 p L S * Dt h a b c d S {0} -
  if a ∈ S ∧ b ∈ S then co 2 p L ((S.erase a).erase b) * Dt h a b c d S ∅ else 0)
noncomputable def qf : ℝ := ∑ S : Finset V, (co 2 p L S * Dt h a b c d S {1} -
  if c ∈ S ∧ d ∈ S then co 2 p L ((S.erase c).erase d) * Dt h a b c d S ∅ else 0)
noncomputable def qef : ℝ := ∑ S : Finset V, (co 2 p L S * Dt h a b c d S {0, 1} -
  (if c ∈ S ∧ d ∈ S then co 2 p L ((S.erase c).erase d) * Dt h a b c d S {0} else 0) -
  (if a ∈ S ∧ b ∈ S then co 2 p L ((S.erase a).erase b) * Dt h a b c d S {1} else 0) +
  if a ∈ S ∧ b ∈ S then (if c ∈ (S.erase a).erase b ∧ d ∈ (S.erase a).erase b then
    co 2 p L ((((S.erase a).erase b).erase c).erase d) * Dt h a b c d S ∅ else 0) else 0)
end

/-- **The formula with two marked edges.** -/
theorem marked_formula {p : V → ℝ} (hp : ∑ i, p i = 1) (L : List (Ed V)) {h : Matrix (Option V) (Option V) ℝ}
    (hh : h * LL p L = 1) (hs : hᵀ = h) {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    fs one (⟨a, b, x⟩ :: ⟨c, d, y⟩ :: L) st0 =
      -(LL p L).det * (q0 p L h a b c d + x * qe p L h a b c d + y * qf p L h a b c d + x * y * qef p L h a b c d) := by
  have hdet : (LL p L).det * h.det = 1 := by rw [mul_comm, ← det_mul, hh, det_one]
  rw [exact_formula _ univ p hp (fun e _ => ⟨mem_univ _, mem_univ _⟩), RR, Finset.powerset_univ, q0, qe, qf, qef]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro S _
  -- the minor
  have hU : up (univ \ S) = (S.map ⟨some, Option.some_injective V⟩)ᶜ := by
    ext o; rcases o with _ | i <;> simp [up]
  have hj : ∀ R : Finset (Fin 2), pm (bord (LL p L) (mB a b c d) 0) ((up (univ \ S)).disjSum R) =
      (LL p L).det * ((-1) ^ R.card * Dt h a b c d S R) := by
    intro R
    have h1 := jacobi hh (LL_symm p L) hs (mB a b c d) (S.map ⟨some, Option.some_injective V⟩) R
    have h2 : Dt h a b c d S R = pm (bord h (h * mB a b c d) ((mB a b c d)ᵀ * h * mB a b c d))
        ((S.map ⟨some, Option.some_injective V⟩).disjSum R) := by
      have h3 := pm_submatrix (bord h (h * mB a b c d) ((mB a b c d)ᵀ * h * mB a b c d))
        ⟨Sum.map some id, Sum.map_injective.2 ⟨Option.some_injective V, Function.injective_id⟩⟩ (S.disjSum R)
      rw [Dt, Gh]
      refine Eq.trans h3 ?_
      congr 1
      ext z; rcases z with (_ | i) | ρ <;> simp
    rw [hU, h2, ← h1, ← mul_assoc, hdet, one_mul]
  have hpm : pm (LL p (⟨a, b, x⟩ :: ⟨c, d, y⟩ :: L)) (up (univ \ S)) =
      (LL p L).det * (Dt h a b c d S ∅ + x * Dt h a b c d S {0} + y * Dt h a b c d S {1} + x * y * Dt h a b c d S {0, 1}) := by
    have h1 : LL p (⟨a, b, x⟩ :: ⟨c, d, y⟩ :: L) = LL p L + x • vecMulVec (fun i => mB a b c d i 0) (fun i => mB a b c d i 0) +
        y • vecMulVec (fun i => mB a b c d i 1) (fun i => mB a b c d i 1) := by
      simp only [LL]
      have e0 : (fun i => mB a b c d i 0) = bv (some a) (some b) := by funext i; simp [mB]
      have e1 : (fun i => mB a b c d i 1) = bv (some c) (some d) := by funext i; simp [mB]
      rw [e0, e1]; abel
    rw [h1, pm_two_updates _ _ _ hx hy, hj, hj, hj, hj]
    simp; ring
  have z0 : ∀ R : Finset (Fin 2), 0 ∈ R → a ∈ S → b ∈ S → Dt h a b c d S R = 0 := fun R hR ha hb =>
    pm_dep3 (x := .inl a) (y := .inl b) (z := .inr 0) (by simp [ha]) (by simp [hb]) (by simp [hR]) (by simp) (by simp)
      fun j => (Gh_row h hs a b c d j).1
  have z1 : ∀ R : Finset (Fin 2), 1 ∈ R → c ∈ S → d ∈ S → Dt h a b c d S R = 0 := fun R hR ha hb =>
    pm_dep3 (x := .inl c) (y := .inl d) (z := .inr 1) (by simp [ha]) (by simp [hb]) (by simp [hR]) (by simp) (by simp)
      fun j => (Gh_row h hs a b c d j).2
  rw [hpm, cf_cons, cf_cons, cf_cons, ← ask_two]
  simp only [ne_eq, hab, hcd, not_false_eq_true, true_and]
  change -((co 2 p L S - _ - _) * _) = _
  by_cases h1 : a ∈ S ∧ b ∈ S
  · rw [z0 {0} (by simp) h1.1 h1.2, z0 {0, 1} (by simp) h1.1 h1.2]
    by_cases h2 : c ∈ S ∧ d ∈ S
    · rw [z1 {1} (by simp) h2.1 h2.2]
      simp only [h1, h2, if_true, and_self]
      split_ifs <;> simp only [co] <;> ring
    · have h3 : ¬ (c ∈ (S.erase a).erase b ∧ d ∈ (S.erase a).erase b) := fun h => h2
        ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h.1), Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h.2)⟩
      simp only [h1, h2, h3, if_true, if_false, and_self]
      simp only [co]; ring
  · by_cases h2 : c ∈ S ∧ d ∈ S
    · rw [z1 {1} (by simp) h2.1 h2.2, z1 {0, 1} (by simp) h2.1 h2.2]
      simp only [h1, h2, if_true, if_false, and_self]
      simp only [co]; ring
    · simp only [h1, h2, if_false]
      simp only [co]; ring

/-- The determinant is, up to the sign, the sum over the spanning trees: positive and at most the sum over the forests. -/
theorem tree_le (L : List (Ed V)) : ∀ (W : Finset V) (p : V → ℝ), (∑ i ∈ W, p i = 1) → (∀ e ∈ L, e.a ∈ W ∧ e.b ∈ W) →
    (∀ e ∈ L, 0 ≤ e.w) → 0 ≤ -pm (LL p L) (up W) ∧ -pm (LL p L) (up W) ≤ fs one L st0 := by
  generalize hn : L.length = n
  induction n generalizing L with
  | zero =>
    intro W p hp _ _
    rw [List.length_eq_zero_iff.1 hn]
    change 0 ≤ -pm (LL p []) (up W) ∧ -pm (LL p []) (up W) ≤ 1
    rcases Nat.lt_or_ge 1 W.card with h | h
    · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 h
      have : pm (LL p []) (up W) = 0 := by
        by_cases h0 : p j = 0
        · apply pm_zero_row (x := some j) (some_mem_up.2 hj)
          intro k; cases k <;> simp [LL, bs, h0]
        · apply pm_dep (x := some i) (y := some j) (some_mem_up.2 hi) (some_mem_up.2 hj) (by simpa using hij) (p i / p j)
          intro k; cases k <;> simp [LL, bs]
          field_simp
      rw [this]; simp
    · have hW : W.card = 1 := by
        rcases Nat.lt_or_ge W.card 1 with h' | h'
        · have h0 : W = ∅ := Finset.card_eq_zero.1 (by omega)
          subst h0; simp at hp
        · omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hW
      have h3 : up ({i} : Finset V) = ({some i, none} : Finset (Option V)) := by ext x; cases x <;> simp [up]
      rw [h3, pm_two (LL p []) (c := p i) (by simp) (by simp [LL, bs]) (by simp [LL, bs]) (by simp [LL, bs]) (by simp [LL, bs])]
      rw [Finset.sum_singleton] at hp
      rw [hp]; norm_num
  | succ n ih =>
    intro W p hp hL hw
    obtain ⟨e, L, rfl⟩ : ∃ e L', L = e :: L' := by
      cases L with
      | nil => simp at hn
      | cons e L => exact ⟨e, L, rfl⟩
    have hn' : L.length = n := by simpa using hn
    have hL' : ∀ e ∈ L, e.a ∈ W ∧ e.b ∈ W := fun e' h => hL e' (by simp [h])
    have hw' : ∀ e ∈ L, 0 ≤ e.w := fun e' h => hw e' (by simp [h])
    obtain ⟨ha, hb⟩ := hL e (by simp)
    have he := hw e (by simp)
    obtain ⟨i1, i2⟩ := ih L hn' W p hp hL' hw'
    rw [fs]
    by_cases hab : e.a = e.b
    · have h1 : (st0 : St V).l e.a = (st0 : St V).l e.b := hab
      have : LL p (e :: L) = LL p L := by rw [LL, hab]; ext i j; simp [bv, vecMulVec_apply]
      rw [if_pos h1, add_zero, this]; exact ⟨i1, i2⟩
    · have h1 : ¬ (st0 : St V).l e.a = (st0 : St V).l e.b := hab
      rw [if_neg h1]
      set W0 := (W.erase e.a).erase e.b with hW0
      have hW : W = insert e.a (insert e.b W0) := by
        rw [hW0, Finset.insert_erase (by simp [hb, Ne.symm hab]), Finset.insert_erase ha]
      have a0 : e.a ∉ W0 := by simp [hW0]
      have b0 : e.b ∉ W0 := by simp [hW0]
      have h2 : fs one L (mg e.a e.b st0) = fs one (L.map (Ed.mp (ctr e.a e.b))) st0 := by
        apply fs_one_rel
        intro x _ y _
        rw [mg_l_iff]
        simp only [st0, ctr, id]
        by_cases hx : x = e.b <;> by_cases hy : y = e.b <;> simp [hx, hy, eq_comm]
      have h3 : ∑ i ∈ insert e.a W0, cp e.a e.b p i = 1 := by
        rw [← hp, hW, Finset.sum_insert a0, Finset.sum_insert (by simp [hab, a0]), Finset.sum_insert b0]
        have : ∑ i ∈ W0, cp e.a e.b p i = ∑ i ∈ W0, p i :=
          Finset.sum_congr rfl fun i hi => by rw [cp, if_neg]; rintro rfl; exact a0 hi
        rw [this]; simp [cp]; ring
      have h4 : ∀ e' ∈ L.map (Ed.mp (ctr e.a e.b)), e'.a ∈ insert e.a W0 ∧ e'.b ∈ insert e.a W0 := by
        intro e' h
        obtain ⟨e'', h5, rfl⟩ := List.mem_map.1 h
        obtain ⟨h6, h7⟩ := hL' e'' h5
        rw [hW] at h6 h7
        simp only [Ed.mp, ctr, mem_insert] at h6 h7 ⊢
        constructor <;> split_ifs <;> tauto
      have h5 : ∀ e' ∈ L.map (Ed.mp (ctr e.a e.b)), 0 ≤ e'.w := by
        intro e' h
        obtain ⟨e'', h5, rfl⟩ := List.mem_map.1 h
        exact hw' e'' h5
      obtain ⟨j1, j2⟩ := ih _ (by simpa using hn') _ _ h3 h4 h5
      have h6 : pm (LL p (e :: L)) (up W) = pm (LL p L) (up W) +
          e.w * pm (LL (cp e.a e.b p) (L.map (Ed.mp (ctr e.a e.b)))) (up (insert e.a W0)) := by
        rw [LL, pm_edge_both _ (some_mem_up.2 ha) (some_mem_up.2 hb) (by simpa using hab)]
        congr 2
        have : (up W).erase (some e.b) = up (insert e.a W0) := by
          rw [hW, up_insert, up_insert, up_insert, Finset.insert_comm,
            Finset.erase_insert (by simp [some_mem_up, b0, Ne.symm hab])]
        rw [this]
        apply pm_congr
        intro i hi j hj
        rw [LL_ctr p hab L i j]
        · rintro rfl; simp [some_mem_up, b0, Ne.symm hab] at hi
        · rintro rfl; simp [some_mem_up, b0, Ne.symm hab] at hj
      rw [h2, h6]
      constructor
      · nlinarith [mul_nonneg he j1]
      · nlinarith [mul_le_mul_of_nonneg_left j2 he]

end
end Dense
