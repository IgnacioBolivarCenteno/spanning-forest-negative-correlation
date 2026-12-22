import ThreeVertices.Cube.RunCalculus
import ThreeVertices.CubeStatements

/-! # Edge removal: the identity and the positivity (step 14 of `README.md`) -/

open KGW KGW.PS

namespace Three.CubeAux

set_option maxRecDepth 20000

abbrev E7 := Fin 7 × Fin 7 × ℝ

theorem perm_idx {α : Type*} (f : ℕ → α) {a b : List ℕ} (h : a.Perm b) : (a.map f).Perm (b.map f) := h.map f

theorem run_id_map {φ : Fin 7 → Fin 7} (hφ : Function.Injective φ) (t : Fin 4 → Fin 7) (es : List E7) :
    run (φ ∘ t) (es.map fun e => (φ e.1, φ e.2.1, e.2.2)) (id : Fin 7 → Fin 7) = run t es (id : Fin 7 → Fin 7) := by
  rw [run_map]; exact run_ker _ _ _ _ fun u v => hφ.eq_iff

abbrev T0 : Fin 4 → Fin 7 := ![0, 1, 2, 3]
abbrev T4 : Fin 4 → Fin 7 := ![4, 1, 2, 3]
abbrev T5 : Fin 4 → Fin 7 := ![5, 1, 2, 3]

/-- The edges that do not touch the terminal 0, without the edge between the inner vertices 0 and 1. -/
def bg (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) : List E7 :=
  [(4, 6, r 1), (5, 6, r 0), (3, 4, s 0 3), (3, 5, s 1 3), (3, 6, s 2 3),
   (2, 4, s 0 2), (2, 5, s 1 2), (2, 6, s 2 2), (1, 4, s 0 1), (1, 5, s 1 1), (1, 6, s 2 1)]

theorem PT_bg (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (h : s 2 0 = 0) :
    PT s r = run T0 (bg s r ++ [(0, 4, s 0 0), (0, 5, s 1 0), (4, 5, r 2)]) id := by
  unfold PT
  have p : (PTedges s r).Perm ((0, 6, s 2 0) :: (bg s r ++ [(0, 4, s 0 0), (0, 5, s 1 0), (4, 5, r 2)])) :=
    perm_idx (fun n => (PTedges s r).getD n (0, 0, 0))
      (a := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])
      (b := [14, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0]) (by decide)
  rw [run_perm _ p, h, run_zero]

theorem Gp_bg (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (a b : ℝ) (h : s 2 0 = 0) :
    Gp s r a b = run T0 (bg s r ++ [(0, 4, a), (0, 5, b)]) id := by
  unfold Gp
  refine (PT_bg ![![a, s 0 1, s 0 2, s 0 3], ![b, s 1 1, s 1 2, s 1 3], s 2] ![r 0, r 1, 0] h).trans ?_
  let L : List E7 := bg s r ++ [(0, 4, a), (0, 5, b), (4, 5, (0:ℝ))]
  have p : L.Perm ((4, 5, 0) :: (bg s r ++ [(0, 4, a), (0, 5, b)])) :=
    perm_idx (fun n => L.getD n (0, 0, 0))
      (a := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])
      (b := [13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]) (by decide)
  exact (run_perm _ p _).trans (run_zero _ _ _ _ _)

theorem Gi_bg (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (e : ℝ) :
    Gi s r e = run T4 (bg s r ++ [(4, 5, e)]) id := by
  unfold Gi PT
  have h := ad_run T0 (PTedges ![![e, s 1 1, s 1 2, s 1 3], ![r 1, s 2 1, s 2 2, s 2 3], 0] ![0, 0, r 0])
    (s 0 1) (s 0 2) (s 0 3) (id : Fin 7 → Fin 7)
  refine h.trans ?_
  have hφ : Function.Injective (![6, 1, 2, 3, 0, 4, 5] : Fin 7 → Fin 7) := by decide
  have h2 := run_id_map hφ T4 (bg s r ++ [(4, 5, e)])
  have e0 : (![6, 1, 2, 3, 0, 4, 5] : Fin 7 → Fin 7) ∘ T4 = T0 := by decide
  rw [e0] at h2
  rw [← h2]
  let L := PTedges ![![e, s 1 1, s 1 2, s 1 3], ![r 1, s 2 1, s 2 2, s 2 3], 0] ![0, 0, r 0] ++
    [((1 : Fin 7), (0 : Fin 7), s 0 1), (2, 0, s 0 2), (3, 0, s 0 3)]
  have p : L.Perm ((4, 6, 0) :: (5, 6, 0) :: (3, 6, 0) :: (2, 6, 0) :: (1, 6, 0) :: (0, 6, 0) ::
      ((bg s r ++ [(4, 5, e)]).map fun e : E7 => ((![6, 1, 2, 3, 0, 4, 5] : Fin 7 → Fin 7) e.1,
        (![6, 1, 2, 3, 0, 4, 5] : Fin 7 → Fin 7) e.2.1, e.2.2))) :=
    perm_idx (fun n => L.getD n (0, 0, 0))
      (a := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17])
      (b := [1, 2, 5, 8, 11, 14, 13, 0, 17, 3, 4, 16, 6, 7, 15, 9, 10, 12]) (by decide)
  refine (run_perm _ p _).trans ?_
  simp only [run_zero]

theorem Gj_bg (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (e : ℝ) :
    Gj s r e = run T5 (bg s r ++ [(5, 4, e)]) id := by
  unfold Gj PT
  have h := ad_run T0 (PTedges ![![e, s 0 1, s 0 2, s 0 3], ![r 0, s 2 1, s 2 2, s 2 3], 0] ![0, 0, r 1])
    (s 1 1) (s 1 2) (s 1 3) (id : Fin 7 → Fin 7)
  refine h.trans ?_
  have hφ : Function.Injective (![6, 1, 2, 3, 4, 0, 5] : Fin 7 → Fin 7) := by decide
  have h2 := run_id_map hφ T5 (bg s r ++ [(5, 4, e)])
  have e0 : (![6, 1, 2, 3, 4, 0, 5] : Fin 7 → Fin 7) ∘ T5 = T0 := by decide
  rw [e0] at h2
  rw [← h2]
  let L := PTedges ![![e, s 0 1, s 0 2, s 0 3], ![r 0, s 2 1, s 2 2, s 2 3], 0] ![0, 0, r 1] ++
    [((1 : Fin 7), (0 : Fin 7), s 1 1), (2, 0, s 1 2), (3, 0, s 1 3)]
  have p : L.Perm ((4, 6, 0) :: (5, 6, 0) :: (3, 6, 0) :: (2, 6, 0) :: (1, 6, 0) :: (0, 6, 0) ::
      ((bg s r ++ [(5, 4, e)]).map fun e : E7 => ((![6, 1, 2, 3, 4, 0, 5] : Fin 7 → Fin 7) e.1,
        (![6, 1, 2, 3, 4, 0, 5] : Fin 7 → Fin 7) e.2.1, e.2.2))) :=
    perm_idx (fun n => L.getD n (0, 0, 0))
      (a := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17])
      (b := [1, 2, 5, 8, 11, 14, 0, 13, 3, 17, 4, 6, 16, 7, 9, 15, 10, 12]) (by decide)
  refine (run_perm _ p _).trans ?_
  simp only [run_zero]

/-- The terminal 0 is isolated. -/
def Iso (l : Fin 7 → Fin 7) : Prop := ∀ u, u ≠ 0 → l u ≠ l 0

theorem Iso.merge {l : Fin 7 → Fin 7} (h : Iso l) {x y : Fin 7} (hx : x ≠ 0) (hy : y ≠ 0) : Iso (mergeL l x y) := by
  intro u hu; rw [ne_eq, mergeL_eq]
  have := h u hu; have := h x hx; have := h y hy; grind

theorem bg_iso (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) : ∀ e ∈ bg s r, ∀ l, Iso l → Iso (mergeL l e.1 e.2.1) := by
  intro e he l hl
  refine hl.merge ?_ ?_ <;> (simp only [bg, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide))

section Point
variable {l : Fin 7 → Fin 7} (h : Iso l)
include h

theorem patA4 : patl T0 (mergeL l 0 4) = patl T4 l := by
  rw [patl_comp T0, patl_comp T4]; apply patl_ker
  have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide); have h4 := h 4 (by decide)
  intro i j; simp only [Function.comp]; rw [mergeL_eq]
  fin_cases i <;> fin_cases j <;> simp [T0, T4] <;> grind

theorem patA5 : patl T0 (mergeL l 0 5) = patl T5 l := by
  rw [patl_comp T0, patl_comp T5]; apply patl_ker
  have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide); have h4 := h 5 (by decide)
  intro i j; simp only [Function.comp]; rw [mergeL_eq]
  fin_cases i <;> fin_cases j <;> simp [T0, T5] <;> grind

theorem iso_A : iso0 (ind (patl T0 l)) = ind (patl T0 l) := by
  apply iso0_patl
  · intro j hj; fin_cases j <;> simp [T0] at hj ⊢
    · exact fun e => h 1 (by decide) e.symm
    · exact fun e => h 2 (by decide) e.symm
    · exact fun e => h 3 (by decide) e.symm
  · intros; rfl

theorem iso_4 : iso0 (ind (patl T4 l)) = ind (patl T0 l) := by
  apply iso0_patl
  · intro j hj; fin_cases j <;> simp [T0] at hj ⊢
    · exact fun e => h 1 (by decide) e.symm
    · exact fun e => h 2 (by decide) e.symm
    · exact fun e => h 3 (by decide) e.symm
  · intro i j hi hj; fin_cases i <;> fin_cases j <;> first | rfl | (exact absurd rfl hi) | (exact absurd rfl hj)

theorem iso_5 : iso0 (ind (patl T5 l)) = ind (patl T0 l) := by
  apply iso0_patl
  · intro j hj; fin_cases j <;> simp [T0] at hj ⊢
    · exact fun e => h 1 (by decide) e.symm
    · exact fun e => h 2 (by decide) e.symm
    · exact fun e => h 3 (by decide) e.symm
  · intro i j hi hj; fin_cases i <;> fin_cases j <;> first | rfl | (exact absurd rfl hi) | (exact absurd rfl hj)

/-- The partitions of the last edges: `A` for `l`, `B`, `B'` with 0 at the inner vertex 0 or 1, `C`, `R` after the
two inner vertices are joined. -/
theorem point (x y z a b e : ℝ) : ∃ A B B' C R : Fin 15, iso0 (ind A) = ind A ∧ iso0 (ind B) = ind A ∧
    iso0 (ind B') = ind A ∧ iso0 (ind R) = ind C ∧ iso0 (ind C) = ind C ∧
    ((run T0 [(0, 4, x), (0, 5, y), (4, 5, z)] l = ind A + x • ind B + y • ind B' + z • ind C + (x*y+x*z+y*z) • ind R ∧
      run T0 [(0, 4, a), (0, 5, b)] l = ind A + a • ind B + b • ind B' + (a*b) • ind R ∧
      run T4 [(4, 5, e)] l = ind B + e • ind R ∧ run T5 [(5, 4, e)] l = ind B' + e • ind R) ∨
     (B = B' ∧ run T0 [(0, 4, x), (0, 5, y), (4, 5, z)] l = ind A + x • ind B + y • ind B' ∧
      run T0 [(0, 4, a), (0, 5, b)] l = ind A + a • ind B + b • ind B' ∧
      run T4 [(4, 5, e)] l = ind B ∧ run T5 [(5, 4, e)] l = ind B')) := by
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have hm : Iso (mergeL l 4 5) := h.merge (by decide) (by decide)
  refine ⟨patl T0 l, patl T4 l, patl T5 l, patl T0 (mergeL l 4 5), patl T4 (mergeL l 4 5), iso_A h, iso_4 h, iso_5 h,
    iso_4 hm, iso_A hm, ?_⟩
  have m4 : l 0 ≠ l 4 := fun e => h4 e.symm
  have m5 : l 0 ≠ l 5 := fun e => h5 e.symm
  by_cases c : l 4 = l 5
  · right
    have c' : l 5 = l 4 := c.symm
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [patl_comp T4, patl_comp T5]; apply patl_ker
      intro i j; fin_cases i <;> fin_cases j <;> simp [T4, T5, c]
    · have n1 : mergeL l 0 4 0 = mergeL l 0 4 5 := by rw [mergeL_eq]; grind
      have n2 : mergeL l 0 4 4 = mergeL l 0 4 5 := by rw [mergeL_eq]; grind
      have n3 : mergeL l 0 5 4 = mergeL l 0 5 5 := by rw [mergeL_eq]; grind
      funext k; simp [run, m4, m5, c, n1, n2, n3, patA4 h, patA5 h, ind]
      try (split_ifs <;> ring)
    · have n1 : mergeL l 0 4 0 = mergeL l 0 4 5 := by rw [mergeL_eq]; grind
      funext k; simp [run, m4, m5, n1, patA4 h, patA5 h, ind]
      try (split_ifs <;> ring)
    · funext k; simp [run, c, ind]
    · funext k; simp [run, c, ind]
  · left
    have c' : l 5 ≠ l 4 := fun e => c e.symm
    have n1 : mergeL l 0 4 0 ≠ mergeL l 0 4 5 := by rw [ne_eq, mergeL_eq]; grind
    have n2 : mergeL l 0 4 4 ≠ mergeL l 0 4 5 := by rw [ne_eq, mergeL_eq]; grind
    have n3 : mergeL l 0 5 4 ≠ mergeL l 0 5 5 := by rw [ne_eq, mergeL_eq]; grind
    have n4 : mergeL (mergeL l 0 4) 0 5 4 = mergeL (mergeL l 0 4) 0 5 5 := by simp only [mergeL_eq]; grind
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    have p1 : patl T0 (mergeL (mergeL l 0 4) 0 5) = patl T4 (mergeL l 4 5) := by
      rw [patl_comp T0, patl_comp T4]; apply patl_ker
      intro i j; simp only [Function.comp, mergeL_eq]
      fin_cases i <;> fin_cases j <;> simp [T0, T4] <;> grind
    have p2 : patl T0 (mergeL (mergeL l 0 4) 4 5) = patl T4 (mergeL l 4 5) := by
      rw [patl_comp T0, patl_comp T4]; apply patl_ker
      intro i j; simp only [Function.comp, mergeL_eq]
      fin_cases i <;> fin_cases j <;> simp [T0, T4] <;> grind
    have p3 : patl T0 (mergeL (mergeL l 0 5) 4 5) = patl T4 (mergeL l 4 5) := by
      rw [patl_comp T0, patl_comp T4]; apply patl_ker
      intro i j; simp only [Function.comp, mergeL_eq]
      fin_cases i <;> fin_cases j <;> simp [T0, T4] <;> grind
    have p4 : patl T5 (mergeL l 5 4) = patl T4 (mergeL l 4 5) := by
      rw [patl_comp T5, patl_comp T4]; apply patl_ker
      intro i j; simp only [Function.comp, mergeL_eq]
      fin_cases i <;> fin_cases j <;> simp [T5, T4] <;> grind
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext k; simp [run, m4, m5, c, n1, n2, n3, n4, patA4 h, patA5 h, p1, p2, p3, ind]
      try (split_ifs <;> ring)
    · funext k; simp [run, m4, m5, n1, patA4 h, patA5 h, p1, ind]
      try (split_ifs <;> ring)
    · funext k; simp [run, c, ind]
    · funext k; simp [run, c', p4, ind]

end Point

theorem lift_sub {U L M : Type*} [DecidableEq L] [AddCommGroup M] [Module ℝ M] (as : List (U × U × ℝ))
    (F G : (U → L) → M) (l : U → L) : lift as F l - lift as G l = lift as (fun l => F l - G l) l := by
  have := lift_smul as (-1) G l
  rw [neg_one_smul] at this
  rw [sub_eq_add_neg, this, lift_add]
  simp only [neg_one_smul, sub_eq_add_neg]

theorem iso0_lift {U L : Type*} [DecidableEq L] (as : List (U × U × ℝ)) (F : (U → L) → Tab) (l : U → L) :
    iso0 (lift as F l) = lift as (fun l => iso0 (F l)) l := lift_map isoL as F l

theorem removal_id : removal_id_st := by
  intro s r a b th ha hb hth S' ui uj S e ka h0 hsi hsj hr
  intro T
  have th0 : th ≠ 0 := by positivity
  have hS' : S' ≠ 0 := by simp only [S']; positivity
  have hS'e : S' = 1 + a + b := rfl
  have hui : ui = a / S' / th := rfl
  have huj : uj = b / S' / th := rfl
  have he : e = a * b / S' := rfl
  have hka : ka = 1 - 1 / th := rfl
  have hp0 : 0 < 1 - ui - uj := by
    have h1 : ui + uj = (a + b) / (S' * th) := by rw [hui, huj]; field_simp
    have h2 : (a + b) / (S' * th) < 1 := by
      rw [div_lt_one (by positivity), hS'e]
      nlinarith [mul_pos (by positivity : (0:ℝ) < 1 + a + b) (sub_pos.2 hth)]
    linarith
  have hSi : S⁻¹ = 1 - ui - uj := by simp only [S, inv_inv]
  have hS0 : S ≠ 0 := by simp only [S]; exact inv_ne_zero hp0.ne'
  generalize hx : s 0 0 = x at *
  generalize hy : s 1 0 = y at *
  generalize hz : r 2 = z at *
  have hpx : S⁻¹ * x = ui := by rw [hsi]; field_simp
  have hpy : S⁻¹ * y = uj := by rw [hsj]; field_simp
  have hz' : z = e - S⁻¹ * x * y := by rw [hr]; field_simp
  have hpS : S⁻¹ * S = 1 := inv_mul_cancel₀ hS0
  have hSxy : S⁻¹ * (1 + x + y) = 1 := by linear_combination hSi + hpx + hpy
  have hw : S'⁻¹ = 1 - th * (ui + uj) := by rw [hui, huj, hS'e]; field_simp; ring
  have hwa : S'⁻¹ * a = th * ui := by rw [hui]; field_simp
  have hwb : S'⁻¹ * b = th * uj := by rw [huj]; field_simp
  have hwab : S'⁻¹ * (a * b) = e := by rw [he]; field_simp
  have heq : e = th * e * (ui + uj) + th ^ 2 * (ui * uj) := by
    rw [he, hui, huj, hS'e]; field_simp; ring
  have f2 : S⁻¹ * (z + (x * y + x * z + y * z)) = e := by
    linear_combination z * hSxy + hz'
  generalize hq : (th ^ 2)⁻¹ = q at *
  have hq1 : q * th = 1 - ka := by rw [← hq, hka]; field_simp; ring
  have hq2 : q * th ^ 2 = 1 := by rw [← hq]; field_simp
  have k1 : ka * ui + q * (S'⁻¹ * a) = ui := by rw [hwa]; linear_combination ui * hq1
  have k2 : ka * uj + q * (S'⁻¹ * b) = uj := by rw [hwb]; linear_combination uj * hq1
  have k3 : S⁻¹ - 1 = q * (S'⁻¹ - 1) - ka * ui - ka * uj := by
    rw [hSi, hw]; linear_combination (ui + uj) * hq1
  have hpz : S⁻¹ * z = S⁻¹ * e - ui * uj := by
    rw [hz']; linear_combination (-(S⁻¹ * y)) * hpx - ui * hpy
  have k4 : S⁻¹ * z - e = - q * e - ka * ui * e - ka * uj * e := by
    rw [hpz, hSi]; linear_combination (ui * uj) * hq2 + (e * (ui + uj)) * hq1 + q * heq
  have k5 : S⁻¹ * (x * y + x * z + y * z) = q * (S'⁻¹ * (a * b)) + ka * ui * e + ka * uj * e := by
    rw [hwab]; linear_combination f2 - k4
  have key : ∀ F G : (Fin 7 → Fin 7) → Tab, (∀ l, Iso l → F l = G l) →
      lift (bg s r) F id = lift (bg s r) G id :=
    fun F G h => lift_congr (bg s r) Iso (bg_iso s r) F G h id (fun u hu => hu)
  have eT : T = lift (bg s r) (fun l => S⁻¹ • run T0 [(0, 4, x), (0, 5, y), (4, 5, z)] l) id := by
    simp only [T]; rw [PT_bg s r h0, run_append, lift_smul, hx, hy, hz]
  have eP : S'⁻¹ • Gp s r a b = lift (bg s r) (fun l => S'⁻¹ • run T0 [(0, 4, a), (0, 5, b)] l) id := by
    rw [Gp_bg s r a b h0, run_append, lift_smul]
  have eI : Gi s r e = lift (bg s r) (run T4 [(4, 5, e)]) id := by rw [Gi_bg, run_append]
  have eJ : Gj s r e = lift (bg s r) (run T5 [(5, 4, e)]) id := by rw [Gj_bg, run_append]
  rw [eT, eP, eI, eJ]
  simp only [iso0_lift, lift_smul, lift_sub, lift_add]
  refine ⟨key _ _ fun l hl => ?_, key _ _ fun l hl => ?_, key _ _ fun l hl => ?_, key _ _ fun l hl => ?_⟩
  all_goals
    obtain ⟨A, B, B', C, R, iA, iB, iB', iR, iC, H⟩ := point hl x y z a b e
    rcases H with ⟨e1, e2, e3, e4⟩ | ⟨rfl, e1, e2, e3, e4⟩
    all_goals
      simp only [e1, e2, e3, e4, iso0_add, iso0_smul, iA, iB, iB', iR, iC]
      funext k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      generalize ind A k = α
      generalize ind B k = β
      try generalize ind B' k = γ
      try generalize ind C k = δ
      try generalize ind R k = ρ
  · linear_combination (-α) * hSxy - δ * f2
  · linear_combination (-α) * hSxy
  · linear_combination (-α) * hSxy - δ * f2
  · linear_combination (-α) * hSxy
  · linear_combination α * (hw + hwa + hwb) - α * hSxy + δ * hwab - δ * f2
  · linear_combination α * (hw + hwa + hwb) - α * hSxy
  · linear_combination α * k3 + β * hpx - β * k1 + γ * hpy - γ * k2 + δ * k4 + ρ * k5
      - (1 - q - ka * ui - ka * uj) * (α * hSxy + δ * f2)
  · linear_combination α * k3 + β * hpx - β * k1 + β * hpy - β * k2
      - (1 - q - ka * ui - ka * uj) * α * hSxy

attribute [local irreducible] KGW.PS.Ph PT

theorem admissible_smul {T : Tab} (h : Admissible T) {c : ℝ} (hc : 0 < c) : Admissible (c • T) := by
  obtain ⟨h0, h14, h1, h2, h3, h4, h5, h6⟩ := h
  have m : ∀ {x : ℝ}, 0 < x → 0 < c * x := fun hx => mul_pos hc hx
  refine ⟨fun i => mul_nonneg hc.le (h0 i), m h14, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := m h1; simp only [P01, Pi.smul_apply, smul_eq_mul] at *; linarith
  · have := m h2; simp only [P02, Pi.smul_apply, smul_eq_mul] at *; linarith
  · have := m h3; simp only [P03, Pi.smul_apply, smul_eq_mul] at *; linarith
  · have := m h4; simp only [P12, Pi.smul_apply, smul_eq_mul] at *; linarith
  · have := m h5; simp only [P13, Pi.smul_apply, smul_eq_mul] at *; linarith
  · have := m h6; simp only [P23, Pi.smul_apply, smul_eq_mul] at *; linarith

theorem Ph_smul' (c : ℝ) (T : Tab) : Ph (c • T) = c ^ 5 * Ph T := Ph_smul c T

theorem removal2 (h_id : removal_id_st) (h_fibre : fibre2_st) : removal2_st := by
  intro s r _ h0 hsi hsj hr hadm
  have hS : 0 < 1 + s 0 0 + s 1 0 := by positivity
  obtain ⟨x, hx⟩ : ∃ x, x = s 0 0 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = s 1 0 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = r 2 := ⟨_, rfl⟩
  rw [← hx] at hsi hS
  rw [← hy] at hsj hS
  rw [← hz] at hr
  set S := 1 + x + y with hSd
  set ui := x / S with hui
  set uj := y / S with huj
  set e := z + x * y / S with he
  have pui : 0 < ui := by positivity
  have puj : 0 < uj := by positivity
  have pe : 0 < e := by positivity
  have hsum : ui + uj = 1 - 1 / S := by rw [hui, huj]; field_simp; rw [hSd]; ring
  have hlt : ui + uj < 1 := by rw [hsum]; have : 0 < 1 / S := by positivity
                               linarith
  have hev : e - S * ui * uj = z := by rw [he, hui, huj]; field_simp; ring
  -- the equation for theta
  obtain ⟨th, ⟨t1, t2⟩, ht⟩ : ∃ th ∈ Set.Ioo (1:ℝ) (1 / (ui + uj)),
      th ^ 2 * (ui * uj) + th * e * (ui + uj) - e = 0 := by
    have hc : ContinuousOn (fun th : ℝ => th ^ 2 * (ui * uj) + th * e * (ui + uj) - e)
        (Set.Icc 1 (1 / (ui + uj))) := by fun_prop
    have h1 : (1:ℝ) ≤ 1 / (ui + uj) := by rw [le_div_iff₀ (by positivity)]; linarith
    refine intermediate_value_Ioo h1 hc ⟨?_, ?_⟩
    · have h2 : S * (1 - ui - uj) = 1 := by
        have : (1 - ui - uj) = 1 / S := by linarith
        rw [this]; field_simp
      have h3 : S * (1 ^ 2 * (ui * uj) + 1 * e * (ui + uj) - e) = - z := by
        linear_combination (-e) * h2 - hev
      by_contra hcon
      push Not at hcon
      have := mul_nonneg hS.le hcon
      linarith
    · have h4 : (1 / (ui + uj)) ^ 2 * (ui * uj) + 1 / (ui + uj) * e * (ui + uj) - e
          = (1 / (ui + uj)) ^ 2 * (ui * uj) := by field_simp; ring
      show 0 < _
      rw [h4]; positivity
  have pth : 0 < th := by linarith
  have hw : 0 < 1 - th * (ui + uj) := by
    rw [lt_div_iff₀ (by positivity)] at t2; linarith
  set w := 1 - th * (ui + uj) with hwd
  have hS' : 1 + th * ui / w + th * uj / w = 1 / w := by field_simp; rw [hwd]; ring
  have pa : 0 < th * ui / w := by positivity
  have pb : 0 < th * uj / w := by positivity
  have E1 : th * ui / w / (1 / w) / th = ui := by field_simp
  have E2 : th * uj / w / (1 / w) / th = uj := by field_simp
  have E3 : (1 - ui - uj)⁻¹ = S := by
    have : 1 - ui - uj = 1 / S := by linarith
    rw [this]; simp
  have E4 : th * ui / w * (th * uj / w) / (1 / w) = e := by
    field_simp; rw [hwd]; linear_combination ht
  have H := h_id s r (th * ui / w) (th * uj / w) th pa pb t1
  simp only [hS', E1, E2, E3, E4] at H
  obtain ⟨i1, i2, i3, i4⟩ := H h0 (by rw [hui, ← hx]; field_simp) (by rw [huj, ← hy]; field_simp)
    (by rw [← hz, ← hx, ← hy, he]; field_simp; ring)
  refine ⟨e, th * ui / w, th * uj / w, pe, pa, pb, fun a1 g1 a2 g2 a3 g3 hor => ?_⟩
  have hSi : 0 < S⁻¹ := inv_pos.2 hS
  have hwi : 0 < (1 / w)⁻¹ := by positivity
  have hk : 0 < 1 - 1 / th := by rw [sub_pos, div_lt_one pth]; exact t1
  have key := h_fibre 3 (S⁻¹ • PT s r)
    ![(1 / w)⁻¹ • Gp s r (th * ui / w) (th * uj / w), Gi s r e, Gj s r e]
    ![(th ^ 2)⁻¹, (1 - 1 / th) * ui, (1 - 1 / th) * uj] (admissible_smul hadm hSi)
    (by intro k; fin_cases k; exacts [admissible_smul a3 hwi, a1, a2])
    (by intro k; fin_cases k; exacts [g3.smul hwi, g1, g2])
    (by intro k; fin_cases k; exacts [i3, i1, i2])
    (by intro k; fin_cases k; exacts [(inv_pos.2 (pow_pos pth 2)).le, (mul_pos hk pui).le, (mul_pos hk puj).le])
    (by rw [i4, Fin.sum_univ_three]; rfl)
    (by
      rcases hor with h | h
      · exact ⟨1, mul_pos hk pui, h⟩
      · have h' : 0 < Ph ((1 / w)⁻¹ • Gp s r (th * ui / w) (th * uj / w)) := by
          rw [Ph_smul']; exact mul_pos (pow_pos hwi 5) h
        exact ⟨0, inv_pos.2 (pow_pos pth 2), h'⟩)
  refine ⟨(good_smul_iff hSi).1 key.1, ?_⟩
  have h5 := key.2
  rw [Ph_smul'] at h5
  exact pos_of_mul_pos_right h5 (by positivity)

end Three.CubeAux
