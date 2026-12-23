import CoverFour.Statements

/-!
# Edges inside the cover and masses on the cover, as limits of outside vertices

An edge `ij` of weight `q` is the limit `ε → 0` of `ε` times the outside vertex with weights `ε⁻¹` at `i` and `q` at `j`:
that operator is `edg i j q + ε (1 + q)` (`eps_att`). Both sides of `Fd` are homogeneous, so the factor `ε` is harmless.
-/

open ForestCorrelations Finset
open scoped Classical

namespace CoverFour
namespace EdgeLimit

/-! ## One outside vertex with two weights -/

lemma joinS_empty (l : Lb) : joinS l ∅ = l := by
  funext z; simp [joinS]

lemma joinS_single (l : Lb) (i : Fin 5) : joinS l {i} = l := by
  funext z
  by_cases h : l i = l z
  · have h4 : l z ≤ 4 := Fin.le_last _
    simp [joinS, h, h4]
  · simp [joinS, h]

lemma att_mul (x : Fin 5 → ℝ) (c : ℝ) (F : Lb → ℝ) (l : Lb) :
    att x (fun l => c * F l) l = c * att x F l := by
  unfold att
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs
  · ring
  · simp

/-- The outside vertex that stands for the edge `e`. -/
noncomputable def vv (M : ℝ) (e : Fin 5 × Fin 5 × ℝ) : Fin 5 → ℝ := Pi.single e.1 M + Pi.single e.2.1 e.2.2

lemma att_supp (x : Fin 5 → ℝ) (T : Finset (Fin 5)) (h : ∀ i, i ∉ T → x i = 0) (F : Lb → ℝ) (l : Lb) :
    att x F l = ∑ S ∈ T.powerset, if Trv l S then (∏ i ∈ S, x i) * F (joinS l S) else 0 := by
  unfold att
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
  rw [Finset.mem_powerset, Finset.not_subset] at hS
  obtain ⟨i, hi, hT⟩ := hS
  rw [Finset.prod_eq_zero hi (h i hT)]
  simp

lemma trv_empty (l : Lb) : Trv l ∅ := by simp [Trv]
lemma trv_single (l : Lb) (i : Fin 5) : Trv l {i} := by simp [Trv]
lemma trv_pair (l : Lb) {i j : Fin 5} (h : i ≠ j) : Trv l {i, j} ↔ l i ≠ l j := by
  constructor
  · intro H e
    exact h (H i (by simp) j (by simp) e)
  · intro H a ha b hb e
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact absurd e H
    · exact absurd e.symm H
    · rfl

lemma att_vv (M : ℝ) (e : Fin 5 × Fin 5 × ℝ) (F : Lb → ℝ) (l : Lb) :
    att (vv M e) F l = (1 + M + e.2.2) * F l
      + if l e.1 = l e.2.1 then 0 else M * e.2.2 * F (joinS l {e.1, e.2.1}) := by
  obtain ⟨i, j, q⟩ := e
  by_cases hij : i = j
  · subst hij
    rw [att_supp _ {i} (by intro k hk; simp only [Finset.mem_singleton] at hk; simp [vv, hk])]
    rw [← insert_empty_eq i, Finset.sum_powerset_insert (Finset.notMem_empty _)]
    simp only [Finset.powerset_empty, Finset.sum_singleton, insert_empty_eq, trv_empty, trv_single,
      joinS_empty, joinS_single, ite_true, Finset.prod_empty, Finset.prod_singleton]
    simp [vv]
    ring
  · rw [att_supp _ {i, j} (by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [vv, hk.1, hk.2])]
    have hi : i ∉ ({j} : Finset (Fin 5)) := by simpa using hij
    rw [Finset.sum_powerset_insert hi, ← insert_empty_eq j,
      Finset.sum_powerset_insert (Finset.notMem_empty _), Finset.sum_powerset_insert (Finset.notMem_empty _)]
    simp only [Finset.powerset_empty, Finset.sum_singleton, insert_empty_eq, trv_empty, trv_single,
      joinS_empty, joinS_single, ite_true, Finset.prod_empty, Finset.prod_singleton, trv_pair l hij,
      Finset.prod_pair hij]
    have h1 : vv M (i, j, q) i = M := by simp [vv, hij]
    have h2 : vv M (i, j, q) j = q := by simp [vv, Ne.symm hij]
    rw [h1, h2]
    by_cases h : l i = l j
    · simp [h]; ring
    · simp [h]; ring

/-! ## The operator with the parameter `ε` -/

/-- The edge operator plus the error of size `ε`. -/
noncomputable def op (ε : ℝ) (e : Fin 5 × Fin 5 × ℝ) (F : Lb → ℝ) (l : Lb) : ℝ :=
  edg e.1 e.2.1 e.2.2 F l + ε * ((1 + e.2.2) * F l)

lemma eps_att {ε : ℝ} (hε : ε ≠ 0) (e : Fin 5 × Fin 5 × ℝ) (F : Lb → ℝ) (l : Lb) :
    op ε e F l = ε * att (vv ε⁻¹ e) F l := by
  rw [att_vv, op, edg]
  split_ifs
  · field_simp; ring
  · field_simp; ring

lemma op_mul (ε c : ℝ) (e : Fin 5 × Fin 5 × ℝ) (F : Lb → ℝ) (l : Lb) :
    op ε e (fun l => c * F l) l = c * op ε e F l := by
  unfold op edg
  split_ifs <;> ring

lemma op_zero (e : Fin 5 × Fin 5 × ℝ) (F : Lb → ℝ) : op 0 e F = edg e.1 e.2.1 e.2.2 F := by
  funext l; simp [op]

lemma cont_foldr (es : List (Fin 5 × Fin 5 × ℝ)) (F : Lb → ℝ) :
    ∀ l, Continuous fun ε : ℝ => es.foldr (op ε) F l := by
  induction es with
  | nil => intro l; simpa using continuous_const
  | cons e es ih =>
    intro l
    simp only [List.foldr_cons, op, edg]
    have h1 := ih l
    have h2 := ih (joinS l {e.1, e.2.1})
    split_ifs
    · exact (h1.add continuous_const).add (continuous_id.mul (continuous_const.mul h1))
    · exact (h1.add (continuous_const.mul h2)).add (continuous_id.mul (continuous_const.mul h1))

lemma foldr_scale {ε : ℝ} (hε : ε ≠ 0) (es : List (Fin 5 × Fin 5 × ℝ)) (F : Lb → ℝ) :
    es.foldr (op ε) F = fun l => ε ^ es.length * (es.map (vv ε⁻¹)).foldr att F l := by
  induction es with
  | nil => funext l; simp
  | cons e es ih =>
    funext l
    rw [List.foldr_cons, ih, op_mul, eps_att hε, List.map_cons, List.foldr_cons, List.length_cons, pow_succ]
    ring

lemma foldr_zero (es : List (Fin 5 × Fin 5 × ℝ)) (F : Lb → ℝ) :
    es.foldr (op 0) F = es.foldr (fun e => edg e.1 e.2.1 e.2.2) F := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [List.foldr_cons, ih, op_zero, List.foldr_cons]

/-! ## The inequality for lists, and homogeneity -/

lemma rest_eq {N : ℕ} (x : Fin N → Fin 4 → ℝ) (m : Fin N → ℝ) :
    rest x ∅ m = List.ofFn fun u => (Fin.snoc (x u) (m u) : Fin 5 → ℝ) := by
  simp [rest, List.ofFn_eq_map]

lemma nog_snoc (a : Fin 4 → ℝ) (b : ℝ) : nog (Fin.snoc a b : Fin 5 → ℝ) = (Fin.snoc a 0 : Fin 5 → ℝ) := by
  unfold nog
  exact Fin.update_snoc_last (α := fun _ => ℝ) (x := b) (p := a) (z := 0)

lemma snoc_self (v : Fin 5 → ℝ) : (Fin.snoc (fun i : Fin 4 => v i.castSucc) (v 4) : Fin 5 → ℝ) = v :=
  Fin.snoc_init_self (α := fun _ => ℝ) v

lemma star_list (h : StarMassIneq) (L : List (Fin 5 → ℝ)) (y : Fin 3 → ℝ)
    (hL : ∀ v ∈ L, ∀ i : Fin 4, 0 ≤ v i.castSucc) (hy : ∀ i, 0 ≤ y i) :
    Fd (fun k => val (L.map nog) (cl y k)) (fun k => val L (cl y k)) := by
  have H := h L.length (fun u i => L.get u i.castSucc) y (fun u => L.get u 4)
    (fun u i => hL _ (List.get_mem L u) i) hy
  have e1 : rest (fun u i => L.get u i.castSucc) ∅ (fun u => L.get u 4) = L := by
    rw [rest_eq]
    simp only [snoc_self]
    exact List.ofFn_get L
  have e2 : rest (fun u i => L.get u i.castSucc) ∅ (0 : Fin L.length → ℝ) = L.map nog := by
    rw [rest_eq]
    conv_rhs => rw [← e1, rest_eq, List.map_ofFn]
    congr 1
    funext u
    simp only [Function.comp, nog_snoc, Pi.zero_apply]
  have p1 : PS (fun u i => L.get u i.castSucc) y (fun u => L.get u 4) = fun k => val L (cl y k) := by
    funext k; rw [PS, e1]
  have p2 : PS (fun u i => L.get u i.castSucc) y 0 = fun k => val (L.map nog) (cl y k) := by
    funext k; rw [PS, e2]
  rwa [p1, p2] at H

lemma Fd_scale {p₀ p : Fin 5 → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : Fd p₀ p) :
    Fd (fun k => c * p₀ k) (fun k => c * p k) := by
  unfold Fd at *
  have e1 : Zf (fun k => c * p₀ k) * (c * p 1) ^ 2 = c ^ 3 * (Zf p₀ * p 1 ^ 2) := by unfold Zf; ring
  have e2 : c * p₀ 1 * Rf (fun k => c * p k) = c ^ 3 * (p₀ 1 * Rf p) := by unfold Rf; ring
  show Zf (fun k => c * p₀ k) * (c * p 1) ^ 2 ≤ c * p₀ 1 * Rf (fun k => c * p k)
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg hc 3)

/-! ## The edge list -/

lemma castSucc_ne_four (i : Fin 4) : (4 : Fin 5) ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'

lemma nog_vv (M : ℝ) {i j : Fin 5} (q : ℝ) (hi : i ≠ 4) : nog (vv M (i, j, q)) = vv M (i, j, if j = 4 then 0 else q) := by
  funext z
  unfold nog vv
  by_cases hz : z = 4
  · subst hz
    by_cases hj : j = 4
    · subst hj; simp [Ne.symm hi]
    · simp [Ne.symm hi, hj, Ne.symm hj]
  · by_cases hj : j = 4
    · subst hj; simp [hz]
    · simp [hz, hj]

lemma nog_inner (M : ℝ) (es : List (Fin 4 × Fin 4 × ℝ)) (ν : Fin 3 → ℝ) :
    ((inner es ν).map (vv M)).map nog = (inner es 0).map (vv M) := by
  unfold inner
  rw [List.map_append, List.map_append, List.map_append]
  congr 1
  · rw [List.map_map, List.map_map, List.map_map]
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp]
    rw [nog_vv _ _ (castSucc_ne_four _).symm, ite_eq_right (castSucc_ne_four _).symm]
  · simp only [List.map_cons, List.map_nil]
    rw [nog_vv _ _ (by decide), nog_vv _ _ (by decide), nog_vv _ _ (by decide)]
    simp

lemma vv_nonneg {M : ℝ} (hM : 0 ≤ M) (es : List (Fin 4 × Fin 4 × ℝ)) (ν : Fin 3 → ℝ) (hes : ∀ e ∈ es, 0 ≤ e.2.2) :
    ∀ v ∈ (inner es ν).map (vv M), ∀ i : Fin 4, 0 ≤ v i.castSucc := by
  have hs : ∀ (a b : Fin 5) (q : ℝ), 0 ≤ q → 0 ≤ (Pi.single a q : Fin 5 → ℝ) b := by
    intro a b q hq
    rw [Pi.single_apply]
    split_ifs
    · exact hq
    · exact le_rfl
  have h4 : ∀ (i : Fin 4) (q : ℝ), (Pi.single 4 q : Fin 5 → ℝ) i.castSucc = 0 := by
    intro i q
    rw [Pi.single_apply]
    exact ite_eq_right (castSucc_ne_four i).symm
  intro v hv i
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
  unfold inner at he
  rcases List.mem_append.1 he with he | he
  · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact add_nonneg (hs _ _ _ hM) (hs _ _ _ (hes e' he'))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;>
      exact add_nonneg (hs _ _ _ hM) (h4 i _).ge

/-! ## The limit -/

/-- The partition sums with the parameter `ε`. -/
noncomputable def pe (ε : ℝ) (ed : List (Fin 5 × Fin 5 × ℝ)) (X : List (Fin 5 → ℝ)) (y : Fin 3 → ℝ) (k : Fin 5) : ℝ :=
  ed.foldr (op ε) (X.foldr att (cl y k)) id

lemma pe_zero (ed : List (Fin 5 × Fin 5 × ℝ)) (X : List (Fin 5 → ℝ)) (y : Fin 3 → ℝ) (k : Fin 5) :
    pe 0 ed X y k = valE ed X (cl y k) := by
  unfold pe valE; rw [foldr_zero]

lemma pe_scale {ε : ℝ} (hε : ε ≠ 0) (ed : List (Fin 5 × Fin 5 × ℝ)) (X : List (Fin 5 → ℝ)) (y : Fin 3 → ℝ) (k : Fin 5) :
    pe ε ed X y k = ε ^ ed.length * val (ed.map (vv ε⁻¹) ++ X) (cl y k) := by
  unfold pe val; rw [foldr_scale hε, List.foldr_append]

lemma pe_cont (ed : List (Fin 5 × Fin 5 × ℝ)) (X : List (Fin 5 → ℝ)) (y : Fin 3 → ℝ) (k : Fin 5) :
    Continuous fun ε => pe ε ed X y k := cont_foldr ed _ _

lemma pe_Fd (h : StarMassIneq) {ε : ℝ} (hε : 0 < ε) (es : List (Fin 4 × Fin 4 × ℝ)) (ν : Fin 3 → ℝ)
    (hes : ∀ e ∈ es, 0 ≤ e.2.2) {N : ℕ} (x : Fin N → Fin 4 → ℝ) (m : Fin N → ℝ) (y : Fin 3 → ℝ)
    (hx : ∀ u i, 0 ≤ x u i) (hy : ∀ i, 0 ≤ y i) :
    Fd (pe ε (inner es 0) (rest x ∅ 0) y) (pe ε (inner es ν) (rest x ∅ m) y) := by
  have H := star_list h ((inner es ν).map (vv ε⁻¹) ++ rest x ∅ m) y (by
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact vv_nonneg (inv_nonneg.2 hε.le) es ν hes v hv
    · rw [rest_eq, List.mem_ofFn] at hv
      obtain ⟨u, rfl⟩ := hv
      intro i
      rw [Fin.snoc_castSucc (α := fun _ => ℝ)]
      exact hx u i) hy
  have e0 : (rest x ∅ m).map nog = rest x ∅ 0 := by
    rw [rest_eq, rest_eq, List.map_ofFn]
    congr 1
    funext u
    simp only [Function.comp, nog_snoc, Pi.zero_apply]
  rw [List.map_append, nog_inner, e0] at H
  have H' := Fd_scale (pow_nonneg hε.le (inner es ν).length) H
  have hl : (inner es ν).length = (inner es 0).length := by simp [inner]
  have p1 : pe ε (inner es ν) (rest x ∅ m) y = fun k => ε ^ (inner es ν).length *
      val ((inner es ν).map (vv ε⁻¹) ++ rest x ∅ m) (cl y k) := funext fun k => pe_scale hε.ne' _ _ _ _
  have p0 : pe ε (inner es 0) (rest x ∅ 0) y = fun k => ε ^ (inner es ν).length *
      val ((inner es 0).map (vv ε⁻¹) ++ rest x ∅ 0) (cl y k) := by
    rw [hl]; exact funext fun k => pe_scale hε.ne' _ _ _ _
  rw [p0, p1]
  exact H'

/-- `Fd` is a closed condition. -/
lemma Fd_limit {p₀ p : ℝ → Fin 5 → ℝ} (h₀ : ∀ k, Continuous fun ε => p₀ ε k) (h : ∀ k, Continuous fun ε => p ε k)
    (H : ∀ ε, 0 < ε → Fd (p₀ ε) (p ε)) : Fd (p₀ 0) (p 0) := by
  have c1 : Continuous fun ε => Zf (p₀ ε) * p ε 1 ^ 2 := by
    unfold Zf
    exact ((((h₀ 0).add (h₀ 1)).add (h₀ 2)).add (h₀ 3)).add (h₀ 4) |>.mul ((h 1).pow 2)
  have c2 : Continuous fun ε => p₀ ε 1 * Rf (p ε) := by
    unfold Rf
    exact (h₀ 1).mul ((((h 1).mul ((((h 0).add (h 1)).add (h 2)).add (h 3))).add ((h 2).mul (h 3))).sub
      ((h 0).mul (h 4)))
  refine le_of_tendsto_of_tendsto ((c1.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((c2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact H ε hε

end EdgeLimit

theorem limit_pf : limit_st := by
  intro h es N x y ν m hes hx hy
  have H := EdgeLimit.Fd_limit (fun k => EdgeLimit.pe_cont (inner es 0) (rest x ∅ 0) y k)
    (fun k => EdgeLimit.pe_cont (inner es ν) (rest x ∅ m) y k)
    (fun ε hε => EdgeLimit.pe_Fd h hε es ν hes x m y hx hy)
  have p1 : EdgeLimit.pe 0 (inner es ν) (rest x ∅ m) y = PE es x y ν m := funext fun k => EdgeLimit.pe_zero _ _ _ _
  have p0 : EdgeLimit.pe 0 (inner es 0) (rest x ∅ 0) y = PE es x y 0 0 := funext fun k => EdgeLimit.pe_zero _ _ _ _
  rwa [p0, p1] at H

end CoverFour
