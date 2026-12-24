import Stars.Triangle.Moments
import ThreeVertices.Graphs.Run
import ThreeVertices.Cube.RunCalculus

/-!
# The table of the triangle is the sum over the forests of the triangle

The spokes of an inner vertex multiply the table by `Lam` (`triTable_spokes`). The three inner edges are deleted or contracted;
after a contraction the spokes of the two vertices are parallel and add up (`triTable_add`).
-/

open KGW Finset
open Three (run mergeL patl rep PT PTedges)
open Three.CubeAux (ind)
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Labels of four terminals with the partition `k`, and a fifth vertex alone. -/
def triTable_lab (k : Fin 15) : Fin 5 → Fin 5 :=
  ![(rep k 0).castSucc, (rep k 1).castSucc, (rep k 2).castSucc, (rep k 3).castSucc, 4]

/-- One inner vertex, for each of the 15 partitions of the terminals. -/
theorem triTable_point (p : Fin 4 → ℝ) (m : Fin 15) :
    run ![0, 1, 2, 3] [(0, 4, p 0), (1, 4, p 1), (2, 4, p 2), (3, 4, p 3)] (triTable_lab m) = tmul (ind m) (Lam p) := by
  rw [Three.tmul_eq]
  fin_cases m <;> simp (decide := true) only [run, ite_true, ite_false] <;> funext k <;> fin_cases k <;>
    simp (decide := true) only [ind, Lam, tot, ite_true, ite_false, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-! ## One inner vertex -/

/-- The product with a fixed table on the right, as a linear map. -/
noncomputable def triTable_mulL (S : Three.Tab) : Three.Tab →ₗ[ℝ] Three.Tab where
  toFun T := tmul T S
  map_add' T T' := by
    rw [Three.tmul_eq, Three.tmul_eq, Three.tmul_eq]
    funext k; fin_cases k <;> simp only [Pi.add_apply, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
  map_smul' c T := by
    rw [Three.tmul_eq, Three.tmul_eq]
    funext k; fin_cases k <;>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

section Gen
variable {U L : Type*} [DecidableEq L]

/-- The four edges from `v` to the terminals. -/
def triTable_sp (t : Fin 4 → U) (v : U) (p : Fin 4 → ℝ) : List (U × U × ℝ) :=
  [(t 0, v, p 0), (t 1, v, p 1), (t 2, v, p 2), (t 3, v, p 3)]

theorem triTable_one (t : Fin 4 → U) (v : U) (p : Fin 4 → ℝ) (l : U → L) (h : ∀ a, l (t a) ≠ l v) :
    run t (triTable_sp t v p) l = tmul (run t [] l) (Lam p) := by
  rw [Three.CubeAux.run_nil, ← triTable_point p (patl t l)]
  let φ : Fin 5 → U := ![t 0, t 1, t 2, t 3, v]
  have ht : t = φ ∘ ![0, 1, 2, 3] := by funext a; fin_cases a <;> rfl
  have e : triTable_sp t v p =
      ([(0, 4, p 0), (1, 4, p 1), (2, 4, p 2), (3, 4, p 3)] : List (Fin 5 × Fin 5 × ℝ)).map fun e => (φ e.1, φ e.2.1, e.2.2) := rfl
  conv_lhs => rw [e, ht]
  rw [Three.CubeAux.run_map]
  apply Three.CubeAux.run_ker
  have h1 : ∀ i j : Fin 4, l (t i) = l (t j) ↔ (rep (patl t l) i).castSucc = (rep (patl t l) j).castSucc := fun i j =>
    (Three.SmallGraphAux.rep_patl t l i j).trans (Fin.castSucc_injective 4).eq_iff.symm
  have h2 : ∀ i : Fin 4, l (t i) = l v ↔ (rep (patl t l) i).castSucc = (4 : Fin 5) := fun i =>
    iff_of_false (h i) (Fin.castSucc_lt_last _).ne
  have h3 : ∀ i : Fin 4, l v = l (t i) ↔ (4 : Fin 5) = (rep (patl t l) i).castSucc := fun i =>
    iff_of_false (h i).symm (Fin.castSucc_lt_last _).ne'
  intro u w
  fin_cases u <;> fin_cases w <;> first | exact h1 _ _ | exact h2 _ | exact h3 _ | exact iff_of_true rfl rfl

/-- The spokes of an inner vertex `v` that has no other edges multiply the table by `Lam`. -/
theorem triTable_spokes (t : Fin 4 → U) (v : U) (p : Fin 4 → ℝ) (es : List (U × U × ℝ)) (h : ∀ e ∈ es, e.1 ≠ v ∧ e.2.1 ≠ v)
    (ht : ∀ a, t a ≠ v) (l : U → L) (hl : ∀ u, u ≠ v → l u ≠ l v) :
    run t (es ++ triTable_sp t v p) l = tmul (run t es l) (Lam p) := by
  rw [Three.CubeAux.run_append]
  conv_rhs => rw [← List.append_nil es, Three.CubeAux.run_append]
  change _ = triTable_mulL (Lam p) _
  rw [Three.CubeAux.lift_map]
  refine Three.CubeAux.lift_congr es (fun l => ∀ u, u ≠ v → l u ≠ l v) ?_ _ _ (fun l hl => ?_) l hl
  · intro e he l hl u hu
    have h1 := hl _ (h e he).1
    have h2 := hl _ (h e he).2
    have h3 := hl u hu
    rw [Ne, Three.CubeAux.mergeL_eq]
    rintro (h4 | ⟨_, h4 | h4⟩)
    · exact h3 h4
    · exact h1 h4.symm
    · exact h2 h4.symm
  · exact triTable_one t v p l fun a => hl _ (ht a)

/-- Two vertices that have become one: the spokes add up. -/
theorem triTable_add (t : Fin 4 → U) (v : U) (p q : Fin 4 → ℝ) (es : List (U × U × ℝ)) (l : U → L) :
    run t (triTable_sp t v p ++ (triTable_sp t v q ++ es)) l = run t (triTable_sp t v (p + q) ++ es) l := by
  have par : ∀ (x y : U) (c c' : ℝ) (as bs : List (U × U × ℝ)), (∀ l : U → L, run t as l = run t bs l) →
      ∀ l : U → L, run t ((x, y, c) :: (x, y, c') :: as) l = run t ((x, y, c + c') :: bs) l := by
    intro x y c c' as bs h l
    rw [Three.CubeAux.run_par t c c' as l rfl rfl]
    funext k; simp only [run, h]
  have hp : (triTable_sp t v p ++ (triTable_sp t v q ++ es)).Perm ((t 0, v, p 0) :: (t 0, v, q 0) :: (t 1, v, p 1) :: (t 1, v, q 1) ::
      (t 2, v, p 2) :: (t 2, v, q 2) :: (t 3, v, p 3) :: (t 3, v, q 3) :: es) := by
    simp only [triTable_sp, List.cons_append, List.nil_append]
    refine List.Perm.cons _ (((List.perm_middle (l₁ := [_, _, _])).trans (List.Perm.cons _ (List.Perm.cons _ ?_))))
    refine (List.perm_middle (l₁ := [_, _])).trans (List.Perm.cons _ (List.Perm.cons _ ?_))
    exact (List.perm_middle (l₁ := [_])).trans (List.Perm.refl _)
  rw [Three.CubeAux.run_perm t hp]
  exact par _ _ _ _ _ _ (par _ _ _ _ _ _ (par _ _ _ _ _ _ (par _ _ _ _ _ _ fun _ => rfl))) l

end Gen

/-! ## The triangle -/

def triTable_t : Fin 4 → Fin 7 := ![0, 1, 2, 3]

theorem triTable_unit (p : Fin 4 → ℝ) (l : Fin 7 → Fin 7) (h : patl triTable_t l = 14) : tmul (run triTable_t [] l) (Lam p) = Lam p := by
  rw [Three.CubeAux.run_nil, h, Three.tmul_eq]
  funext k
  fin_cases k <;> simp (decide := true) only [ind, Lam, ite_true, ite_false, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-- One inner vertex. -/
theorem triTable_v1 (p : Fin 4 → ℝ) (v : Fin 7) (hv : 4 ≤ v) : run triTable_t (triTable_sp triTable_t v p) (id : Fin 7 → Fin 7) = Lam p := by
  have ht : ∀ v : Fin 7, 4 ≤ v → ∀ a, triTable_t a ≠ v := by decide
  rw [triTable_one triTable_t v p id fun a => ht v hv a]
  exact triTable_unit p id (by decide)

/-- Two inner vertices, no edge between them. -/
theorem triTable_v2 (p q : Fin 4 → ℝ) (v w : Fin 7) (hv : 4 ≤ v) (hw : 4 ≤ w) (h : v ≠ w) :
    run triTable_t (triTable_sp triTable_t v p ++ triTable_sp triTable_t w q) (id : Fin 7 → Fin 7) = tmul (Lam p) (Lam q) := by
  have ht : ∀ v : Fin 7, 4 ≤ v → ∀ a, triTable_t a ≠ v := by decide
  rw [triTable_spokes triTable_t w q _ ?_ (ht w hw) id fun u hu => hu, triTable_v1 p v hv]
  simp only [triTable_sp, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨ht w hw _, h⟩, ⟨ht w hw _, h⟩, ⟨ht w hw _, h⟩, ⟨ht w hw _, h⟩⟩

/-- Three inner vertices, no edges between them. -/
theorem triTable_v3 (p q r : Fin 4 → ℝ) : run triTable_t (triTable_sp triTable_t 4 p ++ triTable_sp triTable_t 5 q ++ triTable_sp triTable_t 6 r) (id : Fin 7 → Fin 7) =
    tmul (tmul (Lam p) (Lam q)) (Lam r) := by
  rw [triTable_spokes triTable_t 6 r _ ?_ (by decide) id fun u hu => hu, triTable_v2 p q 4 5 (by decide) (by decide) (by decide)]
  simp only [triTable_sp, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  decide

/-- The twelve spokes in the order of `PTedges`. -/
def triTable_W (s : Fin 3 → Fin 4 → ℝ) : List (Fin 7 × Fin 7 × ℝ) :=
  [(3, 4, s 0 3), (3, 5, s 1 3), (3, 6, s 2 3), (2, 4, s 0 2), (2, 5, s 1 2), (2, 6, s 2 2), (1, 4, s 0 1), (1, 5, s 1 1),
   (1, 6, s 2 1), (0, 4, s 0 0), (0, 5, s 1 0), (0, 6, s 2 0)]

def triTable_ix (i : Fin 3) : List (Fin 3 × Fin 4) := [(i, 0), (i, 1), (i, 2), (i, 3)]

theorem triTable_ixperm : ∀ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k →
    ([(0, 3), (1, 3), (2, 3), (0, 2), (1, 2), (2, 2), (0, 1), (1, 1), (2, 1), (0, 0), (1, 0), (2, 0)] : List (Fin 3 × Fin 4)).Perm
      (triTable_ix i ++ (triTable_ix j ++ triTable_ix k)) := by decide +kernel

/-- The spokes grouped by the inner vertex, in any order `i, j, k` of the three. -/
theorem triTable_perm (s : Fin 3 → Fin 4 → ℝ) (i j k : Fin 3) (h : i ≠ j ∧ i ≠ k ∧ j ≠ k) :
    (triTable_W s).Perm (triTable_sp triTable_t (Fin.natAdd 4 i) (s i) ++ (triTable_sp triTable_t (Fin.natAdd 4 j) (s j) ++ triTable_sp triTable_t (Fin.natAdd 4 k) (s k))) := by
  let f : Fin 3 × Fin 4 → Fin 7 × Fin 7 × ℝ := fun x => (triTable_t x.2, Fin.natAdd 4 x.1, s x.1 x.2)
  have e1 : triTable_W s = ([(0, 3), (1, 3), (2, 3), (0, 2), (1, 2), (2, 2), (0, 1), (1, 1), (2, 1), (0, 0), (1, 0), (2, 0)] :
      List (Fin 3 × Fin 4)).map f := rfl
  have e2 : (triTable_sp triTable_t (Fin.natAdd 4 i) (s i) ++ (triTable_sp triTable_t (Fin.natAdd 4 j) (s j) ++ triTable_sp triTable_t (Fin.natAdd 4 k) (s k))) =
      (triTable_ix i ++ (triTable_ix j ++ triTable_ix k)).map f := rfl
  rw [e1, e2]
  refine List.Perm.map f ?_
  exact triTable_ixperm i j k h

/-- Relabelling: contracted vertices get the same name. -/
theorem triTable_rel (es : List (Fin 7 × Fin 7 × ℝ)) (l φ : Fin 7 → Fin 7) (h : l = φ) (ht : φ ∘ triTable_t = triTable_t) :
    run triTable_t es l = run triTable_t (es.map fun e => (φ e.1, φ e.2.1, e.2.2)) (id : Fin 7 → Fin 7) := by
  conv_rhs => rw [← ht]
  rw [Three.CubeAux.run_map, h]; rfl

theorem triTable_m0 (s : Fin 3 → Fin 4 → ℝ) : run triTable_t (triTable_W s) (id : Fin 7 → Fin 7) = tmul (tmul (Lam (s 0)) (Lam (s 1))) (Lam (s 2)) := by
  rw [Three.CubeAux.run_perm _ (triTable_perm s 0 1 2 (by decide)), ← List.append_assoc]
  exact triTable_v3 _ _ _

/-- Two of the inner vertices, `4 + i` and `4 + j`, are one. -/
theorem triTable_m2 (s : Fin 3 → Fin 4 → ℝ) (l : Fin 7 → Fin 7) (i j k : Fin 3) (h : i ≠ j ∧ i ≠ k ∧ j ≠ k)
    (hl : l = fun x => if x = Fin.natAdd 4 j then Fin.natAdd 4 i else x) :
    run triTable_t (triTable_W s) l = tmul (Lam (s i + s j)) (Lam (s k)) := by
  have h0 : ∀ (j : Fin 3) a, triTable_t a ≠ Fin.natAdd 4 j := by decide
  rw [Three.CubeAux.run_perm _ (triTable_perm s i j k h), triTable_rel _ l _ hl (funext fun a => ite_eq_right (h0 j a))]
  have e : (triTable_sp triTable_t (Fin.natAdd 4 i) (s i) ++ (triTable_sp triTable_t (Fin.natAdd 4 j) (s j) ++ triTable_sp triTable_t (Fin.natAdd 4 k) (s k))).map
      (fun e => ((fun x : Fin 7 => if x = Fin.natAdd 4 j then Fin.natAdd 4 i else x) e.1,
        (fun x : Fin 7 => if x = Fin.natAdd 4 j then Fin.natAdd 4 i else x) e.2.1, e.2.2)) =
      triTable_sp triTable_t (Fin.natAdd 4 i) (s i) ++ (triTable_sp triTable_t (Fin.natAdd 4 i) (s j) ++ triTable_sp triTable_t (Fin.natAdd 4 k) (s k)) := by
    have h2 : (Fin.natAdd 4 i : Fin 7) ≠ Fin.natAdd 4 j := fun e => h.1 ((Fin.natAdd_injective _ _) e)
    have h3 : (Fin.natAdd 4 k : Fin 7) ≠ Fin.natAdd 4 j := fun e => h.2.2 ((Fin.natAdd_injective _ _) e).symm
    simp only [triTable_sp, List.cons_append, List.nil_append, List.map_cons, List.map_nil, h0, h2, h3, ite_true, ite_false]
  rw [e, triTable_add]
  have h4 : ∀ i : Fin 3, (4 : Fin 7) ≤ Fin.natAdd 4 i := by decide
  exact triTable_v2 _ _ _ _ (h4 i) (h4 k) fun e => h.2.1 ((Fin.natAdd_injective _ _) e)

/-- All three are one. -/
theorem triTable_m3 (s : Fin 3 → Fin 4 → ℝ) (l : Fin 7 → Fin 7) (v : Fin 7) (hv : 4 ≤ v)
    (hl : l = fun x => if 4 ≤ x then v else x) : run triTable_t (triTable_W s) l = Lam (s 0 + s 1 + s 2) := by
  rw [Three.CubeAux.run_perm _ (triTable_perm s 0 1 2 (by decide)), triTable_rel _ l _ hl (by funext a; fin_cases a <;> rfl)]
  have e : (triTable_sp triTable_t (Fin.natAdd 4 (0 : Fin 3)) (s 0) ++ (triTable_sp triTable_t (Fin.natAdd 4 (1 : Fin 3)) (s 1) ++
      triTable_sp triTable_t (Fin.natAdd 4 (2 : Fin 3)) (s 2))).map
      (fun e => ((fun x : Fin 7 => if 4 ≤ x then v else x) e.1, (fun x : Fin 7 => if 4 ≤ x then v else x) e.2.1, e.2.2)) =
      triTable_sp triTable_t v (s 0) ++ (triTable_sp triTable_t v (s 1) ++ (triTable_sp triTable_t v (s 2) ++ [])) := rfl
  rw [e, triTable_add, triTable_add, List.append_nil]
  exact triTable_v1 _ v hv

theorem tri_table_pf : tri_table_st := by
  intro s r
  refine ⟨?_, triMoment_t14 s r⟩
  have e : PTedges s r = (4, 5, r 2) :: (4, 6, r 1) :: (5, 6, r 0) :: triTable_W s := rfl
  have h0 := triTable_m0 s
  have h56 := triTable_m2 s (mergeL id 5 6) 1 2 0 (by decide) (by decide)
  have h46 := triTable_m2 s (mergeL id 4 6) 0 2 1 (by decide) (by decide)
  have h45 := triTable_m2 s (mergeL id 4 5) 0 1 2 (by decide) (by decide)
  have a1 := triTable_m3 s (mergeL (mergeL id 4 6) 5 6) 5 (by decide) (by decide)
  have a2 := triTable_m3 s (mergeL (mergeL id 4 5) 5 6) 4 (by decide) (by decide)
  have a3 := triTable_m3 s (mergeL (mergeL id 4 5) 4 6) 4 (by decide) (by decide)
  change run triTable_t (PTedges s r) (id : Fin 7 → Fin 7) = _
  funext k
  rw [e]
  simp (decide := true) only [run, ite_true, ite_false, h0, h56, h46, h45, a1, a2, a3, triT, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Stars
