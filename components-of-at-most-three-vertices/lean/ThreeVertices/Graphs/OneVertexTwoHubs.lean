import ThreeVertices.CubeStatements
import ThreeVertices.Graphs.SmallGraphs

/-!
# Connected graphs, one inner vertex, two hubs

Positivity of the pair marginals of `PT`, and the graphs of `link_one_st` and `link_hubs_st`.
-/

open KGW KGW.PS Finset

namespace Three
namespace SmallGraphAux
set_option maxRecDepth 20000

theorem P_Jn (T : Tab) : P01 T = Jn 0 1 T ∧ P02 T = Jn 0 2 T ∧ P03 T = Jn 0 3 T ∧ P12 T = Jn 1 2 T ∧ P13 T = Jn 1 3 T ∧
      P23 T = Jn 2 3 T := by
    unfold Jn
    simp only [← Finset.sum_filter]
    rw [show (univ.filter fun k => rep k 0 = rep k 1) = {0, 1, 2, 3, 4} by decide +kernel,
      show (univ.filter fun k => rep k 0 = rep k 2) = {0, 1, 5, 6, 7} by decide +kernel,
      show (univ.filter fun k => rep k 0 = rep k 3) = {0, 2, 5, 8, 11} by decide +kernel,
      show (univ.filter fun k => rep k 1 = rep k 2) = {0, 1, 8, 9, 10} by decide +kernel,
      show (univ.filter fun k => rep k 1 = rep k 3) = {0, 2, 6, 9, 12} by decide +kernel,
      show (univ.filter fun k => rep k 2 = rep k 3) = {0, 3, 5, 9, 13} by decide +kernel]
    simp [P01, P02, P03, P12, P13, P23, add_assoc]

theorem adm_of {T : Tab} (hn : Nn T) (hJ : ∀ a b, 0 < Jn a b T) : Admissible T := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := P_Jn T
  refine ⟨hn.1, hn.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; exact hJ 0 1
  · rw [h2]; exact hJ 0 2
  · rw [h3]; exact hJ 0 3
  · rw [h4]; exact hJ 1 2
  · rw [h5]; exact hJ 1 3
  · rw [h6]; exact hJ 2 3

theorem joined (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (h : NnG s r) (hc : ∃ c, ∀ a, ∃ i, 0 < s i a ∧ 0 < s i c) (a b : Fin 4) :
    0 < Jn a b (PT s r) := by
  unfold PT
  refine Jn_pos _ a b _ (PTedges_nn h) _ fun f _ hf => ?_
  have ht : ∀ a : Fin 4, (![0, 1, 2, 3] : Fin 4 → Fin 7) a = Fin.castAdd 3 a := by decide
  have key : ∀ i a, 0 < s i a → (f (Fin.castAdd 3 a) ↔ f (Fin.natAdd 4 i : Fin (4 + 3))) := by
    intro i a hp
    have : ∀ i a, ((Fin.castAdd 3 a : Fin (4 + 3)), (Fin.natAdd 4 i : Fin (4 + 3))) ∈ sl := by decide
    have := hf _ (by rw [PTedges_eq]; exact List.mem_map_of_mem (this i a)) (by simpa only [gs_inl] using hp)
    exact this
  obtain ⟨c, hc⟩ := hc
  have h2 : ∀ a, f (Fin.castAdd 3 a) ↔ f (Fin.castAdd 3 c) := by
    intro a
    obtain ⟨i, h1, h2⟩ := hc a
    exact (key i a h1).trans (key i c h2).symm
  rw [ht, ht]; exact (h2 a).trans (h2 b).symm

theorem adm (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (h : NnG s r) (hc : ∃ c, ∀ a, ∃ i, 0 < s i a ∧ 0 < s i c) :
    Admissible (PT s r) := adm_of (nn s r h) (joined s r h hc)

/-! ## One inner vertex -/

/-- Lists that agree up to order, given by index lists. -/
theorem run_idx {U L : Type*} [DecidableEq L] {n : ℕ} (F : Fin n → U × U × ℝ) (I J : List (Fin n)) (h : I.Perm J) (t : Fin 4 → U)
    (l : U → L) : run t (I.map F) l = run t (J.map F) l := run_perm t (h.map F) l

theorem star_run (a : Fin 4 → ℝ) : PT ![a, 0, 0] 0 =
    run ![0, 1, 2, 3] [(3, 4, a 3), (2, 4, a 2), (1, 4, a 1), (0, 4, a 0)] (id : Fin 7 → Fin 7) := by
  have h := run_idx (![(4, 5, 0), (4, 6, 0), (5, 6, 0), (3, 4, a 3), (3, 5, 0), (3, 6, 0),
    (2, 4, a 2), (2, 5, 0), (2, 6, 0), (1, 4, a 1), (1, 5, 0), (1, 6, 0), (0, 4, a 0), (0, 5, 0), (0, 6, 0)] : Fin 15 → Fin 7 × Fin 7 × ℝ)
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] [0, 1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 3, 6, 9, 12] (by decide)
    ![0, 1, 2, 3] (id : Fin 7 → Fin 7)
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · exact run_zeros _ [(4, 5, 0), (4, 6, 0), (5, 6, 0), (3, 5, 0), (3, 6, 0), (2, 5, 0), (2, 6, 0), (1, 5, 0), (1, 6, 0),
      (0, 5, 0), (0, 6, 0)] _ (by simp) _

theorem star_tab (a : Fin 4 → ℝ) : PT ![a, 0, 0] 0 =
    ![a 0 * a 1 * a 2 * a 3, a 0 * a 1 * a 2, a 0 * a 1 * a 3, 0, a 0 * a 1, a 0 * a 2 * a 3, 0, a 0 * a 2, 0,
      a 1 * a 2 * a 3, a 1 * a 2, a 0 * a 3, a 1 * a 3, a 2 * a 3, 1 + a 0 + a 1 + a 2 + a 3] := by
  rw [star_run]
  funext k
  fin_cases k <;> simp (decide := true) [run] <;> ring

theorem one' (a : Fin 4 → ℝ) (x y z : ℝ) (T : Tab) (hT : T =
    ![a 0 * a 1 * a 2 * a 3, a 0 * a 1 * a 2, a 0 * a 1 * a 3, 0, a 0 * a 1, a 0 * a 2 * a 3, 0, a 0 * a 2, 0,
      a 1 * a 2 * a 3, a 1 * a 2, a 0 * a 3, a 1 * a 3, a 2 * a 3, 1 + a 0 + a 1 + a 2 + a 3]) :
    ad ![0, 0, 0, x, y, z] T = iso0 (ad ![a 1, a 2, a 3, x, y, z] one) + a 0 • ad ![a 1, a 2, a 3, x, y, z] one := by
  subst hT
  have h1 : one = ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] := by funext k; fin_cases k <;> rfl
  rw [h1]
  simp only [ad, edAll, ed0, ed1, ed2, ed3, ed4, ed5, iso0, Matrix.cons_val, Matrix.smul_cons, Matrix.smul_empty,
    Matrix.add_cons, Matrix.empty_add_empty, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul]
  repeat refine congrArg₂ Matrix.vecCons (by ring) ?_
  rfl

/-! ## Two hubs -/

def lp (p : Fin 15) : Fin 6 → Fin 6 := ![4, 5, (rep p 2).castLE (by omega), (rep p 3).castLE (by omega), (rep p 0).castLE (by omega),
  (rep p 1).castLE (by omega)]

def up : Fin 6 → Fin 7 := Fin.castLE (by omega)

def ix : Fin 6 → Fin 4 := ![0, 0, 2, 3, 0, 1]

theorem lp_ker : ∀ m x y, lp m x = lp m y ↔ (x = y ∨ (2 ≤ x ∧ 2 ≤ y ∧ rep m (ix x) = rep m (ix y))) := by decide +kernel

theorem TH_run (fs : List (Fin 6 × Fin 6 × ℝ)) : ∀ (es : List (Fin 7 × Fin 7 × ℝ)), (∀ e ∈ es, (e.1 ≠ 0 ∧ e.1 ≠ 1) ∧ e.2.1 ≠ 0 ∧ e.2.1 ≠ 1) →
    ∀ l : Fin 7 → Fin 7, (∀ z, l z = l 0 ↔ z = 0) → (∀ z, l z = l 1 ↔ z = 1) → ∀ k,
    run ![0, 1, 2, 3] (es ++ fs.map fun e => (up e.1, up e.2.1, e.2.2)) l k =
      ∑ p, run ![4, 5, 2, 3] es l p * run ![0, 1, 2, 3] fs (lp p) k
  | [], _, l, h0, h1, k => by
      have e : ∑ p, run ![4, 5, 2, 3] [] l p * run ![0, 1, 2, 3] fs (lp p) k =
          run ![0, 1, 2, 3] fs (lp (patl ![4, 5, 2, 3] l)) k := by
        rw [Finset.sum_eq_single (patl ![4, 5, 2, 3] l)]
        · simp [run]
        · intro b _ hb; simp [run, hb.symm]
        · simp
      rw [e, List.nil_append]
      have h := run_map (D := Set.univ) (φ := up) (t := ![0, 1, 2, 3]) (fun _ => trivial) fs (fun _ _ => ⟨trivial, trivial⟩)
        (lp (patl ![4, 5, 2, 3] l)) l ?_
      · rw [h]
        congr 1
        funext a; fin_cases a <;> rfl
      · intro x _ y _
        rw [lp_ker]
        have h2 : ∀ x : Fin 6, 2 ≤ x → up x = ![4, 5, 2, 3] (ix x) := by decide
        have hu : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ 2 ≤ x := by decide
        have hi : ∀ x y : Fin 6, x = y ↔ up x = up y := by decide
        have u0 : up 0 = 0 := rfl
        have u1 : up 1 = 1 := rfl
        have n0 : ¬ (2 : Fin 6) ≤ 0 := by decide
        have n1 : ¬ (2 : Fin 6) ≤ 1 := by decide
        rcases hu y with rfl | rfl | hy
        · rw [u0, h0, ← u0, ← hi]; simp [n0]
        · rw [u1, h1, ← u1, ← hi]; simp [n1]
        · rcases hu x with rfl | rfl | hx
          · rw [u0, eq_comm (a := l 0), h0, ← u0, ← hi, eq_comm (a := y)]; simp [n0]
          · rw [u1, eq_comm (a := l 1), h1, ← u1, ← hi, eq_comm (a := y)]; simp [n1]
          · rw [h2 x hx, h2 y hy, rep_patl ![4, 5, 2, 3] l]
            simp only [hx, hy, true_and]
            constructor
            · rintro (rfl | h)
              · rfl
              · exact h
            · exact Or.inr
  | (x, y, c) :: es, he, l, h0, h1, k => by
      have hxy := he (x, y, c) (by simp)
      have he' : ∀ e ∈ es, (e.1 ≠ 0 ∧ e.1 ≠ 1) ∧ e.2.1 ≠ 0 ∧ e.2.1 ≠ 1 := fun e h => he e (by simp [h])
      have m0 : ∀ z, mergeL l x y z = mergeL l x y 0 ↔ z = 0 := by
        intro z; rw [mergeL_eq_iff, h0, h0, h0]; simp [hxy.1.1, hxy.2.1]
      have m1 : ∀ z, mergeL l x y z = mergeL l x y 1 ↔ z = 1 := by
        intro z; rw [mergeL_eq_iff, h1, h1, h1]; simp [hxy.1.2, hxy.2.2]
      simp only [List.cons_append, run, TH_run fs es he' l h0 h1 k, TH_run fs es he' _ m0 m1 k]
      split_ifs with hl
      · simp
      · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring

/-- The left side: edges of weight 0 dropped. -/
theorem hubs_lhs (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (z : ℝ) (h0 : s 2 0 = 0) (h1 : s 2 1 = 0) :
    ad ![0, 0, 0, 0, 0, z] (PT s r) = run ![0, 1, 2, 3]
      [(4, 5, r 2), (4, 6, r 1), (5, 6, r 0), (3, 4, s 0 3), (3, 5, s 1 3), (3, 6, s 2 3), (2, 4, s 0 2), (2, 5, s 1 2),
       (2, 6, s 2 2), (1, 4, s 0 1), (1, 5, s 1 1), (0, 4, s 0 0), (0, 5, s 1 0), (2, 3, z)] (id : Fin 7 → Fin 7) := by
  unfold PT
  rw [ad_run]
  have h := run_idx (![(4, 5, r 2), (4, 6, r 1), (5, 6, r 0), (3, 4, s 0 3), (3, 5, s 1 3), (3, 6, s 2 3),
    (2, 4, s 0 2), (2, 5, s 1 2), (2, 6, s 2 2), (1, 4, s 0 1), (1, 5, s 1 1), (1, 6, s 2 1), (0, 4, s 0 0), (0, 5, s 1 0), (0, 6, s 2 0),
    (0, 1, 0), (0, 2, 0), (0, 3, 0), (1, 2, 0), (1, 3, 0), (2, 3, z)] : Fin 21 → Fin 7 × Fin 7 × ℝ)
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
    [11, 14, 15, 16, 17, 18, 19, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 20] (by decide)
    ![0, 1, 2, 3] (id : Fin 7 → Fin 7)
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · exact run_zeros _ [(1, 6, s 2 1), (0, 6, s 2 0), (0, 1, 0), (0, 2, 0), (0, 3, 0), (1, 2, 0), (1, 3, 0)] _ (by simp [h0, h1]) _

/-- The table with the terminals 4, 5, 2, 3. -/
theorem hubs_beta (v : Fin 6 → ℝ) (a : Fin 4 → ℝ) : ad v (PT ![a, 0, 0] 0) = run ![4, 5, 2, 3]
    [(3, 6, a 3), (2, 6, a 2), (5, 6, a 1), (4, 6, a 0), (4, 5, v 0), (4, 2, v 1), (4, 3, v 2), (5, 2, v 3), (5, 3, v 4), (2, 3, v 5)]
    (id : Fin 7 → Fin 7) := by
  rw [star_run, ad_run, run_map (D := Set.univ) (φ := (![4, 5, 2, 3, 6, 0, 1] : Fin 7 → Fin 7)) (fun _ => trivial) _
    (fun _ _ => ⟨trivial, trivial⟩) id id (fun x _ y _ => (by decide : ∀ x y : Fin 7, x = y ↔
      (![4, 5, 2, 3, 6, 0, 1] : Fin 7 → Fin 7) x = (![4, 5, 2, 3, 6, 0, 1] : Fin 7 → Fin 7) y) x y)]
  congr 1
  funext a; fin_cases a <;> rfl

theorem hubs (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (z : ℝ) (h0 : s 2 0 = 0) (h1 : s 2 1 = 0) :
    ad ![0, 0, 0, 0, 0, z] (PT s r) =
      TH (ad ![r 2, s 0 2, s 0 3, s 1 2, s 1 3, z] (PT ![![r 1, r 0, s 2 2, s 2 3], 0, 0] 0))
        ![s 0 0, s 1 0] ![s 0 1, s 1 1] := by
  rw [hubs_lhs s r z h0 h1, hubs_beta]
  funext k
  have h := TH_run [(0, 4, s 0 0), (0, 5, s 1 0), (1, 4, s 0 1), (1, 5, s 1 1)]
    [(3, 6, s 2 3), (2, 6, s 2 2), (5, 6, r 0), (4, 6, r 1), (4, 5, r 2), (4, 2, s 0 2), (4, 3, s 0 3), (5, 2, s 1 2), (5, 3, s 1 3),
      (2, 3, z)] (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; decide)
    id (fun z => Iff.rfl) (fun z => Iff.rfl) k
  refine Eq.trans ?_ h
  rw [run_flips _ (fun x y => decide (y < x)) (_ ++ _)]
  have h2 := run_idx (![(4, 5, r 2), (4, 6, r 1), (5, 6, r 0), (3, 4, s 0 3), (3, 5, s 1 3), (3, 6, s 2 3), (2, 4, s 0 2), (2, 5, s 1 2),
       (2, 6, s 2 2), (1, 4, s 0 1), (1, 5, s 1 1), (0, 4, s 0 0), (0, 5, s 1 0), (2, 3, z)] : Fin 14 → Fin 7 × Fin 7 × ℝ)
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [5, 8, 2, 1, 0, 6, 3, 7, 4, 13, 11, 12, 9, 10] (by decide)
    ![0, 1, 2, 3] (id : Fin 7 → Fin 7)
  refine congrFun (Eq.trans ?_ (h2.trans ?_)) k
  · rfl
  · rfl

end SmallGraphAux
end Three
