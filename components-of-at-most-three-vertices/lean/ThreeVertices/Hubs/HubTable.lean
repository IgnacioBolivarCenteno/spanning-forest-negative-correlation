import ThreeVertices.CubeStatements
import ThreeVertices.TableProduct

/-! # The table `TH` of two hubs written out, and its elementary identities -/

open KGW KGW.PS Finset

namespace Three.HubAux

section Run
variable {U L : Type*} [DecidableEq L] (t : Fin 4 → U) (l : U → L) (k : Fin 15)

theorem run_nil_t (h : patl t l = k) : run t [] l k = 1 := by simp [run, h]
theorem run_nil_f (h : patl t l ≠ k) : run t [] l k = 0 := by simp [run, h]
theorem run_cons_t (x y : U) (c : ℝ) (es) (h : l x = l y) : run t ((x, y, c) :: es) l k = run t es l k := by
  simp [run, h]
theorem run_cons_f (x y : U) (c : ℝ) (es) (h : l x ≠ l y) :
    run t ((x, y, c) :: es) l k = run t es l k + c * run t es (mergeL l x y) k := by simp [run, h]
end Run

noncomputable def THr (p : Fin 15) (a0 a1 b0 b1 : ℝ) : Tab :=
  run ![0, 1, 2, 3] [(0, 4, a0), (0, 5, a1), (1, 4, b0), (1, 5, b1)]
    (![4, 5, (rep p 2).castLE (by omega), (rep p 3).castLE (by omega), (rep p 0).castLE (by omega),
      (rep p 1).castLE (by omega)] : Fin 6 → Fin 6)

local macro "THrow" : tactic => `(tactic| (
  funext k; unfold THr
  fin_cases k <;>
    simp (disch := decide) only [run_cons_t, run_cons_f, run_nil_t, run_nil_f, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    ring))

theorem THr0 (a0 a1 b0 b1 : ℝ) : THr 0 a0 a1 b0 b1 =
    ![(a0 + a1)*(b0 + b1), 0, 0, 0, 0, a0 + a1, 0, 0, 0, b0 + b1, 0, 0, 0, 1, 0] := by THrow
theorem THr1 (a0 a1 b0 b1 : ℝ) : THr 1 a0 a1 b0 b1 =
    ![0, (a0 + a1)*(b0 + b1), 0, 0, 0, 0, 0, a0 + a1, 0, 0, b0 + b1, 0, 0, 0, 1] := by THrow
theorem THr2 (a0 a1 b0 b1 : ℝ) : THr 2 a0 a1 b0 b1 =
    ![0, 0, (a0 + a1)*(b0 + b1), 0, 0, 0, 0, 0, 0, 0, 0, a0 + a1, b0 + b1, 0, 1] := by THrow
theorem THr3 (a0 a1 b0 b1 : ℝ) : THr 3 a0 a1 b0 b1 =
    ![0, 0, 0, (a0 + a1)*(b0 + b1), 0, 0, 0, 0, 0, 0, 0, 0, 0, a0 + a1 + b0 + b1 + 1, 0] := by THrow
theorem THr4 (a0 a1 b0 b1 : ℝ) : THr 4 a0 a1 b0 b1 =
    ![0, 0, 0, 0, (a0 + a1)*(b0 + b1), 0, 0, 0, 0, 0, 0, 0, 0, 0, a0 + a1 + b0 + b1 + 1] := by THrow
theorem THr5 (a0 a1 b0 b1 : ℝ) : THr 5 a0 a1 b0 b1 =
    ![a0*a1*b0 + a0*a1*b1 + a0*b0*b1 + a0*b0 + a1*b0*b1, 0, 0, a1*b1, 0, a0*(a1 + b1 + 1), 0, 0, 0, b0*(a1 + b1 + 1), 0, 0, 0, a1 + b1 + 1, 0] := by THrow
theorem THr6 (a0 a1 b0 b1 : ℝ) : THr 6 a0 a1 b0 b1 =
    ![a0*a1*b0 + a0*a1*b1 + a0*b0*b1 + a1*b0*b1, a0*b0, a1*b1, 0, 0, a0*a1, a0*b1, a0, a1*b0, b0*b1, b0, a1, b1, 0, 1] := by THrow
theorem THr7 (a0 a1 b0 b1 : ℝ) : THr 7 a0 a1 b0 b1 =
    ![0, a0*a1*b0 + a0*a1*b1 + a0*b0*b1 + a0*b0 + a1*b0*b1, 0, 0, a1*b1, 0, 0, a0*(a1 + b1 + 1), 0, 0, b0*(a1 + b1 + 1), 0, 0, 0, a1 + b1 + 1] := by THrow
theorem THr8 (a0 a1 b0 b1 : ℝ) : THr 8 a0 a1 b0 b1 =
    ![a0*a1*b0 + a0*a1*b1 + a0*b0*b1 + a1*b0*b1, a1*b1, a0*b0, 0, 0, a0*a1, a1*b0, a1, a0*b1, b0*b1, b1, a0, b0, 0, 1] := by THrow
theorem THr9 (a0 a1 b0 b1 : ℝ) : THr 9 a0 a1 b0 b1 =
    ![a0*a1*b0 + a0*a1*b1 + a0*b0*b1 + a1*b0*b1 + a1*b1, 0, 0, a0*b0, 0, a1*(a0 + b0 + 1), 0, 0, 0, b1*(a0 + b0 + 1), 0, 0, 0, a0 + b0 + 1, 0] := by THrow
theorem THr10 (a0 a1 b0 b1 : ℝ) : THr 10 a0 a1 b0 b1 =
    ![0, a0*a1*b0 + a0*a1*b1 + a0*b0*b1 + a1*b0*b1 + a1*b1, 0, 0, a0*b0, 0, 0, a1*(a0 + b0 + 1), 0, 0, b1*(a0 + b0 + 1), 0, 0, 0, a0 + b0 + 1] := by THrow
theorem THr11 (a0 a1 b0 b1 : ℝ) : THr 11 a0 a1 b0 b1 =
    ![0, 0, a0*a1*b0 + a0*a1*b1 + a0*b0*b1 + a0*b0 + a1*b0*b1, 0, a1*b1, 0, 0, 0, 0, 0, 0, a0*(a1 + b1 + 1), b0*(a1 + b1 + 1), 0, a1 + b1 + 1] := by THrow
theorem THr12 (a0 a1 b0 b1 : ℝ) : THr 12 a0 a1 b0 b1 =
    ![0, 0, a0*a1*b0 + a0*a1*b1 + a0*b0*b1 + a1*b0*b1 + a1*b1, 0, a0*b0, 0, 0, 0, 0, 0, 0, a1*(a0 + b0 + 1), b1*(a0 + b0 + 1), 0, a0 + b0 + 1] := by THrow
theorem THr13 (a0 a1 b0 b1 : ℝ) : THr 13 a0 a1 b0 b1 =
    ![0, 0, 0, a0*a1*b0 + a0*a1*b1 + a0*b0*b1 + a0*b0 + a1*b0*b1 + a1*b1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (a0 + b0 + 1)*(a1 + b1 + 1), 0] := by THrow
theorem THr14 (a0 a1 b0 b1 : ℝ) : THr 14 a0 a1 b0 b1 =
    ![0, 0, 0, 0, a0*a1*b0 + a0*a1*b1 + a0*b0*b1 + a0*b0 + a1*b0*b1 + a1*b1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (a0 + b0 + 1)*(a1 + b1 + 1)] := by THrow

theorem TH_eq (T : Tab) (a0 a1 b0 b1 : ℝ) : TH T ![a0, a1] ![b0, b1] =
    ![T 0 * ((a0 + a1)*(b0 + b1)) + T 5 * (a0*a1*b0 + a0*a1*b1 + a0*b0*b1 + a0*b0 + a1*b0*b1) + T 6 * (a0*a1*b0 + a0*a1*b1 + a0*b0*b1 + a1*b0*b1) + T 8 * (a0*a1*b0 + a0*a1*b1 + a0*b0*b1 + a1*b0*b1) + T 9 * (a0*a1*b0 + a0*a1*b1 + a0*b0*b1 + a1*b0*b1 + a1*b1),
    T 1 * ((a0 + a1)*(b0 + b1)) + T 6 * (a0*b0) + T 7 * (a0*a1*b0 + a0*a1*b1 + a0*b0*b1 + a0*b0 + a1*b0*b1) + T 8 * (a1*b1) + T 10 * (a0*a1*b0 + a0*a1*b1 + a0*b0*b1 + a1*b0*b1 + a1*b1),
    T 2 * ((a0 + a1)*(b0 + b1)) + T 6 * (a1*b1) + T 8 * (a0*b0) + T 11 * (a0*a1*b0 + a0*a1*b1 + a0*b0*b1 + a0*b0 + a1*b0*b1) + T 12 * (a0*a1*b0 + a0*a1*b1 + a0*b0*b1 + a1*b0*b1 + a1*b1),
    T 3 * ((a0 + a1)*(b0 + b1)) + T 5 * (a1*b1) + T 9 * (a0*b0) + T 13 * (a0*a1*b0 + a0*a1*b1 + a0*b0*b1 + a0*b0 + a1*b0*b1 + a1*b1),
    T 4 * ((a0 + a1)*(b0 + b1)) + T 7 * (a1*b1) + T 10 * (a0*b0) + T 11 * (a1*b1) + T 12 * (a0*b0) + T 14 * (a0*a1*b0 + a0*a1*b1 + a0*b0*b1 + a0*b0 + a1*b0*b1 + a1*b1),
    T 0 * (a0 + a1) + T 5 * (a0*(a1 + b1 + 1)) + T 6 * (a0*a1) + T 8 * (a0*a1) + T 9 * (a1*(a0 + b0 + 1)),
    T 6 * (a0*b1) + T 8 * (a1*b0),
    T 1 * (a0 + a1) + T 6 * (a0) + T 7 * (a0*(a1 + b1 + 1)) + T 8 * (a1) + T 10 * (a1*(a0 + b0 + 1)),
    T 6 * (a1*b0) + T 8 * (a0*b1),
    T 0 * (b0 + b1) + T 5 * (b0*(a1 + b1 + 1)) + T 6 * (b0*b1) + T 8 * (b0*b1) + T 9 * (b1*(a0 + b0 + 1)),
    T 1 * (b0 + b1) + T 6 * (b0) + T 7 * (b0*(a1 + b1 + 1)) + T 8 * (b1) + T 10 * (b1*(a0 + b0 + 1)),
    T 2 * (a0 + a1) + T 6 * (a1) + T 8 * (a0) + T 11 * (a0*(a1 + b1 + 1)) + T 12 * (a1*(a0 + b0 + 1)),
    T 2 * (b0 + b1) + T 6 * (b1) + T 8 * (b0) + T 11 * (b0*(a1 + b1 + 1)) + T 12 * (b1*(a0 + b0 + 1)),
    T 0 * (1) + T 3 * (a0 + a1 + b0 + b1 + 1) + T 5 * (a1 + b1 + 1) + T 9 * (a0 + b0 + 1) + T 13 * ((a0 + b0 + 1)*(a1 + b1 + 1)),
    T 1 * (1) + T 2 * (1) + T 4 * (a0 + a1 + b0 + b1 + 1) + T 6 * (1) + T 7 * (a1 + b1 + 1) + T 8 * (1) + T 10 * (a0 + b0 + 1) + T 11 * (a1 + b1 + 1) + T 12 * (a0 + b0 + 1) + T 14 * ((a0 + b0 + 1)*(a1 + b1 + 1))] := by
  have h : TH T ![a0, a1] ![b0, b1] = fun k => ∑ p : Fin 15, T p * THr p a0 a1 b0 b1 k := rfl
  rw [h]
  funext k
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc]
  rw [THr0, THr1, THr2, THr3, THr4, THr5, THr6, THr7, THr8, THr9, THr10, THr11, THr12, THr13, THr14]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> ring

theorem permT_swap01 (T : Tab) : permT (Equiv.swap 0 1) T =
    ![T 0, T 1, T 2, T 3, T 4, T 9, T 8, T 10, T 6, T 5, T 7, T 12, T 11, T 13, T 14] := by
  funext k
  have e : ∀ k : Fin 15, patl id (rep k ∘ (Equiv.swap (0 : Fin 4) 1).symm) =
    (![0, 1, 2, 3, 4, 9, 8, 10, 6, 5, 7, 12, 11, 13, 14] : Fin 15 → Fin 15) k := by decide
  unfold permT
  rw [e]
  fin_cases k <;> rfl

end Three.HubAux
