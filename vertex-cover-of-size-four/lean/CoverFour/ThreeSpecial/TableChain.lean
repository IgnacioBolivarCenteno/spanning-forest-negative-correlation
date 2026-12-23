import CoverFour.ThreeSpecial.MatchingsAndCubes
import CoverFour.Automaton.Functionals

/-!
# `E3` is the chain of the tables `k30, k3sp, k3sp, y3`
-/

open Finset

namespace CoverFour.ThreeSpecial
open CoverFour.Automaton (dg mon sum1 k30 k3R y3)
set_option maxRecDepth 1000000

/-- The next special vertex at level 3: `k3R` without the 36 idle entries in front. -/
def k3sp : Automaton.Tb := k3R.map (·.drop 36)
def w4 (x : Fin 5 → ℝ) : Fin 4 → ℝ := fun i => x i.castSucc
def yv (y : Fin 3 → ℝ) : Fin 5 → ℝ := ![y 0, y 1, y 2, 0, 0]
/-- Final values at level 3. -/
def g3 (y : Fin 3 → ℝ) (t : ℕ) : ℝ := sum1 (yv y) y3 t fun _ => 1

section
variable (x : Fin 3 → Fin 4 → ℝ) (y : Fin 3 → ℝ)

/-! ## The chain -/

def pw (p : PE) (n : ℕ) : PE := match n with | 0 => .k 1 | 1 => p | _ => sq p
lemma den_pw (u : List ℝ) (p : PE) (n : ℕ) (h : n < 3) : den u (pw p n) = den u p ^ n := by
  interval_cases n <;> simp [pw, den, den_sq]
def mo4 (u : Fin 3) (c : ℕ) : PE :=
  .m (.m (pw (X u 0) (dg c 0)) (pw (X u 1) (dg c 1))) (.m (pw (X u 2) (dg c 2)) (pw (X u 3) (dg c 3)))
def mo3 (c : ℕ) : PE := .m (.m (pw (Y 0) (dg c 0)) (pw (Y 1) (dg c 1))) (pw (Y 2) (dg c 2))
lemma dg_lt (c : ℕ) (i : Fin 5) : dg c i < 3 := Nat.mod_lt _ (by norm_num)
lemma den_mo4 (u : Fin 3) (z : Fin 5 → ℝ) (hz : w4 z = x u) (c : ℕ) (hc : c < 81) :
    den (vals x y) (mo4 u c) = mon z c := by
  have h4 : dg c 4 = 0 := by simp [dg]; omega
  have e : ∀ i : Fin 4, x u i = z i.castSucc := fun i => by rw [← hz]; rfl
  simp only [mo4, den, den_pw _ _ _ (dg_lt _ _), den_X, mon, Fin.prod_univ_five, h4, pow_zero, mul_one, e]
  simp only [Fin.castSucc_zero, Fin.castSucc_one, show (Fin.castSucc (2 : Fin 4)) = 2 from rfl, show (Fin.castSucc (3 : Fin 4)) = 3 from rfl]
  ring
lemma den_mo3 (c : ℕ) (hc : c < 27) : den (vals x y) (mo3 c) = mon (yv y) c := by
  have h3 : dg c 3 = 0 := by simp [dg]; omega
  have h4 : dg c 4 = 0 := by simp [dg]; omega
  simp only [mo3, den, den_pw _ _ _ (dg_lt _ _), den_Y, mon, Fin.prod_univ_five, h3, h4, pow_zero, mul_one]
  rfl

def rowE (mo : ℕ → PE) (r : List Automaton.En) (f : ℕ → PE) : PE :=
  r.foldr (fun e acc => .a (match e with | .e0 c t => .m (mo c) (f t) | .e1 c t => .m (.m (.k (-1)) (mo c)) (f t)) acc) (.k 0)
lemma den_rowE (u : List ℝ) (mo : ℕ → PE) (z : Fin 5 → ℝ) (b : ℕ) (hm : ∀ c < b, den u (mo c) = mon z c) (f : ℕ → PE) :
    ∀ r : List Automaton.En, (∀ e ∈ r, e.c < b) → den u (rowE mo r f) = (r.map fun e => e.val z * den u (f e.t)).sum
  | [], _ => by simp [rowE, den]
  | e :: r, h => by
    have ih := den_rowE u mo z b hm f r fun e he => h e (List.mem_cons_of_mem _ he)
    have h1 := h e List.mem_cons_self
    simp only [rowE] at ih
    simp only [rowE, List.foldr_cons, den, ih, List.map_cons, List.sum_cons]
    cases e with
    | e0 c t => simp only [den, hm c h1, Automaton.En.val, Automaton.En.t]
    | e1 c t => simp only [den, hm c h1, Automaton.En.val, Automaton.En.t]; push_cast; ring

def chE : PE := rowE (mo4 0) k30 fun t => rowE (mo4 1) (k3sp.getD t []) fun t' => rowE (mo4 2) (k3sp.getD t' []) fun t'' =>
  rowE mo3 (y3.getD t'' []) fun _ => .k 1

lemma lt_row {T : Automaton.Tb} {b : ℕ} (h : T.all (·.all fun e => Nat.blt e.c b) = true) (t : ℕ) : ∀ e ∈ T.getD t [], e.c < b :=
  fun e he => by
    rcases lt_or_ge t T.length with ha | ha
    · rw [List.getD_eq_getElem _ _ ha] at he
      simpa [Nat.blt_eq] using List.all_eq_true.1 (List.all_eq_true.1 h _ (List.getElem_mem ha)) e he
    · rw [List.getD_eq_default _ _ ha] at he; simp at he
theorem den_chE (u v w : Fin 5 → ℝ) : den (vals ![w4 u, w4 v, w4 w] y) chE =
    sum1 u [k30] 0 fun t => sum1 v k3sp t fun t' => sum1 w k3sp t' (g3 y) := by
  set x := ![w4 u, w4 v, w4 w]
  have a1 : ∀ t'', den (vals x y) (rowE mo3 (y3.getD t'' []) fun _ => .k 1) = g3 y t'' := fun t'' => by
    rw [den_rowE _ mo3 (yv y) 27 (fun c hc => den_mo3 x y c hc) _ _ (lt_row (by decide +kernel) t'')]
    simp only [g3, sum1, den]; push_cast; rfl
  have a2 : ∀ t', den (vals x y) (rowE (mo4 2) (k3sp.getD t' []) fun t'' => rowE mo3 (y3.getD t'' []) fun _ => .k 1) = sum1 w k3sp t' (g3 y) := fun t' => by
    rw [den_rowE _ (mo4 2) w 81 (fun c hc => den_mo4 x y 2 w rfl c hc) _ _ (lt_row (by decide +kernel) t')]
    simp only [a1]; rfl
  have a3 : ∀ t, den (vals x y) (rowE (mo4 1) (k3sp.getD t []) fun t' => rowE (mo4 2) (k3sp.getD t' []) fun t'' => rowE mo3 (y3.getD t'' []) fun _ => .k 1)
      = sum1 v k3sp t fun t' => sum1 w k3sp t' (g3 y) := fun t => by
    rw [den_rowE _ (mo4 1) v 81 (fun c hc => den_mo4 x y 1 v rfl c hc) _ _ (lt_row (by decide +kernel) t)]
    simp only [a2]; rfl
  have hk : ∀ e ∈ k30, e.c < 81 := lt_row (T := [k30]) (by decide +kernel) 0
  rw [chE, den_rowE _ (mo4 0) u 81 (fun c hc => den_mo4 x y 0 u rfl c hc) _ _ hk]
  simp only [a3]; rfl

end
end CoverFour.ThreeSpecial
