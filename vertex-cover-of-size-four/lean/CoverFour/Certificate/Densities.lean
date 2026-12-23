import CoverFour.Certificate.Coefficients
import CoverFour.Statements

/-!
# The polynomial `D0` in the densities, its shift, its symmetries

The densities are the `α, β, γ` of Section 7.2 of the paper; `γ` is called `κ` here.
-/

namespace CoverFour.Certificate

section
variable {α : Type} [Add α] [Sub α] [Mul α]

def sqG (x : α) : α := x * x
def AG (bi bj bk ci cj ck yi yj yk : α) : α :=
  bk * ck * sqG ((bi * yj - bj * yi) - (ci * yj - cj * yi)) + (bi * cj + bj * ci) * (sqG (bk - ck) * sqG yk)
  + bk * cj * sqG (ck * yi - bi * yk) + bi * ck * sqG (bk * yj - cj * yk)
  + bj * ck * sqG (bk * yi - ci * yk) + bk * ci * sqG (ck * yj - bj * yk)
/-- `η² v² - 2 η v J` -/
def tG (two bi cj e v J : α) : α := bi * cj * (sqG (e * v) - two * (e * v) * J)
/-- The same with the other sign. -/
def tG' (two bi cj e v J : α) : α := bi * cj * (sqG (e * v) + two * (e * v) * J)
def WG (two b0 b1 b2 c0 c1 c2 y0 y1 y2 : α) : α :=
  let J0 := y1 * b2 - y2 * b1
  let J1 := y2 * b0 - y0 * b2
  let J2 := y0 * b1 - y1 * b0
  let K0 := y1 * c2 - y2 * c1
  let K1 := y2 * c0 - y0 * c2
  let K2 := y0 * c1 - y1 * c0
  let e := y0 + y1 + y2
  (c0 + c1 + c2) * (b0 * sqG J0 + b1 * sqG J1 + b2 * sqG J2) + (b0 + b1 + b2) * (c0 * sqG K0 + c1 * sqG K1 + c2 * sqG K2)
    + tG two b0 c1 e (b2 - c2) (J0 + K1) + tG two b1 c2 e (b0 - c0) (J1 + K2) + tG two b2 c0 e (b1 - c1) (J2 + K0)
    + tG' two b1 c0 e (b2 - c2) (J1 + K0) + tG' two b2 c1 e (b0 - c0) (J2 + K1) + tG' two b0 c2 e (b1 - c1) (J0 + K2)
def DG (two a0 a1 a2 b0 b1 b2 c0 c1 c2 y0 y1 y2 : α) : α :=
  (a0 + a1 + a2) * (a1 * a2 * AG b1 b2 b0 c1 c2 c0 y1 y2 y0 + a0 * a2 * AG b2 b0 b1 c2 c0 c1 y2 y0 y1
    + a0 * a1 * AG b0 b1 b2 c0 c1 c2 y0 y1 y2) - a0 * a1 * a2 * WG two b0 b1 b2 c0 c1 c2 y0 y1 y2
end

/-- `D₀` as a function of twelve real numbers. -/
def DR (a0 a1 a2 b0 b1 b2 c0 c1 c2 y0 y1 y2 : ℝ) : ℝ := DG 2 a0 a1 a2 b0 b1 b2 c0 c1 c2 y0 y1 y2

theorem D0_eq (a b c y : Fin 3 → ℝ) :
    D0 a b c y = DR (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) (c 0) (c 1) (c 2) (y 0) (y 1) (y 2) := by
  have hA : ∀ k i j, triA b c y k i j = AG (b i) (b j) (b k) (c i) (c j) (c k) (y i) (y j) (y k) := by
    intro k i j; simp only [triA, AG, sqG]; ring
  have hW : triW b c y = WG 2 (b 0) (b 1) (b 2) (c 0) (c 1) (c 2) (y 0) (y 1) (y 2) := by
    simp only [triW, crs, WG, tG, tG', sqG, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  simp only [D0, hA, hW, DR, DG]; ring

/-! ## Densities and shift -/

/-- `D₀` at `a = y α`, `b = y (β + t)`, `c = y (κ + t)`, `κ₃ = 0`; the variables are `α, y, β, κ₁, κ₂, t`. -/
def exD : Ex :=
  let v := Ex.v
  DG (.n 2) (v 3 * v 0) (v 4 * v 1) (v 5 * v 2) (v 3 * (v 6 + v 11)) (v 4 * (v 7 + v 11)) (v 5 * (v 8 + v 11))
    (v 3 * (v 9 + v 11)) (v 4 * (v 10 + v 11)) (v 5 * v 11) (v 3) (v 4) (v 5)

/-- The code of `(y₁ y₂ y₃)²`. -/
def cy : ℕ := 2 * 32 ^ 3 + 2 * 32 ^ 4 + 2 * 32 ^ 5
def tgt : SP := addP (shift cy 1 P0L) (addP (shift (cy + 32 ^ 11) 1 P1L) (shift (cy + 2 * 32 ^ 11) 1 P2L))

theorem exD_ok : exOK 12 exD tgt = true := by decide +kernel
theorem good_P : goodB P0L = true ∧ goodB P1L = true ∧ goodB P2L = true := by decide +kernel
theorem good_c : gdB cy = true ∧ gdB (cy + 32 ^ 11) = true ∧ gdB (cy + 2 * 32 ^ 11) = true := by decide +kernel
theorem top_P : (P0L.all fun t => Nat.blt t.1 (32 ^ 11)) = true ∧ (P1L.all fun t => Nat.blt t.1 (32 ^ 11)) = true ∧
    (P2L.all fun t => Nat.blt t.1 (32 ^ 11)) = true := by decide +kernel

lemma mev_append (u : List ℝ) (t : ℝ) : ∀ c, c < 32 ^ u.length → mev (u ++ [t]) c = mev u c := by
  induction u with
  | nil => intro c h; have : c = 0 := by simpa using h
           subst this; simp [mev]
  | cons v vs ih =>
    intro c h
    have h' : c / 32 < 32 ^ vs.length := by
      rw [List.length_cons, pow_succ] at h; exact Nat.div_lt_of_lt_mul (by omega)
    simp only [List.cons_append, mev, ih _ h']

lemma ev_append (u : List ℝ) (t : ℝ) (p : SP) (h : (p.all fun s => Nat.blt s.1 (32 ^ u.length)) = true) :
    ev (u ++ [t]) p = ev u p := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have h1 : s.1 < 32 ^ u.length := Nat.le_of_ble_eq_true h.1
    simp only [ev, ih h.2, mev_append u t _ h1]

theorem shift_eq (l0 l1 l2 y0 y1 y2 b0 b1 b2 k0 k1 t : ℝ) :
    DR (y0 * l0) (y1 * l1) (y2 * l2) (y0 * (b0 + t)) (y1 * (b1 + t)) (y2 * (b2 + t)) (y0 * (k0 + t)) (y1 * (k1 + t))
      (y2 * t) y0 y1 y2 = (y0 * y1 * y2) ^ 2 * (ev [l0, l1, l2, y0, y1, y2, b0, b1, b2, k0, k1] P0L
        + t * ev [l0, l1, l2, y0, y1, y2, b0, b1, b2, k0, k1] P1L
        + t ^ 2 * ev [l0, l1, l2, y0, y1, y2, b0, b1, b2, k0, k1] P2L) := by
  have h := exOK_sound (u := [l0, l1, l2, y0, y1, y2, b0, b1, b2, k0, k1, t]) (by simp) exD_ok
  have e : Ex.re [l0, l1, l2, y0, y1, y2, b0, b1, b2, k0, k1, t] exD =
    DR (y0 * l0) (y1 * l1) (y2 * l2) (y0 * (b0 + t)) (y1 * (b1 + t)) (y2 * (b2 + t)) (y0 * (k0 + t)) (y1 * (k1 + t))
      (y2 * t) y0 y1 y2 := rfl
  rw [← e, h, tgt, ev_addP, ev_addP,
    ev_shift _ _ _ (Gd_of_gdB (by simp) good_c.1) _ (good_of_goodB (by simp) _ good_P.1),
    ev_shift _ _ _ (Gd_of_gdB (by simp) good_c.2.1) _ (good_of_goodB (by simp) _ good_P.2.1),
    ev_shift _ _ _ (Gd_of_gdB (by simp) good_c.2.2) _ (good_of_goodB (by simp) _ good_P.2.2)]
  have f0 := ev_append [l0, l1, l2, y0, y1, y2, b0, b1, b2, k0, k1] t P0L top_P.1
  have f1 := ev_append [l0, l1, l2, y0, y1, y2, b0, b1, b2, k0, k1] t P1L top_P.2.1
  have f2 := ev_append [l0, l1, l2, y0, y1, y2, b0, b1, b2, k0, k1] t P2L top_P.2.2
  simp only [List.cons_append, List.nil_append] at f0 f1 f2
  rw [f0, f1, f2]
  have m0 : mev [l0, l1, l2, y0, y1, y2, b0, b1, b2, k0, k1, t] cy = (y0 * y1 * y2) ^ 2 := by
    norm_num [mev, cy]; ring
  have m1 : mev [l0, l1, l2, y0, y1, y2, b0, b1, b2, k0, k1, t] (cy + 32 ^ 11) = (y0 * y1 * y2) ^ 2 * t := by
    norm_num [mev, cy]; ring
  have m2 : mev [l0, l1, l2, y0, y1, y2, b0, b1, b2, k0, k1, t] (cy + 2 * 32 ^ 11) = (y0 * y1 * y2) ^ 2 * t ^ 2 := by
    norm_num [mev, cy]; ring
  rw [m0, m1, m2]; push_cast; ring

/-! ## Symmetries -/

/-- `D₀` at the variables `s 0, …, s 11`. -/
def exS (s : List ℕ) : Ex :=
  let v := fun i => Ex.v (s.getD i 0)
  DG (.n 2) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11)
def exSub (s : List ℕ) : Ex := exS [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] - exS s

theorem sym_ok1 : exOK 12 (exSub [1, 2, 0, 4, 5, 3, 7, 8, 6, 10, 11, 9]) [] = true := by decide +kernel
theorem sym_ok2 : exOK 12 (exSub [0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11]) [] = true := by decide +kernel

theorem DR_cyc (a0 a1 a2 b0 b1 b2 c0 c1 c2 y0 y1 y2 : ℝ) :
    DR a0 a1 a2 b0 b1 b2 c0 c1 c2 y0 y1 y2 = DR a1 a2 a0 b1 b2 b0 c1 c2 c0 y1 y2 y0 := by
  have h := exOK_sound (u := [a0, a1, a2, b0, b1, b2, c0, c1, c2, y0, y1, y2]) (by simp) sym_ok1
  exact sub_eq_zero.1 h
theorem DR_bc (a0 a1 a2 b0 b1 b2 c0 c1 c2 y0 y1 y2 : ℝ) :
    DR a0 a1 a2 b0 b1 b2 c0 c1 c2 y0 y1 y2 = DR a0 a1 a2 c0 c1 c2 b0 b1 b2 y0 y1 y2 := by
  have h := exOK_sound (u := [a0, a1, a2, b0, b1, b2, c0, c1, c2, y0, y1, y2]) (by simp) sym_ok2
  exact sub_eq_zero.1 h

/-! ## The mirror image of `P₀` -/

def mir : List SP := [1, 0, 2, 4, 3, 5, 7, 6, 8, 10, 9].map fun i => [(32 ^ i, 1)]
theorem mir_ok : (match subL mir P0L with | some l => zeroB (addP (sumT 8 l) (smul (-1) P0L)) | none => false) = true := by
  decide +kernel

theorem P0_mirror (l0 l1 l2 y0 y1 y2 b0 b1 b2 k0 k1 : ℝ) : ev [l1, l0, l2, y1, y0, y2, b1, b0, b2, k1, k0] P0L =
    ev [l0, l1, l2, y0, y1, y2, b0, b1, b2, k0, k1] P0L := by
  have h := mir_ok
  cases hs : subL mir P0L with
  | none => simp [hs] at h
  | some l =>
    simp only [hs] at h
    have h0 := ev_zero [l0, l1, l2, y0, y1, y2, b0, b1, b2, k0, k1] _ h
    rw [ev_addP, ev_smul, ev_sumT, ev_subL (by simp) mir P0L l hs] at h0
    have e : mir.map (ev [l0, l1, l2, y0, y1, y2, b0, b1, b2, k0, k1]) = [l1, l0, l2, y1, y0, y2, b1, b0, b2, k1, k0] := by
      norm_num [mir, ev, mev]
    rw [e] at h0; push_cast at h0; linarith

/-! ## From a certificate to an inequality -/

theorem check_case {P : SP} {idx : List (List ℕ)} {N : ℕ} {bs : List Blk} (h : check P (idx.map sqs) N bs = true)
    (hb : ∀ l ∈ idx, ∀ j ∈ l, j < 11) (w : List ℝ) (hl : w.length = 11) (hw : ∀ x ∈ w, 0 ≤ x) :
    0 ≤ ev (idx.map fun l => (l.map fun j => w.getD j 0).sum) P := by
  have h1 := check_sound h (w.map Real.sqrt) (by simp [hl])
  have key : ∀ j < 11, mev (w.map Real.sqrt) (2 * 32 ^ j) = w.getD j 0 := by
    intro j hj
    have g : Gd (w.map Real.sqrt) (32 ^ j) := by
      have : ∀ j < 11, gdB (32 ^ j) = true := by decide
      exact Gd_of_gdB (by simp [hl]) (this j hj)
    have hj' : j < w.length := by omega
    rw [two_mul, mev_add _ _ _ g g, mev_var _ _ (by simpa using hj')]
    rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getD_eq_getElem _ _ hj', List.getElem_map]
    exact Real.mul_self_sqrt (hw _ (List.getElem_mem hj'))
  have key2 : ∀ l : List ℕ, (∀ j ∈ l, j < 11) → ev (w.map Real.sqrt) (sqs l) = (l.map fun j => w.getD j 0).sum := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons j l ih =>
      intro hl'
      rw [sqs, ev_addP, ih fun i hi => hl' i (List.mem_cons_of_mem _ hi)]
      simp [ev, key j (hl' j List.mem_cons_self)]
  have e : (idx.map sqs).map (ev (w.map Real.sqrt)) = idx.map fun l => (l.map fun j => w.getD j 0).sum := by
    rw [List.map_map]
    exact List.map_congr_left fun l hl' => key2 l (hb l hl')
  rwa [e] at h1

end CoverFour.Certificate
