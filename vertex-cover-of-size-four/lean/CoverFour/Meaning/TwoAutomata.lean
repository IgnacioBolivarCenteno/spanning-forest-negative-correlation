import CoverFour.Meaning.Defect

/-!
# The automata of (I1) and (I2) are systems; their values

`semR_of`, `semZ_of`: the two statements of `PathIdentities/Reduction.lean` from the chain of `E3` for the functional `g3 y`.
-/

open Finset

set_option maxRecDepth 100000
namespace CoverFour.Automaton
open En Formulas

section
variable {R : Type*} [CommRing R]

theorem k3s_S (x : Fin 5 → R) {t : ℕ} (ht : t < 56) (f : ℕ → R) : sum1 x k3S t f = sum1 x k3s t f := by
  have h : eqN 56 (fun t => k3S.getD t []) (fun t => k3s.getD t []) = true := by decide +kernel
  rw [sum1_row, sum1_row, eqN_eq h t ht]
theorem in3_d0 (x : Fin 5 → R) (D : St R) (a b : ℕ) : in3 x D a b = d0 a * d0 b * sum1 x [k30] 0 fun t => D 3 t 0 := by
  unfold in3 d0
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
theorem P1_ix (x : Fin 5 → R) (D : ℕ → ℕ → R) (a b : ℕ) :
    (∑ s : Ix, co (w4 x) s * sum1 x (spt0 s) a fun a' => sum1 x (spt0 s) b fun b' => D a' b') = P1 x D a b :=
  (sum10 x fun k => o2 (sp0.getD k []) (sp0.getD k []) x x D a b).symm
theorem P2_ix (x : Fin 5 → R) (D : ℕ → ℕ → R) (a b : ℕ) :
    (∑ s : Ix, co (w4 x) s * sum1 x (spt1 s) a fun a' => sum1 x (spt1 s) b fun b' => D a' b') = P2 x D a b :=
  (sum10 x fun k => o2 (sp1.getD k []) (sp1.getD k []) x x D a b).symm

/-- Matrices of `Rb` and of `Zf p * q 1`. -/
def cR : Fin 5 → Fin 5 → R := ![![0, 1, 0, 0, -1], ![1, 2, 1, 1, 0], ![0, 1, 0, 1, 0], ![0, 1, 1, 0, 0], ![-1, 0, 0, 0, 0]]
def cZ : Fin 5 → Fin 5 → R := fun _ q => ![0, 1, 0, 0, 0] q
theorem Rb_bil (p q : Fin 5 → R) : Rb p q = bil cR p q := by simp [Rb, bil, cR, Fin.sum_univ_five]; ring
theorem Zf_bil (p q : Fin 5 → R) : Zf p * q 1 = bil cZ p q := by simp [Zf, bil, cZ, Fin.sum_univ_five]; ring

theorem ini0 {a b : ℕ} (ha : a < 52) (hb : b < 52) (κ : R) (y : Fin 3 → R) (c : Fin 5 → Fin 5 → R) :
    bil c (py y a) (py y b) + κ * Gy y (gy 0 y a) (gy 0 y b) = H0 κ y c (lab a) (lab b) := by
  rw [H0, show py y a = fun k => cl y k (lab a) from funext fun k => py_cl y a ha k, show py y b = fun k => cl y k (lab b) from
    funext fun k => py_cl y b hb k, show gy 0 y a = fun j => am0 y j (lab a) from funext fun j => F0 y ha j,
    show gy 0 y b = fun j => am0 y j (lab b) from funext fun j => F0 y hb j]

theorem sysR (y : Fin 3 → R) : Sys id (run blR (ini tmR y)) (H0 (-2) y cR) (H1 (-2) y) (H2 (-2) y) where
  r0 z l a b := by rw [run_cons, opR0, in3_d0, P1_ix]; rfl
  r1 z l a b := by rw [run_cons, opR1, P2_ix]; rfl
  r2 z l a b := by rw [run_cons, opR2]; rfl
  r3 z l t ht := by rw [run_cons, opR3 _ _ ht, k3s_S z ht, pow_two]; rfl
  e0 a ha b hb := by rw [run_nil, iniR0, Rb_bil, ← ini0 ha hb]; ring
  e1 x a ha b hb := by
    rw [← P1_nil _ y x ha hb]; congr 1; funext a b; exact iniR1 y a b
  e2 x v a ha b hb := by
    rw [← P2_nil _ y x v ha hb]; congr 2; funext a b; exact iniR2 y a b
  e3 t ht := by rw [run_nil, iniR3, g3_low y t ht, mul_zero]
  at0 z F a ha := C0 z F a ha

theorem sysZ (y : Fin 3 → R) : Sys nog (run blZ (ini tmZ y)) (H0 (-1) y cZ) (H1 (-1) y) (H2 (-1) y) where
  r0 z l a b := by rw [run_cons, opZ0, in3_d0, P1_ix]; rfl
  r1 z l a b := by rw [run_cons, opZ1, P2_ix]; rfl
  r2 z l a b := by rw [run_cons, opZ2]; rfl
  r3 z l t ht := by rw [run_cons, opZ3 _ _ ht, k3s_S z ht]; rfl
  e0 a ha b hb := by rw [run_nil, iniZ0, Zf_bil, ← ini0 ha hb]; ring
  e1 x a ha b hb := by
    rw [← P1_nil _ y x ha hb]; congr 1; funext a b; rw [run_nil, iniZ1]; ring
  e2 x v a ha b hb := by
    rw [← P2_nil _ y x v ha hb]; congr 2; funext a b; rw [run_nil, iniZ2]; ring
  e3 t ht := by rw [run_nil, iniZ3, g3_low y t ht, neg_zero]
  at0 z F a ha := C0 z F a ha

theorem ee3_mul (κ : R) (f : ℕ → R) (u v w : Fin 5 → R) : ee3 (fun t => κ * f t) u v w = κ * ee3 f u v w := by
  simp only [ee3, sum1_mul]
theorem nog_Iv {N : ℕ} (x : Fin N → Fin 4 → R) (m : Fin N → R) (u : Fin N) : nog (Iv x m u) = Iv x 0 u :=
  Fin.update_snoc_last (α := fun _ => R) (x := m u) (p := x u) (z := 0)

/-- What is asked from the chain of `E3`. -/
def ChainE3 (y : Fin 3 → R) : Prop := ∀ u v w : Fin 5 → R, ee3 (g3 y) u v w = E3 ![w4 u, w4 v, w4 w] y

theorem semR_of {y : Fin 3 → R} (hE : ChainE3 y) {N : ℕ} (x : Fin N → Fin 4 → R) (m : Fin N → R) :
    run blR (ini tmR y) (rest x ∅ m) 0 0 0 = 2 * (Rf (PS x y m) - Ker x y m m) := by
  have hf : f3 (run blR (ini tmR y)) = fun t => -2 * g3 y t := funext fun t => iniR3 y t
  rw [(sysR y).value (-2) y x (m := m) (m' := m) (fun _ => rfl) (fun u v w => by rw [hf, ee3_mul, hE]), ← Rb_bil, Rb_self]; ring
theorem semZ_of {y : Fin 3 → R} (hE : ChainE3 y) {N : ℕ} (x : Fin N → Fin 4 → R) (m : Fin N → R) :
    run blZ (ini tmZ y) (rest x ∅ m) 0 0 0 = Zf (PS x y 0) * PS x y m 1 - Ker x y 0 m := by
  have hf : f3 (run blZ (ini tmZ y)) = fun t => -1 * g3 y t := funext fun t => by
    rw [show f3 (run blZ (ini tmZ y)) t = ini tmZ y 3 t 0 from rfl, iniZ3]; ring
  rw [(sysZ y).value (-1) y x (m := m) (m' := 0) (nog_Iv x m) (fun u v w => by rw [hf, ee3_mul, hE]), ← Zf_bil]; ring
end
end CoverFour.Automaton
