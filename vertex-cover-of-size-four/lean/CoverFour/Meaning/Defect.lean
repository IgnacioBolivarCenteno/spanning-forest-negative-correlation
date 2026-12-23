import CoverFour.Meaning.TwoSpecial

/-!
# The run of the automaton is the defect of the identity

Generic in a map `n` on outside vertices (first copy), a bilinear form `c` (the part `R`) and the factor `κ` of the kernel:
`n = id, κ = -2` gives (I1), `n = nog, κ = -1` gives (I2). The only hypothesis is the chain of `E3` (`hE`).
-/

open Finset

set_option maxRecDepth 100000
namespace CoverFour.Automaton
open En Formulas

section
variable {R : Type*} [CommRing R]

/-! ## Sums over edge sets -/

theorem mon_cos (x : Fin 5 → R) : mon x (cos.getD 0 0) = w4 x 0 ∧ mon x (cos.getD 1 0) = w4 x 1 ∧ mon x (cos.getD 2 0) = w4 x 2 ∧
    mon x (cos.getD 3 0) = w4 x 3 ∧ mon x (cos.getD 4 0) = w4 x 0 * w4 x 1 ∧ mon x (cos.getD 5 0) = w4 x 0 * w4 x 2 ∧
    mon x (cos.getD 6 0) = w4 x 0 * w4 x 3 ∧ mon x (cos.getD 7 0) = w4 x 1 * w4 x 2 ∧ mon x (cos.getD 8 0) = w4 x 1 * w4 x 3 ∧
    mon x (cos.getD 9 0) = w4 x 2 * w4 x 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [mon, cos, dg, Fin.prod_univ_five, w4]
theorem sum10 (x : Fin 5 → R) (f : ℕ → R) : ((List.range 10).map fun k => mon x (cos.getD k 0) * f k).sum = ∑ s : Ix, co (w4 x) s * f (ixk s) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := mon_cos x
  rw [sum_ix, show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, add_zero]
theorem ix_ixk : ∀ s : Ix, ixk s < 10 → ix (ixk s) = s := by decide +kernel
theorem co_out (x : Fin 4 → R) (s : Ix) (h : ¬ ixk s < 10) : co x s = 0 := by
  have : ∀ s : Ix, ¬ ixk s < 10 → ∃ i j, s = .inr (i, j) ∧ ¬ i < j := by decide +kernel
  obtain ⟨i, j, rfl, hij⟩ := this s h
  simp [co, hij]
theorem sum10' (x : Fin 5 → R) (H : Ix → R) : ((List.range 10).map fun k => mon x (cos.getD k 0) * H (ix k)).sum = ∑ s : Ix, co (w4 x) s * H s := by
  rw [sum10 x fun k => H (ix k)]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : ixk s < 10
  · rw [ix_ixk s h]
  · rw [co_out _ s h]; ring

/-! ## The functionals on the empty list -/

variable (κ : R) (y : Fin 3 → R)
def ps1 (x : Fin 5 → R) (s : Ix) (μ : Lb) (j : Fin 3) : R := lin (w4 x) s fun p q => am1 (y + xz (w4 x)) j p q μ
def ps2 (x v : Fin 5 → R) (s t : Ix) (μ : Lb) (j : Fin 3) : R :=
  lin (w4 x) s fun p q => lin (w4 v) t fun p' q' => am2 (y + xz (w4 x) + xz (w4 v)) j p q p' q' μ
def H0 (c : Fin 5 → Fin 5 → R) (μ μ' : Lb) : R :=
  bil c (fun k => cl y k μ) (fun k => cl y k μ') + κ * Gy y (fun j => am0 y j μ) (fun j => am0 y j μ')
def H1 (x : Fin 5 → R) (μ μ' : Lb) : R := ∑ s : Ix, co (w4 x) s * (κ * Gy y (ps1 y x s μ) (ps1 y x s μ'))
def H2 (x v : Fin 5 → R) (μ μ' : Lb) : R :=
  ∑ s : Ix, co (w4 x) s * ∑ t : Ix, co (w4 v) t * (κ * Gy y (ps2 y x v s t μ) (ps2 y x v s t μ'))

theorem o2_Gy (S T : Tb) (x x' : Fin 5 → R) (f g : ℕ → Fin 3 → R) (a b : ℕ) :
    o2 S T x x' (fun a b => κ * Gy y (f a) (g b)) a b = κ * Gy y (fun i => sum1 x S a fun t => f t i) (fun j => sum1 x' T b fun t => g t j) := by
  rw [o2_mul]; simp only [Gy_bil]; rw [o2_bil]
theorem P1_nil (x : Fin 5 → R) {a b : ℕ} (ha : a < 52) (hb : b < 52) :
    P1 x (fun a b => κ * Gy y (gy 1 y a) (gy 1 y b)) a b = H1 κ y x (lab a) (lab b) := by
  rw [H1, ← sum10' x fun s => κ * Gy y (ps1 y x s (lab a)) (ps1 y x s (lab b)), P1]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  have hk' := List.mem_range.mp hk
  rw [o2_Gy]
  simp only [F1 y x hk' ha, F1 y x hk' hb]; rfl
theorem P2_nil (x v : Fin 5 → R) {a b : ℕ} (ha : a < 52) (hb : b < 52) :
    P1 x (P2 v fun a b => κ * Gy y (gy 2 y a) (gy 2 y b)) a b = H2 κ y x v (lab a) (lab b) := by
  have e : (P2 v fun a b => κ * Gy y (gy 2 y a) (gy 2 y b)) = fun a b => ((List.range 10).map fun k' => mon v (cos.getD k' 0) *
      (κ * Gy y (fun j => sum1 v (sp1.getD k' []) a fun d => gy 2 y d j) (fun j => sum1 v (sp1.getD k' []) b fun d => gy 2 y d j))).sum := by
    funext a b
    simp only [P2, o2_Gy]
  rw [e, H2, ← sum10' x fun s => ∑ t : Ix, co (w4 v) t * (κ * Gy y (ps2 y x v s t (lab a)) (ps2 y x v s t (lab b))), P1]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  have hk1 := List.mem_range.mp hk
  rw [o2_lsum, ← sum10' v fun t => κ * Gy y (ps2 y x v (ix k) t (lab a)) (ps2 y x v (ix k) t (lab b))]
  congr 2
  refine List.map_congr_left fun k' hk' => ?_
  have hk2 := List.mem_range.mp hk'
  rw [o2_mul, o2_Gy]
  simp only [F2 y x v hk1 hk2 ha, F2 y x v hk1 hk2 hb]; rfl
theorem g3_low (t : ℕ) (ht : t < 47) : g3 y t = 0 := by
  have h : ((List.range 47).all fun t => (y3.getD t []).isEmpty) = true := by decide +kernel
  have h1 := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  rw [List.isEmpty_iff] at h1
  rw [g3, sum1_row, h1]; rfl

/-! ## Linearity of the ordinary vertices -/

theorem fat_mul (L : List (Fin 5 → R)) (c : R) (F : Lb → R) (l : Lb) : L.foldr att (fun μ => c * F μ) l = c * L.foldr att F l := by
  induction L generalizing l with
  | nil => rfl
  | cons z L ih =>
    rw [List.foldr_cons, show L.foldr att (fun μ => c * F μ) = fun l => c * L.foldr att F l from funext ih, att_mul]; rfl
theorem fat_sum {ι : Type*} (L : List (Fin 5 → R)) (s : Finset ι) (F : ι → Lb → R) (l : Lb) :
    L.foldr att (fun μ => ∑ i ∈ s, F i μ) l = ∑ i ∈ s, L.foldr att (F i) l := by
  induction L generalizing l with
  | nil => rfl
  | cons z L ih =>
    rw [List.foldr_cons, show L.foldr att (fun μ => ∑ i ∈ s, F i μ) = fun l => ∑ i ∈ s, L.foldr att (F i) l from funext ih, att_sum]; rfl
theorem fat_lin (L : List (Fin 5 → R)) (x : Fin 4 → R) (s : Ix) (F : Fin 4 → Fin 4 → Lb → R) (l : Lb) :
    L.foldr att (fun μ => lin x s fun a b => F a b μ) l = lin x s fun a b => L.foldr att (F a b) l := by
  cases s with
  | inl i => simp only [lin, fat_sum, fat_mul]
  | inr p => rfl
variable (n : (Fin 5 → R) → Fin 5 → R)
theorem Bo_sum {ι : Type*} (L : List (Fin 5 → R)) (s : Finset ι) (F : ι → Lb → Lb → R) (l l' : Lb) :
    Bo (Ao n) L (fun μ μ' => ∑ i ∈ s, F i μ μ') l l' = ∑ i ∈ s, Bo (Ao n) L (F i) l l' := by
  induction L generalizing l l' with
  | nil => rfl
  | cons z L ih =>
    rw [Bo_cons, show Bo (Ao n) L (fun μ μ' => ∑ i ∈ s, F i μ μ') = fun l l' => ∑ i ∈ s, Bo (Ao n) L (F i) l l' from
      funext fun l => funext fun l' => ih l l', A2_apply]
    simp only [att_sum]; rfl
theorem Bo_mul (L : List (Fin 5 → R)) (c : R) (F : Lb → Lb → R) (l l' : Lb) :
    Bo (Ao n) L (fun μ μ' => c * F μ μ') l l' = c * Bo (Ao n) L F l l' := by
  induction L generalizing l l' with
  | nil => rfl
  | cons z L ih =>
    rw [Bo_cons, show Bo (Ao n) L (fun μ μ' => c * F μ μ') = fun l l' => c * Bo (Ao n) L F l l' from
      funext fun l => funext fun l' => ih l l', A2_apply]
    simp only [att_mul]; rfl
theorem Bo_Gy (L : List (Fin 5 → R)) (f g : Lb → Fin 3 → R) (l l' : Lb) :
    Bo (Ao n) L (fun μ μ' => κ * Gy y (f μ) (g μ')) l l' =
      κ * Gy y (fun i => (L.map n).foldr att (fun μ => f μ i) l) (fun j => L.foldr att (fun μ => g μ j) l') := by
  rw [Bo_mul]; simp only [Gy_bil]; rw [Bo_bil]

theorem sum_app2 {ι : Type*} (s : Finset ι) (F : ι → Lb → Lb → R) (l l' : Lb) : (∑ i ∈ s, F i) l l' = ∑ i ∈ s, F i l l' := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, Pi.add_apply, Pi.add_apply, ih]

/-! ## From the lists to `Ker` -/

variable {N : ℕ} (x : Fin N → Fin 4 → R) (m m' : Fin N → R)
/-- The outside vertices with their masses. -/
def Iv (u : Fin N) : Fin 5 → R := Fin.snoc (x u) (m u)
theorem w4_Iv (u : Fin N) : w4 (Iv x m u) = x u := by funext i; simp [w4, Iv]
theorem rst_Iv (X : Finset (Fin N)) : rst (Iv x m) X = rest x X m := rfl
theorem map_Iv (h : ∀ u, n (Iv x m u) = Iv x m' u) (X : Finset (Fin N)) : (rst (Iv x m) X).map n = rest x X m' := by
  simp only [rst, List.map_map, rest]
  exact List.map_congr_left fun u _ => h u

variable {n m m'}
theorem K0_eq (h : ∀ u, n (Iv x m u) = Iv x m' u) (c : Fin 5 → Fin 5 → R) :
    Bo (Ao n) (rst (Iv x m) ∅) (H0 κ y c) id id = bil c (PS x y m') (PS x y m) + κ * K0 x y m' m := by
  have e : H0 κ y c = (fun μ μ' => bil c (fun k => cl y k μ) (fun k => cl y k μ')) +
      fun μ μ' => κ * Gy y (fun j => am0 y j μ) (fun j => am0 y j μ') := rfl
  rw [e, Bo_add, Pi.add_apply, Pi.add_apply, Bo_bil c n _ (fun μ k => cl y k μ) (fun μ k => cl y k μ),
    Bo_Gy κ y n _ (fun μ j => am0 y j μ) (fun μ j => am0 y j μ), map_Iv n x m m' h, rst_Iv]
  rfl
theorem K1_eq (h : ∀ u, n (Iv x m u) = Iv x m' u) :
    S1 (Ao n) (H1 κ y) (rst (Iv x m) ∅) id id = κ * K1 x y m' m := by
  rw [← sum_S1, sum_app2, K1, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have e : H1 κ y (Iv x m u) = fun μ μ' => ∑ s : Ix, co (x u) s * (κ * Gy y (ps1 y (Iv x m u) s μ) (ps1 y (Iv x m u) s μ')) := by
    funext μ μ'; rw [H1, w4_Iv]
  rw [e, Bo_sum, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [Bo_mul, Bo_Gy, map_Iv n x m m' h, rst_Iv]
  simp only [ps1, w4_Iv, fat_lin]
  rw [mul_left_comm]; rfl
theorem K2_eq (h : ∀ u, n (Iv x m u) = Iv x m' u) :
    S2 (Ao n) (H2 κ y) (rst (Iv x m) ∅) id id = κ * K2 x y m' m := by
  rw [← sum_S2, sum_app2, K2, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_app2, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  split_ifs
  · have e : H2 κ y (Iv x m u) (Iv x m v) = fun μ μ' => ∑ s : Ix, ∑ t : Ix, co (x u) s * co (x v) t *
        (κ * Gy y (ps2 y (Iv x m u) (Iv x m v) s t μ) (ps2 y (Iv x m u) (Iv x m v) s t μ')) := by
      funext μ μ'; rw [H2, w4_Iv, w4_Iv]
      simp only [mul_sum, mul_assoc]
    rw [e, Bo_sum, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [Bo_sum, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [Bo_mul, Bo_Gy, map_Iv n x m m' h, rst_Iv]
    simp only [ps2, w4_Iv, fat_lin]
    rw [mul_left_comm]; rfl
  · simp
theorem sw_Iv (u : Fin N) : sw (Iv x m u) = 1 + ∑ i, x u i + m u := by
  have h1 : Iv x m u (Fin.last 4) = m u := Fin.snoc_last (α := fun _ => R) (m u) (x u)
  have h2 : ∀ i : Fin 4, Iv x m u i.castSucc = x u i := fun i => Fin.snoc_castSucc (α := fun _ => R) (m u) (x u) i
  rw [sw, Fin.sum_univ_castSucc, h1]; simp only [h2]; ring
theorem prod_rst (f : (Fin 5 → R) → R) (X : Finset (Fin N)) : ((rst (Iv x m) X).map f).prod = ∏ u ∈ univ \ X, f (Iv x m u) := by
  rw [rst, List.map_map]
  have e : (univ \ X : Finset (Fin N)) = ((List.finRange N).filter (· ∉ X)).toFinset := by ext u; simp
  rw [e, List.prod_toFinset _ ((List.nodup_finRange N).filter _)]; rfl
theorem K3_eq (h : ∀ u, n (Iv x m u) = Iv x m' u) (f : ℕ → R)
    (hE : ∀ u v w : Fin 5 → R, ee3 f u v w = κ * E3 ![w4 u, w4 v, w4 w] y) :
    S3 (ml n) (ee3 f) (rst (Iv x m) ∅) = κ * K3 x y m' m := by
  rw [← sum_S3, K3, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  split_ifs
  · rw [Bo_ml, prod_rst, hE, w4_Iv, w4_Iv, w4_Iv, ell, ell]
    simp only [h, sw_Iv, prod_mul_distrib]; ring
  · simp

theorem lab_zero : lab 0 = id := by funext i; revert i; decide +kernel

/-- The value of a system with these functionals. -/
theorem Sys.value {V : List (Fin 5 → R) → St R} {c : Fin 5 → Fin 5 → R} (hs : Sys n V (H0 κ y c) (H1 κ y) (H2 κ y))
    (h : ∀ u, n (Iv x m u) = Iv x m' u) (hE : ∀ u v w : Fin 5 → R, ee3 (f3 V) u v w = κ * E3 ![w4 u, w4 v, w4 w] y) :
    V (rest x ∅ m) 0 0 0 = bil c (PS x y m') (PS x y m) + κ * Ker x y m' m := by
  have h1 := hs.main (rst (Iv x m) ∅) 0 (by norm_num) 0 (by norm_num)
  rw [rst_Iv] at h1
  rw [h1, ← rst_Iv, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, lab_zero, K0_eq κ y x h, K1_eq κ y x h, K2_eq κ y x h,
    K3_eq κ y x h _ hE, Ker]
  simp only [d0, ite_true]; ring
end
end CoverFour.Automaton
