import CoverFour.Meaning.Amplitudes

/-!
# The finite checks on the empty list: F0, F1, F2 for 0, 1, 2 special vertices
-/

open Finset

set_option maxRecDepth 100000
namespace CoverFour.Automaton
open En Formulas

section
variable {R : Type*} [CommRing R]

/-! ## Splitting a monomial in `u + xz x` -/

def W8 : List ℕ := [0, 1, 3, 9, 4, 10, 12, 13]
/-- The ways to split the set `c`: (code in the weights of the special vertex, code in the rest). -/
def sp2 (c : ℕ) : List (ℕ × ℕ) :=
  (W8.filter fun d => Nat.ble (d % 3) (c % 3) && (Nat.ble (d / 3 % 3) (c / 3 % 3) && Nat.ble (d / 9) (c / 9))).map fun d => (3 * d, c - d)
theorem sp2_W8 : ∀ c ∈ W8, ∀ s ∈ sp2 c, s.2 ∈ W8 := by decide +kernel
theorem sp2_eq (u : Fin 3 → R) (x : Fin 5 → R) : ∀ c ∈ W8, m3v (u + xz (w4 x)) c = ((sp2 c).map fun s => mon x s.1 * m3v u s.2).sum := by
  have e0 : sp2 0 = [(0, 0)] := by decide +kernel
  have e1 : sp2 1 = [(0, 1), (3, 0)] := by decide +kernel
  have e3 : sp2 3 = [(0, 3), (9, 0)] := by decide +kernel
  have e9 : sp2 9 = [(0, 9), (27, 0)] := by decide +kernel
  have e4 : sp2 4 = [(0, 4), (3, 3), (9, 1), (12, 0)] := by decide +kernel
  have e10 : sp2 10 = [(0, 10), (3, 9), (27, 1), (30, 0)] := by decide +kernel
  have e12 : sp2 12 = [(0, 12), (9, 9), (27, 3), (36, 0)] := by decide +kernel
  have e13 : sp2 13 = [(0, 13), (3, 12), (9, 10), (27, 4), (12, 9), (30, 3), (36, 1), (39, 0)] := by decide +kernel
  have h1 : xz (w4 x) 0 = x 1 := rfl
  have h2 : xz (w4 x) 1 = x 2 := rfl
  have h3 : xz (w4 x) 2 = x 3 := rfl
  intro c hc
  simp only [W8, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [e0]; simp [m3v, mon, dg, Fin.prod_univ_five]
  · rw [e1]; simp [m3v, mon, dg, Fin.prod_univ_five, h1]
  · rw [e3]; simp [m3v, mon, dg, Fin.prod_univ_five, h2]
  · rw [e9]; simp [m3v, mon, dg, Fin.prod_univ_five, h3]
  · rw [e4]; simp [m3v, mon, dg, Fin.prod_univ_five, h1, h2]; ring
  · rw [e10]; simp [m3v, mon, dg, Fin.prod_univ_five, h1, h3]; ring
  · rw [e12]; simp [m3v, mon, dg, Fin.prod_univ_five, h2, h3]; ring
  · rw [e13]; simp [m3v, mon, dg, Fin.prod_univ_five, h1, h2, h3]; ring
theorem m3v_y (y : Fin 3 → R) : ∀ c ∈ W8, m3v y c = mon (yv y) c := by
  intro c hc
  simp only [W8, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m3v, mon, dg, yv, Fin.prod_univ_five]

/-- The lists of the amplitudes use the codes `W8` only. -/
def in8 (L : List (Bool × ℕ)) : Prop := ∀ q ∈ L, q.2 ∈ W8
theorem in8_append {L M : List (Bool × ℕ)} (h : in8 L) (h' : in8 M) : in8 (L ++ M) := fun q hq =>
  (List.mem_append.mp hq).elim (h q) (h' q)
theorem in8_ng {L : List (Bool × ℕ)} (h : in8 L) : in8 (ng L) := fun q hq => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact h p hp
theorem in8_wlB : ∀ a b c d e f, ∀ q ∈ wlB a b c d e f, q.2 ∈ W8 := by decide +kernel
theorem in8_wl (a : ℕ) (O : List ℕ) : in8 (wl a O) := by
  unfold wl; split_ifs
  · intro q hq; simp at hq
  · exact in8_wlB _ _ _ _ _ _
theorem in8_L0 (a j : ℕ) : in8 (L0 a j) := by
  unfold L0; split_ifs
  · exact in8_wl _ _
  · intro q hq; simp at hq
theorem in8_D1 (a j p q : ℕ) : in8 (D1 a j p q) := by
  unfold D1; split_ifs
  · exact in8_wl _ _
  · intro q hq; simp at hq
theorem in8_D2 (a j p q p' q' : ℕ) : in8 (D2 a j p q p' q') := by
  unfold D2; split_ifs
  · exact in8_wl _ _
  · intro q hq; simp at hq
theorem in8_L1 (a j p q : ℕ) : in8 (L1 a j p q) := in8_append (in8_D1 _ _ _ _) (in8_ng (in8_D1 _ _ _ _))
theorem in8_L2 (a j p q p' q' : ℕ) : in8 (L2 a j p q p' q') := by
  unfold L2
  repeat first | apply in8_append | apply in8_ng | exact in8_D2 _ _ _ _ _ _

/-! ## The edge sets in the order of the tables -/

def ixL : List Ix := [.inl 0, .inl 1, .inl 2, .inl 3, .inr (0, 1), .inr (0, 2), .inr (0, 3), .inr (1, 2), .inr (1, 3), .inr (2, 3)]
def ix (k : ℕ) : Ix := ixL.getD k (.inl 0)
/-- `lin` as a list: (code of the factor, ends of the path at the special vertex). -/
def linL (k : ℕ) : List (ℕ × Fin 4 × Fin 4) :=
  ([[(1, 0, 0), (3, 0, 1), (9, 0, 2), (27, 0, 3)], [(1, 1, 0), (3, 1, 1), (9, 1, 2), (27, 1, 3)], [(1, 2, 0), (3, 2, 1), (9, 2, 2), (27, 2, 3)],
    [(1, 3, 0), (3, 3, 1), (9, 3, 2), (27, 3, 3)], [(0, 0, 1)], [(0, 0, 2)], [(0, 0, 3)], [(0, 1, 2)], [(0, 1, 3)], [(0, 2, 3)]] :
      List (List (ℕ × Fin 4 × Fin 4))).getD k []
theorem lin_eq (x : Fin 5 → R) {k : ℕ} (hk : k < 10) (f : Fin 4 → Fin 4 → R) :
    lin (w4 x) (ix k) f = ((linL k).map fun r => mon x r.1 * f r.2.1 r.2.2).sum := by
  have m0 : mon x 0 = 1 := mon_zero x
  have m1 : mon x 1 = w4 x 0 := by simp [mon, dg, Fin.prod_univ_five, w4]
  have m3 : mon x 3 = w4 x 1 := by simp [mon, dg, Fin.prod_univ_five, w4]
  have m9 : mon x 9 = w4 x 2 := by simp [mon, dg, Fin.prod_univ_five, w4]
  have m27 : mon x 27 = w4 x 3 := by simp [mon, dg, Fin.prod_univ_five, w4]
  interval_cases k <;>
    simp only [lin, ix, ixL, linL, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      m0, m1, m3, m9, m27, Fin.sum_univ_four, one_mul, add_zero] <;> ring
/-- No carry when the factor of `lin` is multiplied in. -/
theorem lin_nc : ∀ k < 10, ∀ r ∈ linL k, ∀ c ∈ W8, ∀ s ∈ sp2 c, ∀ i, dg (r.1 + s.1) i = dg r.1 i + dg s.1 i := by decide +kernel

/-! ## F0 -/

theorem ev_map {α : Type*} (m : ℕ → ℕ → ℕ → R) (g : α → List Tm) (l : List α) : ev m (l.flatMap g) = (l.map fun a => ev m (g a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ev_append, ih]; rfl
/-- The value of a row whose targets do not matter. -/
theorem ev_row (z : Fin 5 → R) (r : List En) : ev (fun c _ _ => mon z c) (r.map fun e => (e.s, e.c, 0, 0)) = rowv z r fun _ => 1 := by
  induction r with
  | nil => rfl
  | cons e r ih => rw [List.map_cons, ev_cons, ih, rowv_cons, En.val_eq]; simp [tv]
theorem evW_ev (y : Fin 3 → R) (L : List (Bool × ℕ)) (h : in8 L) : evW y L = ev (fun c _ _ => mon (yv y) c) (L.map fun q => (q.1, q.2, 0, 0)) := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    rw [List.map_cons, ev_cons, ← ih fun p hp => h p (List.mem_cons_of_mem _ hp)]
    simp [evW, tv, m3v_y y _ (h q List.mem_cons_self)]

theorem ckF0 : ((List.range 52).all fun a => (List.range 3).all fun j =>
    bal ((((yB0.getD j []).getD a []).map fun e => (e.s, e.c, 0, 0))) ((L0 a j).map fun q => (q.1, q.2, 0, 0))) = true := by decide +kernel
theorem F0 (y : Fin 3 → R) {a : ℕ} (ha : a < 52) (j : Fin 3) : gy 0 y a j = am0 y j (lab a) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ckF0 a (List.mem_range.mpr ha)) j (List.mem_range.mpr j.isLt)
  have h2 := ev_eq (fun c _ _ => mon (yv y) c) h
  rw [ev_row, ← evW_ev y _ (in8_L0 a j), ← am0_eq y ha j] at h2
  exact h2

/-! ## F1 -/

/-- The terms of a list `L` in the weights `y + xz x`, times the factor `r`. -/
def ex1 (r : ℕ) (L : List (Bool × ℕ)) : List Tm := L.flatMap fun q => (sp2 q.2).map fun s => (q.1, r + s.1, s.2, 0)
theorem ev_ex1 (y : Fin 3 → R) (x : Fin 5 → R) {k : ℕ} (hk : k < 10) {r : ℕ × Fin 4 × Fin 4} (hr : r ∈ linL k) (L : List (Bool × ℕ)) (h : in8 L) :
    ev (fun c d _ => mon x c * (mon (yv y) d * 1)) (ex1 r.1 L) = mon x r.1 * evW (y + xz (w4 x)) L := by
  rw [ex1, ev_map, evW, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun q hq => ?_
  have hc := h q hq
  rw [sp2_eq y x _ hc, ev, List.map_map, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  simp only [Function.comp, tv]
  rw [mon_add x (lin_nc k hk r hr _ hc s hs), m3v_y y _ (sp2_W8 _ hc s hs)]; ring
def F1L (k a j : ℕ) : List Tm := (linL k).flatMap fun r => ex1 r.1 (L1 a j r.2.1 r.2.2)
theorem ckF1 : ((List.range 10).all fun k => (List.range 52).all fun a => (List.range 3).all fun j =>
    bal (cmp ((sp0.getD k []).getD a []) (yB1.getD j [])) (F1L k a j)) = true := by decide +kernel
theorem F1 (y : Fin 3 → R) (x : Fin 5 → R) {k a : ℕ} (hk : k < 10) (ha : a < 52) (j : Fin 3) :
    sum1 x (sp0.getD k []) a (fun c => gy 1 y c j) = lin (w4 x) (ix k) fun p q => am1 (y + xz (w4 x)) j p q (lab a) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ckF1 k (List.mem_range.mpr hk)) a (List.mem_range.mpr ha)) j
    (List.mem_range.mpr j.isLt)
  have h2 := ev_eq (fun c d _ => mon x c * (mon (yv y) d * 1)) h
  rw [ev_cmp x (yv y) (fun _ => 1), F1L, ev_map] at h2
  rw [lin_eq x hk]
  refine h2.trans (congrArg List.sum (List.map_congr_left fun r hr => ?_))
  rw [ev_ex1 y x hk hr _ (in8_L1 _ _ _ _), am1_eq _ ha]

/-! ## F2 -/

/-- The terms of a list `L` in the weights `y + xz x + xz v`, times the factors `r` and `r'`. -/
def ex2 (r r' : ℕ) (L : List (Bool × ℕ)) : List Tm :=
  L.flatMap fun q => (sp2 q.2).flatMap fun s => (sp2 s.2).map fun t => (q.1, r + s.1, r' + t.1, t.2)
theorem ev_ex2 (y : Fin 3 → R) (x v : Fin 5 → R) {k k' : ℕ} (hk : k < 10) (hk' : k' < 10) {r r' : ℕ × Fin 4 × Fin 4} (hr : r ∈ linL k)
    (hr' : r' ∈ linL k') (L : List (Bool × ℕ)) (h : in8 L) :
    ev (fun c d e => mon x c * (mon v d * mon (yv y) e)) (ex2 r.1 r'.1 L) = mon x r.1 * (mon v r'.1 * evW (y + xz (w4 x) + xz (w4 v)) L) := by
  rw [ex2, ev_map, evW, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun q hq => ?_
  have hc := h q hq
  rw [show y + xz (w4 x) + xz (w4 v) = (y + xz (w4 v)) + xz (w4 x) by ring, sp2_eq _ x _ hc, ev_map, ← List.sum_map_mul_left,
    ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  have hc' := sp2_W8 _ hc s hs
  rw [sp2_eq y v _ hc', ev, List.map_map, ← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  simp only [Function.comp, tv]
  rw [mon_add x (lin_nc k hk r hr _ hc s hs), mon_add v (lin_nc k' hk' r' hr' _ hc' t ht), m3v_y y _ (sp2_W8 _ hc' t ht)]; ring
def F2L (k k' a j : ℕ) : List Tm := (linL k).flatMap fun r => (linL k').flatMap fun r' => ex2 r.1 r'.1 (L2 a j r.2.1 r.2.2 r'.2.1 r'.2.2)
/-- Three tables in a row, the last with a single target. -/
def cmp3 (r : List En) (T T' : Tb) : List Tm :=
  r.flatMap fun e => (T.getD e.t []).flatMap fun e' => (T'.getD e'.t []).map fun e'' => (xor e.s (xor e'.s e''.s), e.c, e'.c, e''.c)
theorem ev_cmp3 (x v z : Fin 5 → R) (r : List En) (T T' : Tb) :
    ev (fun c d e => mon x c * (mon v d * mon z e)) (cmp3 r T T') = rowv x r fun t => sum1 v T t fun t' => sum1 z T' t' fun _ => 1 := by
  rw [cmp3, ev_map, rowv]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  rw [ev_map, sum1_row, rowv, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun e' _ => ?_
  rw [ev, List.map_map, sum1_row, rowv, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun e'' _ => ?_
  simp only [Function.comp, tv, sg_xor, En.val_eq]; ring
/-- The check for the edge set `k` at the first special vertex. -/
def chF2 (k : ℕ) : Bool := (List.range 10).all fun k' => (List.range 52).all fun a => (List.range 3).all fun j =>
  bal (cmp3 ((sp0.getD k []).getD a []) (sp1.getD k' []) (yB2.getD j [])) (F2L k k' a j)

end
end CoverFour.Automaton
