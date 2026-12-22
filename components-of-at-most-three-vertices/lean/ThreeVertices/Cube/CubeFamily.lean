import ThreeVertices.Cube.EdgeRemoval
import ThreeVertices.Cube.LinesInTheCube

/-! # The cube family: polynomial, degree, zeros, sides (step 15 of `README.md`) -/

open KGW KGW.PS

namespace Three.CubeAux

set_option maxRecDepth 20000

/-! ## Polynomial functions -/

abbrev V3 := Fin 3 → ℝ

def IsP (f : V3 → ℝ) : Prop := ∃ p : MvPolynomial (Fin 3) ℝ, ∀ x, f x = MvPolynomial.eval x p

theorem IsP.const (c : ℝ) : IsP fun _ => c := ⟨MvPolynomial.C c, fun x => by simp⟩
theorem IsP.co (i : Fin 3) : IsP fun x => x i := ⟨MvPolynomial.X i, fun x => by simp⟩
theorem IsP.add {f g : V3 → ℝ} (hf : IsP f) (hg : IsP g) : IsP fun x => f x + g x := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg; exact ⟨p + q, fun x => by simp [hp, hq]⟩
theorem IsP.mul {f g : V3 → ℝ} (hf : IsP f) (hg : IsP g) : IsP fun x => f x * g x := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg; exact ⟨p * q, fun x => by simp [hp, hq]⟩
theorem IsP.sub {f g : V3 → ℝ} (hf : IsP f) (hg : IsP g) : IsP fun x => f x - g x := by
  obtain ⟨p, hp⟩ := hf; obtain ⟨q, hq⟩ := hg; exact ⟨p - q, fun x => by simp [hp, hq]⟩
theorem IsP.neg {f : V3 → ℝ} (hf : IsP f) : IsP fun x => - f x := by
  obtain ⟨p, hp⟩ := hf; exact ⟨-p, fun x => by simp [hp]⟩
theorem IsP.pow {f : V3 → ℝ} (hf : IsP f) (n : ℕ) : IsP fun x => f x ^ n := by
  obtain ⟨p, hp⟩ := hf; exact ⟨p ^ n, fun x => by simp [hp]⟩

theorem IsP.cont {f : V3 → ℝ} (hf : IsP f) : Continuous f := by
  obtain ⟨p, hp⟩ := hf
  have : f = fun x => MvPolynomial.eval x p := funext hp
  rw [this]; exact MvPolynomial.continuous_eval p

macro "isp" : tactic => `(tactic| repeat first
  | exact IsP.const _
  | refine IsP.add ?_ ?_
  | refine IsP.sub ?_ ?_
  | refine IsP.mul ?_ ?_
  | refine IsP.pow ?_ _
  | refine IsP.neg ?_
  | exact IsP.co _
  | assumption)

theorem IsP.PhiP {Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3 : V3 → ℝ} (i1 : IsP Z) (i2 : IsP p01) (i3 : IsP p02)
    (i4 : IsP p03) (i5 : IsP p12) (i6 : IsP p13) (i7 : IsP p23) (i8 : IsP h0) (i9 : IsP h1) (i10 : IsP h2)
    (i11 : IsP h3) (i12 : IsP l1) (i13 : IsP l2) (i14 : IsP l3) :
    IsP fun x => KGW.PS.PhiP (Z x) (p01 x) (p02 x) (p03 x) (p12 x) (p13 x) (p23 x) (h0 x) (h1 x) (h2 x) (h3 x)
      (l1 x) (l2 x) (l3 x) := by
  unfold KGW.PS.PhiP
  isp

theorem IsP.Ph {T : V3 → Tab} (h : ∀ k, IsP fun x => T x k) : IsP fun x => Ph (T x) := by
  unfold KGW.PS.Ph
  have a0 := h 0; have a1 := h 1; have a2 := h 2; have a3 := h 3; have a4 := h 4; have a5 := h 5; have a6 := h 6
  have a7 := h 7; have a8 := h 8; have a9 := h 9; have a10 := h 10; have a11 := h 11; have a12 := h 12
  have a13 := h 13; have a14 := h 14
  have bZt : IsP fun x => Zt (T x) := by simp only [Zt_eq]; isp
  have bP01 : IsP fun x => P01 (T x) := by simp only [P01]; isp
  have bP02 : IsP fun x => P02 (T x) := by simp only [P02]; isp
  have bP03 : IsP fun x => P03 (T x) := by simp only [P03]; isp
  have bP12 : IsP fun x => P12 (T x) := by simp only [P12]; isp
  have bP13 : IsP fun x => P13 (T x) := by simp only [P13]; isp
  have bP23 : IsP fun x => P23 (T x) := by simp only [P23]; isp
  have bH0 : IsP fun x => H0 (T x) := by simp only [H0]; isp
  have bH1 : IsP fun x => H1 (T x) := by simp only [H1]; isp
  have bH2 : IsP fun x => H2 (T x) := by simp only [H2]; isp
  have bH3 : IsP fun x => H3 (T x) := by simp only [H3]; isp
  have bWt : IsP fun x => Wt (T x) := by simp only [Wt]; isp
  have bF1 : IsP fun x => F1 (T x) := by simp only [F1]; isp
  have bF2 : IsP fun x => F2 (T x) := by simp only [F2]; isp
  have bF3 : IsP fun x => F3 (T x) := by simp only [F3]; isp
  have bL1 : IsP fun x => L1 (T x) := by simp only [L1]; isp
  have bL2 : IsP fun x => L2 (T x) := by simp only [L2]; isp
  have bL3 : IsP fun x => L3 (T x) := by simp only [L3]; isp
  exact IsP.PhiP bZt bP01 bP02 bP03 bP12 bP13 bP23 bH0 bH1 bH2 bH3 bL1 bL2 bL3

theorem IsP.run {U L : Type*} [DecidableEq L] (t : Fin 4 → U) (es : List (U × U × (V3 → ℝ))) :
    (∀ e ∈ es, IsP e.2.2) → ∀ (l : U → L) k, IsP fun x => run t (es.map fun e => (e.1, e.2.1, e.2.2 x)) l k := by
  induction es with
  | nil => intro _ l k; exact IsP.const _
  | cons e es ih =>
    intro h l k
    have ih' := ih fun e he => h e (List.mem_cons_of_mem _ he)
    have h0 := h e List.mem_cons_self
    simp only [List.map_cons, Three.run]
    by_cases c : l e.1 = l e.2.1
    · simp only [c, ite_true]; exact (ih' l k).add (IsP.const 0)
    · simp only [c, ite_false]; exact (ih' l k).add (h0.mul (ih' _ k))

theorem CT_isP (U s2 s3 r c : V3) (k : Fin 15) : IsP fun y => CT U s2 s3 r (c + y) k := by
  have := IsP.run (L := Fin 7) TT [((4 : Fin 7), (5 : Fin 7), fun _ => r 2), (4, 6, fun _ => r 1), (5, 6, fun _ => r 0),
    (3, 4, fun _ => s3 0), (3, 5, fun _ => s3 1), (3, 6, fun _ => s3 2),
    (2, 4, fun _ => s2 0), (2, 5, fun _ => s2 1), (2, 6, fun _ => s2 2),
    (1, 4, fun y => U 0 * (1 - (c 0 + y 0))), (1, 5, fun y => U 1 * (1 - (c 1 + y 1))),
    (1, 6, fun y => U 2 * (1 - (c 2 + y 2))),
    (0, 4, fun y => U 0 * (c 0 + y 0)), (0, 5, fun y => U 1 * (c 1 + y 1)), (0, 6, fun y => U 2 * (c 2 + y 2))]
    (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only <;> isp) id k
  exact this

theorem CT_cont (U s2 s3 r : V3) : Continuous (CT U s2 s3 r) := by
  refine continuous_pi fun k => ?_
  have := (CT_isP U s2 s3 r 0 k).cont
  simpa using this

/-! ## Exchange of 0 and 1 -/

theorem dec_swap : ∀ m : Fin 4 → Fin 4, ∀ k : Fin 15,
    (patl id m = k ↔ patl id (m ∘ (![1, 0, 2, 3] : Fin 4 → Fin 4)) = patl id (rep k ∘ (Equiv.swap (0 : Fin 4) 1).symm)) := by
  decide +kernel

theorem run_permT {U L : Type*} [DecidableEq L] (t : Fin 4 → U) (es : List (U × U × ℝ)) : ∀ l : U → L,
    run t es l = permT (Equiv.swap 0 1) (run (t ∘ (![1, 0, 2, 3] : Fin 4 → Fin 4)) es l) := by
  induction es with
  | nil =>
    intro l
    obtain ⟨m, hm⟩ := exists_rep (l ∘ t)
    have h1 : patl t l = patl id m := (patl_comp t l).trans (patl_ker hm)
    have h2 : patl (t ∘ (![1, 0, 2, 3] : Fin 4 → Fin 4)) l = patl id (m ∘ (![1, 0, 2, 3] : Fin 4 → Fin 4)) :=
      (patl_comp _ l).trans (patl_ker fun i j => hm _ _)
    funext k
    simp only [permT, run, h1, h2]
    exact if_congr (dec_swap m k) rfl rfl
  | cons e es ih =>
    obtain ⟨x, y, c⟩ := e
    intro l; funext k
    simp only [run, permT]
    rw [ih l, ih (mergeL l x y)]; rfl

theorem CT_swap (U s2 s3 r x : V3) : CT U s2 s3 r (1 - x) = permT (Equiv.swap 0 1) (CT U s2 s3 r x) := by
  have hφ : Function.Injective (![1, 0, 2, 3, 4, 5, 6] : Fin 7 → Fin 7) := by decide
  let s : V3 → Fin 3 → Fin 4 → ℝ := fun x i => ![U i * x i, U i * (1 - x i), s2 i, s3 i]
  have h := run_id_map hφ TT (PTedges (s x) r)
  have e0 : (![1, 0, 2, 3, 4, 5, 6] : Fin 7 → Fin 7) ∘ TT = TT ∘ (![1, 0, 2, 3] : Fin 4 → Fin 4) := by decide
  have h2 := run_permT TT (PTedges (s (1 - x)) r) (id : Fin 7 → Fin 7)
  have p : (PTedges (s (1 - x)) r).Perm ((PTedges (s x) r).map fun e : E7 => ((![1, 0, 2, 3, 4, 5, 6] : Fin 7 → Fin 7) e.1,
      (![1, 0, 2, 3, 4, 5, 6] : Fin 7 → Fin 7) e.2.1, e.2.2)) := by
    have q : ∀ i, U i * (1 - x i) = U i * (1 - x) i := fun i => rfl
    have q' : ∀ i, U i * x i = U i * (1 - (1 - x) i) := fun i => by simp
    have e : (PTedges (s x) r).map (fun e : E7 => ((![1, 0, 2, 3, 4, 5, 6] : Fin 7 → Fin 7) e.1,
      (![1, 0, 2, 3, 4, 5, 6] : Fin 7 → Fin 7) e.2.1, e.2.2)) =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 9, 10, 11].map (fun n => (PTedges (s (1 - x)) r).getD n (0, 0, 0)) := by
      simp [PTedges, s]
    rw [e]
    exact perm_idx (fun n => (PTedges (s (1 - x)) r).getD n (0, 0, 0))
      (a := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]) (by decide)
  have h3 : CT U s2 s3 r (1 - x) = run TT (PTedges (s (1 - x)) r) id := rfl
  have h4 : CT U s2 s3 r x = run TT (PTedges (s x) r) id := rfl
  rw [h3, h2, h4, ← h, e0, run_perm _ p]

/-! ## Entry 14 -/

theorem run_nonneg {U L : Type*} [DecidableEq L] (t : Fin 4 → U) (es : List (U × U × ℝ)) : (∀ e ∈ es, 0 ≤ e.2.2) →
    ∀ (l : U → L) k, 0 ≤ run t es l k ∧ run t [] l k ≤ run t es l k := by
  induction es with
  | nil => intro _ l k; refine ⟨?_, le_rfl⟩; simp only [run]; split_ifs <;> norm_num
  | cons e es ih =>
    intro h l k
    have ih' := ih fun e he => h e (List.mem_cons_of_mem _ he)
    have h0 := h e List.mem_cons_self
    obtain ⟨x, y, c⟩ := e
    have h1 : 0 ≤ (if l x = l y then 0 else c * run t es (mergeL l x y) k) := by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg h0 (ih' _ k).1
    have h2 := ih' l k
    refine ⟨?_, ?_⟩
    · show 0 ≤ run t es l k + _
      linarith [h2.1]
    · show _ ≤ run t es l k + _
      linarith [h2.2]

theorem PT_pos (s : Fin 3 → Fin 4 → ℝ) (r : V3) (hs : ∀ i a, 0 ≤ s i a) (hr : ∀ i, 0 ≤ r i) : 0 < PT s r 14 := by
  have h := (run_nonneg TT (PTedges s r) (by
      intro e he
      simp only [PTedges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact hr _ | exact hs _ _)
      (id : Fin 7 → Fin 7) 14).2
  have p : patl TT (id : Fin 7 → Fin 7) = 14 := by decide
  have h' : run TT [] (id : Fin 7 → Fin 7) 14 = 1 := by rw [run_nil, p]; simp [ind]
  rw [h'] at h
  exact lt_of_lt_of_le one_pos h

theorem CT_14_const (U s2 s3 r x : V3) : CT U s2 s3 r x 14 = CT U s2 s3 r (fun i => 1 / 2 + 0 * (x i - 1 / 2)) 14 := by
  obtain ⟨R, W, S, c, hR, hW, -, h⟩ := CT_line U s2 s3 r (fun i => x i - 1 / 2)
  have r14 := hR 14 (by decide)
  have w14 := hW.2.2.2.2.2.2
  have e : ∀ n : ℝ, (n ^ 2 • R + n • W + S + (n ^ 2 * c) • JJ) 14 = S 14 := by
    intro n
    have j14 : JJ 14 = 0 := rfl
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, r14, w14, j14, mul_zero, zero_add, add_zero]
  have e1 := (congrFun (h 1) 14).trans (e 1)
  have e0 := (congrFun (h 0) 14).trans (e 0)
  have a1 : (fun i => 1 / 2 + 1 * (x i - 1 / 2)) = x := by funext i; ring
  beta_reduce at e1 e0
  rw [a1] at e1
  exact e1.trans e0.symm

theorem CT_half_pos (U s2 s3 r y : V3) (hU : ∀ i, 0 < U i) (h2 : ∀ i, 0 ≤ s2 i) (h3 : ∀ i, 0 ≤ s3 i) (hr : ∀ i, 0 ≤ r i)
    (y0 : ∀ i, 0 ≤ y i) (y1 : ∀ i, y i ≤ 1) : 0 < CT U s2 s3 r y 14 := by
  have h := PT_pos (fun i => ![U i * y i, U i * (1 - y i), s2 i, s3 i]) r (fun i a => by
    have p1 : 0 ≤ U i * y i := mul_nonneg (hU i).le (y0 i)
    have p2 : 0 ≤ U i * (1 - y i) := mul_nonneg (hU i).le (sub_nonneg.2 (y1 i))
    fin_cases a
    · exact p1
    · exact p2
    · exact h2 i
    · exact h3 i) hr
  unfold CT; exact h

theorem CT_14 (U s2 s3 r : V3) (hU : ∀ i, 0 < U i) (h2 : ∀ i, 0 ≤ s2 i) (h3 : ∀ i, 0 ≤ s3 i) (hr : ∀ i, 0 ≤ r i)
    (x : V3) : 0 < CT U s2 s3 r x 14 := by
  rw [CT_14_const]
  exact CT_half_pos U s2 s3 r _ hU h2 h3 hr (fun i => by norm_num) (fun i => by norm_num)

/-! ## The terminal 0 near `x = 0` and near `q_i` -/

/-- Everything except the edges at 0. -/
def as1 (U s2 s3 r x : V3) : List (Fin 7 × Fin 7 × ℝ) :=
  bgc s2 s3 r ++ [(1, 4, U 0 * (1 - x 0)), (1, 5, U 1 * (1 - x 1)), (1, 6, U 2 * (1 - x 2))]

theorem as1_iso (U s2 s3 r x : V3) : ∀ e ∈ as1 U s2 s3 r x, ∀ l, Iso l → Iso (mergeL l e.1 e.2.1) := by
  intro e he l hl
  refine hl.merge ?_ ?_ <;> (simp only [as1, bgc, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
                             rcases he with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl <;> (dsimp only; decide))

theorem CT_as1 (U s2 s3 r x : V3) : CT U s2 s3 r x =
    lift (as1 U s2 s3 r x) (run TT [(0, 4, U 0 * x 0), (0, 5, U 1 * x 1), (0, 6, U 2 * x 2)]) id := by
  rw [← run_append]; rfl

theorem iso0_CT0 (U s2 s3 r : V3) : iso0 (CT U s2 s3 r 0) = CT U s2 s3 r 0 := by
  rw [CT_as1, iso0_lift]
  refine lift_congr _ Iso (as1_iso U s2 s3 r 0) _ _ (fun l hl => ?_) id (fun u hu => hu)
  simp only [Pi.zero_apply, mul_zero, run_zero]
  exact iso_A hl

theorem iso0_one {l : Fin 7 → Fin 7} (h : Iso l) (v : Fin 7) (hv : v ≠ 0) : iso0 (run TT [(0, v, -1)] l) = 0 := by
  have e : run TT [(0, v, -1)] l = ind (patl TT l) + (-1 : ℝ) • ind (patl TT (mergeL l 0 v)) := by
    funext k
    have := h v hv
    have h' : ¬ l 0 = l v := fun e => this e.symm
    simp [run, h', ind]
    split_ifs <;> simp
  have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide); have h4 := h v hv
  have e2 : iso0 (ind (patl TT (mergeL l 0 v))) = ind (patl TT l) := by
    apply iso0_patl
    · intro j hj; fin_cases j <;> simp [TT] at hj ⊢
      · exact fun e => h1 e.symm
      · exact fun e => h2 e.symm
      · exact fun e => h3 e.symm
    · intro i j hi hj
      rw [mergeL_eq]
      fin_cases i <;> fin_cases j <;> simp [TT] at hi hj ⊢ <;> grind
  rw [e, iso0_add, iso0_smul, e2, iso_A h]
  simp

theorem iso0_CTq (U s2 s3 r : V3) (hU : ∀ i, 0 < U i) (i : Fin 3) : iso0 (CT U s2 s3 r (qpt U i)) = 0 := by
  rw [CT_as1, iso0_lift]
  have z : lift (as1 U s2 s3 r (qpt U i)) (fun _ => (0 : Tab)) (id : Fin 7 → Fin 7) = 0 := by
    have := lift_smul (as1 U s2 s3 r (qpt U i)) 0 (fun _ => (0 : Tab)) (id : Fin 7 → Fin 7)
    simpa using this.symm
  rw [← z]
  refine lift_congr _ Iso (as1_iso U s2 s3 r _) _ _ (fun l hl => ?_) id (fun u hu => hu)
  have u0 := (hU 0).ne'; have u1 := (hU 1).ne'; have u2 := (hU 2).ne'
  have q0 : ∀ j, U j * (-1 / U j) = -1 := fun j => by have := (hU j).ne'; field_simp
  fin_cases i
  · have e : run TT [(0, 4, U 0 * qpt U 0 0), (0, 5, U 1 * qpt U 0 1), (0, 6, U 2 * qpt U 0 2)] l = run TT [(0, 4, -1)] l := by
      simp only [qpt, ite_true, q0, show ¬ (1 : Fin 3) = 0 by decide, show ¬ (2 : Fin 3) = 0 by decide, ite_false, mul_zero]
      rw [run_swap, run_zero, run_swap, run_zero]
    exact (congrArg iso0 e).trans (iso0_one hl 4 (by decide))
  · have e : run TT [(0, 4, U 0 * qpt U 1 0), (0, 5, U 1 * qpt U 1 1), (0, 6, U 2 * qpt U 1 2)] l = run TT [(0, 5, -1)] l := by
      simp only [qpt, ite_true, q0, show ¬ (0 : Fin 3) = 1 by decide, show ¬ (2 : Fin 3) = 1 by decide, ite_false, mul_zero]
      rw [run_zero, run_swap, run_zero]
    exact (congrArg iso0 e).trans (iso0_one hl 5 (by decide))
  · have e : run TT [(0, 4, U 0 * qpt U 2 0), (0, 5, U 1 * qpt U 2 1), (0, 6, U 2 * qpt U 2 2)] l = run TT [(0, 6, -1)] l := by
      simp only [qpt, ite_true, q0, show ¬ (0 : Fin 3) = 2 by decide, show ¬ (1 : Fin 3) = 2 by decide, ite_false, mul_zero]
      rw [run_zero, run_zero]
    exact (congrArg iso0 e).trans (iso0_one hl 6 (by decide))

theorem cube_side (h_sum : sum_nonneg_st) (h_perm : perm_st) : cube_side_st := by
  intro U s2 s3 r hU h2 h3 hr
  refine ⟨CT_cont U s2 s3 r, CT_14 U s2 s3 r hU h2 h3 hr, fun i => ?_⟩
  have key : ¬ Good (CT U s2 s3 r (qpt U i)) := by
    intro hg
    have h1 := h_sum _ hg
    have h4 := hg.1
    have h5 := congrFun (iso0_CTq U s2 s3 r hU i) 14
    have h6 : iso0 (CT U s2 s3 r (qpt U i)) 14 = CT U s2 s3 r (qpt U i) 4 + CT U s2 s3 r (qpt U i) 7
      + CT U s2 s3 r (qpt U i) 11 + CT U s2 s3 r (qpt U i) 14 := rfl
    rw [h6] at h5
    simp only [Pi.zero_apply] at h5
    linarith
  refine ⟨key, fun hg => key ?_⟩
  rw [CT_swap] at hg
  exact (h_perm _ _).2.1 hg

/-! ## Order of vanishing -/

theorem IsP.bound {f : V3 → ℝ} (hf : IsP f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : V3, (∀ i, |x i| ≤ 1) → |f x - f 0| ≤ M * ∑ i, |x i| := by
  obtain ⟨p, hp⟩ := hf
  simp only [hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, le_rfl, fun x _ => by simp⟩
  | add p q ihp ihq =>
    obtain ⟨M, hM, h⟩ := ihp
    obtain ⟨N, hN, h'⟩ := ihq
    refine ⟨M + N, by positivity, fun x hx => ?_⟩
    have a := h x hx; have b := h' x hx
    simp only [map_add]
    calc _ = |(MvPolynomial.eval x p - MvPolynomial.eval 0 p) + (MvPolynomial.eval x q - MvPolynomial.eval 0 q)| := by
            congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add a b)
  | mul_X p i ihp =>
    obtain ⟨M, hM, h⟩ := ihp
    refine ⟨|MvPolynomial.eval 0 p| + 3 * M, by positivity, fun x hx => ?_⟩
    have a := h x hx
    have s3 : ∑ i, |x i| ≤ 3 := by rw [Fin.sum_univ_three]; linarith [hx 0, hx 1, hx 2]
    have b : |MvPolynomial.eval x p| ≤ |MvPolynomial.eval 0 p| + 3 * M := by
      have : MvPolynomial.eval x p = MvPolynomial.eval 0 p + (MvPolynomial.eval x p - MvPolynomial.eval 0 p) := by ring
      rw [this]
      refine (abs_add_le _ _).trans (add_le_add le_rfl (a.trans ?_))
      nlinarith
    have c : |x i| ≤ ∑ i, |x i| := Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
    simp only [map_mul, MvPolynomial.eval_X, Pi.zero_apply, mul_zero, sub_zero, abs_mul]
    exact mul_le_mul b c (abs_nonneg _) (by positivity)

theorem Ph_bound (B : ℝ) (hB : 0 ≤ B) : ∃ K : ℝ, 0 ≤ K ∧ ∀ T : Tab, (∀ k, |T k| ≤ B) → |Ph T| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Tab) B).exists_bound_of_continuousOn continuous_Ph.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun T hT => ?_⟩
  refine le_trans ?_ (le_max_left _ _)
  have := hK T (by rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB]; exact hT)
  simpa using this

theorem IsP.iso {T : V3 → Tab} (h : ∀ k, IsP fun x => T x k) (k : Fin 15) : IsP fun x => iso0 (T x) k := by
  have a0 := h 0; have a1 := h 1; have a2 := h 2; have a3 := h 3; have a4 := h 4; have a5 := h 5; have a6 := h 6
  have a7 := h 7; have a8 := h 8; have a9 := h 9; have a10 := h 10; have a11 := h 11; have a12 := h 12
  have a13 := h 13; have a14 := h 14
  fin_cases k <;> simp [iso0] <;> isp

theorem iso_iso (T : Tab) : iso0 (iso0 T) = iso0 T := by
  funext k; fin_cases k <;> simp [iso0]

theorem finite_bound {f : Fin 15 → V3 → ℝ} (h : ∀ k, IsP (f k)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ∀ x : V3, (∀ i, |x i| ≤ 1) →
    |f k x - f k 0| ≤ M * ∑ i, |x i| ∧ |f k x| ≤ M := by
  choose M hM h1 using fun k => (h k).bound
  refine ⟨∑ k, (|f k 0| + 3 * M k), Finset.sum_nonneg fun k _ => by have := hM k; positivity, fun k x hx => ?_⟩
  have s0 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have s3 : ∑ i, |x i| ≤ 3 := by rw [Fin.sum_univ_three]; linarith [hx 0, hx 1, hx 2]
  have c : |f k 0| + 3 * M k ≤ ∑ k, (|f k 0| + 3 * M k) :=
    Finset.single_le_sum (f := fun k => |f k 0| + 3 * M k) (fun j _ => by have := hM j; positivity) (Finset.mem_univ k)
  have a := h1 k x hx
  have := hM k
  refine ⟨a.trans (mul_le_mul_of_nonneg_right (le_trans ?_ c) s0), le_trans ?_ c⟩
  · linarith [abs_nonneg (f k 0)]
  · have e : f k x = f k 0 + (f k x - f k 0) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add le_rfl (a.trans ?_))
    nlinarith

theorem order_three (h_iso : iso_scale_st) {T : V3 → Tab} (h : ∀ k, IsP fun x => T x k) (h0 : iso0 (T 0) = T 0) :
    ∃ K : ℝ, ∀ x : V3, (∀ i, |x i| ≤ 1) → |Ph (T x)| ≤ K * (∑ i, |x i|) ^ 3 := by
  obtain ⟨M, hM, hE⟩ := finite_bound (IsP.iso h)
  obtain ⟨N, hN, hD⟩ := finite_bound (f := fun k x => T x k - iso0 (T x) k) (fun k => (h k).sub (IsP.iso h k))
  obtain ⟨K, hK, hP⟩ := Ph_bound (M + N) (by positivity)
  refine ⟨K, fun x hx => ?_⟩
  set d := ∑ i, |x i| with hd
  have d0 : 0 ≤ d := Finset.sum_nonneg fun i _ => abs_nonneg _
  have b : ∀ k, |T x k - iso0 (T x) k| ≤ N * d := by
    intro k; have := (hD k x hx).1; rw [h0] at this; simpa using this
  rcases d0.eq_or_lt with e | dp
  · have : T x = iso0 (T x) := by
      funext k; have := b k; rw [← e, mul_zero] at this
      exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
    have h1 := h_iso (T x) 1 0
    have h2 : (1:ℝ) • iso0 (T x) + (0:ℝ) • (T x - iso0 (T x)) = T x := by rw [one_smul, zero_smul, add_zero, ← this]
    rw [h2] at h1
    rw [h1, ← e]; simp
  · let T' := iso0 (T x) + d⁻¹ • (T x - iso0 (T x))
    have i1 : iso0 (T x - iso0 (T x)) = 0 := by
      have := isoL.map_sub (T x) (iso0 (T x))
      simp only [isoL_apply, iso_iso, sub_self] at this; exact this
    have i2 : iso0 T' = iso0 (T x) := by simp only [T', iso0_add, iso0_smul, i1, iso_iso, smul_zero, add_zero]
    have h1 := h_iso T' 1 d
    have h2 : (1:ℝ) • iso0 T' + d • (T' - iso0 T') = T x := by
      rw [i2]; simp only [T']; rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ dp.ne']; simp
    rw [h2] at h1
    have h3 : |Ph T'| ≤ K := by
      apply hP; intro k
      simp only [T', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans (add_le_add (hE k x hx).2 ?_)
      rw [abs_mul, abs_of_pos (inv_pos.2 dp), inv_mul_le_iff₀ dp, mul_comm d]; exact b k
    rw [h1, one_pow, one_mul, abs_mul, abs_of_pos (pow_pos dp 3), mul_comm]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)

theorem order_two (h_iso : iso_scale_st) {T : V3 → Tab} (h : ∀ k, IsP fun x => T x k) (h0 : iso0 (T 0) = 0) :
    ∃ K : ℝ, ∀ x : V3, (∀ i, |x i| ≤ 1) → |Ph (T x)| ≤ K * (∑ i, |x i|) ^ 2 := by
  obtain ⟨M, hM, hE⟩ := finite_bound (IsP.iso h)
  obtain ⟨N, hN, hD⟩ := finite_bound (f := fun k x => T x k - iso0 (T x) k) (fun k => (h k).sub (IsP.iso h k))
  obtain ⟨K, hK, hP⟩ := Ph_bound (M + N) (by positivity)
  refine ⟨K, fun x hx => ?_⟩
  set d := ∑ i, |x i| with hd
  have d0 : 0 ≤ d := Finset.sum_nonneg fun i _ => abs_nonneg _
  have b : ∀ k, |iso0 (T x) k| ≤ M * d := by
    intro k; have := (hE k x hx).1; rw [h0] at this; simpa using this
  rcases d0.eq_or_lt with e | dp
  · have : iso0 (T x) = 0 := by
      funext k; have := b k; rw [← e, mul_zero] at this
      exact abs_nonpos_iff.1 this
    have h1 := h_iso (T x) 0 1
    have h2 : (0:ℝ) • iso0 (T x) + (1:ℝ) • (T x - iso0 (T x)) = T x := by rw [one_smul, zero_smul, zero_add, this, sub_zero]
    rw [h2] at h1
    rw [h1, ← e]; simp
  · let T' := d⁻¹ • iso0 (T x) + (T x - iso0 (T x))
    have i1 : iso0 (T x - iso0 (T x)) = 0 := by
      have := isoL.map_sub (T x) (iso0 (T x))
      simp only [isoL_apply, iso_iso, sub_self] at this; exact this
    have i2 : iso0 T' = d⁻¹ • iso0 (T x) := by simp only [T', iso0_add, iso0_smul, i1, iso_iso, add_zero]
    have h1 := h_iso T' d 1
    have h2 : d • iso0 T' + (1:ℝ) • (T' - iso0 T') = T x := by
      rw [i2]; simp only [T']; rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ dp.ne']; simp
    rw [h2] at h1
    have h3 : |Ph T'| ≤ K := by
      apply hP; intro k
      simp only [T', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ (hD k x hx).2)
      rw [abs_mul, abs_of_pos (inv_pos.2 dp), inv_mul_le_iff₀ dp, mul_comm d]; exact b k
    rw [h1, one_pow, mul_one, abs_mul, abs_of_pos (pow_pos dp 2), mul_comm]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)

/-! ## The degree -/

theorem Ph_DD (h_J : J_st) (h_o4 : order_four_st) {F : ℝ → Tab} (hF : DD F) :
    ∃ q : Polynomial ℝ, q.natDegree < 7 ∧ ∀ n : ℝ, n ≠ 0 → Ph (F n) = q.eval n := by
  obtain ⟨R, W, S, c, hR, ⟨w0, w1, w2, w3, w4, w5, w6⟩, ⟨s1, s2, s3, s4⟩, h⟩ := hF
  obtain ⟨C, hC⟩ := h_o4 R W S hR w0 w1 w2 w3 w4 w5 w6 s1 s2 s3 s4
  refine ⟨∑ i : Fin 7, Polynomial.C (C i) * Polynomial.X ^ (6 - (i : ℕ)), ?_, fun n hn => ?_⟩
  · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le (n := 6) _ _ fun i _ => ?_) (by norm_num)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · have e1 : F n = (n ^ 2 • R + n • W + S) + (n ^ 2 * c) • JJ := h n
    have e2 : n ^ 2 • R + n • W + S = n ^ 2 • (R + n⁻¹ • W + (n⁻¹) ^ 2 • S) := by
      rw [smul_add, smul_add, smul_smul, smul_smul]
      congr 3
      · field_simp
      · field_simp; simp
    have hJ : ∀ (T : Tab) (c : ℝ), Ph (T + c • JJ) = Ph T := h_J
    rw [e1, hJ, e2, Ph_smul', hC]
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Fin.sum_univ_seven]
    simp
    field_simp

/-- The components of `p` at `v` are the coefficients of the polynomial `n ↦ p (n v)`. -/
theorem comp_coeff (p : MvPolynomial (Fin 3) ℝ) (v : V3) (q : Polynomial ℝ)
    (hq' : ∀ n : ℝ, n ≠ 0 → MvPolynomial.eval (n • v) p = q.eval n) :
    (∀ n, MvPolynomial.eval (n • v) p = q.eval n) ∧
      ∀ j, q.coeff j = MvPolynomial.eval v (MvPolynomial.homogeneousComponent j p) := by
  let q2 : Polynomial ℝ := ∑ j ∈ Finset.range (p.totalDegree + 1),
    Polynomial.C (MvPolynomial.eval v (MvPolynomial.homogeneousComponent j p)) * Polynomial.X ^ j
  have h1 : ∀ n, MvPolynomial.eval (n • v) p = q2.eval n := by
    intro n
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
    rw [map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(MvPolynomial.homogeneousComponent_isHomogeneous j p).eval_smul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have h2 : q = q2 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := {0}ᶜ) (fun n hn => ?_)
      (Set.Finite.infinite_compl (Set.finite_singleton 0)))
    show q.eval n = q2.eval n
    rw [← h1, ← hq' n hn]
  refine ⟨fun n => by rw [h2]; exact h1 n, fun j => ?_⟩
  rw [h2, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hj
  · rfl
  · rw [MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    simp only [Finset.mem_range] at hj; omega

theorem even_homog (p : MvPolynomial (Fin 3) ℝ) (even : ∀ v, MvPolynomial.eval (-v) p = MvPolynomial.eval v p)
    (hq : ∀ v : V3, ∃ q : Polynomial ℝ, q.natDegree < 7 ∧ ∀ n : ℝ, n ≠ 0 → MvPolynomial.eval (n • v) p = q.eval n)
    (v : V3) : MvPolynomial.eval v p =
      ∑ k : Fin 4, MvPolynomial.eval v (MvPolynomial.homogeneousComponent (2 * k.val) p) := by
  obtain ⟨q, hqd, hq1⟩ := hq v
  obtain ⟨h1, h2⟩ := comp_coeff p v q hq1
  obtain ⟨q', -, hq1'⟩ := hq (-v)
  obtain ⟨h1', h2'⟩ := comp_coeff p (-v) q' hq1'
  have e : q = q' := by
    refine Polynomial.funext fun n => ?_
    rw [← h1, ← h1', smul_neg, even]
  have odd : ∀ j, j % 2 = 1 → q.coeff j = 0 := by
    intro j hj
    have h3 := h2' j
    have h4 := (MvPolynomial.homogeneousComponent_isHomogeneous j p).eval_smul (-1) v
    rw [neg_one_smul, ← h3, Odd.neg_one_pow (Nat.odd_iff.2 hj), ← h2, ← e] at h4
    linarith
  have h3 := h1 1
  rw [one_smul, Polynomial.eval_eq_sum_range' hqd] at h3
  rw [h3, Fin.sum_univ_four]
  simp only [← h2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, one_pow, mul_one, zero_add, odd 1 (by norm_num),
    odd 3 (by norm_num), odd 5 (by norm_num), add_zero]
  rfl

attribute [local irreducible] KGW.PS.Ph CT

theorem cube_F1 (h_perm : perm_st) (h_J : J_st) (h_o4 : order_four_st) (U s2 s3 r : V3) :
    ∃ f : Fin 4 → MvPolynomial (Fin 3) ℝ, (∀ k, (f k).IsHomogeneous (2 * k.val)) ∧
      ∀ x : Fin 3 → ℝ, Ph (CT U s2 s3 r x) = ∑ k, MvPolynomial.eval (fun i => x i - 1 / 2) (f k) := by
  obtain ⟨p, hp0⟩ := IsP.Ph (CT_isP U s2 s3 r (fun _ => 1 / 2))
  have hp : ∀ v, Ph (CT U s2 s3 r ((fun _ => 1 / 2) + v)) = MvPolynomial.eval v p := hp0
  have even : ∀ v, MvPolynomial.eval (-v) p = MvPolynomial.eval v p := by
    intro v
    rw [← hp, ← hp]
    have e : (fun _ => (1:ℝ) / 2) + -v = 1 - ((fun _ => 1 / 2) + v) := by
      funext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.one_apply]; ring
    rw [e, CT_swap, (h_perm _ _).1]
  have H := even_homog p even (fun v => by
    obtain ⟨q, hq, hq'⟩ := Ph_DD h_J h_o4 (CT_line U s2 s3 r v)
    refine ⟨q, hq, fun n hn => ?_⟩
    rw [← hq' n hn, ← hp]
    rfl)
  refine ⟨fun k => MvPolynomial.homogeneousComponent (2 * k.val) p,
    fun k => MvPolynomial.homogeneousComponent_isHomogeneous _ _, fun x => ?_⟩
  have ex : x = (fun _ => (1:ℝ) / 2) + (fun i => x i - 1 / 2) := by
    funext i; simp only [Pi.add_apply]; ring
  have h1 := hp (fun i => x i - 1 / 2)
  rw [← ex] at h1
  exact h1.trans (H _)

theorem cube_deg (h_perm : perm_st) (h_J : J_st) (h_iso : iso_scale_st) (h_o4 : order_four_st) : cube_deg_st := by
  intro U s2 s3 r hU h2 h3 hr
  refine ⟨cube_F1 h_perm h_J h_o4 U s2 s3 r, ?_, fun i => ?_⟩
  · have h := order_three h_iso (T := fun y => CT U s2 s3 r (0 + y)) (CT_isP U s2 s3 r 0)
      (by simp only [add_zero]; exact iso0_CT0 U s2 s3 r)
    simpa only [zero_add] using h
  · exact order_two h_iso (T := fun y => CT U s2 s3 r (qpt U i + y)) (CT_isP U s2 s3 r _)
      (by simp only [add_zero]; exact iso0_CTq U s2 s3 r hU i)

end Three.CubeAux
