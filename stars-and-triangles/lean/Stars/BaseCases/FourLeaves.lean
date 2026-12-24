import Stars.StarFormula.DegreeTwo
import Stars.StarFormula.MarksAtTheHub
import Stars.BaseCases.FourLeavesLeft

/-!
# Four or more leaves

`Psi` has weight 6 (`N`, `H`, `h` weight 1, `B` weight 2) and each `top` lowers the weight by 2.

`V n F`: the function `F` of the state is a polynomial of weight less than `n`; so `V 0 F` means `F = 0`.
`U n F`: the same for functions of `u` and the state, where `u` has weight 1.
-/

open KGW
namespace Stars

inductive V : ℕ → (St ℝ → ℝ) → Prop
  | zero (n : ℕ) : V n fun _ => 0
  | const (n : ℕ) (c : ℝ) : V (n + 1) fun _ => c
  | N {n F} (i : Fin 4) : V n F → V (n + 1) fun s => s.N i * F s
  | H {n F} : V n F → V (n + 1) fun s => s.H * F s
  | h {n F} (i : Fin 4) : V n F → V (n + 1) fun s => s.h i * F s
  | B {n F} (i j : Fin 4) : V n F → V (n + 2) fun s => s.B i j * F s
  | add {n F G} : V n F → V n G → V n fun s => F s + G s

inductive U : ℕ → (ℝ → St ℝ → ℝ) → Prop
  | of {n F} : V n F → U n fun _ s => F s
  | u {n F} : U n F → U (n + 1) fun u s => u * F u s
  | N {n F} (i : Fin 4) : U n F → U (n + 1) fun u s => s.N i * F u s
  | H {n F} : U n F → U (n + 1) fun u s => s.H * F u s
  | h {n F} (i : Fin 4) : U n F → U (n + 1) fun u s => s.h i * F u s
  | B {n F} (i j : Fin 4) : U n F → U (n + 2) fun u s => s.B i j * F u s
  | add {n F G} : U n F → U n G → U n fun u s => F u s + G u s

theorem V.eq_zero {n : ℕ} {F : St ℝ → ℝ} (h : V n F) (hn : n = 0) : ∀ s, F s = 0 := by
  induction h with
  | zero n => intro s; rfl
  | add _ _ h1 h2 => intro s; simp only [h1 hn, h2 hn, add_zero]
  | _ => omega

theorem V.congr {n : ℕ} {F G : St ℝ → ℝ} (h : V n F) (e : ∀ s, F s = G s) : V n G := by
  rwa [show G = F from funext fun s => (e s).symm]

theorem U.congr {n : ℕ} {F G : ℝ → St ℝ → ℝ} (h : U n F) (e : ∀ u s, F u s = G u s) : U n G := by
  rwa [show G = F from funext fun u => funext fun s => (e u s).symm]

theorem V.succ {n : ℕ} {F : St ℝ → ℝ} (h : V n F) : V (n + 1) F := by
  induction h with
  | zero n => exact V.zero _
  | const n c => exact V.const _ c
  | N i _ ih => exact V.N i ih
  | H _ ih => exact V.H ih
  | h i _ ih => exact V.h i ih
  | B i j _ ih => exact V.B i j ih
  | add _ _ h1 h2 => exact V.add h1 h2

theorem V.mul {n : ℕ} {F : St ℝ → ℝ} (c : ℝ) (h : V n F) : V n fun s => c * F s := by
  induction h with
  | zero n => exact (V.zero n).congr fun s => by ring
  | const n d => exact V.const n (c * d)
  | N i _ ih => exact (V.N i ih).congr fun s => by ring
  | H _ ih => exact (V.H ih).congr fun s => by ring
  | h i _ ih => exact (V.h i ih).congr fun s => by ring
  | B i j _ ih => exact (V.B i j ih).congr fun s => by ring
  | add _ _ h1 h2 => exact (V.add h1 h2).congr fun s => by ring

theorem U.succ {n : ℕ} {F : ℝ → St ℝ → ℝ} (h : U n F) : U (n + 1) F := by
  induction h with
  | of h => exact U.of h.succ
  | u _ ih => exact U.u ih
  | N i _ ih => exact U.N i ih
  | H _ ih => exact U.H ih
  | h i _ ih => exact U.h i ih
  | B i j _ ih => exact U.B i j ih
  | add _ _ h1 h2 => exact U.add h1 h2

theorem U.mul {n : ℕ} {F : ℝ → St ℝ → ℝ} (c : ℝ) (h : U n F) : U n fun u s => c * F u s := by
  induction h with
  | of h => exact U.of (h.mul c)
  | u _ ih => exact (U.u ih).congr fun u s => by ring
  | N i _ ih => exact (U.N i ih).congr fun u s => by ring
  | H _ ih => exact (U.H ih).congr fun u s => by ring
  | h i _ ih => exact (U.h i ih).congr fun u s => by ring
  | B i j _ ih => exact (U.B i j ih).congr fun u s => by ring
  | add _ _ h1 h2 => exact (U.add h1 h2).congr fun u s => by ring

/-- For a fixed value of `u`. -/
theorem U.eval {n : ℕ} {F : ℝ → St ℝ → ℝ} (h : U n F) (c : ℝ) : V n (F c) := by
  induction h with
  | of h => exact h
  | u _ ih => exact (ih.mul c).succ
  | N i _ ih => exact V.N i ih
  | H _ ih => exact V.H ih
  | h i _ ih => exact V.h i ih
  | B i j _ ih => exact V.B i j ih
  | add _ _ h1 h2 => exact V.add h1 h2

/-- One leaf with fixed marks. -/
theorem V.shift {n : ℕ} {F : St ℝ → ℝ} (h : V n F) (p m : Fin 4 → ℝ) : U n fun u s => F (s.shift p u m) := by
  induction h with
  | zero n => exact U.of (V.zero n)
  | const n c => exact U.of (V.const n c)
  | @N n F i _ ih =>
    refine (((U.N i ih).add (ih.succ.mul (cross m i / (1 + tot p)))).add ((U.u ih).mul (-(cross m i / (1 + tot p))))).congr fun u s => ?_
    simp only [St.shift]; ring
  | @H n F _ ih =>
    refine ((U.H ih).add ((U.u ih).mul (tot p))).congr fun u s => ?_
    simp only [St.shift]; ring
  | @h n F i _ ih =>
    refine ((U.h i ih).add ((U.u ih).mul (m i))).congr fun u s => ?_
    simp only [St.shift]; ring
  | @B n F i j _ ih =>
    refine (((U.B i j ih).add ((U.u ih).succ.mul (m i * m j / (1 + tot p)))).add
      ((U.u (U.u ih)).mul (-(m i * m j / (1 + tot p))))).congr fun u s => ?_
    simp only [St.shift]; ring
  | add _ _ h1 h2 => exact U.add h1 h2

/-- Division by `u (u - 1)`. -/
theorem U.split {n : ℕ} {F : ℝ → St ℝ → ℝ} (h : U n F) : ∃ G0 G1 : St ℝ → ℝ, ∃ R : ℝ → St ℝ → ℝ,
    V n G0 ∧ V (n - 1) G1 ∧ U (n - 2) R ∧ ∀ u s, F u s = G0 s + u * G1 s + u * (u - 1) * R u s := by
  have z1 : ∀ {k F}, U (k - 2) F → k ≤ 2 → ∀ u s, F u s = 0 := fun {k F} hF hk u s =>
    (hF.eval u).eq_zero (by omega) s
  have z2 : ∀ {k F}, V (k - 1) F → k ≤ 1 → ∀ s, F s = 0 := fun {k F} hF hk s => hF.eq_zero (by omega) s
  -- a generator times the decomposition
  have gen : ∀ {n k : ℕ} {F : ℝ → St ℝ → ℝ} (g : St ℝ → ℝ) (_ : ∀ {m G}, V m G → V (m + k) fun s => g s * G s)
      (_ : ∀ {m G}, U m G → U (m + k) fun u s => g s * G u s),
      (∃ G0 G1 : St ℝ → ℝ, ∃ R : ℝ → St ℝ → ℝ, V n G0 ∧ V (n - 1) G1 ∧ U (n - 2) R ∧
        ∀ u s, F u s = G0 s + u * G1 s + u * (u - 1) * R u s) →
      ∃ G0 G1 : St ℝ → ℝ, ∃ R : ℝ → St ℝ → ℝ, V (n + k) G0 ∧ V (n + k - 1) G1 ∧ U (n + k - 2) R ∧
        ∀ u s, g s * F u s = G0 s + u * G1 s + u * (u - 1) * R u s := by
    rintro n k F g hV hU ⟨G0, G1, R, h0, h1, h2, e⟩
    refine ⟨_, fun s => g s * G1 s, fun u s => g s * R u s, hV h0, ?_, ?_, fun u s => by beta_reduce; rw [e]; ring⟩
    · rcases Nat.lt_or_ge n 1 with hn | hn
      · exact (V.zero _).congr fun s => by rw [z2 h1 (by omega)]; ring
      · rw [show n + k - 1 = n - 1 + k by omega]; exact hV h1
    · rcases Nat.lt_or_ge n 2 with hn | hn
      · exact (U.of (V.zero _)).congr fun u s => by rw [z1 h2 (by omega)]; ring
      · rw [show n + k - 2 = n - 2 + k by omega]; exact hU h2
  induction h with
  | @of n F h => exact ⟨F, fun _ => 0, fun _ _ => 0, h, V.zero _, U.of (V.zero _), fun u s => by ring⟩
  | @u n F _ ih =>
    obtain ⟨G0, G1, R, h0, h1, h2, e⟩ := ih
    refine ⟨fun _ => 0, fun s => G0 s + G1 s, fun u s => G1 s + u * R u s, V.zero _, ?_, ?_, fun u s => by beta_reduce; rw [e]; ring⟩
    · rw [show n + 1 - 1 = n by omega]
      refine h0.add ?_
      rcases Nat.lt_or_ge n 1 with hn | hn
      · exact (V.zero _).congr fun s => by rw [z2 h1 (by omega)]
      · have := h1.succ; rwa [show n - 1 + 1 = n by omega] at this
    · rw [show n + 1 - 2 = n - 1 by omega]
      refine (U.of h1).add ?_
      rcases Nat.lt_or_ge n 2 with hn | hn
      · exact (U.of (V.zero _)).congr fun u s => by rw [z1 h2 (by omega)]; ring
      · have := U.u h2; rwa [show n - 2 + 1 = n - 1 by omega] at this
  | N i _ ih => exact gen (k := 1) (fun s => s.N i) (fun h => V.N i h) (fun h => U.N i h) ih
  | H _ ih => exact gen (k := 1) (fun s => s.H) (fun h => V.H h) (fun h => U.H h) ih
  | h i _ ih => exact gen (k := 1) (fun s => s.h i) (fun h => V.h i h) (fun h => U.h i h) ih
  | B i j _ ih => exact gen (k := 2) (fun s => s.B i j) (fun h => V.B i j h) (fun h => U.B i j h) ih
  | add _ _ ih ih' =>
    obtain ⟨G0, G1, R, h0, h1, h2, e⟩ := ih
    obtain ⟨G0', G1', R', h0', h1', h2', e'⟩ := ih'
    exact ⟨_, _, _, h0.add h0', h1.add h1', h2.add h2', fun u s => by beta_reduce; rw [e, e']; ring⟩

/-- The mean of functions of the class is in the class. -/
theorem V.mean {n : ℕ} (p : Fin 4 → ℝ) {F : (Fin 4 → ℝ) → St ℝ → ℝ} (h : ∀ m, V n (F m)) :
    V n fun s => Stars.mean p fun m => F m s := by
  have h1 : ∀ (a : ℝ) {G : ℝ → St ℝ → ℝ}, (∀ x, V n (G x)) → V n fun s => mean1 a fun x => G x s := by
    intro a G hG
    refine (((hG 0).mul (1 / (1 + a))).add ((hG (1 + a)).mul (a / (1 + a)))).congr fun s => ?_
    simp only [mean1]; ring
  exact h1 _ fun a => h1 _ fun b => h1 _ fun c => h1 _ fun d => h _

/-- One `top` lowers the weight by 2. -/
theorem V.top {n : ℕ} {l : List (Op ℝ)} {F : St ℝ → ℝ} (h : V n (valOp l F)) (p : Fin 4 → ℝ) :
    V (n - 2) (valOp (.top p :: l) F) := by
  refine V.mean p fun m => ?_
  obtain ⟨G0, G1, R, -, -, h2, e⟩ := (h.shift p m).split
  refine (h2.eval 2).congr fun s => ?_
  have e0 := e 0 s; have e1 := e 1 s; have e2 := e 2 s
  rw [e0, e1, e2]; ring

theorem weight_tops {F : St ℝ → ℝ} {n : ℕ} (h : V n F) : ∀ ps : List (Fin 4 → ℝ),
    V (n - 2 * ps.length) (valOp (ps.map Op.top) F)
  | [] => h
  | p :: ps => by
    have := (weight_tops h ps).top p
    rwa [show n - 2 * ps.length - 2 = n - 2 * (p :: ps).length by simp only [List.length_cons]; omega] at this

theorem V.mono {n m : ℕ} (hnm : n ≤ m) {F : St ℝ → ℝ} (h : V n F) : V m F := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem V.prod {n m : ℕ} {F G : St ℝ → ℝ} (h : V n F) (hG : V (m + 1) G) : V (n + m) fun s => F s * G s := by
  induction h with
  | zero n => exact (V.zero _).congr fun s => by ring
  | const n c => exact (hG.mul c).mono (by omega)
  | @N n F i _ ih => rw [show n + 1 + m = n + m + 1 by omega]; exact (V.N i ih).congr fun s => by ring
  | @H n F _ ih => rw [show n + 1 + m = n + m + 1 by omega]; exact (V.H ih).congr fun s => by ring
  | @h n F i _ ih => rw [show n + 1 + m = n + m + 1 by omega]; exact (V.h i ih).congr fun s => by ring
  | @B n F i j _ ih => rw [show n + 2 + m = n + m + 2 by omega]; exact (V.B i j ih).congr fun s => by ring
  | add _ _ h1 h2 => exact (V.add h1 h2).congr fun s => by ring

theorem V.sub {n : ℕ} {F G : St ℝ → ℝ} (h : V n F) (hG : V n G) : V n fun s => F s - G s :=
  (h.add (hG.mul (-1))).congr fun s => by ring

/-- `Psi` has weight 6. -/
theorem V_Psi : V 7 Psi := by
  have o : V 1 fun _ => (1 : ℝ) := V.const 0 1
  have hN : ∀ i, V 2 fun s => s.N i := fun i => (V.N i o).congr fun s => by ring
  have hH : V 2 fun s => s.H := (V.H o).congr fun s => by ring
  have hO : ∀ i j, V 3 fun s => s.h i * s.h j + s.B i j := fun i j =>
    ((V.h i ((V.h j o))).add (V.B i j o)).congr fun s => by ring
  have NN : ∀ i j, V 3 fun s => s.N i * s.N j := fun i j => (hN i).prod (m := 1) (hN j)
  have hD : V 3 fun s => s.N 0 * s.N 3 - s.N 1 * s.N 2 := (NN 0 3).sub (NN 1 2)
  have NO : ∀ i a b, V 4 fun s => s.N i * (s.h a * s.h b + s.B a b) := fun i a b => (hN i).prod (m := 2) (hO a b)
  have OO : ∀ a b c d, V 5 fun s => (s.h a * s.h b + s.B a b) * (s.h c * s.h d + s.B c d) := fun a b c d =>
    (hO a b).prod (m := 2) (hO c d)
  have ONNO : ∀ a b i j c d, V 7 fun s => (s.h a * s.h b + s.B a b) * ((s.N i * s.N j) * (s.h c * s.h d + s.B c d)) :=
    fun a b i j c d => (hO a b).prod (m := 4) ((NN i j).prod (m := 2) (hO c d))
  have t1 := ((hH.prod (m := 1) hH).prod (m := 4) (hD.prod (m := 2) hD))
  have t2 := (hH.prod (m := 2) hD).prod (m := 3) ((((NO 3 0 2).sub (NO 2 0 3)).sub (NO 1 1 2)).add (NO 0 1 3))
  have t3 := hD.prod (m := 4) ((OO 0 2 1 3).sub (OO 0 3 1 2))
  have t4 := (((ONNO 0 0 3 3 2 2).sub (ONNO 0 0 2 3 2 3)).sub (ONNO 0 0 2 3 3 2)).add (ONNO 0 0 2 2 3 3)
  have t5 := (((ONNO 0 1 0 3 3 2).sub (ONNO 0 1 1 3 2 2)).add (ONNO 0 1 1 2 2 3)).sub (ONNO 0 1 0 2 3 3)
  have t6 := (((ONNO 1 0 0 3 2 3).sub (ONNO 1 0 1 3 2 2)).add (ONNO 1 0 1 2 3 2)).sub (ONNO 1 0 0 2 3 3)
  have t7 := (((ONNO 1 1 1 1 2 2).sub (ONNO 1 1 0 1 2 3)).sub (ONNO 1 1 0 1 3 2)).add (ONNO 1 1 0 0 3 3)
  refine ((((((t1.add (t2.mul 2)).add (t3.mul 2)).add t4).add t5).add t6).add t7).congr fun s => ?_
  simp only [Psi, Psi0_eq, det4]; ring

theorem base4_pf : base4_st := by
  intro ps hl hp E q hq
  rw [left_zero ps hl hp]
  have h := (weight_tops V_Psi ps).eq_zero (by omega)
  simp only [rhs, h, mean, mean1]; ring

end Stars
