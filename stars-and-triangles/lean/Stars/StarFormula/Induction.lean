import Stars.StarFormula.MarksAtTheHub
import ThreeVertices.TableProduct

/-!
# The star formula for any number of leaves: induction over the leaves

`A p u` and `S p u` are the operators of one leaf on the left (tables as functions of the hub spokes) and on the right
(functions of the state). They commute, so both sides do not depend on the order of the leaves.
-/

open KGW
namespace Stars

set_option maxHeartbeats 1000000

/-! ## Means -/

theorem mean_lin (p : Fin 4 → ℝ) (a b c : ℝ) (f g h : (Fin 4 → ℝ) → ℝ) :
    (mean p fun n => a * f n + b * g n + c * h n) = a * mean p f + b * mean p g + c * mean p h := by
  simp only [mean, mean1, div_eq_mul_inv]; ring

theorem mean_mean1_comm (p : Fin 4 → ℝ) (b : ℝ) (g : (Fin 4 → ℝ) → ℝ → ℝ) :
    (mean p fun n => mean1 b fun y => g n y) = mean1 b fun y => mean p fun n => g n y := by
  simp only [mean]
  rw [mean1_comm b]; refine mean1_congr fun x0 => ?_
  rw [mean1_comm b]; refine mean1_congr fun x1 => ?_
  rw [mean1_comm b]; refine mean1_congr fun x2 => ?_
  rw [mean1_comm b]

theorem mean_comm (p q : Fin 4 → ℝ) (g : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ) :
    (mean p fun n => mean q fun m => g n m) = mean q fun m => mean p fun n => g n m := by
  have h : ∀ f : (Fin 4 → ℝ) → ℝ, mean q f =
      mean1 (q 0) fun a => mean1 (q 1) fun b => mean1 (q 2) fun c => mean1 (q 3) fun d => f ![a, b, c, d] := fun f => rfl
  simp only [h]
  rw [mean_mean1_comm]; refine mean1_congr fun x0 => ?_
  rw [mean_mean1_comm]; refine mean1_congr fun x1 => ?_
  rw [mean_mean1_comm]; refine mean1_congr fun x2 => ?_
  rw [mean_mean1_comm]

theorem mean_congr {p : Fin 4 → ℝ} {f g : (Fin 4 → ℝ) → ℝ} (h : ∀ n, f n = g n) : mean p f = mean p g := by
  rw [funext h]

/-! ## The right side -/

/-- One leaf, on functions of the state. -/
noncomputable def S (p : Fin 4 → ℝ) (u : ℝ) (G : St ℝ → ℝ) (s : St ℝ) : ℝ := mean p fun n => G (s.shift p u n)

theorem shift_comm (s : St ℝ) (p p' n n' : Fin 4 → ℝ) (u u' : ℝ) :
    (s.shift p u n).shift p' u' n' = (s.shift p' u' n').shift p u n := by
  simp only [St.shift, St.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i; ring
  · ring
  · funext i; ring
  · funext i j; ring

theorem S_comm (p p' : Fin 4 → ℝ) (u u' : ℝ) (G : St ℝ → ℝ) : S p u (S p' u' G) = S p' u' (S p u G) := by
  funext s
  simp only [S]
  rw [mean_comm]
  exact mean_congr fun n => mean_congr fun m => by rw [shift_comm]

theorem S_lin (p : Fin 4 → ℝ) (u a b c : ℝ) (F G H : St ℝ → ℝ) :
    S p u (fun s => a * F s + b * G s + c * H s) = fun s => a * S p u F s + b * S p u G s + c * S p u H s := by
  funext s; simp only [S]; exact mean_lin p a b c _ _ _

theorem valOp_leaf (p : Fin 4 → ℝ) (u : ℝ) (l : List (Op ℝ)) (F : St ℝ → ℝ) :
    valOp (.leaf p u :: l) F = S p u (valOp l F) := rfl

theorem valOp_top (p : Fin 4 → ℝ) (l : List (Op ℝ)) (F : St ℝ → ℝ) : valOp (.top p :: l) F =
    fun s => 1 / 2 * S p 2 (valOp l F) s + (-1) * S p 1 (valOp l F) s + 1 / 2 * S p 0 (valOp l F) s := by
  funext s
  simp only [S]
  rw [← mean_lin]
  exact mean_congr fun n => by ring

theorem valOp_swap (a b : Op ℝ) (l : List (Op ℝ)) (F : St ℝ → ℝ) : valOp (a :: b :: l) F = valOp (b :: a :: l) F := by
  rcases a with ⟨p, u⟩ | p <;> rcases b with ⟨p', u'⟩ | p'
  · simp only [valOp_leaf]; exact S_comm _ _ _ _ _
  · simp only [valOp_leaf, valOp_top, S_lin]
    funext s; simp only [S_comm p p']
  · simp only [valOp_leaf, valOp_top, S_lin]
    funext s; simp only [S_comm p p']
  · simp only [valOp_top, S_lin]
    funext s; simp only [S_comm p p']; ring

theorem valOp_perm {l l' : List (Op ℝ)} (h : l.Perm l') (F : St ℝ → ℝ) : valOp l F = valOp l' F := by
  induction h with
  | nil => rfl
  | cons a _ ih => rcases a with ⟨p, u⟩ | p <;> simp only [valOp_leaf, valOp_top, ih]
  | swap a b l => exact valOp_swap b a l F
  | trans _ _ h1 h2 => exact h1.trans h2

/-- The interpolation in `u` at the values 0, 1 and at the top coefficient. -/
def Interp (G : St ℝ → ℝ) : Prop := ∀ (p : Fin 4 → ℝ) (u : ℝ), (∀ i, 0 ≤ p i) → ∀ s, S p u G s =
  (1 - u) * S p 0 G s + u * S p 1 G s + (-(u * (1 - u))) * (1 / 2 * S p 2 G s + (-1) * S p 1 G s + 1 / 2 * S p 0 G s)

theorem Interp.S {G : St ℝ → ℝ} (h : Interp G) (p : Fin 4 → ℝ) (u : ℝ) : Interp (S p u G) := by
  intro p' u' hp' s
  have e : Stars.S p' u' G = fun s => (1 - u' - u' * (1 - u') / 2) * Stars.S p' 0 G s +
      (u' + u' * (1 - u')) * Stars.S p' 1 G s + (-(u' * (1 - u') / 2)) * Stars.S p' 2 G s := by
    funext s; rw [h p' u' hp' s]; ring
  rw [S_comm p' p, e, S_lin, S_comm p' p, S_comm p' p, S_comm p' p]
  ring

theorem Interp.lin {F G H : St ℝ → ℝ} (hF : Interp F) (hG : Interp G) (hH : Interp H) (a b c : ℝ) :
    Interp fun s => a * F s + b * G s + c * H s := by
  intro p u hp s
  simp only [S_lin]
  rw [hF p u hp s, hG p u hp s, hH p u hp s]; ring

theorem interp_Psi (hq : quad_st) : Interp Psi := by
  intro p u hp s
  simp only [S]
  have e : ∀ n, Psi (s.shift p u n) = (1 - u - u * (1 - u) / 2) * Psi (s.shift p 0 n) +
      (u + u * (1 - u)) * Psi (s.shift p 1 n) + (-(u * (1 - u) / 2)) * Psi (s.shift p 2 n) := by
    intro n; rw [hq s p n u hp]; ring
  rw [mean_congr e, mean_lin]; ring

theorem interp_valOp (hq : quad_st) : ∀ l : List (Op ℝ), Interp (valOp l Psi)
  | [] => interp_Psi hq
  | .leaf p u :: l => (interp_valOp hq l).S p u
  | .top p :: l => by
      rw [valOp_top]
      exact Interp.lin ((interp_valOp hq l).S p 2) ((interp_valOp hq l).S p 1) ((interp_valOp hq l).S p 0) _ _ _

/-- Adding marks at the hub. -/
def HubAdd (G : St ℝ → ℝ) : Prop := ∀ (s : St ℝ) (p q : Fin 4 → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) →
  (mean q fun n => mean p fun m => G { s with h := fun i => s.h i + n i + m i }) =
    mean (q + p) fun n => G { s with h := fun i => s.h i + n i }

theorem HubAdd.S {G : St ℝ → ℝ} (h : HubAdd G) (p : Fin 4 → ℝ) (u : ℝ) : HubAdd (S p u G) := by
  intro s p' q' hp' hq'
  simp only [Stars.S]
  have e1 : ∀ n m k : Fin 4 → ℝ, ({ s with h := fun i => s.h i + n i + m i } : St ℝ).shift p u k =
      { s.shift p u k with h := fun i => (s.shift p u k).h i + n i + m i } := by
    intro n m k; simp only [St.shift, St.mk.injEq, true_and, and_true]; funext i; ring
  have e2 : ∀ n k : Fin 4 → ℝ, ({ s with h := fun i => s.h i + n i } : St ℝ).shift p u k =
      { s.shift p u k with h := fun i => (s.shift p u k).h i + n i } := by
    intro n k; simp only [St.shift, St.mk.injEq, true_and, and_true]; funext i; ring
  simp only [e1, e2]
  rw [mean_congr fun n => mean_comm p' p _, mean_comm q' p, mean_comm (q' + p') p]
  exact mean_congr fun k => h (s.shift p u k) p' q' hp' hq'

theorem HubAdd.lin {F G H : St ℝ → ℝ} (hF : HubAdd F) (hG : HubAdd G) (hH : HubAdd H) (a b c : ℝ) :
    HubAdd fun s => a * F s + b * G s + c * H s := by
  intro s p q hp hq
  simp only [mean_lin]
  rw [hF s p q hp hq, hG s p q hp hq, hH s p q hp hq]

theorem hubAdd_valOp (hh : hub_add_st) : ∀ l : List (Op ℝ), HubAdd (valOp l Psi)
  | [] => hh
  | .leaf p u :: l => (hubAdd_valOp hh l).S p u
  | .top p :: l => by
      rw [valOp_top]
      exact HubAdd.lin ((hubAdd_valOp hh l).S p 2) ((hubAdd_valOp hh l).S p 1) ((hubAdd_valOp hh l).S p 0) _ _ _

/-! ## The left side -/

/-- One leaf, on tables as functions of the hub spokes. -/
noncomputable def A (p : Fin 4 → ℝ) (u : ℝ) (Y : (Fin 4 → ℝ) → Three.Tab) (q : Fin 4 → ℝ) : Three.Tab :=
  ((1 - u) / (1 + tot p)) • tmul (Lam p) (Y q) + u • Y (q + p)

theorem tmul_lin (T X Z : Three.Tab) (a b : ℝ) : tmul T (a • X + b • Z) = a • tmul T X + b • tmul T Z := by
  rw [Three.tmul_eq, Three.tmul_eq, Three.tmul_eq]
  funext k
  fin_cases k <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem tmul_left_comm (T S X : Three.Tab) : tmul T (tmul S X) = tmul S (tmul T X) := by
  rw [Three.tmul_eq T, Three.tmul_eq S (tmul T X), Three.tmul_eq S X, Three.tmul_eq T X]
  funext k
  fin_cases k <;> simp only [Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem A_comm (p p' : Fin 4 → ℝ) (u u' : ℝ) (Y : (Fin 4 → ℝ) → Three.Tab) : A p u (A p' u' Y) = A p' u' (A p u Y) := by
  funext q
  simp only [A, tmul_lin, tmul_left_comm (Lam p) (Lam p')]
  rw [show q + p + p' = q + p' + p by ring]
  module

theorem A_lin (p : Fin 4 → ℝ) (u a b : ℝ) (Y Z : (Fin 4 → ℝ) → Three.Tab) :
    A p u (fun q => a • Y q + b • Z q) = fun q => a • A p u Y q + b • A p u Z q := by
  funext q; simp only [A, tmul_lin]; module

theorem tabOp_leaf (p : Fin 4 → ℝ) (u : ℝ) (l : List (Op ℝ)) : tabOp (.leaf p u :: l) = A p u (tabOp l) := by
  funext q; rfl

theorem tabOp_top (p : Fin 4 → ℝ) (l : List (Op ℝ)) :
    tabOp (.top p :: l) = fun q => (1 : ℝ) • A p 1 (tabOp l) q + (-1 : ℝ) • A p 0 (tabOp l) q := by
  funext q; simp only [tabOp, A]; module

theorem tabOp_swap (a b : Op ℝ) (l : List (Op ℝ)) : tabOp (a :: b :: l) = tabOp (b :: a :: l) := by
  rcases a with ⟨p, u⟩ | p <;> rcases b with ⟨p', u'⟩ | p'
  · simp only [tabOp_leaf]; exact A_comm _ _ _ _ _
  · simp only [tabOp_leaf, tabOp_top, A_lin]
    funext q; simp only [A_comm p p']
  · simp only [tabOp_leaf, tabOp_top, A_lin]
    funext q; simp only [A_comm p p']
  · simp only [tabOp_top, A_lin]
    funext q; simp only [A_comm p p']; module

theorem tabOp_perm {l l' : List (Op ℝ)} (h : l.Perm l') : tabOp l = tabOp l' := by
  induction h with
  | nil => rfl
  | cons a _ ih => rcases a with ⟨p, u⟩ | p <;> simp only [tabOp_leaf, tabOp_top, ih]
  | swap a b l => exact tabOp_swap b a l
  | trans _ _ h1 h2 => exact h1.trans h2

theorem QE_interp (E : Fin 4 → ℝ) (X Z : Three.Tab) (u : ℝ) : QE E ((1 - u) • X + u • Z) =
    (1 - u) * QE E X + u * QE E Z + (-(u * (1 - u))) * QE E ((1 : ℝ) • Z + (-1 : ℝ) • X) := by
  simp only [QE, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem QE_smul (E : Fin 4 → ℝ) (X : Three.Tab) (c : ℝ) : QE E (c • X) = c ^ 2 * QE E X := by
  simp only [QE, Pi.smul_apply, smul_eq_mul]; ring

/-! ## The induction -/

theorem tot_pos {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) : 0 < 1 + tot p := by
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3
  unfold tot; positivity

theorem rhs_perm {l l' : List (Op ℝ)} (h : l.Perm l') (E q : Fin 4 → ℝ) : rhs l E q = rhs l' E q := by
  simp only [rhs, valOp_perm h]

theorem formula_tops (hv : vertex_st) (hq : quad_st) (hh : hub_add_st)
    (hb : ∀ ps : List (Fin 4 → ℝ), (∀ p ∈ ps, ∀ i, 0 ≤ p i) → BaseAt ps) :
    ∀ (l : List ((Fin 4 → ℝ) × ℝ)) (ts : List (Fin 4 → ℝ)), (∀ x ∈ l, ∀ i, 0 ≤ x.1 i) → (∀ p ∈ ts, ∀ i, 0 ≤ p i) →
      ∀ E q : Fin 4 → ℝ, (∀ i, 0 ≤ q i) →
        QE E (tabOp ((l.map fun x => Op.leaf x.1 x.2) ++ ts.map Op.top) q) =
          rhs ((l.map fun x => Op.leaf x.1 x.2) ++ ts.map Op.top) E q
  | [], ts, _, ht, E, q, hq' => hb ts ht E q hq'
  | (p, u) :: l, ts, hl, ht, E, q, hq' => by
      have hp : ∀ i, 0 ≤ p i := hl (p, u) (by simp)
      have hl' : ∀ x ∈ l, ∀ i, 0 ≤ x.1 i := fun x hx => hl x (by simp [hx])
      have ih := formula_tops hv hq hh hb l
      have hr := (tot_pos hp).ne'
      set R := (l.map fun x => Op.leaf x.1 x.2) ++ ts.map Op.top with hR
      -- the leaf does not join the hub
      have h0 : QE E (A p 0 (tabOp R) q) = mean q fun m => S p 0 (valOp R Psi) (hub E q m) := by
        have e : A p 0 (tabOp R) q = (1 / (1 + tot p)) • tmul (Lam p) (tabOp R q) := by simp only [A]; module
        rw [e, QE_smul, hv E p _ hp, ← mul_assoc, show (1 / (1 + tot p)) ^ 2 * (1 + tot p) ^ 2 = 1 by field_simp, one_mul]
        rw [mean_congr fun n => ih ts hl' ht _ q hq']
        simp only [rhs, S]
        rw [mean_comm]
        refine mean_congr fun m => mean_congr fun n => ?_
        congr 1
        simp only [hub, St.shift, St.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · funext i; ring
        · ring
        · funext i; ring
        · funext i j; ring
      -- the leaf joins the hub
      have h1 : QE E (A p 1 (tabOp R) q) = mean q fun m => S p 1 (valOp R Psi) (hub E q m) := by
        have e : A p 1 (tabOp R) q = tabOp R (q + p) := by simp only [A]; module
        rw [e, ih ts hl' ht E (q + p) fun i => add_nonneg (hq' i) (hp i)]
        have h := hubAdd_valOp hh R ⟨E, 1 + tot q + tot p, 0, fun _ _ => 0⟩ p q hp hq'
        simp only [Pi.zero_apply, zero_add] at h
        simp only [rhs, S]
        rw [show (mean q fun m => mean p fun n => valOp R Psi ((hub E q m).shift p 1 n)) =
          mean q fun n => mean p fun m => valOp R Psi ⟨E, 1 + tot q + tot p, fun i => n i + m i, fun _ _ => 0⟩ from ?_, h]
        · refine mean_congr fun n => ?_
          congr 1
          simp only [hub, St.mk.injEq, true_and, and_true]
          simp only [tot, Pi.add_apply]; ring
        · refine mean_congr fun m => mean_congr fun n => ?_
          congr 1
          simp only [hub, St.shift, St.mk.injEq]
          refine ⟨?_, ?_, ?_, ?_⟩
          · funext i; ring
          · ring
          · funext i; ring
          · funext i j; ring
      -- the top coefficient
      have hperm : (Op.top p :: R).Perm ((l.map fun x => Op.leaf x.1 x.2) ++ (p :: ts).map Op.top) := by
        rw [hR, List.map_cons]; exact List.perm_middle.symm
      have h2 : QE E ((1 : ℝ) • A p 1 (tabOp R) q + (-1 : ℝ) • A p 0 (tabOp R) q) = mean q fun m =>
          (1 / 2 * S p 2 (valOp R Psi) (hub E q m) + (-1) * S p 1 (valOp R Psi) (hub E q m)
            + 1 / 2 * S p 0 (valOp R Psi) (hub E q m)) := by
        have h := ih (p :: ts) hl' (by
          intro p' hp'
          rcases List.mem_cons.1 hp' with rfl | h
          · exact hp
          · exact ht p' h) E q hq'
        rw [← tabOp_perm hperm, ← rhs_perm hperm, tabOp_top] at h
        simp only [rhs, valOp_top] at h
        exact h
      change QE E (tabOp (Op.leaf p u :: R) q) = rhs (Op.leaf p u :: R) E q
      have e : tabOp (Op.leaf p u :: R) q = (1 - u) • A p 0 (tabOp R) q + u • A p 1 (tabOp R) q := by
        rw [tabOp_leaf]; simp only [A, smul_add, smul_smul]
        module
      rw [e, QE_interp, h0, h1, h2]
      simp only [rhs, valOp_leaf]
      rw [mean_congr fun m => interp_valOp hq R p u hp (hub E q m)]
      rw [← mean_lin]

theorem induction_pf : induction_st := by
  intro hv hq hh hb l hl E q hq'
  have h := formula_tops hv hq hh hb l [] hl (by simp) E q hq'
  simpa using h

end Stars
