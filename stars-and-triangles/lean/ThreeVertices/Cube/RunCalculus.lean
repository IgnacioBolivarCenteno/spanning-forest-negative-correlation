import ThreeVertices.Statements

/-!
# Calculus of `run`

Labellings only matter through their kernel, edges commute, vertices can be renamed, parallel edges add.
-/

open KGW KGW.PS

namespace Three.CubeAux

set_option maxRecDepth 20000

section Gen
variable {U U' L L' : Type*} [DecidableEq L] [DecidableEq L']

theorem mergeL_eq (l : U → L) (x y u v : U) : mergeL l x y u = mergeL l x y v ↔
    (l u = l v ∨ ((l u = l x ∨ l u = l y) ∧ (l v = l x ∨ l v = l y))) := by
  unfold mergeL; split_ifs <;> grind

theorem patl_ker {t : Fin 4 → U} {l : U → L} {l' : U → L'} (h : ∀ u v, l u = l v ↔ l' u = l' v) :
    patl t l = patl t l' := by
  unfold patl; simp only [h]

theorem run_ker (t : Fin 4 → U) (es : List (U × U × ℝ)) : ∀ (l : U → L) (l' : U → L'),
    (∀ u v, l u = l v ↔ l' u = l' v) → run t es l = run t es l' := by
  induction es with
  | nil => intro l l' h; funext k; simp only [run, patl_ker h]
  | cons e es ih =>
    obtain ⟨x, y, c⟩ := e
    intro l l' h; funext k; simp only [run]
    rw [ih l l' h, ih (mergeL l x y) (mergeL l' x y) (by intro u v; rw [mergeL_eq, mergeL_eq]; simp only [h])]
    simp only [h]

theorem run_map (φ : U' → U) (t : Fin 4 → U') (es : List (U' × U' × ℝ)) : ∀ l : U → L,
    run (φ ∘ t) (es.map fun e => (φ e.1, φ e.2.1, e.2.2)) l = run t es (l ∘ φ) := by
  induction es with
  | nil => intro l; rfl
  | cons e es ih =>
    obtain ⟨x, y, c⟩ := e
    intro l; funext k; simp only [List.map_cons, run]
    rw [ih l, ih (mergeL l (φ x) (φ y))]
    rfl

theorem run_swap (t : Fin 4 → U) (x y x' y' : U) (c c' : ℝ) (es : List (U × U × ℝ)) (l : U → L) :
    run t ((x, y, c) :: (x', y', c') :: es) l = run t ((x', y', c') :: (x, y, c) :: es) l := by
  funext k
  have e : run t es (mergeL (mergeL l x y) x' y') = run t es (mergeL (mergeL l x' y') x y) := by
    apply run_ker; intro u v; simp only [mergeL_eq]; grind (splits := 60)
  have h1 := mergeL_eq l x y x' y'
  have h2 := mergeL_eq l x' y' x y
  simp only [run, e]
  by_cases a : l x = l y <;> by_cases b : l x' = l y'
  · simp only [a, b, ite_true]
  · simp only [a, b, ite_true, ite_false]; rw [ite_eq_left (h2.2 (Or.inl a))]; ring
  · simp only [a, b, ite_true, ite_false]; rw [ite_eq_left (h1.2 (Or.inl b))]; ring
  · simp only [a, b, ite_false]
    by_cases d : mergeL l x y x' = mergeL l x y y'
    · have d' : mergeL l x' y' x = mergeL l x' y' y := by rw [h2]; rw [h1] at d; grind
      rw [ite_eq_left d, ite_eq_left d']; ring
    · have d' : ¬ mergeL l x' y' x = mergeL l x' y' y := by rw [h2]; rw [h1] at d; grind
      rw [ite_eq_right d, ite_eq_right d']; ring

theorem run_perm (t : Fin 4 → U) {es es' : List (U × U × ℝ)} (h : es.Perm es') : ∀ l : U → L,
    run t es l = run t es' l := by
  induction h with
  | nil => intro l; rfl
  | cons e _ ih => intro l; obtain ⟨x, y, c⟩ := e; funext k; simp only [run, ih]
  | swap e e' es => intro l; obtain ⟨x, y, c⟩ := e; obtain ⟨x', y', c'⟩ := e'; exact run_swap _ _ _ _ _ _ _ _ _
  | trans _ _ h1 h2 => intro l; rw [h1, h2]

theorem run_zero (t : Fin 4 → U) (x y : U) (es : List (U × U × ℝ)) (l : U → L) :
    run t ((x, y, 0) :: es) l = run t es l := by
  funext k; simp only [run]; split_ifs <;> ring

theorem run_head (t : Fin 4 → U) {x y x' y' : U} (c : ℝ) (es : List (U × U × ℝ)) (l : U → L)
    (hx : l x = l x') (hy : l y = l y') : run t ((x, y, c) :: es) l = run t ((x', y', c) :: es) l := by
  have e : mergeL l x y = mergeL l x' y' := by funext z; simp only [mergeL, hx, hy]
  funext k; simp only [run, hx, hy, e]

theorem run_par (t : Fin 4 → U) {x y x' y' : U} (c c' : ℝ) (es : List (U × U × ℝ)) (l : U → L)
    (hx : l x = l x') (hy : l y = l y') :
    run t ((x, y, c) :: (x', y', c') :: es) l = run t ((x', y', c + c') :: es) l := by
  rw [run_head t c _ l hx hy]
  funext k; simp only [run]
  by_cases a : l x' = l y'
  · simp only [a, ite_true, add_zero]
  · have b : mergeL l x' y' x' = mergeL l x' y' y' := by rw [mergeL_eq]; grind
    simp only [a, b, ite_true, ite_false]; ring

/-- Sum over the forests of `as`, with values in a module. -/
def lift {M : Type*} [AddCommGroup M] [Module ℝ M] : List (U × U × ℝ) → ((U → L) → M) → (U → L) → M
  | [], F, l => F l
  | (x, y, c) :: es, F, l => lift es F l + (if l x = l y then 0 else c • lift es F (mergeL l x y))

variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]

theorem run_append (t : Fin 4 → U) (as bs : List (U × U × ℝ)) : ∀ l : U → L,
    run t (as ++ bs) l = lift as (run t bs) l := by
  induction as with
  | nil => intro l; rfl
  | cons e as ih =>
    obtain ⟨x, y, c⟩ := e
    intro l; funext k; simp only [List.cons_append, run, lift, ih, Pi.add_apply]
    split_ifs <;> simp

theorem lift_ind (as : List (U × U × ℝ)) (I : (U → L) → Prop) (P : M → Prop)
    (hI : ∀ e ∈ as, ∀ l, I l → I (mergeL l e.1 e.2.1)) (ha : ∀ a b, P a → P b → P (a + b))
    (hs : ∀ (c : ℝ) a, P a → P (c • a)) (F : (U → L) → M) (hF : ∀ l, I l → P (F l)) :
    ∀ l, I l → P (lift as F l) := by
  induction as with
  | nil => exact hF
  | cons e as ih =>
    obtain ⟨x, y, c⟩ := e
    intro l hl
    have ih' := ih fun e he => hI e (List.mem_cons_of_mem _ he)
    simp only [lift]
    split_ifs
    · rw [add_zero]; exact ih' l hl
    · exact ha _ _ (ih' l hl) (hs _ _ (ih' _ (hI _ List.mem_cons_self l hl)))

theorem lift_congr (as : List (U × U × ℝ)) (I : (U → L) → Prop)
    (hI : ∀ e ∈ as, ∀ l, I l → I (mergeL l e.1 e.2.1)) (F G : (U → L) → M) (hF : ∀ l, I l → F l = G l) :
    ∀ l, I l → lift as F l = lift as G l := by
  induction as with
  | nil => exact hF
  | cons e as ih =>
    obtain ⟨x, y, c⟩ := e
    intro l hl
    have ih' := ih fun e he => hI e (List.mem_cons_of_mem _ he)
    simp only [lift]
    rw [ih' l hl, ih' _ (hI _ List.mem_cons_self l hl)]

theorem lift_map (φ : M →ₗ[ℝ] N) (as : List (U × U × ℝ)) (F : (U → L) → M) : ∀ l,
    φ (lift as F l) = lift as (fun l => φ (F l)) l := by
  induction as with
  | nil => intro l; rfl
  | cons e as ih =>
    obtain ⟨x, y, c⟩ := e
    intro l; simp only [lift, map_add, ih]
    split_ifs <;> simp [ih]

theorem lift_add (as : List (U × U × ℝ)) (F G : (U → L) → M) : ∀ l,
    lift as F l + lift as G l = lift as (fun l => F l + G l) l := by
  induction as with
  | nil => intro l; rfl
  | cons e as ih =>
    obtain ⟨x, y, c⟩ := e
    intro l; simp only [lift, ← ih]
    split_ifs
    · abel
    · rw [smul_add]; abel

theorem lift_smul (as : List (U × U × ℝ)) (c : ℝ) (F : (U → L) → M) (l : U → L) :
    c • lift as F l = lift as (fun l => c • F l) l :=
  lift_map (c • (LinearMap.id : M →ₗ[ℝ] M)) as F l

theorem lift_apply {X : Type*} (as : List (U × U × ℝ)) (F : (U → L) → X → M) (x : X) (l : U → L) :
    lift as F l x = lift as (fun l => F l x) l :=
  lift_map (LinearMap.proj (R := ℝ) (φ := fun _ : X => M) x) as F l

end Gen

/-! ## Indicators of partitions -/

/-- Table with the single entry 1 at `p`. -/
def ind (p : Fin 15) : Tab := fun k => if p = k then 1 else 0

theorem run_nil {U L : Type*} [DecidableEq L] (t : Fin 4 → U) (l : U → L) : run t [] l = ind (patl t l) := rfl

def isoP : Fin 15 → Fin 15 := ![9, 10, 12, 13, 14, 13, 12, 14, 10, 9, 10, 14, 12, 13, 14]

theorem iso0_ind (p : Fin 15) : iso0 (ind p) = ind (isoP p) := by
  fin_cases p <;> funext k <;> fin_cases k <;> simp [iso0, ind, isoP]

/-- Transitivity for the six pairs. -/
def cons6 (b01 b02 b03 b12 b13 b23 : Bool) : Prop :=
  (b01 → b02 → b12) ∧ (b01 → b12 → b02) ∧ (b02 → b12 → b01) ∧
  (b01 → b03 → b13) ∧ (b01 → b13 → b03) ∧ (b03 → b13 → b01) ∧
  (b02 → b03 → b23) ∧ (b02 → b23 → b03) ∧ (b03 → b23 → b02) ∧
  (b12 → b13 → b23) ∧ (b12 → b23 → b13) ∧ (b13 → b23 → b12)

instance : ∀ a b c d e f, Decidable (cons6 a b c d e f) := fun _ _ _ _ _ _ => by unfold cons6; infer_instance

theorem cons6_of {L : Type*} [DecidableEq L] (p q r s : L) :
    cons6 (p = q) (p = r) (p = s) (q = r) (q = s) (r = s) := by
  unfold cons6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h h' <;> simp_all

theorem isoP_pat : ∀ b01 b02 b03 b12 b13 b23, cons6 b01 b02 b03 b12 b13 b23 →
    isoP (pat b01 b02 b03 b12 b13 b23) = pat false false false b12 b13 b23 := by decide +kernel

/-- `iso0` isolates the terminal 0. -/
theorem iso0_patl {U L L' : Type*} [DecidableEq L] [DecidableEq L'] (t t' : Fin 4 → U) (l : U → L) (l' : U → L')
    (h0 : ∀ j, j ≠ 0 → l' (t' 0) ≠ l' (t' j))
    (h : ∀ i j, i ≠ 0 → j ≠ 0 → (l (t i) = l (t j) ↔ l' (t' i) = l' (t' j))) :
    iso0 (ind (patl t l)) = ind (patl t' l') := by
  rw [iso0_ind]
  unfold patl
  rw [isoP_pat _ _ _ _ _ _ (cons6_of _ _ _ _)]
  simp only [h 1 2 (by decide) (by decide), h 1 3 (by decide) (by decide), h 2 3 (by decide) (by decide),
    h0 1 (by decide), h0 2 (by decide), h0 3 (by decide), decide_false]

theorem iso0_add (S T : Tab) : iso0 (S + T) = iso0 S + iso0 T := by
  funext k; fin_cases k <;> simp [iso0] <;> ring

theorem iso0_smul (c : ℝ) (T : Tab) : iso0 (c • T) = c • iso0 T := by
  funext k; fin_cases k <;> simp [iso0] <;> ring

/-- `iso0` as a linear map. -/
def isoL : Tab →ₗ[ℝ] Tab := { toFun := iso0, map_add' := iso0_add, map_smul' := iso0_smul }

theorem isoL_apply (T : Tab) : isoL T = iso0 T := rfl

/-- The contribution of an edge 01. -/
def e01 (T : Tab) : Tab := ![T 5 + T 6 + T 8 + T 9, T 7 + T 10, T 11 + T 12, T 13, T 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def e01L : Tab →ₗ[ℝ] Tab where
  toFun := e01
  map_add' S T := by funext k; fin_cases k <;> simp [e01] <;> ring
  map_smul' c T := by funext k; fin_cases k <;> simp [e01] <;> ring

def j01 : Fin 15 → Fin 15 := ![0, 1, 2, 3, 4, 0, 0, 1, 0, 0, 1, 2, 2, 3, 4]

theorem e01_ind (p : Fin 15) : e01 (ind p) = if p.val < 5 then 0 else ind (j01 p) := by
  fin_cases p <;> funext k <;> fin_cases k <;> simp [e01, ind, j01]

/-- Every labelling of `n` points has the kernel of a labelling with values in `Fin n`. -/
theorem exists_rep {n : ℕ} {L : Type*} (m : Fin n → L) :
    ∃ m' : Fin n → Fin n, ∀ i j, m i = m j ↔ m' i = m' j := by
  classical
  have ne : ∀ i, (Finset.univ.filter fun j => m j = m i).Nonempty := fun i => ⟨i, by simp⟩
  refine ⟨fun i => (Finset.univ.filter fun j => m j = m i).min' (ne i), fun i j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp only [h]
  · have hi := Finset.min'_mem _ (ne i)
    have hj := Finset.min'_mem _ (ne j)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj h
    rw [← hi, ← hj, h]

theorem ed0_eq (w : ℝ) (T : Tab) : ed0 w T = T + w • e01 T := by
  funext k; fin_cases k <;> simp [ed0, e01]

/-- The contributions of the edges 02 and 03. -/
def e02 (T : Tab) : Tab := ![T 2 + T 3 + T 8 + T 9, T 4 + T 10, 0, 0, 0, T 11 + T 13, T 12, T 14, 0, 0, 0, 0, 0, 0, 0]
def e03 (T : Tab) : Tab := ![T 1 + T 3 + T 6 + T 9, 0, T 4 + T 12, 0, 0, T 7 + T 13, 0, 0, T 10, 0, 0, T 14, 0, 0, 0]

theorem ed1_eq (w : ℝ) (T : Tab) : ed1 w T = T + w • e02 T := by
  funext k; fin_cases k <;> simp [ed1, e02]
theorem ed2_eq (w : ℝ) (T : Tab) : ed2 w T = T + w • e03 T := by
  funext k; fin_cases k <;> simp [ed2, e03]

def j02 : Fin 15 → Fin 15 := ![0, 1, 0, 0, 1, 5, 6, 7, 0, 0, 1, 5, 6, 5, 7]
def j03 : Fin 15 → Fin 15 := ![0, 0, 2, 0, 2, 5, 0, 5, 8, 0, 8, 11, 2, 5, 11]

theorem e02_ind (p : Fin 15) : e02 (ind p) = if p ∈ [0, 1, 5, 6, 7] then 0 else ind (j02 p) := by
  fin_cases p <;> funext k <;> fin_cases k <;> simp [e02, ind, j02]
theorem e03_ind (p : Fin 15) : e03 (ind p) = if p ∈ [0, 2, 5, 8, 11] then 0 else ind (j03 p) := by
  fin_cases p <;> funext k <;> fin_cases k <;> simp [e03, ind, j03]

theorem dec01 : ∀ m : Fin 4 → Fin 4, (m 1 = m 0 → (patl id m).val < 5) ∧
    (m 1 ≠ m 0 → ¬ (patl id m).val < 5 ∧ patl id (mergeL m 1 0) = j01 (patl id m)) := by decide +kernel
theorem dec02 : ∀ m : Fin 4 → Fin 4, (m 2 = m 0 → patl id m ∈ [(0 : Fin 15), 1, 5, 6, 7]) ∧
    (m 2 ≠ m 0 → ¬ patl id m ∈ [(0 : Fin 15), 1, 5, 6, 7] ∧ patl id (mergeL m 2 0) = j02 (patl id m)) := by
  decide +kernel
theorem dec03 : ∀ m : Fin 4 → Fin 4, (m 3 = m 0 → patl id m ∈ [(0 : Fin 15), 2, 5, 8, 11]) ∧
    (m 3 ≠ m 0 → ¬ patl id m ∈ [(0 : Fin 15), 2, 5, 8, 11] ∧ patl id (mergeL m 3 0) = j03 (patl id m)) := by
  decide +kernel

section Term
variable {U L : Type*} [DecidableEq L]

theorem patl_comp (t : Fin 4 → U) (l : U → L) : patl t l = patl id (l ∘ t) := rfl

theorem patl_mergeL_t {t : Fin 4 → U} {l : U → L} {m : Fin 4 → Fin 4}
    (h : ∀ i j, (l ∘ t) i = (l ∘ t) j ↔ m i = m j) (a b : Fin 4) :
    patl t (mergeL l (t a) (t b)) = patl id (mergeL m a b) := by
  rw [patl_comp]
  apply patl_ker
  intro i j
  have := mergeL_eq (l ∘ t) a b i j
  rw [mergeL_eq, ← h, ← h, ← h, ← h, ← h]
  exact this

theorem run_t01 (t : Fin 4 → U) (es : List (U × U × ℝ)) (w : ℝ) (l : U → L) :
    run t (es ++ [(t 1, t 0, w)]) l = ed0 w (run t es l) := by
  have key : ∀ l : U → L, run t [(t 1, t 0, w)] l = ed0 w (run t [] l) := by
    intro l
    obtain ⟨m, hm⟩ := exists_rep (l ∘ t)
    have h1 := dec01 m
    have h2 : (l (t 1) = l (t 0)) ↔ m 1 = m 0 := hm 1 0
    have h3 : patl t l = patl id m := (patl_comp t l).trans (patl_ker hm)
    rw [ed0_eq, run_nil, h3, e01_ind]
    funext k
    simp only [run, h2, h3, patl_mergeL_t hm]
    by_cases a : m 1 = m 0
    · simp [ite_eq_left (h1.1 a), a, ind]
    · simp [ite_eq_right (h1.2 a).1, a, ind, (h1.2 a).2]
  have e : ∀ T, ed0 w T = ((LinearMap.id : Tab →ₗ[ℝ] Tab) + w • e01L) T := fun T => ed0_eq w T
  rw [run_append]
  conv_rhs => rw [← List.append_nil es, run_append, e, lift_map]
  simp only [← e]
  exact lift_congr es (fun _ => True) (fun _ _ _ _ => trivial) _ _ (fun l _ => key l) l trivial

def e02L : Tab →ₗ[ℝ] Tab where
  toFun := e02
  map_add' S T := by funext k; fin_cases k <;> simp [e02] <;> ring
  map_smul' c T := by funext k; fin_cases k <;> simp [e02] <;> ring
def e03L : Tab →ₗ[ℝ] Tab where
  toFun := e03
  map_add' S T := by funext k; fin_cases k <;> simp [e03] <;> ring
  map_smul' c T := by funext k; fin_cases k <;> simp [e03] <;> ring

theorem run_t02 (t : Fin 4 → U) (es : List (U × U × ℝ)) (w : ℝ) (l : U → L) :
    run t (es ++ [(t 2, t 0, w)]) l = ed1 w (run t es l) := by
  have key : ∀ l : U → L, run t [(t 2, t 0, w)] l = ed1 w (run t [] l) := by
    intro l
    obtain ⟨m, hm⟩ := exists_rep (l ∘ t)
    have h1 := dec02 m
    have h2 : (l (t 2) = l (t 0)) ↔ m 2 = m 0 := hm 2 0
    have h3 : patl t l = patl id m := (patl_comp t l).trans (patl_ker hm)
    rw [ed1_eq, run_nil, h3, e02_ind]
    funext k
    simp only [run, h2, h3, patl_mergeL_t hm]
    by_cases a : m 2 = m 0
    · rw [ite_eq_left (h1.1 a)]; simp [a, ind]
    · rw [ite_eq_right (h1.2 a).1]; simp [a, ind, (h1.2 a).2]
  have e : ∀ T, ed1 w T = ((LinearMap.id : Tab →ₗ[ℝ] Tab) + w • e02L) T := fun T => ed1_eq w T
  rw [run_append]
  conv_rhs => rw [← List.append_nil es, run_append, e, lift_map]
  simp only [← e]
  exact lift_congr es (fun _ => True) (fun _ _ _ _ => trivial) _ _ (fun l _ => key l) l trivial

theorem run_t03 (t : Fin 4 → U) (es : List (U × U × ℝ)) (w : ℝ) (l : U → L) :
    run t (es ++ [(t 3, t 0, w)]) l = ed2 w (run t es l) := by
  have key : ∀ l : U → L, run t [(t 3, t 0, w)] l = ed2 w (run t [] l) := by
    intro l
    obtain ⟨m, hm⟩ := exists_rep (l ∘ t)
    have h1 := dec03 m
    have h2 : (l (t 3) = l (t 0)) ↔ m 3 = m 0 := hm 3 0
    have h3 : patl t l = patl id m := (patl_comp t l).trans (patl_ker hm)
    rw [ed2_eq, run_nil, h3, e03_ind]
    funext k
    simp only [run, h2, h3, patl_mergeL_t hm]
    by_cases a : m 3 = m 0
    · rw [ite_eq_left (h1.1 a)]; simp [a, ind]
    · rw [ite_eq_right (h1.2 a).1]; simp [a, ind, (h1.2 a).2]
  have e : ∀ T, ed2 w T = ((LinearMap.id : Tab →ₗ[ℝ] Tab) + w • e03L) T := fun T => ed2_eq w T
  rw [run_append]
  conv_rhs => rw [← List.append_nil es, run_append, e, lift_map]
  simp only [← e]
  exact lift_congr es (fun _ => True) (fun _ _ _ _ => trivial) _ _ (fun l _ => key l) l trivial

theorem ad_run (t : Fin 4 → U) (es : List (U × U × ℝ)) (x y z : ℝ) (l : U → L) :
    ad ![x, y, z, 0, 0, 0] (run t es l) = run t (es ++ [(t 1, t 0, x), (t 2, t 0, y), (t 3, t 0, z)]) l := by
  have h : es ++ [(t 1, t 0, x), (t 2, t 0, y), (t 3, t 0, z)] =
      ((es ++ [(t 1, t 0, x)]) ++ [(t 2, t 0, y)]) ++ [(t 3, t 0, z)] := by simp
  have h3 : ∀ T : Tab, ed3 0 T = T := fun T => by funext k; fin_cases k <;> simp [ed3]
  have h4 : ∀ T : Tab, ed4 0 T = T := fun T => by funext k; fin_cases k <;> simp [ed4]
  have h5 : ∀ T : Tab, ed5 0 T = T := fun T => by funext k; fin_cases k <;> simp [ed5]
  rw [h, run_t03, run_t02, run_t01]
  simp only [ad, edAll, Matrix.cons_val, h3, h4, h5]

end Term

end Three.CubeAux
