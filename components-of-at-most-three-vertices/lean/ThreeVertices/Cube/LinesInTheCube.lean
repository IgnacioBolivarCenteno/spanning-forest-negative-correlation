import ThreeVertices.Cube.RunCalculus
import ThreeVertices.CubeStatements

/-!
# The cube family along a line (step 15 of `README.md`)

`T(1/2 + ν v) = ν² R + ν W + S + ν² σ J`, as in Proposition 6.3.
-/

open KGW KGW.PS

namespace Three.CubeAux

set_option maxRecDepth 20000

/-- The direction of Proposition 2.2(c). -/
def JJ : Tab := ![-1, 1, 1, -1, 0, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0]

/-- Supported on `0 ~ 1`; antisymmetric; symmetric under the exchange of 0 and 1. -/
def isR (R : Tab) : Prop := ∀ k : Fin 15, 5 ≤ k.val → R k = 0
def isW (W : Tab) : Prop := (∀ k : Fin 15, k.val < 5 → W k = 0) ∧ W 9 = - W 5 ∧ W 8 = - W 6 ∧ W 10 = - W 7 ∧
  W 12 = - W 11 ∧ W 13 = 0 ∧ W 14 = 0
def isS (S : Tab) : Prop := S 9 = S 5 ∧ S 8 = S 6 ∧ S 10 = S 7 ∧ S 12 = S 11

/-- The form of a family of tables along a line. -/
def DD (F : ℝ → Tab) : Prop := ∃ (R W S : Tab) (c : ℝ), isR R ∧ isW W ∧ isS S ∧
  ∀ n, F n = n ^ 2 • R + n • W + S + (n ^ 2 * c) • JJ

theorem DD_add (F G : ℝ → Tab) (hF : DD F) (hG : DD G) : DD (F + G) := by
  obtain ⟨R, W, S, c, hR, ⟨w0, w1, w2, w3, w4, w5, w6⟩, ⟨s1, s2, s3, s4⟩, h⟩ := hF
  obtain ⟨R', W', S', c', hR', ⟨w0', w1', w2', w3', w4', w5', w6'⟩, ⟨s1', s2', s3', s4'⟩, h'⟩ := hG
  refine ⟨R + R', W + W', S + S', c + c', fun k hk => by simp [hR k hk, hR' k hk],
    ⟨fun k hk => by simp [w0 k hk, w0' k hk], ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, fun n => ?_⟩
  all_goals try (simp only [Pi.add_apply]; linarith)
  rw [Pi.add_apply, h, h']; module

theorem DD_smul (r : ℝ) (F : ℝ → Tab) (hF : DD F) : DD (r • F) := by
  obtain ⟨R, W, S, c, hR, ⟨w0, w1, w2, w3, w4, w5, w6⟩, ⟨s1, s2, s3, s4⟩, h⟩ := hF
  refine ⟨r • R, r • W, r • S, r * c, fun k hk => by simp [hR k hk],
    ⟨fun k hk => by simp [w0 k hk], ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, fun n => ?_⟩
  all_goals try (simp only [Pi.smul_apply, smul_eq_mul]; first
    | linear_combination r * w1 | linear_combination r * w2 | linear_combination r * w3 | linear_combination r * w4
    | linear_combination r * w5 | linear_combination r * w6 | linear_combination r * s1 | linear_combination r * s2
    | linear_combination r * s3 | linear_combination r * s4)
  rw [Pi.smul_apply, h]; module

theorem e01_smul (c : ℝ) (T : Tab) : e01 (c • T) = c • e01 T := e01L.map_smul c T
theorem e01_add (S T : Tab) : e01 (S + T) = e01 S + e01 T := e01L.map_add S T

/-- A hub that is joined only to 0 and 1. -/
theorem DD_free (F : ℝ → Tab) (hF : DD F) (u w : ℝ) :
    DD fun n => (1 + 2 * u) • F n + (u ^ 2 - n ^ 2 * w ^ 2) • e01 (F n) := by
  obtain ⟨R, W, S, c, hR, hW, hS, h⟩ := hF
  have eR : e01 R = 0 := by
    funext k; fin_cases k <;> simp [e01, hR 5 (by decide), hR 6 (by decide), hR 7 (by decide), hR 8 (by decide),
      hR 9 (by decide), hR 10 (by decide), hR 11 (by decide), hR 12 (by decide), hR 13 (by decide), hR 14 (by decide)]
  have eW : e01 W = 0 := by
    obtain ⟨w0, w1, w2, w3, w4, w5, w6⟩ := hW
    funext k; fin_cases k <;> simp [e01, w1, w2, w3, w4, w5, w6]
  have eJ : e01 JJ = 0 := by
    funext k; fin_cases k <;> simp [e01, JJ]
  have e : ∀ n, e01 (F n) = e01 S := by
    intro n; rw [h]; simp only [e01_add, e01_smul, eR, eW, eJ, smul_zero, zero_add, add_zero]
  have hE : isR (e01 S) := by
    intro k hk; fin_cases k <;> simp [e01] at hk ⊢
  have E : DD fun n => (u ^ 2 - n ^ 2 * w ^ 2) • e01 S := by
    refine ⟨(-w ^ 2) • e01 S, 0, u ^ 2 • e01 S, 0, fun k hk => by simp [hE k hk], ⟨by simp, by simp, by simp, by simp,
      by simp, by simp, by simp⟩, ⟨?_, ?_, ?_, ?_⟩, fun n => by module⟩
    all_goals simp [e01]
  have := DD_add _ _ (DD_smul (1 + 2 * u) F ⟨R, W, S, c, hR, hW, hS, h⟩) E
  convert this using 2 with n
  simp [e]

/-! ## Hubs -/

abbrev TT : Fin 4 → Fin 7 := ![0, 1, 2, 3]

/-- Edges from 1 and 0 to a list of vertices, with weights `u - n w` and `u + n w`. -/
def gad (n : ℝ) (hs : List (Fin 7 × ℝ × ℝ)) : List (Fin 7 × Fin 7 × ℝ) :=
  hs.flatMap fun h => [(1, h.1, h.2.1 - n * h.2.2), (0, h.1, h.2.1 + n * h.2.2)]

theorem gad_cons (n : ℝ) (h : Fin 7) (u w : ℝ) (hs) :
    gad n ((h, u, w) :: hs) = (1, h, u - n * w) :: (0, h, u + n * w) :: gad n hs := rfl

theorem gad_perm (n : ℝ) {hs hs' : List (Fin 7 × ℝ × ℝ)} (h : hs.Perm hs') (l : Fin 7 → Fin 7) :
    run TT (gad n hs) l = run TT (gad n hs') l := run_perm _ (h.flatMap_right _) l

theorem gad_par (n : ℝ) (h h' : Fin 7) (u w u' w' : ℝ) (hs) (l : Fin 7 → Fin 7) (hh : l h = l h') :
    run TT (gad n ((h, u, w) :: (h', u', w') :: hs)) l = run TT (gad n ((h', u + u', w + w') :: hs)) l := by
  rw [gad_cons, gad_cons, gad_cons]
  have p1 : ((1, h, u - n * w) :: (0, h, u + n * w) :: (1, h', u' - n * w') :: (0, h', u' + n * w') :: gad n hs).Perm
      ((1, h, u - n * w) :: (1, h', u' - n * w') :: (0, h, u + n * w) :: (0, h', u' + n * w') :: gad n hs) :=
    (List.Perm.swap _ _ _).cons _
  rw [run_perm _ p1, run_par _ _ _ _ _ rfl hh]
  have p2 : ((1, h', u - n * w + (u' - n * w')) :: (0, h, u + n * w) :: (0, h', u' + n * w') :: gad n hs).Perm
      ((0, h, u + n * w) :: (0, h', u' + n * w') :: (1, h', u - n * w + (u' - n * w')) :: gad n hs) :=
    (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
  rw [run_perm _ p2, run_par _ _ _ _ _ rfl hh, run_swap]
  have a1 : u - n * w + (u' - n * w') = u + u' - n * (w + w') := by ring
  have a2 : u + n * w + (u' + n * w') = u + u' + n * (w + w') := by ring
  rw [a1, a2]

/-- Invariant for a free hub `h`: separated from the vertices of `V`. -/
theorem free_step (V : Fin 7 → Prop) (h0 : V 0) (h1 : V 1) (h2 : V 2) (h3 : V 3) (h : Fin 7) (es : List (Fin 7 × Fin 7 × ℝ))
    (hes : ∀ e ∈ es, V e.1 ∧ V e.2.1) (a b : ℝ) (l : Fin 7 → Fin 7) (hl : ∀ p, V p → l h ≠ l p) :
    run TT ((1, h, b) :: (0, h, a) :: es) l = (1 + a + b) • run TT es l + (a * b) • e01 (run TT es l) := by
  have p : ((1, h, b) :: (0, h, a) :: es).Perm (es ++ [(1, h, b), (0, h, a)]) := List.perm_append_comm (l₁ := [_, _])
  rw [run_perm _ p, run_append]
  conv_rhs => rw [← List.append_nil es, run_append]
  have e : ∀ T, (1 + a + b) • T + (a * b) • e01 T =
    ((1 + a + b) • (LinearMap.id : Tab →ₗ[ℝ] Tab) + (a * b) • e01L) T := fun T => rfl
  rw [e, lift_map]
  refine lift_congr es (fun l => ∀ p, V p → l h ≠ l p) ?_ _ _ (fun l hl => ?_) l hl
  · intro e he l hl p hp
    have := hes e he
    rw [ne_eq, mergeL_eq]
    have := hl p hp; have := hl _ (hes e he).1; have := hl _ (hes e he).2; grind
  · have l0 := hl 0 h0; have l1 := hl 1 h1; have l2 := hl 2 h2; have l3 := hl 3 h3
    have m0 : ¬ l 0 = l h := fun e => l0 e.symm
    have m1 : ¬ l 1 = l h := fun e => l1 e.symm
    obtain ⟨m, hm⟩ := exists_rep (l ∘ TT)
    have d := dec01 m
    have q1 : patl TT (mergeL l 1 h) = patl id m := by
      rw [patl_comp TT]; apply patl_ker; intro i j; rw [← hm]
      simp only [Function.comp, mergeL_eq]
      fin_cases i <;> fin_cases j <;> simp [TT] <;> grind
    have q0 : patl TT (mergeL l 0 h) = patl id m := by
      rw [patl_comp TT]; apply patl_ker; intro i j; rw [← hm]
      simp only [Function.comp, mergeL_eq]
      fin_cases i <;> fin_cases j <;> simp [TT] <;> grind
    have q : patl TT l = patl id m := (patl_comp TT l).trans (patl_ker hm)
    have q2 : patl TT (mergeL (mergeL l 1 h) 0 h) = patl id (mergeL m 1 0) := by
      rw [patl_comp TT]; apply patl_ker; intro i j
      rw [mergeL_eq m, ← hm, ← hm, ← hm, ← hm, ← hm]
      simp only [Function.comp, mergeL_eq]
      fin_cases i <;> fin_cases j <;> simp [TT] <;> grind
    have h10 : m 1 = m 0 ↔ l 1 = l 0 := (hm 1 0).symm
    have c : mergeL l 1 h 0 = mergeL l 1 h h ↔ m 1 = m 0 := by
      rw [h10, mergeL_eq]; grind
    rw [← e, run_nil, q, e01_ind]
    funext k
    simp only [run, m0, m1, c, q, q0, q1, q2, ite_false]
    by_cases z : m 1 = m 0
    · rw [ite_eq_left (d.1 z)]; simp [z, ind]; try (split_ifs <;> ring)
    · rw [ite_eq_right (d.2 z).1, (d.2 z).2]; simp [z, ind]; try (split_ifs <;> ring)

/-- 0 and 1 are isolated. -/
def I2 (l : Fin 7 → Fin 7) : Prop := (∀ p, p ≠ 0 → l p ≠ l 0) ∧ ∀ p, p ≠ 1 → l p ≠ l 1

theorem base_DD (l : Fin 7 → Fin 7) (hl : I2 l) (u w u' w' : ℝ) :
    DD fun n => run TT (gad n [(2, u, w), (3, u', w')]) l := by
  have e : ∀ (l' : Fin 4 → Fin 4), (∀ i j, l (TT i) = l (TT j) ↔ l' i = l' j) → ∀ n,
      run TT (gad n [(2, u, w), (3, u', w')]) l =
        run id [(1, 2, u - n * w), (0, 2, u + n * w), (1, 3, u' - n * w'), (0, 3, u' + n * w')] l' := by
    intro l' h n
    have := run_map TT id [((1 : Fin 4), (2 : Fin 4), u - n * w), (0, 2, u + n * w), (1, 3, u' - n * w'),
      (0, 3, u' + n * w')] l
    refine Eq.trans ?_ (this.trans (run_ker _ _ _ _ h))
    rfl
  have a1 := hl.1 1 (by decide); have a2 := hl.1 2 (by decide); have a3 := hl.1 3 (by decide)
  have b2 := hl.2 2 (by decide); have b3 := hl.2 3 (by decide)
  by_cases c : l 2 = l 3
  · have hk : ∀ i j, l (TT i) = l (TT j) ↔ (![0, 1, 2, 2] : Fin 4 → Fin 4) i = (![0, 1, 2, 2] : Fin 4 → Fin 4) j := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [TT] <;> grind
    have v : ∀ x y z t : ℝ, run id [((1 : Fin 4), (2 : Fin 4), x), (0, 2, y), (1, 3, z), (0, 3, t)] (![0, 1, 2, 2] : Fin 4 → Fin 4) =
        ![(x + z) * (y + t), 0, 0, 0, 0, y + t, 0, 0, 0, x + z, 0, 0, 0, 1, 0] := by
      intro x y z t; funext k; fin_cases k <;> simp [run, mergeL, patl, pat] <;> ring
    refine ⟨![-(w + w') ^ 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, w + w', 0, 0, 0, -(w + w'), 0, 0, 0, 0, 0],
      ![(u + u') ^ 2, 0, 0, 0, 0, u + u', 0, 0, 0, u + u', 0, 0, 0, 1, 0], 0, ?_, ?_, ?_, fun n => ?_⟩
    · intro k hk; fin_cases k <;> simp at hk ⊢
    · refine ⟨?_, by simp, by simp, by simp, by simp, by simp, by simp⟩
      intro k hk; fin_cases k <;> simp at hk ⊢
    · simp [isS]
    · beta_reduce; rw [e _ hk, v]; funext k; fin_cases k <;> simp [JJ] <;> ring
  · have hk : ∀ i j, l (TT i) = l (TT j) ↔ (id : Fin 4 → Fin 4) i = (id : Fin 4 → Fin 4) j := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [TT] <;> grind
    have v : ∀ x y z t : ℝ, run id [((1 : Fin 4), (2 : Fin 4), x), (0, 2, y), (1, 3, z), (0, 3, t)] id =
        ![x * y * z + x * y * t + x * z * t + y * z * t, x * y, z * t, 0, 0, y * t, y * z, y, x * t, x * z, x, t, z,
          0, 1] := by
      intro x y z t; funext k; fin_cases k <;> simp [run, mergeL, patl, pat] <;> ring
    refine ⟨![-2 * w ^ 2 * u' - 2 * w' ^ 2 * u + w * w', -w ^ 2 - w * w', - w' ^ 2 - w * w', w * w', 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, u * w' + u' * w, -(u * w') + u' * w, w, u * w' - u' * w, -(u * w' + u' * w), -w, w', -w', 0, 0],
      ![2 * u ^ 2 * u' + 2 * u' ^ 2 * u, u ^ 2, u' ^ 2, 0, 0, u * u', u * u', u, u * u', u * u', u, u', u', 0, 1],
      w * w', ?_, ?_, ?_, fun n => ?_⟩
    · intro k hk; fin_cases k <;> simp at hk ⊢
    · refine ⟨?_, by simp, by simp; ring, by simp, by simp, by simp, by simp⟩
      intro k hk; fin_cases k <;> simp at hk ⊢
    · simp [isS]
    · beta_reduce; rw [e _ hk, v]; funext k; fin_cases k <;> simp [JJ] <;> ring

theorem gad_DD : ∀ (m : ℕ) (hs : List (Fin 7 × ℝ × ℝ)), hs.length = m → (∀ h ∈ hs, h.1 ≠ 0 ∧ h.1 ≠ 1) →
    ∀ l, I2 l → ∀ u w u' w' : ℝ, DD fun n => run TT (gad n ((2, u, w) :: (3, u', w') :: hs)) l := by
  intro m
  induction m with
  | zero =>
    intro hs h0 _ l hl u w u' w'
    rw [List.length_eq_zero_iff.1 h0]; exact base_DD l hl u w u' w'
  | succ m ih =>
    intro hs hlen hh l hl u w u' w'
    match hs, hlen, hh with
    | (h, x, y) :: tl, hlen, hh =>
      have hlen' : tl.length = m := by simpa using hlen
      have hh' : ∀ h ∈ tl, h.1 ≠ 0 ∧ h.1 ≠ 1 := fun h hm => hh h (List.mem_cons_of_mem _ hm)
      have p : ∀ n, run TT (gad n ((2, u, w) :: (3, u', w') :: (h, x, y) :: tl)) l =
          run TT (gad n ((h, x, y) :: (2, u, w) :: (3, u', w') :: tl)) l := fun n =>
        gad_perm n (((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _)) l
      simp only [p]
      by_cases c2 : l h = l 2
      · simp only [gad_par _ h 2 _ _ _ _ _ l c2]
        exact ih tl hlen' hh' l hl _ _ _ _
      by_cases c3 : l h = l 3
      · have p3 : ∀ n, run TT (gad n ((h, x, y) :: (2, u, w) :: (3, u', w') :: tl)) l =
            run TT (gad n ((2, u, w) :: (3, x + u', y + w') :: tl)) l := fun n => by
          rw [gad_perm n ((List.Perm.swap _ _ _).cons _) l, gad_par _ h 3 _ _ _ _ _ l c3,
            gad_perm n (List.Perm.swap _ _ _) l]
        simp only [p3]
        exact ih tl hlen' hh' l hl _ _ _ _
      by_cases c4 : ∃ g ∈ tl, l h = l g.1
      · obtain ⟨⟨g, x', y'⟩, hg, hgl⟩ := c4
        obtain ⟨s, t, rfl⟩ := List.append_of_mem hg
        have p4 : ∀ n, run TT (gad n ((h, x, y) :: (2, u, w) :: (3, u', w') :: (s ++ (g, x', y') :: t))) l =
            run TT (gad n ((2, u, w) :: (3, u', w') :: (g, x + x', y + y') :: (s ++ t))) l := fun n => by
          have q : ((2, u, w) :: (3, u', w') :: (s ++ (g, x', y') :: t)).Perm
              ((g, x', y') :: (2, u, w) :: (3, u', w') :: (s ++ t)) :=
            ((List.perm_middle.cons _).cons _).trans (((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _))
          rw [gad_perm n (q.cons _) l, gad_par _ h g _ _ _ _ _ l hgl]
          exact gad_perm n ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)) l
        simp only [p4]
        refine ih _ (by simp at hlen' ⊢; omega) ?_ l hl _ _ _ _
        intro k hk
        rcases List.mem_cons.1 hk with rfl | hk
        · exact hh' (g, x', y') (by simp)
        · refine hh' k ?_
          rcases List.mem_append.1 hk with hk | hk <;> simp [hk]
      · push Not at c4
        have hh0 := hh (h, x, y) List.mem_cons_self
        have f := DD_free _ (ih tl hlen' hh' l hl u w u' w') x y
        convert f using 2 with n
        rw [gad_cons, free_step (fun p => l h ≠ l p) (hl.1 h hh0.1) (hl.2 h hh0.2) c2 c3 h
          _ ?_ _ _ l (fun p hp => hp)]
        · congr 2 <;> ring
        · intro e he
          obtain ⟨g, hg, he⟩ := List.mem_flatMap.1 he
          have hg' : l h ≠ l g.1 := by
            rcases List.mem_cons.1 hg with rfl | hg
            · exact c2
            rcases List.mem_cons.1 hg with rfl | hg
            · exact c3
            · exact c4 g hg
          have r0 := hl.1 h hh0.1
          have r1 := hl.2 h hh0.2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · exact ⟨r1, hg'⟩
          · exact ⟨r0, hg'⟩

/-- The background edges. -/
def bgc (s2 s3 r : Fin 3 → ℝ) : List (Fin 7 × Fin 7 × ℝ) :=
  [(4, 5, r 2), (4, 6, r 1), (5, 6, r 0), (3, 4, s3 0), (3, 5, s3 1), (3, 6, s3 2), (2, 4, s2 0), (2, 5, s2 1), (2, 6, s2 2)]

theorem bgc_I2 (s2 s3 r : Fin 3 → ℝ) : ∀ e ∈ bgc s2 s3 r, ∀ l, I2 l → I2 (mergeL l e.1 e.2.1) := by
  intro e he l hl
  have h : (e.1 ≠ 0 ∧ e.2.1 ≠ 0) ∧ e.1 ≠ 1 ∧ e.2.1 ≠ 1 := by
    simp only [bgc, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
  constructor
  · intro p hp; rw [ne_eq, mergeL_eq]
    have := hl.1 p hp; have := hl.1 _ h.1.1; have := hl.1 _ h.1.2; grind
  · intro p hp; rw [ne_eq, mergeL_eq]
    have := hl.2 p hp; have := hl.2 _ h.2.1; have := hl.2 _ h.2.2; grind

theorem CT_line (U s2 s3 r v : Fin 3 → ℝ) : DD fun n => CT U s2 s3 r (fun i => 1 / 2 + n * v i) := by
  have e : ∀ n, CT U s2 s3 r (fun i => 1 / 2 + n * v i) =
      lift (bgc s2 s3 r) (fun l => run TT (gad n ((2, 0, 0) :: (3, 0, 0) ::
        [(4, U 0 / 2, U 0 * v 0), (5, U 1 / 2, U 1 * v 1), (6, U 2 / 2, U 2 * v 2)])) l) id := by
    intro n
    rw [← run_append]
    unfold CT PT
    let es := bgc s2 s3 r ++ gad n ((2, 0, 0) :: (3, 0, 0) ::
        [(4, U 0 / 2, U 0 * v 0), (5, U 1 / 2, U 1 * v 1), (6, U 2 / 2, U 2 * v 2)])
    have p : es.Perm ((1, 2, 0 - n * 0) :: (0, 2, 0 + n * 0) :: (1, 3, 0 - n * 0) :: (0, 3, 0 + n * 0) ::
        (bgc s2 s3 r ++ [(1, 4, U 0 / 2 - n * (U 0 * v 0)), (1, 5, U 1 / 2 - n * (U 1 * v 1)),
          (1, 6, U 2 / 2 - n * (U 2 * v 2)), (0, 4, U 0 / 2 + n * (U 0 * v 0)), (0, 5, U 1 / 2 + n * (U 1 * v 1)),
          (0, 6, U 2 / 2 + n * (U 2 * v 2))])) :=
      List.Perm.map (fun n => es.getD n (0, 0, 0))
        (show [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18].Perm
          [9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 15, 17, 14, 16, 18] by decide)
    have z1 : 0 - n * 0 = (0:ℝ) := by ring
    have z2 : 0 + n * 0 = (0:ℝ) := by ring
    refine Eq.trans ?_ (run_perm TT p id).symm
    rw [z1, z2]
    simp only [run_zero]
    have q : ∀ i : Fin 3, U i / 2 - n * (U i * v i) = U i * (1 - (1 / 2 + n * v i)) := fun i => by ring
    have q' : ∀ i : Fin 3, U i / 2 + n * (U i * v i) = U i * (1 / 2 + n * v i) := fun i => by ring
    simp only [q, q']
    rfl
  have H := lift_ind (M := ℝ → Tab) (bgc s2 s3 r) I2 DD (bgc_I2 s2 s3 r) DD_add DD_smul
    (fun l n => run TT (gad n ((2, 0, 0) :: (3, 0, 0) ::
        [(4, U 0 / 2, U 0 * v 0), (5, U 1 / 2, U 1 * v 1), (6, U 2 / 2, U 2 * v 2)])) l)
    (fun l hl => gad_DD 3 _ rfl (by simp) l hl 0 0 0 0) id ⟨fun p hp => hp, fun p hp => hp⟩
  convert H using 2 with n
  rw [e, lift_apply]

end Three.CubeAux
