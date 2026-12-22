import Criterion.PolynomialTest

/-!
# The coefficient of the product of the six terminal edge weights in `Phi`

It is `4` when the discrete weight is `1`; see Proposition 2.2(b) of the paper.
-/

namespace KGW.PS

set_option maxRecDepth 100000

/-- A table with discrete weight 1 and no single pairs. -/
def Ry (y0 y1 y2 y3 y5 y6 y8 y9 : ℝ) : Table ℝ :=
  ![y0, y1, y2, y3, 0, y5, y6, 0, y8, y9, 0, 0, 0, 0, 1]

/-- Tables of polynomial expressions. -/
structure TE where
  a0 : Ex
  a1 : Ex
  a2 : Ex
  a3 : Ex
  a4 : Ex
  a5 : Ex
  a6 : Ex
  a7 : Ex
  a8 : Ex
  a9 : Ex
  a10 : Ex
  a11 : Ex
  a12 : Ex
  a13 : Ex
  a14 : Ex

noncomputable def evT (v : ℕ → ℝ) (T : TE) : Table ℝ :=
  ![T.a0.r v, T.a1.r v, T.a2.r v, T.a3.r v, T.a4.r v, T.a5.r v, T.a6.r v, T.a7.r v, T.a8.r v, T.a9.r v, T.a10.r v, T.a11.r v, T.a12.r v, T.a13.r v, T.a14.r v]

def edE0 (T : TE) : TE :=
  ⟨(.add T.a0 (.add T.a5 (.add T.a6 (.add T.a8 T.a9)))), (.add T.a1 (.add T.a7 T.a10)), (.add T.a2 (.add T.a11 T.a12)), (.add T.a3 T.a13), (.add T.a4 T.a14), T.a5, T.a6, T.a7, T.a8, T.a9, T.a10, T.a11, T.a12, T.a13, T.a14⟩

theorem evT_ed0 (v : ℕ → ℝ) (T : TE) : evT v (edE0 T) = ed0 1 (evT v T) := by
  funext k
  fin_cases k <;> simp only [evT, edE0, ed0, Ex.r, Matrix.cons_val] <;> simp <;> ring

def edE1 (T : TE) : TE :=
  ⟨(.add T.a0 (.add T.a2 (.add T.a3 (.add T.a8 T.a9)))), (.add T.a1 (.add T.a4 T.a10)), T.a2, T.a3, T.a4, (.add T.a5 (.add T.a11 T.a13)), (.add T.a6 T.a12), (.add T.a7 T.a14), T.a8, T.a9, T.a10, T.a11, T.a12, T.a13, T.a14⟩

theorem evT_ed1 (v : ℕ → ℝ) (T : TE) : evT v (edE1 T) = ed1 1 (evT v T) := by
  funext k
  fin_cases k <;> simp only [evT, edE1, ed1, Ex.r, Matrix.cons_val] <;> simp <;> ring

def edE2 (T : TE) : TE :=
  ⟨(.add T.a0 (.add T.a1 (.add T.a3 (.add T.a6 T.a9)))), T.a1, (.add T.a2 (.add T.a4 T.a12)), T.a3, T.a4, (.add T.a5 (.add T.a7 T.a13)), T.a6, T.a7, (.add T.a8 T.a10), T.a9, T.a10, (.add T.a11 T.a14), T.a12, T.a13, T.a14⟩

theorem evT_ed2 (v : ℕ → ℝ) (T : TE) : evT v (edE2 T) = ed2 1 (evT v T) := by
  funext k
  fin_cases k <;> simp only [evT, edE2, ed2, Ex.r, Matrix.cons_val] <;> simp <;> ring

def edE3 (T : TE) : TE :=
  ⟨(.add T.a0 (.add T.a2 (.add T.a3 (.add T.a5 T.a6)))), (.add T.a1 (.add T.a4 T.a7)), T.a2, T.a3, T.a4, T.a5, T.a6, T.a7, (.add T.a8 T.a11), (.add T.a9 (.add T.a12 T.a13)), (.add T.a10 T.a14), T.a11, T.a12, T.a13, T.a14⟩

theorem evT_ed3 (v : ℕ → ℝ) (T : TE) : evT v (edE3 T) = ed3 1 (evT v T) := by
  funext k
  fin_cases k <;> simp only [evT, edE3, ed3, Ex.r, Matrix.cons_val] <;> simp <;> ring

def edE4 (T : TE) : TE :=
  ⟨(.add T.a0 (.add T.a1 (.add T.a3 (.add T.a5 T.a8)))), T.a1, (.add T.a2 (.add T.a4 T.a11)), T.a3, T.a4, T.a5, (.add T.a6 T.a7), T.a7, T.a8, (.add T.a9 (.add T.a10 T.a13)), T.a10, T.a11, (.add T.a12 T.a14), T.a13, T.a14⟩

theorem evT_ed4 (v : ℕ → ℝ) (T : TE) : evT v (edE4 T) = ed4 1 (evT v T) := by
  funext k
  fin_cases k <;> simp only [evT, edE4, ed4, Ex.r, Matrix.cons_val] <;> simp <;> ring

def edE5 (T : TE) : TE :=
  ⟨(.add T.a0 (.add T.a1 (.add T.a2 (.add T.a6 T.a8)))), T.a1, T.a2, (.add T.a3 T.a4), T.a4, (.add T.a5 (.add T.a7 T.a11)), T.a6, T.a7, T.a8, (.add T.a9 (.add T.a10 T.a12)), T.a10, T.a11, T.a12, (.add T.a13 T.a14), T.a14⟩

theorem evT_ed5 (v : ℕ → ℝ) (T : TE) : evT v (edE5 T) = ed5 1 (evT v T) := by
  funext k
  fin_cases k <;> simp only [evT, edE5, ed5, Ex.r, Matrix.cons_val] <;> simp <;> ring

/-- `PhiP` for expressions, with few multiplications. -/
def phC (Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3 : Ex) : Ex :=
  (fun A1 A2 A3 Z1 Z2 Z3 : Ex =>
    (fun D1 D2 D3 : Ex => (fun E1 E2 E3 : Ex =>
      (.add (.mul (.con (-1)) (.add (.mul (.mul A1 l1) (.add (.mul (.con (2)) D1) Z1)) (.add (.mul (.mul A2 l2) (.add (.mul (.con (2)) D2) Z2)) (.mul (.mul A3 l3) (.add (.mul (.con (2)) D3) Z3))))) (.add (.mul (.con (-1)) (.add (.mul l1 (.mul D2 D3)) (.add (.mul l2 (.mul D1 E3)) (.add (.mul l3 (.mul D1 D2)) (.mul Z1 (.add (.mul l2 E3) (.mul D2 l3))))))) (.add (.mul (.con (-4)) (.add (.mul (.con (4)) (.mul (.mul Z (.mul h0 h1)) (.mul h2 h3))) (.add (.mul (.mul h0 h0) (.mul p01 (.mul p02 p03))) (.add (.mul (.mul h1 h1) (.mul p01 (.mul p12 p13))) (.add (.mul (.mul h2 h2) (.mul p02 (.mul p12 p23))) (.mul (.mul h3 h3) (.mul p03 (.mul p13 p23)))))))) (.mul (.con (4)) (.add (.mul (.add (.mul (.mul h0 h1) p01) (.mul (.mul h2 h3) p23)) E1) (.add (.mul (.add (.mul (.mul h0 h2) p02) (.mul (.mul h1 h3) p13)) E2) (.mul (.add (.mul (.mul h0 h3) p03) (.mul (.mul h1 h2) p12)) E3))))))))
      (.add D1 Z1) (.add D2 Z2) (.add D3 Z3))
    (.add A2 (.add A3 (.mul (.con (-1)) A1))) (.add A1 (.add A3 (.mul (.con (-1)) A2))) (.add A1 (.add A2 (.mul (.con (-1)) A3))))
  (.mul p01 p23) (.mul p02 p13) (.mul p03 p12) (.mul Z l1) (.mul Z l2) (.mul Z l3)

theorem ev_phC (v : ℕ → ℝ) (Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3 : Ex) : (phC Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3).r v =
    PhiP (Z.r v) (p01.r v) (p02.r v) (p03.r v) (p12.r v) (p13.r v) (p23.r v) (h0.r v) (h1.r v) (h2.r v) (h3.r v) (l1.r v) (l2.r v) (l3.r v) := by
  simp only [phC, Ex.r, PhiP]
  push_cast
  ring

/-- `Phi` of a table of expressions. -/
def phT (T : TE) : Ex := phC
  (.add T.a0 (.add T.a1 (.add T.a2 (.add T.a3 (.add T.a4 (.add T.a5 (.add T.a6 (.add T.a7 (.add T.a8 (.add T.a9 (.add T.a10 (.add T.a11 (.add T.a12 (.add T.a13 T.a14))))))))))))))
  (.add T.a0 (.add T.a1 (.add T.a2 (.add T.a3 T.a4))))
  (.add T.a0 (.add T.a1 (.add T.a5 (.add T.a6 T.a7))))
  (.add T.a0 (.add T.a2 (.add T.a5 (.add T.a8 T.a11))))
  (.add T.a0 (.add T.a1 (.add T.a8 (.add T.a9 T.a10))))
  (.add T.a0 (.add T.a2 (.add T.a6 (.add T.a9 T.a12))))
  (.add T.a0 (.add T.a3 (.add T.a5 (.add T.a9 T.a13))))
  (.add T.a0 T.a9)
  (.add T.a0 T.a5)
  (.add T.a0 T.a2)
  (.add T.a0 T.a1)
  (.add T.a0 (.add T.a3 (.mul (.con (-1)) (.add T.a6 T.a8))))
  (.add T.a0 (.add T.a6 (.mul (.con (-1)) (.add T.a3 T.a8))))
  (.add T.a0 (.add T.a8 (.mul (.con (-1)) (.add T.a3 T.a6))))

theorem ev_phT (v : ℕ → ℝ) (T : TE) : (phT T).r v = Ph (evT v T) := by
  rw [phT, ev_phC, Ph]
  congr 1 <;> simp only [Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3,
    Ex.r, evT, Matrix.cons_val] <;> push_cast <;> ring

def dT5 (T : TE) : Ex := .add (phT (edE5 T)) (.mul (.con (-1)) (phT T))
def dT4 (T : TE) : Ex := .add (dT5 (edE4 T)) (.mul (.con (-1)) (dT5 T))
def dT3 (T : TE) : Ex := .add (dT4 (edE3 T)) (.mul (.con (-1)) (dT4 T))
def dT2 (T : TE) : Ex := .add (dT3 (edE2 T)) (.mul (.con (-1)) (dT3 T))
def dT1 (T : TE) : Ex := .add (dT2 (edE1 T)) (.mul (.con (-1)) (dT2 T))
def dT0 (T : TE) : Ex := .add (dT1 (edE0 T)) (.mul (.con (-1)) (dT1 T))

theorem ev_dT (v : ℕ → ℝ) (T : TE) :
    (dT0 T).r v = op true true true true true true (Fw (evT v T)) 0 0 0 0 0 0 := by
  simp only [dT0, dT1, dT2, dT3, dT4, dT5, Ex.r, ev_phT, evT_ed0, evT_ed1, evT_ed2, evT_ed3, evT_ed4,
    evT_ed5, op, op0, op1, op2, op3, op4, op5, kz, Fw, edAll, ed0_zero, ed1_zero, ed2_zero, ed3_zero,
    ed4_zero, ed5_zero]
  push_cast
  ring

/-- The general table with discrete weight 1, no single pairs and zero full block. -/
def T0E : TE :=
  ⟨.con 0, .var 0, .var 1, .var 2, .con 0, .var 3, .var 4, .con 0, .var 5, .var 6, .con 0, .con 0, .con 0, .con 0, .con 1⟩

def EK : Ex := .add (dT0 T0E) (.con (-4))

/-- The test point. -/
def pt (k5 k6 : ℕ) : ℕ → ℕ
  | 0 => 2^42
  | 1 => 2^230
  | 2 => 2^1170
  | 3 => 2^5872
  | 4 => 2^29380
  | 5 => k5
  | 6 => k6
  | _ => 0

theorem bd : ∀ j < 5, EK.n (fun i => if i < 5 then tr (pt 5 5) j i else pt 5 5 i) < pt 5 5 j := by
  decide +kernel

theorem dg : ∀ i < 7, EK.d i ≤ 5 := by decide +kernel

theorem zz00 : EK.z (fun i => (pt 0 0 i : ℤ)) = 0 := by decide +kernel
theorem zz01 : EK.z (fun i => (pt 0 1 i : ℤ)) = 0 := by decide +kernel
theorem zz02 : EK.z (fun i => (pt 0 2 i : ℤ)) = 0 := by decide +kernel
theorem zz03 : EK.z (fun i => (pt 0 3 i : ℤ)) = 0 := by decide +kernel
theorem zz04 : EK.z (fun i => (pt 0 4 i : ℤ)) = 0 := by decide +kernel
theorem zz05 : EK.z (fun i => (pt 0 5 i : ℤ)) = 0 := by decide +kernel
theorem zz10 : EK.z (fun i => (pt 1 0 i : ℤ)) = 0 := by decide +kernel
theorem zz11 : EK.z (fun i => (pt 1 1 i : ℤ)) = 0 := by decide +kernel
theorem zz12 : EK.z (fun i => (pt 1 2 i : ℤ)) = 0 := by decide +kernel
theorem zz13 : EK.z (fun i => (pt 1 3 i : ℤ)) = 0 := by decide +kernel
theorem zz14 : EK.z (fun i => (pt 1 4 i : ℤ)) = 0 := by decide +kernel
theorem zz15 : EK.z (fun i => (pt 1 5 i : ℤ)) = 0 := by decide +kernel
theorem zz20 : EK.z (fun i => (pt 2 0 i : ℤ)) = 0 := by decide +kernel
theorem zz21 : EK.z (fun i => (pt 2 1 i : ℤ)) = 0 := by decide +kernel
theorem zz22 : EK.z (fun i => (pt 2 2 i : ℤ)) = 0 := by decide +kernel
theorem zz23 : EK.z (fun i => (pt 2 3 i : ℤ)) = 0 := by decide +kernel
theorem zz24 : EK.z (fun i => (pt 2 4 i : ℤ)) = 0 := by decide +kernel
theorem zz25 : EK.z (fun i => (pt 2 5 i : ℤ)) = 0 := by decide +kernel
theorem zz30 : EK.z (fun i => (pt 3 0 i : ℤ)) = 0 := by decide +kernel
theorem zz31 : EK.z (fun i => (pt 3 1 i : ℤ)) = 0 := by decide +kernel
theorem zz32 : EK.z (fun i => (pt 3 2 i : ℤ)) = 0 := by decide +kernel
theorem zz33 : EK.z (fun i => (pt 3 3 i : ℤ)) = 0 := by decide +kernel
theorem zz34 : EK.z (fun i => (pt 3 4 i : ℤ)) = 0 := by decide +kernel
theorem zz35 : EK.z (fun i => (pt 3 5 i : ℤ)) = 0 := by decide +kernel
theorem zz40 : EK.z (fun i => (pt 4 0 i : ℤ)) = 0 := by decide +kernel
theorem zz41 : EK.z (fun i => (pt 4 1 i : ℤ)) = 0 := by decide +kernel
theorem zz42 : EK.z (fun i => (pt 4 2 i : ℤ)) = 0 := by decide +kernel
theorem zz43 : EK.z (fun i => (pt 4 3 i : ℤ)) = 0 := by decide +kernel
theorem zz44 : EK.z (fun i => (pt 4 4 i : ℤ)) = 0 := by decide +kernel
theorem zz45 : EK.z (fun i => (pt 4 5 i : ℤ)) = 0 := by decide +kernel
theorem zz50 : EK.z (fun i => (pt 5 0 i : ℤ)) = 0 := by decide +kernel
theorem zz51 : EK.z (fun i => (pt 5 1 i : ℤ)) = 0 := by decide +kernel
theorem zz52 : EK.z (fun i => (pt 5 2 i : ℤ)) = 0 := by decide +kernel
theorem zz53 : EK.z (fun i => (pt 5 3 i : ℤ)) = 0 := by decide +kernel
theorem zz54 : EK.z (fun i => (pt 5 4 i : ℤ)) = 0 := by decide +kernel
theorem zz55 : EK.z (fun i => (pt 5 5 i : ℤ)) = 0 := by decide +kernel

theorem zz : ∀ k5 < 6, ∀ k6 < 6, EK.z (fun i => (pt k5 k6 i : ℤ)) = 0 := by
  intro k5 h5 k6 h6
  interval_cases k5 <;> interval_cases k6
  · exact zz00
  · exact zz01
  · exact zz02
  · exact zz03
  · exact zz04
  · exact zz05
  · exact zz10
  · exact zz11
  · exact zz12
  · exact zz13
  · exact zz14
  · exact zz15
  · exact zz20
  · exact zz21
  · exact zz22
  · exact zz23
  · exact zz24
  · exact zz25
  · exact zz30
  · exact zz31
  · exact zz32
  · exact zz33
  · exact zz34
  · exact zz35
  · exact zz40
  · exact zz41
  · exact zz42
  · exact zz43
  · exact zz44
  · exact zz45
  · exact zz50
  · exact zz51
  · exact zz52
  · exact zz53
  · exact zz54
  · exact zz55

theorem EK_zero (v : ℕ → ℝ) : EK.r v = 0 := by
  refine EK.grid 6 (dg 6 (by norm_num)) v fun k6 h6 => ?_
  refine EK.grid 5 (dg 5 (by norm_num)) _ fun k5 h5 => ?_
  -- variables beyond the seventh do not occur: set them to zero
  have hw : ∀ w : ℕ → ℝ, EK.r w = EK.r (fun i => if i < 7 then w i else 0) := by
    intro w
    have e1 := ev_dT w T0E
    have e2 := ev_dT (fun i => if i < 7 then w i else 0) T0E
    have e3 : evT w T0E = evT (fun i => if i < 7 then w i else 0) T0E := by
      simp [evT, T0E, Ex.r]
    change (dT0 T0E).r w + _ = (dT0 T0E).r _ + _
    rw [e1, e2, e3]; rfl
  rw [hw]
  refine EK.test 5 (pt k5 k6) (fun j hj => ?_) (zz k5 h5 k6 h6) _ (fun i hi => ?_)
  · have h1 : ∀ i, pt k5 k6 i ≤ pt 5 5 i := by
      intro i
      unfold pt
      split <;> first | exact le_rfl | omega
    refine lt_of_le_of_lt (EK.n_mono fun i => ?_) ((bd j hj).trans_le (le_of_eq ?_))
    · split_ifs
      · unfold tr; split_ifs
        · exact h1 i
        · exact le_rfl
      · exact h1 i
    · interval_cases j <;> rfl
  · by_cases h7 : i < 7
    · interval_cases i
      · simp [pt, Function.update]
      · simp [pt, Function.update]
    · rw [if_neg h7]
      have : pt k5 k6 i = 0 := by
        obtain ⟨m, rfl⟩ : ∃ m, i = m + 7 := ⟨i - 7, by omega⟩
        rfl
      rw [this]; simp

/-! The direction in which all pair and triple marginals, `l_k` and the total are constant. -/

def nu (s : ℝ) (T : Table ℝ) : Table ℝ :=
  ![T 0 + s, T 1 - s, T 2 - s, T 3 + s, T 4, T 5 - s, T 6 + s, T 7, T 8 + s, T 9 - s, T 10, T 11, T 12,
    T 13, T 14]

theorem Ph_nu (s : ℝ) (T : Table ℝ) : Ph (nu s T) = Ph T := by
  unfold Ph
  congr 1 <;> simp only [Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3,
    nu, Matrix.cons_val] <;> ring

theorem ed0_nu (s w : ℝ) (T : Table ℝ) : ed0 w (nu s T) = nu s (ed0 w T) := by
  funext k; fin_cases k <;> simp only [ed0, nu, Matrix.cons_val] <;> simp <;> ring
theorem ed1_nu (s w : ℝ) (T : Table ℝ) : ed1 w (nu s T) = nu s (ed1 w T) := by
  funext k; fin_cases k <;> simp only [ed1, nu, Matrix.cons_val] <;> simp <;> ring
theorem ed2_nu (s w : ℝ) (T : Table ℝ) : ed2 w (nu s T) = nu s (ed2 w T) := by
  funext k; fin_cases k <;> simp only [ed2, nu, Matrix.cons_val] <;> simp <;> ring
theorem ed3_nu (s w : ℝ) (T : Table ℝ) : ed3 w (nu s T) = nu s (ed3 w T) := by
  funext k; fin_cases k <;> simp only [ed3, nu, Matrix.cons_val] <;> simp <;> ring
theorem ed4_nu (s w : ℝ) (T : Table ℝ) : ed4 w (nu s T) = nu s (ed4 w T) := by
  funext k; fin_cases k <;> simp only [ed4, nu, Matrix.cons_val] <;> simp <;> ring
theorem ed5_nu (s w : ℝ) (T : Table ℝ) : ed5 w (nu s T) = nu s (ed5 w T) := by
  funext k; fin_cases k <;> simp only [ed5, nu, Matrix.cons_val] <;> simp <;> ring

theorem Fw_nu (s : ℝ) (T : Table ℝ) : Fw (nu s T) = Fw T := by
  funext w0 w1 w2 w3 w4 w5
  simp only [Fw, edAll, ed0_nu, ed1_nu, ed2_nu, ed3_nu, ed4_nu, ed5_nu, Ph_nu]

theorem top4 (y0 y1 y2 y3 y5 y6 y8 y9 : ℝ) :
    op true true true true true true (Fw (Ry y0 y1 y2 y3 y5 y6 y8 y9)) 0 0 0 0 0 0 = 4 := by
  have h := EK_zero (fun i => match i with
    | 0 => y1 + y0 | 1 => y2 + y0 | 2 => y3 - y0 | 3 => y5 + y0 | 4 => y6 - y0 | 5 => y8 - y0
    | 6 => y9 + y0 | _ => 0)
  have e : Ry y0 y1 y2 y3 y5 y6 y8 y9 = nu y0 (evT (fun i => match i with
    | 0 => y1 + y0 | 1 => y2 + y0 | 2 => y3 - y0 | 3 => y5 + y0 | 4 => y6 - y0 | 5 => y8 - y0
    | 6 => y9 + y0 | _ => 0) T0E) := by
    funext k; fin_cases k <;> simp [Ry, nu, evT, T0E, Ex.r]
  rw [e, Fw_nu, ← ev_dT]
  change (dT0 T0E).r _ + ((-4 : ℤ) : ℝ) = 0 at h
  push_cast at h
  linarith

end KGW.PS
