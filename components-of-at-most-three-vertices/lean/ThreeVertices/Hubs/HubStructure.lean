import ThreeVertices.Hubs.HubTable

/-! # The structure of `TH` in the weights: splitting at terminal 0, symmetry, degree -/

open KGW KGW.PS Finset

namespace Three.HubAux

set_option maxRecDepth 20000

/-- Terminals 0 and 1 exchanged. -/
def sw (T : Tab) : Tab := ![T 0, T 1, T 2, T 3, T 4, T 9, T 8, T 10, T 6, T 5, T 7, T 12, T 11, T 13, T 14]

theorem sw_eq (T : Tab) : permT (Equiv.swap 0 1) T = sw T := permT_swap01 T

/-- The direction `J` of `J_st`. -/
def Jd : Tab := ![-1, 1, 1, -1, 0, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0]

macro "tabext" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  funext k
  fin_cases k <;>
    simp only [$l,*, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val] <;> ring))

theorem iso0_add (S T : Tab) : iso0 (S + T) = iso0 S + iso0 T := by tabext [iso0]
theorem iso0_sub (S T : Tab) : iso0 (S - T) = iso0 S - iso0 T := by tabext [iso0]
theorem iso0_smul (c : ℝ) (T : Tab) : iso0 (c • T) = c • iso0 T := by tabext [iso0]
theorem iso0_iso0 (T : Tab) : iso0 (iso0 T) = iso0 T := by tabext [iso0]
theorem sw_sw (T : Tab) : sw (sw T) = T := by tabext [sw]

/-- Terminal 0 is placed at the hub 1; terminal 1 is joined to it with weight `b` and to the hub 2 with weight `c`. -/
def Sa (T : Tab) (b c : ℝ) : Tab := ed0 b (sw (iso0 (sw T) + c • sw T))

/-- `iso0` of `Sa T b c`. -/
def E0 (T : Tab) (b c : ℝ) : Tab := ![0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    T 0*(b + c) + T 5*(b*c + b) + T 6*b*c + T 8*b*c + T 9*(b*c + c),
    T 1*(b + c) + T 10*(b*c + c) + T 6*b + T 7*(b*c + b) + T 8*c,
    0,
    T 11*(b*c + b) + T 12*(b*c + c) + T 2*(b + c) + T 6*c + T 8*b,
    T 0 + T 13*(b*c + b + c + 1) + T 3*(b + c + 1) + T 5*(c + 1) + T 9*(b + 1),
    T 1 + T 10*(b + 1) + T 11*(c + 1) + T 12*(b + 1) + T 14*(b*c + b + c + 1) + T 2 + T 4*(b + c + 1) + T 6 + T 7*(c + 1) + T 8]

/-- Terminal 0 joined to both hubs. -/
def Xh (T : Tab) (b c : ℝ) : Tab := ![T 5*(b + c) + T 6*(b + c) + T 8*(b + c) + T 9*(b + c),
    T 10*(b + c) + T 7*(b + c),
    T 11*(b + c) + T 12*(b + c),
    T 13*(b + c),
    T 14*(b + c),
    T 5 + T 6 + T 8 + T 9,
    0,
    T 10 + T 7,
    0,
    0,
    0,
    T 11 + T 12,
    0,
    T 13,
    T 14]

theorem Sa_eq (T : Tab) (b c : ℝ) : Sa T b c = ![T 0*(b + c) + T 5*(b*c + b) + T 6*b*c + T 8*b*c + T 9*b*c,
    T 1*(b + c) + T 10*b*c + T 6*b + T 7*(b*c + b),
    T 11*(b*c + b) + T 12*b*c + T 2*(b + c) + T 8*b,
    T 13*(b*c + b) + T 3*(b + c) + T 9*b,
    T 10*b + T 12*b + T 14*(b*c + b) + T 4*(b + c),
    T 0 + T 5*(c + 1),
    T 6*c,
    T 1 + T 6 + T 7*(c + 1),
    T 8*c,
    T 9*c,
    T 10*c,
    T 11*(c + 1) + T 2 + T 8,
    T 12*c,
    T 13*(c + 1) + T 3 + T 9,
    T 10 + T 12 + T 14*(c + 1) + T 4] := by
  tabext [Sa, ed0, sw, iso0]

theorem iso0_Sa (T : Tab) (b c : ℝ) : iso0 (Sa T b c) = E0 T b c := by tabext [Sa_eq, iso0, E0]

theorem iso0_Sb (T : Tab) (b c : ℝ) : iso0 (Sa (sw T) c b) = E0 T b c := by tabext [Sa_eq, iso0, E0, sw]

theorem iso0_E0 (T : Tab) (b c : ℝ) : iso0 (E0 T b c) = E0 T b c := by rw [← iso0_Sa, iso0_iso0]

theorem TH_split (T : Tab) (a0 a1 b c : ℝ) : TH T ![a0, a1] ![b, c] =
    E0 T b c + a0 • Sa T b c + a1 • Sa (sw T) c b + (a0 * a1) • Xh T b c := by
  tabext [TH_eq, Sa_eq, E0, sw, Xh]

/-- On a side of the square, terminal 0 is pendant. -/
theorem TH_side (T : Tab) (a b c : ℝ) : TH T ![a, 0] ![b, c] = iso0 (Sa T b c) + a • Sa T b c := by
  rw [TH_split, iso0_Sa, zero_smul, mul_zero, zero_smul, add_zero, add_zero]

theorem TH_sw (T : Tab) (a0 a1 b0 b1 : ℝ) : TH (sw T) ![a1, a0] ![b1, b0] = TH T ![a0, a1] ![b0, b1] := by
  tabext [TH_eq, sw]

theorem TH_rev (T : Tab) (a0 a1 b0 b1 : ℝ) : TH T ![b0, b1] ![a0, a1] = sw (TH T ![a0, a1] ![b0, b1]) := by
  tabext [TH_eq, sw]

noncomputable def dS (T : Tab) (r q : ℝ) : Tab := ![(T 0*q^2 + 2*T 0*q*r + T 0*r^2 + T 5*q^2*r + T 5*q*r^2 + T 5*r^2 + T 6*q^2*r + T 6*q*r^2 + T 8*q^2*r + T 8*q*r^2 + T 9*q^2*r + T 9*q^2 + T 9*q*r^2)/4,
    (T 1*q^2 + 2*T 1*q*r + T 1*r^2 + T 10*q^2*r + T 10*q^2 + T 10*q*r^2 + T 6*r^2 + T 7*q^2*r + T 7*q*r^2 + T 7*r^2 + T 8*q^2)/4,
    T 11*(q^2*r/4 + q*r^2/4 + r^2/4) + T 12*(q^2*r/4 + q^2/4 + q*r^2/4) + T 2*(q^2/4 + q*r/2 + r^2/4) + T 6*q^2/4 + T 8*r^2/4,
    T 13*(q^2*r/4 + q^2/4 + q*r^2/4 + r^2/4) + T 3*(q^2/4 + q*r/2 + r^2/4) + T 5*q^2/4 + T 9*r^2/4,
    (T 10*r^2 + T 11*q^2 + T 12*r^2 + T 14*q^2*r + T 14*q^2 + T 14*q*r^2 + T 14*r^2 + T 4*q^2 + 2*T 4*q*r + T 4*r^2 + T 7*q^2)/4,
    T 0*(q/2 + r/2) + T 5*(q*r/2 + r/2) + T 6*q*r/4 + T 8*q*r/4 + T 9*(q*r/2 + q/2),
    q*r*(T 6 + T 8)/4,
    (T 1*q + T 1*r + T 10*q*r + T 10*q + T 6*r + T 7*q*r + T 7*r + T 8*q)/2,
    q*r*(T 6 + T 8)/4,
    T 0*(q/2 + r/2) + T 5*(q*r/2 + r/2) + T 6*q*r/4 + T 8*q*r/4 + T 9*(q*r/2 + q/2),
    (T 1*q + T 1*r + T 10*q*r + T 10*q + T 6*r + T 7*q*r + T 7*r + T 8*q)/2,
    (T 11*q*r + T 11*r + T 12*q*r + T 12*q + T 2*q + T 2*r + T 6*q + T 8*r)/2,
    (T 11*q*r + T 11*r + T 12*q*r + T 12*q + T 2*q + T 2*r + T 6*q + T 8*r)/2,
    T 0 + T 13*(q*r + q + r + 1) + T 3*(q + r + 1) + T 5*(q + 1) + T 9*(r + 1),
    T 1 + T 10*(r + 1) + T 11*(q + 1) + T 12*(r + 1) + T 14*(q*r + q + r + 1) + T 2 + T 4*(q + r + 1) + T 6 + T 7*(q + 1) + T 8]

noncomputable def dV (T : Tab) (r q e f : ℝ) : Tab := ![0,
    0,
    0,
    0,
    0,
    T 0*(e + f) + T 5*(e*q + e) + T 6*(e*q/2 + f*r/2) + T 8*(e*q/2 + f*r/2) + T 9*(f*r + f),
    (T 6 - T 8)*(e*q - f*r)/2,
    T 1*(e + f) + T 10*(f*r + f) + T 6*e + T 7*(e*q + e) + T 8*f,
    -(T 6 - T 8)*(e*q - f*r)/2,
    T 0*(-e - f) + T 5*(-e*q - e) + T 6*(-e*q/2 - f*r/2) + T 8*(-e*q/2 - f*r/2) + T 9*(-f*r - f),
    T 1*(-e - f) + T 10*(-f*r - f) - T 6*e + T 7*(-e*q - e) - T 8*f,
    T 11*(e*q + e) + T 12*(f*r + f) + T 2*(e + f) + T 6*f + T 8*e,
    T 11*(-e*q - e) + T 12*(-f*r - f) + T 2*(-e - f) - T 6*f - T 8*e,
    0,
    0]

noncomputable def dU (T : Tab) (r q e f : ℝ) : Tab := ![-T 0*e^2 - 2*T 0*e*f - T 0*f^2 - T 5*e^2*q - T 5*e^2 - T 5*f^2*r - T 6*e^2*q + T 6*e*f - T 6*f^2*r - T 8*e^2*q + T 8*e*f - T 8*f^2*r - T 9*e^2*q - T 9*f^2*r - T 9*f^2,
    -T 1*e^2 - 2*T 1*e*f - T 1*f^2 - T 10*e^2*q - T 10*f^2*r - T 10*f^2 - T 6*e^2 - T 6*e*f - T 7*e^2*q - T 7*e^2 - T 7*f^2*r - T 8*e*f - T 8*f^2,
    -T 11*e^2*q - T 11*e^2 - T 11*f^2*r - T 12*e^2*q - T 12*f^2*r - T 12*f^2 - T 2*e^2 - 2*T 2*e*f - T 2*f^2 - T 6*e*f - T 6*f^2 - T 8*e^2 - T 8*e*f,
    -T 13*e^2*q - T 13*e^2 - T 13*f^2*r - T 13*f^2 - T 3*e^2 - 2*T 3*e*f - T 3*f^2 - T 5*f^2 + T 6*e*f + T 8*e*f - T 9*e^2,
    -T 10*e^2 - T 11*f^2 - T 12*e^2 - T 14*e^2*q - T 14*e^2 - T 14*f^2*r - T 14*f^2 - T 4*e^2 - 2*T 4*e*f - T 4*f^2 - T 7*f^2,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0]

/-- Equation (6.1) of the paper: the structure on a line through the centre. -/
theorem TH_dec (T : Tab) (r q e f n : ℝ) :
    TH T ![r / 2 + n * e, q / 2 + n * f] ![r / 2 - n * e, q / 2 - n * f] =
      dS T r q + n • dV T r q e f + n ^ 2 • dU T r q e f + (n ^ 2 * (e * f * (T 6 + T 8))) • Jd := by
  tabext [TH_eq, dS, dV, dU, Jd]

theorem dU_supp (T : Tab) (r q e f : ℝ) (k : Fin 15) (hk : 5 ≤ k.val) : dU T r q e f k = 0 := by
  fin_cases k <;> first | (exfalso; revert hk; decide) | rfl

theorem dV_supp (T : Tab) (r q e f : ℝ) (k : Fin 15) (hk : k.val < 5) : dV T r q e f k = 0 := by
  fin_cases k <;> first | (exfalso; revert hk; decide) | rfl

theorem dV_anti (T : Tab) (r q e f : ℝ) : dV T r q e f 9 = - dV T r q e f 5 ∧ dV T r q e f 8 = - dV T r q e f 6 ∧
    dV T r q e f 10 = - dV T r q e f 7 ∧ dV T r q e f 12 = - dV T r q e f 11 ∧ dV T r q e f 13 = 0 ∧ dV T r q e f 14 = 0 := by
  simp only [dV, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring

theorem dS_symm (T : Tab) (r q : ℝ) : dS T r q 9 = dS T r q 5 ∧ dS T r q 8 = dS T r q 6 ∧
    dS T r q 10 = dS T r q 7 ∧ dS T r q 12 = dS T r q 11 := by
  simp only [dS, Matrix.cons_val, and_self]

theorem TH_14 (T : Tab) (a0 a1 b0 b1 : ℝ) : TH T ![a0, a1] ![b0, b1] 14 =
    T 1 + T 2 + T 4 * (a0 + a1 + b0 + b1 + 1) + T 6 + T 7 * (a1 + b1 + 1) + T 8 + T 10 * (a0 + b0 + 1)
      + T 11 * (a1 + b1 + 1) + T 12 * (a0 + b0 + 1) + T 14 * ((a0 + b0 + 1) * (a1 + b1 + 1)) := by
  rw [TH_eq]; simp only [Matrix.cons_val]; ring

theorem TH_cont {X : Type*} [TopologicalSpace X] {T : X → Tab} {a0 a1 b0 b1 : X → ℝ} (hT : Continuous T)
    (h0 : Continuous a0) (h1 : Continuous a1) (h2 : Continuous b0) (h3 : Continuous b1) :
    Continuous fun x => TH (T x) ![a0 x, a1 x] ![b0 x, b1 x] := by
  have h : ∀ k, Continuous fun x => T x k := fun k => (continuous_apply k).comp hT
  apply continuous_pi
  intro k
  simp only [TH_eq]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    fun_prop

theorem Sa_cont (T : Tab) {X : Type*} [TopologicalSpace X] {b c : X → ℝ} (h2 : Continuous b) (h3 : Continuous c) :
    Continuous fun x => Sa T (b x) (c x) := by
  apply continuous_pi
  intro k
  simp only [Sa_eq]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    fun_prop

theorem E0_cont (T : Tab) {X : Type*} [TopologicalSpace X] {b c : X → ℝ} (h2 : Continuous b) (h3 : Continuous c) :
    Continuous fun x => E0 T (b x) (c x) := by
  apply continuous_pi
  intro k
  simp only [E0]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    fun_prop

theorem Xh_cont (T : Tab) {X : Type*} [TopologicalSpace X] {b c : X → ℝ} (h2 : Continuous b) (h3 : Continuous c) :
    Continuous fun x => Xh T (b x) (c x) := by
  apply continuous_pi
  intro k
  simp only [Xh]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    fun_prop

end Three.HubAux
