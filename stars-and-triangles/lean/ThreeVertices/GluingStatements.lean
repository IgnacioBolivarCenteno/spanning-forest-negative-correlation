import ThreeVertices.Statements

/-!
# Definitions and statements for the gluing theorem (steps 3 and 5 to 10 of `README.md`)

No square roots, no paths, and no sign conditions on the entries of a table.
The indices 0, 1, 2 here are 1, 2, 3 in the paper. `cof`, `ip`, `Dat`, `dat` are defined in `Defs.lean`.
-/

open KGW KGW.PS Finset Matrix

namespace Three

abbrev V3 := Fin 3 → ℝ
/-- Elements `g = (e, x)`. -/
abbrev W6 := V3 × V3

def det3 (a b c : V3) : ℝ := crossProduct a b ⬝ᵥ c

/-! ## The forms `q`, `wedge`, `phi` and the number `Psi`, for free parameters `U, S, r, h, κ` -/

def qf (U S : M3) (g g' : W6) : ℝ := g.1 ⬝ᵥ (U *ᵥ g'.1) + g.2 ⬝ᵥ (S *ᵥ g'.2)
def wdg (U S : M3) (g g' : W6) : ℝ := qf U S g g * qf U S g' g' - qf U S g g' ^ 2
def phf (S r : M3) (h ka : ℝ) (g₁ g₂ g₃ : W6) : ℝ :=
  ka * det3 g₁.2 g₂.2 g₃.2 + h * det3 g₁.1 g₂.1 g₃.1
    - crossProduct g₁.1 g₂.1 ⬝ᵥ (r *ᵥ (S *ᵥ g₃.2)) - crossProduct g₂.1 g₃.1 ⬝ᵥ (r *ᵥ (S *ᵥ g₁.2))
    - crossProduct g₃.1 g₁.1 ⬝ᵥ (r *ᵥ (S *ᵥ g₂.2))
def PsiF (U S r : M3) (h ka : ℝ) : ℝ := U.det - ip U (r * S * r.transpose) + 2 * ka * r.det - h ^ 2
/-- Determinant of the 3x3 Gram matrix. -/
def gram3 (U S : M3) (g₁ g₂ g₃ : W6) : ℝ :=
  (!![qf U S g₁ g₁, qf U S g₁ g₂, qf U S g₁ g₃; qf U S g₁ g₂, qf U S g₂ g₂, qf U S g₂ g₃;
      qf U S g₁ g₃, qf U S g₂ g₃, qf U S g₃ g₃] : M3).det
/-- The two-vector inequality (TV). -/
def TV (U S r : M3) (h ka : ℝ) : Prop := ∀ g₁ g₂ g₃, phf S r h ka g₁ g₂ g₃ ^ 2 ≤ wdg U S g₁ g₂ * qf U S g₃ g₃

/-! ## The derived quantities of a data set with the vector `j` -/

namespace Dat
variable (d : Dat) (j : V3)
def gal : ℝ := 1 + j ⬝ᵥ (d.B *ᵥ j)
def gDl : M3 := d.B + Matrix.vecMulVec (d.B *ᵥ j) (d.B *ᵥ j)
def gS : M3 := cof (d.gDl j)
def gka : ℝ := (d.gDl j).det
noncomputable def gX : M3 := (d.B.det)⁻¹ • (d.D * d.B)
noncomputable def gr : M3 := (d.B.det)⁻¹ • (cof d.D + d.Y * d.B)
noncomputable def gU : M3 := d.A - d.gX * d.gS j * d.gX.transpose
noncomputable def gh : ℝ := d.a + ip (d.gX * d.gS j) d.gr - d.gka j * d.gX.det
noncomputable def gPsi : ℝ := PsiF (d.gU j) (d.gS j) d.gr (d.gh j) (d.gka j)
/-- (TV) for the data set. -/
def gTV : Prop := TV (d.gU j) (d.gS j) d.gr (d.gh j) (d.gka j)
/-- Change of frame. -/
def fr (P : M3) : Dat := ⟨d.a, d.A, P.transpose * d.B * P, d.D * cof P, d.Y * cof P⟩
/-- Retained data (step 5). -/
def Retained : Prop := d.B.PosDef ∧ (d.gU j).PosDef ∧
  (d.gr * d.gS j * d.gr.transpose) 2 2 < cof (d.gU j) 2 2 ∧ 0 ≤ d.gPsi j
end Dat

/-! ## Statements -/

/-- Proposition 3.1, in the form of step 3. -/
def nf_st : Prop := ∀ T : Tab, T 14 = 1 → (dat T).B.det ≠ 0 → Ph T = 4 * (dat T).B.det * (dat T).gPsi 1

/-- Step 5: after adding six positive terminal edges to a good table its data are retained. -/
def retained_st : Prop := ∀ (T : Tab) (v : Fin 6 → ℝ), T 14 = 1 → Good T → (∀ i, 0 < v i) →
  (dat (ad v T)).Retained 1

/-- Step 6: the two-vector inequality. -/
def tv_st : Prop := ∀ (U S r : M3) (h ka : ℝ), U.PosDef → S.PosDef → 0 < ka → S.det = ka ^ 2 →
  (r * S * r.transpose) 2 2 < cof U 2 2 → 0 ≤ PsiF U S r h ka → TV U S r h ka

/-- Step 6, converse. -/
def tv_conv_st : Prop := ∀ (U S r : M3) (h ka : ℝ), U.PosDef → S.PosDef → 0 < ka → S.det = ka ^ 2 →
  (∀ g₁ g₂ g₃, phf S r h ka g₁ g₂ g₃ ^ 2 ≤ gram3 U S g₁ g₂ g₃) → 0 ≤ PsiF U S r h ka

/-- Step 7: existence of the frame (Gram-Schmidt with last direction `(1,1,1)`). -/
def gframe_st : Prop := ∀ M : M3, M.PosDef → ∃ (P : M3) (J : ℝ), 0 < P.det ∧ 0 < J ∧
  P⁻¹ *ᵥ 1 = ![0, 0, J] ∧ P.transpose * M * P = 1

/-- Step 7: covariance under a change of frame. -/
def cov_st : Prop := ∀ (d : Dat) (j : V3) (P : M3), 0 < P.det → d.B.det ≠ 0 →
  (d.fr P).gDl (P⁻¹ *ᵥ j) = P.transpose * d.gDl j * P ∧ (d.fr P).gU (P⁻¹ *ᵥ j) = d.gU j ∧
  (d.fr P).gr * (d.fr P).gS (P⁻¹ *ᵥ j) * (d.fr P).gr.transpose = d.gr * d.gS j * d.gr.transpose ∧
  (d.fr P).gPsi (P⁻¹ *ᵥ j) = d.gPsi j

/-! ### Two data sets in the frame `Dl₁ = 1`, `j = (0, 0, J)` -/

section Merge
variable (d₁ d₂ : Dat) (j : V3)
def mrho : M3 := d₂.gDl j
def mC : M3 := cof (mrho d₂ j)
noncomputable def mga : ℝ := (d₁.gal j * d₂.gal j)⁻¹
noncomputable def mTh : ℝ := 1 - mga d₁ d₂ j ^ 2 * (j ⬝ᵥ j) * (j ⬝ᵥ (mrho d₂ j *ᵥ j))
def S2of (rho : M3) : M3 := rho.trace • 1 - rho
def mLam : ℝ := j ⬝ᵥ ((mrho d₂ j * S2of (mrho d₂ j)) *ᵥ j)
noncomputable def mpi₁ (v : V3) : V3 :=
  (1 + mga d₁ d₂ j * (j ⬝ᵥ (mrho d₂ j *ᵥ j))) • v - (mga d₁ d₂ j * (j ⬝ᵥ v)) • (mrho d₂ j *ᵥ j)
noncomputable def mpi₂ (v : V3) : V3 := (1 + mga d₁ d₂ j * (j ⬝ᵥ j)) • v - (mga d₁ d₂ j * (j ⬝ᵥ v)) • j
/-- The element of the sum, and its two parts. -/
noncomputable def mc (e v : V3) : W6 := (e, (d₁.add d₂).gX.transpose *ᵥ e + v)
noncomputable def mg₁ (e v : V3) : W6 := (e, d₁.gX.transpose *ᵥ e + mpi₁ d₁ d₂ j v)
noncomputable def mg₂ (e v : V3) : W6 := (e, d₂.gX.transpose *ᵥ e + mpi₂ d₁ d₂ j v)

/-- The frame of step 7. -/
def Frm (J : ℝ) : Prop := 0 < J ∧ j = ![0, 0, J] ∧ d₁.B.PosDef ∧ d₂.B.PosDef ∧ d₁.gDl j = 1
end Merge

/-- The identity (M1) of step 7, with the facts on positivity. -/
def m1_st : Prop := ∀ (d₁ d₂ : Dat) (j : V3) (J : ℝ), Frm d₁ d₂ j J →
  0 < mTh d₁ d₂ j ∧ (mrho d₂ j).PosDef ∧ 0 < mLam d₂ j ∧ ∀ e v e' v',
    qf ((d₁.add d₂).gU j) ((d₁.add d₂).gS j) (mc d₁ d₂ e v) (mc d₁ d₂ e' v') =
      qf (d₁.gU j) 1 (mg₁ d₁ d₂ j e v) (mg₁ d₁ d₂ j e' v') +
      qf (d₂.gU j) (mC d₂ j) (mg₂ d₁ d₂ j e v) (mg₂ d₁ d₂ j e' v') +
      (mTh d₁ d₂ j * (v ⬝ᵥ (S2of (mrho d₂ j) *ᵥ v')) + mga d₁ d₂ j ^ 2 * mLam d₂ j * (j ⬝ᵥ v) * (j ⬝ᵥ v'))

/-- The identity (M2) of step 7. -/
def m2_st : Prop := ∀ (d₁ d₂ : Dat) (j : V3) (J : ℝ), Frm d₁ d₂ j J → ∀ (e₁ e₂ e₃ v₁ v₂ w : V3) (nu : ℝ),
  v₁ ⬝ᵥ j = 0 → v₂ ⬝ᵥ j = 0 → crossProduct v₁ v₂ = nu • j →
  let g₁ := mg₁ d₁ d₂ j; let g₂ := mg₂ d₁ d₂ j; let rho := mrho d₂ j; let C := mC d₂ j
  let x₁ := (g₁ e₁ v₁).2; let x₂ := (g₁ e₂ v₂).2; let x₃ := (g₁ e₃ w).2
  let y₁ := (g₂ e₁ v₁).2; let y₂ := (g₂ e₂ v₂).2; let y₃ := (g₂ e₃ w).2
  let t := crossProduct (rho *ᵥ x₁ + C *ᵥ y₁) v₂ - crossProduct (rho *ᵥ x₂ + C *ᵥ y₂) v₁
  let om := j ⬝ᵥ (crossProduct x₁ (C *ᵥ y₂) - crossProduct x₂ (C *ᵥ y₁))
  phf ((d₁.add d₂).gS j) (d₁.add d₂).gr ((d₁.add d₂).gh j) ((d₁.add d₂).gka j)
      (mc d₁ d₂ e₁ v₁) (mc d₁ d₂ e₂ v₂) (mc d₁ d₂ e₃ w) =
    phf 1 d₁.gr (d₁.gh j) 1 (g₁ e₁ v₁) (g₁ e₂ v₂) (g₁ e₃ w) +
    phf C d₂.gr (d₂.gh j) (d₂.gka j) (g₂ e₁ v₁) (g₂ e₂ v₂) (g₂ e₃ w) +
    mTh d₁ d₂ j * nu * ((rho *ᵥ j) ⬝ᵥ x₃ + (C *ᵥ j) ⬝ᵥ y₃) + mTh d₁ d₂ j * (w ⬝ᵥ t) +
    mga d₁ d₂ j * (w ⬝ᵥ j) * (om - mTh d₁ d₂ j * mLam d₂ j * nu)

/-- The first form of the key lemma (step 8). -/
def key_I (rho N : M3) : ℝ := (N * S2of rho * N.transpose).trace - 2 * ip rho (cof N)
noncomputable def key_J (rho Y : M3) : ℝ :=
  ((Y.transpose * rho * Y * S2of rho).trace - 2 * ip (cof rho) (cof Y)) / rho.det
noncomputable def KK (rho N Y : M3) : ℝ :=
  key_I rho N + 2 * (N.trace * Y.trace - (N * Y).trace) + key_J rho Y
def key_st : Prop := ∀ rho N Y : M3, rho.PosDef → N 2 2 = 0 → (∀ i, Y i 2 = 0) → 0 ≤ KK rho N Y

/-- The form `MX` of step 9. -/
def MX (P S : M3) (a₁ a₂ b₁ b₂ : V3) : ℝ :=
  (a₁ ⬝ᵥ (P *ᵥ a₁)) * (b₂ ⬝ᵥ (S *ᵥ b₂)) + (a₂ ⬝ᵥ (P *ᵥ a₂)) * (b₁ ⬝ᵥ (S *ᵥ b₁))
    - 2 * (a₁ ⬝ᵥ (P *ᵥ a₂)) * (b₁ ⬝ᵥ (S *ᵥ b₂))
def skw (x : V3) : M3 := !![0, -x 2, x 1; x 2, 0, -x 0; -x 1, x 0, 0]

/-- The master identity (MI) of step 9, as a statement about free vectors: `U₁, U₂, r₁, r₂, h₁, h₂` and
`x_s, y_s, e_s, v_s` are arbitrary, `rho` is symmetric and invertible. The left side is what (M1) and (M2) give for
`wedge(c₁,c₂) + q(c₃,c₃) - 2 phi(c₁,c₂,c₃)`. -/
def master_st : Prop := ∀ (U₁ U₂ r₁ r₂ rho : M3) (h₁ h₂ Th ga nu J : ℝ) (e₁ e₂ e₃ x₁ x₂ x₃ y₁ y₂ y₃ v₁ v₂ w : V3),
  U₁.transpose = U₁ → U₂.transpose = U₂ → rho.transpose = rho → rho.det ≠ 0 → J ≠ 0 →
  let j : V3 := ![0, 0, J]; let C := cof rho; let S₂ := S2of rho; let Lam := j ⬝ᵥ ((rho * S₂) *ᵥ j)
  v₁ ⬝ᵥ j = 0 → v₂ ⬝ᵥ j = 0 → crossProduct v₁ v₂ = nu • j →
  let q (e x y v e' x' y' v' : V3) : ℝ := qf U₁ 1 (e, x) (e', x') + qf U₂ C (e, y) (e', y')
    + (Th * (v ⬝ᵥ (S₂ *ᵥ v')) + ga ^ 2 * Lam * (j ⬝ᵥ v) * (j ⬝ᵥ v'))
  let t := crossProduct (rho *ᵥ x₁ + C *ᵥ y₁) v₂ - crossProduct (rho *ᵥ x₂ + C *ᵥ y₂) v₁
  let om := j ⬝ᵥ (crossProduct x₁ (C *ᵥ y₂) - crossProduct x₂ (C *ᵥ y₁))
  let p₁ := phf 1 r₁ h₁ 1; let p₂ := phf C r₂ h₂ rho.det
  let phi := p₁ (e₁, x₁) (e₂, x₂) (e₃, x₃) + p₂ (e₁, y₁) (e₂, y₂) (e₃, y₃)
    + Th * nu * ((rho *ᵥ j) ⬝ᵥ x₃ + (C *ᵥ j) ⬝ᵥ y₃) + Th * (w ⬝ᵥ t) + ga * (w ⬝ᵥ j) * (om - Th * Lam * nu)
  let x₃' := x₃ - (Th * nu) • (rho *ᵥ j); let y₃' := y₃ - (Th * nu) • j
  let mu := crossProduct e₁ e₂
  let N := Matrix.vecMulVec x₁ v₂ - Matrix.vecMulVec x₂ v₁ + skw w
  let Y := Matrix.vecMulVec (C *ᵥ y₁) v₂ - Matrix.vecMulVec (C *ᵥ y₂) v₁
  let Z := Matrix.vecMulVec x₁ (C *ᵥ y₂) - Matrix.vecMulVec x₂ (C *ᵥ y₁) + (Th * nu + ga * (w ⬝ᵥ j)) • (skw j * C)
  q e₁ x₁ y₁ v₁ e₁ x₁ y₁ v₁ * q e₂ x₂ y₂ v₂ e₂ x₂ y₂ v₂ - q e₁ x₁ y₁ v₁ e₂ x₂ y₂ v₂ ^ 2
      + q e₃ x₃ y₃ w e₃ x₃ y₃ w - 2 * phi =
    (wdg U₁ 1 (e₁, x₁) (e₂, x₂) + qf U₁ 1 (e₃, x₃') (e₃, x₃') - 2 * p₁ (e₁, x₁) (e₂, x₂) (e₃, x₃'))
    + (wdg U₂ C (e₁, y₁) (e₂, y₂) + qf U₂ C (e₃, y₃') (e₃, y₃') - 2 * p₂ (e₁, y₁) (e₂, y₂) (e₃, y₃'))
    + Th * (MX U₁ S₂ e₁ e₂ v₁ v₂ + 2 * nu * (mu ⬝ᵥ (r₁ *ᵥ (rho *ᵥ j))))
    + Th * (MX U₂ S₂ e₁ e₂ v₁ v₂ + 2 * nu * (mu ⬝ᵥ (r₂ *ᵥ (C *ᵥ j))))
    + (MX U₁ U₂ e₁ e₂ e₁ e₂ + MX U₁ C e₁ e₂ y₁ y₂ + MX 1 U₂ x₁ x₂ e₁ e₂)
    + (rho.det)⁻¹ * (Z * rho * Z.transpose).trace
    + Th * KK rho N Y

/-- The two mixed terms of (MI), for set 1 (`P = 1`, `u = rho j`) and set 2 (`P = C`, `u = j`): a consequence of (TV). -/
def mix_st : Prop := ∀ (U r S₂ P : M3) (h ka nu : ℝ) (e₁ e₂ v₁ v₂ u : V3), U.PosDef → S₂.PosDef → P.PosDef →
  TV U P r h ka → nu ^ 2 * (u ⬝ᵥ (P *ᵥ u)) ≤
    (v₁ ⬝ᵥ (S₂ *ᵥ v₁)) * (v₂ ⬝ᵥ (S₂ *ᵥ v₂)) - (v₁ ⬝ᵥ (S₂ *ᵥ v₂)) ^ 2 →
  0 ≤ MX U S₂ e₁ e₂ v₁ v₂ + 2 * nu * (crossProduct e₁ e₂ ⬝ᵥ (r *ᵥ (P *ᵥ u)))

/-- The facts on `S₂ = (tr rho) 1 - rho` used with `mix_st` (from `cof S₂ = rho² + C + rho S₂`). -/
def s2_st : Prop := ∀ (rho : M3) (J nu : ℝ) (v₁ v₂ : V3), rho.PosDef → v₁ ⬝ᵥ ![0, 0, J] = 0 → v₂ ⬝ᵥ ![0, 0, J] = 0 →
  crossProduct v₁ v₂ = nu • ![0, 0, J] →
  let W := (v₁ ⬝ᵥ (S2of rho *ᵥ v₁)) * (v₂ ⬝ᵥ (S2of rho *ᵥ v₂)) - (v₁ ⬝ᵥ (S2of rho *ᵥ v₂)) ^ 2
  (S2of rho).PosDef ∧ nu ^ 2 * ((rho *ᵥ ![0, 0, J]) ⬝ᵥ (rho *ᵥ ![0, 0, J])) ≤ W ∧
    nu ^ 2 * (![0, 0, J] ⬝ᵥ (cof rho *ᵥ ![0, 0, J])) ≤ W

/-- End of step 9: (TV) for the sum on elements with `v₁, v₂` orthogonal to `j`, and `U` of the sum is positive definite. -/
def merge_st : Prop := ∀ (d₁ d₂ : Dat) (j : V3) (J : ℝ), Frm d₁ d₂ j J → (d₁.gU j).PosDef → (d₂.gU j).PosDef →
  d₁.gTV j → d₂.gTV j → ((d₁.add d₂).gU j).PosDef ∧ ∀ e₁ e₂ e₃ v₁ v₂ w : V3, v₁ ⬝ᵥ j = 0 → v₂ ⬝ᵥ j = 0 →
    phf ((d₁.add d₂).gS j) (d₁.add d₂).gr ((d₁.add d₂).gh j) ((d₁.add d₂).gka j)
      (mc d₁ d₂ e₁ v₁) (mc d₁ d₂ e₂ v₂) (mc d₁ d₂ e₃ w) ^ 2 ≤
    wdg ((d₁.add d₂).gU j) ((d₁.add d₂).gS j) (mc d₁ d₂ e₁ v₁) (mc d₁ d₂ e₂ v₂) *
      qf ((d₁.add d₂).gU j) ((d₁.add d₂).gS j) (mc d₁ d₂ e₃ w) (mc d₁ d₂ e₃ w)

/-- Step 10: the restriction to `v₁, v₂` orthogonal to `j` is no loss for the 3x3 Gram determinant. -/
def gram_st : Prop := ∀ (U S r X : M3) (h ka : ℝ) (j : V3), U.PosDef → S.PosDef →
  (∀ e₁ e₂ e₃ v₁ v₂ w : V3, v₁ ⬝ᵥ j = 0 → v₂ ⬝ᵥ j = 0 →
    phf S r h ka (e₁, X.transpose *ᵥ e₁ + v₁) (e₂, X.transpose *ᵥ e₂ + v₂) (e₃, X.transpose *ᵥ e₃ + w) ^ 2 ≤
      wdg U S (e₁, X.transpose *ᵥ e₁ + v₁) (e₂, X.transpose *ᵥ e₂ + v₂) *
        qf U S (e₃, X.transpose *ᵥ e₃ + w) (e₃, X.transpose *ᵥ e₃ + w)) →
  ∀ g₁ g₂ g₃, phf S r h ka g₁ g₂ g₃ ^ 2 ≤ gram3 U S g₁ g₂ g₃

end Three
