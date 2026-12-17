import Mathlib

/-!
# The constant 76/75: a kernel-checked polynomial certificate

Purely real-number statement. The certificate `certificate.txt` of the note (74 boxes in
`(u, a, b)`) is stored as a binary tree; a boolean checker over list polynomials with rational
coefficients is proved sound and evaluated by `decide +kernel`.
-/

namespace USF.C7675

/-! ## List polynomials over `ℚ`, coefficient of `X^k` at index `k` -/

def LP := List ℚ

def padd : List ℚ → List ℚ → List ℚ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

def pscale (c : ℚ) : List ℚ → List ℚ
  | [] => []
  | a :: p => (c * a) :: pscale c p

def pmul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => padd (pscale a q) (0 :: pmul p q)

def psub (p q : List ℚ) : List ℚ := padd p (pscale (-1) q)

def peval : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => (a : ℝ) + x * peval p x

lemma peval_padd (p q : List ℚ) (x : ℝ) : peval (padd p q) x = peval p x + peval q x := by
  induction p generalizing q with
  | nil => simp [padd, peval]
  | cons a p ih =>
    cases q with
    | nil => simp [padd, peval]
    | cons b q => simp only [padd, peval, ih]; push_cast; ring

lemma peval_pscale (c : ℚ) (p : List ℚ) (x : ℝ) : peval (pscale c p) x = c * peval p x := by
  induction p with
  | nil => simp [pscale, peval]
  | cons a p ih => simp only [pscale, peval, ih]; push_cast; ring

lemma peval_pmul (p q : List ℚ) (x : ℝ) : peval (pmul p q) x = peval p x * peval q x := by
  induction p with
  | nil => simp [pmul, peval]
  | cons a p ih => simp only [pmul, peval_padd, peval_pscale, peval, ih]; push_cast; ring

lemma peval_psub (p q : List ℚ) (x : ℝ) : peval (psub p q) x = peval p x - peval q x := by
  simp only [psub, peval_padd, peval_pscale]; push_cast; ring

instance : Add LP := ⟨padd⟩
instance : Sub LP := ⟨psub⟩
instance : Mul LP := ⟨pmul⟩

def LC (q : ℚ) : LP := [q]
def LX : LP := [0, 1]

lemma peval_add (p q : LP) (x : ℝ) : peval (p + q) x = peval p x + peval q x := peval_padd p q x
lemma peval_sub (p q : LP) (x : ℝ) : peval (p - q) x = peval p x - peval q x := peval_psub p q x
lemma peval_mul (p q : LP) (x : ℝ) : peval (p * q) x = peval p x * peval q x := peval_pmul p q x
lemma peval_LC (q : ℚ) (x : ℝ) : peval (LC q) x = q := by simp [LC, peval]
lemma peval_LX (x : ℝ) : peval LX x = x := by simp [LX, peval]

/-! ## The cleared polynomial (6) of the note (Section 8), generic in the arithmetic -/

/-- `u^2 P Q` times one orientation of `F`, with `Xt = Q x`, `Yt = P y`, `ht = u h_*`,
`dt = u d_*`. -/
def half {α : Type} [Add α] [Sub α] [Mul α] (C : ℚ → α) (m Z R u P Q Xt Yt ht dt i : α) : α :=
  let d2 := (u - C 1) * (u - C 1)
  let D := u + C 1 - m * (u + C 3)
  let p1 := C 2 * m * ((u + C 1) * (u + C 1)) - m * m * d2
  let c := (u + C 1) * C (1/2) - Z * i * d2
  let e := C (1/4) - Z * Z * i * d2
  let u2 := u * u
  let u3 := u2 * u
  u3 * P * Q - u3 * P * (m * m) * (u + C 3) * Xt + u2 * P * Q * (C 1 - C 2 * m) * ht
    + u2 * P * (m * m) * (u - C 1) * Xt * ht
    + u3 * Q * (C 1 - C 2 * m) * Yt * c + u3 * (m * m) * (u - C 1) * Xt * Yt * c
    + u3 * Q * Yt * e * (C 1 - u - C 8 * m) + C 4 * u2 * Q * m * D * dt * Yt * e
    + u3 * p1 * Xt * Yt * e - u2 * P * Q * R * (C 1 + m) * D

/-- Minus `u^2 P_i P_j [F + F' + λ G]` as a polynomial in `u, a, b, i, j, η, θ`. -/
def core {α : Type} [Add α] [Sub α] [Mul α] (C : ℚ → α)
    (m Z v lam R u a b i j eta th : α) : α :=
  let d2 := (u - C 1) * (u - C 1)
  let P := (u + C 1) * (u + C 1) - i * d2
  let Q := (u + C 1) * (u + C 1) - j * d2
  let Xt := C 4 * a
  let Yt := C 4 * b
  let ht := eta * (C 1 - b)
  let dt := th * (C 1 - a)
  let Hc := u * Q * (C 2 * v - C 16) + C 4 * Q * dt + u * (C 5 * u + C 3) * Xt
  let Kc := u * P * (C 2 * v - C 16) + C 4 * P * ht + u * (C 5 * u + C 3) * Yt
  let gc := u * P * Q * (v - C 16) * R + C 6 * u * u * (Xt * P + Yt * Q)
    + C 4 * u * (dt * Yt * Q + ht * Xt * P) + C 8 * dt * ht * P * Q
    + u * u * (C 2 - C 2 * u) * Xt * Yt
  let V := (C 3 * u + C 1) * v - C 16 * u
  C 0 - (half C m Z R u P Q Xt Yt ht dt i + half C m Z R u Q P Yt Xt dt ht j
    + lam * (Hc * Kc - gc * V))

def RC (q : ℚ) : ℝ := q

/-- The real polynomial. -/
def coreR (m Z v lam R u a b i j eta th : ℝ) : ℝ := core RC m Z v lam R u a b i j eta th

/-- The list polynomial in `u` at rational parameters and a rational corner. -/
def coreL (m Z v lam R a b i j eta th : ℚ) : LP :=
  core LC (LC m) (LC Z) (LC v) (LC lam) (LC R) LX (LC a) (LC b) (LC i) (LC j) (LC eta) (LC th)

lemma peval_coreL (m Z v lam R a b i j eta th : ℚ) (x : ℝ) :
    peval (coreL m Z v lam R a b i j eta th) x =
      coreR m Z v lam R x a b i j eta th := by
  simp only [coreL, coreR, core, half, peval_add, peval_sub, peval_mul, peval_LC, peval_LX, RC]

/-! ## Univariate positivity on an interval via the Moebius substitution -/

def ppow (p : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => pmul p (ppow p n)

lemma peval_ppow (p : List ℚ) (n : ℕ) (x : ℝ) : peval (ppow p n) x = peval p x ^ n := by
  induction n with
  | zero => simp [ppow, peval]
  | succ n ih => simp only [ppow, peval_pmul, ih]; ring

/-- `∑_k p_k (l + h t)^k (1 + t)^(8 - k)`, starting at index `k`. -/
def mobAux (l h : ℚ) : List ℚ → ℕ → List ℚ
  | [], _ => []
  | c :: p, k => padd (pscale c (pmul (ppow [l, h] k) (ppow [1, 1] (8 - k)))) (mobAux l h p (k + 1))

def allNonneg : List ℚ → Bool
  | [] => true
  | a :: p => decide (0 ≤ a) && allNonneg p

def qeval : List ℚ → ℚ → ℚ
  | [], _ => 0
  | a :: p, x => a + x * qeval p x

lemma peval_cast (p : List ℚ) (x : ℚ) : peval p (x : ℝ) = (qeval p x : ℝ) := by
  induction p with
  | nil => simp [peval, qeval]
  | cons a p ih => simp only [peval, qeval, ih]; push_cast; ring

lemma peval_nonneg (p : List ℚ) (hp : allNonneg p = true) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ peval p t := by
  induction p with
  | nil => simp [peval]
  | cons a p ih =>
    simp only [allNonneg, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [peval]
    have := ih hp.2
    have ha : (0 : ℝ) ≤ a := by exact_mod_cast hp.1
    positivity

lemma peval_mobAux (l h : ℚ) (t : ℝ) (ht : 1 + t ≠ 0) :
    ∀ (p : List ℚ) (k : ℕ), k + p.length ≤ 9 →
      peval (mobAux l h p k) t =
        (1 + t) ^ 8 * ((l + h * t) / (1 + t)) ^ k * peval p ((l + h * t) / (1 + t)) := by
  intro p
  induction p with
  | nil => intro k _; simp [mobAux, peval]
  | cons c p ih =>
    intro k hk
    simp only [List.length_cons] at hk
    simp only [mobAux, peval_padd, peval_pscale, peval_pmul, peval_ppow, peval]
    rw [ih (k + 1) (by omega)]
    have hk8 : k + (8 - k) = 8 := by omega
    have e1 : (1 + t) ^ 8 = (1 + t) ^ k * (1 + t) ^ (8 - k) := by rw [← pow_add, hk8]
    have e3 : ((1 : ℚ) : ℝ) + t * (((1 : ℚ) : ℝ) + t * 0) = 1 + t := by push_cast; ring
    have e4 : (l : ℝ) + t * ((h : ℝ) + t * 0) = (l + h * t) / (1 + t) * (1 + t) := by
      rw [div_mul_cancel₀ _ ht]; ring
    rw [e3, e4, e1]
    generalize ((l : ℝ) + h * t) / (1 + t) = y
    generalize 1 + t = s
    ring

/-- The univariate test on `[l, h]`. -/
def chkPoly (l h : ℚ) (p : List ℚ) : Bool :=
  decide (p.length ≤ 9) && allNonneg (mobAux l h p 0) && decide (0 ≤ qeval p h)

lemma chkPoly_sound (l h : ℚ) (p : List ℚ) (hc : chkPoly l h p = true) (u : ℝ)
    (hl : (l : ℝ) ≤ u) (hh : u ≤ h) : 0 ≤ peval p u := by
  simp only [chkPoly, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hlen, hmob⟩, hend⟩ := hc
  rcases eq_or_lt_of_le hh with he | hlt
  · rw [he, peval_cast]; exact_mod_cast hend
  · set t : ℝ := (u - l) / (h - u)
    have hpos : (0 : ℝ) < h - u := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
    have ht1 : 1 + t ≠ 0 := by linarith
    have hy : ((l : ℝ) + h * t) / (1 + t) = u := by
      rw [div_eq_iff ht1]; simp only [t]; field_simp; ring
    have key := peval_mobAux l h t ht1 p 0 (by omega)
    rw [hy] at key
    have h0 := peval_nonneg _ hmob t ht0
    rw [key] at h0
    have hp8 : 0 < (1 + t) ^ 8 := by positivity
    simp only [pow_zero, mul_one] at h0
    by_contra hneg
    push Not at hneg
    nlinarith [mul_neg_of_pos_of_neg hp8 hneg]

/-! ## The box test -/

def zo : List ℚ := [0, 1]

/-- All parameter ranges and the 64 corner polynomials of one box. -/
def chkLeaf (ul uh al ah bl bh m Z v lam : ℚ) : Bool :=
  decide (0 ≤ m) && decide (m ≤ 7/20) && decide (0 ≤ Z) && decide (Z * (uh - 1) ≤ 1/2) &&
  decide (0 ≤ v) && decide (v ≤ 2) && decide (0 ≤ lam) &&
  [al, ah].all fun a => [bl, bh].all fun b => zo.all fun i => zo.all fun j =>
    zo.all fun e => zo.all fun th => chkPoly ul uh (coreL m Z v lam (76/75) a b i j e th)

lemma affine_nonneg (f : ℝ → ℝ) (hf : ∀ x, f x = f 0 + x * (f 1 - f 0)) (lo hi x : ℝ)
    (h1 : lo ≤ x) (h2 : x ≤ hi) (hlo : 0 ≤ f lo) (hhi : 0 ≤ f hi) : 0 ≤ f x := by
  rw [hf] at hlo hhi ⊢
  rcases le_total 0 (f 1 - f 0) with h | h <;> nlinarith

/-- What the certificate gives at a point `(u, a, b)`. -/
def Good (u a b : ℝ) : Prop :=
  ∃ m Z v lam : ℝ, 0 ≤ m ∧ m ≤ 7/20 ∧ 0 ≤ Z ∧ Z * (u - 1) ≤ 1/2 ∧ 0 ≤ v ∧ v ≤ 2 ∧ 0 ≤ lam ∧
    ∀ i j e th : ℝ, 0 ≤ i → i ≤ 1 → 0 ≤ j → j ≤ 1 → 0 ≤ e → e ≤ 1 → 0 ≤ th → th ≤ 1 →
      0 ≤ coreR m Z v lam (76/75) u a b i j e th

/-! ## The certificate tree -/

structure Box where
  ul : ℚ
  uh : ℚ
  al : ℚ
  ah : ℚ
  bl : ℚ
  bh : ℚ

/-- Bisect along `u, a, b` cyclically with the depth; `up` selects the upper half. -/
def Box.half (bx : Box) (d : ℕ) (up : Bool) : Box :=
  if d % 3 = 0 then
    (if up then { bx with ul := (bx.ul + bx.uh) / 2 } else { bx with uh := (bx.ul + bx.uh) / 2 })
  else if d % 3 = 1 then
    (if up then { bx with al := (bx.al + bx.ah) / 2 } else { bx with ah := (bx.al + bx.ah) / 2 })
  else
    (if up then { bx with bl := (bx.bl + bx.bh) / 2 } else { bx with bh := (bx.bl + bx.bh) / 2 })

inductive Cert where
  | leaf (m Z v w : ℕ)
  | node (l r : Cert)

def chk : Cert → ℕ → Box → Bool
  | .leaf m Z v w, _, bx =>
    chkLeaf bx.ul bx.uh bx.al bx.ah bx.bl bx.bh (m / 100) (Z / 100) (v / 100) (w / 1000)
  | .node l r, d, bx => chk l (d + 1) (bx.half d false) && chk r (d + 1) (bx.half d true)

lemma chk_node_intro {l r : Cert} {d : ℕ} {bx : Box} (h1 : chk l (d + 1) (bx.half d false) = true)
    (h2 : chk r (d + 1) (bx.half d true) = true) : chk (.node l r) d bx = true := by
  simp [chk, h1, h2]

def box0 : Box := ⟨1, 3, 0, 1, 0, 1⟩

end USF.C7675
