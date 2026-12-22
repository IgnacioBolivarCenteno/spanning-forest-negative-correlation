import Mathlib

/-!
# Four-terminal tables, the quintic `Phi` and its 64 coefficients

* A table is a vector of 15 weights, one for each set partition of the terminals `0, 1, 2, 3`. In the order used here
  the partitions are `0123`, `012|3`, `013|2`, `01|23`, `01|2|3`, `023|1`, `02|13`, `02|1|3`, `03|12`, `123|0`, `0|12|3`,
  `03|1|2`, `0|13|2`, `0|1|23`, `0|1|2|3`; index 0 is the full block and index 14 the discrete partition.
* `tmul` is the product of tables: the join of two partitions if their ranks add, zero otherwise.
* `addw` multiplies a table by edges between terminals, with the pairs in the order `01, 02, 03, 12, 13, 23`.
* `omega` is the numerator of the quintic in the marginals, and `phi = omega / Z`, with `Z` the total weight.
* `coeff64 T m` is one of the 64 coefficients of `Phi` in the six added edge weights.
* `DT T` is the Hermitian `3 x 3` matrix of the criterion.
-/

namespace KGW

/-- A four-terminal table: weights on the 15 partitions, in the order given above. -/
abbrev Table (K : Type*) := Fin 15 → K

section Algebra

variable {K : Type*} [Field K]

/-- The nonzero products of partitions: `(i, j, k)` stands for `M_i * M_j = M_k`. -/
def mulList : List (ℕ × ℕ × ℕ) :=
  [(0, 14, 0), (1, 11, 0), (1, 12, 0), (1, 13, 0), (1, 14, 1), (2, 7, 0), (2, 10, 0), (2, 13, 0),
   (2, 14, 2), (3, 7, 0), (3, 10, 0), (3, 11, 0), (3, 12, 0), (3, 14, 3), (4, 5, 0), (4, 6, 0),
   (4, 7, 1), (4, 8, 0), (4, 9, 0), (4, 10, 1), (4, 11, 2), (4, 12, 2), (4, 13, 3), (4, 14, 4),
   (5, 4, 0), (5, 10, 0), (5, 12, 0), (5, 14, 5), (6, 4, 0), (6, 10, 0), (6, 11, 0), (6, 13, 0),
   (6, 14, 6), (7, 2, 0), (7, 3, 0), (7, 4, 1), (7, 8, 0), (7, 9, 0), (7, 10, 1), (7, 11, 5),
   (7, 12, 6), (7, 13, 5), (7, 14, 7), (8, 4, 0), (8, 7, 0), (8, 12, 0), (8, 13, 0), (8, 14, 8),
   (9, 4, 0), (9, 7, 0), (9, 11, 0), (9, 14, 9), (10, 2, 0), (10, 3, 0), (10, 4, 1), (10, 5, 0),
   (10, 6, 0), (10, 7, 1), (10, 11, 8), (10, 12, 9), (10, 13, 9), (10, 14, 10), (11, 1, 0),
   (11, 3, 0), (11, 4, 2), (11, 6, 0), (11, 7, 5), (11, 9, 0), (11, 10, 8), (11, 12, 2),
   (11, 13, 5), (11, 14, 11), (12, 1, 0), (12, 3, 0), (12, 4, 2), (12, 5, 0), (12, 7, 6),
   (12, 8, 0), (12, 10, 9), (12, 11, 2), (12, 13, 9), (12, 14, 12), (13, 1, 0), (13, 2, 0),
   (13, 4, 3), (13, 6, 0), (13, 7, 5), (13, 8, 0), (13, 10, 9), (13, 11, 5), (13, 12, 9),
   (13, 14, 13), (14, 0, 0), (14, 1, 1), (14, 2, 2), (14, 3, 3), (14, 4, 4), (14, 5, 5),
   (14, 6, 6), (14, 7, 7), (14, 8, 8), (14, 9, 9), (14, 10, 10), (14, 11, 11), (14, 12, 12),
   (14, 13, 13), (14, 14, 14)]

/-- Index into a table by a natural number (indices in `mulList` are below 15). -/
def at15 (x : Table K) (n : ℕ) : K := x ⟨n % 15, Nat.mod_lt _ (by decide)⟩

/-- The product of tables. -/
def tmul (x y : Table K) : Table K := fun k =>
  ((mulList.filter (fun t => t.2.2 = k.val)).map (fun t => at15 x t.1 * at15 y t.2.1)).sum

/-- The partition index of an edge on the pair number `e`, with the pairs `01, 02, 03, 12, 13, 23`. -/
def edgeIdx : ℕ → ℕ
  | 0 => 4 | 1 => 7 | 2 => 11 | 3 => 10 | 4 => 12 | _ => 13

/-- The table of a single edge of weight `w` on pair `e`: unit plus `w` on the merged pair. -/
def edgeUnit (e : ℕ) (w : K) : Table K := fun k =>
  (if k.val = 14 then 1 else 0) + (if k.val = edgeIdx e then w else 0)

/-- Add terminal edges with the weights `ws 0, ..., ws 5`; zero weights are skipped.
The intermediate tables are stored as vectors so that evaluation is strict. -/
def addwV [DecidableEq K] (T : Table K) (ws : ℕ → K) : Vector K 15 :=
  (List.range 6).foldl
    (fun v e => if ws e = 0 then v else Vector.ofFn (tmul (fun k => v.get k) (edgeUnit e (ws e))))
    (Vector.ofFn T)

def addw [DecidableEq K] (T : Table K) (ws : ℕ → K) : Table K := fun k => (addwV T ws).get k

/-- The 0/1 edge weights of a mask `m < 64` (bit `b` set means pair `b` present). -/
def maskW (m : ℕ) : ℕ → K := fun b => if m.testBit b then 1 else 0

/-! ### Marginals -/

def Zt (T : Table K) : K := ∑ i, T i
def P01 (T : Table K) : K := T 0 + T 1 + T 2 + T 3 + T 4
def P02 (T : Table K) : K := T 0 + T 1 + T 5 + T 6 + T 7
def P03 (T : Table K) : K := T 0 + T 2 + T 5 + T 8 + T 11
def P12 (T : Table K) : K := T 0 + T 1 + T 8 + T 9 + T 10
def P13 (T : Table K) : K := T 0 + T 2 + T 6 + T 9 + T 12
def P23 (T : Table K) : K := T 0 + T 3 + T 5 + T 9 + T 13
/-- `H_i`: probability (weight) that the three labels other than `i` are connected. -/
def H0 (T : Table K) : K := T 0 + T 9
def H1 (T : Table K) : K := T 0 + T 5
def H2 (T : Table K) : K := T 0 + T 2
def H3 (T : Table K) : K := T 0 + T 1
def Wt (T : Table K) : K := T 0
/-- `F_k`: the split `0k | ij` (indices 3, 6, 8). -/
def F1 (T : Table K) : K := T 3
def F2 (T : Table K) : K := T 6
def F3 (T : Table K) : K := T 8

/-- The numerator of `Phi`, as a polynomial in the marginals.
Argument order: `Z, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, W, F1, F2, F3`. -/
def omegaCore (Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 w f1 f2 f3 : K) : K :=
  let A1 := p01 * p23
  let A2 := p02 * p13
  let A3 := p03 * p12
  let sF := f1 + f2 + f3
  let sA := A1 + A2 + A3
  let d1 := sA - A1 - (A1 - Z * (w + 2 * f1 - sF))
  let d2 := sA - A2 - (A2 - Z * (w + 2 * f2 - sF))
  let d3 := sA - A3 - (A3 - Z * (w + 2 * f3 - sF))
  4 * A1 * A2 * A3 - (A1 * d1 ^ 2 + A2 * d2 ^ 2 + A3 * d3 ^ 2) - d1 * d2 * d3
    - 16 * Z * Z * h0 * h1 * h2 * h3
    - 4 * Z * h0 ^ 2 * (p01 * p02 * p03) - 4 * Z * h1 ^ 2 * (p01 * p12 * p13)
    - 4 * Z * h2 ^ 2 * (p02 * p12 * p23) - 4 * Z * h3 ^ 2 * (p03 * p13 * p23)
    + 4 * Z * h0 * h1 * p01 * d1 + 4 * Z * h0 * h2 * p02 * d2 + 4 * Z * h0 * h3 * p03 * d3
    + 4 * Z * h1 * h2 * p12 * d3 + 4 * Z * h1 * h3 * p13 * d2 + 4 * Z * h2 * h3 * p23 * d1

/-- The numerator of `Phi` for a table. -/
def omega (T : Table K) : K :=
  omegaCore (Zt T) (P01 T) (P02 T) (P03 T) (P12 T) (P13 T) (P23 T) (H0 T) (H1 T) (H2 T) (H3 T)
    (Wt T) (F1 T) (F2 T) (F3 T)

/-- The quintic `Phi = omega / Z`. -/
def phi (T : Table K) : K := omega T / Zt T

/-- Number of set bits among the six pair bits. -/
def pop6 (m : ℕ) : ℕ := ((List.range 6).filter (fun b => m.testBit b)).length

/-- The coefficient of `prod_{b in m} w_b` in `Phi(addw T w)`,
by Moebius inversion of the 64 values at 0/1 weights. -/
def coeff64 [DecidableEq K] (T : Table K) (m : ℕ) : K :=
  ∑ s ∈ Finset.range 64,
    if s &&& m = s then (-1) ^ (pop6 m - pop6 s) * phi (addw T (maskW s)) else 0

/-- All 64 multiaffine coefficients are nonnegative. -/
def AllSigns [DecidableEq K] [LinearOrder K] (T : Table K) : Prop :=
  ∀ m < 64, 0 ≤ coeff64 T m

end Algebra

/-!
### Coordinates of the criterion (distinguished terminal `0`, others `1, 2, 3`)

Normalised by `Z`: `p_i = P_jk`, `x_i = P_0i`, `q = H_0`,
`u_i = p_i x_i`, `C_i = (2 u_i - sum u - W - 2 F_i + sum F) / 2`, `m = p1 p2 p3`.
-/

section Coords

variable {K : Type*} [Field K]

def np1 (T : Table K) : K := P23 T / Zt T
def np2 (T : Table K) : K := P13 T / Zt T
def np3 (T : Table K) : K := P12 T / Zt T
def nx1 (T : Table K) : K := P01 T / Zt T
def nx2 (T : Table K) : K := P02 T / Zt T
def nx3 (T : Table K) : K := P03 T / Zt T
def nq (T : Table K) : K := H0 T / Zt T
def nH1 (T : Table K) : K := H1 T / Zt T
def nH2 (T : Table K) : K := H2 T / Zt T
def nH3 (T : Table K) : K := H3 T / Zt T
def nW (T : Table K) : K := Wt T / Zt T
def nF1 (T : Table K) : K := F1 T / Zt T
def nF2 (T : Table K) : K := F2 T / Zt T
def nF3 (T : Table K) : K := F3 T / Zt T
def nu1 (T : Table K) : K := np1 T * nx1 T
def nu2 (T : Table K) : K := np2 T * nx2 T
def nu3 (T : Table K) : K := np3 T * nx3 T
/-- `C_i = -d_i/2`, with `d_i` as in the formula for `Phi`, at `Z = 1`. -/
def Cof (u1 u2 u3 w f1 f2 f3 : K) (ui fi : K) : K :=
  (2 * ui - (u1 + u2 + u3) - w - 2 * fi + (f1 + f2 + f3)) / 2
def nC1 (T : Table K) : K :=
  Cof (nu1 T) (nu2 T) (nu3 T) (nW T) (nF1 T) (nF2 T) (nF3 T) (nu1 T) (nF1 T)
def nC2 (T : Table K) : K :=
  Cof (nu1 T) (nu2 T) (nu3 T) (nW T) (nF1 T) (nF2 T) (nF3 T) (nu2 T) (nF2 T)
def nC3 (T : Table K) : K :=
  Cof (nu1 T) (nu2 T) (nu3 T) (nW T) (nF1 T) (nF2 T) (nF3 T) (nu3 T) (nF3 T)
def nm (T : Table K) : K := np1 T * np2 T * np3 T

/-- Four times the form `omegaForm` below, with all square roots cleared. -/
def omegaRat (p1 p2 p3 q x1 x2 x3 h1 h2 h3 c1 c2 c3 : K) : K :=
  let u1 := p1 * x1
  let u2 := p2 * x2
  let u3 := p3 * x3
  4 * (u1 * u2 * u3 - q ^ 2 * x1 * x2 * x3
    - (u1 * c1 ^ 2 + 2 * q * x1 * h1 * c1 + x1 * p2 * p3 * h1 ^ 2)
    - (u2 * c2 ^ 2 + 2 * q * x2 * h2 * c2 + x2 * p3 * p1 * h2 ^ 2)
    - (u3 * c3 ^ 2 + 2 * q * x3 * h3 * c3 + x3 * p1 * p2 * h3 ^ 2)
    + 2 * (c1 * c2 * c3 - (c1 * p1 * h2 * h3 + c2 * p2 * h3 * h1 + c3 * p3 * h1 * h2)
      - 2 * q * h1 * h2 * h3))

/-- The rational form of the `2 x 2` principal minors:
`(1 - q^2/m) u_j u_k - (C_i^2 + 2 q C_i v_i + m v_i^2)`, `v_i = H_i / p_i`. -/
def minorRat (m q uj uk ci vi : K) : K :=
  (1 - q ^ 2 / m) * uj * uk - (ci ^ 2 + 2 * q * ci * vi + m * vi ^ 2)

end Coords

/-!
### The Hermitian matrix `D(T)`

Convention: `D_23 = (g + i h) z_1`, `D_31 = z_2`, `D_12 = z_3`, diagonal
`g u_i`, with `z_i = C_i + (h + i g) B_i`. Indices `0, 1, 2` of `Fin 3` are the labels `1, 2, 3`.
This is the matrix (5.2) of the paper.
-/

section Matrix

open Complex

/-- `Omega/4` in the form (5.1) of the paper: `(1-h^2) a1 a2 a3 - sum a_i (c_i^2 + 2 h b_i c_i + b_i^2)
+ 2 (c1 c2 c3 - sum c_i b_j b_k - 2 h b1 b2 b3)`. -/
def omegaForm (a b c : Fin 3 → ℝ) (h : ℝ) : ℝ :=
  (1 - h ^ 2) * a 0 * a 1 * a 2
    - (a 0 * (c 0 ^ 2 + 2 * h * b 0 * c 0 + b 0 ^ 2) + a 1 * (c 1 ^ 2 + 2 * h * b 1 * c 1 + b 1 ^ 2)
      + a 2 * (c 2 ^ 2 + 2 * h * b 2 * c 2 + b 2 ^ 2))
    + 2 * (c 0 * c 1 * c 2 - (c 0 * b 1 * b 2 + c 1 * b 2 * b 0 + c 2 * b 0 * b 1)
      - 2 * h * b 0 * b 1 * b 2)

/-- `z_i = c_i + (h + i g) b_i`. -/
def zc (b c : Fin 3 → ℝ) (g h : ℝ) (i : Fin 3) : ℂ := ⟨c i + h * b i, g * b i⟩

/-- The matrix `D` from its real data `a = u`, `b = B`, `c = C` and `g, h`. -/
def Dmat (a b c : Fin 3 → ℝ) (g h : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let z := zc b c g h
  let ph : ℂ := ⟨g, h⟩
  !![((g * a 0 : ℝ) : ℂ), z 2, starRingEnd ℂ (z 1);
     starRingEnd ℂ (z 2), ((g * a 1 : ℝ) : ℂ), ph * z 0;
     z 1, starRingEnd ℂ (ph * z 0), ((g * a 2 : ℝ) : ℂ)]

/-- `B_i = H_i sqrt(p_j p_k / p_i)`, `h = q / sqrt m`, `g = sqrt (1 - h^2)` for a real table. -/
noncomputable def hT (T : Table ℝ) : ℝ := nq T / Real.sqrt (nm T)
noncomputable def gT (T : Table ℝ) : ℝ := Real.sqrt (1 - hT T ^ 2)
noncomputable def uT (T : Table ℝ) : Fin 3 → ℝ := ![nu1 T, nu2 T, nu3 T]
noncomputable def CT (T : Table ℝ) : Fin 3 → ℝ := ![nC1 T, nC2 T, nC3 T]
noncomputable def BT (T : Table ℝ) : Fin 3 → ℝ :=
  ![nH1 T * Real.sqrt (np2 T * np3 T / np1 T), nH2 T * Real.sqrt (np3 T * np1 T / np2 T),
    nH3 T * Real.sqrt (np1 T * np2 T / np3 T)]

/-- The Hermitian matrix `D(T)`. -/
noncomputable def DT (T : Table ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Dmat (uT T) (BT T) (CT T) (gT T) (hT T)

end Matrix

end KGW
