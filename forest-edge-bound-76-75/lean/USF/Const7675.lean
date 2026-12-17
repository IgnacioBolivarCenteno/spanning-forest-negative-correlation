import Mathlib
import USF.C7675Glue
import USF.C7675Cert_0
import USF.C7675Cert_1
import USF.C7675Cert_2
import USF.C7675Cert_3
import USF.C7675Cert_4
import USF.C7675Cert_5
import USF.C7675Cert_6
import USF.C7675Cert_7
import USF.C7675Cert_8
import USF.C7675Cert_9
import USF.C7675Cert_10
import USF.C7675Cert_11
import USF.C7675Cert_12
import USF.C7675Cert_13
import USF.C7675Cert_14
import USF.C7675Cert_15
import USF.C7675Cert_16
import USF.C7675Cert_17
import USF.C7675Cert_18
import USF.C7675Cert_19
import USF.C7675Cert_20
import USF.C7675Cert_21
import USF.C7675Cert_22
import USF.C7675Cert_23
import USF.C7675Cert_24
import USF.C7675Cert_25
import USF.C7675Cert_26
import USF.C7675Cert_27
import USF.C7675Cert_28
import USF.C7675Cert_29
import USF.C7675Cert_30
import USF.C7675Cert_31
import USF.C7675Cert_32
import USF.C7675Cert_33
import USF.C7675Cert_34
import USF.C7675Cert_35
import USF.C7675Cert_36

/-!
# The 76/75 bound (Sections 8 and 9 of the note), purely about real numbers

Hypotheses, in the normalised notation of Section 3 of the note (the discrete weight is 1):
`n` total, `A, B` weights allowing `e` resp. `f`, `u` weight allowing both, `z, d` isolated pairs
`01, 23`, `r0, r1` row sums and `s0, s1` column sums of the isolated cross pairs, `W5` the pairing
`01|23`, `X, Y` the cross pairings.
* (1): `u = 1 + r0 + r1 = 1 + s0 + s1`, `B ≥ u z + (1 + r0)(1 + r1)`, `A ≥ u d + (1 + s0)(1 + s1)`;
* (3) for `0 ≤ m ≤ 7/20`, `0 ≤ α ≤ 1`, in both orientations (`A ↔ B`, `z ↔ d`, `r ↔ s`);
* (4) for `0 ≤ v ≤ 2`, and `W5 ≤ z d`;
* for `u ≥ 3`, Prop. 4.1 of Kortchemski et al. in the cleared form
  `4u(u² + u + 1)(n u - A B) ≤ (u - 1) n u` (equivalent to `1 - AB/(nu) ≤ (u-1)/(4u(u²+u+1))`
  when `n u > 0`).
Conclusion: `n u ≤ (76/75) A B`.

The certificate (74 boxes of `[1,3] × [0,1]²` in `(u, a, b)`, 64 corner polynomials each) is checked
by `decide +kernel` in the modules `USF.C7675Cert_k`; `chk_cert` assembles the tree.
-/

namespace USF.C7675

theorem chk_cert : chk cert 0 box0 = true :=
  (chk_node_intro (chk_node_intro (chk_node_intro (chk_node_intro L_0000 L_0001) (chk_node_intro L_0010 (chk_node_intro L_00110 (chk_node_intro (chk_node_intro (chk_node_intro L_00111000 L_00111001) L_0011101) L_001111)))) (chk_node_intro (chk_node_intro L_0100 (chk_node_intro (chk_node_intro L_010100 (chk_node_intro (chk_node_intro L_01010100 L_01010101) L_0101011)) L_01011)) (chk_node_intro (chk_node_intro (chk_node_intro (chk_node_intro L_0110000 (chk_node_intro L_01100010 L_01100011)) L_011001) (chk_node_intro L_011010 L_011011)) (chk_node_intro (chk_node_intro (chk_node_intro (chk_node_intro (chk_node_intro (chk_node_intro (chk_node_intro L_01110000000 L_01110000001) (chk_node_intro L_01110000010 (chk_node_intro L_011100000110 (chk_node_intro L_0111000001110 (chk_node_intro L_01110000011110 L_01110000011111))))) (chk_node_intro L_0111000010 (chk_node_intro L_01110000110 L_01110000111))) (chk_node_intro (chk_node_intro L_0111000100 (chk_node_intro (chk_node_intro L_011100010100 L_011100010101) L_01110001011)) (chk_node_intro L_0111000110 (chk_node_intro (chk_node_intro L_011100011100 L_011100011101) L_01110001111)))) (chk_node_intro (chk_node_intro (chk_node_intro (chk_node_intro L_01110010000 (chk_node_intro L_011100100010 (chk_node_intro L_0111001000110 L_0111001000111))) L_0111001001) (chk_node_intro (chk_node_intro L_01110010100 (chk_node_intro (chk_node_intro L_0111001010100 L_0111001010101) L_011100101011)) L_0111001011)) (chk_node_intro (chk_node_intro (chk_node_intro (chk_node_intro L_011100110000 (chk_node_intro L_0111001100010 L_0111001100011)) L_01110011001) L_0111001101) (chk_node_intro (chk_node_intro (chk_node_intro (chk_node_intro (chk_node_intro L_01110011100000 L_01110011100001) L_0111001110001) L_011100111001) L_01110011101) (chk_node_intro L_01110011110 L_01110011111))))) L_011101) (chk_node_intro L_011110 L_011111))))) (chk_node_intro (chk_node_intro L_100 L_101) (chk_node_intro L_110 (chk_node_intro (chk_node_intro (chk_node_intro (chk_node_intro (chk_node_intro L_11100000 (chk_node_intro L_111000010 L_111000011)) L_1110001) L_111001) (chk_node_intro L_111010 L_111011)) L_1111))))

theorem const_7675 (n A B u z d r0 r1 s0 s1 W5 X Y : ℝ)
    (_hn : 0 ≤ n) (hz : 0 ≤ z) (hd : 0 ≤ d) (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1) (hs0 : 0 ≤ s0)
    (hs1 : 0 ≤ s1) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hur : u = 1 + r0 + r1) (hus : u = 1 + s0 + s1)
    (hB : u * z + (1 + r0) * (1 + r1) ≤ B) (hA : u * d + (1 + s0) * (1 + s1) ≤ A)
    (h3 : ∀ m α : ℝ, 0 ≤ m → m ≤ 7/20 → 0 ≤ α → α ≤ 1 →
      n * (1 + m) * (u + 1 - m * (u + 3)) ≤ B * (A - m ^ 2 * (u + 3))
        + ((1 - 2 * m) * A + m ^ 2 * (u - 1)) * (z + ((u - r0) * α + (1 + r0) * (1 - α)))
        + ((1 - u - 8 * m) * A + 4 * d * m * (u + 1 - m * (u + 3)) + 2 * m * (u + 1) ^ 2
            - m ^ 2 * (u - 1) ^ 2) * (α * (1 - α)))
    (h3' : ∀ m α : ℝ, 0 ≤ m → m ≤ 7/20 → 0 ≤ α → α ≤ 1 →
      n * (1 + m) * (u + 1 - m * (u + 3)) ≤ A * (B - m ^ 2 * (u + 3))
        + ((1 - 2 * m) * B + m ^ 2 * (u - 1)) * (d + ((u - s0) * α + (1 + s0) * (1 - α)))
        + ((1 - u - 8 * m) * B + 4 * z * m * (u + 1 - m * (u + 3)) + 2 * m * (u + 1) ^ 2
            - m ^ 2 * (u - 1) ^ 2) * (α * (1 - α)))
    (h4 : ∀ v : ℝ, 0 ≤ v → v ≤ 2 →
      0 ≤ ((2 * v - 16) * A + 4 * d + 5 * u + 3) * ((2 * v - 16) * B + 4 * z + 5 * u + 3)
        - ((v - 16) * n + 6 * (A + B) + 4 * (d + z) + 8 * W5 - 4 * (X + Y) + 2 - 2 * u)
          * ((3 * u + 1) * v - 16 * u))
    (hW : W5 ≤ z * d)
    (h41 : 3 ≤ u → 4 * u * (u ^ 2 + u + 1) * (n * u - A * B) ≤ (u - 1) * (n * u)) :
    n * u ≤ 76 / 75 * A * B :=
  bound_of_cert chk_cert n A B u z d r0 r1 s0 s1 W5 X Y _hn hz hd hr0 hr1 hs0 hs1 hX hY hur hus hB hA
    h3 h3' h4 hW h41

end USF.C7675

#print axioms USF.C7675.const_7675
