"""Step 1: the gap in the coordinates kappa (Proposition "explicit form of the gap" of the note), as a polynomial identity."""
from flint import Ordering, fmpq, fmpq_mpoly_ctx

from tables import CROSSING, FOUR, centred_form, gap_with_bundles

NAMES = ["k" + "".join(map(str, p)) for p in FOUR.parts[1:]]
CTX = fmpq_mpoly_ctx.get(NAMES + ["z_ac", "z_ad", "z_bc", "z_bd"], Ordering.lex)
GENS = CTX.gens()
ZERO, ONE = CTX.constant(0), CTX.constant(1)
KAPPA = [ZERO] + list(GENS[:14])
Z_AC, Z_AD, Z_BC, Z_BD = GENS[14:]


def k(*blocks):
    return KAPPA[FOUR.block(*[["abcd".index(x) for x in b] for b in blocks])]


def exponential(x):
    out = [ONE] + [ZERO] * 14
    term = out
    for n in (1, 2, 3):
        term = [c * fmpq(1, n) for c in FOUR.times(term, x, ZERO)]
        out = [a + b for a, b in zip(out, term)]
    return out


def printed_form(half):
    """z.B0 z + 2 K.z + A + (z_ac z_bd - z_ad z_bc)^2, K = (g/2)(1, -1, -1, 1), and tr(P B0) - 2 sigma."""
    b0, g, constant, sigma, pb = centred_form(KAPPA, half)
    z = [Z_AC, Z_AD, Z_BC, Z_BD]
    form = sum((b0[i][j] * z[i] * z[j] for i in range(4) for j in range(4)), ZERO)
    det = Z_AC * Z_BD - Z_AD * Z_BC
    trace = pb[0][0] + pb[1][1] + pb[2][2] + pb[3][3]
    return form + g * (Z_AC - Z_AD - Z_BC + Z_BD) + constant + det * det, trace - 2 * sigma


def main():
    table = exponential(KAPPA)
    bundles = dict(zip(CROSSING, (Z_BD - k("ac"), -Z_BC - k("ad"), -Z_AD - k("bc"), Z_AC - k("bd"))))  # E = cof(z) - kappa
    value = gap_with_bundles(table, bundles, ZERO)
    form, trace_defect = printed_form(fmpq(1, 2))
    assert value == form, "explicit form of the gap"
    assert trace_defect == 0, "tr(P B0) = 2 sigma"
    print("  explicit form of the gap: equal, %d terms" % len(value.to_dict()))
    assert value != printed_form(fmpq(1, 4))[0]
    print("  control, 1/4 in place of 1/2 in the constant term: not equal")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O: the checks are assert statements")
    main()
