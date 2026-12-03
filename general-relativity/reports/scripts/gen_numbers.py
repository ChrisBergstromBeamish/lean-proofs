#!/usr/bin/env python3
"""gen_numbers.py -- agent A, GEM-2A (msg_810: one program for the family of worked numbers).

Reads the printed numbers of the worked examples from the source files (the edited versions of
29 November 2026, which supersede the originals where update U.3 says so; the numbers of these
passages are unchanged by the edit), and writes

  * Gemini/A/Numbers.lean            -- one Lean lemma per printed number, with its proof;
  * reports/scripts/gen_numbers_sources.md -- the table: lemma, claim, file, line, printed text.

Every printed value is located in its source line by the script (never typed by hand): the spec
below names the file, a line window and the printed token; the script finds the line, parses the
token (commas removed, a LaTeX "\\times10^{-k}" exponent read), and sets the tolerance to half a
unit in the last printed digit (contract D.0), unless the number is exact (kind "exact").
Inputs of the tables (radii, y values) are read from the source in the same way.

Proof method (no trust-expanding step): square roots are bounded by rational squares
(`Lemmas.sqrt_bounds`, norm_num on the squares); logarithms by mathlib's bounds on log 2 and the
series of log(1 - x) with its remainder (`Lemmas.log_bounds_mul`, `Lemmas.log_bounds_div`);
pi by mathlib's `Real.pi_gt_d6`, `Real.pi_lt_d6`. The script checks in exact rational arithmetic
that the bounds it emits close each inequality before writing it, so a failed check stops the run.

A numerical check is a check of the printed number, not a proof over a general domain
(prompt 2, item 5).
"""
import os, re, sys
from fractions import Fraction as Fr
from decimal import Decimal, getcontext

getcontext().prec = 80

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
SRCDIR = r"~/Desktop\Claude Code Handoff docs\Gemini-physics-GUT\edited_2026-11-29"
SRC = {
    'W6': os.path.join(SRCDIR, 'Wave-Function_Foundations_of_Forces_Singularity-Free_Gravity_and_Spacetime_Curvature_V6.md'),
    'CS': os.path.join(SRCDIR, 'Curved_Space_Work_Integral_Unified (V3).txt'),
}
SRCNAME = {'W6': 'edited V6 (W6)', 'CS': 'edited Curved Space V3 (CS)'}
LINES = {k: open(v, encoding='utf-8').read().split('\n') for k, v in SRC.items()}

# ---------------------------------------------------------------- locating printed tokens
def locate(src, win, token, occ=0):
    """Return (line_number, line_text) of the occ-th line in win containing token as a number.
    A table cell (a line whose stripped text is the token, as in CS's tab-separated tables) is
    preferred; otherwise the token is matched as a number inside the line."""
    lo, hi = win
    cells = [i for i in range(lo, hi + 1) if LINES[src][i - 1].strip() == token]
    if len(cells) > occ:
        return cells[occ], LINES[src][cells[occ] - 1]
    pat = re.compile(r'(?<![0-9.,])' + re.escape(token) + r'(?![0-9])')
    found = []
    for i in range(lo, hi + 1):
        line = LINES[src][i - 1]
        for _ in pat.finditer(line):
            found.append(i)
    if len(found) <= occ:
        sys.exit(f'token {token!r} (occurrence {occ}) not found in {src} lines {lo}-{hi}')
    n = found[occ]
    return n, LINES[src][n - 1]

def P(src, phrase):
    """The one-line window of the paragraph that contains phrase (robust to inserted lines)."""
    hits = [i + 1 for i, l in enumerate(LINES[src]) if phrase in l]
    if len(hits) != 1:
        sys.exit(f'anchor {phrase!r} found {len(hits)} times in {src}')
    return (hits[0], hits[0])

def parse(token):
    """Printed token -> (Fraction value, number of decimals for the tolerance, exponent)."""
    t = token.replace(',', '').replace('+', '').replace('$', '')
    m = re.fullmatch(r'(-?)(\d+)(?:\.(\d+))?(?:\\times10\^\{(-?\d+)\})?', t)
    if not m:
        sys.exit(f'cannot parse {token!r}')
    sign, ip, fp, ex = m.groups()
    fp = fp or ''
    v = Fr(int(ip + fp), 10 ** len(fp))
    e = int(ex) if ex else 0
    v = v * (Fr(10) ** e)
    if sign:
        v = -v
    dec = len(fp) - e          # decimals of the last printed digit
    return v, dec

def lean_frac(q):
    q = Fr(q)
    if q.denominator == 1:
        return f'({q.numerator} : ℝ)'
    return f'(({q.numerator} : ℝ) / {q.denominator})'

def half_unit(dec):
    return Fr(5, 10 ** (dec + 1))

# ---------------------------------------------------------------- exact real helpers
def dsqrt(q):
    return Decimal(q.numerator) / Decimal(q.denominator)

def sqrt_dec(q):
    return dsqrt(Fr(q)).sqrt()

def ln_dec(q):
    return dsqrt(Fr(q)).ln()

PI = None
def pi_dec():
    global PI
    if PI is None:   # Machin's formula
        def arctan_inv(n):
            x = Decimal(1) / n; x2 = x * x; s = x; t = x; k = 1
            while True:
                t = -t * x2; k += 2; d = t / k
                if abs(d) < Decimal(10) ** -75: break
                s += d
            return s
        PI = 4 * (4 * arctan_inv(5) - arctan_inv(239))
    return PI

def to_fr(d, places, up):
    """Decimal -> Fraction rounded down/up at 10^-places."""
    scale = Decimal(10) ** places
    x = d * scale
    i = int(x.to_integral_value(rounding='ROUND_CEILING' if up else 'ROUND_FLOOR'))
    return Fr(i, 10 ** places)

# ---------------------------------------------------------------- atom bounds
def sqrt_atom(arg_q, places):
    s = sqrt_dec(arg_q)
    lo = to_fr(s, places, False); hi = to_fr(s, places, True)
    if hi == lo: hi = lo + Fr(1, 10 ** places)
    assert lo >= 0 and lo * lo < arg_q < hi * hi
    return lo, hi

LN2_LO = Fr(6931471803, 10 ** 10); LN2_HI = Fr(6931471808, 10 ** 10)

def log_atom(q, eps):
    """Choose k, x, n with q = 2^k (1-x) (or (1-x)/2^|k|) and remainder < eps; return lemma data."""
    q = Fr(q)
    k = 0
    y = q
    while y > Fr(4, 3): y /= 2; k += 1
    while y <= Fr(2, 3): y *= 2; k -= 1
    x = 1 - y
    ax = abs(x)
    n = 1
    while ax ** (n + 1) / (1 - ax) >= eps / 2: n += 1
    S = sum(x ** (i + 1) / (i + 1) for i in range(n))
    R = ax ** (n + 1) / (1 - ax)
    if k >= 0:
        low = k * LN2_LO - S - R; high = k * LN2_HI - S + R; form = 'mul'
    else:
        low = -(-k) * LN2_HI - S - R; high = -(-k) * LN2_LO - S + R; form = 'div'
    true = ln_dec(q)
    places = 16
    LO = to_fr(Decimal(low.numerator) / Decimal(low.denominator), places, False)
    HI = to_fr(Decimal(high.numerator) / Decimal(high.denominator), places, True)
    assert Decimal(LO.numerator) / LO.denominator <= true <= Decimal(HI.numerator) / HI.denominator
    return dict(k=abs(k), x=x, n=n, form=form, LO=LO, HI=HI)

# ---------------------------------------------------------------- the specification
# Each entry: name, claim, src, win (line window), token, occ, kind ('abs' | 'exact' | 'gt0' | 'lt0'),
# expr (Lean, with {placeholders} filled from input tokens), atoms: list of
#   ('sqrt', lean_arg, Fraction) | ('log', lean_arg, Fraction) | ('pi',)
# lin: (coefficients of the atoms, constant) giving the value of expr in Python.
SPECS = []
def add(**kw):
    SPECS.append(kw)

# -- CS-6-7: the falling energy account (CS L224-260), L = 1000, r0 = 2000, e = f(r0) = 1/sqrt 2
W67 = (224, 262)
add(name='CS_6_7_e', claim='CS-6-7', src='CS', win=W67, token='0.70711', occ=0, kind='abs',
    expr='Real.sqrt (1 - 1000 / 2000)', atoms=[('sqrt', '1 - 1000 / 2000', Fr(1, 2))], lin=([1], 0))
for r, ftok, gtok, ktok, q in [(1500, '0.57735', '1.22474', '0.12976', Fr(1, 3)),
                               (1100, '0.30151', '2.34521', '0.40560', Fr(1, 11)),
                               (1010, '0.09950', '7.10634', '0.60760', Fr(1, 101))]:
    rline, _ = locate('CS', W67, str(r))
    add(name=f'CS_6_7_f{r}', claim='CS-6-7', src='CS', win=W67, token=ftok, occ=0, kind='abs',
        expr=f'Real.sqrt (1 - 1000 / {r})', atoms=[('sqrt', f'1 - 1000 / {r}', 1 - Fr(1000, r))],
        lin=([1], 0), inputs=f'r = {r} (CS L{rline})')
    g = Fr(1, 2) / q
    add(name=f'CS_6_7_g{r}', claim='CS-6-7', src='CS', win=W67, token=gtok, occ=0, kind='abs',
        expr=f'Real.sqrt ({g.numerator} / {g.denominator})',
        atoms=[('sqrt', f'{g.numerator} / {g.denominator}', g)], lin=([1], 0),
        inputs=f'gamma = e/f = sqrt((1/2)/(1 - 1000/{r}))')
    add(name=f'CS_6_7_k{r}', claim='CS-6-7', src='CS', win=W67, token=ktok, occ=0, kind='abs',
        expr=f'Real.sqrt (1 - 1000 / 2000) - Real.sqrt (1 - 1000 / {r})',
        atoms=[('sqrt', '1 - 1000 / 2000', Fr(1, 2)), ('sqrt', f'1 - 1000 / {r}', 1 - Fr(1000, r))],
        lin=([1, -1], 0), inputs='f(gamma - 1) = e - f')
add(name='CS_6_7_log', claim='CS-6-7', src='CS', win=(258, 262), token='0.852374', occ=0, kind='abs',
    expr='Real.log (11 / 2) / 2', atoms=[('log', '11 / 2', Fr(11, 2))], lin=([Fr(1, 2)], 0),
    inputs='int g dl/c^2 from 2000 to 1100 = ln(e/f(1100)) = ln sqrt(11/2)')
add(name='CS_6_7_exp', claim='CS-6-7', src='CS', win=(258, 262), token='2.34521', occ=0, kind='abs',
    expr='Real.sqrt (11 / 2)', atoms=[('sqrt', '11 / 2', Fr(11, 2))], lin=([1], 0),
    inputs='its exponential, e/f(1100)')

# -- CS-7-4: the components at L = 1000, r = 2000 (CS L286-297)
W74 = (284, 300)
add(name='CS_7_4_Cr', claim='CS-7-4', src='CS', win=W74, token='-1.25\\times10^{-7}', occ=0, kind='exact',
    expr='-(1000 : ℝ) / 2000 ^ 3', atoms=[], lin=([], Fr(-1000, 2000 ** 3)))
add(name='CS_7_4_Cth', claim='CS-7-4', src='CS', win=W74, token='+6.25\\times10^{-8}', occ=0, kind='exact',
    expr='(1000 : ℝ) / (2 * 2000 ^ 3)', atoms=[], lin=([], Fr(1000, 2 * 2000 ** 3)))
add(name='CS_7_4_Krth', claim='CS-7-4', src='CS', win=W74, token='-6.25\\times10^{-8}', occ=0, kind='exact',
    expr='-(1000 : ℝ) / (2 * 2000 ^ 3)', atoms=[], lin=([], Fr(-1000, 2 * 2000 ** 3)))
add(name='CS_7_4_Kthph', claim='CS-7-4', src='CS', win=W74, token='+1.25\\times10^{-7}', occ=0, kind='exact',
    expr='(1000 : ℝ) / 2000 ^ 3', atoms=[], lin=([], Fr(1000, 2000 ** 3)))
add(name='CS_7_4_K', claim='CS-7-4', src='CS', win=W74, token='1.875\\times10^{-13}', occ=0, kind='exact',
    expr='12 * (1000 : ℝ) ^ 2 / 2000 ^ 6', atoms=[], lin=([], Fr(12 * 1000 ** 2, 2000 ** 6)))

# -- CS-8-4: L1 = 1000 at x = 0, L2 = 500 at x = 10000 (CS L317-342); x* = 10000(2 - sqrt 2)
W84 = (316, 342)
for x, t1, t2, tF, tf in [(4000, '0.250000', '0.083333', '0.666667', '0.816497'),
                          (8000, '0.125000', '0.250000', '0.625000', '0.790569')]:
    xline, _ = locate('CS', W84, str(x))
    occ1 = 0
    add(name=f'CS_8_4_a{x}', claim='CS-8-4', src='CS', win=(xline, xline + 5), token=t1, occ=0, kind='abs',
        expr=f'(1000 : ℝ) / {x}', atoms=[], lin=([], Fr(1000, x)), inputs=f'x = {x} (CS L{xline})')
    add(name=f'CS_8_4_b{x}', claim='CS-8-4', src='CS', win=(xline, xline + 5), token=t2, occ=0, kind='abs',
        expr=f'(500 : ℝ) / (10000 - {x})', atoms=[], lin=([], Fr(500, 10000 - x)))
    Fx = 1 - Fr(1000, x) - Fr(500, 10000 - x)
    add(name=f'CS_8_4_F{x}', claim='CS-8-4', src='CS', win=(xline, xline + 5), token=tF, occ=0, kind='abs',
        expr=f'(1 : ℝ) - 1000 / {x} - 500 / (10000 - {x})', atoms=[], lin=([], Fx))
    add(name=f'CS_8_4_f{x}', claim='CS-8-4', src='CS', win=(xline, xline + 5), token=tf, occ=0, kind='abs',
        expr=f'Real.sqrt ({Fx.numerator} / {Fx.denominator})',
        atoms=[('sqrt', f'{Fx.numerator} / {Fx.denominator}', Fx)], lin=([1], 0))
# middle row, with x* = 10000 (2 - sqrt 2): sqrt 2 linear forms
add(name='CS_8_4_xs', claim='CS-8-4', src='CS', win=W84, token='5857.9', occ=0, kind='abs',
    expr='(10000 : ℝ) * (2 - Real.sqrt 2)', atoms=[('sqrt', '2', Fr(2))], lin=([-10000], 20000),
    inputs='x* = 10000 sqrt1000/(sqrt1000 + sqrt500) = 10000 (2 - sqrt 2)')
add(name='CS_8_4_axs', claim='CS-8-4', src='CS', win=W84, token='0.170711', occ=0, kind='abs',
    expr='(1 : ℝ) / 10 + Real.sqrt 2 / 20', atoms=[('sqrt', '2', Fr(2))], lin=([Fr(1, 20)], Fr(1, 10)),
    inputs='1000/x* = (2 + sqrt 2)/20')
add(name='CS_8_4_bxs', claim='CS-8-4', src='CS', win=W84, token='0.120711', occ=0, kind='abs',
    expr='(1 : ℝ) / 20 + Real.sqrt 2 / 20', atoms=[('sqrt', '2', Fr(2))], lin=([Fr(1, 20)], Fr(1, 20)),
    inputs='500/(10000 - x*) = (1 + sqrt 2)/20')
add(name='CS_8_4_Fxs', claim='CS-8-4', src='CS', win=W84, token='0.708579', occ=0, kind='abs',
    expr='(17 : ℝ) / 20 - Real.sqrt 2 / 10', atoms=[('sqrt', '2', Fr(2))], lin=([Fr(-1, 10)], Fr(17, 20)),
    inputs='F(x*) = (17 - 2 sqrt 2)/20')
# f(x*) = sqrt((17 - 2 sqrt 2)/20): nested root, written by hand in WorkIntegralNum (token recorded here)
NESTED = [('CS_8_4_fxs', 'CS-8-4', 'CS', W84, '0.841771')]

# -- CS-9.1-4 (CS L390)
add(name='CS_9_1_4_n', claim='CS-9.1-4', src='CS', win=(386, 392), token='234.477515524', occ=0, kind='abs',
    expr='(500 : ℝ) / 3 * Real.sqrt 2 - Real.sqrt (3 / 2)',
    atoms=[('sqrt', '2', Fr(2)), ('sqrt', '3 / 2', Fr(3, 2))], lin=([Fr(500, 3), -1], 0),
    inputs='(2/3)(50^{3/2} - 1.5^{3/2}) = (500/3) sqrt 2 - sqrt(3/2)')

# -- CS-9.3-3 (CS L454-476): y = 2Gm0/(c^2 R); f(R) = 1 - y/2, L/R = 1 - (1 - y/2)^2, M/m0 = 1 - y/4
W933 = (452, 478)
rows = [('0.5', '0.7500', '0.4375', '0.8750'), ('1', '0.5000', '0.7500', '0.7500'),
        ('1.5', '0.2500', '0.9375', '0.6250'), ('2', '0.0000', '1.0000', '0.5000')]
for ytok, a, b, c in rows:
    yline, _ = locate('CS', W933, ytok)
    y, _ = parse(ytok)
    yl = lean_frac(y)
    tag = ytok.replace('.', '_')
    add(name=f'CS_9_3_3_f{tag}', claim='CS-9.3-3', src='CS', win=(yline, yline + 3), token=a, occ=0, kind='exact',
        expr=f'1 - {yl} / 2', atoms=[], lin=([], 1 - y / 2), inputs=f'y = {ytok} (CS L{yline})')
    add(name=f'CS_9_3_3_L{tag}', claim='CS-9.3-3', src='CS', win=(yline, yline + 3), token=b, occ=0, kind='exact',
        expr=f'1 - (1 - {yl} / 2) ^ 2', atoms=[], lin=([], 1 - (1 - y / 2) ** 2))
    add(name=f'CS_9_3_3_M{tag}', claim='CS-9.3-3', src='CS', win=(yline, yline + 3), token=c, occ=0, kind='exact',
        expr=f'1 - {yl} / 4', atoms=[], lin=([], 1 - y / 4))

# -- CS-9.4-4 (CS L502-505): G = c = 1, m1 = 500, m2 = 250, d = 10000, a = 1/10000
a = Fr(1, 10000)
add(name='CS_9_4_4_B1', claim='CS-9.4-4', src='CS', win=(500, 503), token='737.5', occ=0, kind='exact',
    expr='(500 : ℝ) + 250 - 1 / 10000 * 500 * 250', atoms=[], lin=([], 750 - a * 500 * 250))
B2 = 750 - a * 500 * 250 - a ** 2 * 500 * 250 * 750 / 2
add(name='CS_9_4_4_B2', claim='CS-9.4-4', src='CS', win=(500, 503), token='737.03125', occ=0, kind='exact',
    expr='(500 : ℝ) + 250 - 1 / 10000 * 500 * 250 - (1 / 10000) ^ 2 * 500 * 250 * (500 + 250) / 2',
    atoms=[], lin=([], B2))
add(name='CS_9_4_4_2B', claim='CS-9.4-4', src='CS', win=(500, 503), token='1474.0625', occ=0, kind='exact',
    expr='2 * ((500 : ℝ) + 250 - 1 / 10000 * 500 * 250 - (1 / 10000) ^ 2 * 500 * 250 * (500 + 250) / 2)',
    atoms=[], lin=([], 2 * B2))
q95 = 1 - 2 * a * 250; q90 = 1 - 2 * a * 500
add(name='CS_9_4_4_dbl', claim='CS-9.4-4', src='CS', win=(503, 506), token='724.51', occ=0, kind='abs',
    expr='500 * Real.sqrt (1 - 2 * (1 / 10000) * 250) + 250 * Real.sqrt (1 - 2 * (1 / 10000) * 500)',
    atoms=[('sqrt', '1 - 2 * (1 / 10000) * 250', q95), ('sqrt', '1 - 2 * (1 / 10000) * 500', q90)],
    lin=([500, 250], 0))
add(name='CS_9_4_4_s1', claim='CS-9.4-4', src='CS', win=(503, 506), token='737.17', occ=0, kind='abs',
    expr='500 + 250 * Real.sqrt (1 - 2 * (1 / 10000) * 500)',
    atoms=[('sqrt', '1 - 2 * (1 / 10000) * 500', q90)], lin=([250], 500))
add(name='CS_9_4_4_s2', claim='CS-9.4-4', src='CS', win=(503, 506), token='737.34', occ=0, kind='abs',
    expr='250 + 500 * Real.sqrt (1 - 2 * (1 / 10000) * 250)',
    atoms=[('sqrt', '1 - 2 * (1 / 10000) * 250', q95)], lin=([500], 250))

# -- W6 §§6-9 (edited V6; windows by anchor phrase, so inserted lines do not move them)
A665 = P('W6', 'this turning base occurs at r = 800')
A668 = P('W6', 'needs a local velocity of only 0.6 c')
A672 = P('W6', 'observer B at r = 900 measures E_B = 6 E_0')
A675 = P('W6', 'accumulated clock time T_A evaluates to')
A681 = P('W6', 'Because f_A² / f_D² = (-4) / (1/11) = -44')
A683 = P('W6', 'the outward radial light speed c(1 - L/r) flips sign')
A684 = P('W6', 'Three structural steps produce conjugate pairs')
A685 = P('W6', "Extending A's clock rule")
A692 = P('W6', '**1. Mass Reading**')
A695 = P('W6', 'If the rope is cut at r = 2L')
add(name='W6_6_5_n', claim='W6-6-5', src='W6', win=A665, token='800', occ=0, kind='exact',
    expr='(1000 : ℝ) / (1 + (1 / 2) ^ 2)', atoms=[], lin=([], Fr(1000) / (1 + Fr(1, 4))),
    inputs='L = 1,000 and e = 0.5, the same line')
add(name='W6_6_8_n', claim='W6-6-8', src='W6', win=A668, token='0.6', occ=0, kind='exact',
    expr='(1 - (1 / 2 : ℝ) ^ 2) / (1 + (1 / 2) ^ 2)', atoms=[], lin=([], (1 - Fr(1, 4)) / (1 + Fr(1, 4))))
for tok, n in [('19.900', 99), ('63.214', 999), ('199.990', 9999), ('632.452', 99999)]:
    add(name=f'W6_7_2_{n}', claim='W6-7-2', src='W6', win=A672, token=tok, occ=0, kind='abs',
        expr=f'2 * Real.sqrt {n}', atoms=[('sqrt', f'{n}', Fr(n))], lin=([2], 0))
W75 = A675
for tok, rl, q, occ in [('2,758.9', '900', Fr(1, 10), 0), ('7,184.1', '990', Fr(1, 100), 0),
                        ('11,771.2', '999', Fr(1, 1000), 0), ('16,374.6', '9999 / 10', Fr(1, 10 ** 4), 0),
                        ('20,979.6', '99999 / 100', Fr(1, 10 ** 5), 0)]:
    rv = Fr(eval(rl.replace(' ', '')))   # the radius, from the claim's own statement
    nm = rl.replace(' / ', '_')
    add(name=f'W6_7_5_{nm}', claim='W6-7-5', src='W6', win=W75, token=tok, occ=occ, kind='abs',
        expr=f'2 * ((200 : ℝ) + 1000 * Real.log (4 / 5) - ({rl} + 1000 * Real.log ({q.numerator} / {q.denominator})))',
        atoms=[('log', '4 / 5', Fr(4, 5)), ('log', f'{q.numerator} / {q.denominator}', q)],
        lin=([2000, -2000], 2 * (200 - rv)))
add(name='W6_7_5_mirror', claim='W6-7-5', src='W6', win=W75, token='5,517.8', occ=0, kind='abs',
    expr='4 * ((200 : ℝ) + 1000 * Real.log (4 / 5) - (900 + 1000 * Real.log (1 / 10)))',
    atoms=[('log', '4 / 5', Fr(4, 5)), ('log', '1 / 10', Fr(1, 10))], lin=([4000, -4000], 4 * (200 - 900)))
add(name='W6_8_1_ratio', claim='W6-8-1', src='W6', win=A681, token='-44', occ=0, kind='exact',
    expr='((1 : ℝ) - 1000 / 200) / (1 - 1000 / 1100)', atoms=[], lin=([], (1 - Fr(1000, 200)) / (1 - Fr(1000, 1100))))
add(name='W6_8_1_n', claim='W6-8-1', src='W6', win=A681, token='6.633', occ=0, kind='abs',
    expr='Real.sqrt 44', atoms=[('sqrt', '44', Fr(44))], lin=([1], 0))
add(name='W6_8_3_out', claim='W6-8-3', src='W6', win=A683, token='0.0909', occ=0, kind='abs',
    expr='(1 : ℝ) / 11', atoms=[], lin=([], Fr(1, 11)), inputs='c(1 - 1000/1100) = c/11')
add(name='W6_8_3_in', claim='W6-8-3', src='W6', win=A683, token='0.111', occ=0, kind='abs',
    expr='(1 : ℝ) / 9', atoms=[], lin=([], Fr(1, 9)),
    inputs='c(1 - 1000/900) = -c/9; printed "-0.111 c", compared in magnitude')
add(name='W6_8_4_re', claim='W6-8-4', src='W6', win=A684, token='-1,179.4', occ=0, kind='abs',
    expr='(900 : ℝ) - 1000 * Real.log 8', atoms=[('log', '8', Fr(8))], lin=([-1000], 900))
add(name='W6_8_4_im', claim='W6-8-4', src='W6', win=A684, token='3,141.6', occ=0, kind='abs',
    expr='1000 * π', atoms=[('pi',)], lin=([1000], 0))
add(name='W6_8_4_sre', claim='W6-8-4', src='W6', win=A684, token='6,283.2', occ=0, kind='abs',
    expr='2000 * π', atoms=[('pi',)], lin=([2000], 0), inputs='(+-2i)(c dt): real part 2000 pi')
add(name='W6_8_4_sim', claim='W6-8-4', src='W6', win=A684, token='2,358.9', occ=0, kind='abs',
    expr='-(2 * ((900 : ℝ) - 1000 * Real.log 8))', atoms=[('log', '8', Fr(8))], lin=([2000], -1800),
    inputs='(+-2i)(c dt): imaginary part -+2(900 - 1000 ln 8)')
add(name='W6_8_5_D', claim='W6-8-5', src='W6', win=A685, token='2,358.9', occ=0, kind='abs',
    expr='2 * ((200 : ℝ) + 1000 * Real.log (4 / 5) - (1100 + 1000 * Real.log (1 / 10)))',
    atoms=[('log', '4 / 5', Fr(4, 5)), ('log', '1 / 10', Fr(1, 10))], lin=([2000, -2000], 2 * (200 - 1100)))
# r0 = 1,273.46: the zero of H(200) - H(r) on r > 1000, bracketed at r0 -+ half a unit
R0 = dict(claim='W6-8-5', src='W6', win=A685, token='1,273.46')
add(name='W6_9_2_2', claim='W6-9-2', src='W6', win=A692, token='1.414', occ=0, kind='abs',
    expr='Real.sqrt 2', atoms=[('sqrt', '2', Fr(2))], lin=([1], 0))
add(name='W6_9_2_1001', claim='W6-9-2', src='W6', win=A692, token='31.6', occ=0, kind='abs',
    expr='Real.sqrt 1001', atoms=[('sqrt', '1001', Fr(1001))], lin=([1], 0))
add(name='W6_9_5_n', claim='W6-9-5', src='W6', win=A695, token='0.70711', occ=0, kind='abs',
    expr='Real.sqrt 2⁻¹', atoms=[('sqrt', '2⁻¹', Fr(1, 2))], lin=([1], 0), inputs='1/sqrt 2 = sqrt(2^-1)')

# ---------------------------------------------------------------- generation
out = []
rows_md = []
def value_of(spec):
    coefs, const = spec['lin']
    v = Decimal(Fr(const).numerator) / Decimal(Fr(const).denominator)
    for c, at in zip(coefs, spec['atoms']):
        c = Fr(c); cd = Decimal(c.numerator) / Decimal(c.denominator)
        if at[0] == 'sqrt': v += cd * sqrt_dec(at[2])
        elif at[0] == 'log': v += cd * ln_dec(at[2])
        elif at[0] == 'pi': v += cd * pi_dec()
    return v

def emit_atom_haves(spec, slack):
    coefs, const = spec['lin']
    total = sum(abs(Fr(c)) for c in coefs) or Fr(1)
    eps = Fr(slack) / (4 * total)
    lines = []; hyps = []; ivl = [Fr(const), Fr(const)]
    for i, (c, at) in enumerate(zip(coefs, spec['atoms'])):
        c = Fr(c)
        if at[0] == 'sqrt':
            places = 4
            while True:
                lo, hi = sqrt_atom(at[2], places)
                if hi - lo < eps: break
                places += 1
            lines.append(f'  have h{i} := Lemmas.sqrt_bounds (x := ({at[1]} : ℝ)) (lo := {lean_frac(lo)}) '
                         f'(hi := {lean_frac(hi)}) (by norm_num) (by norm_num) (by norm_num) (by norm_num)')
        elif at[0] == 'log':
            d = log_atom(at[2], eps)
            lo, hi = d['LO'], d['HI']
            lem = 'log_bounds_mul' if d['form'] == 'mul' else 'log_bounds_div'
            lines.append(f'  have h{i} : {lean_frac(lo)} ≤ Real.log ({at[1]} : ℝ) ∧ Real.log ({at[1]} : ℝ) ≤ {lean_frac(hi)} := by')
            lines.append(f'    have h := Lemmas.{lem} (q := ({at[1]} : ℝ)) (x := {lean_frac(d["x"])}) {d["k"]} {d["n"]} '
                         f'(by norm_num) (by norm_num [abs_of_pos, abs_of_neg])')
            lines.append(f'    exact ⟨le_trans (by norm_num [Finset.sum_range_succ, abs_of_pos, abs_of_neg]) h.1, '
                         f'le_trans h.2 (by norm_num [Finset.sum_range_succ, abs_of_pos, abs_of_neg])⟩')
        elif at[0] == 'pi':
            lo, hi = Fr(3141592, 10 ** 6), Fr(3141593, 10 ** 6)
            lines.append(f'  have h{i} : (3.141592 : ℝ) < π ∧ π < 3.141593 := ⟨Real.pi_gt_d6, Real.pi_lt_d6⟩')
        hyps += [f'h{i}.1', f'h{i}.2']
        if c >= 0: ivl[0] += c * lo; ivl[1] += c * hi
        else: ivl[0] += c * hi; ivl[1] += c * lo
    return lines, hyps, ivl

for spec in SPECS:
    line, text = locate(spec['src'], spec['win'], spec['token'], spec.get('occ', 0))
    v, dec = parse(spec['token'])
    true = value_of(spec)
    hdr = (f'/-- {spec["claim"]}: {SRCNAME[spec["src"]]} L{line}, printed "{spec["token"]}"'
           + (f'; {spec["inputs"]}' if spec.get('inputs') else '') + '. -/')
    if spec['kind'] == 'exact':
        exact = Fr(spec['lin'][1]) if not spec['atoms'] else None
        if exact is None or exact != v:
            sys.exit(f'{spec["name"]}: exact value {exact} differs from printed {v}')
        nm = spec['name']
        out.append(f'/-- The printed value of `{nm}` (generated from the source). -/')
        out.append(f'noncomputable def v_{nm} : ℝ := {lean_frac(v)}')
        out.append(hdr)
        out.append(f'theorem {nm} : {spec["expr"]} = v_{nm} := by unfold v_{nm}; norm_num')
        rows_md.append((spec['name'], spec['claim'], SRCNAME[spec['src']], line, spec['token'], 'exact'))
    else:
        t = half_unit(dec)
        vd = Decimal(v.numerator) / Decimal(v.denominator)
        td = Decimal(t.numerator) / Decimal(t.denominator)
        if not abs(true - vd) < td:
            sys.exit(f'{spec["name"]}: |{true} - {vd}| >= {td}: the printed value fails at this tolerance')
        slack = (td - abs(true - vd))
        slack = Fr(str(slack)) if slack > 0 else Fr(0)
        nm = spec['name']
        out.append(f'/-- The printed value of `{nm}` (generated from the source). -/')
        out.append(f'noncomputable def v_{nm} : ℝ := {lean_frac(v)}')
        out.append(f'/-- Half a unit in the last printed digit of `{nm}`. -/')
        out.append(f'noncomputable def t_{nm} : ℝ := {lean_frac(t)}')
        if spec['atoms']:
            lines, hyps, ivl = emit_atom_haves(spec, slack)
            if not (v - t < ivl[0] and ivl[1] < v + t):
                sys.exit(f'{spec["name"]}: bounds {ivl} do not close within {v} +- {t}')
            out.append(hdr)
            out.append(f'theorem {nm} : |{spec["expr"]} - v_{nm}| < t_{nm} := by')
            out.append(f'  unfold v_{nm} t_{nm}')
            out += lines
            out.append(f'  rw [abs_sub_lt_iff]; constructor <;> linarith [{", ".join(hyps)}]')
        else:
            out.append(hdr)
            out.append(f'theorem {nm} : |{spec["expr"]} - v_{nm}| < t_{nm} := by')
            out.append(f'  unfold v_{nm} t_{nm}')
            out.append('  rw [abs_sub_lt_iff]; constructor <;> norm_num')
        rows_md.append((spec['name'], spec['claim'], SRCNAME[spec['src']], line, spec['token'],
                        f'|x - {v}| < {t}'))
    out.append('')

# r0 brackets
line, text = locate(R0['src'], R0['win'], R0['token'])
v, dec = parse(R0['token'])
t = half_unit(dec)
out.append('/-- The printed value of r₀ (W6-8-5, generated from the source). -/')
out.append(f'noncomputable def v_W6_8_5_r0 : ℝ := {lean_frac(v)}')
out.append('/-- Half a unit in the last printed digit of r₀. -/')
out.append(f'noncomputable def t_W6_8_5_r0 : ℝ := {lean_frac(t)}')
out.append(f'theorem W6_8_5_r0_lo_eq : v_W6_8_5_r0 - t_W6_8_5_r0 = {lean_frac(v - t)} := by '
           f'unfold v_W6_8_5_r0 t_W6_8_5_r0; norm_num')
out.append(f'theorem W6_8_5_r0_hi_eq : v_W6_8_5_r0 + t_W6_8_5_r0 = {lean_frac(v + t)} := by '
           f'unfold v_W6_8_5_r0 t_W6_8_5_r0; norm_num')
out.append('')
def Hdiff(r):  # H(200) - H(r), r > 1000
    r = Fr(r)
    return Decimal(200) + 1000 * ln_dec(Fr(4, 5)) - (Decimal(r.numerator) / r.denominator + 1000 * ln_dec(r / 1000 - 1))
for nm, r, sign in [('W6_8_5_r0_lo', v - t, 'pos'), ('W6_8_5_r0_hi', v + t, 'neg')]:
    val = Hdiff(r)
    if (val > 0) != (sign == 'pos'):
        sys.exit(f'{nm}: H(200) - H({r}) = {val}, wrong sign: the printed r0 fails at this tolerance')
    q = r / 1000 - 1
    spec = dict(lin=([1000, -1000], 200 - r), atoms=[('log', '4 / 5', Fr(4, 5)), ('log', f'{q.numerator} / {q.denominator}', q)])
    slack = Fr(str(abs(val)))
    lines, hyps, ivl = emit_atom_haves(spec, slack)
    expr = f'(200 : ℝ) + 1000 * Real.log (4 / 5) - ({lean_frac(r)} + 1000 * Real.log ({q.numerator} / {q.denominator}))'
    if sign == 'pos':
        assert ivl[0] > 0
        stmt = f'0 < {expr}'
    else:
        assert ivl[1] < 0
        stmt = f'{expr} < 0'
    out.append(f'/-- W6-8-5: {SRCNAME["W6"]} L{line}, printed "{R0["token"]}"; the sign of H(200) - H(r) at '
               f'r = {float(r)} (r0 within half a unit of the printed value). -/')
    out.append(f'theorem {nm} : {stmt} := by')
    out += lines
    out.append(f'  linarith [{", ".join(hyps)}]')
    out.append('')
    rows_md.append((nm, 'W6-8-5', SRCNAME['W6'], line, R0['token'], f'sign at r = {r}'))

for nm, claim, src, win, tok in NESTED:
    line, _ = locate(src, win, tok)
    v, dec = parse(tok)
    t = half_unit(dec)
    out.append(f'/-- {claim}: {SRCNAME[src]} L{line}, printed "{tok}" (nested root; its check is '
               f'written by hand in `Gemini.A.WorkIntegralNum`). -/')
    out.append(f'noncomputable def v_{nm} : ℝ := {lean_frac(v)}')
    out.append(f'/-- Half a unit in the last printed digit of `{nm}`. -/')
    out.append(f'noncomputable def t_{nm} : ℝ := {lean_frac(t)}')
    out.append('')
    rows_md.append((nm, claim, SRCNAME[src], line, tok, f'|x - {v}| < {t} (hand-written proof)'))

header = '''import Gemini.A.Lemmas

/-!
# Gemini · A · Numbers — GENERATED by reports/scripts/gen_numbers.py (do not edit by hand)

One lemma per printed number of the worked examples of CS and W6 that agent A's modules check.
Each docstring names the claim, the source file and line, and the printed text. Tolerance: half a
unit in the last printed digit (contract D.0). Square roots: rational squares; logarithms:
mathlib's log 2 bounds and the series of log(1 − x) with remainder; π: `Real.pi_gt_d6`,
`Real.pi_lt_d6`. A numerical check is a check, not a proof over a general domain.
Certified: no `sorry`, no axiom, no trust-expanding step (`norm_num`, `linarith` only).
-/

open Real

set_option maxHeartbeats 1000000

namespace GUT.Numbers
'''
path = os.path.join(ROOT, 'Gemini', 'A', 'Numbers.lean')
with open(path, 'w', encoding='utf-8', newline='\n') as fh:
    fh.write(header + '\n' + '\n'.join(out) + '\nend GUT.Numbers\n')
md = ['| Lemma (GUT.Numbers) | Claim | Source file | Line | Printed | Check |', '|---|---|---|---|---|---|']
for r in rows_md:
    md.append('| `' + r[0] + '` | ' + r[1] + ' | ' + r[2] + ' | ' + str(r[3]) + ' | ' + r[4].replace('|', '\\|') + ' | ' + r[5] + ' |')
with open(os.path.join(ROOT, 'reports', 'scripts', 'gen_numbers_sources.md'), 'w', encoding='utf-8', newline='\n') as fh:
    fh.write('\n'.join(md) + '\n')
print(f'wrote {len(rows_md)} entries to {path}')
