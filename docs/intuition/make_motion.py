"""Plot two lines identified by the classical map of Hexagon 2612.01605v1.

Run python make_motion.py with Python 3 and Pillow. No network access needed.
"""

from fractions import Fraction as F
import json
from math import cos, prod, tau
from functools import lru_cache
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

HERE = Path(__file__).resolve().parent
SCALE = 2
W, H = 840, 420
BG, INK, SOFT, RULE = "#0B192B", "#FFF4DE", "#B6C7D9", "#2B435A"
MINT, GOLD, CORAL = "#51E2CD", "#FFC85C", "#FF8979"


@lru_cache(None)
def font(size, style):
    files = {
        "regular": ("segoeui.ttf", "DejaVuSans.ttf"),
        "bold": ("segoeuib.ttf", "DejaVuSans-Bold.ttf"),
        "mono": ("consola.ttf", "DejaVuSansMono.ttf"),
    }
    for name in files[style]:
        try:
            return ImageFont.truetype(name, size * SCALE)
        except OSError:
            pass
    return ImageFont.load_default(size=size * SCALE)


def xy(x, y):
    return round(x * SCALE), round(y * SCALE)


def label(draw, x, y, value, size=18, color=INK, style="regular", anchor="lm"):
    draw.text(xy(x, y), value, color, font(size, style), anchor=anchor)


def line(draw, points, color=RULE, width=1):
    draw.line([xy(x, y) for x, y in points], color, round(width * SCALE), joint="curve")


def dot(draw, x, y, radius, color):
    draw.ellipse([xy(x - radius, y - radius), xy(x + radius, y + radius)], color)


def palette():
    colors = []
    for fg in (INK, SOFT, RULE, MINT, GOLD, CORAL, "#16484F", "#503F31", "#4B2D3C"):
        for t in range(25):
            for i in (1, 3, 5):
                a, b = int(BG[i:i + 2], 16), int(fg[i:i + 2], 16)
                colors.append(round(a + (b - a) * t / 24))
    result = Image.new("P", (1, 1))
    result.putpalette(colors)
    return result

# Exact restrictions of the classical map in anc/dc2_counterexample_pure_Q.json.
# Source: Samuil Petkov, https://hexagonmath.org/2612.01605v1 (CC BY 4.0).
# For each component the first triple is the polynomial in p at (x,q,z)=(1,1,0).
# The next triple is at (-1,3,Z2). Coefficients are in ascending power order.
P2 = F(88103813040386692024781802881064492402223797,
       14229446019923788538199890140197482878720)
Z2 = F(22813050813599171462000081327006866389,
       4464849947450987540450417272175008)
DATA = """
33582741079200648563549779745510157977846152956260653745328782941659648949255959182238264784695124681435591680401/19965558088979227686036082922455101682819246092192338367831226314336438152026209203834722821862671062332416000 7560094104804921744997147408526015764141293427858826085951263/470219992892354563354369266440687252817925423229901469922904 2878024204413388384/75894105971700640179
31046719785168916811212803991372212753713755779968439668290386436094892311913681357426883092303657579584624082970961/19965558088979227686036082922455101682819246092192338367831226314336438152026209203834722821862671062332416000 -1141864333943838521461199278148742016146007572432754458402014149/2351099964461772816771846332203436264089627116149507349614520 2878024204413388384/75894105971700640179
-16082682343818915161489644501232706744624610450817926411373956883980761560178174897327456554863915760944442222567399/1410122302265164713229121063867632919150937230999889534289983631143029391953212899365551072302005062347621734400 -23346704182100991616019758193129393210720664049301177625722448156343465/213370815241082499499434283780929242489809497773006237880293539934226 -106936877698361060160030087040/413259857291061669803515718787
-14960021567470657412480926798393108862697485158695848636239004107801607826801890031653555589520444790864487157086213479/1410122302265164713229121063867632919150937230999889534289983631143029391953212899365551072302005062347621734400 707063112546875956641002350000869990792647418857465115431054948505330199/213370815241082499499434283780929242489809497773006237880293539934226 -106936877698361060160030087040/413259857291061669803515718787
-1501260261028401591942935516823274958222988623444965762118417604622291042430511984057378884665943407052301136594863926270186751240873/6881428204807799153154044285911762277081416815474223752201863612275566441621396382854530092177060429997439861067294235764808800 -7730401146581161310224458000397977986460910476875167302664936026107331069489395956480640/3702237600177154388648264279474938620338675119531600012146001720217520315559100537921 -70652444394213755944052686592362821384151162880/14341100778736953735505329955837214323373222379
-1390147875422644572571868789188868996573236782106288794165283559926059896832716039800157866792758122524194026874051205029504352532358933/6881428204807799153154044285911762277081416815474223752201863612275566441621396382854530092177060429997439861067294235764808800 233593716791826341794311970281075790646542047286307840986821012077522927587560483274508864/3702237600177154388648264279474938620338675119531600012146001720217520315559100537921 -70652444394213755944052686592362821384151162880/14341100778736953735505329955837214323373222379
1837380436482882995193704748279446209986140338064018530127595138470062168944554544498640170399387136381510621249329015694359/7582539153487173390933013923214632712801488160125283907722374862393911879182154256684220657150094274674071760758017600 4740395815777544237148719129331886106921375584540342252763138501021944379683320/2039719134121209364821182691021669208659327974890405622837105298359563933171 43423737879624082951255589000812421120/7901118410485221910598935136184402129
1708542745262986079390068499227607171217152731190762850099031533934324940942995276235993440372581844894643091765519887968490589/7582539153487173390933013923214632712801488160125283907722374862393911879182154256684220657150094274674071760758017600 -143558373018066084024495290411702091667791121223825445345673101774123600952378296/2039719134121209364821182691021669208659327974890405622837105298359563933171 43423737879624082951255589000812421120/7901118410485221910598935136184402129
"""
rows = [tuple(map(F, row.split())) for row in DATA.strip().splitlines()]
left, right = rows[::2], rows[1::2]
assert len(left) == len(right) == 4
for (a, b, c), (u, v, w) in zip(left, right):
    # Compare coefficients after substituting p = P2 - t in the second row.
    assert (a, b, c) == (u + P2*v + P2**2*w, -v - 2*P2*w, w)


def restrict(raw, scale, x, q, z):
    """Recover a classical restriction from the full PBW table if available."""
    x, q = F(x), F(q)
    terms = [(tuple(map(int, key.split(","))), F(v)*scale) for key, v in raw.items()]

    def term(c, d, shift=0, dx=0, dq=0):
        # Evaluate the indicated derivative of x^shift times the p^c z^d coefficient.
        res = 0
        for (a, b, k, l), value in terms:
            if (k, l) != (c, d):
                continue
            a += shift
            ax = prod(a-i for i in range(dx))
            bq = prod(b-i for i in range(dq))
            res += value * ax * bq * x**(a-dx) * q**(b-dq)
        return res

    # Undo the first- and second-order corrections in the formal deformation.
    quad = term(2, 0)
    linear = term(1, 0) - term(0, 2, 4, 1) - term(0, 2, 2, 0, 1) + term(1, 1)*z
    correction = (term(1, 0, 0, 1) + term(0, 1, 0, 0, 1) - term(0, 2, 4, 2)
                  - 2*term(0, 2, 2, 1, 1) - term(0, 2, 0, 0, 2))
    constant = (term(0, 0) - correction/2 - F(153, 4)*term(0, 2, 2)
                + z*(term(0, 1) - term(0, 2, 2, 1) - term(0, 2, 0, 0, 1))
                + z**2*term(0, 2))
    return constant, linear, quad


def verify_source(path):
    source = json.loads(path.read_text(encoding="utf-8"))
    assert [F(x) for x in source["collision_Q4"]["P2"]] == [-1, 3, P2, Z2]
    scales = [(3, F(4, 135)), (2, F(-4, 27)), (0, F(1)), (1, F(1))]
    for j, (i, factor) in enumerate(scales):
        raw = source["Fhat_pbw"][i]
        assert restrict(raw, factor, 1, 1, 0) == left[j]
        assert restrict(raw, factor, -1, 3, Z2) == right[j]


source_file = HERE.parent.parent / "anc" / "dc2_counterexample_pure_Q.json"
if source_file.is_file():
    verify_source(source_file)


def evaluate(row, p):
    a, b, c = row
    return (c*p + b)*p + a


def link(d, start, end, color):
    x0, y0 = start
    x1, y1 = end
    line(d, [(x0+(x1-x0)*t, y0+(y1-y0)*t*t*(3-2*t))
             for t in (k/40 for k in range(41))], color, 2.5)


def frame(d, phase):
    t = F(round(-220000*(1 - cos(tau * phase))), 1000)
    # Opposite motions along the p coordinate. The two x values never coincide.
    u = float((t+440) / 440)
    label(d, 32, 36, "Two inputs, one shared output", 28, INK, "bold")
    label(d, 807, 36, f"t = {float(t):.2f}", 24, GOLD, "mono", "rm")
    line(d, [(32, 65), (808, 65)])
    label(d, 32, 90, "Input   (x, q, p, z)", 18, SOFT)
    label(d, 494, 90, "Output along each line", 18, SOFT)
    for y, point, value, frac, color in [
        (166, "(1, 1, t, 0)", t, u, MINT),
        (289, "(-1, 3, p₂ - t, z₂)", P2-t, 1-u, CORAL),
    ]:
        label(d, 32, y-32, point, 21, color, "mono")
        line(d, [(39, y), (292, y)], RULE, 3)
        for k in range(9):
            x = 39 + 253*k/8
            line(d, [(x, y-5), (x, y+5)], SOFT)
        x = 39 + 253*frac
        dot(d, x, y, 11, BG)
        dot(d, x, y, 7.5, color)
        label(d, 32, y+29, f"p = {float(value):.2f}", 18, INK, "mono")
        link(d, (313, y), (398, 226), color)

    for k, (name, row, other) in enumerate(zip("XQPZ", left, right)):
        y = 138 + k*59
        link(d, (399, 226), (472, y), "#50687B")
        label(d, 500, y, name, 21, INK, "bold", "mm")
        val = evaluate(row, t)
        assert val == evaluate(other, P2-t)
        a, b, c = map(float, row)
        vertex = -b / (2*c)
        low, high = sorted([a, a + vertex*b/2, a - 440*b + 440**2*c])[::2]

        def plot(fraction):
            arg = -440 + 440*fraction
            v = a + b*arg + c*arg**2
            return 526 + 116*fraction, y+17 - 34*(v-low)/(high-low)

        line(d, [plot(j/116) for j in range(117)], SOFT, 2)
        dot(d, *plot(u), 6.5, BG)
        dot(d, *plot(u), 4.5, GOLD)
        label(d, 808, y, f"{float(val):,.2f}", 20, GOLD, "mono", "rm")
    dot(d, 398, 226, 31, RULE)
    dot(d, 398, 226, 29, BG)
    label(d, 398, 224, "Φ", 30, INK, "bold", "mm")
    line(d, [(32, 355), (808, 355)])
    label(d, 32, 385, "p₂ ≈ 6191.654     z₂ ≈ 5109.478", 18, SOFT, "mono")
    label(d, 808, 385, "Equal before rounding", 19, GOLD, "bold", "rm")

if __name__ == "__main__":
    table = palette()
    frames = []
    count = 112
    for index in range(count):
        img = Image.new("RGB", xy(W, H), BG)
        frame(ImageDraw.Draw(img), index / count)
        small = img.resize((W, H), Image.Resampling.LANCZOS)
        frames.append(small.quantize(palette=table, dither=Image.Dither.NONE))
    frames[0].save(HERE / "motion.gif", save_all=True, append_images=frames[1:],
                   duration=80, loop=0, disposal=1, optimize=True)
