# /// script
# requires-python = ">=3.10"
# dependencies = ["reportlab>=4.2,<6", "matplotlib>=3.9,<3.12"]
# ///
"""Build the A52 proof addendum. Run with 'uv run render_addendum.py'."""
from functools import lru_cache
from pathlib import Path
import re

import matplotlib as mpl
from matplotlib.font_manager import FontProperties
from matplotlib.mathtext import MathTextParser
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

ROOT = Path(__file__).resolve().parent
DEST = ROOT / "output/pdf/A52-implementation.pdf"
ORIGINAL = "https://github.com/Kuprel/oqm-a52/blob/87a3954d52072b2c22bd5ead85b138faefd6498e/output/pdf/A52.pdf"
ISSUE = "https://github.com/jpbruneton/open_quantum_problems/issues/144#issuecomment-7814377055"
ENTRY = "https://openquantumproblems.com/p/A52"
INK, TEAL, MUTED = "#152938", "#006A68", "#3D5969"
SOFT, GREEN, LINE = "#EAF0F3", "#DAEFEC", "#90B5B7"
SERIF, SANS, BOLD, CODE = "STIXGeneral", "DejaVuSans", "DejaVuSans-Bold", "DejaVuSansMono"
LEFT, RIGHT = 62, 550
WIDTH = RIGHT - LEFT
MID = (RIGHT + LEFT) / 2

mpl.rcParams["mathtext.fontset"] = "stix"
MATH = MathTextParser("path")
FONTS = Path(mpl.get_data_path()) / "fonts/ttf"


@lru_cache(maxsize=None)
def register(name):
    pdfmetrics.registerFont(TTFont(name, str(FONTS / (name + ".ttf"))))
    return name


@lru_cache(maxsize=None)
def formula(s, size):
    return MATH.parse(s, dpi=72, prop=FontProperties(size=size))


def width(s, font, size):
    return pdfmetrics.stringWidth(s, register(font), size)


def text(s, x, y, size=11.8, font=SERIF, col=INK, align="left", url=None):
    length = width(s, font, size)
    start = x if align == "left" else x - (length if align == "right" else length/2)
    if start < LEFT - 1 or start + length > RIGHT + 1:
        raise ValueError(f"Line outside margins at {start:.1f}, {y:.1f}: {s}")
    c.setFont(font, size)
    c.setFillColor(HexColor(col))
    c.drawString(start, y, s)
    if url:
        c.linkURL(url, (start, y-2, start+length, y+size), relative=0)
    return length


def math(s, x, y, size=13, col=INK, center=True):
    layout = formula(s, size)
    start = x - (layout.width/2 if center else 0)
    if start < LEFT - 1 or start + layout.width > RIGHT + 1:
        raise ValueError(f"Equation outside margins: {s}")
    c.setFillColor(HexColor(col))
    for glyph in layout.glyphs:
        face, pt, code = glyph[:3]
        dx, dy = glyph[-2:]
        name = register(Path(face.fname).stem)
        c.setFont(name, pt)
        c.drawString(start + dx, y + dy, chr(code))
    for dx, dy, w, h in layout.rects:
        c.rect(start+dx, y+dy, w, h, fill=1, stroke=0)
    return layout.width


def para(s, y, pt=11.75, leading=15.5, after=8):
    """Lay out a paragraph with inline formulae as indivisible units."""
    words = re.findall(r"(?:\$[^$]+\$|[^\s$])+", s)
    gap = width(" ", SERIF, pt)
    x = LEFT
    for word in words:
        parts = [p for p in re.split(r"(\$[^$]+\$)", word) if p]
        length = sum(formula(p, pt).width if p[0] == "$" else width(p, SERIF, pt) for p in parts)
        if x + length > RIGHT + .01:
            y -= leading
            x = LEFT
        for p in parts:
            if p.startswith("$"):
                x += math(p, x, y-.25, pt, center=False)
            else:
                x += text(p, x, y, pt)
        x += gap
    return y - leading - after


def line(y, x1=LEFT, x2=RIGHT, color=LINE, wt=.6):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(wt)
    c.line(x1, y, x2, y)


def heading(label, y):
    text(label, LEFT, y, 12.4, BOLD, TEAL)
    return y - 20


def display(s, y, pt=13.25, extra=0):
    math(s, MID, y-3, pt)
    return y - 26 - extra


def page(no, title, label):
    text("A52    /    QUANTUM ALGORITHMS", LEFT, 750, 8.3, SANS, TEAL, url=ENTRY)
    text("Lean implementation    /    " + label, RIGHT, 750, 8.3, SANS, MUTED, "right")
    line(740)
    text(title, LEFT, 708, 18.2, BOLD)
    line(54)
    text("Learning a Hamiltonian with two long query times", LEFT, 37, 8.2, SANS, MUTED, url=ORIGINAL)
    text(f"Proof addendum     /     {no} of 3", RIGHT, 37, 8.2, SANS, MUTED, "right")
    c.bookmarkPage(f"page{no}")
    c.addOutlineEntry(title, f"page{no}", level=0)


def refs(y, rows):
    top = 136 if len(rows) == 3 else 122
    if y < top-6:
        raise ValueError(f"Text too low on page {c.getPageNumber()}: {y}")
    line(top)
    text("LEAN DECLARATIONS", LEFT, top-16, 8.1, BOLD, TEAL)
    for index, (decl, meaning) in enumerate(rows):
        yy = top - 33 - 14*index
        text(decl, LEFT, yy, 8.6, CODE)
        text(meaning, RIGHT, yy, 8.35, SANS, MUTED, "right")
        if width(decl, CODE, 8.6) + width(meaning, SANS, 8.35) > WIDTH-12:
            raise ValueError(f"Reference overlap: {decl}")
    print(f"Page {c.getPageNumber()} ends {y-top+8:.1f} pt above its references.")
    c.showPage()


def arms(y):
    """Two circuit lanes in chronological order."""
    text("One repetition in each arm", LEFT, y, 9.6, BOLD, TEAL)
    text("Time runs left to right", RIGHT, y, 8.5, SANS, MUTED, "right")
    for k, title in enumerate(("Baseline", "Extended")):
        yy = y - 24 - k*31
        text(title, LEFT, yy-2.8, 9, SANS)
        line(yy, LEFT+69, RIGHT-5, MUTED, 1)
        c.setFillColor(HexColor(MUTED))
        arrow = c.beginPath()
        arrow.moveTo(RIGHT, yy)
        arrow.lineTo(RIGHT-6, yy+3)
        arrow.lineTo(RIGHT-6, yy-3)
        arrow.close()
        c.drawPath(arrow, fill=1, stroke=0)
        blocks = [(182, 68, r"$C_T$", SOFT), (305, 124, r"$U_{T+h}$" if k else r"$U_T$", GREEN)]
        if k:
            blocks.append((429, 68, r"$C_h$", SOFT))
        for x, w, label, color in blocks:
            c.setFillColor(HexColor(color))
            c.rect(x-w/2, yy-12, w, 24, fill=1, stroke=0)
            math(label, x, yy-3.8, 12.2, TEAL if color == GREEN else INK)
    return y - 87

def circuit_page():
    page(1, "A finite circuit for the two-time learner", "Circuit and measurement")
    text("Addendum to Brett Kuprel’s 16 December 2026 paper", LEFT, 686, 9.1, SANS, MUTED, url=ORIGINAL)
    text("Review of issue #144", RIGHT, 686, 9.1, SANS, TEAL, "right", ISSUE)
    y = para(r"The Lean extension constructs the known gates, computes the feedback with integers and proves a uniform polynomial bound on both costs. It replaces the implementation on page 5 with a fixed phase alphabet and a rounded integer update. With probability at least $2/3$ every estimate is within $\varepsilon$ of its coefficient. The two forward durations and evolution bound are unchanged.", 661)
    y = heading("The claim and its inputs", y-3)
    y = para(r"Let $H=x_1\sigma_1+\cdots+x_m\sigma_m$ act on $n$ qubits. The Pauli strings are given, distinct and nonidentity, with $|x_a|\leq 1$. For a fixed cutoff $T_0>0$ and tolerance $0<\varepsilon\leq 1$, choose", y-2)
    y = display(r"$T=\lceil T_0\rceil+1,\quad K=64T(m+1)^2,\quad h=1/K,\quad 2^{-s}\leq\varepsilon,\quad 2^s\leq 2/\varepsilon.$", y, 12.8)
    y = para(r"The controller takes $n,m,T,s$ and the table of two-bit Pauli labels. At stage $j$ it uses $r=1+\lfloor 2^j/K\rfloor$ repetitions per arm. Replace each $x_a$ by its current estimate $y_a$ to form $G$. The known control is $C_t\approx\exp(itG)$. The two green boxes are the only unknown operations, $U_t=\exp(-itH)$.", y)
    y = arms(y-1)
    y = para(r"Prepare $n$ Bell pairs per arm with Hadamards and CNOTs. Repeat the indicated row on the system halves, leaving the references alone. The compiler returns the scratch qubit of each arm to zero. Each query is unconditional. Arbitrary unit phases on individual calls leave the sign law unchanged.", y)
    y = heading("From gates to a measured sign", y-3)
    y = para(r"Write $B$ and $A$ for the completed baseline and extended arms. A test qubit receives a Hadamard, controls the exchange of both outputs and references by $2n$ Fredkin gates, controls $\sigma_a$ on the first output, and receives $S$ then a final Hadamard. In scaled Choi coordinates the two amplitudes are", y)
    y = display(r"$\frac{1}{2}\left[B\otimes A \,\pm\, (i\sigma_a A)\otimes B\right].$", y, 13.6, 4)
    y = para(r"Lean derives both squared norms using normalized trace. They sum to one. Measuring zero gives the positive sign. The sign mean obtained this way supplies the probabilities of the actual bit branches.", y)
    refs(y, [("A52.implemented_fixed_minimum", "Full guarantee for a known list"),
             ("A52.Plan.both_outcomes", "Both outcome weights from the circuit"),
             ("A52.Plan.channel_invariance", "Independence of per-call global phases")])


def synthesis_page():
    page(2, "Synthesis using four fixed phases", "Known controls")
    y = para(r"The paper invokes a general gate synthesis result. The Lean proof gives an explicit alternative. In addition to standard fixed gates, the model permits the following four exact one-qubit gates, independent of the problem size and accuracy.", 678)
    y = display(r"$Z(\theta)=\mathrm{diag}(e^{-i\theta},e^{i\theta}),\qquad \theta\in\{1,-1,\sqrt{2},-\sqrt{2}\}\ \mathrm{radians}.$", y)
    y = heading("A small angle from integer arithmetic", y-3)
    y = para(r"For an integer $L\geq1$, start at $(a,b)=(1,0)$. While $a<L$, replace the pair by $(3a+4b,2a+3b)$. The checked loop runs $L$ passes, keeping the pair fixed after reaching the threshold. At termination", y)
    y = display(r"$L\leq a\leq7L,\qquad 0\leq b\leq a,\qquad a^2-2b^2=1.$", y)
    y = para(r"Thus $\delta=a-b\sqrt{2}=1/(a+b\sqrt{2})$ is positive and at most $1/L$, with $2a\delta=1+\delta^2$. For a rational target $0\leq z\leq2$, repeat a sequence $\lfloor2az\rfloor$ times. Each sequence contains $a$ copies of $Z(1)$ and $b$ copies of $Z(-\sqrt{2})$. The total angle differs from $z$ by at most $\delta+2\delta^2\leq3/L$. Only the counts are computed.", y)
    y = heading("From one word to an entire compensation", y-3)
    y = para(r"Represent an estimate by $y=(v-D)/D$, where $D=8\cdot2^s$ and $0\leq v\leq2D$. For $t=T$ or $h$, subtract the word for $tv/(Dq)$ from that for $t/q$ by reversing the phase signs. This approximates $-ty/q$ to $6/L$. A Hadamard, a controlled Pauli string and a second Hadamard separate the two Pauli eigenspaces on a scratch qubit. Apply the phases and undo the separation. This realizes a rotation and resets the scratch wire for any entangled input.", y)
    y = para(r"Choose the same budgets on every history. Here $B_*$ is the register named Plan.B in Lean. It is distinct from the baseline arm on page 1.", y)
    y = display(r"$R=2\cdot2^s,\quad B_*=96RK^2,\quad q=2B_*[T(m+1)]^2,\quad L=6B_*q(m+1).$", y, 13)
    y = para(r"Use $q$ copies of the ordered product over the $m$ labels. A first-order expansion and telescoping in operator norm bound the phase error and the product error by", y)
    y = display(r"$\left\|C_t-\exp\left(it\sum_a y_a\sigma_a\right)\right\|\ \leq\ qm\,\frac{6}{L}+\frac{2(tm)^2}{q}\ \leq\ \frac{2}{B_*}.$", y-2, 13.1, 6)
    y = para(r"The two arms together contain $3r$ such blocks. The relative unitary changes by at most $6r/B_*$. Each of the two normalized trace factors has modulus at most one and changes by at most this amount. The resulting change in the mean sign is at most $12r/B_*\leq1/(8K^2)$ since $r\leq R$.", y)
    refs(y, [("A52.ticks_error", "Integer approximation of one target angle"),
             ("A52.Plan.compile_correct", "Gate list, operator and scratch reset"),
             ("A52.Plan.circuit_accuracy", "Final sign error on every history")])


def controller_page():
    page(3, "Finite feedback and the cost bound", "Adaptive sampling")
    y = heading("What the controller computes", 674)
    y = para(r"Start with all counters $v=D$. At each of the $s$ stages, run fresh shots for each label while holding the old estimate fixed. Let $k$ count the positive signs among $N$ shots. Use natural subtraction, which saturates at zero, and floor division. With $r$ as on page 1, the update is", y)
    y = display(r"$N=3(m+1)(s+1)(8K^2)^2,\quad v'=\min\left\{2D,\left\lfloor\frac{\max(0,vNr+2kKD-NKD)}{Nr}\right\rfloor\right\}.$", y-6, 12.6, 8)
    y = para(r"This is the exact update by the empirical sign mean divided by $rh$, followed by clipping to $[-1,1]$ and rounding down on the grid. No sign expectation or unknown coefficient enters the arithmetic. The final counters and common denominator specify the output.", y)
    y = heading("Why the accuracy survives rounding", y-3)
    y = para(r"Suppose the previous maximum error is at most $\rho=2^{-j}$. The ideal bias is at most $rh\rho/8$. Allow $\eta=1/(8K^2)$ for each of synthesis and sampling. Because $r\rho\geq h$, the unrounded estimate then has error at most $3\rho/8$. Clipping cannot increase the error and $1/D\leq \rho/8$, so the new error is at most $\rho/2$.", y)
    y = para(r"Lean gives a nonnegative weight to each finite history of $smN$ measured bits, with total mass one. At each stage, conditional on the previous bits, Chebyshev’s inequality bounds each sampling failure by $1/(N\eta^2)$. Summing over all labels and stages costs at most $ms/(N\eta^2)\leq1/3$. The success mass is the sum over histories on which every final error is at most $\varepsilon$.", y)
    y = heading("Resources on every branch", y-3)
    y = para(r"The controller uses unary counters. The model charges stack operations, sequential scans, loops, reading signs and emitting commands. Addition and subtraction scan marks, multiplication repeats addition and division repeats subtraction. The receiver reads two delimited unary fields per command, at most $n+17$ bits. A single polynomial bounds the bit work and gate count, even on failing histories.", y)
    y = display(r"$\mathrm{bits}+\mathrm{gates}\ \leq\ c(n+m+T+2/\varepsilon+1)^d,\qquad \mathrm{time}\ \leq\ 12TmN/\varepsilon.$", y)
    y = para(r"Here $c,d$ are absolute constants. Per-site normalization bounds each $|x_a|$, and degree $\Delta$ gives $m\leq n\Delta$. The evolution bound is $O(T^5(m+1)^{10}(1+\log(1/\varepsilon))/\varepsilon)$. This leaves open a size-independent prefactor. The construction assumes exact gates, fine timing and fresh preparations. Its constants are too large for practical use.", y)
    refs(y, [("A52.Plan.history_success", "Finite probability and simultaneous accuracy"),
             ("A52.work_polynomial", "Uniform polynomial majorant"),
             ("A52.local_fixed_minimum", "Catalogue assumptions and full guarantee")])


if __name__ == "__main__":
    DEST.parent.mkdir(parents=True, exist_ok=True)
    c = Canvas(str(DEST), pagesize=(612, 792), invariant=True)
    c.setTitle("A finite circuit for the two-time learner | A52 proof addendum")
    c.setSubject("Lean formalization of synthesis, readout and classical costs for A52")
    c.setCreator("OpenAI Codex with ReportLab")
    circuit_page()
    synthesis_page()
    controller_page()
    c.save()
