#!/usr/bin/env python3
"""Generate arxiv.tex for catskillsresearch/anthony-2026."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
SRC_TEX = Path("/workspace/anthony-2026-src/Fourier_Determination_ArXiv_Anthony.tex")
SRC_LINES = SRC_TEX.read_text(encoding="utf-8").splitlines()
REPO_URL = "https://github.com/catskillsresearch/anthony-2026/blob/main"


def extract_src(start: int, end: int) -> str:
    """Extract 1-indexed inclusive lines from Anthony's TeX and normalize custom macros."""
    text = "\n".join(SRC_LINES[start - 1 : end])
    replacements = [
        (r"\\cube", r"\\{-1,1\\}^n"),
        (r"\\B", r"\\mathcal{B}_n"),
        (r"\\Cvec", r"\\mathbf{c}_d"),
        (r"\\spn", r"\\operatorname{span}"),
        (r"\\rk", r"\\operatorname{rank}"),
        (r"\\popQED", ""),
        (r"\\qedhere", ""),
    ]
    for a, b in replacements:
        text = re.sub(a + r"(?![A-Za-z])", b, text)
    text = re.sub(r"\\Needspace\{[^}]*\}", "", text)
    text = re.sub(r"\\eqref\{[^}]*\}", "(see source equation)", text)
    text = re.sub(r"\\ref\{[^}]*\}", "(see source section)", text)
    text = re.sub(r"\\cite(?:\[[^\]]*\])?\{[^}]*\}", "", text)
    text = re.sub(r"\\label\{[^}]*\}", "", text)
    text = re.sub(r"\\begin\{proof\}", r"\\textit{Proof sketch in source.}", text)
    text = re.sub(r"\\end\{proof\}", "", text)
    text = re.sub(r"\\begin\{(mainthm|theorem|proposition|lemma|corollary|question)\}", lambda m: f"\\textbf{{{m.group(1).title()}.}} ", text)
    text = re.sub(r"\\end\{(mainthm|theorem|proposition|lemma|corollary|question)\}", "", text)
    text = re.sub(r"\\paragraph\{([^}]*)\}", r"\\textbf{\1} ", text)
    text = re.sub(r"\\(?:sub)*section\*?\{([^}]*)\}", r"\\medskip\\noindent\\textbf{\1.}\\par ", text)
    return text.strip()


PREAMBLE = r"""\documentclass[11pt,a4paper]{article}

\usepackage[utf8]{inputenc}
\usepackage[T1]{fontenc}
\usepackage[margin=1in]{geometry}
\usepackage{amsmath}
\usepackage{amssymb}
\usepackage{amsthm}
\usepackage{mathtools}
\DeclareMathOperator{\td}{td}
\newcommand{\cube}{\{-1,1\}^n}
\newcommand{\B}{\mathcal{B}_n}
\newcommand{\Cvec}{\mathcal{C}_d}
\DeclareMathOperator{\supp}{supp}
\DeclareMathOperator{\rk}{rank}
\DeclareMathOperator{\spn}{span}
\usepackage{mathrsfs}
\usepackage{booktabs}
\usepackage{array}
\usepackage{tabularx}
\usepackage{authblk}
\usepackage{xcolor}
\usepackage{graphicx}
\usepackage{float}
\usepackage{listings}
\usepackage{xurl}
\usepackage[numbers]{natbib}
\usepackage[colorlinks=true,linkcolor=blue!40!black,citecolor=blue!40!black,urlcolor=blue!40!black]{hyperref}
\emergencystretch=2em

\let\origtextunderscore\_
\renewcommand{\_}{\origtextunderscore\allowbreak}

\usepackage{fancyhdr}
\pagestyle{fancy}
\fancyhf{}
\fancyfoot[R]{\thepage}
\renewcommand{\headrulewidth}{0pt}
\fancypagestyle{plain}{%
  \fancyhf{}%
  \fancyfoot[C]{\small\textcopyright\ Copyright 2026 Catskills Research Company}%
  \fancyfoot[R]{\thepage}%
  \renewcommand{\headrulewidth}{0pt}%
}

\usepackage[breakable,skins]{tcolorbox}
\definecolor{LeanGreen}{RGB}{20,120,80}
\newtcolorbox{sourcequote}[1]{%
  breakable,
  enhanced,
  colback=LeanGreen!5,
  colframe=LeanGreen!55!black,
  boxrule=0.45pt,
  arc=1.5pt,
  left=8pt, right=8pt, top=2pt, bottom=5pt,
  before skip=0.3\baselineskip,
  after skip=0.65\baselineskip,
  fontupper=\small,
  before upper={\setlength{\parindent}{1em}\setlength{\parskip}{0.35em}},
  title={#1},
  fonttitle=\sffamily\bfseries\scriptsize,
  colbacktitle=LeanGreen!14,
  coltitle=LeanGreen!80!black,
  toptitle=1.6pt,
  bottomtitle=1.6pt,
}

\definecolor{keywordcolor}{rgb}{0.7, 0.1, 0.1}
\definecolor{tacticcolor}{rgb}{0.0, 0.1, 0.6}
\definecolor{commentcolor}{rgb}{0.4, 0.4, 0.4}
\definecolor{symbolcolor}{rgb}{0.0, 0.1, 0.6}
\definecolor{sortcolor}{rgb}{0.1, 0.5, 0.1}

\lstdefinelanguage{lean}{
  mathescape=false,
  texcl=false,
  morekeywords=[1]{
    import, module, public, section, expose, prelude, protected, private, noncomputable,
    definition, meta, renaming, hiding, parameter, parameters, begin, constant, constants,
    lemma, variable, variables, theory, print, theorem, example, open, as, export, override,
    axiom, axioms, inductive, with, structure, record, universe, universes, alias, match,
    infix, infixl, infixr, notation, postfix, prefix, instance, eval, reduce, check, end,
    this, using, namespace, attribute, local, set_option, extends, include, omit, class,
    calc, have, show, suffices, by, in, at, let, forall, fun, exists, if, then, else,
    assume, obtain, from, unless, break, continue, mutual, do, def, partial, mut, where,
    macro, syntax, deriving, return, try, catch, for, abbrev, rintro, rcases, subst, set
  },
  morekeywords=[2]{Sort, Type, Prop},
  morekeywords=[3]{
    assumption, apply, intro, intros, generalize, clear, revert, done, exact, refine,
    repeat, cases, rewrite, rw, simp, simp_all, simp_rw, simp_only, contradiction,
    constructor, injection, induction, ring, linarith, nlinarith, omega, positivity,
    field_simp, norm_num, exact_mod_cast, push_cast, congr, ext, funext, unfold, dsimp,
    split_ifs, by_cases, by_contra, exfalso, classical, fin_cases, interval_cases,
    decide, abel, rfl, symm, trans, rwa, simpa, filter_upwards, change, conv_rhs, conv_lhs
  },
  literate=
    {ψ}{$\psi$}1
    {é}{\'e}1
    {Γ}{$\Gamma$}1
    {Ω}{$\Omega$}1
    {θ}{$\theta$}1
    {ᵃ}{$^a$}1
    {‹}{$\langle$}1
    {›}{$\rangle$}1
    {∂}{$\partial$}1
    {≀}{$\wr$}1
    {⨅}{$\bigcap$}1
    {𝓝}{$\mathcal{N}$}1
    {𝔽}{$\mathbb{F}$}1
    {ℒ}{$\mathcal{L}$}1
    {ρ}{$\rho$}1
    {ᵢ}{$_i$}1
    {⟪}{$\langle$}1
    {⟫}{$\rangle$}1
    {’}{'}1
    {α}{{\ensuremath{\alpha}}}1
    {β}{{\ensuremath{\beta}}}1
    {γ}{{\ensuremath{\gamma}}}1
    {δ}{{\ensuremath{\delta}}}1
    {ε}{{\ensuremath{\varepsilon}}}1
    {ι}{{\ensuremath{\iota}}}1
    {κ}{{\ensuremath{\kappa}}}1
    {λ}{{\ensuremath{\lambda}}}1
    {μ}{{\ensuremath{\mu}}}1
    {π}{{\ensuremath{\pi}}}1
    {σ}{{\ensuremath{\sigma}}}1
    {τ}{{\ensuremath{\tau}}}1
    {φ}{{\ensuremath{\varphi}}}1
    {χ}{{\ensuremath{\chi}}}1
    {Δ}{{\ensuremath{\Delta}}}1
    {Λ}{{\ensuremath{\Lambda}}}1
    {≤}{{\ensuremath{\leq}}}1
    {≥}{{\ensuremath{\geq}}}1
    {≠}{{\ensuremath{\neq}}}1
    {≡}{{\ensuremath{\equiv}}}1
    {≃}{{\ensuremath{\simeq}}}1
    {≪}{{\ensuremath{\ll}}}1
    {∑}{{\ensuremath{\sum}}}1
    {∏}{{\ensuremath{\prod}}}1
    {⊥}{{\ensuremath{\bot}}}1
    {⊤}{{\ensuremath{\top}}}1
    {⊓}{{\ensuremath{\sqcap}}}1
    {⊔}{{\ensuremath{\sqcup}}}1
    {∞}{{\ensuremath{\infty}}}1
    {±}{{\ensuremath{\pm}}}1
    {×}{{\ensuremath{\times}}}1
    {⊕}{{\ensuremath{\oplus}}}1
    {√}{{\ensuremath{\sqrt{}}}}1
    {⬝}{{\ensuremath{\cdot}}}1
    {•}{{\ensuremath{\bullet}}}1
    {·}{{\ensuremath{\cdot}}}1
    {∘}{{\ensuremath{\circ}}}1
    {∣}{{\ensuremath{\mid}}}1
    {⁻}{{\ensuremath{^{-}}}}1
    {¹}{{\ensuremath{^{1}}}}1
    {²}{{\ensuremath{^{2}}}}1
    {ˢ}{{\ensuremath{^{s}}}}1
    {ᵀ}{{\ensuremath{^{\mathsf{T}}}}}1
    {ᶜ}{{\ensuremath{^{\mathsf{c}}}}}1
    {ᶠ}{{\ensuremath{^{\mathsf{f}}}}}1
    {ᵥ}{{\ensuremath{_{\mathsf{v}}}}}1
    {ₗ}{{\ensuremath{_{\mathsf{l}}}}}1
    {ᗮ}{{\ensuremath{^{\perp}}}}1
    {̂}{{\ensuremath{\hat{}}}}1
    {▸}{{\ensuremath{\triangleright}}}1
    {∧}{{\ensuremath{\wedge}}}1
    {∨}{{\ensuremath{\vee}}}1
    {¬}{{\ensuremath{\neg}}}1
    {⊢}{{\ensuremath{\vdash}}}1
    {⟨}{{\ensuremath{\langle}}}1
    {⟩}{{\ensuremath{\rangle}}}1
    {⌈}{{\ensuremath{\lceil}}}1
    {⌉}{{\ensuremath{\rceil}}}1
    {⌊}{{\ensuremath{\lfloor}}}1
    {⌋}{{\ensuremath{\rfloor}}}1
    {↦}{{\ensuremath{\mapsto}}}1
    {←}{{\ensuremath{\leftarrow}}}1
    {→}{{\ensuremath{\rightarrow}}}1
    {↔}{{\ensuremath{\leftrightarrow}}}1
    {↑}{{\ensuremath{\uparrow}}}1
    {↓}{{\ensuremath{\downarrow}}}1
    {∩}{{\ensuremath{\cap}}}1
    {∪}{{\ensuremath{\cup}}}1
    {⊂}{{\ensuremath{\subset}}}1
    {⊆}{{\ensuremath{\subseteq}}}1
    {⊇}{{\ensuremath{\supseteq}}}1
    {⊃}{{\ensuremath{\supset}}}1
    {⊄}{{\ensuremath{\not\subseteq}}}1
    {≲}{{\ensuremath{\lesssim}}}1
    {³}{{\ensuremath{^3}}}1
    {∼}{{\ensuremath{\sim}}}1
    {∈}{{\ensuremath{\in}}}1
    {∉}{{\ensuremath{\notin}}}1
    {∅}{{\ensuremath{\emptyset}}}1
    {ℕ}{{\ensuremath{\mathbb{N}}}}1
    {ℤ}{{\ensuremath{\mathbb{Z}}}}1
    {ℝ}{{\ensuremath{\mathbb{R}}}}1
    {ℚ}{{\ensuremath{\mathbb{Q}}}}1
    {ℓ}{{\ensuremath{\ell}}}1
    {‖}{{\ensuremath{\|}}}1
    {₀}{{\ensuremath{_{0}}}}1
    {₁}{{\ensuremath{_{1}}}}1
    {₂}{{\ensuremath{_{2}}}}1
    {₃}{{\ensuremath{_{3}}}}1
    {η}{{\ensuremath{\eta}}}1
    {𝕜}{{\ensuremath{\mathbb{K}}}}1
    {⋃}{{\ensuremath{\bigcup}}}1
    {∀}{{\color{symbolcolor}\ensuremath{\forall}}}1
    {∃}{{\color{symbolcolor}\ensuremath{\exists}}}1
    {–}{{--}}1
    {ä}{{\"a}}1
    {∫}{{$\int$}}1
    {Φ}{{$\Phi$}}1
    {ℂ}{{$\mathbb{C}$}}1
    {⋂}{{$\bigcap$}}1
    {—}{{---}}1
    {…}{{\ensuremath{\ldots}}}1
    {ö}{{"o}}1
    {⇒}{{$\Rightarrow$}}1
    {↥}{{$\uparrow$}}1
    {≈}{{\ensuremath{\approx}}}1,
  morecomment=[s][\color{commentcolor}]{/-}{-/},
  morecomment=[l][\itshape\color{commentcolor}]{--},
  showstringspaces=false,
  keepspaces=true,
  morestring=[b]",
  tabsize=2,
  extendedchars=true,
  sensitive=true,
  breaklines=true,
  breakatwhitespace=false,
  basicstyle=\scriptsize\ttfamily,
  columns=fullflexible,
  keywordstyle=[1]{\ttfamily\color{keywordcolor}},
  keywordstyle=[2]{\ttfamily\color{sortcolor}},
  keywordstyle=[3]{\ttfamily\color{tacticcolor}},
  commentstyle={\ttfamily\scriptsize\color{commentcolor}},
  frame=single,
  rulecolor=\color{black!20},
  backgroundcolor=\color{black!2},
}

\title{Formalization of Fourier levels to determine a random Boolean function}
\author{Lars Warren Ericson\\Catskills Research Company\\\texttt{lars.ericson@catskillsresearch.com}\par\vspace{0.4em}{\normalsize\textbf{Palomar: TBD}}}
\date{January 1, 2027}

\begin{document}
\maketitle
"""

ABSTRACT = r"""\begin{abstract}
We present a complete Lean~4 / Mathlib formalization of Martin Anthony's ``How many Fourier levels determine a random Boolean function?''~\cite{Anthony2026}. Anthony shows that a uniformly random Boolean function on $n$ variables is determined by its Fourier coefficients of degree at most $n/2 - (1/2 + o(1))\sqrt{n \log n}$, but not fewer, with high probability. The required degree is doubly exponentially concentrated about its median. As a corollary, it falls about $\frac{1}{2}\sqrt{n \log n}$ below the threshold degree. We check the entire proof mechanically, including the results Anthony cites: the reverse Minkowski theorem of Regev and Stephens-Davidowitz~\cite{RegevStephensDavidowitz2017}, and Anthony's own theorem that almost every Boolean function has threshold degree near $n/2$~\cite{Anthony1995,AnthonyCentral2026}. The latter rests on Zaslavsky's region count for hyperplane arrangements~\cite{Zaslavsky1975}, the EXIT area theorem for Reed--Muller erasure codes, the Pfister--Sprumont--Z\'emor weight bounds, biased hypercontractivity, and the Bourgain--Kalai sharp-threshold theorem~\cite{BourgainKalai1997}. No errors were found in Anthony's paper.

Going beyond the paper, we study the approximation profile: how many functions remain indistinguishable from a random function at each Fourier level. We prove a sharp lower bound for every level up to $n/20$ and for every level $o(n)$. We show that the method cannot pass $n/5$, and that the bound fails just below $n/2$. Several natural intermediate statements turn out to be false as stated, and we give counterexamples.

Chongyun Zhao and Xiaoquan Xu~\cite{ZhaoXu2026} study a parallel question in domain theory: when a point of a metric space is the limit of finite approximations by formal balls with discrete radii. Fourier agreement defines an ultrametric on Boolean functions whose balls are exactly the classes sharing coefficients through a given degree. In this dictionary, Anthony's determination degree is the radius at which a function's ball isolates it, and the approximation profile is a covering number. Anthony's theorem and our bounds thus measure, for a random point, the finite approximation that Zhao and Xu describe qualitatively. Their theorems are taken as explicit hypotheses.
\end{abstract}

\tableofcontents
\listoffigures
\newpage
"""

INTRO = r"""\section{Introduction}

This report documents the Lean~4 (v4.37.1) and Mathlib~\cite{Mathlib4} formalization in \url{https://github.com/catskillsresearch/anthony-2026} of Martin Anthony~\cite{Anthony2026}, together with a domain-theoretic bridge to Chongyun Zhao and Xiaoquan Xu~\cite{ZhaoXu2026}. All twenty-five library modules under \texttt{Anthony2026/} (including the shared specification module \texttt{Anthony2026/Defs.lean}) compile with zero \texttt{sorry} and use only the three standard Lean axioms (\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}). Seventy-eight core declarations---thirteen from Anthony~\cite{Anthony2026}, ten from the Zhao--Xu bridge, approximation-profile, unconditional Reverse Minkowski, threshold-degree, torus Fourier, minor-arc, linear-regime, constant-fraction, biased-hypercontractivity, and unconditional Bourgain--Kalai theorems, together with eleven hypothesis-audit declarations (with superseded log-regime/$n/32$ entries and fourteen theorems assuming hypotheses refuted as stated retained in the library and omitted from comparison)---are packaged for Palomar verification in \texttt{Challenge.lean}, \texttt{Solution.lean}, \texttt{comparator.json}, and \texttt{formalization.yaml}.

\medskip\noindent\textbf{Author contact notice.} Neither Martin Anthony nor Chongyun Zhao or Xiaoquan Xu participated in, reviewed, or endorsed this formalization, and none of them was contacted.

\medskip\noindent\textbf{AI model card.} Only AI models actually used in this repository are listed: \textbf{Grok Bot}, operated under the direction and review of Lars Warren Ericson.

\subsection{Summary of contributions}

Beyond the straight formalization of~\cite{Anthony2026} (which establishes Theorem~1 on $D_B(f) = \frac{n}{2} - (\frac{1}{2} + o(1))\sqrt{n \ln n}$, Theorem~2 on doubly exponential concentration about the lower median $q_n$ with $q_{n+1} - q_n \in \{0,1\}$, and Theorem~A.1 on the semistability determinant inequality for integer Boolean polynomial lattices $L_{n,k}$), this work makes five explicit contributions:
\begin{enumerate}
\item \emph{Full unconditional formalization of Anthony's cited central threshold-degree theorem and two-sided Corollary~1.1}: we discharge the Regev--Stephens-Davidowitz reverse Minkowski theorem~\cite{RegevStephensDavidowitz2017} via a vendored Lean proof (\texttt{vendor/annals\_reverse\_minkowski/}, making Theorem~1 unconditional), prove Anthony~\cite{Anthony1995} Lemma~2 and Theorems~3--4 unconditionally, formalize Anthony's central threshold-degree preprint~\cite{AnthonyCentral2026}---Lemma~2 via vendored Zaslavsky's theorem (\texttt{vendor/formal\_papers\_zaslavsky/}) and Reed--Muller duality, the unconditional generalized Reed--Muller weight distribution via Kruskal--Katona and Chernoff, Russo--Margulis and the EXIT Area Theorem, and Lemma~3's $\mathrm{GL}(n,\mathbb{F}_2) \wr S_r$ reduction---and prove the group-free shell-decay leaf \texttt{LowDegreeShellDecayHypothesis} unconditionally for $c = 1/40$ (\texttt{lowDegreeShellDecay\_unconditional} in \texttt{Anthony2026/BourgainKalaiProof.lean}), thereby closing \texttt{WreathBourgainKalaiHypothesis}, \texttt{Lemma3BourgainKalaiHypothesis}, \texttt{ThresholdDegreeUpperHalfCeilHypothesis}, \texttt{ThresholdDegreeCentralHypothesis}, and two-sided Corollary~1.1 (\texttt{cor\_gap\_fully\_unconditional}) with zero remaining unproved hypotheses.
\item \emph{Unconditional $p$-biased hypercontractivity and Friedgut--Kalai/KKL sharp threshold}: we prove $p$-biased $(2,4)$ Bonami--Beckner hypercontractivity at $\rho = 1/2$ for all $u \in [1/4,3/4]$, the unconditional $p$-biased Friedgut--Kalai sharp-threshold theorem~\cite{FriedgutKalai1996} (\texttt{friedgut\_kalai\_biased}), and the unconditional linear-in-$n$ Reed--Muller EXIT derivative bound (\texttt{rmExitFunc\_deriv\_ge\_linear}), which supplies the $(2,4)$ hypercontractivity engine for the unconditional proof of \texttt{LowDegreeShellDecayHypothesis} and Anthony's Lemma~3 via random subset restriction, Friedgut heavy/light splitting, and KKLMS Lemma~3.5~\cite{KKLMS2020}.
\item \emph{Unconditional approximation-profile extensions and $n/5$ barrier}: we prove the subthreshold approximation-profile lower bound $\log_2 N_{d(n)}(f) \ge (1-\varepsilon)(A_{n,d(n)+1}-A_{n,d(n)})$ unconditionally with no external hypothesis whenever $d(n)+1 \le n/20$ eventually (\texttt{thm\_approximationProfile\_lower\_unconditional\_of\_twentieth}) and for every linear-regime sequence $d(n)/n \to 0$ (\texttt{thm\_approximationProfile\_lower\_unconditional\_of\_linear\_regime}), construct an explicit witness showing \texttt{nearMinorArc} is nonempty at $k = n/5$ (\texttt{nearMinorArc\_nonempty\_of\_fifth}), and formulate the audited leaf \texttt{ConstFracNearMinorArcHypothesis} for $n/20 < d(n)+1 < \ell_n$.
\item \emph{Hypothesis audits and counterexamples}: we refute the over-broad lattice-theta hypotheses H2b and H3b and show that the original profile class \texttt{IsSubthresholdProfileSeq} admits the near-threshold witness \texttt{nearThresholdSeq} on which the lower bound fails (rendering H0, H1b, H2c, H3c, and H4a refuted as stated), and we audit \texttt{BourgainKalaiBoundedVarianceHypothesis}~\cite{BourgainKalai1997} to prove non-vacuity (\texttt{a1Param\_bounds\_of\_transitive}: $\ln|\Lambda| \le a_1(\Gamma) \le |\Lambda|\ln 2$) and scope it to \texttt{WreathBourgainKalaiHypothesis}.
\item \emph{The Zhao--Xu formal-ball bridge}: we establish the finite-$n$ Chow ultrametric and formal-ball dictionary outright, connecting $D_B(f)$ to Chongyun Zhao and Xiaoquan Xu's theory of formal balls with discrete radii~\cite{ZhaoXu2026} under explicit \texttt{Prop} hypotheses.
\end{enumerate}

\subsection{Dependencies and explicit hypotheses}

Rather than declaring custom Lean \texttt{axiom} statements for deep external theorems cited as black boxes, we pass each external theorem as an explicit \texttt{Prop} hypothesis:

\begin{table}[H]
\centering
\small
\begin{tabularx}{\textwidth}{l l X}
\toprule
\textbf{Hypothesis} & \textbf{Source} & \textbf{Role in the formalization} \\
\midrule
\texttt{ReverseMinkowskiHypothesis} & Regev--Stephens-Davidowitz~\cite{RegevStephensDavidowitz2017} & Finite-subsum form of Theorem~1.2 used in Lemma~3.1, Theorem~1, and Corollary~1.1; \textbf{proved outright} via \texttt{vendor/annals\_reverse\_minkowski/} and \texttt{ReverseMinkowskiBridge.lean}. \\
\texttt{ThresholdDegreeCentralHypothesis} & Anthony~\cite{Anthony1995,AnthonyCentral2026} & Both halves are now \textbf{proved outright}: the lower tail in \texttt{ThresholdDegree.lean} following Anthony~\cite{Anthony1995}, and the upper tail in \texttt{ZaslavskyBridge.lean}--\texttt{BourgainKalaiProof.lean} following Anthony~\cite{AnthonyCentral2026}, yielding two-sided \texttt{cor\_gap\_fully\_unconditional} with zero remaining unproved hypotheses. \\
\texttt{ZhaoXuDcpoHypothesis} & Zhao--Xu~\cite{ZhaoXu2026} & Dcpo structure of $B_S(X)$ for complete $X$ and admissible discrete $S$. \\
\texttt{ZhaoXuQuasicontinuousHypothesis} & Zhao--Xu~\cite{ZhaoXu2026} & Quasicontinuity of $B_S(X)$ when admissible spheres are compact. \\
\texttt{ZhaoXuScottLocallyCompactHypothesis} & Zhao--Xu~\cite{ZhaoXu2026} & Local compactness of $B_S(X)$ with Mathlib's Scott topology \texttt{Topology.WithScott}. \\
\bottomrule
\end{tabularx}
\caption{Explicit \texttt{Prop} hypotheses for external literature results.}
\end{table}

\subsection{Judgment calls and modelling choices}

\begin{enumerate}
\item \emph{Boolean cube representation.} We represent $\{-1,1\}^n$ as \texttt{Cube n := Fin n -> Bool} and $\mathcal{B}_n$ as \texttt{BoolFun n := Cube n -> Bool}, with \texttt{true} $\mapsto +1$ and \texttt{false} $\mapsto -1$, giving exact \texttt{Fintype} cardinalities $2^n$ and $2^{2^n}$.
\item \emph{Finite-subsum Reverse Minkowski.} Because the rival sum in Equation~(3.1) ranges over the finite set $\mathcal{T}_d$ of nonzero change functions, stating \texttt{ReverseMinkowskiHypothesis} for arbitrary finite subsets $F \subseteq \Lambda \setminus \{0\}$ avoids infinite-series summability overhead while remaining strictly implied by Theorem~1.2 of~\cite{RegevStephensDavidowitz2017}.
\item \emph{Basis-independent lattice determinants.} In Appendix~A, every sublattice $P \le \mathbb{Z}^{Q_n}$ is free of finite rank over the PID $\mathbb{Z}$ via Mathlib's \texttt{Module.Free.chooseBasis}. We prove basis invariance of $\det P = \sqrt{\det G(b)}$ via unimodular change-of-basis matrices ($\det U = \pm 1$) and prove Lemma~A.2 via Mathlib's Hermitian spectral theorem (\texttt{Matrix.IsHermitian.spectral\_theorem}).
\end{enumerate}

\subsection{Motivation and domain-theoretic perspective}

The structural motivation for pairing Anthony's combinatorial analysis with domain theory is straightforward. For fixed $n$, the nonempty subsets of $\mathcal{B}_n$ ordered by reverse inclusion ($A \sqsubseteq B \iff A \supseteq B$) form an information domain whose maximal elements are the singletons $\{f\}$. Revealing successive Fourier levels of $f$ generates an ascending chain of approximations $[f]_0 \sqsubseteq [f]_1 \sqsubseteq \cdots \sqsubseteq [f]_n = \{f\}$, and the Fourier determination degree $D_B(f)$ is precisely the stage at which this chain reaches maximality; because $\mathcal{B}_n$ is finite, this poset is trivially algebraic. The generalized Chow theorem ($D_B(f) \le \mathrm{td}(f)$) and Corollary~1.1 (a typical gap of $\frac{1}{2}\sqrt{n\ln n}$) then exhibit a sharp quantitative separation between \emph{information determining a point} (reaching a singleton equivalence class) and \emph{a concrete witness existing} (a low-degree polynomial threshold representation). Equipping the maximal elements with the uniform distribution on $\mathcal{B}_n$ places the random-function statistics inside the setting of valuations on the maximal spectrum, as in the Jones--Plotkin probabilistic powerdomain~\cite{JonesPlotkin1989}. A natural mathematical question is how many next-level Chow classes a typical Chow class splits into as $n\to\infty$; Zhao and Xu's finite approximation numbers~\cite{ZhaoXu2026} give these counts a geometric meaning, and Section~\ref{sec:profile} records the resulting joint open question. Finally, we draw an honest boundary: the combinatorial core of Anthony's paper---Chow-vector counting, Hoeffding concentration, lattice determinants, and the reverse Minkowski bound---is analytic and arithmetic, with no domain-theoretic content of its own.

\subsection{Dependency blueprint}

Figure~\ref{fig:blueprint} displays the module import graph of the formalization, with nodes labelled by their mathematical section titles and directed arrows $A \to B$ indicating that module $A$ imports module $B$.

\begin{figure}[H]
\centering
\includegraphics[width=0.88\textwidth,height=0.72\textheight,keepaspectratio]{figures/Anthony2026-ImportGraph.png}
\caption{Import dependency blueprint of the Lean~4 formalization.}
\label{fig:blueprint}
\end{figure}
"""

SECTIONS = [
    (
        "Fourier analysis on the Boolean cube and the generalized Chow theorem",
        "Anthony2026/BooleanCube.lean",
        "Original source (Fourier\\_Determination\\_ArXiv\\_Anthony.tex, lines 163--255)",
        (163, 255),
        r"""\emph{(AI-generated mathematical English translation of the Lean code.)}
Let $Q_n = \{-1,1\}^n$ and let $\mathcal{B}_n$ denote the set of Boolean functions $f \colon Q_n \to \{-1,1\}$. For each subset $S \subseteq [n]$, the Walsh--Fourier character $\chi_S(x) = \prod_{i \in S} x_i$ satisfies $\chi_S(x)^2 = 1$, $\chi_S \chi_T = \chi_{S \triangle T}$, orthogonality $\sum_{x \in Q_n} \chi_S(x)\chi_T(x) = 2^n \delta_{S,T}$, and dual orthogonality $\sum_{S \subseteq [n]} \chi_S(x)\chi_S(y) = 2^n \delta_{x,y}$. Consequently every real-valued function $g \colon Q_n \to \mathbb{R}$ admits the unique Fourier expansion $g(x) = \sum_{S \subseteq [n]} \widehat{g}(S)\chi_S(x)$ with $\widehat{g}(S) = 2^{-n}\sum_{x} g(x)\chi_S(x)$ and satisfies Parseval's identity $\sum_x g(x)^2 = 2^n \sum_S \widehat{g}(S)^2$. For $f \in \mathcal{B}_n$, the integer Chow coefficient $c_S(f) = \sum_x f(x)\chi_S(x)$ defines the degree-$d$ equivalence class $[f]_d = \{g \in \mathcal{B}_n : c_S(g) = c_S(f) \text{ for all } |S| \le d\}$ and the determination degree $D_B(f) = \min\{d \le n : [f]_d = \{f\}\}$. If a polynomial $p$ of Fourier degree at most $d$ strictly sign-represents $f$ (i.e.\ $f(x)p(x) > 0$ for all $x$), then any $g \colon Q_n \to [-1,1]$ matching the Fourier coefficients of $f$ up to degree $d$ satisfies $\sum_x (f(x)-g(x))p(x) = 0$ with nonnegative summands and hence $g = f$; this yields the generalized Chow inequality $D_B(f) \le \mathrm{td}(f)$. For $n \ge 2$, the function taking the value $+1$ precisely at $(1,\dots,1)$ and $(-1,\dots,-1)$ has determination degree $2$.""",
    ),
    (
        "Concentration of the determination degree about its median",
        "Anthony2026/MedianConcentration.lean",
        "Original source (Fourier\\_Determination\\_ArXiv\\_Anthony.tex, lines 1420--1545)",
        (1420, 1545),
        r"""\emph{(AI-generated mathematical English translation of the Lean code.)}
Splitting the $(n+1)$-dimensional cube $Q_{n+1}$ along the last coordinate decomposes any $f \in \mathcal{B}_{n+1}$ into its two opposite-face restrictions $f_+, f_- \in \mathcal{B}_n$. If $f$ is determined at degree $d$, then both $f_+$ and $f_-$ are determined at degree $d$; conversely, if one of $f_+, f_-$ is determined at degree $d$ and the other at degree $d+1$, then $f$ is determined at degree $d+1$. Writing $F_n(d) = \Pr(D_B(f) \le d)$ under the uniform measure on $\mathcal{B}_n$, independence of the two face restrictions yields the recurrence $F_{n+1}(d) \le F_n(d)^2$ and $F_{n+1}(d+1) \ge 2 F_n(d) F_n(d+1) - F_n(d)^2$. By induction on $n$, the tail probabilities satisfy the squaring inequality $1 - F_n(d+1) \le (1 - F_n(d))^2$. For the lower median $q_n = \min\{d : F_n(d) \ge 1/2\}$, the recurrence implies $q_n \le q_{n+1} \le q_n + 1$, and iterating the squaring and face-restriction bounds gives the doubly exponential upper and lower tails $\Pr(D_B(f) > q_n + r) \le 2^{-2^r}$ and $\Pr(D_B(f) < q_n - r) \le 2^{-2^r}$ for every $r \ge 0$.""",
    ),
    (
        "Binomial identities and local Stirling asymptotics",
        "Anthony2026/BinomialAsymptotics.lean",
        "Original source (Fourier\\_Determination\\_ArXiv\\_Anthony.tex, lines 448--540)",
        (448, 540),
        r"""\emph{(AI-generated mathematical English translation of the Lean code.)}
For any $f \in \mathcal{B}_n$ and any $S \subseteq [n]$, expanding $\sum_x f(x)\prod_{i \in S}(1 + x_i)$ shows that the Chow coefficient $c_S(f)$ satisfies a congruence modulo $2^{|S|+1}$ determined solely by the coefficients $c_T(f)$ with $T \subsetneq S$. Writing $m_{n,d} = \sum_{j=0}^d \binom{n}{j}$ and $A_{n,d} = \sum_{j=0}^d (\frac{n}{2} - j)\binom{n}{j}$, Pascal's identity telescopes to $A_{n,d} = \frac{n}{2}\binom{n-1}{d}$ for $n \ge 1$, together with the symmetries $A_{n, n-1-d} = A_{n,d}$ and $m_{n, n-1-d} + m_{n,d} = 2^n$ for $d < n$. Combining Robbins's two-sided Stirling bounds with a third-order Taylor expansion of $\ln(1 \pm u)$ yields the uniform local asymptotic $\ln(A_{n,d}/2^n) = \frac{1}{2}\ln\frac{n}{8\pi} - \frac{2t^2}{n} + O((\ln n)^2/n)$ for $t = \frac{n-1}{2} - d$ in the window $|t| \le C\sqrt{n\ln n}$.""",
    ),
    (
        "Hoeffding tail bounds and weighted Chow-vector counting",
        "Anthony2026/ChowCounting.lean",
        "Original source (Fourier\\_Determination\\_ArXiv\\_Anthony.tex, lines 750--878)",
        (750, 878),
        r"""\emph{(AI-generated mathematical English translation of the Lean code.)}
For independent Rademacher random variables, the moment generating function satisfies $\mathbb{E}[e^{\lambda \sum_x a_x f(x)}] = \prod_x \cosh(\lambda a_x) \le \exp(\frac{1}{2}\lambda^2 \sum_x a_x^2)$, yielding Hoeffding's inequality $\Pr(\sum_x a_x f(x) > T) \le \exp(-T^2/(2\sum_x a_x^2))$. Expressing $\sum_{|S| \le d} |c_S(f)| = \max_{\sigma \in \{-1,1\}^{m}} \sum_{|S|\le d} \sigma_S c_S(f)$ and applying Parseval's identity with a union bound over all $2^{m_{n,d}}$ sign patterns bounds the tail probability $\Pr(\sum_{|S|\le d}|c_S(f)| > T) \le 2^{m_{n,d}} \exp(-T^2/(2 \cdot 2^n m_{n,d}))$. Ordering the subsets of size at most $d$ by nondecreasing cardinality and weighting each degree-$d$ Chow vector $\mathbf{c}$ by $\exp(-2^{-n/2}\sum_{|S|\le d}|c_S|)$, the congruence modulo $2^{|S|+1}$ bounds each conditional extension factor by $3 \cdot 2^{n/2 - |S|}$, giving a total weight at most $3^{m_{n,d}} 2^{A_{n,d}}$ and hence a finite-$n$ upper bound on the probability that $|[f]_d|$ is small.""",
    ),
    (
        "Rounding estimates, large equivalence classes, and the lower bound",
        "Anthony2026/AsymptoticBounds.lean",
        "Original source (Fourier\\_Determination\\_ArXiv\\_Anthony.tex, lines 657--734)",
        (657, 734),
        r"""\emph{(AI-generated mathematical English translation of the Lean code.)}
Setting $s_n = \frac{1}{2}\sqrt{n\ln(n/(8\pi))}$, $\ell_n = \lfloor n/2 - s_n \rfloor$, $u_n = \lceil n/2 - \frac{1}{2}\sqrt{n(\ln n - 2\ln\ln n - 4)} \rceil$, and $R_n = 2^n \sqrt{(\ln n)/n}$, both $(n/2 - \ell_n)/\sqrt{n\ln n}$ and $(n/2 - u_n)/\sqrt{n\ln n}$ converge to $1/2$. Evaluating the local Stirling asymptotic at $\ell_n - 1$ and $\ell_n + 1$ yields the rounding estimates $A_{n,\ell_n-1} \le 2^n - (1 - o(1))R_n$ and $A_{n,\ell_n+1} \ge 2^n + (1 - o(1))R_n$. Since $m_{n,\ell_n-1} \le A_{n,\ell_n-1}/(n/2 - (\ell_n-1)) = o(R_n)$, combining the Hoeffding tail bound and weighted Chow-vector count establishes Proposition~2.1: for every fixed $0 < \gamma < 1$, $\Pr(|[f]_r| \ge 2^{\gamma R_n} \text{ for all } r < \ell_n) \ge 1 - 2^{-(1-\gamma-o(1))R_n}$. In particular, $\Pr(D_B(f) \ge \ell_n) \to 1$.""",
    ),
    (
        "Gram determinants and the opposite-face determinant inequality",
        "Anthony2026/LatticeDeterminant.lean",
        "Original source (Fourier\\_Determination\\_ArXiv\\_Anthony.tex, lines 1913--2008)",
        (1913, 2008),
        r"""\emph{(AI-generated mathematical English translation of the Lean code.)}
Every subgroup $P \le \mathbb{Z}^{Q_n}$ is a free $\mathbb{Z}$-module of finite rank $h = \mathrm{rank}(P)$, and its Euclidean determinant $\det P = \sqrt{\det G(b)}$ (where $G(b)_{ij} = \langle b_i, b_j \rangle$) is positive and independent of the choice of $\mathbb{Z}$-basis $b$. For any real Hermitian matrix $A$ satisfying $0 \le A \le I$ on an $r$-dimensional space, spectral diagonalization gives $\det(A)\det(I-A) = \prod_i \lambda_i(1-\lambda_i) \le (1/4)^r$. Decomposing a lattice $P \le \mathbb{Z}^{Q_{n+1}}$ along the last coordinate into the projected face lattices $Q_+(P), Q_-(P)$ and the vanishing-opposite-face kernels $K_+(P), K_-(P)$ gives the exact-sequence rank identities $\mathrm{rank}(Q_+) + \mathrm{rank}(K_-) = \mathrm{rank}(Q_-) + \mathrm{rank}(K_+) = \mathrm{rank}(P)$ and common overlap rank $r = \mathrm{rank}(Q_+) - \mathrm{rank}(K_+)$. Applying the spectral bound to the Gram matrices of the face-restriction projections on the $r$-dimensional orthogonal complement $U = V \cap (V_+ + V_-)^\perp$ yields Lemma~A.2: $2^r \det(Q_+)\det(Q_-)\det(K_+)\det(K_-) \le (\det P)^2$.""",
    ),
    (
        "Subset weights and semistability of degree-bounded lattices",
        "Anthony2026/LatticeTheorem.lean",
        "Original source (Fourier\\_Determination\\_ArXiv\\_Anthony.tex, lines 2257--2482)",
        (2257, 2482),
        r"""\emph{(AI-generated mathematical English translation of the Lean code.)}
To each sublattice $P \le \mathbb{Z}^{Q_n}$ we assign recursive nonnegative subset weights $w_P(S)$ ($S \subseteq [n]$) by $w_P(\emptyset) = \mathrm{rank}(P)$ for $n = 0$ and $w_P(T) = \frac{1}{2}(w_{Q_+}(T) + w_{Q_-}(T))$, $w_P(T \cup \{n\}) = \frac{1}{2}(w_{K_+}(T) + w_{K_-}(T))$ for $n \ge 1$. Induction on $n$ shows $\sum_S w_P(S) = \mathrm{rank}(P)$ and shows that $F(P) = \sum_S (\frac{n}{2} - |S|)w_P(S)$ satisfies the exact recurrence $F(P) = \frac{r}{2} + \frac{1}{2}(F(Q_+) + F(Q_-) + F(K_+) + F(K_-))$, whence Lemma~A.2 implies $\log_2 \det P \ge F(P)$. Monotonicity $K_\pm \le Q_\pm$ implies $w_P(S) \le w_P(S \setminus \{i\})$, so the level-average weights $p_j = \binom{n}{j}^{-1}\sum_{|S|=j} w_P(S)$ are nonincreasing in $j$. For any positive-rank sublattice $P$ of the degree-bounded lattice $L_{n,k}$, $w_P(S) = 0$ whenever $|S| > k$; Chebyshev's comparison with the mean subset size $\mu$ over $\{|S| \le k\}$ yields Theorem~A.1: $(\log_2 \det P)/\mathrm{rank}(P) \ge A_{n,k}/m_{n,k}$. Finally, pointwise multiplication by the full parity character $\chi_{[n]}$ is a Euclidean isometry mapping the vanishing-Chow lattice $\Lambda_d$ into $L_{n, n-1-d}$, transferring Theorem~A.1 to $(\log_2 \det P)/\mathrm{rank}(P) \ge A_{n,d}/(2^n - m_{n,d})$ for every positive-rank $P \le \Lambda_d$.""",
    ),
    (
        "Rival counting, the reverse Minkowski upper bound, and Theorem 1",
        "Anthony2026/RivalCounting.lean",
        "Original source (Fourier\\_Determination\\_ArXiv\\_Anthony.tex, lines 1048--1362)",
        (1048, 1362),
        r"""\emph{(AI-generated mathematical English translation of the Lean code.)}
Double-counting ordered pairs $(f, g)$ with $g \in [f]_d \setminus \{f\}$ via the change function $\phi = (g - f)/2 \in \{-1,0,1\}^{Q_n}$ establishes Equation~(3.1): $\mathbb{E}[|[f]_d| - 1] = \sum_{\phi \in \mathcal{T}_d} 2^{-w(\phi)}$, where $\mathcal{T}_d$ is the finite set of nonzero change functions in $\Lambda_d$ and $w(\phi) = \|\phi\|_2^2$, together with the Markov bound $\Pr(D_B(f) > d) \le \mathbb{E}[|[f]_d| - 1]$. Scaling $\Lambda_d$ by $\Delta = 2^{A_{n,d}/(2^n - m_{n,d})}$ makes every positive-rank sublattice have determinant at least $1$ (by Theorem~A.1) and every nonzero vector have scaled norm at least $1$. Under \texttt{ReverseMinkowskiHypothesis}, whenever $A_{n,d}/2^n - \log_2 n \to \infty$ we have $\Delta^2 \ln 2 - \pi \tau^2 \to \infty$, giving Lemma~3.1: $\mathbb{E}[|[f]_d| - 1] \to 0$. At $d = u_n$, the local Stirling asymptotic and the numerical inequality $e^2 \ln 2 / \sqrt{8\pi} > 1$ verify $A_{n,u_n}/2^n - \log_2 n \to \infty$, yielding $\Pr(D_B(f) \le u_n) \to 1$, Equation~(3.2) ($\Pr(\ell_n \le D_B(f) \le u_n) \to 1$), Theorem~1 ($(n/2 - D_B(f))/\sqrt{n\ln n} \to 1/2$ in probability), and Corollary~1.1 (assuming \texttt{ThresholdDegreeCentralHypothesis}, $(\mathrm{td}(f) - D_B(f))/\sqrt{n\ln n} \to 1/2$ in probability).""",
    ),
]


def render_listing(relpath: str) -> str:
    content = (ROOT / relpath).read_text(encoding="utf-8")
    url = f"{REPO_URL}/{relpath}"
    return (
        f"\\paragraph{{Lean~4 source.}} "
        f"\\href{{{url}}}{{\\texttt{{{relpath}}}}}\n\n"
        f"\\begin{{lstlisting}}[language=lean]\n{content.rstrip()}\n\\end{{lstlisting}}\n"
    )


def build_tex() -> str:
    parts = [PREAMBLE, ABSTRACT, INTRO]
    for title, relpath, box_title, (s_line, e_line), eng in SECTIONS:
        quote = extract_src(s_line, e_line)
        parts.append(f"\\section{{{title}}}\n")
        parts.append(f"\\begin{{sourcequote}}{{{box_title}}}\n{quote}\n\\end{{sourcequote}}\n")
        parts.append(eng + "\n\n")
        parts.append(render_listing(relpath))

    # Main final section: A bridge to formal balls with discrete radii
    parts.append(r"""\section{A bridge to formal balls with discrete radii}\label{sec:bridge}

The connection between Martin Anthony's Fourier determination problem~\cite{Anthony2026} and Chongyun Zhao and Xiaoquan Xu's theory of formal balls with discrete radii~\cite{ZhaoXu2026} is an exact four-entry dictionary on the set $\mathcal{B}_n$ of $n$-variable Boolean functions:
\begin{itemize}
  \item \textbf{Fourier-agreement level $\leftrightarrow$ ultrametric:} defining the Chow agreement index $a(f,g) \in \{-1,0,\dots,n\}$ as the highest degree $d$ through which $f$ and $g$ share all Fourier coefficients, the function $\delta(f,g) = 2^{-a(f,g)}$ (with $\delta(f,f) = 0$) is an ultrametric on $\mathcal{B}_n$ taking values in the discrete radius set $S_n = \{0\} \cup \{2^{-d} : 0 \le d \le n\}$.
  \item \textbf{Closed balls $\leftrightarrow$ Chow classes:} for every $0 \le d \le n$, the closed metric ball $\overline{B}_\delta(f, 2^{-d})$---equivalently, the maximal-element shadow of the formal ball $(f, 2^{-d}) \in B_{S_n}(\mathcal{B}_n)$---is \emph{exactly} the degree-$d$ Chow equivalence class $[f]_d$.
  \item \textbf{Determination degree $\leftrightarrow$ isolation radius:} Anthony's Fourier determination degree $D_B(f)$ is precisely the smallest level $d$ (largest discrete radius $2^{-d}$) at which the formal ball $(f, 2^{-d})$ isolates $f$ as its unique maximal-element upper bound.
  \item \textbf{Approximation profile $\leftrightarrow$ covering number:} the number of distinct degree-$d$ Chow classes equals the number of distinct closed balls of radius $2^{-d}$ (a global covering number of $\mathcal{B}_n$), and the local approximation profile $N_d(f) = |\{[g]_{d+1} : g \in [f]_d\}|$ is the radius-$2^{-(d+1)}$ covering number of the closed ball $\overline{B}_\delta(f, 2^{-d})$.
\end{itemize}
At any fixed $n$, the metric space $(\mathcal{B}_n, \delta)$ is finite, so completeness and compactness of spheres hold automatically; the mathematical content of the bridge is this exact dictionary, which translates Anthony's asymptotic determination theorem and our approximation-profile bounds into quantitative measurements of finite formal-ball approximation as $n \to \infty$.

\begin{sourcequote}{Explicit Zhao--Xu hypotheses (arXiv:2612.40920v1)}
Chongyun Zhao and Xiaoquan Xu~\cite{ZhaoXu2026} study the formal-ball poset $B_S(X) = X \times S$ of a metric space $(X, d)$ with a discrete radius set $S \subseteq [0,\infty)$ containing $0$, ordered by $(x, r) \le (y, s) \iff d(x, y) \le r - s$, characterizing when $B_S(X)$ is a dcpo, when it is a quasicontinuous dcpo, and when its Scott topology is locally compact. In \texttt{Anthony2026/Bridge.lean}, Zhao and Xu's three main theorems are taken as explicit \texttt{Prop} hypotheses (\texttt{ZhaoXuDcpoHypothesis}, \texttt{ZhaoXuQuasicontinuousHypothesis}, and \texttt{ZhaoXuScottLocallyCompactHypothesis}); the finite-$n$ ultrametric dictionary and all side conditions for $(\mathcal{B}_n, \delta, S_n)$ are proved outright.
\end{sourcequote}

\emph{(AI-generated mathematical English translation of the Lean code.)}
For $f, g \in \mathcal{B}_n$, define the Chow agreement index $a(f, g) \in \{-1, 0, \dots, n\}$ as the largest $d \le n$ for which $g \in [f]_d$ (or $-1$ if $c_\emptyset(f) \ne c_\emptyset(g)$), and set $\delta(f, g) = 0$ if $f = g$ and $\delta(f, g) = 2^{-a(f,g)}$ otherwise. By Fourier inversion, $a(f, g) = n \iff f = g$, and $\delta$ satisfies the ultrametric inequality $\delta(f, h) \le \max(\delta(f, g), \delta(g, h))$. For every $0 \le d \le n$, the closed metric ball $\{g \in \mathcal{B}_n : \delta(f, g) \le 2^{-d}\}$ coincides with the Chow equivalence class $[f]_d$. Over any metric space $(X, d)$ and radius set $S \subseteq [0, \infty)$ containing $0$, the formal-ball order $(x, r) \le (y, s) \iff d(x, y) \le r - s$ is a partial order whose maximal elements are precisely the zero-radius balls $(x, 0)$, and the maximal-element shadow $\{y \in X : (x, r) \le (y, 0)\}$ is the closed ball $\overline{B}(x, r)$. Specializing to $X = \mathcal{B}_n$ with metric $\delta$ and discrete radii $S_n = \{0\} \cup \{2^{-d} : 0 \le d \le n\}$, the Fourier determination degree $D_B(f)$ equals the formal-ball isolation index $\min\{d \le n : \mathrm{maxShadow}(f, 2^{-d}) = \{f\}\}$, the number of distinct degree-$d$ Chow equivalence classes equals the number of distinct closed balls of radius $2^{-d}$ and is a lower bound on every radius-$2^{-d}$ covering, and Theorem~1 restates directly in formal-ball isolation-index language (\texttt{thm\_A\_formalBall}). Because $(\mathcal{B}_n, \delta)$ is finite, it is complete and every admissible sphere is compact, and $S_n$ is admissible; hence $B_{S_n}(\mathcal{B}_n)$ inherits dcpo, quasicontinuity, and locally compact Scott-topology structure (\texttt{Topology.WithScott}) under the explicit Zhao--Xu hypotheses (and we also give a direct unconditional finite-$n$ proof of the dcpo property).

\medskip\noindent\textbf{Honest remark on the finite-$n$ translation.} For any fixed finite $n$, $B_{S_n}(\mathcal{B}_n)$ is a finite poset, so its dcpo and quasicontinuity properties are qualitatively automatic; the nontrivial mathematical content at finite $n$ lies in the exact quantitative dictionary identifying Chow classes with formal-ball shadows, $D_B(f)$ with the isolation index, and Chow-vector counts with ultrametric covering numbers, which imports Anthony's asymptotic thresholds into the formal-ball model. The asymptotic question of how rapidly a random Chow class splits into smaller balls before becoming a singleton is the subject of the following subsection.

""")
    parts.append(r"""
\subsection{A joint open question}\label{sec:profile}

For finite $n$, $f\in\mathcal B_n$, and $d\geq 0$, let $N_d(f)$ be the number of distinct degree-$(d+1)$ Chow vectors among the functions $g\in [f]_d$. In Lean, this \emph{approximation profile} is \texttt{approximationProfile d f}, defined using the restricted Chow vector \texttt{chowVector}. It counts how the remaining possibilities for $f$ split when one further Fourier level is revealed.

By \texttt{approximationProfile\_covering}, $N_d(f)$ is exactly the minimum number of closed balls of radius $2^{-(d+1)}$ needed to cover the closed ball of radius $2^{-d}$ around $f$ in the Chow ultrametric. A minimum cover can be chosen with centers in the larger ball. Since ultrametric balls with a common radius are either equal or disjoint, the next-level Chow classes give this cover.

By \texttt{approximationProfile\_endpoint}, $[f]_d=\{f\}$ if and only if $d\geq D_B(f)$, and hence $N_d(f)=1$ for every $d\geq D_B(f)$. Conversely, if $N_k(f)=1$ for every $k\geq d$, then every function in $[f]_d$ agrees with $f$ at all subsequent Fourier levels, so $d\geq D_B(f)$ (\texttt{profile\_eventually\_one\_iff}). Thus the endpoint \texttt{profileEndpoint}, the least level from which the profile remains one, equals $D_B(f)$ (\texttt{profileEndpoint\_eq\_detDeg}). Under \texttt{ReverseMinkowskiHypothesis}, Anthony's Theorem~1~\cite{Anthony2026} therefore says that, for uniformly random $f$, the endpoint of the profile is $\frac n2-(\frac12+o(1))\sqrt{n\ln n}$ with probability tending to one (\texttt{thm\_A\_approximationProfile}).

The full profile before this endpoint remains to be understood. Let $f$ be uniformly random in $\mathcal B_n$. What are the asymptotics of $\log_2 N_d(f)$ as $d$ runs through $0\leq d\leq n$, does $\log_2 N_d(f)$ concentrate, and does a normalization such as
\[
 \frac{\log_2 N_d(f)}{\binom n{d+1}},\qquad d<n,
\]
converge to a quantity that could serve as a \emph{Fourier dimension}?

Both papers contribute essential ingredients to this question. Anthony~\cite{Anthony2026} supplies its endpoint through Theorem~1, together with tools for studying the intermediate levels: counting Chow vectors bounds how many ways a class can split when the $\binom n{d+1}$ coefficients of degree $d+1$ are revealed, the lattice determinant inequality controls the rival differences, and the concentration of the determination degree about its median suggests asking for analogous concentration of the profile itself. Zhao and Xu~\cite{ZhaoXu2026} supply the geometric interpretation: they identify finite approximation numbers of formal balls with covering numbers, and they recover the dimension of a Banach space from the growth of these approximation numbers. A limiting normalized profile would play an analogous role for random Boolean functions.

This question is recorded in \texttt{Anthony2026/Bridge.lean} as the named proposition \texttt{ApproximationProfileQuestion}. Its three parts use the uniform probability \texttt{uniformBoolProb}. For every sequence of levels $0\leq d(n)\leq n$, the first asks whether $\log_2 N_{d(n)}(f)$ approaches a deterministic sequence, and the second whether it concentrates about its expectation; both use an error measured relative to $\binom n{d+1}(n+1)$. The third asks, for levels satisfying $d(n)/n\to\alpha$ with $0\leq\alpha<1$, whether the displayed normalization converges in probability to a constant depending only on $\alpha$, or whether the further normalization by $n+1$ does so. The extra factor is natural because Anthony's counts allow on the order of $2^{n/2}$ typical values for each Fourier coefficient. This proposition is stated only as a definition; neither it nor its negation is proved or assumed here.

\medskip\noindent\textbf{Proved easy direction (deterministic upper bounds).}
In \texttt{Anthony2026/ApproximationProfile.lean}, we prove outright that for every $n$, $d$, and $f \in \mathcal{B}_n$,
\[
  N_d(f) \;\le\; \min\bigl((2^n + 1)^{\binom{n}{d+1}},\, |[f]_d|\bigr)
\]
(\texttt{approximationProfile\_le\_min}, combining \texttt{approximationProfile\_le\_card\_chowClass} and \texttt{approximationProfile\_le\_range}). The range bound uses that each unnormalized level-$(d+1)$ Chow coefficient $c_S(g)$ lies in $[-2^n, 2^n]$ and satisfies the parity constraint $2 \mid (c_S(g) + 2^n)$. Using Anthony's congruence~(2.1) (\texttt{chow\_congruence}), we further prove for $d + 1 \le n$ the congruence refinement
\[
  N_d(f) \;\le\; \bigl(2^{n - d - 1} + 1\bigr)^{\binom{n}{d+1}}
\]
(\texttt{approximationProfile\_le\_congruence}), since fixing the degree-$\le d$ Chow vector fixes every level-$(d+1)$ coefficient modulo $2^{d+2}$.

\medskip\noindent\textbf{Conditional hard direction and recursive hypothesis tree.}
For the lower bound, we define the conditional collision probability inside $[f]_d$,
\[
  \mathrm{condCollisionProb}_d(f) \;=\; \frac{\sum_{g \in [f]_d} |[g]_{d+1}|}{|[f]_d|^2},
\]
and prove unconditionally the exact harmonic identity $N_d(f) = \sum_{g \in [f]_d} |[g]_{d+1}|^{-1}$ (\texttt{approximationProfile\_eq\_sum\_inv\_card}) and the Cauchy--Schwarz lower bound $N_d(f) \ge \mathrm{condCollisionProb}_d(f)^{-1}$ (\texttt{approximationProfile\_ge\_inv\_condCollisionProb}). Calling a sequence $d(n)$ a \emph{subthreshold profile sequence} (\texttt{IsSubthresholdProfileSeq}, proved to include every $d(n) = o(n)$ by \texttt{isSubthresholdProfileSeq\_of\_tendsto\_zero}) when $2(d(n)+1) < n$, $n/2 - (d(n)+1) \to \infty$, and $m_{n,d(n)} / (A_{n,d(n)+1} - A_{n,d(n)}) \to 0$, we apply recursive refinement to decompose the lower bound into a verified hypothesis tree (Table~\ref{tab:hyptree}):

\begin{table}[H]
\centering
\footnotesize
\setlength{\tabcolsep}{4pt}
\begin{tabularx}{\textwidth}{>{\raggedright\arraybackslash}p{1.2cm} >{\raggedright\arraybackslash}p{2.3cm} >{\raggedright\arraybackslash}X}
\toprule
\textbf{Node} & \textbf{Status} & \textbf{Lean declaration and role in the reduction} \\
\midrule
Target & \textbf{Proved outright} for $d(n)+1 \le n/32$ (including all $d(n)/n \to 0$) & \texttt{thm\_approximationProfile\_lower}: w.h.p.\ $\log_2 N_d(f) \ge (1-\varepsilon)(A_{n,d+1} - A_{n,d})$; implies \texttt{thm\_normalizedProfile\_lower} and \texttt{thm\_normalizedProfile\_lower\_half} ($\ge (1-\varepsilon)\frac{n}{2}$ for $d = o(n)$). \\
H0 & Refuted as stated & \texttt{ConditionalAntiConcentrationHypothesis}: w.h.p.\ $\mathrm{condCollisionProb}_d(f) \le 2^{-(1-\varepsilon)(A_{n,d+1} - A_{n,d})}$, proved via \texttt{conditionalAntiConcentration\_of\_expectedRivals}. \\
H1a & \textbf{Proved outright} & \texttt{typicalClass\_lower\_bound}: w.h.p.\ $|[f]_d| \ge 2^{2^n - A_{n,d} - \eta(A_{n,d+1} - A_{n,d})}$, proved directly from \texttt{prob\_small\_chowClass\_le} in Section~4. \\
Markov & \textbf{Proved outright} & \texttt{prob\_condNextClassAvg\_gt\_le}: exact Law of Total Expectation (\texttt{avg\_condNextClassAvg\_eq}) plus Markov bound on $\mathrm{condNextClassAvg}_d(f)$. \\
H1b & Refuted as stated & \texttt{SubthresholdExpectedRivalsHypothesis}: $1 + \mathbb{E}[|[f]_{d+1}| - 1] \le 2^{2^n - A_{n,d+1} + \delta(A_{n,d+1} - A_{n,d})}$, proved via \texttt{subthresholdExpectedRivals\_of\_latticeTheta}. \\
H2a & \textbf{Proved outright} & \texttt{vanishChow\_semistable}: semistability of $\Lambda_{d+1}$ at scale $\Delta = 2^{A_{n,d+1}/(2^n - m_{n,d+1})}$, proved from Appendix~A (\texttt{thm\_lattice\_vanishChow}). \\
H2b & Refuted as stated (general-lattice form stronger than needed) & \texttt{SubthresholdLatticeThetaHypothesis}: subthreshold lattice-theta bound $1 + \sum_{\phi \in F} 2^{-\|\phi\|_2^2} \le 2^{2^n - A + \delta s}$, proved via \texttt{subthresholdLatticeTheta\_of\_reverseMinkowski\_and\_tail}. \\
H3a & \textbf{Proved (vendored RSD)} & \texttt{reverseMinkowskiHypothesis}: proved outright from vendored \texttt{Submission.theorem\_1\_2} (\cite{RegevStephensDavidowitz2024}) in \texttt{ReverseMinkowskiBridge.lean}; discharges H3a unconditionally (\texttt{rmShortVectors\_sum\_le}, \texttt{thm\_A\_unconditional}). \\
Gap & \textbf{Proved outright} & \texttt{tendsto\_rmDecayParam\_atTop\_subthreshold} \& \texttt{tendsto\_rmWeightCutoff\_div\_two\_pow\_zero}: for $d(n) = o(n)$, $\alpha_n = \pi\tau_n^2/\Delta_n^2 \to \infty$ and the controlled weight cutoff $R_n / 2^n \to 0$, leaving typical weights $w(\phi) \approx 2^{n-1}$ outside H3a. \\
H3b & Refuted as stated (general-lattice form stronger than needed) & \texttt{SubthresholdLargeWeightTailHypothesis}: controls only the large-weight tail \texttt{rmLargeWeightTail} above $R_n$; alone yields H2b (\texttt{subthresholdLatticeTheta\_of\_tail}) and the end-to-end bound (\texttt{thm\_approximationProfile\_lower\_of\_tail}). \\
H2c & Refuted as stated & \texttt{ChowCollisionHypothesis}: equivalent probabilistic node (\texttt{subthresholdExpectedRivals\_iff\_chowCollision}), proved from H3c + Major arc via \texttt{chowCollision\_of\_minorArc}. \\
Major arc & \textbf{Proved outright} & \texttt{collisionProb\_eq\_torus\_integral}, \texttt{gaussian\_integral\_eq\_exact}, \& \texttt{majorArc\_integral\_le} in \texttt{TorusFourier.lean}: exact congruence-reduced torus Fourier inversion and unconditional major-arc bound $\int_{\mathcal{M}_{n,k}} \Phi_{n,k}(\eta)\,d\eta \le \pi^{-m_{n,k}/2} 2^{-A_{n,k}} \le 2^{-A_{n,k}}$. \\
H3c & Refuted as stated (the far minor arc and the regime $d(n)+1 \le n/32$ are proved outright) & \texttt{MinorArcIntegralHypothesis}: split into \texttt{farMinorArc} (proved outright for all $n,k$ via \texttt{farMinorArc\_integral\_le}) and \texttt{nearMinorArc} (proved empty for $d(n) = o(n/\log n)$ via \texttt{abs\_eta\_le\_of\_torusEnergy} and \texttt{nearMinorArc\_eq\_empty\_of\_small}, giving unconditional \texttt{thm\_approximationProfile\_lower\_unconditional\_of\_log\_regime} and \texttt{thm\_approximationProfile\_lower\_const\_unconditional}). \\
H4a & Refuted as stated & \texttt{NearIntegerMinorArcHypothesis}: strictly smaller leaf bounding only $\int_{\mathrm{nearMinorArc}_{n,d+1}} \Phi_{n,d+1}(\eta)\,d\eta \le 2^{-A_{n,d+1} + \delta \Delta A}$; implies H3c and the full subthreshold bound via \texttt{minorArc\_of\_nearMinorArc} and \texttt{thm\_approximationProfile\_lower\_of\_nearMinorArc}. \\
\bottomrule
\end{tabularx}
\caption{Mechanically verified hypothesis tree for the approximation-profile lower bound.}
\label{tab:hyptree}
\end{table}

\medskip\noindent\textbf{Why Reverse Minkowski alone does not close H2b below threshold.}
Can H2b be derived directly from \texttt{ReverseMinkowskiHypothesis} (H3a) so that the entire paper rests on a single outside assumption? Running Section~3's argument below threshold reveals a genuine, quantifiable obstruction that we formalize in \texttt{Anthony2026/ApproximationProfile.lean}. In Lemma~3.1, the Reverse Minkowski bound controls $\sum_{\phi \in F} \exp(-\alpha_n \|\phi\|_2^2) \le \frac{1}{2}$ with Gaussian decay rate $\alpha_n = \pi \tau_n^2 / \Delta_n^2$, where $\tau_n = 10(\ln \mathrm{rank}(\Lambda_n) + 2)$ and $\Delta_n = 2^{A_n / (2^n - m_n)}$. Above Anthony's threshold ($A_{n,d}/2^n - \log_2 n \to \infty$), $\Delta_n \gg \tau_n$, so $\alpha_n < \ln 2$: the Reverse Minkowski weight dominates $2^{-\|\phi\|_2^2}$ pointwise, the complementary tail \texttt{rmLargeWeightTail} is empty (\texttt{rmLargeWeightTail\_eq\_empty\_of\_superthreshold}), and H3a alone drives $\mathbb{E}[|[f]_d| - 1] \to 0$. Below threshold ($d(n)/n \to 0$), the situation reverses completely: $A_{n,d+1}/2^n \to 0$ forces $\Delta_n \to 1$ while $\tau_n = \Theta(n)$, so $\alpha_n \to \infty$ (\texttt{tendsto\_rmDecayParam\_atTop\_subthreshold}). Partitioning $F_n = F_n^{\mathrm{short}} \sqcup F_n^{\mathrm{tail}}$ at the budget $(\alpha_n - \ln 2)\|\phi\|_2^2 \le (2^n - A_n)\ln 2$, H3a still unconditionally bounds the short-vector sum by $\frac{1}{2} 2^{2^n - A_n}$ (\texttt{rmShortVectors\_sum\_le\_of\_reverseMinkowski}), but the maximum controlled weight $R_n = (2^n - A_{n,d+1})\ln 2 / (\alpha_n - \ln 2) = O(2^n/n^2)$ satisfies $R_n / 2^n \to 0$ (\texttt{tendsto\_rmWeightCutoff\_div\_two\_pow\_zero}). Typical pairs of random Boolean functions differ on $w(\phi) \approx 2^{n-1} \gg R_n$ inputs, so the dominant contribution to the subthreshold rival sum lives strictly in \texttt{rmLargeWeightTail}, where $\exp(-\alpha_n w(\phi))$ is super-exponentially smaller than $2^{-w(\phi)}$. Full-lattice Poisson summation cannot bridge this gap either: dropping the hypercube restriction $\phi \in \{-1,0,1\}^{2^n}$ to $\phi \in \Lambda_{d+1}$ inflates the sum even on $\mathbb{Z}^{2^n}$ from $2^{2^n}$ to $\theta_3(1/2)^{2^n} \approx 2^{1.0901 \cdot 2^n}$, losing an exponential factor $2^{0.0901 \cdot 2^n} \gg 2^{\delta \Delta A_n}$. Closing H3b (or equivalently H2c) therefore genuinely requires a hypercube-specific multivariate local CLT or Fourier-inversion estimate on $[-1/2,1/2]^{m_{n,d+1}}$.

\medskip\noindent\textbf{Honest remark on the $n/2$ scale.}
When $d(n) = o(n)$, the increment $(A_{n,d+1} - A_{n,d}) / \binom{n}{d+1} = \frac{n}{2} - (d+1)$ is asymptotically $\frac{n}{2}$. This $\frac{n}{2}$ limit reflects the Gaussian $\sqrt{N} = 2^{n/2}$ fluctuation scale of individual Fourier coefficients of a random Boolean function rather than an intrinsic metric dimension in the sense of Zhao and Xu's Banach-space dimension recovery. Moreover, because $N_d(f)$ counts \emph{all} functions in $[f]_d$ rather than only typical ones, the deterministic upper bound $\log_2 N_d(f) / \binom{n}{d+1} \le n - d$ can strictly exceed $\frac{n}{2}$: for example, at $d = 0$, linear threshold functions have pairwise distinct degree-$1$ Chow vectors and already number $2^{(1-o(1))n^2}$, so $\log_2 N_0(f)/n$ reaches $(1-o(1))n$ rather than $n/2$.

""")
    parts.append(render_listing("Anthony2026/Bridge.lean"))

    parts.append(r"""\section{Upper bounds, conditional lower bounds, and hypothesis tree for the approximation profile}\label{sec:approxprofile}

\emph{(AI-generated mathematical English translation of the Lean code.)}
This module formalizes the deterministic upper bounds for $N_d(f)$ (the class-size cap, the range-and-parity bound $(2^n + 1)^{\binom{n}{d+1}}$, and the congruence refinement $(2^{n-d-1} + 1)^{\binom{n}{d+1}}$ from Anthony's Equation~(2.1)), the exact harmonic identity $N_d(f) = \sum_{g \in [f]_d} |[g]_{d+1}|^{-1}$, the Cauchy--Schwarz lower bound $N_d(f) \ge \mathrm{condCollisionProb}_d(f)^{-1}$, the exact Law of Total Expectation and Markov bound for the conditional next-level class size, the unconditional typical-class lower bound (Node~H1a, from \texttt{prob\_small\_chowClass\_le}), the semistability of $\Lambda_{d+1}$ (Node~H2a, from \texttt{thm\_lattice\_vanishChow}), the recursive reduction from the target lower bounds through \texttt{SubthresholdExpectedRivalsHypothesis} (Node~H1b) and \texttt{SubthresholdLatticeThetaHypothesis} (Node~H2b) down to \texttt{ReverseMinkowskiHypothesis} (Node~H3a) plus the isolated large-weight tail leaf \texttt{SubthresholdLargeWeightTailHypothesis} (Node~H3b) (alongside the equivalent probabilistic leaf \texttt{ChowCollisionHypothesis}, Node~H2c), and formal proofs of the exact quantitative breakdown of Reverse Minkowski below threshold (\texttt{tendsto\_rmDecayParam\_atTop\_subthreshold} and \texttt{tendsto\_rmWeightCutoff\_div\_two\_pow\_zero}).

""")
    parts.append(render_listing("Anthony2026/ApproximationProfile.lean"))

    parts.append(r"""\section{Discharging the reverse Minkowski hypothesis via vendored Theorem 1.2}\label{sec:rmbridge}

\emph{(AI-generated mathematical English translation of the Lean code.)}
To eliminate \texttt{ReverseMinkowskiHypothesis} as an unproved assumption, the repository vendors a complete frozen copy of \texttt{annals\_reverse\_minkowski} (301 Lean files, 78,971 lines, Apache-2.0, all transitively imported by \texttt{Submission.lean}) as a Lake local path dependency under \texttt{vendor/annals\_reverse\_minkowski/}. In accordance with our vendored-code policy, we do not reprint unmodified vendored files here; instead we record the exact upstream provenance chain and port changes:
\begin{itemize}
  \item Direct vendored snapshot: \texttt{benblackthorn/formalizations} at commit \texttt{733d2233260fddcca0141156f6588b416f7ec5cb}, path \texttt{hadamard-counting/vendor/annals\_reverse\_minkowski} (ported to Lean/Mathlib v4.36.0 by Benedek Blackthorn).
  \item Upstream proof: \texttt{SkidanovAlex/leaneval-deepseek} at commit \texttt{896822d055dbaee35de1ca04cf46c2bf203000c9} (\texttt{annals\_reverse\_minkowski}).
  \item Theorem statement: Katerina Hristova in \texttt{ImperialCollegeLondon/AnnalsChallenge} at commit \texttt{e32eb1411db0d700ca874dd695aea92f78699db8} (\texttt{2024-199-1-ReverseMinkowski.lean}), formalizing Theorem~1.2 of Regev and Stephens-Davidowitz~\cite{RegevStephensDavidowitz2024}.
  \item Definitions (\texttt{ChallengeDeps.lean}): \texttt{leanprover/lean-eval} at commit \texttt{dd42cf4ae36899031a9c40768adac775734d11ed}.
  \item Port to Lean/Mathlib v4.37.1: 270 Lean files are verbatim unmodified; 31 Lean files and \texttt{lakefile.toml} received minimal API updates (\texttt{Real/Complex.exp\_natCast\_mul}, \texttt{AddCircle.fourier}, \texttt{ContinuousLinearMap.smulRightL} 5-type signature, \texttt{SchwartzMap.memLp} nonzero-exponent argument, \texttt{parallelepiped} explicit scalar ring, \texttt{Mathlib.Analysis.Convex.Gauge} import, and renamed deprecation lemmas), with \texttt{-DwarningAsError=true} preserved. A complete file-by-file table appears in \texttt{vendor/annals\_reverse\_minkowski/PROVENANCE.md}, alongside the retained upstream \texttt{LICENSE} and \texttt{NOTICE}.
\end{itemize}

In \texttt{Anthony2026/ReverseMinkowskiBridge.lean}, we embed any rank-$r$ integer lattice $\Lambda \le \mathbb{Z}^{Q_n}$ semistable at scale $\Delta > 0$ via $v \mapsto \Delta^{-1} v$ into $\mathbb{R}^{Q_n}$, map its $r$-dimensional real span isometrically onto \texttt{EuclideanSpace $\mathbb{R}$ (Fin $r$)}, verify discreteness, full-rank lattice structure (\texttt{IsZLattice}), and the sublattice determinant bound $\mathrm{determinant}(\mathcal{L}') = \mathrm{latticeDet}(P)/\Delta^{\mathrm{rank}(P)} \ge 1$, and apply \texttt{Submission.theorem\_1\_2} (whose constants $t = 10(\ln r + 2)$ and $\rho_{1/t}(\mathcal{L}) \le 3/2$ match \texttt{ReverseMinkowskiHypothesis} verbatim after subtracting the zero vector). This proves \texttt{reverseMinkowskiHypothesis} outright with only standard axioms, yielding unconditional versions of Lemma~3.1, Eq.~(3.2), Theorem~1 (\texttt{thm\_A\_unconditional}), Corollary~1.1 (assuming only threshold-degree centrality), the formal-ball and profile-endpoint restatements of Theorem~1, and the approximation-profile lower bound from the single remaining open leaf H3b (\texttt{thm\_approximationProfile\_lower\_of\_tail}).

""")
    parts.append(render_listing("Anthony2026/ReverseMinkowskiBridge.lean"))

    parts.append(r"""\section{Threshold-degree lower tail and upper-tail reduction}\label{sec:threshdeg}

\emph{(AI-generated mathematical English translation of the Lean code.)}
Before formalizing the threshold-degree bounds, we searched GitHub, Mathlib, and proof-assistant repositories for existing Lean formalizations of Cover's function-counting theorem, polynomial threshold function counting, or random Boolean threshold-degree concentration (Anthony~\cite{Anthony1995,AnthonyCentral2026}). Two related Lean repositories were located---\texttt{SamuelSchlesinger/complexitylib-v1} (Gotsman--Linial average sensitivity of polynomial threshold functions) and \texttt{Polarnova/FABL} (parity has threshold degree $n$)---neither of which formalizes Cover--Schl\"afli dichotomy counting or random threshold-degree concentration; accordingly, no third-party code was vendored for this stage.

In \texttt{Anthony2026/ThresholdDegree.lean}, we follow the polynomial-separator counting path of Martin Anthony~\cite{Anthony1995}:
\begin{itemize}
  \item \textbf{Cover's function-counting theorem (Lemma~2 of~\cite{Anthony1995}):} \texttt{card\_signPatterns\_le\_coverBound} proves by induction on the point count $N \ge 1$ and ambient dimension $m$ (via deletion--contraction onto the $(m-1)$-dimensional hyperplane $u^\perp$) that any $N$ vectors in $\mathbb{R}^m$ admit at most $C(N, m) = 2 \sum_{i=0}^{m-1} \binom{N-1}{i}$ homogeneous linear dichotomies.
  \item \textbf{Polynomial-separator count bound (Theorem~3 of~\cite{Anthony1995}):} \texttt{card\_threshDeg\_le\_coverBound} applies Lemma~2 to the $2^n$ Fourier character vectors in $\mathbb{R}^{m_{n,d}}$ to obtain $|\{f : \mathrm{td}(f) \le d\}| \le C(2^n, m_{n,d})$.
  \item \textbf{Odd-$n$ half bound and lower-tail concentration (Theorem~4 of~\cite{Anthony1995}):} \texttt{prob\_threshDeg\_le\_half\_odd} shows $\Pr(\mathrm{td}(f) \le \lfloor n/2 \rfloor) \le 1/2$ for odd $n$. Combining the Hoeffding bound \texttt{sum\_choose\_le\_hoeffding} (reusing \texttt{half\_exp\_add\_exp\_neg\_le} from \texttt{ChowCounting.lean}) with binomial symmetry and $2^n \le (n+1)\binom{n}{\lfloor n/2 \rfloor}$ yields the quantitative bound \texttt{prob\_threshDeg\_lt\_half\_le}: $\Pr(\mathrm{td}(f) < \lfloor n/2 \rfloor) \le \exp(-2^{n-1}/(n+1)^2) \to 0$ (\texttt{tendsto\_prob\_threshDeg\_ge\_half\_floor}).
  \item \textbf{Unconditional one-sided Corollary~1.1:} \texttt{tendsto\_prob\_threshDeg\_lower\_tail} discharges the lower-tail half of \texttt{ThresholdDegreeCentralHypothesis} outright. Combining it with \texttt{thm\_A\_unconditional} yields \texttt{cor\_gap\_lower\_unconditional} with zero external hypotheses: for every $\varepsilon > 0$, $\Pr((\mathrm{td}(f) - D_B(f))/\sqrt{n \ln n} > 1/2 - \varepsilon) \to 1$.
  \item \textbf{Upper-tail reduction:} The remaining upper tail of \texttt{ThresholdDegreeCentralHypothesis} is isolated as \texttt{ThresholdDegreeUpperTailHypothesis} (implied via \texttt{upperTail\_of\_upperHalfCeil} by Anthony's sharp upper bound $\Pr(\mathrm{td}(f) \le \lceil n/2 \rceil) \to 1$ in~\cite{AnthonyCentral2026}, recorded as \texttt{ThresholdDegreeUpperHalfCeilHypothesis}). We prove \texttt{thresholdDegreeCentral\_of\_upperTail}, \texttt{cor\_gap\_of\_upperTail}, and \texttt{cor\_gap\_of\_upperHalfCeil} while keeping all earlier versions unchanged.
\end{itemize}

""")
    parts.append(render_listing("Anthony2026/ThresholdDegree.lean"))

    parts.append(r"""\section{Torus Fourier inversion and major-arc reduction for subthreshold Chow collisions}\label{sec:torusfourier}

\emph{(AI-generated mathematical English translation of the Lean code.)}
To attack the open probabilistic leaf \texttt{ChowCollisionHypothesis} (Node~H2c, equivalent to \texttt{SubthresholdExpectedRivalsHypothesis}~H1b) directly without Reverse Minkowski, \texttt{Anthony2026/TorusFourier.lean} develops exact Fourier inversion on the congruence-reduced torus $[-1/2, 1/2]^{m_{n,k}}$:
\begin{itemize}
  \item \textbf{Congruence-reduced indicator coordinates:} For any pair $(f, g) \in \mathcal{B}_n^2$, the integer coordinates $v_S(f,g) = \sum_{x : S \subseteq \mathrm{pos}(x)} (f(x) - g(x))/2 \in \mathbb{Z}$ (\texttt{reducedDiff}) satisfy $2^{|S|+1} v_S(f,g) = \sum_{T \subseteq S} (c_T(f) - c_T(g))$ (\texttt{two\_pow\_mul\_reducedDiff}), so by uni-triangular inversion $C_k(f) = C_k(g)$ holds if and only if $v_S(f,g) = 0$ for all $|S| \le k$ (\texttt{sameChowUpTo\_iff\_reducedDiff\_eq\_zero}).
  \item \textbf{Exact torus Fourier inversion (\texttt{collisionProb\_eq\_torus\_integral}):} Writing $\psi_\eta(x) = \sum_{S \subseteq \mathrm{pos}(x), |S| \le k} \eta_S$ and $\Phi_{n,k}(\eta) = \prod_{x \in Q_n} \cos^2(\pi \psi_\eta(x))$, integrating over $[-1/2, 1/2]^{m_{n,k}}$ via 1D orthogonality and Fubini yields the exact identity $\Pr_{f,g}(C_k(f) = C_k(g)) = \int_{[-1/2,1/2]^{m_{n,k}}} \Phi_{n,k}(\eta)\,d\eta$.
  \item \textbf{Exact Parseval--Gaussian integral (\texttt{gaussian\_integral\_eq\_exact}):} Expanding $\psi_\eta(x)$ in the Walsh--Fourier basis yields an upper-triangular linear map $L$ with block-triangular determinant $\det(L) = \prod_{|S| \le k} 2^{-|S|}$ (\texttt{det\_fourierTriangularMatrix}). By Parseval (\texttt{sum\_torusPhase\_sq\_eq}), change of variables, and the 1D Gaussian integral, $\int_{\mathbb{R}^{m_{n,k}}} \exp(-\pi^2 \sum_x \psi_\eta(x)^2)\,d\eta = \pi^{-m_{n,k}/2} \cdot 2^{-A_{n,k}}$ exactly.
  \item \textbf{Unconditional major-arc bound (\texttt{majorArc\_integral\_le}):} On the major arc $\mathcal{M}_{n,k} = \{\eta \in [-1/2,1/2]^{m_{n,k}} : \forall x,\, |\psi_\eta(x)| \le 1/2\}$, the pointwise inequality $\cos^2(\pi y) \le \exp(-\pi^2 y^2)$ (\texttt{cos\_sq\_pi\_le\_exp}) gives $\int_{\mathcal{M}_{n,k}} \Phi_{n,k}(\eta)\,d\eta \le 2^{-A_{n,k}}$ with zero asymptotic loss.
  \item \textbf{Reduction to the minor-arc leaf H3c:} Splitting the torus into major and minor arcs (\texttt{collisionProb\_eq\_majorArc\_add\_minorArc}) reduces \texttt{ChowCollisionHypothesis} (H2c) and the full hard direction of the approximation profile to the strictly smaller open leaf \texttt{MinorArcIntegralHypothesis} (Node~H3c) via \texttt{chowCollision\_of\_minorArc} and \texttt{thm\_approximationProfile\_lower\_of\_minorArc}.
\end{itemize}

""")
    parts.append(render_listing("Anthony2026/TorusFourier.lean"))
    parts.append(r"""
\section{Minor-Arc Analysis and Unconditional $o(n / \log n)$ Approximation-Profile Lower Bounds}

To attack the minor-arc leaf \texttt{MinorArcIntegralHypothesis} (Node~H3c), \texttt{Anthony2026/MinorArc.lean} splits the minor arc $\mathfrak{m}_{n,k}$ by the total squared distance to the integers $E(\eta) := \sum_{x \in \{0,1\}^n} \operatorname{dist}(\psi_\eta(x), \mathbb{Z})^2$ and applies discrete-derivative anti-concentration over $\mathbb{R}/\mathbb{Z}$:
\begin{enumerate}
  \item \textbf{Unconditional far minor-arc bound (for all $n, k$):} Using the periodized bound $\cos^2(\pi y) \le \exp(-\pi^2 \operatorname{dist}(y,\mathbb{Z})^2)$ (\texttt{cos\_sq\_pi\_le\_exp\_distZ}) and $\operatorname{vol}([-1/2, 1/2]^{m_{n,k}}) = 1$, \texttt{farMinorArc\_integral\_le} proves outright that the far minor arc $\{ \eta \in \mathfrak{m}_{n,k} : E(\eta) \ge (\log 2 / \pi^2) A_{n,k} \}$ contributes at most $2^{-A_{n,k}}$ to the torus integral.
  \item \textbf{Discrete-derivative anti-concentration over $\mathbb{R}/\mathbb{Z}$:} For each subset $S$ with $|S| \le k$, the alternating subcube sum $\Delta_S \psi_\eta(x) = \sum_{T \subseteq S} (-1)^{|S|-|T|} \psi_\eta(x \cup T)$ isolates $\eta_S + \sum_{U \supset S,\, U \setminus S \subseteq \operatorname{pos}(x)} \eta_U$ (\texttt{discreteDeriv\_eq\_sum\_superset}). Partitioning $\{0,1\}^n$ into $2^{n-|S|}$ disjoint subcubes and applying Cauchy--Schwarz and pigeonhole gives a base point $x$ with $\operatorname{dist}(\Delta_S \psi_\eta(x), \mathbb{Z}) \le 2^{|S|-n/2}\sqrt{E(\eta)}$. Strong downward induction on $k - |S|$ proves \texttt{abs\_eta\_le\_of\_torusEnergy}, bounding $|\eta_S| \le (3n+3)^{k-|S|} 2^{k-n/2} \sqrt{E(\eta)}$ for every $\eta \in [-1/2, 1/2]^{m_{n,k}}$.
  \item \textbf{Vanishing of the near minor arc and unconditional $o(n/\log n)$ lower bounds:} Whenever $m_{n,k} (3n+3)^k 2^{k-n/2} \sqrt{\max((\log 2/\pi^2) A_{n,k}, 0)} \le 1/2$, every point with $E(\eta) < (\log 2/\pi^2) A_{n,k}$ satisfies $|\psi_\eta(x)| \le 1/2$ on the entire cube and therefore lies in the major arc (\texttt{nearMinorArc\_eq\_empty\_of\_small}). For every sequence $d(n)$ with $((d(n)+1)\log(n+2))/n \to 0$ (including every fixed level $d \in \mathbb{N}$), this proves \textbf{100\% unconditionally} (zero external hypotheses) the collision bound \texttt{collisionProb\_le\_two\_mul\_rpow\_of\_log\_regime} ($\Pr(C_{d+1}(f) = C_{d+1}(g)) \le 2 \cdot 2^{-A_{n,d+1}}$) and the approximation-profile lower bounds \texttt{thm\_approximationProfile\_lower\_unconditional\_of\_log\_regime}, \texttt{thm\_approximationProfile\_lower\_const\_unconditional}, and \texttt{thm\_normalizedProfile\_lower\_half\_unconditional}.
  \item \textbf{Reduction of the remaining narrow gap $n/\log n \lesssim d(n) = o(n)$ to Node~H4a:} For larger subthreshold degrees, \texttt{minorArc\_of\_nearMinorArc} and \texttt{thm\_approximationProfile\_lower\_of\_nearMinorArc} reduce H3c to the strictly smaller open leaf \texttt{NearIntegerMinorArcHypothesis} (Node~H4a), which concerns only the near-integer minor arc $\mathrm{nearMinorArc}_{n,d+1}$.
\end{enumerate}
""")
    parts.append(render_listing("Anthony2026/MinorArc.lean"))

    parts.append(r"""
\section{Hypothesis Audit and Tightened Profile Classes}

\textbf{Logarithmic-regime corollary.} As a corollary of the stronger linear-regime and $n/20$ bounds below, for every sequence $d$ with $(d(n)+1)\log(n+2)/n \to 0$ and every $\varepsilon > 0$, with probability tending to $1$,
\[
  \log_2 N_{d(n)}(f) \;\ge\; (1-\varepsilon)\bigl(A_{n,d(n)+1} - A_{n,d(n)}\bigr)
\]
(\texttt{thm\_approximationProfile\_lower\_unconditional\_of\_log\_regime}). The proof uses no external hypothesis and is independent of reverse Minkowski. It includes every fixed level (\texttt{thm\_approximationProfile\_lower\_const\_unconditional}) and the normalized bound $\log_2 N_{d(n)}(f)/\binom{n}{d(n)+1} \ge (1-\varepsilon)\,n/2$ (\texttt{thm\_normalizedProfile\_lower\_half\_unconditional}).

\textbf{Lattice hypotheses.} \texttt{SubthresholdLatticeThetaHypothesis} (H2b) and \texttt{SubthresholdLargeWeightTailHypothesis} (H3b) quantify over arbitrary lattices $\Lambda_n$, scales $A_n$, $s_n$, $m_n$ and sets $F_n$, with no restriction $A_n \le 2^n$. Taking $\Lambda_n = \bot$, $A_n = 2\cdot 2^n$, $m_n = 0$, $s_n = 1$, $F_n = \emptyset$ and $\delta = 1$ satisfies every clause, since every sublattice of $\bot$ has rank $0$ and the semistability clause is vacuous, while the left side equals $1$ and the right side tends to $0$. Thus both are refuted as stated (\texttt{not\_subthresholdLatticeThetaHypothesis}, \texttt{not\_subthresholdLargeWeightTailHypothesis}): the general-lattice form is stronger than needed. Theorems assuming them are vacuously true; they remain in the library as the record.

\textbf{Profile class.} \texttt{IsSubthresholdProfileSeq} requires eventually $2(d(n)+1) < n$, $n/2 - (d(n)+1) \to \infty$, and $m_{n,d(n)}/(A_{n,d(n)+1} - A_{n,d(n)}) \to 0$. The near-threshold sequence $d(n) = \lfloor n/2 - \sqrt{n}\,\log\log n\rfloor - 1$ (\texttt{nearThresholdSeq}) satisfies all three: the ratio is at most $1/(\log\log n)^2$ by a geometric comparison of consecutive binomial coefficients (\texttt{isSubthresholdProfileSeq\_nearThresholdSeq}). It eventually exceeds $u_n$, so $[f]_{d(n)}$ is a singleton and $N_{d(n)}(f) = 1$ with probability tending to $1$, while $\Delta A \ge 4$. Hence the lower bound fails with probability tending to $1$ (\texttt{tendsto\_prob\_profile\_lower\_nearThresholdSeq\_zero}). Consequently H0, H1b, H2c, H3c and H4a are refuted as stated (\texttt{not\_conditionalAntiConcentrationHypothesis}, \texttt{not\_subthresholdExpectedRivalsHypothesis}, \texttt{not\_chowCollisionHypothesis}, \texttt{not\_minorArcIntegralHypothesis}, \texttt{not\_nearIntegerMinorArcHypothesis}). The reviewer's example $\lfloor n/2 - \tfrac14\sqrt{n\ln n}\rfloor - 1$ is of the same near-threshold kind, since $m_{n,d}/\Delta A \lesssim n/\mathrm{gap}^2 \lesssim 1/\log n$ there.

\textbf{Tightened classes.} \texttt{IsLogSubthresholdProfileSeq} is $(d(n)+1)\log(n+2)/n \to 0$, exactly the unconditionally proved regime. \texttt{IsLinearSubthresholdProfileSeq} is \texttt{IsSubthresholdProfileSeq} together with $d(n)/n \to 0$; it contains the logarithmic class (\texttt{isLinearSubthresholdProfileSeq\_of\_log}) and excludes \texttt{nearThresholdSeq} (\texttt{not\_isLinearSubthresholdProfileSeq\_nearThresholdSeq}). In the next section (\texttt{Anthony2026/LinearRegime.lean}), the entire \texttt{IsLinearSubthresholdProfileSeq} band ($n/\log n \lesssim d(n) = o(n)$) is proved unconditionally, and the proof extends to constant-fraction linear levels $d(n)+1 \le n/32$. What remains open is the constant-fraction band $n/32 < d(n)+1 < \ell_n$ below Anthony's threshold.
""")
    parts.append(render_listing("Anthony2026/HypothesisAudit.lean"))

    parts.append(r"""
\section{Unconditional Lower Bounds in the Linear-Subthreshold and Constant-Fraction Regimes}

\texttt{Anthony2026/LinearRegime.lean} closes the entire linear-subthreshold band \texttt{IsLinearSubthresholdProfileSeq} ($d(n)/n \to 0$) and extends unconditionally into the constant-fraction regime $d(n)+1 \le n/32$, with zero external hypotheses and independently of reverse Minkowski.

\textbf{Clean-ball interpolation and Walsh--M\"obius Parseval.}
Earlier, \texttt{MinorArc.lean} bounded $|\eta_S|$ by backward induction on $|S|$ using the triangle inequality, incurring a factor $(3n+3)^k$ that limited emptiness of \texttt{nearMinorArc} to $d(n) = o(n/\log n)$.
To remove the $n^k$ loss, \texttt{nearMinorArc\_eq\_empty\_of\_energy\_bound} assumes only
\[
  16 \cdot 4^k \cdot m_{n,k}^3 \cdot \max\!\bigl((\ln 2 / \pi^2) A_{n,k},\, 0\bigr) \;<\; 2^n.
\]
Given $\eta \in \mathrm{nearMinorArc}_{n,k}$ with energy $E = \sum_{x} \mathrm{dist}_{\mathbb{Z}}(\psi_\eta(x))^2$, set $\delta = 1/(4 \cdot 2^k m_{n,k})$ and $\mathrm{Bad} = \{x \in Q_n : \mathrm{dist}_{\mathbb{Z}}(\psi_\eta(x)) \ge \delta\}$.
Markov's inequality gives $|\mathrm{Bad}| \le 16 \cdot 4^k m_{n,k}^2 E$, and double-counting pairs $(x_0, y)$ with $y \in B(x_0, k) \cap \mathrm{Bad}$ yields a clean Hamming ball $B(x_0, k)$ disjoint from $\mathrm{Bad}$.
Boolean M\"obius inversion in the shifted variable $y = x \oplus x_0$ defines an integer polynomial $m'$ of degree $\le k$ agreeing with $m(x) = \mathrm{round}(\psi_\eta(x))$ on $B(x_0, k)$.
The difference $q = \psi_\eta - m'$ has degree $\le k$ in $y$ (via the polymorphic XOR-shift identity \texttt{polyEval\_xorCube} over $\mathbb{R}$ and $\mathbb{Z}$) and agrees with $\psi_\eta - m$ on $B(x_0, k)$, so its shifted M\"obius coefficients satisfy $|b_S| \le 2^k \delta = 1/(4 m_{n,k})$, giving $|q(x)| \le 1/4$ for \emph{every} $x \in Q_n$.
Hence $\mathrm{dist}_{\mathbb{Z}}(\psi_\eta(x)) = |q(x)|$ everywhere and $\sum_x q(x)^2 = E$.
If $m' = 0$, then $|\psi_\eta(x)| \le 1/4 \le 1/2$ everywhere, contradicting $\eta \notin \mathrm{majorArc}_{n,k}$.
If $m' \neq 0$, shifting back to $x$ produces integer coefficients $c'_S \in \mathbb{Z}$ with some $|c'_{S_0}| \ge 1$, so $d_S = \eta_S - c'_S$ satisfies $|d_{S_0}| \ge 1/2$.
Exact M\"obius inversion of \texttt{fourierTriangularMap} (\texttt{mobius\_inv\_fourierTriangularMap}) and Parseval (\texttt{sum\_torusPhase\_sq\_eq}) then give $1/4 \le d_{S_0}^2 \le 4^k m_{n,k} 2^{-n} E$ (\texttt{sq\_le\_four\_pow\_mul\_m\_nd\_mul\_sum\_sq}), contradicting $16 \cdot 4^k m_{n,k}^3 E < 2^n$.

\textbf{Constant-fraction and linear-regime consequences.}
The elementary binomial bound $m_{n,k} \le (e n / k)^k$ (\texttt{m\_nd\_le\_exp\_ratio\_pow}) shows that the energy condition holds eventually whenever $d(n)+1 \le n/32$, yielding:
\begin{enumerate}
  \item \texttt{collisionProb\_le\_two\_mul\_rpow\_of\_linear\_frac}: unconditionally $\Pr(C_{d(n)+1}(f) = C_{d(n)+1}(g)) \le 2 \cdot 2^{-A_{n,d(n)+1}}$ for all sequences with $d(n)+1 \le n/32$ eventually.
  \item \texttt{thm\_approximationProfile\_lower\_unconditional\_of\_linear\_frac}: w.h.p.\ $\log_2 N_{d(n)}(f) \ge (1-\varepsilon)(A_{n,d(n)+1} - A_{n,d(n)})$ for every sequence with $d(n)+1 \le n/32$ eventually.
  \item \texttt{thm\_approximationProfile\_lower\_unconditional\_of\_linear\_regime} and \texttt{thm\_normalizedProfile\_lower\_half\_unconditional\_of\_linear\_regime}: the same lower bound and its normalized form $\log_2 N_{d(n)}(f)/\binom{n}{d(n)+1} \ge (1-\varepsilon)\,n/2$ for every \texttt{IsLinearSubthresholdProfileSeq}.
\end{enumerate}

\textbf{Remaining open regime.}
Only constant-fraction levels $n/32 < d(n)+1 < \ell_n$ below Anthony's threshold remain open.
For $k/n \ge 0.18$, the degree-$(k+1)$ indicator $m(x) = \mathbf{1}_{x_1 = \cdots = x_{k+1} = 1}$ has degree-$\le k$ projection in \texttt{torusCube} with energy $2^{n-2k-2} < A_{n,k}$, so \texttt{nearMinorArc} is non-empty there; extending past that point requires an integral bound on \texttt{nearMinorArc} rather than emptiness.
""")
    parts.append(render_listing("Anthony2026/LinearRegime.lean"))

    parts.append(r"""\section{Constant-fraction regime, emptiness barrier, and audited leaf}
\label{sec:constant-fraction}

\texttt{Anthony2026/ConstantFraction.lean} pushes the unconditional constant-fraction bound from $n/32$ to $n/20$, formalizes a constructive barrier showing that emptiness of \texttt{nearMinorArc} fails past $k/n \approx 0.17$, and isolates an audited leaf hypothesis for the remaining constant-fraction range $n/20 < d(n)+1 < \ell_n$.

\textbf{Direct $L^2$ clean-ball averaging ($n/20$).}
Rather than passing through a Markov bad-set bound, averaging $\sum_{|S|\le k} b_S(x_0)^2 / 2^{|S|}$ directly over $x_0 \in \{-1,1\}^n$ and applying weighted Cauchy--Schwarz yields \texttt{nearMinorArc\_eq\_empty\_of\_l2\_bound}: \texttt{nearMinorArc n k} $= \emptyset$ whenever
$4 \max((\sum_{|S|\le k} 2^{|S|})^2,\, 4^k m_{n,k}) \cdot \max((\log 2 / \pi^2) A_{n,k},\, 0) < 2^n$,
saving a full factor of $m_{n,k}$. Combining this with exact binary-entropy binomial bounds ($m_{n,k} \le (n/k)^k (n/(n-k))^{n-k}$) yields:
\begin{enumerate}
  \item \texttt{collisionProb\_le\_two\_mul\_rpow\_of\_twentieth}: unconditionally $\Pr(C_{d(n)+1}(f) = C_{d(n)+1}(g)) \le 2 \cdot 2^{-A_{n,d(n)+1}}$ for every sequence with $d(n)+1 \le n/20$ eventually.
  \item \texttt{thm\_approximationProfile\_lower\_unconditional\_of\_twentieth}: w.h.p.\ $\log_2 N_{d(n)}(f) \ge (1-\varepsilon)(A_{n,d(n)+1} - A_{n,d(n)})$ for every sequence with $d(n)+1 \le n/20$ eventually.
\end{enumerate}

\textbf{Constructive emptiness barrier ($n/5$).}
The degree-$\le k$ projection \texttt{nearMinorArcWitness n k} of the degree-$(k+1)$ indicator $\mathbf{1}_{\{0,\dots,k\} \subseteq \mathrm{pos}(x)}$ lies in \texttt{minorArc n k} with exact energy $2^{n-2k-2}$ (\texttt{torusEnergy\_nearMinorArcWitness}). Whenever $2^{n-2k-2} < (\log 2 / \pi^2) A_{n,k}$, \texttt{nearMinorArc n k} is non-empty (\texttt{nearMinorArc\_nonempty\_of\_two\_pow\_lt}); using the maximum-term binomial lower bound \texttt{choose\_ge\_binaryEntropy\_pow}, this holds eventually at $k = n/5$ (\texttt{nearMinorArc\_nonempty\_of\_fifth}). Extending past $k/n \approx 0.17$ therefore requires an integral estimate on \texttt{nearMinorArc} rather than emptiness.

\textbf{Audited constant-fraction leaf.}
We define \texttt{IsConstFracSubthresholdSeq d} ($\exists c < 1/2$, eventually $d(n)+1 \le c\,n$), prove that it contains \texttt{IsLinearSubthresholdProfileSeq} (\texttt{isConstFracSubthresholdSeq\_of\_linear}), is contained in \texttt{IsSubthresholdProfileSeq} (\texttt{isSubthresholdProfileSeq\_of\_constFrac}), and excludes \texttt{nearThresholdSeq} (\texttt{not\_isConstFracSubthresholdSeq\_nearThresholdSeq}). The scoped leaf \texttt{ConstFracNearMinorArcHypothesis} posits $\int_{\mathrm{nearMinorArc}} \mathrm{torusKernel} \le 2^{-A_{n,d(n)+1} + \delta(A_{n,d(n)+1}-A_{n,d(n)})}$ for every \texttt{IsConstFracSubthresholdSeq} $d$ and $\delta > 0$, and implies the full approximation-profile lower bound (\texttt{thm\_approximationProfile\_lower\_of\_constFracNearMinorArc}).
""")
    parts.append(render_listing("Anthony2026/ConstantFraction.lean"))
    parts.append(r"""\section{Central threshold degree via Reed--Muller erasure recovery}
\label{sec:central-threshold-degree}

To discharge \texttt{ThresholdDegreeUpperHalfCeilHypothesis} along the proof of Martin Anthony~\cite{AnthonyCentral2026} (arXiv:2610.15057v2), we formalize every lemma and reduction of that paper across four modules, leaving only Bourgain and Kalai's bounded-variance sharp-threshold theorem~\cite{BourgainKalai1997} as an explicit external hypothesis.

\textbf{Vendored Zaslavsky theorem (\texttt{vendor/formal\_papers\_zaslavsky}).}
To prove Lemma~2 of~\cite{AnthonyCentral2026}, the repository vendors a complete frozen local path dependency (8 verbatim unmodified Lean files, 6,770 lines, Apache-2.0) providing Zaslavsky's theorem~\cite{Zaslavsky1975} on the region count of a real hyperplane arrangement. In accordance with our vendored-code policy, those unmodified files are not reprinted here; they are taken verbatim from:
\begin{itemize}
  \item \texttt{google-deepmind/formal-papers} at commit \texttt{8391c739c56881e15eedc60678b787bd7d558f9f} (\texttt{PaperLib/Geometry/HyperplaneArrangement/Zaslavsky.lean} and its 6 transitive \texttt{PaperLib} dependencies);
  \item \texttt{TauCetiProject/TauCeti} at tag \texttt{v4.37.0}, commit \texttt{8da081f38942c3b2b4930ac863f772106d6ef9d8} (\texttt{TauCeti/Mathlib/Data/Finset/Basic.lean}).
\end{itemize}
Full file-by-file provenance and SHA-256 checksums are recorded in \texttt{vendor/formal\_papers\_zaslavsky/PROVENANCE.md}.

\textbf{Lemma~2, EXIT area theorem, Lemma~4, Lemma~5, and Section~5 assembly.}
\texttt{Anthony2026/ZaslavskyBridge.lean} derives the Whitney--Zaslavsky region formula, proves $\operatorname{rank}_{\mathbb{R}} \ge \operatorname{rank}_{\mathbb{F}_2}$ and binary Reed--Muller duality $\mathrm{RM}(n,d)^\perp = \mathrm{RM}(n,n-d-1)$, and establishes Anthony's Lemma~2 (\texttt{prob\_threshDeg\_gt\_le\_two\_mul\_blockErasureFailProb}).
\texttt{Anthony2026/ReedMullerExit.lean} formalizes Russo--Margulis differentiation, translation invariance of the EXIT function on $\mathrm{RM}(n,k)$, the EXIT Area Theorem of Kudekar et~al.~\cite{KudekarEtAl2017} (\texttt{sum\_integral\_exitFunc\_eq\_finrank}), Anthony's Lemma~4 (\texttt{rmExitFunc\_le\_exp\_of\_deriv\_bound}), Pfister--Sprumont--Z\'emor~\cite{PfisterSprumontZemor2025} equation~(10), Anthony's Lemma~5 (\texttt{blockErasureFailProb\_le\_dimTailProb\_add\_sum}), and the Section~5 assembly.

\textbf{Unconditional generalized Hamming weight lower bound.}
\texttt{Anthony2026/ReedMullerWeights.lean} proves \texttt{PSZGenHammingWeightHypothesis} unconditionally (\texttt{pszGenHammingWeight}): for every subcode $E \le \mathrm{RM}(n,k)$, colex leading monomials yield a family $\Delta(E)$ of $\dim E$ subsets of size $\le k$ whose upward closure has size at most $|\operatorname{supp} E|$; complementing, pigeonholing to a uniform layer, applying Mathlib's Kruskal--Katona theorem (\texttt{Finset.kruskal\_katona\_lovasz\_form}), and combining with an elementary Chernoff bound gives $d_j(\mathrm{RM}(n,k)) \ge j \cdot n^{18/5}$ for $k \le n/2$ and $1 \le j < 2^{n - 6\sqrt{n\log_2 n}}$.

\textbf{Lemma~3 and reduction to Bourgain--Kalai (1997) at bounded variance.}
\texttt{Anthony2026/BourgainKalaiReduction.lean} formalizes Anthony's proof of Lemma~3: $\mathrm{GL}(n,\mathbb{F}_2)$ symmetry of $\mathrm{RM}(n,k)$ and the coordinate-0 erasure event, subspace-graph counting ($|\mathrm{Gr}_\ell(\mathbb{F}_2^n)| \ge 2^{\ell(n-\ell)}$) giving $|\operatorname{Orb}_{\mathrm{GL}(n,\mathbb{F}_2)}(T)| \ge (|T|+1)^{n/2}$, the wreath-product group $H = \mathrm{GL}(n,\mathbb{F}_2) \wr S_r$ acting on $r$ independent copies with uniform parameter bound $a_1(H) \ge (n/4)\ln n$, and independent-copy variance amplification (\texttt{lemma3\_of\_bourgainKalai}). Combining all four modules yields \texttt{upperHalfCeil\_of\_bourgainKalai} and two-sided Corollary~1.1 (\texttt{cor\_gap\_of\_bourgainKalai}) from \texttt{BourgainKalaiBoundedVarianceHypothesis} alone.
""")
    parts.append(render_listing("Anthony2026/ZaslavskyBridge.lean"))
    parts.append(render_listing("Anthony2026/ReedMullerExit.lean"))
    parts.append(render_listing("Anthony2026/ReedMullerWeights.lean"))
    parts.append(render_listing("Anthony2026/BourgainKalaiReduction.lean"))
    parts.append(r"""
\textbf{Audit of Bourgain--Kalai, wreath-product scoping, and unconditional $p$-biased Friedgut--Kalai.}
\texttt{Anthony2026/BiasedHypercontractivity.lean} audits \texttt{BourgainKalaiBoundedVarianceHypothesis} by proving \texttt{a1Param\_bounds\_of\_transitive} ($\ln|\Lambda| \le a_1(\Gamma) \le |\Lambda|\ln 2$ for every transitive $\Gamma \le \operatorname{Sym}(\Lambda)$ with $|\Lambda| \ge 3$), confirming non-vacuity, and scopes the remaining external pillar to the weakest form Anthony's Lemma~3 uses: \texttt{WreathBourgainKalaiHypothesis} (restricted to wreath-product groups $\mathrm{GL}(n,\mathbb{F}_2) \wr S_r$ on $\operatorname{Fin} r \times (\mathbb{F}_2^n \setminus \{0\})$), proving \texttt{upperHalfCeil\_of\_wreathBourgainKalai} and \texttt{cor\_gap\_of\_wreathBourgainKalai}. It then proves unconditional $p$-biased $(2,4)$ Bonami--Beckner hypercontractivity at $\rho = 1/2$ for all $u \in [1/4,3/4]$ (\texttt{twoPoint\_biased\_hypercontractive} and \texttt{biased\_hypercontractive\_two\_four}), the unconditional $p$-biased Friedgut--Kalai / KKL sharp-threshold theorem~\cite{FriedgutKalai1996} (\texttt{friedgut\_kalai\_biased}), and the unconditional linear-in-$n$ Reed--Muller EXIT derivative bound (\texttt{rmExitFunc\_deriv\_ge\_linear}), isolating the exact remaining gap to Anthony's Lemma~3 as the $\ln n$ factor in \texttt{WreathBourgainKalaiHypothesis}.
""")
    parts.append(render_listing("Anthony2026/BiasedHypercontractivity.lean"))
    parts.append(r"""
\textbf{Orbit double-counting, degree-shell concentration, and the group-free shell-decay leaf.}
\texttt{Anthony2026/SymmetryAmplification.lean} pushes the reduction of Anthony's Lemma~3 as far as elementary $p$-biased $(2,4)$ hypercontractivity, Russo--Margulis, Markov truncation, and $\mathrm{GL}(n,\mathbb{F}_2) \wr S_r$ orbit double-counting reach unconditionally. It proves $\Gamma$-invariance of $u$-biased Fourier coefficients (\texttt{biasedFourier\_image\_eq}), orbit double-counting for truncated generalized influences (\texttt{orbit\_generalized\_influence\_le}), the exponential bound $\sum_{T \supseteq S, |T| \le \lfloor c n \ln n \rfloor} \hat{f}(T)^2 \le \exp(-\tfrac{1}{5} n \ln n) \mu(1-\mu)$ for all $\lfloor\sqrt{n}\rfloor$-subsets under \texttt{copyGroup} (\texttt{copyGroup\_generalized\_influence\_le\_exp}), unconditional low-degree suppression on $|T| \le n/16$ (\texttt{low\_degree\_fourier\_mass\_le\_quarter\_var}), and degree-shell concentration of at least $\frac{1}{2}\mu(1-\mu)$ in $n/16 < |T| \le \lfloor c n \ln n \rfloor$ (\texttt{shell\_fourier\_mass\_ge\_half\_var}). This strips all group theory, monotonicity, and Russo--Margulis differentiation out of \texttt{WreathBourgainKalaiHypothesis}, isolating the exact remaining Bourgain--Kalai symmetry-amplification step in the audited, non-vacuous leaf \texttt{LowDegreeShellDecayHypothesis} (\texttt{lowDegreeShellDecay\_hypotheses\_nonvacuous}, \texttt{upperHalfCeil\_of\_lowDegreeShellDecay}, \texttt{cor\_gap\_of\_lowDegreeShellDecay}).
""")
    parts.append(render_listing("Anthony2026/SymmetryAmplification.lean"))
    parts.append(r"""
\textbf{Truth audit and unconditional proof of \texttt{LowDegreeShellDecayHypothesis} and Corollary~1.1.}
Before attempting a proof, we audited \texttt{LowDegreeShellDecayHypothesis} against standard Boolean function families (dictators, juntas, majority, recursive majority, tribes, and multiplexer-of-parities). While the hypothesis fails for large $c \ge 4/5$ (refuted by tribes of width $w \approx 0.29\,n\ln n$), for small $c > 0$ no counterexample survives: in \texttt{Anthony2026/BourgainKalaiProof.lean}, we prove \texttt{LowDegreeShellDecayHypothesis} unconditionally for $c = 1/40$ (\texttt{lowDegreeShellDecay\_unconditional}) using a self-contained one-step random-restriction argument built directly on our $p$-biased $(2,4)$ hypercontractivity:
\begin{enumerate}
  \item \emph{Degree-$D$ $(2,4)$ hypercontractivity and KKLMS Lemma~3.5}: from \texttt{biased\_hypercontractive\_two\_four} we prove $\mathbb{E}_u[h^4] \le 16^D (\mathbb{E}_u[h^2])^2$ for functions of Fourier degree at most~$D$ (\texttt{biased\_hypercontractive\_deg\_le}) and deduce the KKLMS~\cite{KKLMS2020} Lemma~3.5 maximum-of-derivatives bound $(\mathbb{E}_z[\max_{S \in \mathcal{F}} |h_S(z)|])^4 \le 16^D (\max_{S \in \mathcal{F}} \mathbb{E}_z[h_S^2]) (\sum_{S \in \mathcal{F}} \mathbb{E}_z[h_S^2])$ (\texttt{biased\_expect\_max\_abs\_pow\_four\_le}).
  \item \emph{Pointwise Friedgut heavy/light split on the restricted cube}: for any $\{0,1\}$-valued function on $\beta = J$ and any threshold $\delta > 0$, we split the degree-$s$ Fourier inner product $\sum_{|S|=s} \hat{f}(S) c_S$ into coordinates with $|c_S| \le \delta$ (bounded via $L^{4/3}$ hypercontractivity and total influence) and heavy coordinates with $|c_S| > \delta$ (bounded via $(I(f)/\delta)^{s/2} \max_{|S|=s} |c_S|$) (\texttt{friedgut\_deg\_split}).
  \item \emph{Random subset restriction at $p = \lfloor\sqrt{n}\rfloor / \lfloor \tfrac{1}{40} n \ln n \rfloor$}: sampling $J \subseteq \Lambda$ at density $p$ preserves $\Pr(|T \cap J| = s) \ge \exp(-O(\sqrt{n} \ln\ln n))$ uniformly over the shell $n/16 < |T| \le D$ while scaling expected total influence down by $p$. Choosing a deterministic $J$ via reverse Markov and Markov, restricting $(f, g)$ to $(J, J^c)$, and balancing the bad-$z$, light, and heavy contributions yields $W(J) < W(J)$, a contradiction.
\end{enumerate}
This closes the entire threshold-degree chain unconditionally with zero remaining unproved hypotheses: \texttt{wreathBourgainKalai\_unconditional}, \texttt{lemma3BourgainKalai\_unconditional}, \texttt{thresholdDegreeUpperHalfCeil\_unconditional}, \texttt{thresholdDegreeCentral\_unconditional}, and \texttt{cor\_gap\_fully\_unconditional}.
""")
    parts.append(render_listing("Anthony2026/BourgainKalaiProof.lean"))






    parts.append(r"""\bibliographystyle{plainnat}
\bibliography{references}
\end{document}
""")
    return "\n".join(parts)


if __name__ == "__main__":
    out = ROOT / "arxiv.tex"
    out.write_text(build_tex(), encoding="utf-8")
    print(f"Wrote {out} ({len(out.read_text(encoding='utf-8'))} bytes)")
