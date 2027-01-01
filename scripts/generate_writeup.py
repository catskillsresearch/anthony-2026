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
    {∀}{{\color{symbolcolor}\ensuremath{\forall}}}1
    {∃}{{\color{symbolcolor}\ensuremath{\exists}}}1
    {–}{{--}}1
    {—}{{---}}1
    {…}{{\ensuremath{\ldots}}}1
    {ö}{{"o}}1
    {⇒}{{$\Rightarrow$}}1
    {↥}{{$\uparrow$}}1,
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
\date{December 31, 2026}

\begin{document}
\maketitle
"""

ABSTRACT = r"""\begin{abstract}
We present a complete Lean~4 (v4.37.1) and Mathlib~\cite{Mathlib4} formalization of Martin Anthony's paper \emph{How many Fourier levels determine a random Boolean function?}~\cite{Anthony2026}, which establishes that a uniformly random Boolean function on $\{-1,1\}^n$ has Fourier determination degree $D_B(f) = \frac{n}{2} - (\frac{1}{2} + o(1))\sqrt{n \ln n}$ with probability tending to $1$ (Theorem~1), exhibits doubly exponential concentration about the lower median $q_n$ with $q_{n+1} - q_n \in \{0,1\}$ (Theorem~2), and proves the semistability determinant inequality for integer Boolean polynomial lattices $L_{n,k}$ (Theorem~A.1). Every theorem in the formalization is mechanically checked with zero \texttt{sorry} and uses only the three standard Lean axioms (\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}); external deep results cited by Anthony---the Regev--Stephens-Davidowitz reverse Minkowski theorem~\cite{RegevStephensDavidowitz2017} and threshold-degree centrality~\cite{Anthony1995,AnthonyCentral2026}---are passed as explicit \texttt{Prop} hypotheses. No errors or counterexamples were found in Anthony's paper.

Viewed through domain theory, the descending chain of degree-$d$ Chow equivalence classes $[f]_0 \supseteq [f]_1 \supseteq \cdots \supseteq [f]_n = \{f\}$ forms an information order whose maximal elements are singletons $\{f\}$ and whose stage of reaching maximality is precisely $D_B(f)$. Beyond the straight formalization of Anthony's results, this work contributes a formal-ball bridge connecting the Fourier determination degree to Chongyun Zhao and Xiaoquan Xu's theory of formal balls with discrete radii~\cite{ZhaoXu2026}, proved by establishing the finite-$n$ Chow ultrametric and formal-ball dictionary outright and transferring Zhao and Xu's dcpo, quasicontinuity, and Scott-topology results under explicit \texttt{Prop} hypotheses. An exploratory final section analyzes the naive infinite-dimensional Cantor-space analogue and proves two explicit Walsh-character counterexamples showing that both completeness and admissible-sphere compactness fail there.

\medskip\noindent\textbf{Author contact notice.} Neither Martin Anthony nor Chongyun Zhao or Xiaoquan Xu participated in, reviewed, or endorsed this formalization, and none of them was contacted.

\medskip\noindent\textbf{AI model card.} Only AI models actually used in this repository are listed: \textbf{Grok Bot}, operated under the direction and review of Lars Warren Ericson.
\end{abstract}

\tableofcontents
\listoffigures
\newpage
"""

INTRO = r"""\section{Introduction}

This report documents the Lean~4 / Mathlib formalization in \url{https://github.com/catskillsresearch/anthony-2026} of Martin Anthony~\cite{Anthony2026}, together with a domain-theoretic bridge to Chongyun Zhao and Xiaoquan Xu~\cite{ZhaoXu2026}. All ten library modules under \texttt{Anthony2026/} compile with zero warnings, zero \texttt{sorry}, and zero custom axioms. Nineteen core declarations---thirteen from Anthony~\cite{Anthony2026} and six from the Zhao--Xu bridge---are packaged for Palomar verification in \texttt{Challenge.lean}, \texttt{Solution.lean}, \texttt{comparator.json}, and \texttt{formalization.yaml}.

\subsection{Dependencies and explicit hypotheses}

Rather than declaring custom Lean \texttt{axiom} statements for deep external theorems cited as black boxes, we pass each external theorem as an explicit \texttt{Prop} hypothesis:

\begin{table}[H]
\centering
\small
\begin{tabularx}{\textwidth}{l l X}
\toprule
\textbf{Hypothesis} & \textbf{Source} & \textbf{Role in the formalization} \\
\midrule
\texttt{ReverseMinkowskiHypothesis} & Regev--Stephens-Davidowitz~\cite{RegevStephensDavidowitz2017} & Finite-subsum form of Theorem~1.2 used in Lemma~3.1, Theorem~1, and Corollary~1.1. \\
\texttt{ThresholdDegreeCentralHypothesis} & Anthony~\cite{Anthony1995,AnthonyCentral2026} & Concentration of threshold degree $\mathrm{td}(f)$ around $n/2$, used in Corollary~1.1. \\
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

The structural motivation for pairing Anthony's combinatorial analysis with domain theory is straightforward. For fixed $n$, the nonempty subsets of $\mathcal{B}_n$ ordered by reverse inclusion ($A \sqsubseteq B \iff A \supseteq B$) form an information domain whose maximal elements are the singletons $\{f\}$. Revealing successive Fourier levels of $f$ generates an ascending chain of approximations $[f]_0 \sqsubseteq [f]_1 \sqsubseteq \cdots \sqsubseteq [f]_n = \{f\}$, and the Fourier determination degree $D_B(f)$ is precisely the stage at which this chain reaches maximality; because $\mathcal{B}_n$ is finite, this poset is trivially algebraic. The generalized Chow theorem ($D_B(f) \le \mathrm{td}(f)$) and Corollary~1.1 (a typical gap of $\frac{1}{2}\sqrt{n\ln n}$) then exhibit a sharp quantitative separation between \emph{information determining a point} (reaching a singleton equivalence class) and \emph{a concrete witness existing} (a low-degree polynomial threshold representation). Equipping the maximal elements with the uniform distribution on $\mathcal{B}_n$ places the random-function statistics inside the setting of valuations on the maximal spectrum, as in the Jones--Plotkin probabilistic powerdomain~\cite{JonesPlotkin1989}. The natural mathematical question is what happens as $n \to \infty$ on Cantor space $\{0,1\}^{\mathbb{N}}$ with Walsh characters, where discrete-radius formal-ball models such as Zhao and Xu~\cite{ZhaoXu2026} provide the exact framework for finite approximation and quasicontinuity. Our exploratory analysis in Section~\ref{sec:cantor} shows that the naive Cantor-space Chow ultrametric actually fails both completeness and sphere compactness, identifying concrete obstructions that any infinite-dimensional extension must address. Finally, we draw an honest boundary: the combinatorial core of Anthony's paper---Chow-vector counting, Hoeffding concentration, lattice determinants, and the reverse Minkowski bound---is analytic and arithmetic, with no domain-theoretic content of its own.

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

\begin{sourcequote}{Bridge framing and explicit Zhao--Xu hypotheses (arXiv:2612.40920v1)}
Chongyun Zhao and Xiaoquan Xu~\cite{ZhaoXu2026} study the formal-ball poset $B_S(X) = X \times S$ of a metric space $(X, d)$ with a discrete radius set $S \subseteq [0,\infty)$ containing $0$, ordered by $(x, r) \le (y, s) \iff d(x, y) \le r - s$. Their main theorems characterize when $B_S(X)$ is a dcpo (completeness of $X$), when $B_S(X)$ is a quasicontinuous dcpo (compactness of admissible spheres $\{y \in X : d(x, y) = r\}$ for positive $r \in S$), and the resulting local compactness of the Scott topology on $B_S(X)$. In \texttt{Anthony2026/Bridge.lean}, we do \emph{not} reprove Zhao and Xu's theorems; instead, we state their setup and conclusions explicitly as \texttt{Prop} hypotheses (\texttt{ZhaoXuDcpoHypothesis}, \texttt{ZhaoXuQuasicontinuousHypothesis}, and \texttt{ZhaoXuScottLocallyCompactHypothesis}), prove the finite-$n$ Chow ultrametric and formal-ball dictionary outright, and verify all hypotheses of Zhao and Xu for $\mathcal{B}_n$.
\end{sourcequote}

\emph{(AI-generated mathematical English translation of the Lean code.)}
For $f, g \in \mathcal{B}_n$, define the Chow agreement index $a(f, g) \in \{-1, 0, \dots, n\}$ as the largest $d \le n$ for which $g \in [f]_d$ (or $-1$ if $c_\emptyset(f) \ne c_\emptyset(g)$), and set $\delta(f, g) = 0$ if $f = g$ and $\delta(f, g) = 2^{-a(f,g)}$ otherwise. By Fourier inversion, $a(f, g) = n \iff f = g$, and $\delta$ satisfies the ultrametric inequality $\delta(f, h) \le \max(\delta(f, g), \delta(g, h))$. For every $0 \le d \le n$, the closed metric ball $\{g \in \mathcal{B}_n : \delta(f, g) \le 2^{-d}\}$ coincides with the Chow equivalence class $[f]_d$. Over any metric space $(X, d)$ and radius set $S \subseteq [0, \infty)$ containing $0$, the formal-ball order $(x, r) \le (y, s) \iff d(x, y) \le r - s$ is a partial order whose maximal elements are precisely the zero-radius balls $(x, 0)$, and the maximal-element shadow $\{y \in X : (x, r) \le (y, 0)\}$ is the closed ball $\overline{B}(x, r)$. Specializing to $X = \mathcal{B}_n$ with metric $\delta$ and discrete radii $S_n = \{0\} \cup \{2^{-d} : 0 \le d \le n\}$, the Fourier determination degree $D_B(f)$ equals the formal-ball isolation index $\min\{d \le n : \mathrm{maxShadow}(f, 2^{-d}) = \{f\}\}$, the number of distinct degree-$d$ Chow equivalence classes equals the number of distinct closed balls of radius $2^{-d}$ and is a lower bound on every radius-$2^{-d}$ covering, and Theorem~1 restates directly in formal-ball isolation-index language (\texttt{thm\_A\_formalBall}). Because $(\mathcal{B}_n, \delta)$ is finite, it is complete and every admissible sphere is compact, and $S_n$ is admissible; hence $B_{S_n}(\mathcal{B}_n)$ inherits dcpo, quasicontinuity, and locally compact Scott-topology structure (\texttt{Topology.WithScott}) under the explicit Zhao--Xu hypotheses (and we also give a direct unconditional finite-$n$ proof of the dcpo property).

\medskip\noindent\textbf{Honest remark on the finite-$n$ translation.} For any fixed finite $n$, $B_{S_n}(\mathcal{B}_n)$ is a finite poset, so its dcpo and quasicontinuity properties are qualitatively automatic; the nontrivial mathematical content at finite $n$ lies in the exact quantitative dictionary identifying Chow classes with formal-ball shadows, $D_B(f)$ with the isolation index, and Chow-vector counts with ultrametric covering numbers, which imports Anthony's asymptotic thresholds into the formal-ball model. The genuinely domain-theoretic questions arise only in the $n \to \infty$ limit, to which we turn next.

""")
    parts.append(render_listing("Anthony2026/Bridge.lean"))

    # Exploratory Cantor-space section
    parts.append(r"""\section{Cantor space characterizations and the remaining question}\label{sec:cantor}

\begin{sourcequote}{Exploratory scope}
This section is an exploratory investigation of the $n \to \infty$ Cantor-space analogue of the Chow ultrametric on $\Omega = \{0,1\}^{\mathbb{N}}$ with Walsh characters $\chi_S$ ($S \subset \mathbb{N}$ finite), testing whether the naive infinite-dimensional extension satisfies the hypotheses of Zhao and Xu~\cite{ZhaoXu2026}.
\end{sourcequote}

\emph{(AI-generated mathematical English translation of the Lean code.)}
Representing cylinder Boolean functions on $\{0,1\}^{\mathbb{N}}$ by their finitely supported unit-$L^2$ Walsh spectra (\texttt{WalshUnitSpectrum}, satisfying Parseval's identity $\sum_S \widehat{f}(S)^2 = 1$), the natural Walsh--Chow ultrametric assigns distance $2^{-d}$ when two spectra agree through degree $d$ and differ at degree $d+1$. Two explicit Walsh-character constructions show that this naive Cantor-space metric fails \emph{both} hypotheses of Zhao and Xu's quasicontinuity theorem:
\begin{enumerate}
\item \emph{Failure of completeness} (\texttt{walshParitySeq\_dist\_le}, \texttt{walshParitySeq\_no\_unit\_limit}): the parity sequence $f_k = \chi_{\{0,\dots,k\}}$ is Cauchy in the Walsh--Chow ultrametric ($\delta(f_j, f_k) \le 2^{-d}$ for $j, k \ge d$), yet any limit must have all Walsh coefficients equal to $0$, contradicting Parseval's identity $\sum_S \widehat{f}(S)^2 = 1$ for $\pm 1$-valued functions.
\item \emph{Failure of admissible-sphere compactness} (\texttt{walshSingletons\_infinite\_separated\_on\_sphere}): on the admissible sphere of radius $1 = 2^0$ around the dictator $\chi_{\{0\}}$, the family of dictators $g_k = \chi_{\{k+1\}}$ ($k \in \mathbb{N}$) satisfies $\delta(\chi_{\{0\}}, g_k) = 1$ for all $k$ and $\delta(g_j, g_k) = 1$ for all $j \ne k$. Thus the radius-$1$ sphere contains an infinite $1$-separated discrete subset and fails to be compact---even after passing to the $[-1,1]$-valued weak-$*$ completion $L^\infty(\Omega, [-1,1])$.
\end{enumerate}
By contrast, the infinite discrete radius set $S_\infty = \{0\} \cup \{2^{-d} : d \in \mathbb{N}\}$ is proved to be admissible (\texttt{cantorRadii\_isAdmissible}), so under \texttt{ZhaoXuQuasicontinuousHypothesis} any complete metric subclass $X$ of Cantor functions whose admissible spheres are compact immediately yields a quasicontinuous formal-ball dcpo (\texttt{cantorSubclass\_isQuasicontinuous}).

\medskip\noindent\textbf{Characterizations.}
To make subclasses into genuine metric spaces, spectra are restricted to those whose recorded support is exactly the set of nonzero coefficients (\texttt{WalshPoint}); every spectrum has such a representative with the same coefficients. For a class $F$ of such points, write $C_d(f)$ for the degree-$\le d$ Walsh data of $f$.
\begin{enumerate}
\item[(a)] \texttt{totallyBounded\_iff\_levelData\_finite}: $F$ is totally bounded if and only if for every $d$ the set $\{C_d(f) : f \in F\}$ is finite.
\item[(b)] \texttt{sphere\_totallyBounded\_iff}: the admissible sphere of radius $2^{-d}$ around $f$ within $F$ is totally bounded if and only if, at every level $k$, the degree-$\le k$ data takes finitely many values on that sphere. The weaker condition that the degree-$(d+1)$ data takes finitely many values on the ball $[f]_d \cap F$ is necessary (\texttt{nextLevel\_finite\_of\_sphere\_totallyBounded}), but it is not sufficient: \texttt{nextLevel\_finite\_not\_sufficient} exhibits the class $\{\chi_{\{2\}}\} \cup \{\chi_{\{2,k+3\}} : k \in \mathbb{N}\}$, in which the ball of radius $1$ around $\chi_{\{2\}}$ has only two degree-$1$ data values, while the radius-$1$ sphere contains the pairwise $\tfrac12$-separated family $\chi_{\{2,k+3\}}$.
\item[(c)] \texttt{cauchySeq\_iff\_stabilizes}: a sequence is Cauchy if and only if its Walsh data stabilizes at every level. \texttt{isComplete\_iff\_profiles\_realized}: $F$ is complete if and only if every coefficient profile arising as the stabilizing profile of a sequence in $F$ is the coefficient profile of some point of $F$.
\end{enumerate}
A sphere is compact if and only if it is totally bounded and complete (\texttt{sphere\_isCompact\_iff}). The sphere is closed in the ball, so completeness of the ball implies completeness of the sphere (\texttt{sphere\_isComplete\_of\_ball\_isComplete}), and when the ball is complete, the sphere is compact if and only if it is totally bounded (\texttt{sphere\_isCompact\_iff\_of\_ball\_isComplete}). Completeness of the ball is sufficient here but not necessary, since an empty sphere is compact even if the ball is not complete.

\medskip\noindent\textbf{Negative results.}
Any class containing infinitely many dictators $\chi_{\{k\}}$ has a non-compact admissible sphere (\texttt{not\_compact\_sphere\_of\_infinite\_dictators}). The total influence $\sum_S |S|\,\widehat f(S)^2$ and the Fourier spectral norm $\sum_S |\widehat f(S)|$ of a dictator are both $1$, so for every $M \ge 1$ the bounded-influence class and the bounded-spectral-norm class of Boolean spectra contain every dictator. Hence neither restores compact admissible spheres (\texttt{boundedInfluence\_not\_compact\_sphere}, \texttt{boundedSpectralNorm\_not\_compact\_sphere}), and the restricted compact-sphere question \texttt{CantorRestrictedCompactQuestion} is answered negatively for both (\texttt{not\_cantorRestrictedCompactQuestion\_boundedInfluence}, \texttt{not\_cantorRestrictedCompactQuestion\_boundedSpectralNorm}).

\medskip\noindent\textbf{Positive case.}
The Boolean spectra depending only on a fixed finite coordinate set $W$ form a finite class (\texttt{juntaClass\_finite}), by Fourier extraction on the cube of $W$. It is therefore compact and complete, and all its admissible spheres are compact. Under \texttt{ZhaoXuQuasicontinuousHypothesis}, the formal-ball poset of this class over $S_\infty$ is quasicontinuous (\texttt{juntaSpace\_formalBall\_isQuasicontinuous}). This case is finite, so it does not produce an infinite example.

\medskip\noindent\textbf{Remaining open question.}
\texttt{CantorInfiniteNonJuntaCompactSphereQuestion} asks whether there exists an infinite class of Boolean spectra, closed under permutations of the coordinates, which is complete and has totally bounded admissible spheres, but is not contained in the functions depending on any single finite coordinate set. A natural candidate restricts, for each level $j$, the degree-$j$ Fourier support to a fixed finite window of coordinates, and adds a tail condition preventing Fourier mass from escaping to arbitrarily high levels along Cauchy sequences. The window condition would make the data at each level range over a finite set, giving totally bounded spheres by (b), while the tail condition is meant to restore the completeness that fails for the unrestricted class through the parity sequence. Whether such a class can be infinite, closed under coordinate permutations, and not finitely supported is left open.

""")
    parts.append(render_listing("Anthony2026/CantorQuestion.lean"))

    parts.append(r"""\bibliographystyle{plainnat}
\bibliography{references}
\end{document}
""")
    return "\n".join(parts)


if __name__ == "__main__":
    out = ROOT / "arxiv.tex"
    out.write_text(build_tex(), encoding="utf-8")
    print(f"Wrote {out} ({len(out.read_text(encoding='utf-8'))} bytes)")
