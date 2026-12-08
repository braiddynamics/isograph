---
title: 'Isograph: Binary Public-Key Encryption from High-Girth Planted Covers over GF(2)'
author: 'R. Fisher \orcidlink{0009-0006-2441-3282}^[Braid Dynamics Applied Research Group]'
abstract: |
  Post-quantum encryption achieves compact keys primarily by
  embedding algebraic rings or error-correcting codes. Unstructured binary
  constructions based on Learning Parity with Noise (LPN) avoid algebraic
  structure, yet require multi-megabyte keys. This paper introduces
  Isograph, a binary public-key encryption method built from sparse
  biregular graphs. Its graph-based trapdoor avoids the algebraic
  structures exploited by attacks specific to ring- and code-based
  designs, while the method yields smaller keys and encrypted messages
  than the reference binary design.
  At NIST's Category-1 (128-bit classical) target, Ephemeral decrypts
  in 1.83 ms while reducing key size by 80% and encrypted message size
  by 98.7% relative to Dual-LPN. At NIST's Category-5 (256-bit
  classical) target, Static256 reduces those sizes by 75% and 98.6%.
date: December 8, 2026
bibliography: references.bib
link-citations: true
reference-section-title: References
header-includes:
  - |
    \usepackage{titlesec}
    \newcommand{\isographheading}{\raggedright\hyphenpenalty=10000\relax}
    \titleformat{\section}{\large\bfseries\isographheading}{\thesection}{0.75em}{}
    \titleformat{\subsection}{\normalsize\bfseries\isographheading}{\thesubsection}{0.65em}{}
    \titleformat{\subsubsection}{\normalsize\bfseries\itshape\isographheading}{\thesubsubsection}{0.6em}{}
    \titlespacing*{\section}{0pt}{1.6em plus 0.4em minus 0.2em}{0.65em}
    \titlespacing*{\subsection}{0pt}{1.25em plus 0.3em minus 0.2em}{0.45em}
    \titlespacing*{\subsubsection}{0pt}{1.0em plus 0.2em minus 0.15em}{0.35em}
    \usepackage{amsthm}
    \theoremstyle{plain}
    \newtheorem{theorem}{Theorem}
    \newtheorem{lemma}{Lemma}
    \newtheorem{proposition}{Proposition}
    \newtheorem{corollary}{Corollary}
    \theoremstyle{definition}
    \newtheorem{definition}{Definition}
  - '\usepackage{graphicx}'
  - '\setkeys{Gin}{width=0.96\linewidth,height=0.45\textheight,keepaspectratio}'
  - '\setlength{\emergencystretch}{1.5em}'
  - |
    \usepackage{etoolbox}
    \makeatletter
    \patchcmd{\l@section}{\addvspace{1.0em \@plus\p@}}{\addvspace{0.22em \@plus\p@}}{}{}
    \makeatother
---

**Keywords:** post-quantum cryptography, public-key encryption, key encapsulation mechanism, sparse Learning Parity with Noise, bipartite expander covers, Kikuchi hierarchy, constant-time decoding, Lean 4 formalization.

\clearpage

# Introduction {#sec:intro}

## Algebraic Structure vs. Unstructured Binary PKE

Standardized and candidate post-quantum key encapsulation mechanisms occupy distinct points along a trade-off between algebraic structure and communication bandwidth. Module-lattice constructions such as NIST FIPS 203 ML-KEM [@nist-fips203] operate over polynomial quotient rings $\mathbb{Z}_q[X]/(X^{256}+1)$ to achieve sub-kilobyte public keys and ciphertexts. Code-based schemes selected for standardization avoid Euclidean lattices, yet still rely on algebraic symmetry or algebraic decoding trapdoors: HQC [@hqc-spec-2025] embeds quasi-cyclic polynomial circulants over $\mathbb{F}_2[X]/(X^n - 1)$, whereas Classic McEliece [@mceliece-spec-2022] masks an algebraic binary Goppa code capable of correcting weight-$t$ error patterns directly at the code block length. Even unstructured lattice proposals such as FrodoKEM [@frodokem-spec-2025], which dispense with polynomial rings in favor of dense matrices over $\mathbb{Z}_q$, inherit the additive $\ell_2$ noise geometry of Learning With Errors, where summing $k$ independent discrete Gaussian or ternary error terms scales standard deviation as $\Theta(\sqrt{k})$ rather than $\Theta(k)$.

A natural foundational question in post-quantum cryptography is how compactly one can build public-key encryption over $\mathbb{F}_2$ without lattices, polynomial rings, quasi-cyclic circulants, or algebraic code families. Classical constructions from sparse or dense binary Learning Parity with Noise (LPN), initiated by Alekhnovich [@alekhnovich2003] and extended by Applebaum, Barak, and Wigderson [@applebaum2010], demonstrate that sparse parity checks planted inside random-looking binary incidence matrices suffice in principle for public-key encryption. When instantiated in unstructured Dual-LPN form at a 128-bit classical security target, however, dense matrix overlaps force multi-megabyte public keys and ciphertexts: a square two-overlap Dual-LPN baseline matched to the marginal bit-error regime studied here requires approximately $3{,}022\text{ KiB}$ of public key and $1{,}511\text{ KiB}$ of ciphertext (and $26.23\text{ MiB}$ of public key in an asymmetric layout). Meanwhile, recent nonlinear local-PRG lifts [@bogdanov2023] and expander-based noisy $k$-XOR analyses [@blasiok2026] underscore that sparse combinatorial structure must be engineered against spectral, cycle-counting, linear-programming, and Kikuchi hierarchy distinguishers [@wein2019kikuchi; @schmidhuber2025quartic; @schmidhuber2026sharp].

## Overview of the Isograph Construction and Verification

Isograph is a binary public-key encryption (PKE) scheme and implicit-rejection Fujisaki-Okamoto key encapsulation mechanism (FO-KEM) constructed purely over $\mathbb{F}_2$. Its public graph matrix $H \in \mathbb{F}_2^{m \times n}$ is a canonically sorted $(3, 12)$-biregular incidence matrix ($m = 4n$). The secret key $V \in \mathbb{F}_2^{L \times m}$ consists of $L$ row-disjoint parity checks of weight $k$, where each check corresponds to a connected, non-bipartite cubic host graph repaired to girth $8$ prior to Poisson-matched double-edge compensation so that every participating column of $H$ has degree $2$ within the block and cancels modulo $2$ ($VH = 0$). Message injection is factored through a 32-byte SHAKE-256 seed expanding to a variable-parity sparse matrix $R_1 \in \mathbb{F}_2^{m \times 2L}$ with per-row weight $d_1 \in \{15, 16\}$ (eliminating the deterministic even-weight kernel vector $\mathbf{1}_{2L}$ of fixed even-weight expanders and raising $M = V R_1$ density to $\sim 27\text{--}35\%$) and an affine solution $\tilde{P} \in \mathbb{F}_2^{2L \times d_{\mathrm{msg}}}$ satisfying $V R_1 \tilde{P} = G_{\mathrm{ECC}}$, where $G_{\mathrm{ECC}} \in \mathbb{F}_2^{L \times d_{\mathrm{msg}}}$ is the binary generator matrix. The 128-bit presets use one concatenated $\mathrm{RM}(1,5)$-$\mathrm{RS}(n_{\mathrm{out}},22)$ block, while Static256 uses two blocks for its 256-bit payload. Under encryption $C = Hx \oplus (R_1 \tilde{P})\mu \oplus e$ with uniform $x \in \mathbb{F}_2^n$ and exact constant-weight noise $e \leftarrow \mathcal{S}_{m, w_{\mathrm{ct}}}$ (`Isograph Encrypt v2`), secret projection cancels the mask $Hx$ identically, yielding $VC = G_{\mathrm{ECC}}\mu \oplus Ve$, which is decoded in constant time via Fast Walsh-Hadamard correlation with erasure radius $7$ followed by branchless error-erasure Berlekamp-Massey and Forney decoding over $\mathbb{F}_{64}$.

Four verification components support the construction.

1. **Concrete Binary PKE, FO-KEM, and Canonical Wire Specification (@sec:prelims and @sec:construction).** We prove that any single-projection parity decoder over $\mathbb{F}_2$ faces an unconditional $m = \Omega(\lambda^2)$ scaling lower bound within standard linear-ISD and piling-up constraints, evaluate four alternative constructions ($\mathbb{F}_{256}$ weighted covers, nonlinear polynomial lifts, iterative sub-dual LDPC codes, and $\mathbb{Z}_{257}$ triple-covers), and specify three frozen v0.7 presets with constant-weight ciphertext noise: Ephemeral ($\mathrm{DFR}_{\mathrm{fixed}} < 2^{-40}$), Static ($\mathrm{DFR}_{\mathrm{fixed}} < 2^{-64}$), and Static256 ($\mathrm{DFR}_{\mathrm{fixed}} < 2^{-128}$, Category 5 / Tier B). They use fixed-length Elias-Fano combinadic serialization, with public-key wire versions 1 and 2 and version 1 secret-key formats. Frozen known-answer vectors cover all three presets. Relative to the square unstructured Dual-LPN baseline, `Preset::Ephemeral` reduces public-key size by $5.1\times$ ($597.47\text{ KiB}$) and ciphertext size by $76\times$ ($19.89\text{ KiB}$), as illustrated in @fig:size-frontier and summarized in @tbl:cat1-comparison.
2. **Machine-Checked Deterministic Proofs in Lean 4 + Mathlib and Cryspen `hax` (@sec:prelims, @sec:construction, and @sec:implementation).** In a unified `formal/` Lean 4.36.0 + Mathlib v4.36.0 workspace [@moura2021lean4; @mathlib2020] with zero `sorry`s and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), the `Formal` library spans **8 modules** (`GraphKernel`, `Projection`, `ScalingWall`, `WireCodec`, `FieldCT`, `RMCodec`, `RSDecoder`, and `FixedWeight`) totaling **627 audited theorems and lemmas** covering host left kernels, mask cancellation, Bernoulli piling-up and tilted fixed-weight DFR bounds, ciphertext spreadness, $\Omega(\lambda^2)$ scaling walls, combinadic/Elias-Fano bijectivity, $\mathbb{F}_{64}$ constant-time arithmetic, $\mathrm{RM}(1,5)$ Walsh decoding, concrete Berlekamp-Massey/Chien/Forney RS decoding, and constant-time Floyd fixed-weight sampling. Complementing this mathematical layer, `IsographCore` mechanically extracts **18 pure Rust functions** via Cryspen `hax` and proves **443 verification theorems across 15 modules (600 declarations)** linking the Rust implementation directly to its formal specifications.
3. **Security Reductions, Estimator Cross-Checks, and Cryptanalysis (@sec:security and @sec:cryptanalysis).** We state formal games for Planted Bethe Cover Indistinguishability (incorporating $(r_{\mathrm{seed}}, \tilde{P})$) and constant-weight 3-Sparse LPN, prove tight IND-CPA and ROM $\mathrm{FO}^{\not\perp}$ IND-CCA2 reductions [@hofheinz2017] with exact spreadness $\binom{m}{w_{\mathrm{ct}}}^{-1}$, and cross-check all three v0.7 presets with CryptographicEstimators 2.1.1 [@esser2023estimators], confirming classical ciphertext-ISD work factors of `145.59`, `163.89`, and `313.62` $\log_2$ bit operations under `Stern` (`bit_complexities=1`) and fixed-ciphertext sparse Gaussian elimination work factors of `149.81`, `168.83`, and `320.66` bits ($\ge 320.66$ bits for Static256 Category 5 / Tier B), while bumping Ephemeral to $k = 100$ ensures even tightened non-commuting Kikuchi clears `129.57` classical / `64.78` quadratic quantum bits. We complement analytical sizing with a v0.7 50-key structural distinguisher battery, variable-parity $M = V R_1$ density/kernel audits, full-graph Hashimoto spectra, column-permutation KS diagnostics, exact small-$n$ $K_3^{\mathrm{bal}}$, $K_2^{\mathrm{bal}}$, and $M_2^{(3)}$ Kikuchi spectral experiments, and sub-Gilbert-Varshamov CryptoMiniSat 5.18.1 [@soos2009cryptominisat] XOR-SAT scaling ladders and rank-clean paired $(H, T)$ ablations.
4. **Compiled-Binary Side-Channel Verification, Rust Assurance Stack, and Transparent Open Problems (@sec:cryptanalysis, @sec:implementation, and @sec:conclusion).** The native Rust crate enforces `#![forbid(unsafe_code)]`, passes `cargo-audit` (0 advisories across 36 dependencies), Miri (0 UB across 13 targeted codec/wire/XOF/GF(2)/PKE tests), 5-target `cargo-fuzz` ($\sim 22.45\text{M}+$ total executions with 0 crashes including seeded `fuzz_decrypt_decaps` and `fuzz_codec_decode`), and AWS Kani CBMC bounded model checking (`17/17` MIR harnesses). Using Valgrind Memcheck Timecop taint analysis on compiled `x86_64-unknown-linux-gnu` `--release` binaries, we verify **48/48** online checks with 0 errors from 0 contexts alongside **12/12** passing DudeCT Welch $t$-tests ($\max |t| \le 3.10 < 4.5$, including 2,000 samples/class on Static256) [@reparaz2017dudect]. Finally, we analyze the open cryptanalytic questions surrounding $\mathcal{D}_{\mathrm{pk}}$, $(r_{\mathrm{seed}}, \tilde{P})$, and recent quartic quantum Kikuchi speedups [@schmidhuber2025quartic; @schmidhuber2026sharp], computing exact re-sizing thresholds ($k \ge 196\text{--}208$, $n \ge 92{,}800\text{--}105{,}600$) required should quartic quantum scaling extend to planted non-commuting covers.

| Scheme | Public-Key Assumption | Lattices | Ring / Code | PK (KiB) | CT (KiB) | Notes / Status |
| :------------------------ | :----------------------- | :------: | :--------: | ------------: | ------------: | :-------------------- |
| **ML-KEM-512** | Module-LWE | Yes | Yes | 0.78 | 0.75 | NIST FIPS 203 |
| **HQC-128** | Quasi-cyclic binary code | No | Yes | 2.19 | 4.33 | NIST selected |
| **FrodoKEM-640** | Unstructured LWE | Yes | No | 9.39 | 9.52 | ISO/IEC standard |
| **Classic McEliece 348864** | Binary Goppa code | No | Yes | 255.00 | 0.09 | NIST Round 4 |
| **Isograph Ephemeral** | Sparse $\mathbb{F}_2$ planted covers | No | No | **597.47** | **19.89** | $\mathrm{DFR}_{\mathrm{fixed}} < 2^{-40}$ (`ISOG` v1) |
| **Isograph Static KEM** | Sparse $\mathbb{F}_2$ planted covers | No | No | **671.61** | **22.06** | $\mathrm{DFR}_{\mathrm{fixed}} < 2^{-64}$ (`ISOG` v1) |
| **Dual-LPN** *(square, 2-overlap)* | Unstructured binary LPN | No | No | ~3,022.00 | ~1,511.00 | Matched-BER sizing baseline |
| **ML-KEM-1024** | Module-LWE | Yes | Yes | 1.53 | 1.53 | Category 5; FIPS 203 |
| **HQC-5** | Quasi-cyclic binary code | No | Yes | 7.07 | 14.08 | HQC v5.1 |
| **FrodoKEM-1344** | Unstructured LWE | Yes | No | 21.02 | 21.19 | Standard variant |
| **Classic McEliece 8192128pc** | Binary Goppa code | No | Yes | 1,326.00 | 0.23 | 240 B variant |
| **Isograph Static256** | Sparse $\mathbb{F}_2$ planted covers | No | No | **3,796.34** | **108.09** | $\mathrm{DFR}_{\mathrm{fixed}} < 2^{-128}$ (Cat. 5 / Tier B) |
| **Dual-LPN** (square, 2-overlap) | Unstructured binary LPN | No | No | 15,122.55 | 7,561.73 | Matched-BER sizing baseline |

: Serialized public-key and ciphertext sizes for Category-1 and Category-5 comparisons. Reference sizes are from the specifications [@nist-fips203; @hqc-spec-2025; @frodokem-spec-2025; @mceliece-spec-2022]. The Category-5 reference sizes in bytes are 1,568 / 1,568 for ML-KEM-1024, 7,237 / 14,421 for HQC-5, 21,520 / 21,696 for FrodoKEM-1344, and 1,357,824 / 240 for the Classic McEliece plaintext-confirmation variant. {#tbl:cat1-comparison}

~~~{=latex}
\begingroup
\setkeys{Gin}{width=\linewidth,height=0.78\textheight,keepaspectratio}
~~~

![Serialized public-key and ciphertext sizes for the Category-1 and Category-5 comparisons. The upper panel covers Ephemeral and Static. The lower panel compares Static256 with Classic McEliece 8192128pc and the matched-BER square two-overlap Dual-LPN baseline.](figures/fig1_size_frontier.pdf){#fig:size-frontier}

~~~{=latex}
\endgroup
~~~

# Preliminaries and Scaling Constraints {#sec:prelims}

## Notation, Biregular Graphs, Dual Codes, and 3-Sparse LPN

We write $\mathbb{F}_2 = \mathbb{Z}/2\mathbb{Z} = \{0, 1\}$ for the field of two elements, with addition (bitwise exclusive-or) denoted by $+$ or $\oplus$ and multiplication (logical conjunction) by juxtaposition. For any positive integer $N$, let $[N] = \{0, 1, \dots, N-1\}$. In keeping with Lean's `Fin N` indexing, vector and matrix coordinates are zero-indexed unless explicitly stated otherwise. For a vector $z \in \mathbb{F}_2^N$, its support is $\mathrm{supp}(z) = \{i \in [N] : z_i = 1\}$ and its Hamming weight is $\mathrm{wt}(z) = |\mathrm{supp}(z)|$.

A binary matrix $H \in \mathbb{F}_2^{m \times n}$ is *row-$d$-sparse* and *simple* if every row $i \in [m]$ has $\mathrm{wt}(H_{i, \cdot}) = d$, represented equivalently by a strictly ascending $d$-tuple of column indices $(c_{i,0} < c_{i,1} < \dots < c_{i,d-1}) \in [n]^d$. When $m d = n c$ for an integer $c \ge 1$ and every column $j \in [n]$ satisfies $\mathrm{wt}(H_{\cdot, j}) = c$, we say $H$ is *$(d, c)$-biregular*; its associated Tanner bipartite graph $G(H) = ([m] \sqcup [n], \mathcal{E})$ places an edge between row vertex $i \in [m]$ and column vertex $j \in [n]$ if and only if $H_{i, j} = 1$. Throughout Isograph's frozen parameter sets, $d = 3$ and $c = 12$, so $m = 4n$.

Given a generator matrix $A \in \mathbb{F}_2^{m \times K}$ of rank $K \le m$, the binary linear code generated by the columns of $A$ is $\mathcal{C}(A) = \{A s : s \in \mathbb{F}_2^K\} \subseteq \mathbb{F}_2^m$, and its dual code (left kernel) is

$$
\mathcal{C}(A)^\perp = \ker_{\mathbb{F}_2}^L(A) = \bigl\{v \in \mathbb{F}_2^m : v^\top A = 0\bigr\},
$$ {#eq:dual-code}

which has dimension $m - K$. An *even cover* of weight $k$ in $H \in \mathbb{F}_2^{m \times n}$ is a nonzero row-selection vector $v \in \mathbb{F}_2^m$ of Hamming weight $\mathrm{wt}(v) = k$ satisfying $v^\top H = 0$ over $\mathbb{F}_2$; equivalently, in the induced subhypergraph of rows $\mathrm{supp}(v)$, every column $j \in [n]$ appears an even number of times. When $d = 3$ and every column touched by $\mathrm{supp}(v)$ appears with multiplicity exactly $2$, the induced subgraph touches $p = 3k/2$ distinct columns (requiring $k$ even) and defines a $3$-regular (cubic) multigraph on $k$ vertices whose vertices are the rows in $\mathrm{supp}(v)$ and whose $3k/2$ edges correspond to the touched columns.

For noise rate $\eta \in (0, 1/2)$, let $\mathrm{Bern}_\eta$ denote the Bernoulli distribution on $\mathbb{F}_2$ assigning mass $\eta$ to $1$ and $1 - \eta$ to $0$, and let $\mathrm{Bern}_\eta^m$ denote the $m$-fold product distribution on $\mathbb{F}_2^m$. For an integer weight $w \in \{0, \dots, m\}$, let $\mathcal{S}_{m, w} = \{e \in \mathbb{F}_2^m : \mathrm{wt}(e) = w\}$ denote the uniform constant-weight sphere of size $\binom{m}{w}$. In the *3-Sparse Learning Parity with Noise* (3-SLPN) problem [@alekhnovich2003; @applebaum2010] with $m$ samples in $n$ secret variables and noise distribution $\mathcal{E}$ (either $\mathrm{Bern}_\eta^m$ in the asymptotic scaling analysis or constant-weight $\mathcal{S}_{m, w_{\mathrm{ct}}}$ in Isograph v0.7), an algorithm receives $(H, y = Hx \oplus e)$ where $H \in \mathbb{F}_2^{m \times n}$ is a sparse row-weight-$3$ matrix, $x \leftarrow \mathbb{F}_2^n$ is uniform, and $e \leftarrow \mathcal{E}$; the search problem asks to recover $x$ (or $e$), while the decisional problem asks to distinguish $(H, Hx \oplus e)$ from $(H, u)$ for uniform $u \leftarrow \mathbb{F}_2^m$.

## Exact Bernoulli Piling-Up Law

Projection of an i.i.d. Bernoulli vector $e \sim \mathrm{Bern}_\eta^m$ onto a weight-$k$ parity check sums $k$ independent $\mathrm{Bern}_\eta$ coordinates over $\mathbb{F}_2$. Although Isograph v0.7 encrypts with exact constant-weight noise $e \leftarrow \mathcal{S}_{m, w_{\mathrm{ct}}}$ to eliminate offline noise-weight boosting, Lemma 1 remains foundational: it governs both the asymptotic $\Omega(\lambda^2)$ scaling wall (Theorem 1) and the tilted-Bernoulli saddlepoint upper bound on constant-weight decoding failure formalized in `Formal/Projection.lean` (`fixed_weight_tilted_dfr_bound`) and `Formal/FixedWeight.lean`. We prove Matsui's piling-up identity [@matsui1993] over arbitrary real parameter $\eta \in \mathbb{R}$ by mirroring the exact definitions and proof terms in Computational Supplement Section S3.

For $\eta \in \mathbb{R}$ and $b \in \mathbb{F}_2$, define the coordinate weight and product measure on $v \in \mathbb{F}_2^k$ by

$$
w_\eta(b) = \begin{cases} \eta & \text{if } b = 1, \\ 1 - \eta & \text{if } b = 0, \end{cases}
\qquad
\mathrm{bernProb}_\eta(v) = \prod_{i=0}^{k-1} w_\eta(v_i),
$$ {#eq:bern-prob}

and define the multiplicative parity character $\chi : \mathbb{F}_2 \to \mathbb{R}$ by

$$
\chi(b) = \begin{cases} 1 & \text{if } b = 0, \\ -1 & \text{if } b = 1. \end{cases}
$$ {#eq:parity-char}

~~~{=latex}
\begin{lemma}[Exact Bernoulli Piling-Up Law]
~~~

For every $\eta \in \mathbb{R}$ and every integer $k \ge 0$, the functions $w_\eta$, $\mathrm{bernProb}_\eta$, and $\chi$ satisfy:

(a) For all $a, b \in \mathbb{F}_2$, $\chi(a + b) = \chi(a)\chi(b)$, and for every finite index set $S$ and map $v : S \to \mathbb{F}_2$, $\chi\!\left(\sum_{i \in S} v_i\right) = \prod_{i \in S} \chi(v_i)$.

(b) Total mass normalization:

$$
\sum_{v \in \mathbb{F}_2^k} \mathrm{bernProb}_\eta(v) = 1.
$$ {#eq:bern-norm}

(c) Parity-character expectation:

$$
\sum_{v \in \mathbb{F}_2^k} \mathrm{bernProb}_\eta(v) \, \chi\!\left(\sum_{i=0}^{k-1} v_i\right) = (1 - 2\eta)^k.
$$ {#eq:bern-char-sum}

(d) Odd-parity probability:

$$
\sum_{v \in \mathbb{F}_2^k} \mathbf{1}_{\left\{\sum_{i=0}^{k-1} v_i = 1\right\}} \, \mathrm{bernProb}_\eta(v) = \frac{1 - (1 - 2\eta)^k}{2}.
$$ {#eq:piling-up}

~~~{=latex}
\end{lemma}
~~~

~~~{=latex}
\begin{proof}
~~~

We establish parts (a) through (d) in sequence, following Computational Supplement Section S3.

*Part (a).* Since $\mathbb{F}_2 = \{0, 1\}$ with $0 \neq 1$ and $1 + 1 = 0$ in $\mathbb{F}_2$, the domain $\mathbb{F}_2 \times \mathbb{F}_2$ consists of four pairs $(a, b)$. Evaluating both sides of $\chi(a + b) = \chi(a)\chi(b)$ on each pair via @eq:parity-char yields:

1. Case $(a, b) = (0, 0)$: $a + b = 0 + 0 = 0$, so $\chi(a + b) = \chi(0) = 1$, while $\chi(0)\chi(0) = 1 \cdot 1 = 1$.
2. Case $(a, b) = (0, 1)$: $a + b = 0 + 1 = 1$, so $\chi(a + b) = \chi(1) = -1$, while $\chi(0)\chi(1) = 1 \cdot (-1) = -1$.
3. Case $(a, b) = (1, 0)$: $a + b = 1 + 0 = 1$, so $\chi(a + b) = \chi(1) = -1$, while $\chi(1)\chi(0) = (-1) \cdot 1 = -1$.
4. Case $(a, b) = (1, 1)$: $a + b = 1 + 1 = 0$ in $\mathbb{F}_2$, so $\chi(a + b) = \chi(0) = 1$, while $\chi(1)\chi(1) = (-1) \cdot (-1) = 1$.

In all four cases $\chi(a + b) = \chi(a)\chi(b)$. We next prove $\chi\!\left(\sum_{i \in S} v_i\right) = \prod_{i \in S} \chi(v_i)$ by structural induction on the finite set $S$:

- *Base case ($S = \emptyset$):* The empty sum in $\mathbb{F}_2$ is $0$ and the empty product in $\mathbb{R}$ is $1$. By @eq:parity-char, $\chi\!\left(\sum_{i \in \emptyset} v_i\right) = \chi(0) = 1 = \prod_{i \in \emptyset} \chi(v_i)$.
- *Inductive step:* Let $S'$ be a finite set, let $a \notin S'$, and assume as the inductive hypothesis that $\chi\!\left(\sum_{i \in S'} v_i\right) = \prod_{i \in S'} \chi(v_i)$. For $S = \{a\} \cup S'$, splitting off the element $a \notin S'$ in both the sum and the product and applying the two-argument homomorphism just proved gives

$$
\begin{aligned}
\chi\!\left(\sum_{i \in \{a\} \cup S'} v_i\right)
  &= \chi\!\left(v_a + \sum_{i \in S'} v_i\right) \\
  &= \chi(v_a) \cdot \chi\!\left(\sum_{i \in S'} v_i\right) \\
  &= \chi(v_a) \cdot \prod_{i \in S'} \chi(v_i) \\
  &= \prod_{i \in \{a\} \cup S'} \chi(v_i).
\end{aligned}
$$

This closes the induction and proves Part (a).

*Part (b).* First note that for any function $f : \mathbb{F}_2 \to \mathbb{R}$, since $\mathbb{F}_2 = \{0, 1\}$ consists of two distinct elements ($0 \neq 1$), $\sum_{b \in \mathbb{F}_2} f(b) = f(0) + f(1)$. Unfolding $\mathrm{bernProb}_\eta(v)$ from @eq:bern-prob and applying the distributive exchange of a finite product of sums over the function space $[k] \to \mathbb{F}_2$, we obtain

$$
\begin{aligned}
\sum_{v \in \mathbb{F}_2^k} \mathrm{bernProb}_\eta(v)
  &= \sum_{v \in \mathbb{F}_2^k} \prod_{i=0}^{k-1} w_\eta(v_i) \\
  &= \prod_{i=0}^{k-1} \left(\sum_{b \in \mathbb{F}_2} w_\eta(b)\right) \\
  &= \prod_{i=0}^{k-1} \bigl(w_\eta(0) + w_\eta(1)\bigr) \\
  &= \prod_{i=0}^{k-1} \bigl((1 - \eta) + \eta\bigr) \\
  &= \prod_{i=0}^{k-1} 1 = 1^k = 1.
\end{aligned}
$$

*Part (c).* Substituting Part (a) with $S = [k]$ and @eq:bern-prob into the left-hand side of @eq:bern-char-sum, merging the two products over $i \in [k]$, and exchanging sum and product over $[k] \to \mathbb{F}_2$, we compute

$$
\begin{aligned}
\sum_{v \in \mathbb{F}_2^k} \mathrm{bernProb}_\eta(v) \, \chi\!\left(\sum_{i=0}^{k-1} v_i\right)
  &= \sum_{v \in \mathbb{F}_2^k} \left(\prod_{i=0}^{k-1} w_\eta(v_i)\right) \left(\prod_{i=0}^{k-1} \chi(v_i)\right) \\
  &= \sum_{v \in \mathbb{F}_2^k} \prod_{i=0}^{k-1} \bigl(w_\eta(v_i)\,\chi(v_i)\bigr) \\
  &= \prod_{i=0}^{k-1} \left(\sum_{b \in \mathbb{F}_2} w_\eta(b)\,\chi(b)\right) \\
  &= \prod_{i=0}^{k-1} \bigl(w_\eta(0)\,\chi(0) + w_\eta(1)\,\chi(1)\bigr) \\
  &= \prod_{i=0}^{k-1} \bigl((1 - \eta)\cdot 1 + \eta \cdot (-1)\bigr) \\
  &= \prod_{i=0}^{k-1} (1 - 2\eta) = (1 - 2\eta)^k.
\end{aligned}
$$

*Part (d).* We first verify the pointwise real identity

$$
p\,\chi(b) = p - 2\,\mathbf{1}_{\{b = 1\}}\,p
$$ {#eq:pointwise-char}

for every $b \in \mathbb{F}_2$ and $p \in \mathbb{R}$ by exhaustive case analysis on $b \in \{0, 1\}$:

1. If $b = 0$: since $0 \neq 1$ in $\mathbb{F}_2$, $\mathbf{1}_{\{0 = 1\}} = 0$ and $\chi(0) = 1$. Thus the left-hand side is $p \cdot 1 = p$ and the right-hand side is $p - 2 \cdot 0 \cdot p = p$.
2. If $b = 1$: $\mathbf{1}_{\{1 = 1\}} = 1$ and $\chi(1) = -1$. Thus the left-hand side is $p \cdot (-1) = -p$ and the right-hand side is $p - 2 \cdot 1 \cdot p = p - 2p = -p$.

Instantiating @eq:pointwise-char at $p = \mathrm{bernProb}_\eta(v)$ and $b = \sum_{i=0}^{k-1} v_i$ for each $v \in \mathbb{F}_2^k$, and summing over all $v \in \mathbb{F}_2^k$, let $P_{\mathrm{odd}} = \sum_{v \in \mathbb{F}_2^k} \mathbf{1}_{\left\{\sum_{i=0}^{k-1} v_i = 1\right\}} \mathrm{bernProb}_\eta(v)$. Using linearity of finite summation together with @eq:bern-norm and @eq:bern-char-sum gives

$$
\begin{aligned}
(1 - 2\eta)^k
  &= \sum_{v \in \mathbb{F}_2^k} \mathrm{bernProb}_\eta(v)\,\chi\!\left(\sum_{i=0}^{k-1} v_i\right) \\
  &= \sum_{v \in \mathbb{F}_2^k} \left(\mathrm{bernProb}_\eta(v) - 2\,\mathbf{1}_{\left\{\sum_{i=0}^{k-1} v_i = 1\right\}}\,\mathrm{bernProb}_\eta(v)\right) \\
  &= \left(\sum_{v \in \mathbb{F}_2^k} \mathrm{bernProb}_\eta(v)\right) - 2 \sum_{v \in \mathbb{F}_2^k} \mathbf{1}_{\left\{\sum_{i=0}^{k-1} v_i = 1\right\}}\,\mathrm{bernProb}_\eta(v) \\
  &= 1 - 2 P_{\mathrm{odd}}.
\end{aligned}
$$

Adding $2 P_{\mathrm{odd}} - (1 - 2\eta)^k$ to both sides yields $2 P_{\mathrm{odd}} = 1 - (1 - 2\eta)^k$. Dividing both sides by $2 > 0$ yields $P_{\mathrm{odd}} = \frac{1 - (1 - 2\eta)^k}{2}$, establishing @eq:piling-up.

~~~{=latex}
\end{proof}
~~~

## Single-Projection Quadratic Scaling Wall

Any binary scheme that decrypts by multiplying the ciphertext once by a weight-$k$ secret parity vector $v \in \mathbb{F}_2^m$ faces three simultaneous constraints at security parameter $\lambda$:

1. *Dual key-recovery weight:* Dual ISD or enumerative search over weight-$k$ parity checks at bounded aspect ratio $m/n$ has work exponent proportional to $k$, requiring $k \ge c_1 \lambda$ for a constant $c_1 > 0$.
2. *Non-vanishing projected bias:* By Lemma 1, the projected bit-error rate is $p = \frac{1 - (1 - 2\eta)^k}{2}$. Keeping $p$ bounded strictly below $1/2$ so an outer error-correcting code of positive rate can decode in $O(1)$ repetitions requires the parity bias $(1 - 2\eta)^k$ to be bounded below by some constant $\rho_0 \in (0, 1)$, i.e., $\rho_0 \le (1 - 2\eta)^k$.
3. *Ciphertext syndrome-decoding weight:* Linear ISD against $C = Hx \oplus T\mu \oplus e$ at fixed information-set fraction $(n + d_{\mathrm{msg}})/m$ has trial exponent proportional to the expected noise weight $m\eta$, requiring $m\eta \ge c_3 \lambda$ for a constant $c_3 > 0$.

Theorem 1 proves two machine-checked lower bounds showing that these three inequalities force $m = \Omega(\lambda^2)$: a sharp logarithmic bound using the natural logarithm, and a purely algebraic bound via Bernoulli's inequality requiring no transcendental functions.

~~~{=latex}
\begin{theorem}[Single-Projection $\Omega(\lambda^2)$ Scaling Wall]
~~~

Let $\lambda, \eta, \rho_0, c_1, c_3, m \in \mathbb{R}$ and $k \in \mathbb{N}$ satisfy the domain and security hypotheses

$$
0 \le \lambda, \quad 0 \le \eta, \quad 2\eta \le 1, \quad 0 \le c_1, \quad 0 \le m,
$$ {#eq:wall-domain}

together with the three structural constraints

$$
c_1 \lambda \le k, \qquad \rho_0 \le (1 - 2\eta)^k, \qquad c_3 \lambda \le m \eta.
$$ {#eq:wall-constraints}

(a) (Logarithmic Bound): If $0 < \rho_0 < 1$, then $\ln(1/\rho_0) > 0$ and

$$
\frac{2 c_1 c_3 \lambda^2}{\ln(1/\rho_0)} \le m.
$$ {#eq:wall-log}

(b) (Algebraic Bernoulli Bound): If $0 \le \rho_0 < 1$, then $1 - \rho_0 > 0$ and

$$
\frac{2 \rho_0 c_1 c_3 \lambda^2}{1 - \rho_0} \le m.
$$ {#eq:wall-alg}

~~~{=latex}
\end{theorem}
~~~

~~~{=latex}
\begin{proof}
~~~

We prove Parts (a) and (b) using the inequalities and positivity arguments in Computational Supplement Section S4.

*Part (a).* Assume $0 < \rho_0 < 1$. From the real exponential tangent inequality $x + 1 \le e^x$ valid for all $x \in \mathbb{R}$, setting $x = -2\eta$ gives

$$
1 - 2\eta = (-2\eta) + 1 \le e^{-2\eta}.
$$

From the hypothesis $2\eta \le 1$ in @eq:wall-domain, we have $0 \le 1 - 2\eta$. Because $y \mapsto y^k$ is monotone on $[0, \infty)$ for every $k \in \mathbb{N}$, raising both sides of $1 - 2\eta \le e^{-2\eta}$ to the $k$-th power and chaining with $\rho_0 \le (1 - 2\eta)^k$ from @eq:wall-constraints yields

$$
\rho_0 \le (1 - 2\eta)^k \le \bigl(e^{-2\eta}\bigr)^k = e^{k(-2\eta)} = e^{-2k\eta}.
$$

The exponential law gives $\bigl(e^{-2\eta}\bigr)^k = e^{-2k\eta}$. Since $0 < \rho_0$ by hypothesis and $e^{-2k\eta} > 0$, both $\rho_0$ and $e^{-2k\eta}$ lie in the domain $(0, \infty)$ on which $\ln$ is strictly increasing. Applying $\ln$ and using $\ln(e^{-2k\eta}) = -2k\eta$ gives

$$
\ln \rho_0 \le \ln\!\bigl(e^{-2k\eta}\bigr) = -2k\eta.
$$

Next, since $1 \neq 0$ and $\rho_0 \neq 0$ (as $\rho_0 > 0$), the quotient rule for logarithms and $\ln 1 = 0$ give

$$
\ln(1/\rho_0) = \ln 1 - \ln \rho_0 = 0 - \ln \rho_0 = -\ln \rho_0.
$$

Because $0 < \rho_0 < 1$, we have $\ln \rho_0 < 0$, and therefore $\ln(1/\rho_0) = -\ln \rho_0 > 0$. Negating $\ln \rho_0 \le -2k\eta$ reverses the inequality to give

$$
2k\eta \le -\ln \rho_0 = \ln(1/\rho_0).
$$ {#eq:two-k-eta-log}

Now note the non-negativity of the intermediate factors: from $0 \le c_1$ and $0 \le \lambda$, we have $0 \le 2(c_1 \lambda)$; from $0 \le m$ and $0 \le \eta$, we have $0 \le m\eta$. Multiplying inequalities only by verified non-negative quantities and substituting $c_3 \lambda \le m\eta$, $c_1 \lambda \le k$, and @eq:two-k-eta-log in sequence yields

$$
\begin{aligned}
2 c_1 c_3 \lambda^2
  &= \bigl(2 (c_1 \lambda)\bigr) (c_3 \lambda) \\
  &\le \bigl(2 (c_1 \lambda)\bigr) (m \eta) && \text{(since } c_3 \lambda \le m\eta \text{ and } 2(c_1 \lambda) \ge 0\text{)} \\
  &\le (2 k) (m \eta) && \text{(since } 2(c_1 \lambda) \le 2k \text{ and } m\eta \ge 0\text{)} \\
  &= m (2 k \eta) \\
  &\le m \ln(1/\rho_0) && \text{(since } 2k\eta \le \ln(1/\rho_0) \text{ and } m \ge 0\text{)}.
\end{aligned}
$$

Because $\ln(1/\rho_0) > 0$, dividing both sides of $2 c_1 c_3 \lambda^2 \le m \ln(1/\rho_0)$ by $\ln(1/\rho_0)$ preserves the inequality, yielding @eq:wall-log.

*Part (b).* Assume $0 \le \rho_0 < 1$. Set $a = 2\eta \in \mathbb{R}$. From $0 \le \eta$ and $2\eta \le 1$ in @eq:wall-domain, we have $0 \le a \le 1$, which implies both $-1 \le a$ (indeed $a \ge 0 > -1$) and $0 \le 1 - a$. By Bernoulli's inequality (valid for all $a \ge -1$ and $k \in \mathbb{N}$),

$$
1 + k a \le (1 + a)^k.
$$

Since $0 \le 1 - a$, we also have $0 \le (1 - a)^k$. Furthermore, $(1 + a)(1 - a) = 1 - a^2$: because $1 + a \ge 0$ and $1 - a \ge 0$, their product satisfies $0 \le (1 + a)(1 - a) = 1 - a^2 \le 1$ (since $a^2 \ge 0$). Chaining these steps explicitly gives

$$
\begin{aligned}
(1 + k a)(1 - a)^k
  &\le (1 + a)^k (1 - a)^k && \text{(multiplying } 1 + ka \le (1+a)^k \text{ by } (1-a)^k \ge 0\text{)} \\
  &= \bigl((1 + a)(1 - a)\bigr)^k \\
  &= (1 - a^2)^k \\
  &\le 1^k && \text{(monotone } k\text{-th power on } 0 \le 1 - a^2 \le 1\text{)} \\
  &= 1.
\end{aligned}
$$ {#eq:bern-factor}

Since $k \ge 0$ and $a \ge 0$, we have $1 + k a \ge 1 > 0$. Multiplying the bias hypothesis $\rho_0 \le (1 - 2\eta)^k = (1 - a)^k$ on the left by $1 + k a \ge 0$ and chaining with @eq:bern-factor produces

$$
(1 + k a)\rho_0 \le (1 + k a)(1 - a)^k \le 1.
$$

Expanding $(1 + k a)\rho_0 = \rho_0 + \rho_0 k (2\eta) = \rho_0 + 2 \rho_0 k \eta$ and subtracting $\rho_0$ from both sides of $\rho_0 + 2 \rho_0 k \eta \le 1$ yields

$$
(2 \rho_0 k)\eta \le 1 - \rho_0.
$$ {#eq:two-rho-k-eta}

Now verify non-negativity of each multiplier: from $0 \le \rho_0$, $0 \le c_1$, and $0 \le \lambda$, we have $0 \le 2\rho_0$ and $0 \le 2\rho_0(c_1 \lambda)$; from $0 \le m$ and $0 \le \eta$, we have $0 \le m\eta$. Expanding the product chain gives

$$
\begin{aligned}
2 \rho_0 c_1 c_3 \lambda^2
  &= \bigl(2 \rho_0 (c_1 \lambda)\bigr) (c_3 \lambda) \\
  &\le \bigl(2 \rho_0 (c_1 \lambda)\bigr) (m \eta) && \text{(since } c_3 \lambda \le m\eta \text{ and } 2\rho_0(c_1 \lambda) \ge 0\text{)} \\
  &\le (2 \rho_0 k) (m \eta) && \text{(since } c_1 \lambda \le k,\; 2\rho_0 \ge 0,\text{ and } m\eta \ge 0\text{)} \\
  &= m \bigl((2 \rho_0 k)\eta\bigr) \\
  &\le m (1 - \rho_0) && \text{(since } (2\rho_0 k)\eta \le 1 - \rho_0 \text{ and } m \ge 0\text{)}.
\end{aligned}
$$

Finally, since $\rho_0 < 1$, we have $1 - \rho_0 > 0$. Dividing both sides of $2 \rho_0 c_1 c_3 \lambda^2 \le m(1 - \rho_0)$ by $1 - \rho_0 > 0$ yields @eq:wall-alg.

~~~{=latex}
\end{proof}
~~~

Empirical sweeps across $\lambda \in \{128, 256, 512\}$ corroborate Theorem 1: even if the real concatenated codec is replaced by an idealized binary symmetric channel sphere-packing converse bound at $\mathrm{DFR} \le 2^{-40}$, optimizing $\eta$ freely yields minimum public-key $\times$ ciphertext products at projected BER $p \in [0.15, 0.18]$ with zero repetition, whereas pinning $\eta = 0.00246$ across security levels inflates the footprint product by $1.20\times$, $15.67\times$, and $521.95\times$ at $\lambda = 128, 256, 512$, respectively.

## Design Trade-Offs and Alternative Constructions

Four alternative constructions seek to increase algebraic opacity or circumvent Theorem 1. Each faces a structural or information-theoretic limit.

1. **Weighted covers over $\mathbb{F}_{256}$ (flat cycle holonomy and Hashimoto localization).** Replacing binary entries with nonzero field weights $H_{r, j} \in \mathbb{F}_{256}^\times$ such that $v^\top H = 0$ over $\mathbb{F}_{256}$ on pairwise-matched columns forces $v_{r_a} H_{r_a, j} + v_{r_b} H_{r_b, j} = 0$, so $H_{r_a, j} / H_{r_b, j} = v_{r_b} / v_{r_a}$ in characteristic $2$. Around any closed cycle $C = (r_1, j_1, r_2, j_2, \dots, r_\ell, j_\ell)$ contained inside a planted block, telescoping the secret vertex scalars gives unit alternating holonomy:

$$
\mathcal{H}(C) = \prod_{t=1}^{\ell} \frac{H_{r_t, j_t}}{H_{r_t, j_{t-1}}} = \prod_{t=1}^{\ell} \frac{v_{r_t}^{-1}}{v_{r_t}^{-1}} = 1 \quad (j_0 \equiv j_\ell),
$$ {#eq:holonomy}

whereas a random background cycle has $\Pr[\mathcal{H}(C) = 1] = 1/255$. Empirically, 6-cycle holonomy separated $d = 6$ even covers with $\mathrm{AUROC} = 0.994$; at $d = 3, m/n = 8$, global 4-cycle AUROC was $0.527$, yet $14$ of the $16$ rows with positive flat-holonomy score were planted ($87.5\%$ tail precision against a $12.5\%$ planted baseline). Switching to 3-way column cancellation suppressed pairwise holonomy, but 6-cycle support localization persisted ($\mathrm{AUROC} = 0.899, 0.750, 0.634$ at $m/n = 2, 4, 8$, alongside nontrivial Hashimoto modulus $2.318, 2.520, 2.605$ against reference bulk radius $((d-1)(c-1))^{1/4} = 1.778, 2.166, 2.604$).

2. **Nonlinear polynomial lifts (bias-linearization squeeze).** Consider replacing each linear row $(Hx)_i$ by $(Hx)_i \oplus g_i(x)$ for a sparse nonlinear Boolean predicate $g_i : \mathbb{F}_2^n \to \mathbb{F}_2$ [@bogdanov2023; @blasiok2026]. Two subcases exhaust the design:
   - *Uncancelled nonlinear terms:* Suppose $g_i(x)$ are independent across the $k$ rows of a secret check with $\Pr_x[g_i(x) = 1] = q \in (0, 1/2]$. By Lemma 1, the sum $\bigoplus_{r \in S} g_r(x)$ flips the decrypted bit with probability $\frac{1 - (1 - 2q)^k}{2}$, scaling the net signal bias by $(1 - 2q)^k$. If $q = \Omega(1)$ is constant, $(1 - 2q)^k$ decays exponentially in $k$, requiring $\Omega\bigl((1 - 2q)^{-2k}\bigr)$ independent samples per payload bit to achieve constant signal-to-noise ratio. Conversely, if $q \le c_0 / k$ so $(1 - 2q)^k = \Omega(1)$, then $g_i(x)$ equals $0$ with probability $1 - q \ge 1 - c_0/k$; an attacker simply treats $g_i(x) \oplus e_i$ as composite Bernoulli noise of rate $\eta_{\mathrm{eff}} = \eta + q - 2\eta q = O(1/k)$ and breaks the public linear part $Hx$ via standard linear ISD at the identical $m = \Omega(\lambda^2)$ cost of Theorem 1.
   - *Pairwise-cancelled nonlinear monomials:* Suppose $V g(x) \equiv 0$ identically in $\mathbb{F}_2[x_0, \dots, x_{n-1}]$, represented by a monomial-incidence matrix $A_{\mathrm{lin}} \in \mathbb{F}_2^{m \times N_{\mathrm{mon}}}$ over the $N_{\mathrm{mon}}$ distinct nonlinear monomials appearing in the public key. Because $V A_{\mathrm{lin}} = 0$ over $\mathbb{F}_2$, if $N_{\mathrm{mon}} \gg m$ so background rows rarely repeat monomials, any two rows sharing a monomial expose a planted pair in $O(m)$ time; if instead $\mathrm{rank}(A_{\mathrm{lin}}) \ge m - O(L)$, Gaussian elimination on $A_{\mathrm{lin}}^\top$ recovers $\mathrm{rowspan}(V)$ in polynomial time; and if $\mathrm{rank}(A_{\mathrm{lin}}) < m - \Omega(m)$, the attacker linearizes all $N_{\mathrm{mon}}$ monomials (for instance, $\le m$ auxiliary variables when one quadratic term appears per row) into an LPN instance of dimension $\le n + \mathrm{rank}(A_{\mathrm{lin}}) < n + m$, remaining inside $m = \Omega(\lambda^2)$.

3. **Iterative sub-dual LDPC decoders and syndrome-collision distance floors.** Attempting to locate individual errors $e_i$ iteratively using overlapping sparse checks $V$ (rather than summing $k$ errors once) encounters a fundamental code-distance constraint. Because $VH = 0$, every column $h_j \in \mathbb{F}_2^m$ of the public matrix $H$ lies in $\ker_{\mathbb{F}_2}(V)$. Suppose column $j$ has Hamming weight $w_c = 16$, and partition $\mathrm{supp}(h_j) = A_0 \sqcup A_1$ into two disjoint subsets of size $|A_0| = |A_1| = 8$, with indicator vectors $e^{(0)}, e^{(1)} \in \mathbb{F}_2^m$ satisfying $e^{(0)} \oplus e^{(1)} = h_j$. Then

$$
V e^{(1)} = V\bigl(e^{(0)} \oplus h_j\bigr) = V e^{(0)} \oplus (V h_j) = V e^{(0)} \oplus 0 = V e^{(0)}.
$$

No deterministic or randomized syndrome-only decoder observing $V e$ can achieve success probability exceeding $1/2$ conditioned on $e \in \{e^{(0)}, e^{(1)}\}$; more generally, whenever $e$ vanishes outside $\mathrm{supp}(h_j)$ and has weight $8$ on $\mathrm{supp}(h_j)$, the $\binom{16}{8} = 12{,}870$ weight-8 patterns split into $6{,}435$ indistinguishable coset pairs $\{z, z \oplus h_j\}$, forcing at least one error in every pair. Under $\mathrm{Bern}_\eta^m$ at $\eta = 0.0048$, even restricting to $e_{\overline{\mathrm{supp}(h_j)}} = 0$ (or conditioning on any fixed background pattern $e_{\overline{\mathrm{supp}(h_j)}}$, since $(z \oplus e_{\overline{\mathrm{supp}(h_j)}}) \oplus (z \oplus h_j \oplus e_{\overline{\mathrm{supp}(h_j)}}) = h_j \in \ker V$ pairs every background configuration identically!) gives an unconditional block-error lower bound from a single weight-16 column of

$$
\begin{aligned}
\Pr[\text{syndrome-only block error}]
  &\ge \frac{1}{2} \binom{16}{8} \eta^8 (1 - \eta)^{16 - 8} \\
  &= 6{,}435 \times (0.0048)^8 \times (0.9952)^8 \\
  &\approx 6{,}435 \times 2.8179 \times 10^{-19} \times 0.96223 \\
  &\approx 1.745 \times 10^{-15} \approx 2^{-49.02}.
\end{aligned}
$$ {#eq:ldpc-floor}

Hypergraph-product experiments also exhibited elevated Hashimoto and Kikuchi spectral scores under column mixing.

4. **Modular triple-covers over $\mathbb{Z}_{257}$ ("Bethe-LWE").** Lifting $(3, 3)$ triple-covers to $\mathbb{Z}_{257}$ with dense ternary noise $e_i \in \{-1, 0, +1\}$ confirmed $\sqrt{2k/3}$ central-limit noise growth ($4.01 \times 10^{-17}$ bit-error rate at $k = 96$) and suppressed flat holonomy, escaping Theorem 1's $\mathbb{F}_2$ piling-up hypothesis. Doing so, however, converts $C = Hx + e \pmod{257}$ into a 3-sparse LWE problem with short dual vectors of Euclidean norm $\sqrt{k}$ in $\Lambda_{257}^\perp(H^\top)$, placing the scheme back under lattice-reduction assumptions where dense unstructured FrodoKEM-640 [@frodokem-spec-2025] already achieves $9.39\text{ KiB}$ public keys and $9.52\text{ KiB}$ ciphertexts.

# The Isograph Construction {#sec:construction}

## Public-Key Distribution and 4-Cycle Compensation {#sec:dpk}

Fix preset dimensions $(n, m, d, c, k, L, d_1)$ satisfying $d = 3$, $m d = n c$ ($c = 12$, so $m = 4n$), $k \in [6, 256]$ even, $L k < m$, $L = 32 n_{\mathrm{out}}$ for one codec block or $64 n_{\mathrm{out}}$ for two, and variable-parity maximum row weight $d_1 = 16$ (sampling per-row weights in $\{15, 16\}$). Given a 32-byte key-generation seed $s_{\mathrm{kg}} \in \{0,1\}^{256}$, `keygen_preset_seeded` derives three domain-separated SHAKE-256 extendable-output streams (`XofRng`):

- $\mathcal{S}_{\mathrm{graph}} = \mathrm{SHAKE256}(\mathrm{DOM}_{\mathrm{graph}} \| s_{\mathrm{kg}})$ with $\mathrm{DOM}_{\mathrm{graph}} =$ `"Isograph KeyGen Graph v1\x00"`,
- $\mathcal{S}_{R_1} = \mathrm{SHAKE256}(\mathrm{DOM}_{R_1} \| s_{\mathrm{kg}})$ with $\mathrm{DOM}_{R_1} =$ `"Isograph KeyGen R1Seed v1\x00"`,
- $\mathcal{S}_{\mathrm{aff}} = \mathrm{SHAKE256}(\mathrm{DOM}_{\mathrm{aff}} \| s_{\mathrm{kg}})$ with $\mathrm{DOM}_{\mathrm{aff}} =$ `"Isograph KeyGen Affine v1\x00"`.

The public graph $H \in \mathbb{F}_2^{m \times n}$ and secret row blocks $V_0, \dots, V_{L-1} \subset [m]$ ($|V_b| = k$) are sampled from $\mathcal{S}_{\mathrm{graph}}$ in six deterministic stages:

1. **Balanced Fenwick-tree column budget.** Initialize remaining column degrees $\mathrm{rem}[j] = c = 12$ for all $j \in [n]$ in an $O(\log n)$ Fenwick prefix-sum tree storing weight $\mathrm{rem}[j]$ whenever $\mathrm{rem}[j] \ge 2$ and $0$ otherwise. Because $c = 12$ is even and every planted host consumes column stubs in pairs ($\mathrm{rem}[j] \leftarrow \mathrm{rem}[j] - 2$), $\mathrm{rem}[j]$ remains even throughout planting, avoiding any odd-stub parity floor on background rows.
2. **Uniform Fisher-Yates row permutation.** Sample a uniform permutation $\pi$ of $[m]$ via unbiased `u32` rejection sampling from $\mathcal{S}_{\mathrm{graph}}$. Partition $\pi$ into $L$ contiguous slices $S_b = (\pi(bk), \dots, \pi(bk + k - 1))$ for $b \in [L]$ and a background slice $S_{\mathrm{bg}} = (\pi(Lk), \dots, \pi(m - 1))$ of $m_{\mathrm{bg}} = m - Lk$ rows (`34,912` in Ephemeral; `27,112` in Static; `132,824` in Static256). Randomizing initial row positions ensures that if two rows ever share a triple before deduplication, stable sorting cannot bias planted vs. background order.
3. **Sequential column-support allocation and master host seed.** For each block $b \in [L]$ sequentially, draw $p = 3k/2$ distinct columns $C_b = (j_{b,0}, \dots, j_{b,p-1}) \in [n]^p$ without replacement from the Fenwick tree weighted proportionally to current $\mathrm{rem}[j] \ge 2$, then decrement $\mathrm{rem}[j] \leftarrow \mathrm{rem}[j] - 2$ for each $j \in C_b$ and re-insert updated weights $\ge 2$. Draw a 32-byte master seed $s_{\mathrm{host}}$ (`host_master_seed`) from $\mathcal{S}_{\mathrm{graph}}$.
4. **Indexed parallel girth-8 cubic host sampling and post-matching guard.** For each block $b \in [L]$, initialize an independent stream $\mathcal{S}_{\mathrm{host}, b} = \mathrm{SHAKE256}(\mathrm{DOM}_{\mathrm{host}} \| s_{\mathrm{host}} \| \mathrm{le32}(b))$ with $\mathrm{DOM}_{\mathrm{host}} =$ `"Isograph Host Block v1\x00"`, making output bytes invariant to `rayon` thread count. Up to $16$ attempts are made per block:
   - *Cubic proposal (`sample_cubic_host`):* Start from the $k$-vertex Möbius ladder (cycle $(u, u+1 \bmod k)$ plus chords $(u, u + k/2)$), perform $25 \cdot (3k/2)$ degree-preserving simple double-edge swaps across up to $8$ trials, and retain the proposal with minimal triangle count.
   - *Asymmetric-ball girth-8 repair (`repair_host_girth`):* With target girth $g = 8$, set ball radii $(r_L, r_R) = (\lfloor(g-2)/2\rfloor, \lfloor(g-1)/2\rfloor) = (3, 3)$. An edge $(u, v)$ belongs to a simple cycle of length $\le 7$ if and only if the breadth-first $3$-ball around $u$ in $G_{\mathrm{host}} \setminus \{(u, v)\}$ intersects the $3$-ball around $v$ in $G_{\mathrm{host}} \setminus \{(u, v)\}$, evaluated in $O(k)$ word operations via 256-bit adjacency masks. For up to $2{,}400$ steps at $k \le 128$ or $4{,}800$ steps at $k > 128$, pick a random short-cycle edge $(u, v)$ and test up to $40$ partner edges $(x, y)$ for a simple swap $(u, y), (x, v)$ in which neither replacement edge creates a cycle of length $\le 7$ (with a $0.02$ simulated-annealing escape step if all $40$ proposals stall). If short cycles remain at the step limit, reject the attempt.
   - *Poisson-matched 4-cycle injection (`inject_matched_double_edges`):* Draw $D_b \sim \mathrm{Poisson}(\lambda_{\mathrm{doubles}})$ via Knuth's algorithm at rate $\lambda_{\mathrm{doubles}} = \frac{k(d-1)^2(2c-3)}{4m}$ derived below, and convert $D_b$ simple edges $(u, x)$ into parallel double edges via degree-preserving swaps $(u, v), (x, y) \mapsto (u, x)_{\text{2nd}}, (v, y)$ while $v \neq y$ and $(v, y)$ is non-adjacent.
   - *Connectivity and non-bipartiteness guard (`is_connected_nonbipartite`):* Run a single BFS 2-coloring from vertex $0$ and accept the host if and only if all $k$ vertices are visited and at least one monochromatic edge (odd cycle) is encountered. Map the $p = 3k/2$ host edges onto the chosen columns $C_b$, assigning each endpoint vertex $a \in [k]$ its incident column in row $S_{b, a}$.
5. **Background stub pairing and row deduplication.** Expand the remaining stubs $\sum_{j=0}^{n-1} \mathrm{rem}[j] = 3 m_{\mathrm{bg}}$, shuffle them uniformly via Fisher-Yates on $\mathcal{S}_{\mathrm{graph}}$, partition into $m_{\mathrm{bg}}$ triples, and repair any within-row duplicate column by swapping with a random background row (`repair_background_duplicates`).
6. **Canonical lexicographic row sorting.** Sort the three column indices inside every row of $H$ into strictly ascending order $c_{i,0} < c_{i,1} < c_{i,2}$, then sort the $m$ rows of $H$ lexicographically by $(c_{i,0}, c_{i,1}, c_{i,2})$, defining permutation $\sigma$ (`new_index` $= \sigma^{-1}(i_{\mathrm{old}})$). Remap each secret block $V_b \leftarrow \sigma^{-1}(S_b)$ and sort each $V_b$ in ascending row order.

### Explicit Derivation of the 4-Cycle Poisson Compensation Rate

In an unplanted random $(d, c)$-biregular configuration model on $m$ rows and $n$ columns ($m d = n c$) [@mckay2004], consider a fixed row $i \in [m]$ and count the expected number $\mu_{\mathrm{bg}}(i)$ of 4-cycles in $G(H)$ passing through $i$ (equivalently, unordered pairs of distinct columns $\{u_1, u_2\}$ contained in row $i$ that are simultaneously shared by another row $j \neq i$):

1. Row $i$ has $d$ distinct columns, yielding $\binom{d}{2} = \frac{d(d-1)}{2}$ unordered column pairs $\{u_1, u_2\}$.
2. Column $u_1$ has degree $c$, so besides its stub to row $i$ it connects to $c - 1$ other row stubs belonging to rows $j \neq i$.
3. Fix one such neighbor row $j$. Having used $1$ of its $d$ stubs to connect to $u_1$, row $j$ has $d - 1$ remaining row stubs. In the uniform stub matching on the remaining $m d - 1 = m d(1 - O(1/m))$ half-edges, column $u_2$ holds $c - 1$ remaining stubs (excluding its stub to row $i$). Thus, to leading order $O(1/m)$, row $j$ also connects to $u_2$ with probability $\frac{(d - 1)(c - 1)}{m d}$.

Multiplying the three factors and canceling $d > 0$ between numerator and denominator gives the leading-order background 4-cycle expectation per row:

$$
\begin{aligned}
\mu_{\mathrm{bg}}(i)
  &= \binom{d}{2} (c - 1) \frac{(d - 1)(c - 1)}{m d} \\
  &= \frac{d (d - 1)}{2} \cdot \frac{(d - 1)(c - 1)^2}{m d} \\
  &= \frac{(d - 1)^2 (c - 1)^2}{2 m}.
\end{aligned}
$$ {#eq:bg-4cycle}

Now evaluate the corresponding ambient 4-cycle expectation $\mu_{\mathrm{pl,amb}}(i)$ for a row $i$ belonging to a simple girth-8 planted cubic host $G_{\mathrm{host}}$ on $k$ rows. Because $G_{\mathrm{host}}$ is simple and has girth $g \ge 8 > 2$, no two rows inside the planted block share two columns of $C_b$. Moreover, on every column $u \in C_b$ incident to row $i$, the planted block consumes **two** of the $c$ stubs of $u$ (connecting $u$ to row $i$ and to one unique host neighbor $i' \in V_b \setminus \{i\}$, where $i$ and $i'$ share no second column in $C_b$). Hence only $c - 2$ stubs on $u_1$ and $c - 2$ stubs on $u_2$ lead to external rows $j \notin V_b$ capable of closing an ambient 4-cycle on $\{u_1, u_2\}$:

$$
\begin{aligned}
\mu_{\mathrm{pl,amb}}(i)
  &= \binom{d}{2} (c - 2) \frac{(d - 1)(c - 2)}{m d} \\
  &= \frac{(d - 1)^2 (c - 2)^2}{2 m}.
\end{aligned}
$$ {#eq:pl-amb-4cycle}

Subtracting @eq:pl-amb-4cycle from @eq:bg-4cycle gives the expected per-row 4-cycle deficit of a simple planted row relative to a background row:

$$
\begin{aligned}
\Delta \mu(i)
  &= \mu_{\mathrm{bg}}(i) - \mu_{\mathrm{pl,amb}}(i) \\
  &= \frac{(d - 1)^2}{2 m} \Bigl((c - 1)^2 - (c - 2)^2\Bigr) \\
  &= \frac{(d - 1)^2}{2 m} \Bigl((c^2 - 2c + 1) - (c^2 - 4c + 4)\Bigr) \\
  &= \frac{(d - 1)^2 (2c - 3)}{2 m}.
\end{aligned}
$$ {#eq:deficit-4cycle}

Summing @eq:deficit-4cycle over all $k$ rows of the planted block yields a total row-incidence deficit of $k\,\Delta\mu(i) = \frac{k(d-1)^2(2c-3)}{2m}$. When `inject_matched_double_edges` converts one simple host edge into a parallel double edge between two host vertices $u, x \in [k]$, those two planted rows share the two columns assigned to the parallel pair, creating exactly one internal 4-cycle incident to **both** row $u$ and row $x$. Consequently, each injected double edge increases the sum $\sum_{r \in V_b} c_4(r)$ of 4-cycle counts across the $k$ rows of block $b$ by $+2$. Matching $\mathbb{E}[2 D_b] = k\,\Delta\mu(i)$ and dividing by $2 > 0$ yields the exact Poisson double-edge rate used by the Rust implementation:

$$
\lambda_{\mathrm{doubles}} = \frac{k\,\Delta\mu(i)}{2} = \frac{k (d - 1)^2 (2c - 3)}{4 m}.
$$ {#eq:lambda-doubles}

Counting the $d - 1$ remaining stubs on row $j$ gives $(d - 1)^2$ in place of $d(d - 1)$ and avoids a $1.5\times$ overestimate of $\lambda_{\mathrm{doubles}}$ at $d = 3$. At $d = 3, c = 12$, @eq:lambda-doubles simplifies to $\lambda_{\mathrm{doubles}} = \frac{21 k}{m}$, which equals $0.01289$ per block on `Preset::Ephemeral` ($k = 100, m = 162{,}912$) and $0.01162$ per block on `Preset::Static` ($k = 100, m = 180{,}712$). For Static256 the rate is $21 \cdot 196 / 885{,}464 \approx 0.004648$.

## Host Incidence-Matrix Left Kernels

Step 4 of $\mathcal{D}_{\mathrm{pk}}$ enforces that every planted cubic multigraph $G_{\mathrm{host}} = ([k], E)$ is both connected and non-bipartite *after* double-edge injection. Theorem 2 mirrors Computational Supplement Section S2 to prove why both halves of this guard are algebraically necessary and sufficient on each block: connectedness eliminates proper nonempty $\mathbb{F}_2$ sub-covers of weight $< k$, while non-bipartiteness eliminates nonzero real left-kernel vectors $w \in \mathbb{R}^k$ that would otherwise expose planted blocks to polynomial-time $\ell_1$ linear programming ($\min \|u\|_1$ s.t. $H^\top u = 0, u_{i_0} = 1$).

Following Computational Supplement Section S2, represent an undirected $k$-vertex, $E$-edge multigraph (allowing parallel edges) by an endpoint map $\mathrm{edges} : [E] \to [k] \times [k]$, writing $\mathrm{edges}(e) = (u_e, v_e)$. Over any semiring $R$, define its vertex-edge incidence matrix $B_R \in R^{k \times E}$ by

$$
(B_R)_{v, e} = \mathbf{1}_{\{v = u_e\}} + \mathbf{1}_{\{v = v_e\}} \in R \qquad (v \in [k],\; e \in [E]).
$$ {#eq:incidence-matrix}

Define the inductive predicate $\mathrm{Walk}(\mathrm{edges}, \ell, u, v)$ for $\ell \in \mathbb{N}$ and $u, v \in [k]$ by two constructors:

1. $\mathrm{nil}(u) : \mathrm{Walk}(\mathrm{edges}, 0, u, u)$ for every $u \in [k]$;
2. $\mathrm{step}(e, h_e, \mathrm{tail}) : \mathrm{Walk}(\mathrm{edges}, \ell + 1, u, z)$ whenever $e \in [E]$ satisfies $h_e : \mathrm{edges}(e) = (u, v) \lor \mathrm{edges}(e) = (v, u)$ and $\mathrm{tail} : \mathrm{Walk}(\mathrm{edges}, \ell, v, z)$.

~~~{=latex}
\begin{theorem}[Host Incidence-Matrix Left Kernels]
~~~

Let $\mathrm{edges} : [E] \to [k] \times [k]$ be any multigraph with incidence matrix $B_R$ defined by @eq:incidence-matrix.

(0) For every semiring $R$, row vector $w : [k] \to R$, and edge $e \in [E]$, $(w^\top B_R)_e = w(u_e) + w(v_e)$.

(a) ($\mathbb{F}_2$ Even-Subcover Minimality): Assume the multigraph is connected, meaning $\forall u, v \in [k],\; \exists \ell \in \mathbb{N},\; \mathrm{Walk}(\mathrm{edges}, \ell, u, v)$. Then every $w : [k] \to \mathbb{F}_2$ satisfying $w^\top B_{\mathbb{F}_2} = 0$ is constant ($w(u) = w(v)$ for all $u, v \in [k]$), and consequently

$$
w^\top B_{\mathbb{F}_2} = 0 \iff w = \mathbf{0} \;\lor\; w = \mathbf{1}.
$$ {#eq:f2-kernel-iff}

(b) (Real Left-Kernel Elimination): Assume the multigraph is connected and non-bipartite, meaning $\exists u \in [k],\; \exists \ell \in \mathbb{N},\; (\ell \bmod 2 = 1) \land \mathrm{Walk}(\mathrm{edges}, \ell, u, u)$. Then for every $w : [k] \to \mathbb{R}$, $w^\top B_{\mathbb{R}} = 0$ implies $w = \mathbf{0}$.

(c) (Sharp Bipartite Converse): Assume $k > 0$ and there exists a proper 2-coloring $c : [k] \to \{\mathrm{false}, \mathrm{true}\}$ such that $c(u_e) \neq c(v_e)$ for all $e \in [E]$. Define $w : [k] \to \mathbb{R}$ by $w(v) = 1$ if $c(v) = \mathrm{true}$ and $w(v) = -1$ if $c(v) = \mathrm{false}$. Then $w \neq \mathbf{0}$ and $w^\top B_{\mathbb{R}} = 0$.

~~~{=latex}
\end{theorem}
~~~

~~~{=latex}
\begin{proof}
~~~

We follow Computational Supplement Section S2 step by step.

*Part (0).* By the definition of vector-matrix multiplication and @eq:incidence-matrix, using left distributivity $w(v)(a + b) = w(v)a + w(v)b$ in the semiring $R$ and splitting the finite sum over $v \in [k]$,

$$
\begin{aligned}
(w^\top B_R)_e
  &= \sum_{v=0}^{k-1} w(v)\,\bigl(\mathbf{1}_{\{v = u_e\}} + \mathbf{1}_{\{v = v_e\}}\bigr) \\
  &= \sum_{v=0}^{k-1} w(v)\,\mathbf{1}_{\{v = u_e\}} + \sum_{v=0}^{k-1} w(v)\,\mathbf{1}_{\{v = v_e\}} \\
  &= w(u_e) + w(v_e),
\end{aligned}
$$

since $u_e, v_e \in [k]$ each match a unique index in the sum. Note that this holds even if $u_e = v_e$.

*Part (a).* First, let $A$ be any type and let $f : [k] \to A$ satisfy $f(u_e) = f(v_e)$ for every $e \in [E]$. We prove by induction on the derivation of $p : \mathrm{Walk}(\mathrm{edges}, \ell, u, z)$ that $f(u) = f(z)$:

- *Base case ($p = \mathrm{nil}(u)$, $\ell = 0$, $z = u$):* $f(u) = f(u)$ by reflexivity.
- *Inductive step ($p = \mathrm{step}(e, h_e, \mathrm{tail})$ from $u$ via $v$ to $z$ of length $\ell + 1$):* Assume the inductive hypothesis $f(v) = f(z)$ for $\mathrm{tail} : \mathrm{Walk}(\mathrm{edges}, \ell, v, z)$. From the edge hypothesis $f(u_e) = f(v_e)$, split on the disjunction $h_e$:
  1. Branch $\mathrm{edges}(e) = (u, v)$: Then $(u_e, v_e) = (u, v)$, so $f(u) = f(v)$. By transitivity with $f(v) = f(z)$, we obtain $f(u) = f(z)$.
  2. Branch $\mathrm{edges}(e) = (v, u)$: Then $(u_e, v_e) = (v, u)$, so $f(v) = f(u)$, whose symmetry gives $f(u) = f(v)$. By transitivity with $f(v) = f(z)$, we obtain $f(u) = f(z)$.

Now suppose $w : [k] \to \mathbb{F}_2$ satisfies $w^\top B_{\mathbb{F}_2} = 0$. Evaluating at any edge $e \in [E]$ and applying Part (0) gives $w(u_e) + w(v_e) = 0$ in $\mathbb{F}_2$. For all $(a, b) \in \mathbb{F}_2^2$, checking the four pairs shows $0 + 0 = 0$ ($0 = 0$), $0 + 1 = 1 \neq 0$, $1 + 0 = 1 \neq 0$, and $1 + 1 = 0$ ($1 = 1$), so $a + b = 0 \implies a = b$ in $\mathbb{F}_2$. Hence $w(u_e) = w(v_e)$ for all $e \in [E]$. For any $u, v \in [k]$, connectivity supplies $\ell \in \mathbb{N}$ and $p : \mathrm{Walk}(\mathrm{edges}, \ell, u, v)$, so equality along the walk gives $w(u) = w(v)$.

We now prove both directions of @eq:f2-kernel-iff:

- *Forward direction ($\implies$):* Assume $w^\top B_{\mathbb{F}_2} = 0$. Split on whether $k = 0$ or $k \neq 0$:
  1. Case $k = 0$: The domain $[0]$ is empty, so for every $i \in [0]$ vacuous elimination gives $w(i) = 0 = \mathbf{0}(i)$; hence $w = \mathbf{0}$.
  2. Case $k \neq 0$: Then $0 < k$, so $v_0 = 0 \in [k]$ is a valid vertex. By the constancy just proved, $w(i) = w(v_0)$ for every $i \in [k]$. Because $\mathbb{F}_2 = \{0, 1\}$, either $w(v_0) = 0$ or $w(v_0) = 1$: if $w(v_0) = 0$, then $\forall i \in [k],\; w(i) = w(v_0) = 0$, so $w = \mathbf{0}$; if $w(v_0) = 1$, then $\forall i \in [k],\; w(i) = w(v_0) = 1$, so $w = \mathbf{1}$.
- *Reverse direction ($\Longleftarrow$):* Split on $w = \mathbf{0}$ versus $w = \mathbf{1}$:
  1. Branch $w = \mathbf{0}$: For every $e \in [E]$, $(\mathbf{0}^\top B_{\mathbb{F}_2})_e = 0 + 0 = 0$.
  2. Branch $w = \mathbf{1}$: For every $e \in [E]$, Part (0) gives $(\mathbf{1}^\top B_{\mathbb{F}_2})_e = \mathbf{1}(u_e) + \mathbf{1}(v_e) = 1 + 1 = 0$ in $\mathbb{F}_2$. Thus $\mathbf{1}^\top B_{\mathbb{F}_2} = 0$.

*Part (b).* First, let $w : [k] \to \mathbb{R}$ satisfy $w(u_e) + w(v_e) = 0$ for all $e \in [E]$. We prove by induction on $p : \mathrm{Walk}(\mathrm{edges}, \ell, u, z)$ that

$$
w(u) = \begin{cases} w(z) & \text{if } \ell \bmod 2 = 0, \\ -w(z) & \text{if } \ell \bmod 2 \neq 0. \end{cases}
$$ {#eq:walk-alternates}

- *Base case ($p = \mathrm{nil}(u)$, $\ell = 0$, $z = u$):* Since $0 \bmod 2 = 0$, the right-hand side evaluates to $w(u)$, matching the left-hand side.
- *Inductive step ($p = \mathrm{step}(e, h_e, \mathrm{tail})$ from $u$ via $v$ to $z$ of length $\ell + 1$):* Assume @eq:walk-alternates holds for $\mathrm{tail} : \mathrm{Walk}(\mathrm{edges}, \ell, v, z)$. First establish $h_z : w(u) + w(v) = 0$ from $w(u_e) + w(v_e) = 0$ by splitting on $h_e$: if $\mathrm{edges}(e) = (u, v)$, substitution gives $w(u) + w(v) = 0$; if $\mathrm{edges}(e) = (v, u)$, substitution gives $w(v) + w(u) = 0$, and commutativity of addition in $\mathbb{R}$ gives $w(u) + w(v) = 0$. Next split on the parity of $\ell$:
  1. Subcase $\ell \bmod 2 = 0$: Then $(\ell + 1) \bmod 2 = 1 \neq 0$, so the target for length $\ell + 1$ is $w(u) = -w(z)$. Meanwhile, the inductive hypothesis at $\ell \bmod 2 = 0$ gives $w(v) = w(z)$, i.e., $w(v) - w(z) = 0$. Subtracting this from $w(u) + w(v) = 0$ gives

$$
w(u) + w(z) = \bigl(w(u) + w(v)\bigr) - \bigl(w(v) - w(z)\bigr) = 0 - 0 = 0,
$$

   whence $w(u) = -w(z)$.

  2. Subcase $\ell \bmod 2 \neq 0$: Since $\ell \in \mathbb{N}$, $\ell \bmod 2 = 1$, so $(\ell + 1) \bmod 2 = 0$, and the target for length $\ell + 1$ is $w(u) = w(z)$. Meanwhile, the inductive hypothesis at $\ell \bmod 2 \neq 0$ gives $w(v) = -w(z)$, i.e., $w(v) + w(z) = 0$. Subtracting this from $w(u) + w(v) = 0$ gives

$$
w(u) - w(z) = \bigl(w(u) + w(v)\bigr) - \bigl(w(v) + w(z)\bigr) = 0 - 0 = 0,
$$

   whence $w(u) = w(z)$. This completes the induction for @eq:walk-alternates.

Now assume $w^\top B_{\mathbb{R}} = 0$. By Part (0), $w(u_e) + w(v_e) = (w^\top B_{\mathbb{R}})_e = 0$ for every $e \in [E]$. Let $(u, \ell, h_{\mathrm{odd}}, C)$ witness the odd closed walk hypothesis, where $\ell \bmod 2 = 1 \neq 0$ and $C : \mathrm{Walk}(\mathrm{edges}, \ell, u, u)$. Applying @eq:walk-alternates to $C$ with $\ell \bmod 2 \neq 0$ gives $w(u) = -w(u)$. Adding $w(u)$ to both sides gives $2 w(u) = 0$, and dividing by $2 \neq 0$ in $\mathbb{R}$ gives $w(u) = 0$. Finally, for an arbitrary vertex $v \in [k]$, connectivity provides a walk $p : \mathrm{Walk}(\mathrm{edges}, \ell_v, v, u)$. Applying @eq:walk-alternates to $p$ and substituting $w(u) = 0$ yields $w(v) = w(u) = 0$ if $\ell_v \bmod 2 = 0$ and $w(v) = -w(u) = -0 = 0$ if $\ell_v \bmod 2 \neq 0$. Thus $w(v) = 0$ for all $v \in [k]$, so $w = \mathbf{0}$.

*Part (c).* Assume $0 < k$ and $c(u_e) \neq c(v_e)$ for all $e \in [E]$, and set $w(v) = 1$ if $c(v) = \mathrm{true}$ and $w(v) = -1$ if $c(v) = \mathrm{false}$.

1. *Proof that $w \neq \mathbf{0}$:* Suppose toward a contradiction that $w = \mathbf{0}$. Since $0 < k$, evaluating both functions at $v_0 = 0 \in [k]$ gives $w(0) = 0$. If $c(0) = \mathrm{true}$, then $w(0) = 1 = 0$, contradicting $1 \neq 0$ in $\mathbb{R}$; if $c(0) = \mathrm{false}$, then $w(0) = -1 = 0$, contradicting $-1 \neq 0$ in $\mathbb{R}$. Hence $w \neq \mathbf{0}$.
2. *Proof that $w^\top B_{\mathbb{R}} = 0$:* Fix any $e \in [E]$. By Part (0), $(w^\top B_{\mathbb{R}})_e = w(u_e) + w(v_e)$. Enumerating the four Boolean pairs $(c(u_e), c(v_e)) \in \{\mathrm{false}, \mathrm{true}\}^2$:
   - $(\mathrm{false}, \mathrm{false})$ and $(\mathrm{true}, \mathrm{true})$ contradict the proper-coloring hypothesis $c(u_e) \neq c(v_e)$;
   - $(\mathrm{false}, \mathrm{true})$ gives $w(u_e) + w(v_e) = (-1) + 1 = 0$;
   - $(\mathrm{true}, \mathrm{false})$ gives $w(u_e) + w(v_e) = 1 + (-1) = 0$.

Thus $(w^\top B_{\mathbb{R}})_e = 0$ for all $e \in [E]$, so $w^\top B_{\mathbb{R}} = 0$.

~~~{=latex}
\end{proof}
~~~

*(Connection to the public matrix $H$):* On block $b \in [L]$, the $k \times p$ submatrix of $H$ restricted to the $k$ rows $V_b$ and the $p = 3k/2$ columns $C_b$ is precisely the incidence matrix $B_R$ of the block's host multigraph (with zero entries outside $C_b$). By Theorem 2(0) and (a), $\mathbf{1}^\top B_{\mathbb{F}_2} = 0$ guarantees $(V H)_{b, \cdot} = 0$, while $\ker_{\mathbb{F}_2}^L(B_{\mathbb{F}_2}) = \{\mathbf{0}, \mathbf{1}\}$ guarantees no proper nonempty subset of $V_b$ forms an even cover. By Theorem 2(b) and (c), omitting the non-bipartiteness guard allows bipartite blocks that admit exact real cancellation $H^\top u = 0$. This occurred in $1/40$ unguarded blocks at $k = 24$.

## Sparse-Factored Message Injection and Mask Cancellation

Publishing a dense matrix $U \in \mathbb{F}_2^{m \times L}$ satisfying $VU = I_L$ would require $m L / 8$ bytes ($24.86\text{ MiB}$ for Ephemeral), while expanding a full $m \times L$ pseudorandom matrix from a seed on every cold encryption would stream $24.86\text{ MiB}$ of SHAKE-256 output per ciphertext. Isograph avoids both costs by factoring message injection directly into the $128$-dimensional payload subspace through a variable-parity sparse public expander $R_1 \in \mathbb{F}_2^{m \times t}$ ($t = 2L$, per-row weight $d_1 \in \{15, 16\}$, header field `d1 = 16`) and a solved binary matrix $\tilde{P} \in \mathbb{F}_2^{2L \times 128}$ (`40.00 KiB` for Ephemeral; `48.00 KiB` for Static):

1. Draw a 32-byte seed $r_{\mathrm{seed}}$ from $\mathcal{S}_{R_1}$. Expand $R_1 \in \mathbb{F}_2^{m \times 2L}$ via `R1Cursor` from $\mathrm{SHAKE256}(\mathrm{DOM}_{R_1\text{-exp}} \| r_{\mathrm{seed}})$ (`"Isograph GF2 R1 v2\x00"`): for each row $i \in [m]$, draw $d_1^{\max} - 1 = 15$ distinct columns from $[2L]$ via unbiased little-endian `u16` rejection sampling ($w < \lfloor 65{,}536 / (2L) \rfloor \cdot (2L)$) plus an independent $50\%$ coin for one additional distinct column, giving row weight $15$ or $16$ with equal probability (`4.97 MiB` expected SHAKE stream on Ephemeral, `5.46 MiB` on Static, and `28.05 MiB` on Static256). Using variable-parity row weights $\{15, 16\}$ rather than a fixed even weight such as $d_1 = 6$ eliminates the deterministic all-ones kernel vector $\mathbf{1}_{2L} \in \ker(R_1) \subseteq \ker(M)$ (proved in `Formal/Projection.lean`, `constant_weight_vr1_even_kernel`) and lifts the expected row density of $M = V R_1$ from $13.2\text{--}16.9\%$ to $27.4\text{--}35.2\%$, with $\approx 50\%$ odd-weight rows.
2. Form the projected $L \times 2L$ binary matrix $M = V R_1$ over $\mathbb{F}_2$ (`compute_vr1`). Using bit-packed 64-bit Gauss-Jordan elimination (`solve_underdetermined_gf2`), reduce $[M \mid G_{\mathrm{ECC}}]$ to reduced row echelon form over $\mathbb{F}_2$. If $\mathrm{rank}_{\mathbb{F}_2}(M) < L$, resample $r_{\mathrm{seed}}$ (up to $16$ tries; with $2L$ columns vs. $L$ rows, $\sim 27.4\text{--}35.2\%$ row density, and unbiased row parity, full row rank $L$ holds with overwhelming probability and passes $5/5$ audited keys per preset with $\mathbf{1}_{2L} \notin \ker(M)$). Otherwise let $\Pi \subset [2L]$ ($|\Pi| = L$) be the pivot columns and $F = [2L] \setminus \Pi$ ($|F| = L$) the free columns; sample $\tilde{P}_{F, \cdot} \in \mathbb{F}_2^{L \times 128}$ uniformly from $\mathcal{S}_{\mathrm{aff}}$ and set $\tilde{P}_{\Pi, \cdot} = G_{\mathrm{ECC,rref}} \oplus R_{\mathrm{free}} \tilde{P}_{F, \cdot}$, yielding a uniform draw from the affine solution space $\{\tilde{P} \in \mathbb{F}_2^{2L \times 128} : (V R_1)\tilde{P} = G_{\mathrm{ECC}}\}$.
3. To encrypt $\mu \in \mathbb{F}_2^{128}$ under seed $s_{\mathrm{enc}} \in \{0,1\}^{256}$ (`"Isograph Encrypt v2\x00"`), expand uniform $x \in \mathbb{F}_2^n$ and exact constant-weight noise $e \leftarrow \mathcal{S}_{m, w_{\mathrm{ct}}}$ via branchless backward Floyd/Sendrier $w_{\mathrm{ct}}$-subset sampling (`fixed_weight_words_ct`, using 192-bit multiply-shift draws, 6-step barrel-shift `ct_bit_u64`, and oblivious scatter), compute $y = \tilde{P}\mu \in \mathbb{F}_2^{2L}$ (or use the optional precomputed sender cache $T = R_1 \tilde{P} \in \mathbb{F}_2^{m \times 128}$), and output

$$
C = H x + (R_1 \tilde{P})\mu + e \in \mathbb{F}_2^m.
$$ {#eq:encrypt-eq}

The construction above shows the 128-bit payload case. For Static256 the same affine solve and injection use 256 payload columns in $\tilde{P}$ and $G_{\mathrm{ECC}}$. The mask-cancellation identity applies at either width.

~~~{=latex}
\begin{proposition}[Exact Mask Cancellation]
~~~

Let $V \in \mathbb{F}_2^{L \times m}$, $H \in \mathbb{F}_2^{m \times n}$, $R_1 \in \mathbb{F}_2^{m \times t}$, $\tilde{P} \in \mathbb{F}_2^{t \times d_{\mathrm{msg}}}$, and $G_{\mathrm{ECC}} \in \mathbb{F}_2^{L \times d_{\mathrm{msg}}}$ satisfy $V H = 0$ and $V (R_1 \tilde{P}) = G_{\mathrm{ECC}}$ over $\mathbb{F}_2$. Then for all $x \in \mathbb{F}_2^n$, $\mu \in \mathbb{F}_2^{d_{\mathrm{msg}}}$, and $e \in \mathbb{F}_2^m$,

$$
V\bigl(H x + (R_1 \tilde{P})\mu + e\bigr) = G_{\mathrm{ECC}} \mu + V e.
$$ {#eq:mask-cancel}

~~~{=latex}
\end{proposition}
~~~

~~~{=latex}
\begin{proof}
~~~

Following the formal proof in Computational Supplement Section S3, we apply left distributivity of matrix-vector multiplication over vector addition, associativity of matrix-matrix and matrix-vector multiplication, the hypotheses $V H = 0$ and $V(R_1 \tilde{P}) = G_{\mathrm{ECC}}$, multiplication by the zero matrix, and the additive identity $0 + z = z$ in $\mathbb{F}_2^L$:

$$
\begin{aligned}
V\bigl(\bigl(H x + (R_1 \tilde{P})\mu\bigr) + e\bigr)
  &= V\bigl(H x + (R_1 \tilde{P})\mu\bigr) + V e \\
  &= V(H x) + V\bigl((R_1 \tilde{P})\mu\bigr) + V e \\
  &= (V H) x + \bigl(V (R_1 \tilde{P})\bigr) \mu + V e \\
  &= 0 \cdot x + G_{\mathrm{ECC}} \mu + V e \\
  &= 0 + G_{\mathrm{ECC}} \mu + V e \\
  &= G_{\mathrm{ECC}} \mu + V e.
\end{aligned}
$$

~~~{=latex}
\end{proof}
~~~

## Concatenated RM(1,5)-RS Codec, $\mathbb{F}_{64}$ Algebra, and DFR {#sec:codec}

A 16-byte (128-bit) payload $\mu$ is partitioned big-endian into $22$ six-bit symbols in $\mathbb{F}_{64}$, with the first 21 symbols carrying 126 payload bits. The 22nd symbol carries the final 2 payload bits in its two most significant bits and 4 zero padding bits in its four least significant bits ($128 + 4 = 132 = 22 \times 6$, checked by `pad_ok` on decoding). An outer systematic Reed-Solomon code $\mathrm{RS}(n_{\mathrm{out}}, 22)$ over $\mathbb{F}_{64} = \mathbb{F}_2[X]/(X^6 + X + 1)$ (`prim = 0x43`, first consecutive root $0$, primitive root $\theta = X \bmod (X^6 + X + 1)$) appends $n_{\mathrm{sym}} = n_{\mathrm{out}} - 22$ parity symbols ($n_{\mathrm{out}} = 40, n_{\mathrm{sym}} = 18$ for Ephemeral; $n_{\mathrm{out}} = 48, n_{\mathrm{sym}} = 26$ for Static). Each 6-bit symbol $s = \sum_{j=0}^{5} s_j 2^j \in [64]$ is then mapped by the inner $[32, 6, 16]_2$ first-order Reed-Muller code $\mathrm{RM}(1,5)$ to the 32-bit affine evaluation vector

$$
\mathrm{RM}(s)_u = s_5 \oplus \bigoplus_{j=0}^{4} s_j u_j \in \mathbb{F}_2 \qquad \text{for } u = \sum_{j=0}^{4} u_j 2^j \in [32],
$$ {#eq:rm-codeword}

producing $L = 32 n_{\mathrm{out}}$ binary codeword bits. Because symbol packing, systematic $\mathrm{RS}$ encoding over characteristic $2$, and @eq:rm-codeword are all $\mathbb{F}_2$-linear maps sending $0 \in \mathbb{F}_2^{128}$ to $0 \in \mathbb{F}_2^L$, their composition equals $G_{\mathrm{ECC}} \mu$ for a unique matrix $G_{\mathrm{ECC}} \in \mathbb{F}_2^{L \times 128}$ (`generator_matrix_for`).

### Finite-Field Algebra and Constant-Time Equivalence in $\mathbb{F}_{64}$

Proposition 2 mirrors Computational Supplement Section S6 to prove from first principles (without lookup tables) that $P(X) = X^6 + X + 1 \in \mathbb{F}_2[X]$ is irreducible and that the branchless byte operations `xtime`, `gfMulCt`, and `gfInvCt` in the Rust decoder implement exact field arithmetic in $\mathbb{F}_2[X]/(X^6 + X + 1)$.

For $x, y \in \mathrm{UInt8}$, the Rust decoder and Computational Supplement Section S6 define the following operations.

- $\mathrm{ctMaskU8}(b) = (0 - (b \mathbin{\&} 1)) \bmod 256$, which equals $0\mathrm{x00}$ when $b_0 = 0$ and $0\mathrm{xFF}$ when $b_0 = 1$;
- $\mathrm{xtime}(x) = \bigl((x \ll 1) \oplus (0\mathrm{x43} \mathbin{\&} \mathrm{ctMaskU8}(x \gg 5))\bigr) \mathbin{\&} 0\mathrm{x3F}$;
- $\mathrm{gfMulCt}(x, y)$: six unrolled shift-and-XOR accumulator rounds setting $a_0 = x \mathbin{\&} \mathrm{ctMaskU8}(y)$, and for $r = 1, \dots, 5$ updating $x_r = \mathrm{xtime}(x_{r-1})$, $y_r = y_{r-1} \gg 1$, and $a_r = a_{r-1} \oplus (x_r \mathbin{\&} \mathrm{ctMaskU8}(y_r))$, returning $a_5$;
- $\mathrm{gfInvCt}(x)$: squaring chain $x_2 = \mathrm{gfMulCt}(x, x)$, $x_4 = \mathrm{gfMulCt}(x_2, x_2)$, $x_8 = \mathrm{gfMulCt}(x_4, x_4)$, $x_{16} = \mathrm{gfMulCt}(x_8, x_8)$, $x_{32} = \mathrm{gfMulCt}(x_{16}, x_{16})$. The return value is

$$
\mathrm{gfInvCt}(x) = \mathrm{gfMulCt}(\mathrm{gfMulCt}(\mathrm{gfMulCt}(\mathrm{gfMulCt}(x_2, x_4), x_8), x_{16}), x_{32}).
$$

Let $\mathrm{GF64Quot} = \mathbb{F}_2[X]/(P(X))$ with canonical root $\theta = X + (P(X))$, let $\mathrm{GF64Bits} = [64]$ embedded into $\mathrm{UInt8}$ via $\mathrm{gf64Byte}$, and define $\mathrm{encodeByte} : \mathrm{UInt8} \to \mathrm{GF64Quot}$ by mapping the low six bits $(x_0, \dots, x_5) \in \mathbb{F}_2^6$ of $x$ to $\sum_{i=0}^{5} x_i \theta^i$.

~~~{=latex}
\begin{proposition}[Irreducibility of $X^6 + X + 1$ and Bit-Exact $\mathbb{F}_{64}$ Isomorphism]
~~~

(a) The polynomial $P(X) = X^6 + X + 1 \in \mathbb{F}_2[X]$ is monic of degree $6$ and irreducible over $\mathbb{F}_2$; hence $(P(X))$ is a maximal ideal and $\mathrm{GF64Quot} = \mathbb{F}_2[X]/(X^6 + X + 1)$ is a field.

(b) For all $x, y \in \mathrm{UInt8}$,

$$
\begin{aligned}
\mathrm{encodeByte}(\mathrm{xtime}(x)) &= \mathrm{encodeByte}(x)\cdot\theta, \\
\mathrm{encodeByte}(\mathrm{gfMulCt}(x, y)) &= \mathrm{encodeByte}(x)\cdot\mathrm{encodeByte}(y).
\end{aligned}
$$

Restricting to $\mathrm{GF64Bits} = [64]$ induces a ring isomorphism $\mathrm{gf64Equiv} : \mathrm{GF64Bits} \xrightarrow{\sim} \mathrm{GF64Quot}$ under which field addition is bitwise XOR, field multiplication is $\mathrm{gfMulCt}$, and for every $x \in \mathrm{UInt8}$ with $x < 64$, $\mathrm{encodeByte}(\mathrm{gfInvCt}(x)) = (\mathrm{encodeByte}(x))^{-1}$ (with $0^{-1} = 0$ in Lean's totalized field inversion).

~~~{=latex}
\end{proposition}
~~~

~~~{=latex}
\begin{proof}
~~~

We reproduce the algebraic certificates and bit-vector reductions of Computational Supplement Section S6.

*Part (a).* Inspection of coefficients gives $\deg P = 6 > 0$ and leading coefficient $1$, so $P \neq 0$ and $P$ is not a unit in $\mathbb{F}_2[X]$. Since $|\mathbb{F}_2| = 2$ and $-g = g$ in characteristic $2$, $X^{2^d} - X = X^{2^d} + X$ in $\mathbb{F}_2[X]$. We first establish coprimality $\gcd(P(X), X^{2^d} + X) = 1$ for $d \in \{1, 2, 3\}$ by expanding the three explicit Bézout witnesses $(u_d, v_d)$ reproduced in Computational Supplement Section S6 and reducing modulo $2$ ($2 = 0$ in $\mathbb{F}_2$):

1. *Case $d = 1$ ($X^2 + X$):* Set $u_1(X) = 1$ and $v_1(X) = X^4 + X^3 + X^2 + X + 1$. Expanding over $\mathbb{F}_2[X]$:

$$
\begin{aligned}
u_1 P + v_1 (X^2 + X)
  &= (X^6 + X + 1) + (X^4 + X^3 + X^2 + X + 1)(X^2 + X) \\
  &= (X^6 + X + 1) + (X^6 + X^5 + X^4 + X^3 + X^2) \\
  &\quad + (X^5 + X^4 + X^3 + X^2 + X) \\
  &= (1 + 1)X^6 + (1 + 1)X^5 + (1 + 1)X^4 + (1 + 1)X^3 \\
  &\quad + (1 + 1)X^2 + (1 + 1)X + 1 \\
  &= 1.
\end{aligned}
$$

2. *Case $d = 2$ ($X^4 + X$):* Set $u_2(X) = X^3 + X^2 + 1$ and $v_2(X) = X^5 + X^4 + X + 1$. Expanding over $\mathbb{F}_2[X]$:

$$
\begin{aligned}
u_2 P &+ v_2 (X^4 + X) \\
  &= (X^3 + X^2 + 1)(X^6 + X + 1) + (X^5 + X^4 + X + 1)(X^4 + X) \\
  &= \bigl(X^9 + X^4 + X^3 + X^8 + X^3 + X^2 + X^6 + X + 1\bigr) \\
  &\quad + \bigl(X^9 + X^6 + X^8 + X^5 + X^5 + X^2 + X^4 + X\bigr) \\
  &= (1+1)X^9 + (1+1)X^8 + (1+1)X^6 + (1+1)X^5 + (1+1)X^4 \\
  &\quad + (1+1)X^3 + (1+1)X^2 + (1+1)X + 1 \\
  &= 1.
\end{aligned}
$$

3. *Case $d = 3$ ($X^8 + X$):* Set $u_3(X) = X^6 + X^4 + X^3 + X + 1$ and $v_3(X) = X^4 + X^2 + X$. Expanding over $\mathbb{F}_2[X]$:

$$
\begin{aligned}
u_3 P &+ v_3 (X^8 + X) \\
  &= (X^6 + X^4 + X^3 + X + 1)(X^6 + X + 1) + (X^4 + X^2 + X)(X^8 + X) \\
  &= \bigl(X^{12} + X^7 + X^6 + X^{10} + X^5 + X^4 + X^9 \\
  &\qquad + X^4 + X^3 + X^7 + X^2 + X + X^6 + X + 1\bigr) \\
  &\quad + \bigl(X^{12} + X^5 + X^{10} + X^3 + X^9 + X^2\bigr) \\
  &= (1+1)X^{12} + (1+1)X^{10} + (1+1)X^9 + (1+1)X^7 + (1+1)X^6 \\
  &\quad + (1+1)X^5 + (1+1)X^4 + (1+1)X^3 + (1+1)X^2 + (1+1)X + 1 \\
  &= 1.
\end{aligned}
$$

Now suppose $P = q r$ were a nontrivial factorization in $\mathbb{F}_2[X]$ with $\deg q \ge 1$ and $\deg r \ge 1$. If both $\deg q \ge 4$ and $\deg r \ge 4$, then $\deg(qr) = \deg q + \deg r \ge 8 > 6 = \deg P$ (since $q \neq 0$ and $r \neq 0$ over $\mathbb{F}_2[X]$), a contradiction; hence either $1 \le \deg q \le 3$ or $1 \le \deg r \le 3$. Let $g \in \{q, r\}$ denote whichever factor satisfies $1 \le \deg g \le \lfloor 6/2 \rfloor = 3$, so $g \mid P$. Every polynomial $g$ of degree $\deg g \ge 1$ over a field possesses an irreducible monic divisor $f \mid g$, and since $g \neq 0$, $1 \le \deg f \le \deg g \le 3$. By the characterization of finite-field Frobenius polynomials, $\deg f \mid \deg f$ implies $f \mid (X^{2^{\deg f}} - X) = X^{2^{\deg f}} + X$. Simultaneously, $f \mid g$ and $g \mid P$ imply $f \mid P$ by transitivity. Substituting $P = f h_1$ and $X^{2^{\deg f}} + X = f h_2$ into the Bézout identity $u_{\deg f} P + v_{\deg f}(X^{2^{\deg f}} + X) = 1$ gives $f\,(u_{\deg f} h_1 + v_{\deg f} h_2) = 1$, forcing $f$ to be a unit and contradicting irreducibility of $f$. Therefore $P$ is irreducible, $(P)$ is maximal, and $\mathrm{GF64Quot}$ is a field.

*Part (b).* In $\mathrm{GF64Quot}$, the canonical root $\theta$ satisfies $\theta^6 + \theta + 1 = 0$; since $\mathrm{GF64Quot}$ has characteristic $2$, adding $\theta + 1$ to both sides yields $\theta^6 = \theta + 1$. For any $x, y \in \mathrm{UInt8}$, bit $i$ of $x \oplus y$ is $x_i \oplus y_i = x_i + y_i \in \mathbb{F}_2$, so linearity gives $\mathrm{encodeByte}(x \oplus y) = \mathrm{encodeByte}(x) + \mathrm{encodeByte}(y)$. Next examine the low $6$ bits of $\mathrm{xtime}(x)$: shifting $x$ left by $1$ places $(0, x_0, x_1, x_2, x_3, x_4)$ in bit positions $(0, 1, 2, 3, 4, 5)$; when $x_5 = 1$, $\mathrm{ctMaskU8}(x \gg 5) = 0\mathrm{xFF}$, so XORing with $0\mathrm{x43} = 2^6 + 2^1 + 2^0$ and masking with $0\mathrm{x3F} = 2^6 - 1$ clears bit $6$ and XORs $x_5$ into bits $0$ and $1$. Consequently, the low six bits of $\mathrm{xtime}(x)$ are $(x_5,\; x_0 + x_5,\; x_1,\; x_2,\; x_3,\; x_4) \in \mathbb{F}_2^6$. Applying $\mathrm{encodeByte}$ and substituting $\theta + 1 = \theta^6$ gives

$$
\begin{aligned}
\mathrm{encodeByte}(\mathrm{xtime}(x))
  &= x_5 + (x_0 + x_5)\theta + x_1 \theta^2 + x_2 \theta^3 + x_3 \theta^4 + x_4 \theta^5 \\
  &= x_0 \theta + x_1 \theta^2 + x_2 \theta^3 + x_3 \theta^4 + x_4 \theta^5 + x_5(\theta + 1) \\
  &= x_0 \theta + x_1 \theta^2 + x_2 \theta^3 + x_3 \theta^4 + x_4 \theta^5 + x_5 \theta^6 \\
  &= \left(\sum_{i=0}^{5} x_i \theta^i\right) \theta = \mathrm{encodeByte}(x)\cdot\theta.
\end{aligned}
$$ {#eq:encode-xtime}

Next, for any $z, w \in \mathrm{UInt8}$, if $w_0 = 0$ then $\mathrm{ctMaskU8}(w) = 0$ so $z \mathbin{\&} \mathrm{ctMaskU8}(w) = 0$ and $\mathrm{encodeByte}(0) = 0 = \mathrm{encodeByte}(z)\cdot 0$; if $w_0 = 1$ then $\mathrm{ctMaskU8}(w) = 0\mathrm{xFF}$ so $z \mathbin{\&} 0\mathrm{xFF} = z$ and $\mathrm{encodeByte}(z) = \mathrm{encodeByte}(z)\cdot 1$. In both cases $\mathrm{encodeByte}(z \mathbin{\&} \mathrm{ctMaskU8}(w)) = \mathrm{encodeByte}(z) \cdot w_0$. Moreover, bit $0$ of $y \gg r$ equals $y_r$ for each $r \in \{0, 1, 2, 3, 4, 5\}$, and $r$-fold application of @eq:encode-xtime gives $\mathrm{encodeByte}(\mathrm{xtime}^r(x)) = \mathrm{encodeByte}(x)\cdot\theta^r$. Expanding the six unrolled XOR terms of $\mathrm{gfMulCt}(x, y)$ using the linearity of the encoding therefore yields:

$$
\begin{aligned}
\mathrm{encodeByte}\bigl(\mathrm{gfMulCt}(x, y)\bigr)
  &= \sum_{r=0}^{5} \mathrm{encodeByte}\!\bigl(\mathrm{xtime}^r(x) \mathbin{\&} \mathrm{ctMaskU8}(y \gg r)\bigr) \\
  &= \sum_{r=0}^{5} \bigl(\mathrm{encodeByte}(x)\cdot\theta^r\bigr)\,y_r \\
  &= \mathrm{encodeByte}(x) \left(\sum_{r=0}^{5} y_r \theta^r\right) \\
  &= \mathrm{encodeByte}(x)\cdot\mathrm{encodeByte}(y).
\end{aligned}
$$ {#eq:encode-mul-ct}

On $\mathrm{GF64Bits} = [64]$, every element $x < 64$ has bits $6$ and $7$ equal to $0$, so the bit-extraction map $\mathrm{coeffs} : [64] \to ([6] \to \mathbb{F}_2)$ is injective; since $|[64]| = 64 = 2^6 = |[6] \to \mathbb{F}_2|$, $\mathrm{coeffs}$ is a bijection. Composing with the $\mathbb{F}_2$-power basis $\{1, \theta, \theta^2, \theta^3, \theta^4, \theta^5\}$ of $\mathrm{GF64Quot}$ gives the bijection $\mathrm{byteEquiv} : \mathrm{GF64Bits} \xrightarrow{\sim} \mathrm{GF64Quot}$ agreeing pointwise with $\mathrm{encodeByte} \circ \mathrm{gf64Byte}$. Because bitwise XOR and $\mathrm{gfMulCt}$ both preserve the range $[0, 64)$ and commute with $\mathrm{encodeByte}$, $\mathrm{byteEquiv}$ is a ring isomorphism.

Finally, let $x \in \mathrm{UInt8}$ satisfy $x < 64$, and let $\alpha = \mathrm{encodeByte}(x) \in \mathrm{GF64Quot}$. Repeated application of @eq:encode-mul-ct along the squaring chain of `gfInvCt` gives

$$
\begin{aligned}
\mathrm{encodeByte}(x_2) &= \alpha^2, \quad
\mathrm{encodeByte}(x_4) = (\alpha^2)^2 = \alpha^4, \quad
\mathrm{encodeByte}(x_8) = \alpha^8, \\
\mathrm{encodeByte}(x_{16}) &= \alpha^{16}, \quad
\mathrm{encodeByte}(x_{32}) = \alpha^{32},
\end{aligned}
$$

and multiplying the five powers yields

$$
\mathrm{encodeByte}(\mathrm{gfInvCt}(x)) = \alpha^2 \cdot \alpha^4 \cdot \alpha^8 \cdot \alpha^{16} \cdot \alpha^{32} = \alpha^{2 + 4 + 8 + 16 + 32} = \alpha^{62}.
$$

If $x = 0$, then $\alpha = 0$ and $\alpha^{62} = 0 = 0^{-1}$. If $1 \le x < 64$, injectivity of $\mathrm{byteEquiv}$ implies $\alpha \neq 0$, so $\alpha$ belongs to the multiplicative group $\mathrm{GF64Quot}^\times$ of order $|\mathrm{GF64Quot}| - 1 = 2^6 - 1 = 63$. By Lagrange's theorem, $\alpha^{63} = 1$, whence $\alpha \cdot \alpha^{62} = \alpha^{63} = 1$, proving $\mathrm{encodeByte}(\mathrm{gfInvCt}(x)) = \alpha^{-1}$.

~~~{=latex}
\end{proof}
~~~

### Exact $\mathrm{RM}(1,5)$-$\mathrm{RS}$ Error-Erasure Decoding Failure Probability

Because the $L = 32 n_{\mathrm{out}}$ rows of $V$ have pairwise disjoint supports of size $k$ inside $[m]$, for independent ciphertext noise $e \sim \mathrm{Bern}_\eta^m$ the $L$ projected noise bits $(V e)_0, \dots, (V e)_{L-1}$ are mutually independent Bernoulli random variables, each having crossover probability $p = \frac{1 - (1 - 2\eta)^k}{2}$ by Lemma 1(d).

In $\mathrm{RM}(1,5)$ (@eq:rm-codeword), the $64$ codewords consist of $0 \in \mathbb{F}_2^{32}$ (weight $0$), its complement $\mathbf{1} \in \mathbb{F}_2^{32}$ (weight $32$), and $62$ non-constant affine linear functions, each balanced with weight $16$. Thus the exact weight enumerator of $\mathrm{RM}(1,5)$ is $(A_0, A_{16}, A_{32}) = (1, 62, 1)$ with $A_d = 0$ for all other $d$. Since minimum distance is $d_{\min} = 16$, closed Hamming balls of erasure radius $R = 7 < 16/2$ around the $64$ codewords are pairwise disjoint: for distinct codewords $c \neq c'$, $\mathrm{wt}(z \oplus c) \le 7$ and $\mathrm{wt}(z \oplus c') \le 7$ would imply $\mathrm{wt}(c \oplus c') \le \mathrm{wt}(z \oplus c) + \mathrm{wt}(z \oplus c') \le 14 < 16$, a contradiction. Furthermore, for any transmitted codeword $c^\star \in \mathrm{RM}(1,5)$ and channel noise $z \sim \mathrm{Bern}_p^{32}$, the received block is $r = c^\star \oplus z$, and for every $c \in \mathrm{RM}(1,5)$ we have $\mathrm{wt}(r \oplus c) = \mathrm{wt}((c^\star \oplus z) \oplus c) = \mathrm{wt}(z \oplus (c \oplus c^\star))$; because coset translation $c \mapsto c \oplus c^\star$ is a bijection on the linear code $\mathrm{RM}(1,5)$ mapping $c^\star \mapsto 0$ and $\mathrm{RM}(1,5) \setminus \{c^\star\} \xrightarrow{\sim} \mathrm{RM}(1,5) \setminus \{0\}$, the exact probabilities of recovering $c^\star$, decoding to $c \neq c^\star$, or erasing equal those for $c^\star = 0$ under $z \sim \mathrm{Bern}_p^{32}$:

1. **Correct symbol ($P_{\mathrm{ok}}$):** `rm_decode` recovers symbol $0$ at distance $\le 7$ if and only if $\mathrm{wt}(z) \le 7$, which occurs with probability

$$
P_{\mathrm{ok}}(p) = \sum_{w=0}^{7} \binom{32}{w} p^w (1 - p)^{32 - w}.
$$ {#eq:rm-pok}

2. **Undetected symbol error ($P_{\mathrm{err}}$):** `rm_decode` outputs a wrong non-erased symbol $c \in \mathrm{RM}(1,5) \setminus \{0\}$ of weight $d_c \in \{16, 32\}$ if and only if $\mathrm{wt}(z \oplus c) \le 7$. Let $j = |\mathrm{supp}(z) \cap \mathrm{supp}(c)|$ be the overlap of $z$ (of total weight $w = \mathrm{wt}(z)$) with $\mathrm{supp}(c)$. Then $z$ has $j$ ones inside $\mathrm{supp}(c)$ (of size $d_c$) and $w - j$ ones outside $\mathrm{supp}(c)$ (of size $32 - d_c$), requiring $\max(0, w - (32 - d_c)) \le j \le \min(d_c, w)$, and the Hamming distance to $c$ is $(d_c - j) + (w - j) = d_c + w - 2j$. Summing over the disjoint radius-7 balls around all $63$ nonzero codewords gives

$$
P_{\mathrm{err}}(p) = \sum_{w=0}^{32} p^w (1 - p)^{32 - w} \sum_{(d_c, A_{d_c}) \in \{(16, 62),\,(32, 1)\}} A_{d_c} \sum_{\substack{j = \max(0,\,w - 32 + d_c) \\ d_c + w - 2j \le 7}}^{\min(d_c, w)} \binom{d_c}{j} \binom{32 - d_c}{w - j}.
$$ {#eq:rm-perr}

3. **Declared symbol erasure ($P_{\mathrm{erase}}$):** Every remaining error pattern $z \in \mathbb{F}_2^{32}$ lies at distance $\ge 8$ from all $64$ codewords and is flagged as an erasure (`distance > 7`), so by disjointness and completeness of the three events,

$$
P_{\mathrm{erase}}(p) = 1 - P_{\mathrm{ok}}(p) - P_{\mathrm{err}}(p).
$$ {#eq:rm-perase}

The $n_{\mathrm{out}}$ inner blocks partition the $32 n_{\mathrm{out}}$ independent projected coordinates of a single codec block. The counts $(E_{\mathrm{sym}}, S_{\mathrm{sym}}, n_{\mathrm{out}} - E_{\mathrm{sym}} - S_{\mathrm{sym}})$ of wrong, erased, and correct symbols follow a trinomial distribution $\mathrm{Trinomial}(n_{\mathrm{out}};\, P_{\mathrm{err}}(p), P_{\mathrm{erase}}(p), P_{\mathrm{ok}}(p))$. An outer $\mathrm{RS}(n_{\mathrm{out}}, 22)$ code over $\mathbb{F}_{64}$ ($n_{\mathrm{out}} \le 63$) has minimum distance $n_{\mathrm{sym}} + 1$ and uniquely recovers the codeword whenever $2 E_{\mathrm{sym}} + S_{\mathrm{sym}} \le n_{\mathrm{sym}}$. Summing the exact trinomial tail over all $(a, b)$ with $0 \le a \le n_{\mathrm{out}}$, $0 \le b \le n_{\mathrm{out}} - a$, and $2a + b \ge n_{\mathrm{sym}} + 1$ (equivalently $b \ge \max(0, n_{\mathrm{sym}} + 1 - 2a)$) yields the exact block decoding failure rate:

$$
\mathrm{DFR}(n_{\mathrm{out}}, k, \eta) = \sum_{a=0}^{n_{\mathrm{out}}} \sum_{b = \max(0,\,n_{\mathrm{sym}} + 1 - 2a)}^{n_{\mathrm{out}} - a} \binom{n_{\mathrm{out}}}{a} \binom{n_{\mathrm{out}} - a}{b} P_{\mathrm{err}}(p)^a \, P_{\mathrm{erase}}(p)^b \, P_{\mathrm{ok}}(p)^{n_{\mathrm{out}} - a - b}.
$$ {#eq:dfr-exact}

Evaluating @eq:piling-up and @eq:rm-pok through @eq:dfr-exact gives the exact i.i.d. Bernoulli block failure rate $\mathrm{DFR}_{\mathrm{Bern}}(n_{\mathrm{out}}, k, \eta)$ (and $\mathrm{DFR}_{\mathrm{dual}}(\eta) = D(2 - D)$ for Static256's two disjoint $\mathrm{RS}(60,22)$ halves, which reuse the $\mathbb{F}_{64}$ arithmetic verified in `Formal/FieldCT.lean`). Under Isograph v0.7's constant-weight noise $e \leftarrow \mathcal{S}_{m, w_{\mathrm{ct}}}$, conditioning a tilted $\mathrm{Bern}_\eta^m$ distribution on the event $\{\mathrm{wt}(e) = w_{\mathrm{ct}}\}$ yields the exact upper bound formalized in `Formal/Projection.lean` (`fixed_weight_tilted_dfr_bound`):

$$
\mathrm{DFR}_{\mathrm{fixed}}(w_{\mathrm{ct}}) \le \inf_{\eta \in (0, 1/2)} \frac{\mathrm{DFR}_{\mathrm{Bern}}(n_{\mathrm{out}}, k, \eta)}{\binom{m}{w_{\mathrm{ct}}} \eta^{w_{\mathrm{ct}}} (1 - \eta)^{m - w_{\mathrm{ct}}}}.
$$ {#eq:dfr-tilted}

Because the $L$ checks are pairwise disjoint and total ciphertext noise weight is fixed at $w_{\mathrm{ct}}$, negative association makes the exact tilted bound @eq:dfr-tilted $9.05\text{--}21.14$ bits tighter than an i.i.d. hypergeometric-marginal proxy while eliminating offline noise-weight boosting (`FFP-NK` weight inflation) completely. Evaluating @eq:dfr-tilted at the frozen v0.7 presets gives:

- **`Preset::Ephemeral`** ($k = 100$, $m = 162{,}912$, $w_{\mathrm{ct}} = 282$, $n_{\mathrm{out}} = 40$, $n_{\mathrm{sym}} = 18$): optimal tilting parameter $\eta^\star = 0.00124387$ ($\eta^\star / (w_{\mathrm{ct}}/m) = 0.719$), hypergeometric marginal $p_{\mathrm{hyp}} = 0.146601$, and $\log_2 \mathrm{DFR}_{\mathrm{fixed}} \le -40.0006 < -40$ ($9.05$ bits tighter than the i.i.d. marginal proxy $-30.95$).
- **`Preset::Static`** ($k = 100$, $m = 180{,}712$, $w_{\mathrm{ct}} = 327$, $n_{\mathrm{out}} = 48$, $n_{\mathrm{sym}} = 26$): optimal tilting parameter $\eta^\star = 0.00118630$ ($\eta^\star / (w_{\mathrm{ct}}/m) = 0.656$), $p_{\mathrm{hyp}} = 0.152123$, and $\log_2 \mathrm{DFR}_{\mathrm{fixed}} \le -64.1887 < -64$ ($19.75$ bits tighter than the i.i.d. marginal proxy $-44.44$).
- **`Preset::Static256`** ($k = 196$, $m = 885{,}464$, $w_{\mathrm{ct}} = 682$, dual $\mathrm{RS}(60,22)$ with $n_{\mathrm{sym}} = 38$ per half): optimal tilting parameter $\eta^\star = 0.00058862$ ($\eta^\star / (w_{\mathrm{ct}}/m) = 0.764$), $p_{\mathrm{hyp}} = 0.130414$, and $\log_2 \mathrm{DFR}_{\mathrm{fixed}} \le -128.1383 < -128$ ($21.14$ bits tighter than the i.i.d. marginal proxy $-107.00$).

~~~{=latex}
\begin{corollary}[Exact decoding failure and worst-case correctness]
~~~

Fix any valid keypair of a frozen preset, payload $\mu$, and mask $x$. Let $S$ and $E$ be the erased and erroneous non-erased RS positions induced by $Ve$ in one codec block. The decoder returns the transmitted payload with a valid mask if and only if $2|E|+|S|\le n_{\mathrm{sym}}$. For Static256 the test must pass in both halves, each with $n_{\mathrm{sym}}=38$. For exact constant-weight raw noise $e \leftarrow \mathcal{S}_{m, w_{\mathrm{ct}}}$, the failure probability $\delta_{\mathrm{fixed}}(w_{\mathrm{ct}})$ is identical for every valid keypair and payload, so $\delta_{\mathrm{wc}} = \delta_{\mathrm{fixed}}(w_{\mathrm{ct}})$, and satisfies the tilted-Bernoulli upper bound @eq:dfr-tilted (with single-block rate @eq:dfr-exact and dual-block rate $D(2-D)$). Moreover, for the 192-bit multiply-shift backward Floyd sampler `fixed_weight_words_ct`, the total variation distance to exact $\mathcal{S}_{m, w_{\mathrm{ct}}}$ is at most $w_{\mathrm{ct}} m / 2^{192} < 2^{-162}$ (`Formal/FixedWeight.lean`, `floyd_mulShift192_tv_le`).

~~~{=latex}
\end{corollary}
~~~

~~~{=latex}
\begin{proof}
~~~

By Proposition 1 the received projected word is the transmitted word plus $Ve$. Translating each inner block by its transmitted codeword permutes the radius-7 balls of the linear RM code. These balls are disjoint because the minimum distance is 16 (`Formal/RMCodec.lean`, `rm_balls_disjoint`). Outside the balls the decoder erases the symbol, irrespective of any tie. Inside a ball, the symbol is wrong precisely when the ball's center after translation is nonzero. Thus $S$ and $E$ depend only on $Ve$.

Write $r=n_{\mathrm{sym}}$, $s=|S|$, and $a=|E|$. With erasures zeroed, the syndromes have the form $S_j=\sum_i b_i X_i^j$, with discrepancy $b_i$ at position $i$ and distinct nonzero locations $X_i=\alpha^{n_{\mathrm{out}}-1-i}$. Each erasure step replaces $S_j$ by $S_{j+1}+X_\ell S_j$ for an erased location $\ell$. This removes its contribution and multiplies each surviving coefficient by the nonzero $X_i+X_\ell$. If $2a+s\le r$, the active Berlekamp-Massey steps use $r-s\ge 2a$ modified syndromes. The sequence of $a$ distinct exponentials with nonzero coefficients has minimal recurrence of degree $a$: the equations on the first $a$ shifts reduce by a nonsingular Vandermonde matrix to requiring the recurrence polynomial to vanish at every error location. Thus the locator has inverse roots exactly at $E$. With no errors the locator is constant.

The decoder joins $S$ and $E$ to form $\Lambda(z)=\prod_{i\in S\cup E}(1-X_i z)$. The evaluator $\Omega(z)=\Lambda(z)\sum_{j\ge0}S_j z^j\bmod z^r$ has degree less than $a+s\le r$ when $a+s>0$; if there are no errata, the evaluator is zero. At each inverse location only its own discrepancy term survives. In characteristic two, $b_i=X_i\Omega(X_i^{-1})/\Lambda'(X_i^{-1})$, the implemented Forney update. The denominators are nonzero because the locations are distinct. The recovered word has zero syndromes and the original padding, and the root count and degree satisfy the distance check. The valid mask is therefore `0xFF`.

Conversely, a valid mask and the transmitted payload require the corrected RS word to equal the transmitted word: the padding check fixes all systematic data, and the syndrome check enforces RS membership. The decoder changes only erasures and flagged roots. Every wrong non-erased position therefore contributes to `found_errs`, and the two count checks imply $2a+s\le 2\deg(\Lambda_{\mathrm{err}})+s\le r$. The dual decoder combines the two masks by bitwise AND. These concrete Berlekamp-Massey, Chien, and Forney equivalences are formalized in `Formal/RSDecoder.lean` (`rsConcreteDecoder`, `berlekampMassey_spec`).

Because any two valid secret keys $V, V'$ consist of $L$ pairwise-disjoint weight-$k$ rows in $[m]$, there exists a coordinate permutation of $[m]$ mapping $V$ to $V'$, under which the uniform sphere $\mathcal{S}_{m, w_{\mathrm{ct}}}$ is invariant; hence $\delta_{\mathrm{wc}} = \delta_{\mathrm{fixed}}(w_{\mathrm{ct}})$ is independent of both keypair and payload. For any $\eta \in (0, 1/2)$, conditioning $e \sim \mathrm{Bern}_\eta^m$ on the event $W = \{\mathrm{wt}(e) = w_{\mathrm{ct}}\}$ recovers the uniform distribution on $\mathcal{S}_{m, w_{\mathrm{ct}}}$, so $\Pr_{\mathcal{S}_{m, w_{\mathrm{ct}}}}[\mathsf{Fail}(Ve)] = \Pr_{\mathrm{Bern}_\eta^m}[\mathsf{Fail}(Ve) \mid W] \le \Pr_{\mathrm{Bern}_\eta^m}[\mathsf{Fail}(Ve)] / \Pr_{\mathrm{Bern}_\eta^m}[W]$, yielding @eq:dfr-tilted (`Formal/Projection.lean`, `fixed_weight_tilted_dfr_bound`). Finally, `Formal/FixedWeight.lean` proves that `mulShift192` incurs per-step TV error at most $m / 2^{192}$ and composes over the $w_{\mathrm{ct}}$ backward Floyd steps to give `floyd_mulShift192_tv_le`.

~~~{=latex}
\end{proof}
~~~

## Wire Formats and Combinadic/Elias-Fano Bijectivity {#sec:wire}

Flat serialization of $H$ as $3m$ sixteen-bit column indices would consume $6m$ bytes ($954.56\text{ KiB}$ on Ephemeral). Because the rows of $H$ are canonically sorted in lexicographic order, Isograph maps each strict triple $t = (c_0, c_1, c_2)$ ($0 \le c_0 < c_1 < c_2 < n$) to its lexicographic combinadic rank in $[U]$ where $U = \binom{n}{3}$, then packs the monotone sequence of $m$ ranks using fixed-length Elias-Fano coding [@fano1971; @elias1974], reducing the serialized graph to $557.42\text{ KiB}$ ($41.6\%$ smaller on $H$, and $39.9\%$ smaller on the full public key). Proposition 3 mirrors Computational Supplement Section S5 to prove exact bijectivity, strict monotonicity, binary-search unranking correctness, and Elias-Fano injectivity.

Define `StrictTriple(n)` $= \{(c_0, c_1, c_2) \in [n]^3 : c_0 < c_1 < c_2\}$ ordered lexicographically, and define the reflected dual combinadic map and lexicographic rank by

$$
\begin{aligned}
\mathrm{dual}_n(c_0, c_1, c_2) &= \binom{n - 1 - c_0}{3} + \binom{n - 1 - c_1}{2} + (n - 1 - c_2), \\
\mathrm{lexRank}_n(t) &= \binom{n}{3} - 1 - \mathrm{dual}_n(t).
\end{aligned}
$$ {#eq:lex-rank}

For any $m$-element sequence $r : [m] \to \mathbb{N}$ and low-bit width $\ell \in \mathbb{N}$, define the Elias-Fano upper bit position by

$$
\mathrm{efPos}_\ell(r)(i) = \left\lfloor \frac{r_i}{2^\ell} \right\rfloor + i \qquad (i \in [m]).
$$ {#eq:ef-pos}

~~~{=latex}
\begin{proposition}[Combinadic Ranking Bijection and Elias-Fano Injectivity]
~~~

(a) For all $x \in \mathbb{N}$ (with truncated natural subtraction $x -_{\mathbb{N}} j = \max(0, x - j)$), $\lfloor x(x -_{\mathbb{N}} 1)/2 \rfloor = \binom{x}{2}$ and $\lfloor x(x -_{\mathbb{N}} 1)(x -_{\mathbb{N}} 2)/6 \rfloor = \binom{x}{3}$; and for all $a, b \in \mathbb{N}$, $\binom{b+1}{2} = \binom{b}{2} + b$ and $\binom{a+1}{3} = \binom{a}{3} + \binom{a}{2}$.

(b) For all $a, b, c \in \mathbb{N}$ with $c < b < a$, $\binom{a}{3} + \binom{b}{2} + c < \binom{a+1}{3}$. Consequently, for every $t \in \mathrm{StrictTriple}(n)$, $\mathrm{dual}_n(t) < \binom{n}{3}$ and $\mathrm{lexRank}_n(t) \in \bigl[\binom{n}{3}\bigr]$, and $\mathrm{lexRank}_n$ is strictly increasing in the lexicographic order on $\mathrm{StrictTriple}(n)$.

(c) Let $\mathrm{largestAtMost}(\mathrm{comb}, \tau, \mathrm{lo}, \mathrm{hi})$ be the upper-midpoint binary search setting $\mathrm{mid} = \mathrm{lo} + \lfloor(\mathrm{hi} - \mathrm{lo} + 1)/2\rfloor$ whenever $\mathrm{lo} < \mathrm{hi}$, recursing on $[\mathrm{mid}, \mathrm{hi}]$ if $\mathrm{comb}(\mathrm{mid}) \le \tau$ and on $[\mathrm{lo}, \mathrm{mid} - 1]$ otherwise, and returning $\mathrm{lo}$ when $\mathrm{lo} = \mathrm{hi}$. For any monotone $\mathrm{comb} : \mathbb{N} \to \mathbb{N}$ with $\mathrm{lo} \le \mathrm{hi}$ and $\mathrm{comb}(\mathrm{lo}) \le \tau$, its output $r^\star$ satisfies $\mathrm{lo} \le r^\star \le \mathrm{hi}$, $\mathrm{comb}(r^\star) \le \tau$, and $\forall j \in (r^\star, \mathrm{hi}],\; \tau < \mathrm{comb}(j)$. Using $\mathrm{largestAtMost}$ to invert $d = \binom{n}{3} - 1 - r$ yields $\mathrm{lexUnrank}_n : \bigl[\binom{n}{3}\bigr] \to \mathrm{StrictTriple}(n)$ satisfying $\mathrm{lexRank}_n(\mathrm{lexUnrank}_n(r)) = r$ and defining a two-sided bijection $\mathrm{lexRankEquiv}(n) : \mathrm{StrictTriple}(n) \xrightarrow{\sim} \bigl[\binom{n}{3}\bigr]$.

(d) Whenever $r : [m] \to \mathbb{N}$ is non-decreasing ($i \le j \implies r_i \le r_j$), $\mathrm{efPos}_\ell(r) : [m] \to \mathbb{N}$ is strictly increasing ($i < j \implies \mathrm{efPos}_\ell(r)(i) < \mathrm{efPos}_\ell(r)(j)$), and the Elias-Fano map $r \mapsto \bigl((r_i \bmod 2^\ell)_{i \in [m]},\; \mathrm{efPos}_\ell(r)\bigr)$ is injective on all sequences $r : [m] \to \mathbb{N}$.

~~~{=latex}
\end{proposition}
~~~

~~~{=latex}
\begin{proof}
~~~

Every step mirrors Computational Supplement Section S5.

*Part (a).* In $\mathbb{N}$, the falling-factorial identity $x^{\underline{k}} = k!\binom{x}{k}$ gives $x(x -_{\mathbb{N}} 1) = 2\binom{x}{2}$ at $k = 2$ and $x(x -_{\mathbb{N}} 1)(x -_{\mathbb{N}} 2) = 6\binom{x}{3}$ at $k = 3$; dividing by $2 > 0$ and $6 > 0$ gives the two identities in Part (a). Pascal's rule $\binom{m+1}{k+1} = \binom{m}{k} + \binom{m}{k+1}$ gives $\binom{b+1}{2} = \binom{b}{1} + \binom{b}{2} = b + \binom{b}{2} = \binom{b}{2} + b$ and $\binom{a+1}{3} = \binom{a}{2} + \binom{a}{3} = \binom{a}{3} + \binom{a}{2}$.

*Part (b).* Assume $c < b < a$ in $\mathbb{N}$. Since $b < a$ implies $b + 1 \le a$ in $\mathbb{N}$, monotonicity of $\binom{\cdot}{2}$ and Pascal's rule give

$$
\binom{b}{2} + b = \binom{b + 1}{2} \le \binom{a}{2}.
$$

Since $c < b$, adding $\binom{a}{3} + \binom{b}{2}$ gives $\binom{a}{3} + \binom{b}{2} + c < \binom{a}{3} + \binom{b}{2} + b \le \binom{a}{3} + \binom{a}{2} = \binom{a + 1}{3}$. For $t = (c_0, c_1, c_2) \in \mathrm{StrictTriple}(n)$, $0 \le c_0 < c_1 < c_2 \le n - 1$ reverses under $x \mapsto n - 1 - x$ to $n - 1 - c_2 < n - 1 - c_1 < n - 1 - c_0 \le n - 1$, so $(n - 1 - c_0) + 1 \le n$. Applying this binomial bound and monotonicity of $\binom{\cdot}{3}$ gives

$$
\mathrm{dual}_n(t) < \binom{(n - 1 - c_0) + 1}{3} \le \binom{n}{3},
$$

which bounds the dual rank, so $0 \le \binom{n}{3} - 1 - \mathrm{dual}_n(t) \le \binom{n}{3} - 1 < \binom{n}{3}$. Now let $s = (s_0, s_1, s_2) <_{\mathrm{lex}} t = (t_0, t_1, t_2)$ in $\mathrm{StrictTriple}(n)$. Because $\mathrm{dual}_n(s) < \binom{n}{3}$ and $\mathrm{dual}_n(t) < \binom{n}{3}$, we have $\mathrm{lexRank}_n(s) < \mathrm{lexRank}_n(t) \iff \mathrm{dual}_n(t) < \mathrm{dual}_n(s)$. Unfolding $<_{\mathrm{lex}}$ produces three exhaustive cases:

1. *Case $s_0 < t_0$:* Then $(n - 1 - t_0) + 1 \le n - 1 - s_0$. Combining the binomial bound for $t$ with monotonicity of $\binom{\cdot}{3}$ and non-negativity of the remaining terms of $\mathrm{dual}_n(s)$ gives

$$
\begin{aligned}
\mathrm{dual}_n(t)
  &< \binom{(n - 1 - t_0) + 1}{3} \le \binom{n - 1 - s_0}{3} \\
  &\le \binom{n - 1 - s_0}{3} + \binom{n - 1 - s_1}{2} + (n - 1 - s_2) = \mathrm{dual}_n(s).
\end{aligned}
$$

2. *Case $s_0 = t_0$ and $s_1 < t_1$:* Then $(n - 1 - t_1) + 1 \le n - 1 - s_1$, and $n - 1 - t_2 < n - 1 - t_1$ gives

$$
\begin{aligned}
\binom{n - 1 - t_1}{2} + (n - 1 - t_2)
  &< \binom{n - 1 - t_1}{2} + (n - 1 - t_1) = \binom{(n - 1 - t_1) + 1}{2} \\
  &\le \binom{n - 1 - s_1}{2} \le \binom{n - 1 - s_1}{2} + (n - 1 - s_2).
\end{aligned}
$$

   Adding $\binom{n - 1 - t_0}{3} = \binom{n - 1 - s_0}{3}$ to both sides yields $\mathrm{dual}_n(t) < \mathrm{dual}_n(s)$.

3. *Case $s_0 = t_0$, $s_1 = t_1$, and $s_2 < t_2$:* Then $n - 1 - t_2 < n - 1 - s_2$, and adding the identical $\binom{n - 1 - s_0}{3} + \binom{n - 1 - s_1}{2}$ terms yields $\mathrm{dual}_n(t) < \mathrm{dual}_n(s)$.

*Part (c).* First check termination and the postcondition of $\mathrm{largestAtMost}$ by strong induction on $\mathrm{hi} - \mathrm{lo} \in \mathbb{N}$:

- *Base case ($\neg(\mathrm{lo} < \mathrm{hi})$):* Combined with $\mathrm{lo} \le \mathrm{hi}$, we have $\mathrm{lo} = \mathrm{hi}$ and $r^\star = \mathrm{lo}$. Then $\mathrm{lo} \le r^\star \le \mathrm{hi}$, $\mathrm{comb}(r^\star) = \mathrm{comb}(\mathrm{lo}) \le \tau$ by hypothesis, and the range $r^\star < j \le \mathrm{hi}$ is empty.
- *Inductive step ($\mathrm{lo} < \mathrm{hi}$):* Since $\mathrm{hi} - \mathrm{lo} \ge 1$, the upper midpoint $\mathrm{mid} = \mathrm{lo} + \lfloor(\mathrm{hi} - \mathrm{lo} + 1)/2\rfloor$ satisfies $\mathrm{lo} + 1 \le \mathrm{mid} \le \mathrm{hi}$, so both recursive intervals $[\mathrm{mid}, \mathrm{hi}]$ (measure $\mathrm{hi} - \mathrm{mid} < \mathrm{hi} - \mathrm{lo}$) and $[\mathrm{lo}, \mathrm{mid} - 1]$ (measure $(\mathrm{mid} - 1) - \mathrm{lo} < \mathrm{hi} - \mathrm{lo}$) strictly decrease the termination measure:
  1. Branch $\mathrm{comb}(\mathrm{mid}) \le \tau$: Applying the inductive hypothesis on $[\mathrm{mid}, \mathrm{hi}]$ gives $\mathrm{mid} \le r^\star \le \mathrm{hi}$ (hence $\mathrm{lo} < \mathrm{mid} \le r^\star$), $\mathrm{comb}(r^\star) \le \tau$, and $\forall j \in (r^\star, \mathrm{hi}],\; \tau < \mathrm{comb}(j)$.
  2. Branch $\neg(\mathrm{comb}(\mathrm{mid}) \le \tau)$, i.e., $\tau < \mathrm{comb}(\mathrm{mid})$: Applying the inductive hypothesis on $[\mathrm{lo}, \mathrm{mid} - 1]$ (using $\mathrm{comb}(\mathrm{lo}) \le \tau$) gives $\mathrm{lo} \le r^\star \le \mathrm{mid} - 1 < \mathrm{hi}$, $\mathrm{comb}(r^\star) \le \tau$, and $\forall j \in (r^\star, \mathrm{mid} - 1],\; \tau < \mathrm{comb}(j)$. For any $j \in [\mathrm{mid}, \mathrm{hi}]$, monotonicity of $\mathrm{comb}$ gives $\tau < \mathrm{comb}(\mathrm{mid}) \le \mathrm{comb}(j)$, establishing $\tau < \mathrm{comb}(j)$ on all of $(r^\star, \mathrm{hi}]$.

Now let $r \in \bigl[\binom{n}{3}\bigr]$ and set $d = \binom{n}{3} - 1 - r < \binom{n}{3}$. Note $n \ge 3$ (since $n < 3 \implies \binom{n}{3} = 0$, contradicting $d < 0$). Run $a = \mathrm{largestAtMost}(\binom{\cdot}{3}, d, 2, n - 1)$ (valid since $2 \le n - 1$ and $\binom{2}{3} = 0 \le d$). By the binary search postcondition, $2 \le a \le n - 1$ and $\binom{a}{3} \le d$; furthermore $d < \binom{a+1}{3}$ (if $a + 1 \le n - 1$ by the upper-bound clause at $j = a + 1$, and if $a = n - 1$ because $a + 1 = n$ and $d < \binom{n}{3}$). Thus $\mathrm{rem}_1 = d - \binom{a}{3}$ satisfies $0 \le \mathrm{rem}_1 < \binom{a+1}{3} - \binom{a}{3} = \binom{a}{2}$ by Pascal's rule. Next run $b = \mathrm{largestAtMost}(\binom{\cdot}{2}, \mathrm{rem}_1, 1, a - 1)$ (valid since $1 \le a - 1$ and $\binom{1}{2} = 0 \le \mathrm{rem}_1$), obtaining $1 \le b \le a - 1$, $\binom{b}{2} \le \mathrm{rem}_1$, and $\mathrm{rem}_1 < \binom{b+1}{2}$ (by $j = b + 1$ if $b + 1 \le a - 1$, else $b + 1 = a$ and $\mathrm{rem}_1 < \binom{a}{2}$). Setting $c = \mathrm{rem}_1 - \binom{b}{2}$ gives $0 \le c < \binom{b+1}{2} - \binom{b}{2} = b$ by Pascal's rule. Hence $0 \le c < b < a \le n - 1$, so $t = (n - 1 - a,\, n - 1 - b,\, n - 1 - c) \in \mathrm{StrictTriple}(n)$, and since $n - 1 - (n - 1 - x) = x$ for $x \in \{a, b, c\}$,

$$
\mathrm{dual}_n(t) = \binom{a}{3} + \binom{b}{2} + c = \binom{a}{3} + \binom{b}{2} + \left(\mathrm{rem}_1 - \binom{b}{2}\right) = \binom{a}{3} + \left(d - \binom{a}{3}\right) = d,
$$

yielding $\mathrm{lexRank}_n(t) = \binom{n}{3} - 1 - d = \binom{n}{3} - 1 - \left(\binom{n}{3} - 1 - r\right) = r$. This proves right-invertibility $\mathrm{lexRank}_n \circ \mathrm{lexUnrank}_n = \mathrm{id}$. For left-invertibility on any $t \in \mathrm{StrictTriple}(n)$, setting $r = \mathrm{lexRank}_n(t)$ gives $\mathrm{lexRank}_n(\mathrm{lexUnrank}_n(r)) = r = \mathrm{lexRank}_n(t)$; since $\mathrm{lexRank}_n$ is strictly monotone by Part (b), it is injective, forcing $\mathrm{lexUnrank}_n(\mathrm{lexRank}_n(t)) = t$ and proving the bijection.

*Part (d).* Let $r : [m] \to \mathbb{N}$ be non-decreasing and let $0 \le i < j < m$. Then $i \le j$ gives $r_i \le r_j$, and monotonicity of floor division by $2^\ell > 0$ gives $\lfloor r_i / 2^\ell \rfloor \le \lfloor r_j / 2^\ell \rfloor$. Combining $\lfloor r_i / 2^\ell \rfloor \le \lfloor r_j / 2^\ell \rfloor$ with the strict index inequality $i < j$ yields

$$
\mathrm{efPos}_\ell(r)(i) = \left\lfloor \frac{r_i}{2^\ell} \right\rfloor + i < \left\lfloor \frac{r_j}{2^\ell} \right\rfloor + j = \mathrm{efPos}_\ell(r)(j),
$$

so no two $1$-bits in the upper Elias-Fano bitvector collide, even when ranks are equal. Finally, suppose two sequences $r, s : [m] \to \mathbb{N}$ have identical Elias-Fano images: for every $i \in [m]$, $r_i \bmod 2^\ell = s_i \bmod 2^\ell$ and $\lfloor r_i / 2^\ell \rfloor + i = \lfloor s_i / 2^\ell \rfloor + i$. Canceling $+i$ on the right gives $\lfloor r_i / 2^\ell \rfloor = \lfloor s_i / 2^\ell \rfloor$. Applying the Euclidean division identity $x = (x \bmod 2^\ell) + 2^\ell \lfloor x / 2^\ell \rfloor$ yields

$$
r_i = (r_i \bmod 2^\ell) + 2^\ell \left\lfloor \frac{r_i}{2^\ell} \right\rfloor = (s_i \bmod 2^\ell) + 2^\ell \left\lfloor \frac{s_i}{2^\ell} \right\rfloor = s_i
$$

for every $i \in [m]$, proving $r = s$.

~~~{=latex}
\end{proof}
~~~

### Exact Wire Layouts and Implicit-Rejection FO-KEM

For $(n, m)$ with $U = \binom{n}{3} > m$, `ef_layout` sets $\ell = \lfloor\log_2 \lfloor U / m \rfloor\rfloor$ (`26` bits on Ephemeral; `26` bits on Static; `30` bits on Static256), `low_bytes` $= \lceil m \ell / 8 \rceil$, $b_{\mathrm{up}}$ (`upper_bits`) $= \lfloor (U - 1) / 2^\ell \rfloor + m + 1$, and `upper_bytes` $= \lceil b_{\mathrm{up}} / 8 \rceil$. Strict canonical validation (`decode_ef_graph` and `unpack_bits`) rejects non-matching byte lengths, nonzero high-bit padding, popcount $\neq m$ in the upper vector, or any rank $\ge U$. The public-key versions, secret-key formats, and packed ciphertext have the following layouts:

- **`ISOG` v1 Public Key (`16 + 32 + 32 L + ef_graph_len(n, m)` bytes):** 4-byte ASCII magic `"ISOG"`, `u8` version `1`, `u8` maximum row-weight `d1 = 16` (legacy `d1 = 6` keys are rejected with `WireError::BadHeader`), little-endian `u16` $L$, `u32` $n$, `u32` $m$ (`16 B` header); 32-byte `r_seed`; $2L$ little-endian `u128` rows of $\tilde{P}$ (`32 L` B); and the Elias-Fano graph (`529,464 + 41,336 = 570,800 B` for Ephemeral, totaling **`611,808 B`**; `587,314 + 51,214 = 638,528 B` for Static, totaling **`687,728 B`**).
- **`ISOG` v2 public key (Static256):** The header remains 16 bytes and contains ASCII magic `"ISOG"`, version byte 2, maximum row-weight byte `16`, and little-endian fields $L$ (`u16`), $n$ (`u32`), and $m$ (`u32`). It is followed by the 32-byte seed, $2L$ rows of $\tilde{P}$ of 32 bytes each (two little-endian `u128` words), and the same Elias-Fano graph encoding. Version 2 supports `u32` column indices with $n \le 2{,}000{,}000$ (`MAX_COLUMNS`). The v1 limit remains $n \le 65{,}535$. The Static256 key length is $16 + 32 + 2L \cdot 32 + 3{,}641{,}641 = 3{,}887{,}449$ bytes.
- **`ISGS` v1 PKE Secret Key (`16 + 4 L k` bytes):** `"ISGS"`, `u8` version `1`, `u8` $k$, `u16` $L$, `u32` $n$, `u32` $m$ (`16 B` header), followed by $L k$ pairwise-distinct little-endian `u32` row indices in $[m]$ (`512,016 B` Ephemeral; `614,416 B` Static; `3,010,576 B` Static256).
- **`ISGK` v1 KEM Secret Key (`76 + |ISOG| + |ISGS|` bytes):** `"ISGK"`, `u8` version `1`, `u8` preset ID (`1`, `2`, or `3`), `u16` reserved `0` (`8 B`), 32-byte implicit-rejection secret $z$, 32-byte digest $h_{\mathrm{pk}} = \mathrm{SHAKE256}_{32}(\mathrm{pk})$ (`pk_hash`), `u32` $|\mathrm{pk}|$, followed by `ISOG` and `ISGS` (`1,123,900 B` Ephemeral; `1,302,220 B` Static; `6,898,101 B` Static256; `deserialize_kem_secret_key` verifies $\mathrm{SHAKE256}_{32}(\mathrm{pk}) = h_{\mathrm{pk}}$).
- **Ciphertext ($\lceil m / 8 \rceil$ bytes):** LSB-first bit-packed $C \in \mathbb{F}_2^m$ with cleared trailing bits (`20,364 B` Ephemeral; `22,589 B` Static; `110,683 B` Static256).

The implicit-rejection Fujisaki-Okamoto KEM uses null-terminated domain tags $\mathrm{DOM}_G =$ `"Isograph FO G v1\x00"`, $\mathrm{DOM}_H =$ `"Isograph FO H v1\x00"`, and $\mathrm{DOM}_J =$ `"Isograph FO J v1\x00"`:

1. **`keygen_kem(preset)`:** Expand $s_{\mathrm{pke}}$ and $z \in \{0,1\}^{256}$ from `Isograph KEM KeyGen PKE/Z v1\x00`, run $(\mathrm{pk}, \mathrm{sk}) \leftarrow \mathrm{KeyGen}_{\mathrm{PKE}}(\mathrm{preset}; s_{\mathrm{pke}})$ (`keygen_preset_seeded`), compute $h_{\mathrm{pk}} = \mathrm{SHAKE256}_{32}(\mathrm{pk})$, and return $(\mathrm{pk},\, \mathrm{sk}_{\mathrm{KEM}} = (\mathrm{preset}, \mathrm{pk}, \mathrm{sk}, h_{\mathrm{pk}}, z))$.
2. **`encaps(pk)`:** Sample a uniform payload $\mu$ of 128 bits for Ephemeral or Static and 256 bits for Static256. Set $X = \mathrm{SHAKE256}_{64}(\mathrm{DOM}_G \| h_{\mathrm{pk}} \| \mu)$ and split it into two 256-bit values $(s_{\mathrm{enc}},\bar{k})$. Compute $C=\mathrm{Enc}(\mathrm{pk},\mu;s_{\mathrm{enc}})$. Return the ciphertext $C$ and the shared secret $K=\mathrm{SHAKE256}_{32}(\mathrm{DOM}_H\|\bar{k}\|C)$.
3. **`decaps(C, kem_sk)`:** Unconditionally compute $K_{\mathrm{rej}} = \mathrm{SHAKE256}_{32}(\mathrm{DOM}_J \| z \| C)$, run $(\hat{\mu}, e_{\mathrm{cnt}}, m_{\mathrm{val}}) = \mathrm{Dec}_{\mathrm{ct}}(C, \mathrm{sk})$ (`decrypt_ct`) where $m_{\mathrm{val}} \in \{\texttt{0x00}, \texttt{0xFF}\}$, mask $\mu' = \hat{\mu} \mathbin{\&} m_{\mathrm{val}}$, expand $(s'_{\mathrm{enc}}, \bar{k}') = \mathrm{SHAKE256}_{64}(\mathrm{DOM}_G \| h_{\mathrm{pk}} \| \mu')$, re-encrypt $C' = \mathrm{Enc}(\mathrm{pk}, \mu'; s'_{\mathrm{enc}})$, compute $K_{\mathrm{ok}} = \mathrm{SHAKE256}_{32}(\mathrm{DOM}_H \| \bar{k}' \| C)$ and $m_{\mathrm{eq}} = \mathrm{Eq}_{\mathrm{ct}}(C, C') \mathbin{\&} m_{\mathrm{val}}$ (`ct_equal_ct`), and return bytewise $(K_{\mathrm{ok}} \mathbin{\&} m_{\mathrm{eq}}) \mathbin{|} (K_{\mathrm{rej}} \mathbin{\&} \lnot m_{\mathrm{eq}})$, wiping all intermediates via `zeroize`.

## Frozen Parameter Sets {#sec:presets}

@tbl:presets records all normative parameters and artifact sizes of the three frozen presets.

| Parameter / Artifact | Ephemeral (id 1) | Static (id 2) | Static256 (id 3) |
| :--------------------------- | -----------------------: | -----------------------: | ----------------------------: |
| Public matrix columns $n$ / rows $m$ | $40{,}728$ / $162{,}912$ | $45{,}178$ / $180{,}712$ | $221{,}366$ / $885{,}464$ |
| Row / column degrees $(d, c)$ | $(3, 12)$ | $(3, 12)$ | $(3, 12)$ |
| Planted checks $(L, k)$ & planted row fraction | $(1{,}280,\; 100)$ ($78.57\%$) | $(1{,}536,\; 100)$ ($85.00\%$) | $(3{,}840,\;196)$ ($85.00\%$) |
| Host girth target $g$ and $\lambda_{\mathrm{doubles}}$ | 8 / 0.01289 | 8 / 0.01162 | 8 / 0.00465 |
| Sparse expander $(t = 2L,\; d_1)$ | $(2{,}560,\; \{15, 16\})$ | $(3{,}072,\; \{15, 16\})$ | $(7{,}680,\; \{15, 16\})$ |
| Payload codec | $\mathrm{RM}(1,5)$-$\mathrm{RS}(40, 22)$, $R = 7$ | $\mathrm{RM}(1,5)$-$\mathrm{RS}(48, 22)$, $R = 7$ | Dual $\mathrm{RM}(1,5)$-$\mathrm{RS}(60,22)$, $R=7$ |
| Fixed ciphertext noise weight $w_{\mathrm{ct}}$ ($w_{\mathrm{ct}}/m$) | $282$ ($0.001731$) | $327$ ($0.001810$) | $682$ ($0.000770$) |
| Projected $p_{\mathrm{hyp}}$ & tilted $\log_2 \mathrm{DFR}_{\mathrm{fixed}}$ | $0.146601$ / $-40.00$ ($< 2^{-40}$) | $0.152123$ / $-64.19$ ($< 2^{-64}$) | $0.130414$ / $-128.14$ ($< 2^{-128}$) |
| Combinadic universe $U = \binom{n}{3}$ & low bits $\ell$ | $11{,}258{,}901{,}279{,}976$ ($\ell = 26$) | $15{,}367{,}418{,}319{,}176$ ($\ell = 26$) | $1{,}807{,}905{,}045{,}263{,}460$ ($\ell=30$) |
| Public key (`ISOG` v1 / v2) | $611{,}808\text{ B}$ ($597.47\text{ KiB}$) | $687{,}728\text{ B}$ ($671.61\text{ KiB}$) | $3{,}887{,}449\text{ B}$ ($3.71\text{ MiB}$) |
| Packed ciphertext $\lceil m/8 \rceil$ | $20{,}364\text{ B}$ ($19.89\text{ KiB}$) | $22{,}589\text{ B}$ ($22.06\text{ KiB}$) | $110{,}683\text{ B}$ ($108.09\text{ KiB}$) |
| `ISGS` v1 PKE secret key / `ISGK` v1 KEM secret | $512{,}016\text{ B}$ / $1{,}123{,}900\text{ B}$ | $614{,}416\text{ B}$ / $1{,}302{,}220\text{ B}$ | $3{,}010{,}576\text{ B}$ / $6{,}898{,}101\text{ B}$ |
| Optional bit-packed sender cache $T = R_1\tilde{P}$ | $2{,}606{,}592\text{ B}$ ($2.49\text{ MiB}$) | $2{,}891{,}392\text{ B}$ ($2.76\text{ MiB}$) | $28{,}334{,}848\text{ B}$ ($27.02\text{ MiB}$) |

: Normative v0.7 parameter sets and serialized byte sizes for the three presets. Ephemeral and Static use 16-byte payloads and `ISOG` v1. Static256 uses 32-byte payloads and `ISOG` v2 (Category 5 / Tier B). {#tbl:presets}


# Security Model and Reductions {#sec:security}

## Formal Hardness Assumptions

Fix a preset and let $d_{\mathrm{msg}}\in\{128,256\}$ be its payload width. Because Isograph's public key publishes both the canonically sorted $(3, 12)$-biregular matrix $H \in \mathbb{F}_2^{m \times n}$ and the sparse-factored injection pair $(r_{\mathrm{seed}}, \tilde{P}) \in \{0,1\}^{256} \times \mathbb{F}_2^{2L \times d_{\mathrm{msg}}}$ coupled to $V$ via $(V R_1)\tilde{P} = G_{\mathrm{ECC}}$, a sound IND-CPA security reduction cannot assume hardness of $H$ in isolation from $(r_{\mathrm{seed}}, \tilde{P})$. We state the joint public-key indistinguishability assumption explicitly alongside decisional 3-Sparse LPN on canonically sorted $(3, c)$-biregular graphs.

Let $\mathcal{D}_{\mathrm{null}}(n, m, c)$ denote the reference distribution over canonically sorted simple $(3, c)$-biregular matrices $H^\star \in \mathbb{F}_2^{m \times n}$ obtained by pairing $c$ stubs per column across $3m = cn$ row half-edges uniformly with within-row duplicate repair and lexicographic row sorting. Define the idealized unplanted public-key distribution $\mathcal{D}_{\mathrm{ideal}}(n, m, c, L)$ as the product distribution

$$
\mathcal{D}_{\mathrm{ideal}}(n, m, c, L) = \mathcal{D}_{\mathrm{null}}(n, m, c) \times \mathcal{U}\bigl(\{0,1\}^{256}\bigr) \times \mathcal{U}\bigl(\mathbb{F}_2^{2L \times d_{\mathrm{msg}}}\bigr),
$$ {#eq:d-ideal}

which samples $H^\star \leftarrow \mathcal{D}_{\mathrm{null}}(n, m, c)$, an independent seed $r_{\mathrm{seed}}^\star \leftarrow \{0,1\}^{256}$, and an independent uniform matrix $\tilde{P}^\star \leftarrow \mathbb{F}_2^{2L \times d_{\mathrm{msg}}}$.

~~~{=latex}
\begin{definition}[Planted Bethe Cover Indistinguishability, $\mathrm{PBC}_{n,m,c,k,L}$]
~~~

For any probabilistic adversary $\mathcal{B}_1$, define its distinguishing advantage between the real Isograph public-key sampler $\mathcal{D}_{\mathrm{pk}}$ (@sec:dpk) and the idealized unplanted distribution $\mathcal{D}_{\mathrm{ideal}}$ (@eq:d-ideal). Write $Z = (H, r_{\mathrm{seed}}, \tilde{P})$ and $Z^\star = (H^\star, r_{\mathrm{seed}}^\star, \tilde{P}^\star)$. The advantage is

$$
\begin{aligned}
\mathrm{Adv}_{n,m,c,k,L}^{\mathrm{PBC}}(\mathcal{B}_1)
  = \Bigl| &\Pr\bigl[\mathcal{B}_1(Z) = 1 : Z \leftarrow \mathcal{D}_{\mathrm{pk}}\bigr] \\
            &- \Pr\bigl[\mathcal{B}_1(Z^\star) = 1 : Z^\star \leftarrow \mathcal{D}_{\mathrm{ideal}}\bigr]\Bigr|.
\end{aligned}
$$ {#eq:adv-pbc}

~~~{=latex}
\end{definition}
~~~

*(Scope remark):* Definition 1 jointly captures both structural indistinguishability of the $L$ planted girth-8 non-bipartite cubic covers inside $H$ and computational indistinguishability of the seed-revealing sparse-factored affine pair $(r_{\mathrm{seed}}, \tilde{P})$ from independent uniform bits. Unlike the dense-seed $(r_{\mathrm{seed}}, W^{-1})$ setting where $W = V R$ is square and invertible with uniform probability $\prod_{j \ge 1}(1 - 2^{-j})$ independent of full-rank $V$, no unconditional reduction is known from $(r_{\mathrm{seed}}, \tilde{P})$ to $H$ alone; including $(r_{\mathrm{seed}}, \tilde{P})$ inside @eq:adv-pbc makes this boundary explicit.

~~~{=latex}
\begin{definition}[Decisional Constant-Weight 3-Sparse LPN on Biregular Graphs, $\mathrm{3\text{-}SLPN}_{n,m,c,w_{\mathrm{ct}}}$]
~~~

For fixed noise weight $w_{\mathrm{ct}} \in \{1, \dots, m - 1\}$ and any probabilistic adversary $\mathcal{B}_2$, define its decisional constant-weight 3-Sparse LPN advantage on $\mathcal{D}_{\mathrm{null}}(n, m, c)$ by

$$
\mathrm{Adv}_{n,m,c,w_{\mathrm{ct}}}^{\mathrm{3\text{-}SLPN}}(\mathcal{B}_2) = \Bigl|\Pr\bigl[\mathcal{B}_2(H^\star, H^\star x \oplus e) = 1\bigr] - \Pr\bigl[\mathcal{B}_2(H^\star, u) = 1\bigr]\Bigr|,
$$ {#eq:adv-slpn}

where in the first probability $H^\star \leftarrow \mathcal{D}_{\mathrm{null}}(n, m, c)$, $x \leftarrow \mathcal{U}(\mathbb{F}_2^n)$, and $e \leftarrow \mathcal{S}_{m, w_{\mathrm{ct}}}$ are independent, and in the second probability $H^\star \leftarrow \mathcal{D}_{\mathrm{null}}(n, m, c)$ and $u \leftarrow \mathcal{U}(\mathbb{F}_2^m)$ are independent.

~~~{=latex}
\end{definition}
~~~

## IND-CPA Reduction for Isograph PKE

Let $\Pi_{\mathrm{PKE}} = (\mathrm{KeyGen}, \mathrm{Enc}, \mathrm{Dec})$ denote Isograph PKE with idealized encryption randomness $(x, e) \leftarrow \mathcal{U}(\mathbb{F}_2^n) \times \mathcal{S}_{m, w_{\mathrm{ct}}}$ (when $(x, e)$ are expanded from $s_{\mathrm{enc}} \in \{0,1\}^{256}$ via domain-separated SHAKE-256 `"Isograph Encrypt v2\x00"` modeled as a random oracle with 192-bit multiply-shift backward Floyd sampling, the additional statistical/PRF term is $q_{\mathrm{RO}} / 2^{256} + w_{\mathrm{ct}} m / 2^{192}$, where $w_{\mathrm{ct}} m / 2^{192} < 2^{-162}$ is proved in `Formal/FixedWeight.lean`, `floyd_mulShift192_tv_le`). In the standard single-challenge $\mathrm{IND\text{-}CPA}$ experiment $\mathrm{Exp}_{\Pi_{\mathrm{PKE}}}^{\mathrm{IND\text{-}CPA}}(\mathcal{A})$:

1. The challenger samples $(\mathrm{pk}, \mathrm{sk}) \leftarrow \mathrm{KeyGen}()$ and a uniform bit $b \leftarrow \mathcal{U}(\{0, 1\})$.
2. $(\mu_0, \mu_1, \mathrm{st}) \leftarrow \mathcal{A}_1(\mathrm{pk})$ with $\mu_0, \mu_1 \in \mathbb{F}_2^{d_{\mathrm{msg}}}$.
3. The challenger samples $x \leftarrow \mathcal{U}(\mathbb{F}_2^n)$ and $e \leftarrow \mathcal{S}_{m, w_{\mathrm{ct}}}$, computes $C^\star = H x \oplus (R_1 \tilde{P})\mu_b \oplus e$, and obtains $b' \leftarrow \mathcal{A}_2(\mathrm{st}, C^\star)$.

Define the bit-guessing advantage $\mathrm{Adv}_{\Pi_{\mathrm{PKE}}}^{\mathrm{IND\text{-}CPA}}(\mathcal{A}) = \bigl|\Pr[b' = b] - \frac{1}{2}\bigr|$ (under the alternative difference-of-ones convention $\widetilde{\mathrm{Adv}}(\mathcal{A}) = \bigl|\Pr[b' = 1 \mid b = 1] - \Pr[b' = 1 \mid b = 0]\bigr|$, conditioning on $b \in \{0, 1\}$ gives $\Pr[b' = b] = \frac{1}{2}\Pr[b' = 1 \mid b = 1] + \frac{1}{2}(1 - \Pr[b' = 1 \mid b = 0]) = \frac{1}{2} + \frac{1}{2}(\Pr[b' = 1 \mid b = 1] - \Pr[b' = 1 \mid b = 0])$, so $\widetilde{\mathrm{Adv}}(\mathcal{A}) = 2\,\mathrm{Adv}_{\Pi_{\mathrm{PKE}}}^{\mathrm{IND\text{-}CPA}}(\mathcal{A})$ identically).

~~~{=latex}
\begin{theorem}[IND-CPA Security of Isograph PKE]
~~~

For every probabilistic adversary $\mathcal{A} = (\mathcal{A}_1, \mathcal{A}_2)$ against $\Pi_{\mathrm{PKE}}$, there exist explicit reduction adversaries $\mathcal{B}_1$ and $\mathcal{B}_2$, each running in the time of $\mathcal{A}$ plus one execution of $\mathrm{Expand}_{R_1}$ and $O(m)$ binary operations, such that

$$
\mathrm{Adv}_{\Pi_{\mathrm{PKE}}}^{\mathrm{IND\text{-}CPA}}(\mathcal{A}) \le \mathrm{Adv}_{n,m,c,k,L}^{\mathrm{PBC}}(\mathcal{B}_1) + \mathrm{Adv}_{n,m,c,w_{\mathrm{ct}}}^{\mathrm{3\text{-}SLPN}}(\mathcal{B}_2),
$$ {#eq:ind-cpa-bound}

and equivalently $\widetilde{\mathrm{Adv}}_{\Pi_{\mathrm{PKE}}}^{\mathrm{IND\text{-}CPA}}(\mathcal{A}) \le 2\,\mathrm{Adv}_{n,m,c,k,L}^{\mathrm{PBC}}(\mathcal{B}_1) + 2\,\mathrm{Adv}_{n,m,c,w_{\mathrm{ct}}}^{\mathrm{3\text{-}SLPN}}(\mathcal{B}_2)$.

~~~{=latex}
\end{theorem}
~~~

~~~{=latex}
\begin{proof}
~~~

Define three games $G_0, G_1, G_2$, letting $S_i$ denote the event $b' = b$ in game $G_i$ for $i \in \{0, 1, 2\}$:

- **Game $G_0$:** The real $\mathrm{IND\text{-}CPA}$ experiment: $\mathrm{pk} = (H, r_{\mathrm{seed}}, \tilde{P}) \leftarrow \mathcal{D}_{\mathrm{pk}}$, $b \leftarrow \mathcal{U}(\{0, 1\})$, $(\mu_0, \mu_1, \mathrm{st}) \leftarrow \mathcal{A}_1(\mathrm{pk})$, $x \leftarrow \mathcal{U}(\mathbb{F}_2^n)$, $e \leftarrow \mathcal{S}_{m, w_{\mathrm{ct}}}$, $C^\star = H x \oplus (\mathrm{Expand}_{R_1}(r_{\mathrm{seed}}) \tilde{P})\mu_b \oplus e$, and $b' \leftarrow \mathcal{A}_2(\mathrm{st}, C^\star)$. By definition, $\mathrm{Adv}_{\Pi_{\mathrm{PKE}}}^{\mathrm{IND\text{-}CPA}}(\mathcal{A}) = \bigl|\Pr[S_0] - \frac{1}{2}\bigr|$.
- **Game $G_1$:** Identical to $G_0$ except that $\mathrm{pk}$ is replaced by $\mathrm{pk}^\star = (H^\star, r_{\mathrm{seed}}^\star, \tilde{P}^\star) \leftarrow \mathcal{D}_{\mathrm{ideal}}(n, m, c, L)$, so $C^\star = H^\star x \oplus (\mathrm{Expand}_{R_1}(r_{\mathrm{seed}}^\star)\tilde{P}^\star)\mu_b \oplus e$.
- **Game $G_2$:** Identical to $G_1$ except that the noisy codeword $H^\star x \oplus e$ is replaced by an independent uniform vector $u \leftarrow \mathcal{U}(\mathbb{F}_2^m)$, so $C^\star = u \oplus (\mathrm{Expand}_{R_1}(r_{\mathrm{seed}}^\star)\tilde{P}^\star)\mu_b$.

*Step 1 ($G_0 \to G_1$, reduction $\mathcal{B}_1$).* Construct $\mathcal{B}_1$ on input $(H', r', P')$ as follows: $\mathcal{B}_1$ samples $b \leftarrow \mathcal{U}(\{0, 1\})$, runs $(\mu_0, \mu_1, \mathrm{st}) \leftarrow \mathcal{A}_1(H', r', P')$, samples $x \leftarrow \mathcal{U}(\mathbb{F}_2^n)$ and $e \leftarrow \mathcal{S}_{m, w_{\mathrm{ct}}}$, sets $R'_1 = \mathrm{Expand}_{R_1}(r')$ and $C^\star = H' x \oplus (R'_1 P')\mu_b \oplus e$, runs $b' \leftarrow \mathcal{A}_2(\mathrm{st}, C^\star)$, and outputs $1$ if $b' = b$ and $0$ otherwise. Notice that $\mathrm{IND\text{-}CPA}$ never invokes $\mathrm{sk}$. When $(H', r', P') \leftarrow \mathcal{D}_{\mathrm{pk}}$, the joint distribution of $(\mathrm{pk}, b, C^\star)$ simulated by $\mathcal{B}_1$ is identical to $G_0$, so $\Pr[\mathcal{B}_1(H', r', P') = 1 \mid \mathcal{D}_{\mathrm{pk}}] = \Pr[S_0]$. When $(H', r', P') \leftarrow \mathcal{D}_{\mathrm{ideal}}$, the simulated joint distribution is identical to $G_1$, so $\Pr[\mathcal{B}_1(H', r', P') = 1 \mid \mathcal{D}_{\mathrm{ideal}}] = \Pr[S_1]$. Substituting both equalities into @eq:adv-pbc yields

$$
\bigl|\Pr[S_0] - \Pr[S_1]\bigr| = \mathrm{Adv}_{n,m,c,k,L}^{\mathrm{PBC}}(\mathcal{B}_1).
$$ {#eq:hop-01}

*Step 2 ($G_1 \to G_2$, reduction $\mathcal{B}_2$).* Construct $\mathcal{B}_2$ on input $(H^\star, y) \in \mathbb{F}_2^{m \times n} \times \mathbb{F}_2^m$ as follows: $\mathcal{B}_2$ samples $r_{\mathrm{seed}}^\star \leftarrow \mathcal{U}(\{0,1\}^{256})$, $\tilde{P}^\star \leftarrow \mathcal{U}(\mathbb{F}_2^{2L \times d_{\mathrm{msg}}})$, and $b \leftarrow \mathcal{U}(\{0, 1\})$ independently, invokes $(\mu_0, \mu_1, \mathrm{st}) \leftarrow \mathcal{A}_1(H^\star, r_{\mathrm{seed}}^\star, \tilde{P}^\star)$, computes $C^\star = y \oplus (\mathrm{Expand}_{R_1}(r_{\mathrm{seed}}^\star)\tilde{P}^\star)\mu_b$ using the associative/commutative reorder $(H^\star x \oplus e) \oplus z = H^\star x \oplus z \oplus e$ in $\mathbb{F}_2^m$, runs $b' \leftarrow \mathcal{A}_2(\mathrm{st}, C^\star)$, and outputs $1$ if $b' = b$ and $0$ otherwise. When $y = H^\star x \oplus e$, $\mathcal{B}_2$ reproduces $G_1$ exactly, so $\Pr[\mathcal{B}_2(H^\star, H^\star x \oplus e) = 1] = \Pr[S_1]$. When $y = u \leftarrow \mathcal{U}(\mathbb{F}_2^m)$, $\mathcal{B}_2$ reproduces $G_2$ exactly, so $\Pr[\mathcal{B}_2(H^\star, u) = 1] = \Pr[S_2]$. Substituting into @eq:adv-slpn yields

$$
\bigl|\Pr[S_1] - \Pr[S_2]\bigr| = \mathrm{Adv}_{n,m,c,w_{\mathrm{ct}}}^{\mathrm{3\text{-}SLPN}}(\mathcal{B}_2).
$$ {#eq:hop-12}

*Step 3 (Information-theoretic analysis of $G_2$).* Condition on any fixed realization of $\mathrm{pk}^\star = (H^\star, r_{\mathrm{seed}}^\star, \tilde{P}^\star)$, $\mathcal{A}$'s internal coins, and $(\mu_0, \mu_1)$, and write $z_b = (\mathrm{Expand}_{R_1}(r_{\mathrm{seed}}^\star)\tilde{P}^\star)\mu_b \in \mathbb{F}_2^m$ for each $b \in \{0, 1\}$. For fixed $z_b$, the translation $\tau_{z_b} : \mathbb{F}_2^m \to \mathbb{F}_2^m$ defined by $\tau_{z_b}(u) = u \oplus z_b$ is an involution: for every $c \in \mathbb{F}_2^m$, $\tau_{z_b}(c \oplus z_b) = (c \oplus z_b) \oplus z_b = c \oplus (z_b \oplus z_b) = c \oplus 0 = c$. Because $u \sim \mathcal{U}(\mathbb{F}_2^m)$ is independent of $(\mathrm{pk}^\star, b, \mu_0, \mu_1)$, for every $c \in \mathbb{F}_2^m$ and both $b \in \{0, 1\}$,

$$
\Pr_u\bigl[C^\star = c \;\big|\; \mathrm{pk}^\star, b\bigr] = \Pr_u\bigl[u \oplus z_b = c \;\big|\; \mathrm{pk}^\star, b\bigr] = \Pr_u\bigl[u = c \oplus z_b\bigr] = 2^{-m}.
$$

Thus $C^\star$ is uniformly distributed on $\mathbb{F}_2^m$ and statistically independent of $b$. Consequently $b' = \mathcal{A}_2(\mathrm{st}, C^\star)$ is conditionally independent of $b$, and since $\Pr[b = 0] = \Pr[b = 1] = \frac{1}{2}$,

$$
\begin{aligned}
\Pr[S_2]
  &= \Pr[b = 0]\,\Pr[b' = 0 \mid b = 0] + \Pr[b = 1]\,\Pr[b' = 1 \mid b = 1] \\
  &= \frac{1}{2}\Pr[b' = 0] + \frac{1}{2}\Pr[b' = 1] = \frac{1}{2}\bigl(\Pr[b' = 0] + \Pr[b' = 1]\bigr) = \frac{1}{2}.
\end{aligned}
$$ {#eq:game2-half}

*Step 4 (Triangle inequality).* Combining @eq:hop-01, @eq:hop-12, and @eq:game2-half via $|x + y| \le |x| + |y|$ on $\mathbb{R}$ gives

$$
\begin{aligned}
\mathrm{Adv}_{\Pi_{\mathrm{PKE}}}^{\mathrm{IND\text{-}CPA}}(\mathcal{A})
  &= \left|\Pr[S_0] - \frac{1}{2}\right| = \bigl|\Pr[S_0] - \Pr[S_2]\bigr| \\
  &= \bigl|(\Pr[S_0] - \Pr[S_1]) + (\Pr[S_1] - \Pr[S_2])\bigr| \\
  &\le \bigl|\Pr[S_0] - \Pr[S_1]\bigr| + \bigl|\Pr[S_1] - \Pr[S_2]\bigr| \\
  &= \mathrm{Adv}_{n,m,c,k,L}^{\mathrm{PBC}}(\mathcal{B}_1) + \mathrm{Adv}_{n,m,c,w_{\mathrm{ct}}}^{\mathrm{3\text{-}SLPN}}(\mathcal{B}_2),
\end{aligned}
$$

establishing @eq:ind-cpa-bound. Multiplying both sides by $2 > 0$ gives the $\widetilde{\mathrm{Adv}}$ form.

~~~{=latex}
\end{proof}
~~~

## IND-CCA2 Security of Isograph FO-KEM

The reduction uses implicit-rejection FO with ciphertext-bound key derivation [@hofheinz2017]. First we bound point probabilities for independent encryption coins.

~~~{=latex}
\begin{lemma}[Unconditional Ciphertext Spreadness of Isograph PKE]
~~~

Let $H\in\mathbb F_2^{m\times n}$, $T\in\mathbb F_2^{m\times d_{\mathrm{msg}}}$, $\mu\in\mathbb F_2^{d_{\mathrm{msg}}}$, and $C\in\mathbb F_2^m$, with $d_{\mathrm{msg}}\in\{128,256\}$. For independent $x$ uniform on $\mathbb F_2^n$ and $e \leftarrow \mathcal{S}_{m, w_{\mathrm{ct}}}$ ($0 \le w_{\mathrm{ct}} \le m$),

$$
\Pr_{x,e}[Hx\oplus T\mu\oplus e=C]\le \binom{m}{w_{\mathrm{ct}}}^{-1}.
$$ {#eq:gamma-ideal}

~~~{=latex}
\end{lemma}
~~~

~~~{=latex}
\begin{proof}
~~~

Set $Y=Hx\oplus T\mu$. Independence gives

$$
\Pr[Y\oplus e=C]=\sum_y\Pr[Y=y]\Pr[e=C\oplus y].
$$ {#eq:spread-sum}

Because $e$ is uniform on $\mathcal{S}_{m, w_{\mathrm{ct}}}$ of cardinality $\binom{m}{w_{\mathrm{ct}}}$, every word $z \in \mathbb{F}_2^m$ satisfies $\Pr[e = z] \le \binom{m}{w_{\mathrm{ct}}}^{-1}$ (equal to $\binom{m}{w_{\mathrm{ct}}}^{-1}$ when $\mathrm{wt}(z) = w_{\mathrm{ct}}$ and $0$ otherwise). Substituting this bound into @eq:spread-sum and using $\sum_y\Pr[Y=y]=1$ yields @eq:gamma-ideal (`Formal/Projection.lean`, `spreadness_fixed_weight`).

~~~{=latex}
\end{proof}
~~~

Evaluating $\gamma = \binom{m}{w_{\mathrm{ct}}}^{-1}$ at the frozen v0.7 presets gives unconditional ciphertext spreadness at most $2^{-2988.21}$, $2^{-3444.86}$, and $2^{-8031.06}$ for Ephemeral, Static, and Static256, respectively (a $>7\times$ tightening over Bernoulli spreadness).

~~~{=latex}
\begin{theorem}[ROM IND-CCA2 Security of Isograph FO-KEM]
~~~

Fix a frozen preset. Model the domain-separated SHAKE-256 instances $G$, $H_{\mathrm{RO}}$, $J$, and $E_{\mathrm{XOF}}$ as independent random oracles. The $G$ oracle returns an independent uniform 256-bit encryption seed and 256-bit pre-key. The encryption expander $E_{\mathrm{XOF}}$ models the null-terminated `Isograph Encrypt v2` domain, mapping a 256-bit seed to the independent coin distributions $\mathcal U(\mathbb F_2^n)$ and $\mathcal{S}_{m, w_{\mathrm{ct}}}$ (with `fixed_weight_words_ct` deviating by at most $\varepsilon_{\mathrm{TV}} = w_{\mathrm{ct}} m / 2^{192} < 2^{-162}$ per call). Let $q_G,q_H,q_J,q_E$ bound the respective direct oracle queries, and $q_D$ bound decapsulation queries. Put $Q=q_G+q_D+1$, $N=2^{256}$, $\gamma = \binom{m}{w_{\mathrm{ct}}}^{-1}$, and $\delta=\delta_{\mathrm{fixed}}(w_{\mathrm{ct}})$ from Corollary 1. For $|\mathcal M|\in\{2^{128},2^{256}\}$ and $|\mathcal Z|=N$, there exist adversaries $\mathcal B_1,\mathcal B_2$ for PBC and constant-weight 3-Sparse LPN such that

$$
\begin{aligned}
\mathrm{Adv}_{\Pi_{\mathrm{KEM}}}^{\mathrm{IND\text{-}CCA2}}(\mathcal A)
 &\le 2\Bigl(\mathrm{Adv}_{n,m,c,k,L}^{\mathrm{PBC}}(\mathcal B_1)
      +\mathrm{Adv}_{n,m,c,w_{\mathrm{ct}}}^{\mathrm{3\text{-}SLPN}}(\mathcal B_2)\Bigr) \\
 &\quad +(q_G+q_H+1)\delta + q_D\binom{m}{w_{\mathrm{ct}}}^{-1} \\
 &\quad +\frac{Qq_E+\binom{Q}{2}}{N} +\frac{2(q_G+q_H)}{|\mathcal M|}
      +\frac{q_J}{|\mathcal Z|}.
\end{aligned}
$$ {#eq:fo-rom-bound}

~~~{=latex}
\end{theorem}
~~~

~~~{=latex}
\begin{proof}
~~~

The adversary receives a single challenge before making oracle calls. Write $W_i$ for correctly guessing the challenge bit in $H_i$.

**Game $H_0$ to $H_1$: rejection key.** The real game $H_0$ encrypts uniform $\mu^\star$ with coins from $E_{\mathrm{XOF}}(s^\star)$, where $(s^\star,\bar k^\star)=G(h_{\mathrm{pk}},\mu^\star)$. The real challenge key is $H_{\mathrm{RO}}(\bar k^\star,C^\star)$. Game $H_1$ replaces the rejection value $J(z,C)$ by an independent, consistent random function of $C$. The games can differ only if a direct $J$ query uses the hidden, uniform rejection seed $z$, which is independent of the ideal transcript. Thus

$$
\bigl|\Pr[W_0]-\Pr[W_1]\bigr|\le q_J/|\mathcal Z|.
$$ {#eq:fo-h01}

**Game $H_1$ to $H_2$: decouple encryption coins.** Assign each distinct $G$ input a seed, pre-key, and independent coin pair; repeated inputs reuse their record. Challenge encryption and re-encryption use the pair from the corresponding record. Keep a log $\mathcal L_E$ of direct expander queries. On a fresh direct query to a seed that $G$ has publicly disclosed, return the corresponding pair; if several records share the seed, use the first disclosed record. For other fresh direct queries, sample independent coins. Repeat queries return the logged response.

Couple $H_1$ and $H_2$ by binding the expander at each fresh $G$ seed to that record's coins. Direct queries after public disclosure of the seed are consistent in the two games. A discrepancy can occur if two distinct $G$ inputs receive the same seed, or a direct expander query hits a record's seed before disclosure, including queries before creation of the record. At most $Q$ distinct $G$ entries are created, including the challenge and the internal decapsulation evaluations. Their seeds may be sampled independently in advance, so the first event has probability at most $\binom Q2/N$. For the second, fix a potential seed slot in the unconditioned ideal game. Until disclosure, the slot's value is unused in the visible transcript because internal operations use its independent coins and pre-key. Hence the list of at most $q_E$ expander inputs up to that disclosure is independent of its seed. This includes guesses of the challenge seed. The union bound gives

$$
\bigl|\Pr[W_1]-\Pr[W_2]\bigr|\le (Qq_E+\tbinom Q2)/N.
$$

**Game $H_2$ to $H_3$: simulate decapsulation from the public $G$ log.** On $C\ne C^\star$, the simulator scans the direct $G$ log $\mathcal L_G$ at digest $h_{\mathrm{pk}}$. It returns $H_{\mathrm{RO}}(\bar k,C)$ for a matching re-encryption, or the rejection value if there is no match. To compare games, run private shadow evaluations of the original decapsulator on the $H_3$ transcript and the same lazy tables. Shadow evaluations do not affect the visible $H_3$ transcript.

- **Failure.** A public record whose re-encryption matches $C$ may fail to decode to its own payload with a valid mask. Except for the already counted challenge, each record has independent coins at first disclosure, even if a shadow check had evaluated it earlier. Corollary 1 gives failure probability $\delta$. Count the challenge once and union-bound over direct $G$ entries. This also covers inconsistent matches from different payloads, since a deterministic decoder cannot return both. The conservative bound is $(q_G+q_H+1)\delta$.

- **Forgery.** Shadow decryption may return a valid payload $\mu'$ that has no public $G$ record but whose re-encryption equals $C$. If $\mu'=\mu^\star$, the re-encryption is the excluded ciphertext $C^\star$. Otherwise, conditioned on the visible transcript and the fixed secret key, the coins for the selected undisclosed record are independent of $C$. A prior shadow visit to that record does not change this fact, since the transcript does not contain shadow results. Lemma 2 bounds each matching probability by $\binom{m}{w_{\mathrm{ct}}}^{-1}$.

The decapsulation rules agree unless one of these events occurs. Therefore

$$
\bigl|\Pr[W_2]-\Pr[W_3]\bigr|
 \le (q_G+q_H+1)\delta + q_D\binom{m}{w_{\mathrm{ct}}}^{-1}.
$$ {#eq:fo-h12}

**Game $H_3$ to $H_4$: decouple the challenge.** Encrypt $\mu^\star$ with independent PKE coins, leave its $G$ entry unprogrammed, and replace the real session key by uniform bits. In $H_3$ the hidden seed already has no effect on direct expander replies before disclosure. The games can differ when a direct $G$ query asks $(h_{\mathrm{pk}},\mu^\star)$, or when a direct $H_{\mathrm{RO}}$ query guesses $(\bar k^\star,C^\star)$ before that event. Simulated decapsulation excludes $C^\star$. In $H_4$, the pre-key is independent of the transcript before a $G$ hit, giving total guessing probability at most $q_H/N$. Both possible challenge keys in $H_4$ are uniform and independent of the view. Write $\mathsf{Ask}_G$ for the hit in $H_4$; then

$$
\bigl|\Pr[W_3]-\tfrac12\bigr|
 \le \Pr_{H_4}[\mathsf{Ask}_G]+q_H/N.
$$ {#eq:fo-h23}

**IND-CPA reduction.** A PKE adversary $\mathcal B$ submits two independent uniform payloads $\mu_0,\mu_1$ and uses the returned ciphertext, a uniform session key, and its lazy tables to simulate $H_4$. It needs no secret key and can cache one public encryption per relevant $G$ entry. It guesses bit 0 exactly when the public $G$ log contains $(h_{\mathrm{pk}},\mu_0)$. For challenge bit 0 this occurs with probability $\Pr_{H_4}[\mathsf{Ask}_G]$. For bit 1, $\mu_0$ is independent of the transcript, giving probability at most $q_G/|\mathcal M|$. With the bit-guessing convention of Theorem 3,

$$
\Pr_{H_4}[\mathsf{Ask}_G]\le
2\,\mathrm{Adv}_{\Pi_{\mathrm{PKE}}}^{\mathrm{IND\text{-}CPA}}(\mathcal B)
+q_G/|\mathcal M|.
$$

Apply Theorem 3 to independent coins $(x, e) \leftarrow \mathcal{U}(\mathbb{F}_2^n) \times \mathcal{S}_{m, w_{\mathrm{ct}}}$ and sum the game differences. Since $|\mathcal M|\le N$, $2(q_G+q_H)/|\mathcal M|$ is a conservative bound on $q_G/|\mathcal M|+q_H/N$. This gives @eq:fo-rom-bound.

~~~{=latex}
\end{proof}
~~~

**QROM implications and preset selection.** Generic quantum reductions have failure terms on the scale of $q_{\mathrm{RO}}\sqrt{\delta}$ [@hofheinz2017; @jiang2018]. At $q_{\mathrm{RO}}=2^{64}$ this expression for Static256's fixed-weight failure rate is nearly one, before constants, and gives no negligible-loss guarantee. At $q_G+q_H+1\simeq 2^{64}$ the classical failure term alone is about $2^{-64}$ for Static256 and about one for Static.

The failure-finding framework of [@hovelmanns2022failing] separates two regimes. In key-independent failure finding (`FFP-NK`), a candidate is selected without the target key and tested on an independently generated key. Under v0.6 i.i.d. Bernoulli noise, searching offline for high-weight $e$ reduced failure-finding work to $33.88$, $50.51$, and $110.16$ classical bits ($16.94$, $25.26$, and $55.08$ quadratic quantum bits) on Ephemeral, Static, and Static256; switching to exact constant-weight noise $e \leftarrow \mathcal{S}_{m, w_{\mathrm{ct}}}$ in v0.7 eliminates noise-weight inflation completely because every valid encryption has identical Hamming weight $w_{\mathrm{ct}}$, leaving all non-target keypairs with identical failure probability $\delta_{\mathrm{fixed}}(w_{\mathrm{ct}})$. In non-generic failure finding (`FFP-NG`), the game compares failure on the exposed public key's own keypair with failure on an independently generated one. Steering projected noise toward planted checks is the corresponding key-dependent concern. Corollary 1 shows that failure depends on $Ve$. Equal fresh-coin failure rates across keys leave open whether a fixed $e$ fails under one key but succeeds under another. A direct reduction to PBC would need to evaluate failure without the secret checks, since Definition 1 supplies only a public key and its ideal distribution has no corresponding secret. Concrete bounds for quantum `FFP-NG` remain open.

# Classical and Quantum Concrete Cryptanalysis {#sec:cryptanalysis}

## CryptographicEstimators Cross-Check and Sparse-LPN {#sec:isd-audit}

We estimate classical decoding work using amortized Dumer ISD and an analytical model of 2-core peeling.

1. **Internal amortized Dumer ISD (`dumer_isd_bitops`):** Optimizes split weight $p \le 5$ and window $\ell$ for a code of length $N$, dimension $K$, and target weight $w$, charging $16 N$ bit operations per iteration for amortized information-set maintenance plus $2\ell$-bit prefix list merges and $N$-bit full checks, with multi-target Sendrier DOOM gain $\frac{1}{2}\log_2 L$ [@sendrier2011] (`doom_sqrt=True`).
2. **Internal analytical 2-core peeling (`peeling_isd_bitops`):** Suppose an attacker retains a random subset of $\lfloor q n \rfloor$ columns ($q \in (0, 1)$), keeps only rows of $H$ whose $d = 3$ columns all survive, and iteratively peels degree-1 columns and their unique incident rows until reaching the 2-core [@molloy2005]. In the $(3, c)$-biregular configuration model, let $x \in [0, 1]$ be the probability that a random edge from a surviving row enters a column having at least one *other* surviving 2-core edge. Each of the $c - 1$ other stubs of that column survives in the 2-core iff both of the other $d - 1 = 2$ column endpoints of its incident row survive and stay in the 2-core, an event of probability $p_r = (q x)^2$. Hence $x$ satisfies the fixed-point equation

$$
x = 1 - \bigl(1 - q^2 x^2\bigr)^{c - 1}.
$$ {#eq:molloy-fp}

At the non-zero fixed point $x^\star$ of @eq:molloy-fp, a row survives in the 2-core with probability $f_{\mathrm{row}}(q) = (q x^\star)^3$ and a column survives in the 2-core (having $\ge 2$ surviving incident rows) with probability

$$
f_{\mathrm{col}}(q) = q\Bigl(1 - (1 - p_r)^c - c p_r (1 - p_r)^{c - 1}\Bigr), \qquad p_r = (q x^\star)^2.
$$ {#eq:molloy-fractions}

Meanwhile, a planted cubic block touching $p_{\mathrm{cols}} = 3k/2$ distinct columns survives intact inside the $\lfloor qn \rfloor$ retained columns (where every touched column automatically has internal degree $2$, hence cannot be peeled!) with probability $P_1(q) = \binom{\lfloor qn \rfloor}{3k/2} / \binom{n}{3k/2}$. One random column mask tests all $L$ blocks simultaneously, giving multi-target survival $\log_2 P_{\mathrm{hit}}(q) = \min\bigl(0,\, \log_2 L + \log_2 P_1(q)\bigr)$ and residual dual dimension $\dim(\ker) = m_{\mathrm{core}} - n_{\mathrm{core}} - 128$ (accounting for the $128$ public equations $v^\top T = g_b$).

To compare the analytical estimates with modern representation-technique ISD [@prange1962; @stern1989; @dumer1991; @bjmm2012; @mayozerov2015; @bothmay2018], we cross-checked all three presets using CryptographicEstimators 2.1.1 [@esser2023estimators] (the Category-1 cross-check uses the following 12 `SDEstimator` algorithms: `Prange`, `Dumer`, `Stern`, `BallCollision`, `BJMMd2`, `BJMMpdw`, `MayOzerovD2`, `BJMM`, `BJMMplus`, `BJMMdw`, `BothMay`, and `MayOzerov`). A baseline sanity check on Classic McEliece 348864 ($N = 3488, K = 2720, w = 64$, `bit_complexities=1`) returned `MayOzerov = 140.80` bits (memory `86.59` bits) vs. internal amortized Dumer `146.69` bits, confirming exact parameter conventions. @tbl:sdest-audit and @fig:security-comparison summarize the cross-check across all classical surfaces.

~~~{=latex}
\newpage
\begingroup
\small
~~~

| Attack Surface | Preset | Internal | SD bit=1 | SD bit=0 | Best (`bit=1`) | Fixed GE (Sparse / Dense) |
| :---------------------- | :------------- | -------------: | ---------------: | -----------: | :--------- | ---------------: |
| **A. CT ISD** ($K = n + 128$) | Ephemeral | — | **145.59** | 128.28 | `Stern` | **149.81** / 159.60 |
| **A. CT ISD** ($K = n + 128$) | Static | — | **163.89** | 146.43 | `Stern` | **168.83** / 178.76 |
| **B. Dual Key Rec.** (`nsol = log2 L`) | Ephemeral | — | **211.87** | 194.55 | `Stern` | n/a |
| **B. Dual Key Rec.** (`nsol = log2 L`) | Static | — | **212.08** | 194.62 | `Stern` | n/a |
| **C. Peeling Sweep** ($q^\star = 0.48$) | Ephemeral | 161.92 | **176.24** | 164.20 | Algebra | n/a |
| **C. Peeling Sweep** ($q^\star = 0.48$) | Static | 161.77 | **176.23** | 164.25 | Algebra | n/a |
| **C'. Empirical Peeling** ($\alpha = 0.50$) | E / S | 162.43 / 162.29 | — | — | — | n/a |
| **A. CT ISD** ($K=n+256$) | Static256 | — | **313.62** | 293.86 | `Stern` | **320.66** / 332.68 |
| **B. Dual Key Rec.** | Static256 | — | **405.73** | 385.97 | `Stern` | n/a |
| **C. Peeling Sweep** ($q^\star = 0.48$) | Static256 | 312.47 | **331.89** | 316.80 | Algebra | n/a |

: Classical work factors ($\log_2$ operations) for the locked v0.7 fixed-weight presets from Isograph's internal peeling model, CryptographicEstimators 2.1.1 (`SDEstimator`), and pooled fixed-ciphertext Gaussian elimination. E / S denotes Ephemeral / Static. Peeling `bit=1` achieves its sweep minimum at the zero-kernel algebraic point $q^\star=0.48$ across all three presets (`bit=0` uses `Stern` at $q=0.54$ for Ephemeral/Static and $q=0.52$ for Static256). Entries marked `—` were not separately re-logged in the v0.7 sizing artifact. {#tbl:sdest-audit}

~~~{=latex}
\endgroup
~~~

~~~{=latex}
\begingroup
\setkeys{Gin}{width=\linewidth,height=0.63\textheight,keepaspectratio}
~~~

![Classical $\log_2$ bit-operation estimates for ciphertext ISD, fixed-ciphertext sparse Gaussian elimination, 2-core peeling with residual ISD, and multi-target dual key recovery across all three v0.7 presets. The vertical lines mark the 128-bit and 256-bit classical sizing targets.](figures/fig3_security_comparison.pdf){#fig:security-comparison}

~~~{=latex}
\endgroup
~~~

Four concrete findings emerge from @tbl:sdest-audit:

1. **Classical ciphertext-ISD headroom under both `bit=1` and `bit=0`:** Under constant-weight noise $w_{\mathrm{ct}} \in \{282, 327, 682\}$, `SDEstimator(bit_complexities=1)` places `Stern` ciphertext decoding at **`145.59` bits** (Ephemeral), **`163.89` bits** (Static), and **`313.62` bits** (Static256). Even under `bit_complexities=0` (word/gate operations dropping the $\log_2 m$ bit-width factor), all three presets now clear their nominal classical targets cleanly: **`128.28`** (Ephemeral), **`146.43`** (Static), and **`293.86`** (Static256).
2. **Multi-target dual key recovery:** With Ephemeral upgraded to $k = 100$ (matching Static's host weight), `SDEstimator(nsolutions = log2 L)` on $\mathcal{C}([H \mid T])^\perp$ places multi-target dual key recovery at **`211.87` bits** (Ephemeral, `194.55` at `bit=0`), **`212.08` bits** (Static, `194.62` at `bit=0`), and **`405.73` bits** (Static256, `385.97` at `bit=0`).
3. **Peeling sweep minimum at $q^\star = 0.48$:** Across all three presets, replacing the inner solver with `SDEstimator(bit=1)` places the global peeling-sweep minimum at the zero-kernel algebraic point $q^\star = 0.48$: **`176.24` bits** (Ephemeral), **`176.23` bits** (Static), and **`331.89` bits** (Static256), exceeding the internal analytical peeling proxy (`161.92`, `161.77`, and `312.47` bits) by $+14.3$ to $+19.4$ bits.
4. **Fixed-ciphertext Gaussian elimination, BKW, and SoS analytical checks:** The external estimator has no LPN module, so we evaluate specialized sparse-LPN algorithms analytically:
   - *Pooled-sample noise-free Gaussian elimination:* Drawing $N_{\mathrm{unk}} = n + d_{\mathrm{msg}}$ noise-free rows from a fixed ciphertext of exact weight $w_{\mathrm{ct}}$ plus sparse $O(3 N_{\mathrm{unk}}^2)$ Wiedemann/Lanczos elimination requires **`149.81` bits** (Ephemeral, `159.60` dense), **`168.83` bits** (Static, `178.76` dense), and **`320.66` bits** (Static256, `332.68` dense), confirming $\ge 320.66$ bits for Static256 Category 5 / Tier B.
   - *BKW [@bkw2003] and SoS sample density:* With relative weights $w_{\mathrm{ct}} / m \in \{0.001731,\, 0.001810,\, 0.000770\}$, BKW reduction depth remains capped at $8\text{--}9$ stages (requiring $> 2^{4800}$ to $> 2^{24000}$ samples/operations), and the sparse-LPN Sum-of-Squares / Kikuchi sample-density ratio $m / n^{3/2}$ is $0.0198$ (Ephemeral), $0.0188$ (Static), and $0.00850$ (Static256) $\ll 1$.

## Structural Distinguishers (50-Key Audit) {#sec:multikey}

To test whether real v0.7 `keygen_preset_seeded` keys leak finite-size statistical signatures across graph cycles, combinadic row ranks, variable-parity $M = V R_1$ density, sender-cache weights, or joint $[H \mid T]$ spectra, we audited $50$ consecutive Rust keys (`seeds 101..150`, sampling $128$ planted hosts per key for $6{,}400$ hosts per preset) on both Ephemeral and Static, plus a 3-seed structural check on Static256 and a 5-key variable-parity $M = V R_1$ audit across all three presets. @tbl:multikey-audit reports the v0.7 distinguisher battery.

| Structural Check or Distinguisher | `Preset::Ephemeral` (Seeds 101-150) | `Preset::Static` (Seeds 101-150) |
| :----------------------------------------------- | :----------------------------- | :----------------------------- |
| Wire length, exact degree $12$, lex order, $VH = 0$, $0$ dup. triples | $50/50$ pass ($0$ duplicates) | $50/50$ pass ($0$ duplicates) |
| Exact projection identity $V T = G_{\mathrm{ECC}}$ (first 5 keys) | $5/5$ pass | $5/5$ pass |
| Variable-parity $M = V R_1$ density ($d_1 \in \{15,16\}$, 5 keys) | $35.21\%$ ($50.92\%$ odd, $\mathbf{1}\notin\ker M$: $5/5$) | $31.87\%$ ($50.01\%$ odd, $\mathbf{1}\notin\ker M$: $5/5$) |
| Realized host girth ($6{,}400$ sampled hosts: mean, `[min, max]`) | $7.923$, `[2, 8]` | $7.922$, `[2, 8]` |
| Sampled hosts containing a parallel edge (mean) | $0.0128$ | $0.0130$ |
| Empirical 2-core $(n_{\mathrm{core}}, m_{\mathrm{core}})$ at $\alpha = 0.50$ vs. Molloy model | $(15{,}688.2, 16{,}494.2)$ vs. $(15{,}707.6, 16{,}516.8)$ | $(17{,}424.9, 18{,}317.7)$ vs. $(17{,}423.8, 18{,}321.4)$ |
| Planted blocks surviving intact at $\alpha = 0.50$ | $0 / 50$ keys ($0$ blocks) | $0 / 50$ keys ($0$ blocks) |
| Empirical / analytical 2-core peeling + residual ISD | $162.43$ / $161.92$ bits | $162.29$ / $161.77$ bits |
| Sender-cache $T$ row-weight AUROC ($50$ keys) | $0.5004$ | $0.4997$ |
| Adjacent-row $T$ inner-product overlap AUROC (first 10 keys) | $0.5003$ | $0.5002$ |
| Normalized $[H \mid T]$ top / bottom singular-vector AUROC (10 keys) | $0.5006$ / $0.4991$ | $0.4996$ / $0.5003$ |
| 1-hop non-backtracking $\mathrm{NB}_6 / \mathrm{NB}_8 / \mathrm{NB}_{10}$ AUROC (10 keys, 200 anchors) | $0.4995$ / $0.5018$ / $0.4990$ | $0.5000$ / $0.4997$ / $0.4985$ |
| Combinadic rank two-sample KS (planted vs. background, 50 keys) | median $p = 0.2255$; $1/50$ at $p < 0.01$ | median $p = 0.1868$; $3/50$ at $p < 0.01$ |
| Combinadic rank-gap KS vs. 10 pooled degree-matched nulls | mean $p = 0.7007$ | mean $p = 0.6734$ |

: Summary of the v0.7 50-key structural and statistical distinguisher audit across `Preset::Ephemeral` and `Preset::Static`, plus the 5-key variable-parity $M = V R_1$ density/kernel check. {#tbl:multikey-audit}

Across all $6{,}400$ sampled hosts per preset, girth-8 repair preserves realized host girth $7.923$ (Ephemeral) and $7.922$ (Static), while the parallel-edge block fraction ($0.0128$ and $0.0130$) closely tracks $1 - e^{-\lambda_{\mathrm{doubles}}}$. Every row-weight, inner-product overlap, normalized $[H \mid T]$ singular-vector, and non-backtracking cycle AUROC lies within $0.002$ of the uninformative $0.5000$ baseline.

**Variable-parity $M = V R_1$ density and kernel elimination.** Under the legacy fixed even-weight expander ($d_1 = 6$), every row of $M = V R_1$ had strictly even Hamming weight ($\mathbf{1}_{2L} \in \ker(M)$ deterministically) and low row density ($16.9\%$ Ephemeral, $16.2\%$ Static, $13.2\%$ Static256). Switching to variable-parity $d_1 \in \{15, 16\}$ in v0.7 raises empirical $M$ row density to **`35.21%`** (Ephemeral, theory $35.21\%$), **`31.87%`** (Static, theory $31.87\%$), and **`27.37%`** (Static256, theory $27.37\%$), restores unbiased row parity ($50.92\%$, $50.01\%$, and $49.73\%$ odd-weight rows), yields $5/5$ $\mathbf{1}_{2L} \notin \ker(M)$ and $5/5$ full $\mathbb{F}_2$ rank $L$ on every preset, and pushes $\mathrm{RM}(3,5)$ weight-4 parity projections $u^\top M \in \ker^L(\tilde{P})$ to near-half-weight ($\mathrm{wt}(u^\top M) \approx 1{,}270.1$, $1{,}509.7$, and $3{,}678.2$, with ambient coset sizes $\ge 2^{2411}$, $2^{2915}$, and $2^{7375}$).

**Full-graph Hashimoto spectrum, 4-cycle assortativity, and combinadic-rank KS diagnosis.** A targeted revision audit on the $(3,12)$-biregular graph family further verified three structural properties: (i) full-graph Ihara-Bass Hashimoto non-backtracking spectra over 5 planted vs. 5 degree-matched null keys sit tightly on the bipartite Ramanujan bulk radius $22^{1/4} = 2.1657$ (max nontrivial $|\mu|$ mean $2.1713$ planted vs. $2.1658$ null on Ephemeral; $2.1734$ vs. $2.1695$ on Static; direct eigenvector residual $\|Kz - \mu z\|_2/\|z\|_2 \le 3.93 \times 10^{-15}$); (ii) although segregating the $q = 1 - Lk/m$ background stub pool produces a theoretical background 4-cycle rate $\frac{240}{m} + \frac{2}{qm}$ vs. $\frac{242}{m}$ planted, row-level 4-cycle, 1-hop, and 2-hop assortativity AUROCs sit at $0.4991\text{--}0.5008$ across all three presets; and (iii) exact column-permutation testing ($B = 199$ permutations over 50 keys) confirmed zero directional rank bias (sign-test $p \ge 0.065$) and showed that the apparent excess of small i.i.d. KS $p$-values arises from $1.77\times\text{--}2.45\times$ within-block column-sharing variance inflation rather than sequential Fenwick depletion—under the column-permutation test, nominal calibration is restored ($0/50$ and $1/50$ at $p < 0.01$; $3/50$ at $p < 0.05$; median $p = 0.473$ and $0.583$).

A separate v0.7 Static256 structural check used three keys (seeds 101 to 103): all $3/3$ keys passed structural checks with degree 12 on all $221{,}366$ columns, $0$ duplicate row triples, $VH=0$, $VT=G_{\mathrm{ECC}}$, and $T$-weight AUROCs of `0.5003`, `0.4990`, and `0.5003`.

## Active Cryptanalysis: Kikuchi Spectra and XOR-SAT {#sec:active-cryptanalysis}

### Exact Small-$n$ Kikuchi Spectral Audit

Higher-order Kikuchi matrices [@wein2019kikuchi; @schmidhuber2025quartic; @schmidhuber2026sharp] lift sparse parity-check hypergraphs onto $\ell$-element column subsets $\binom{[n]}{\ell}$. For Isograph's $(3, c)$-biregular public graph $H$, cancelling a shared column $v \in [n]$ between two incident 3-sparse rows $(v, a, b)$ and $(v, x, y)$ with $\{a, b\} \cap \{x, y\} = \emptyset$ produces a derived weight-4 relation $\{a, b, x, y\}$ ("cross-row 4-XOR"), inducing $4$ directed balanced swaps $(\{a, x\} \leftrightarrow \{b, y\},\; \{a, y\} \leftrightarrow \{b, x\})$. On vertex set $\binom{[n]}{\ell}$, the balanced 4-clause Kikuchi operator $K_\ell^{\mathrm{bal}}$ connects $S, T \in \binom{[n]}{\ell}$ whenever $S \triangle T = \{a, b, x, y\}$ splits as $|S \setminus T| = |T \setminus S| = 2$ along one such cross-row swap.

Inside a planted cubic host $B$ touching $p = 3k/2$ columns (where every column $v \in B$ has internal degree $2$, contributing $1$ derived 4-clause $\{a, b, x, y\} \subset B$ of 4 distinct columns whenever $G_{\mathrm{host}}$ has girth $> 3$), there are $p$ internal 4-clauses, each generating $4$ ordered cross-row pair swaps out of the $6$ ways to split $\{a, b, x, y\}$ into two pairs. Choosing $2$ of the $\ell$ elements of $S \subset B$ and $2$ of the $p - \ell$ elements of $B \setminus S$ yields the raw internal planted degree

$$
\bar{d}_\ell^{\mathrm{pl}}(B) = \frac{4 p \binom{\ell}{2} \binom{p - \ell}{2}}{\binom{p}{4}} = \frac{4 p\,\ell(\ell - 1)(p - \ell)(p - \ell - 1)}{p(p - 1)(p - 2)(p - 3)}.
$$ {#eq:kikuchi-raw-deg}

Crucially, however, $K_\ell^{\mathrm{bal}}$ contains degenerate commuting 2-cycles whenever two swaps act on disjoint pairs of $S$, which carry no information about global parity cycles. Requiring consecutive steps in a non-backtracking Kikuchi walk to overlap on at least one newly introduced column (non-commuting branching [@wein2019kikuchi]) restricts the next step at $\ell \ge 3$ to pair one of the $2$ fresh columns with one of the $\ell - 2$ spectator columns of $S$, giving the cross-row non-commuting branching parameter:

$$
\beta_\ell^{\mathrm{bal}}(B) = \frac{12(\ell - 2)}{p - 4}\left(\frac{p - \ell}{p - 4}\right)^2 \qquad (p = \tfrac{3}{2}k,\; \ell \ge 3),
$$ {#eq:beta-nc}

while the conservative sizing proxy `kikuchi_nc_work` retains all $6$ pairings ($12 \mapsto 18$) and drops the $< 1$ finite-size attenuation $((p-\ell)/(p-4))^2$, setting $\ell^\star = \min\{\ell \ge 4 : \frac{18(\ell - 2)}{3k/2 - 4} > 1\}$ and counting active transitions $2\binom{c}{2}n\binom{n - 4}{\ell^\star - 2}$ (`141.71` classical bits at $\ell^\star = 11$ for v0.7 Ephemeral, `143.21` bits at $\ell^\star = 11$ for v0.7 Static, and `278.31` bits at $\ell^\star = 19$ for Static256).

To test empirically whether spectral localization onto planted $\ell$-subsets $\binom{B}{\ell}$ is governed by raw degree $\bar{d}_\ell^{\mathrm{pl}} > 1$ or by non-commuting branching $\beta_\ell^{\mathrm{bal}} > 1$, we constructed exact symmetric normalized operators $\widetilde{K}_\ell^{\mathrm{bal}} = D^{-1/2} K_\ell^{\mathrm{bal}} D^{-1/2}$ ($\ell \in \{2, 3\}$) and bipartite 3-XOR operators $\widetilde{M}_2^{(3)} = D_L^{-1/2} M_2^{(3)} D_R^{-1/2}$ ($M_2^{(3)}[S, T] = \mathbf{1}_{\{S \triangle T \in H\}}$ for $|S|=2, |T|=3$) across $3$ planted keys and $3$ degree-matched nulls per grid point. Across all $24$ grid points at $\ell = 2$ ($n \in \{72, 96, 120, 180\}, c \in \{6, 9, 12\}, k \in \{8, 12, 16, 20\}$), neither $\widetilde{K}_2^{\mathrm{bal}}$ nor $\widetilde{M}_2^{(3)}$ produced any positive spectral outlier ($\Delta\lambda_2 \le +0.065$, $M_2^{(3)}$ AUROC $\in [0.461, 0.530]$). At $\ell = 3$ ($n \in \{48, 60\}$, $\binom{60}{3} = 34{,}220$), @tbl:kikuchi-l3 and @fig:kikuchi-localization demonstrate a sharp transition:

- At **$k = 8$** ($p = 12$, where $\beta_3^{\mathrm{bal}} = 1.898 > 1$ and $\bar{d}_3^{\mathrm{pl}} = 1.745 > 1$), eigenvector localization $\max_{j \in \{2,3,4\}} \mathrm{AUROC}(v_j^2)$ rises cleanly to **`0.608-0.668`** across all six $(n, c)$ pairs.
- At **$k = 12$** ($p = 18$), **raw degree remains supercritical ($\bar{d}_3^{\mathrm{pl}} = 1.235 > 1$) while non-commuting branching crosses below $1$ ($\beta_3^{\mathrm{bal}} = 0.984 < 1$)**: $v_2$ localization drops abruptly to `0.508-0.550` (`0.530-0.596` max over $v_2, v_3, v_4$), and collapses further to `0.489-0.541` at **$k = 16$** ($\beta_3^{\mathrm{bal}} = 0.661$, $\bar{d}_3^{\mathrm{pl}} = 0.949$), with $|\Delta\lambda_2| \le 0.079$ throughout.

| $(n, c)$ | $\bar{d}_3^{\mathrm{bk}}$ | $\lambda_2^{\mathrm{pl}}$ ($k = 8 / 12 / 16$) | $\lambda_2^{\mathrm{nu}}$ ($k = 8 / 12 / 16$) | $\Delta\lambda_2$ ($k = 8 / 12 / 16$) | $\mathrm{AUROC}(v_2^2)$ ($k = 8 / 12 / 16$) | $\mathrm{AUROC}_{\max}$ ($k = 8 / 12 / 16$) |
| :--------: | --------: | --------------------: | --------------------: | ----------------------: | --------------------: | --------------------: |
| $(48, 6)$ | 7.327 | 0.829 / 0.830 / 0.845 | 0.841 / 0.833 / 0.885 | $-0.012 / -0.003 / -0.041$ | 0.566 / 0.550 / 0.541 | **0.668** / 0.577 / 0.547 |
| $(48, 9)$ | 17.584 | 0.696 / 0.706 / 0.695 | 0.690 / 0.688 / 0.693 | $+0.006 / +0.018 / +0.002$ | **0.616** / 0.519 / 0.515 | **0.616** / 0.538 / 0.540 |
| $(48, 12)$ | 32.237 | 0.624 / 0.620 / 0.609 | 0.618 / 0.608 / 0.608 | $+0.005 / +0.012 / +0.001$ | **0.602** / 0.508 / 0.498 | **0.608** / 0.530 / 0.538 |
| $(60, 6)$ | 5.891 | 0.873 / 0.937 / 0.963 | 0.952 / 0.958 / 0.952 | $-0.079 / -0.022 / +0.011$ | 0.564 / 0.538 / 0.503 | **0.616** / 0.570 / 0.528 |
| $(60, 9)$ | 14.139 | 0.716 / 0.728 / 0.725 | 0.708 / 0.721 / 0.729 | $+0.009 / +0.007 / -0.004$ | 0.505 / 0.536 / 0.489 | **0.618** / 0.596 / 0.511 |
| $(60, 12)$ | 25.922 | 0.641 / 0.633 / 0.637 | 0.641 / 0.643 / 0.632 | $-0.001 / -0.010 / +0.006$ | 0.512 / 0.538 / 0.498 | **0.623** / 0.557 / 0.533 |

: Exact normalized balanced 4-clause Kikuchi $\widetilde{K}_3^{\mathrm{bal}}$ spectral results across $n \in \{48, 60\}$, $c \in \{6, 9, 12\}$, $L = 2$, and $k \in \{8, 12, 16\}$, where $\bar{d}_3^{\mathrm{pl}} = 1.745 / 1.235 / 0.949$ and $\beta_3^{\mathrm{bal}} = \mathbf{1.898} / 0.984 / 0.661$ across all rows (3 planted seeds and 3 degree-matched nulls per point). {#tbl:kikuchi-l3}

```{=latex}
\begingroup
\setkeys{Gin}{width=\linewidth,height=\textheight,keepaspectratio}
```

![Eigenvector localization $\mathrm{AUROC}_{\max}(v_2, v_3, v_4)$ of exact normalized $\widetilde{K}_3^{\mathrm{bal}}$ matrices across $n \in \{48, 60\}$ and $c \in \{6, 9, 12\}$, collapsing once $\beta_3^{\mathrm{bal}} < 1$ at $k = 12$ even though raw degree $\bar{d}_3^{\mathrm{pl}} = 1.235 > 1$.](figures/fig_kikuchi_localization.pdf){#fig:kikuchi-localization}

```{=latex}
\endgroup
```

### Sub-GV XOR-SAT Ladders and Paired Ablations

To test whether CDCL + native Gaussian-elimination XOR-SAT solvers (`pycryptosat` / CryptoMiniSat 5.18.1 [@soos2009cryptominisat] with native `add_xor_clause` for $v^\top H = 0$ and a bidirectional Sinz sequential counter [@sinz2005cardinality] enforcing $\sum_{i=1}^m v_i = k$) can exploit Isograph's cubic-host topology or sparse-factored $T = R_1\tilde{P}$, one must operate in the *sub-Gilbert-Varshamov* (unique-cover) regime where accidental weight-$k$ dual codewords do not swamp the solver. In a uniform $(3, c)$-biregular configuration model on $m$ rows and $n$ columns ($3m = cn$ total half-edges), we derive the leading-order expected number $\mathbb{E}[N_k]$ of degree-2 weight-$k$ even covers explicitly:

1. There are $\binom{m}{k}$ ways to select $k$ rows, which collectively present $3k$ row half-edges.
2. To pair all $3k$ half-edges into $p = 3k/2$ columns of internal multiplicity $2$, choose a subset of $p = 3k/2$ columns out of $n$ in $\binom{n}{3k/2}$ ways, and on each chosen column select $2$ of its $c$ column half-edges in $\binom{c}{2}$ ways, yielding $\binom{n}{3k/2}\binom{c}{2}^{3k/2}$ target sets of $3k$ column half-edges.
3. In the uniform bijection between the $3m$ row half-edges and $3m$ column half-edges, the unordered set of $3k$ column half-edges matched to the $3k$ chosen row half-edges is uniformly distributed over all $\binom{3m}{3k}$ subsets of size $3k$, so any specific target set is hit with probability $1 / \binom{3m}{3k}$.

Multiplying these three exact factors gives

$$
\mathbb{E}[N_k] = \frac{\binom{m}{k}\,\binom{n}{3k/2}\,\binom{c}{2}^{3k/2}}{\binom{3m}{3k}}.
$$ {#eq:subgv-expectation}

*(Note: in dense small-instance ladders with $n \in \{3k, 4k\}$ where $k/m \in [0.083, 0.125] > \delta_{\mathrm{GV}} \approx 0.0417$, $\mathbb{E}[N_k] \gg 1$ and CryptoMiniSat returns accidental ambient codewords in $\sim 0.02\text{ s}$ even on unplanted nulls with $0\%$ planted recovery for $k \ge 8$.)* Setting $n = 36k, m = 72k$ at $c = 6$ (and $n = 180k, m = 720k$ at $c = 12$) keeps $\mathbb{E}[N_k] \le 0.125 \ll 1$. @tbl:subgv-sat and @fig:xor-sat-scaling report the sub-GV scaling ladders:

- On the $c = 6$ unique-cover ladder (`time_limit = 45s`, 5 seeds/rung), every solved null trial returned `UNSAT` (`5/5` at $k=4$, `4/5` at $k=6$), confirming $\mathbb{E}[N_k] \ll 1$. Planted Isograph median solve time jumped **$68.7\times$** from $k = 4$ (`0.20s`, `5/5`) to $k = 6$ (`13.73s`, `5/5`, uncensored exponential slope **`3.05` $\log_2(\text{s})/k$**; censored slope `1.96` $\log_2(\text{s})/k$) and hit the 45s wall at $k \ge 8$ (`1/5` at $k=8$, `0/5` at $k=10, 12$), matching unstructured planted even covers (`0.42s` $\to$ `15.24s` $\to$ `0/5` at $k=8$).
- At the column degree $c = 12$ used by all three presets (`n = 180k, m = 720k`, `time_limit = 60s`), CryptoMiniSat solved **`0/3` within 60 s even at $k = 4$** (`n = 720, m = 2880`), and raising planted density $20\times$ ($L = 20$ at $k = 6$) yielded only `1/3` solves within 60s.

| Ladder & Rung $(c, k, n, m, L)$ | $\mathbb{E}[N_k]$ | Planted Isograph (`S/U/T`, pl, med, IQR) | Unstructured Even Cover (`S/U/T`, pl, med) | Degree-Matched Null (`S/U/T`, med) |
| :------------------------ | -------------: | :--------------------------------- | :------------------------------ | :------------------------ |
| $c=6$: $(6, 4, 144, 288, 1)$ | $1.06 \times 10^{-1}$ | `5/0/0`, pl `4/5`, **0.20s** (0.33s) | `5/0/0`, pl `5/5`, **0.42s** | `0/5/0` (`UNSAT`), **1.22s** |
| $c=6$: $(6, 6, 216, 432, 1)$ | $5.41 \times 10^{-2}$ | `5/0/0`, pl `5/5`, **13.73s** (7.33s) | `5/0/0`, pl `5/5`, **15.24s** | `0/4/1` (`UNSAT`), **42.14s** |
| $c=6$: $(6, 8, 288, 576, 1)$ | $2.90 \times 10^{-2}$ | `1/0/4`, pl `1/5`, **$>45$ s** | `0/0/5`, pl `0/5`, **$>45$ s** | `0/0/5`, **$>45$ s** |
| $c=6$: $(6, 10, 360, 720, 1)$ | $1.60 \times 10^{-2}$ | `0/0/5`, pl `0/5`, **$>45$ s** | `2/0/3`, pl `2/5`, **$>45$ s** | `0/0/5`, **$>45$ s** |
| $c=6$: $(6, 12, 432, 864, 1)$ | $9.04 \times 10^{-3}$ | `0/0/5`, pl `0/5`, **$>45$ s** | `0/0/5`, pl `0/5`, **$>45$ s** | `0/0/5`, **$>45$ s** |
| $c=12$: $(12, 4, 720, 2880, 1)$ | $1.25 \times 10^{-1}$ | `0/0/3`, pl `0/3`, **$>60$ s** | `0/0/3`, pl `0/3`, **$>60$ s** | `0/0/3`, **$>60$ s** |
| $c=12$: $(12, 6, 1080, 4320, 1)$ | $6.94 \times 10^{-2}$ | `0/0/3`, pl `0/3`, **$>60$ s** | `0/0/3`, pl `0/3`, **$>60$ s** | `0/0/3`, **$>60$ s** |
| $c=12$: $(12, 6, 1080, 4320, 20)$ | $6.94 \times 10^{-2}$ | `1/0/2`, pl `1/3`, **$>60$ s** | `0/0/3`, pl `0/3`, **$>60$ s** | *(density control)* |

: Sub-GV unique-cover CryptoMiniSat 5.18.1 XOR-SAT scaling ladders. S/U/T gives SAT, UNSAT, and timeout counts. The label pl gives exact planted-block hits. $>45$ s and $>60$ s denote right-censored medians that the solver did not reach within its time limit. {#tbl:subgv-sat}

```{=latex}
\begingroup
\setkeys{Gin}{width=\linewidth,height=\textheight,keepaspectratio}
```

![Sub-GV unique-cover CryptoMiniSat 5.18.1 median solve times on the $c = 6, n = 36k, m = 72k, L = 1$ ladder. Open markers indicate right-censored medians above the 45 s limit.](figures/fig_xor_sat_scaling.pdf){#fig:xor-sat-scaling}

```{=latex}
\endgroup
```

Finally, @tbl:paired-ht reports the rank-clean paired $(H, T_{\mathrm{sparse}} = R_1\tilde{P})$ vs. $(H, T_{\mathrm{dense}})$ ablation ($d_{\mathrm{msg}} = 12, L = 8$, so $2L = 16 > d_{\mathrm{msg}}$ with verified $\mathrm{rank}_{\mathbb{F}_2}(T_{\mathrm{sparse}}) = \mathrm{rank}_{\mathbb{F}_2}(T_{\mathrm{dense}}) = 12$ on all $12/12$ matched seeds per rung, `time_limit = 30s`, enforcing $v^\top H = 0$ and $v^\top T = g_0$). With rank-cap contamination eliminated, no statistically significant advantage exists for $T_{\mathrm{sparse}}$ over $T_{\mathrm{dense}}$ at any rung (Wilcoxon two-sided $p \ge 0.11$ everywhere; target-block $V_0$ recovery matches closely across all rungs). In all three production presets, $2L \in \{2{,}560,\; 3{,}072,\; 7{,}680\} \gg d_{\mathrm{msg}} \in \{128,\; 256\}$, so the inner dimension never caps the rank of $T_{\mathrm{sparse}}$.

| $k$ | $(n, m, L)$ | $H + T_{\mathrm{sparse}}$ (`S/U/T`, $V_0$, med / unc) | $H + T_{\mathrm{dense}}$ (`S/U/T`, $V_0$, med / unc) | Paired `W/L/T` & Two-Sided $p$ |
| ---: | :-----------: | :------------------------------------ | :----------------------------------- | :----------------------------- |
| 6 | $(24, 96, 8)$ | `12/0/0`, $V_0 = 10/12$, **2.12s** / 2.12s | `12/0/0`, $V_0 = 10/12$, **3.08s** / 3.08s | `6W / 6L / 0T`, $p = 0.4697$ |
| 8 | $(24, 96, 8)$ | `12/0/0`, $V_0 = 1/12$, **4.75s** / 4.75s | `12/0/0`, $V_0 = 0/12$, **6.88s** / 6.88s | `9W / 3L / 0T`, $p = 0.1099$ |
| 10 | $(30, 120, 8)$ | `12/0/0`, **$V_0 = 0/12$**, **9.17s** / 9.17s | `10/0/2`, **$V_0 = 0/12$**, **3.59s** / 1.28s | `5W / 7L / 0T`, $p = 0.9697$ |
| 12 | $(36, 144, 8)$ | `11/0/1`, **$V_0 = 0/12$**, **5.82s** / 3.52s | `11/0/1`, **$V_0 = 0/12$**, **2.86s** / 2.80s | `4W / 8L / 0T`, $p = 0.7334$ |

: Rank-clean paired $(H, T_{\mathrm{sparse}} = R_1\tilde{P})$ vs. $(H, T_{\mathrm{dense}})$ XOR-SAT ablation ($d_{\mathrm{msg}} = 12$, $L = 8$, $2L = 16 > 12$, verified full rank $12/12$ per rung, $12$ matched seeds/rung, `time_limit = 30s`). {#tbl:paired-ht}

## Quantum Security and the Quartic Kikuchi Question {#sec:quantum}

@tbl:quantum-audit evaluates post-quantum concrete work factors across Grover-accelerated ISD [@bernstein2010grover; @kachigartillich2017] and quantum Kikuchi algorithms [@schmidhuber2025quartic; @schmidhuber2026sharp] for the locked v0.7 presets.

| Quantum Attack Surface | Ephemeral | Static | Static256 | Status |
| :----------------------------------- | ----------------: | ----------------: | ------------------------: | :---------------------- |
| **Quantum CT ISD** (`0.5x SDEst` Grover LB) | 72.80 | 81.95 | 156.81 | $\ge 64$ / $\ge 128$ bits |
| **Quantum CT ISD** (Kachigar-Tillich `~0.58x SDEst` [@kachigartillich2017]) | 84.44 | 95.06 | 181.90 | $\ge 64$ / $\ge 128$ bits |
| **Quantum Key-Recovery ISD** (`0.5x` Dual / `0.5x` Peeling `SDEst`) | 105.93 / 88.12 | 106.04 / 88.12 | 202.87 / 165.95 | $\ge 64$ / $\ge 128$ bits |
| **Ambient 3-Sparse CT Kikuchi** (Quadratic / Quartic) | $> 6{,}500$ / $> 3{,}200$ | $> 7{,}700$ / $> 3{,}800$ | 37,479.66 / 18,739.83 | Unaffected ($> 3{,}200$ bits) |
| **Planted NC Kikuchi** ($\ell^\star = 11 / 11 / 19$, classical `141.71 / 143.21 / 278.31`, Quadratic `0.5x`) | **70.86** | **71.60** | **139.16** | $\ge 64$ / $\ge 128$ bits |
| **Planted NC Kikuchi Tightened** ($\ell = 10 / 10 / 18$, classical `129.57 / 130.91 / 264.65`, Quadratic `0.5x`) | **64.78** | **65.46** | **132.32** | **All presets clear target** |
| **Planted NC Kikuchi** ($\ell^\star / \ell^\star{-}1$, **Hypothetical Quartic `0.25x`**) | **35.43** *(32.39)* | **35.80** *(32.73)* | **69.58** *(66.16)* | **Open warning (Cat. 1 $< 64$ bits)** |

: Post-quantum work-factor audit ($\log_2$ operations) for the locked v0.7 presets. Ephemeral and Static are compared against 64 quantum bits; Static256 is compared against 128 quadratic bits and 64 hypothetical quartic bits. {#tbl:quantum-audit}

Under standard quadratic amplitude amplification (`0.5x` classical exponent) and Kachigar-Tillich quantum ISD (`0.58x` [@kachigartillich2017]), all ISD surfaces and **all three presets' exact-degree tightened ($\ell = \ell^\star - 1$) planted Kikuchi state counts** now clear their quadratic quantum targets cleanly (`64.78` bits Ephemeral, `65.46` bits Static, and `132.32` bits Static256), resolving the v0.6 Ephemeral $k=88$ tightened Kikuchi deficit.

**Analysis of the Quartic Quantum Kikuchi Question.** Schmidhuber, O'Donnell, Kothari, and Babbush [@schmidhuber2025quartic] (`arXiv:2406.19378`) and Schmidhuber and Hastings [@schmidhuber2026sharp] (`arXiv:2607.29672`) recently proved that for planted noisy $k$-XOR (sparse LPN), preparing a *guiding state* from the signed right-hand side vector $y \in \{\pm 1\}^m$ and applying Hamiltonian simulation / quantum phase estimation to a normalized level-$\ell$ Kikuchi adjacency operator achieves a **quartic ($0.25\times$) quantum speedup** in $\log(\text{space})$ qubits over the classical $n^{\Theta(\ell)}$ Kikuchi state dimension. On Isograph's **ambient 3-sparse ciphertext** ($m = 4n$), even a $0.25\times$ exponent leaves $> 3{,}200$ quantum bits. On the **public-key planted cover**, however, if a $0.25\times$ exponent applied directly to the planted non-commuting Kikuchi state counts (`141.71` and `143.21` classical bits), quantum key recovery would fall to **`35.43` bits** (Ephemeral) and **`35.80` bits** (Static).

Whether [@schmidhuber2025quartic; @schmidhuber2026sharp] transfers to Isograph's public-key problem is a nontrivial open question for three technical reasons:

1. *Absence of a signed right-hand side guiding state:* In noisy $k$-XOR, the ciphertext provides noisy clause signs $(-1)^{y_i}$ whose tensor lift constructs an initial guiding state with $\Omega(n^{-\ell/4})$ overlap onto the planted assignment eigenvector $x^{\otimes \ell}$. In Isograph key recovery, the attacker sees only an unsigned $(3, 12)$-biregular hypergraph $H$ searching for a sparse *dual* subset $V_b \subset [m]$ ($v^\top H = 0$) with no right-hand side vector and non-commuting swaps submerged inside an ambient degree bulk ($\bar{d}_\ell^{\mathrm{bk}} \gg \bar{d}_\ell^{\mathrm{pl}}$, cf. @tbl:kikuchi-l3).
2. *Polynomial block-encoding and walk-length prefactors:* Even when guiding-state overlap holds, quantum phase estimation incurs $\mathrm{poly}(n, \ell, \bar{d}_\ell^{\mathrm{bk}})$ gate overhead per step that is non-negligible at $\ell^\star = 11$, $n \approx 4 \times 10^4$.
3. *Exact re-sizing if quartic scaling applies:* Should a guiding-state-free quartic quantum Kikuchi algorithm be discovered for planted non-commuting covers, achieving $0.25 \log_2 \mathrm{states}(\ell^\star) \ge 64$ requires $\log_2\bigl(2\binom{c}{2}n\binom{n-4}{\ell^\star - 2}\bigr) \ge 256$ classical bits together with packing feasibility $m = 4n \ge 1.25 L k$. Solving `kikuchi_nc_work(n, 12, k) >= 256` jointly with $4n \ge 1.25 L k$ yields:
   - For $L = 1{,}280$ (Ephemeral): $k \ge 208$ ($\ell^\star = 20$) and $n \ge \lceil 1.25 \times 1{,}280 \times 208 / 4 \rceil = 83{,}200 \to 92{,}800$ ($m = 371{,}200$, giving `268.07` classical / `67.02` quartic bits).
   - For $L = 1{,}536$ (Static): $k \ge 196$ ($\ell^\star = 19$) and $n \ge 105{,}600$ ($m = 422{,}400$, giving `259.09` classical / `64.77` quartic bits).

For Static256 the main and tightened planted-work estimates are $139.16$ and $132.32$ with quadratic scaling, above the 128-bit comparison. They are $69.58$ and $66.16$ with hypothetical quartic scaling, above the 64-bit comparison. A 128-bit quartic target would require $512$ tightened classical bits. At $c=12$ and $k=254$, that requires $n=130{,}001{,}412$, with the encoded graph alone projected at $3.10$ GiB. This exceeds the current wire limit and is impractical for this parameter family.

# Implementation, Constant-Time Audit, and Benchmarks {#sec:implementation}

## Native Rust Architecture and Benchmarks {#sec:rust-bench}

The Rust implementation enforces `#![forbid(unsafe_code)]`, has four external runtime dependencies (`sha3`, `rayon`, `getrandom`, and `zeroize`), and exposes panic-safe online deserialization and KEM/PKE entrypoints. Three engineering choices govern performance and interoperability:

1. **Deterministic parallel host generation:** Separating sequential Fenwick column allocation from indexed `Isograph Host Block v1` `rayon` parallel host generation produces byte-for-byte identical keys across arbitrary thread counts and matches the Python reference test vectors (`265.1 ms` Ephemeral, `339.3 ms` Static, and `1.854 s` Static256 across 10 trials).
2. **Oblivious bit-sliced secret projection and constant-time fixed-weight sampling:** To avoid secret-dependent memory indexing `ct[v_rows[b][j]]` during `decrypt_ct`, `SecretKey::from_rows` precomputes two length-$m$ arrays (`owner_word[row] = block / 64` or `0xFF` for background rows; `owner_bit[row] = 1u64 << (block % 64)` or `0`), and `project_planted` streams linearly across all $m$ ciphertext bits, XORing `b_mask & ct_eq_u32_mask(word, target_w)` across all $L / 64 \in \{20, 24, 60\}$ output 64-bit words on every row. Encryption samples exact constant-weight noise $e \leftarrow \mathcal{S}_{m, w_{\mathrm{ct}}}$ via branchless backward Floyd/Sendrier sampling (`fixed_weight_words_ct`) using 192-bit multiply-shift draws, 6-step barrel-shift `ct_bit_u64`, and oblivious scatter with `zeroize` on drop.
3. **Optional returning-sender cache:** Precomputing $T = R_1 \tilde{P}$ eliminates per-ciphertext variable-parity SHAKE-256 expansion in the row cursor. The `SenderCache` packs $m$ `u128` words for Ephemeral and Static, using $2.49\text{ MiB}$ ($2{,}606{,}592\text{ B}$) and $2.76\text{ MiB}$ ($2{,}891{,}392\text{ B}$), respectively. For Static256 it packs $2m$ `u128` words in $27.02\text{ MiB}$ ($28{,}334{,}848\text{ B}$). Cached encapsulation emits bit-identical ciphertexts and runs $24.3\times$ faster on Ephemeral ($33.68$ to $1.39\text{ ms}$), $22.8\times$ faster on Static ($37.99$ to $1.67\text{ ms}$), and $14.8\times$ faster on Static256 ($203.80$ to $13.75\text{ ms}$).

| Operation | Trials | Ephemeral Median | Static Median | Static256 Median |
| :------------------------------------------------ | -----: | ------------------------: | ------------------------: | --------------------------: |
| `pke::keygen_preset_seeded` (`rayon` parallel) | 10 | `265.1 ms` | `339.3 ms` | `1.854 s` |
| `PublicKey::to_bytes` (Elias-Fano encode) | 10 | `2.36 ms` | `2.75 ms` | `13.12 ms` |
| `PublicKey::from_bytes` (validate and decode) | 10 | `18.71 ms` | `21.11 ms` | `114.79 ms` |
| `pke::compile_sender_cache` ($T = R_1\tilde{P}$) | 10 | `32.51 ms` | `35.77 ms` | `218.52 ms` |
| `kem::encaps` (cached / cold) | 30 | `1.39 ms` / `33.68 ms` | `1.67 ms` / `37.99 ms` | `13.75 ms` / `203.80 ms` |
| `kem::decaps` with FO re-encryption (cached / cold) | 100 | `3.30 ms` / `36.58 ms` | `4.21 ms` / `39.95 ms` | `41.61 ms` / `233.16 ms` |
| `pke::decrypt_ct` (oblivious project + CT `RM-RS` decode) | 100 | **`1.83 ms`** | **`2.44 ms`** | **`27.58 ms`** |

: Native Rust v0.7 `--release` benchmark medians on a desktop workstation (seed 101; 10 keygen trials; testbed specifications and reproduction commands appear in Computational Supplement Section S1). {#tbl:rust-bench}

### Implementation Assurance Stack

Beyond unit, KAT, and cross-language Rust/Python interoperability tests (`39` Rust unit tests + KAT + doctest; `79` `pytest` tests; bit-exact `rust_interop.py` across all three presets), Isograph v0.7 is hardened by five automated assurance layers:

- **Memory safety & supply chain:** Crate-wide `#![forbid(unsafe_code)]` with `cargo-audit v0.23.0` scanning all 36 resolved crate dependencies against 1,627 RustSec advisories (**0 vulnerabilities**, enforced in CI).
- **Undefined-behavior verification (Miri):** `cargo +nightly miri test` passes `13/13` targeted codec, wire, XOF, $\mathbb{F}_2$, and PKE unit tests with **0 UB** and 0 provenance violations.
- **Coverage-guided fuzzing (`cargo-fuzz` / libFuzzer):** An isolated fuzz workspace (`rust/fuzz/`) runs **5 fuzz targets** (`fuzz_isog`, `fuzz_isgs`, `fuzz_isgk`, seeded `fuzz_decrypt_decaps`, and seeded `fuzz_codec_decode`) totaling **$\sim 22.45\text{M}+$ executions** with **0 crashes** (including `8.84M`, `9.65M`, and `3.89M` wire-parser executions plus seeded ciphertext and direct codec fuzzing).
- **Bounded model checking (AWS Kani CBMC):** `kani-verifier 0.68.0` / `CBMC 6.11.0` verifies **`17/17` Rust MIR proof harnesses** (enforced in the `kani.yml` CI workflow) covering `rm_decode`, `berlekamp_ct` guard overflow, `gf_mul_ct` and `gf_inv_ct`, `ct_equal_ct`, backward Floyd distinctness and bounds, 192-bit multiply-shift bounds, `ct_bit_u64`, combinadic `lex_rank` / `lex_unrank` roundtrip and overflow freedom, and panic-free `ISOG`, `ISGS`, and `ISGK` deserialization (surfacing and fixing an unbounded `ISGS` allocation in `deserialize_secret_key`).
- **Compiled-binary constant-time verification:** Valgrind Memcheck Timecop (`48/48` checks, `0 errors from 0 contexts`, enforced in CI) and DudeCT statistical timing (`12/12` pass), detailed below.

## Compiled-Binary Constant-Time Verification {#sec:ct-audit}

Writing branchless Rust source code does not by itself guarantee constant-time machine code: aggressive LLVM `--release` optimizations routinely recognize two's-complement bitmasks (`0u8.wrapping_sub(bit & 1)`) and bitwise multiplexers (`(yes & mask) | (no & !mask)`) and lower them back into conditional jumps (`test; je`) or `cmov` instructions.

### Valgrind Timecop Audit and Mask Equivalences

Using `crabgrind` client requests with Valgrind 3.22.0 on a binary built by `rustc 1.100.1` for `x86_64-unknown-linux-gnu`, we marked all secret inputs (`SecretKey`, `KemSecretKey::z`, encryption payloads, and seeds) as `MemState::Undefined` so Valgrind Memcheck flags every secret-dependent branch, jump, or memory address. First, a positive-control `--self-test` confirmed live taint detection (`1 errors from 1 contexts`, exit code 1). In a controlled ablation with explicit compiler barriers disabled and `saturating_sub` enabled, LLVM's `--release` optimizations lowered bitwise masks in `codec::decode_for_ct` to secret-dependent operations, triggering **19,856 Memcheck errors across 115 contexts**. The `encrypt_seeded`, `encaps_seeded_with_hash`, `project_planted`, and `kem::decaps` wrapper checks each reported $0$ errors. Disassembly (`objdump -d -l -M intel`) localized every error to four LLVM pattern-recognition sites in the Rust decoder: (1) `gf_mul_ct` (`0u8.wrapping_sub(y & 1)` lowered to `test bpl, 1; je`), (2) `ct_mask_u8`, `select_u8`, and `select_usize`, (3) `rm_decode` sign-mask and tie-break updates, and (4) `nsym.saturating_sub(erase_count)` in `berlekamp_ct` lowered to a conditional move on secret-tainted `erase_count`.

Computational Supplement Section S6 proves the bit-level specifications of the constant-time primitives and the Berlekamp-Massey guard implemented without `saturating_sub`.

1. **Two's-complement mask:** For $b \in \mathrm{UInt8}$, $b \mathbin{\&} 1 \in \{0, 1\}$. If $b \mathbin{\&} 1 = 0$, $(0 - 0) \bmod 256 = 0$; if $b \mathbin{\&} 1 = 1$, $(0 - 1) \bmod 256 = 255 = 0\mathrm{xFF}$.
2. **32-bit zero detector:** Let $v \in \{0, \dots, 255\} \subset \mathrm{UInt32}$. If $v = 0$, $(0 \mathbin{|} 0) \gg 31 = 0$, and $0 \oplus 1 = 1$. If $1 \le v \le 255$, its two's-complement negation in $\mathbb{Z}/2^{32}\mathbb{Z}$ is $2^{32} - v$; since $v \le 255 < 2^{31}$, we have $2^{31} < 2^{32} - 255 \le 2^{32} - v < 2^{32}$, so bit $31$ of $2^{32} - v$ (and hence of $v \mathbin{|} (2^{32} - v)$) equals $1$, giving $((v \mathbin{|} (2^{32} - v)) \gg 31) \oplus 1 = 1 \oplus 1 = 0$.
3. **Bitwise multiplexer:** At each bit $i \in [8]$ of $\mathrm{selectU8}(m, y, n) = (y \mathbin{\&} m) \mathbin{|} (n \mathbin{\&} \lnot m)$, if $m_i = 0$ then $(y_i \land 0) \lor (n_i \land 1) = n_i$, and if $m_i = 1$ then $(y_i \land 1) \lor (n_i \land 0) = y_i$. Substituting $m = \mathrm{ctMaskU8}(b)$ (where all $8$ bits equal $0$ when $b \mathbin{\&} 1 = 0$ and $1$ when $b \mathbin{\&} 1 = 1$) gives $\mathrm{selectU8}(\mathrm{ctMaskU8}(b), y, n) = n$ if $b \mathbin{\&} 1 = 0$ and $y$ otherwise.
4. **Branchless Berlekamp-Massey active-step guard:** For all natural numbers $\mathrm{step}, n_{\mathrm{sym}}, e_c \in \mathbb{N}$ (where $n_{\mathrm{sym}} -_{\mathbb{N}} e_c = \max(0, n_{\mathrm{sym}} - e_c)$ denotes `saturating_sub`), we prove

$$
\mathrm{step} + e_c < n_{\mathrm{sym}} \iff \mathrm{step} < n_{\mathrm{sym}} -_{\mathbb{N}} e_c
$$ {#eq:bm-guard}

by exhaustive split on $e_c \le n_{\mathrm{sym}}$ vs. $e_c > n_{\mathrm{sym}}$:

   - *Case $e_c \le n_{\mathrm{sym}}$:* In $\mathbb{Z}$, $n_{\mathrm{sym}} -_{\mathbb{N}} e_c = n_{\mathrm{sym}} - e_c \ge 0$, and adding/subtracting $e_c$ preserves strict order: $\mathrm{step} + e_c < n_{\mathrm{sym}} \iff \mathrm{step} < n_{\mathrm{sym}} - e_c = n_{\mathrm{sym}} -_{\mathbb{N}} e_c$.
   - *Case $e_c > n_{\mathrm{sym}}$:* Since $\mathrm{step} \ge 0$, $\mathrm{step} + e_c \ge e_c > n_{\mathrm{sym}}$, so the left-hand side is `false`; simultaneously $n_{\mathrm{sym}} -_{\mathbb{N}} e_c = 0$, and no $\mathrm{step} \in \mathbb{N}$ satisfies $\mathrm{step} < 0$, so the right-hand side is also `false`.
   - *Absence of machine-word overflow for Ephemeral and Static:* In `berlekamp_ct`, $\mathrm{step} < n_{\mathrm{sym}} \le 26$ and $e_c \le n_{\mathrm{out}} \le 48$, so $\mathrm{step} + e_c \le 25 + 48 = 73 \ll 2^{64} - 1$, making `ct_lt_bit(step + erase_count, nsym)` (`(left.wrapping_sub(right) >> (usize::BITS - 1)) as u8`) exact and free of `saturating_sub`.

Wrapping the mask boundaries in `core::hint::black_box` (`ct_mask_u8`, `select_u8`, `select_usize`, and `rm_decode`) and replacing `saturating_sub` via @eq:bm-guard eliminated every violation. The `ct_valgrind` rerun across all **48 online checks** (16 per preset across Ephemeral, Static, and Static256) covered cold / cached encryption and encapsulation, decryption with noiseless / normal / high-noise / uncorrectable random inputs, and cold / cached decapsulation with valid / single-bit-flipped / uncorrectable random / truncated inputs. Memcheck reported **`ERROR SUMMARY: 0 errors from 0 contexts`**.

For Static256 the decoder evaluates both blocks unconditionally and combines their validity masks with `valid0 & valid1`. Its fixed stack buffers use `MAX_N = 63` and `MAX_POLY = 41`. For each $\mathrm{RS}(60,22)$ block, the Berlekamp-Massey guard has $\mathrm{step} + e_c \le 37 + 60 = 97$.

### DudeCT Statistical Timing Verification and Side-Channel Boundary

Complementing instruction-level taint analysis, we apply Reparaz, Balasch, and Verbauwhede's DudeCT protocol [@reparaz2017dudect]: $4{,}000$ randomly interleaved trials per class on Ephemeral and Static and $2{,}000$ trials per class on Static256 (after $64$ warmup pairs), evaluating Welch's two-sample $t$-statistic both on raw nanosecond timings and across seven upper-tail percentile crops (`p99` down to `p50`). All **$12/12$ tests pass** with $\max |t| \le 3.10 < 4.5$ across all three v0.7 presets (`Static256` $\max |t| \le 2.56$).

| Preset | Operation and inputs | Mean 0 (µs) | Mean 1 (µs) | Raw $t$ | Peak $\lvert t\rvert$ (crop) | Verdict |
| :------------- | :------------------------------- | -----------: | -----------: | --------: | -------------: | :----------- |
| Ephemeral | Decrypt (valid vs. random) | 1,954.47 | 1,956.34 | $-0.24$ | $2.72$ (`p50`) | **PASS** |
| Ephemeral | Decapsulate (valid vs. 1-bit flip) | 3,509.16 | 3,511.72 | $-0.26$ | $1.02$ (`p70`) | **PASS** |
| Ephemeral | Decapsulate (valid vs. random ciphertext) | 3,499.71 | 3,481.85 | $+1.92$ | $3.10$ (`p99`) | **PASS** |
| Ephemeral | Encrypt (zero vs. random payload/seed) | 1,421.23 | 1,425.18 | $-1.16$ | $1.16$ (`raw`) | **PASS** |
| Static | Decrypt (valid vs. random) | 2,531.79 | 2,532.56 | $-0.10$ | $2.43$ (`p60`) | **PASS** |
| Static | Decapsulate (valid vs. 1-bit flip) | 4,402.69 | 4,387.86 | $+1.39$ | $1.63$ (`p99`) | **PASS** |
| Static | Decapsulate (valid vs. random ciphertext) | 4,423.03 | 4,438.34 | $-1.46$ | $2.17$ (`p99`) | **PASS** |
| Static | Encrypt (zero vs. random payload/seed) | 1,705.98 | 1,704.21 | $+0.47$ | $1.82$ (`p50`) | **PASS** |
| Static256 | Decrypt (valid vs. random) | 28,057.36 | 28,008.27 | $+0.86$ | $1.81$ (`p50`) | **PASS** |
| Static256 | Decapsulate (valid vs. 1-bit flip) | 43,379.13 | 43,356.21 | $+0.30$ | $2.05$ (`p70`) | **PASS** |
| Static256 | Decapsulate (valid vs. random) | 42,983.77 | 42,993.15 | $-0.08$ | $2.56$ (`p60`) | **PASS** |
| Static256 | Encrypt (zero vs. random payload/seed) | 13,589.00 | 13,593.30 | $-0.19$ | $1.31$ (`p99`) | **PASS** |

: DudeCT interleaved Welch $t$-test statistical timing results on v0.7 `--release` binaries (threshold $\lvert t\rvert < 4.5$). Ephemeral and Static use 4,000 samples per class; Static256 uses 2,000 samples per class. {#tbl:dudect}

**Explicit side-channel boundary:** Offline key generation (`keygen_preset`, girth-8 repair, Poisson double-edge matching, BFS connectivity/bipartiteness rejection, and RREF `solve_underdetermined_gf2`) branches on secret randomness and is **not** constant-time; the Python package is an analysis reference and is not constant-time; and `core::hint::black_box` is an empirical compiler-optimization barrier verified per target via CI Valgrind rather than a formal Rust language-semantics guarantee (non-`x86_64` backends such as `aarch64` require separate binary verification).

## Machine-Checked Lean 4 + Mathlib and `hax` Proofs {#sec:lean}

All deterministic mathematical, coding, sampling, wire-codec, and constant-time primitive results in @sec:prelims, @sec:construction, @sec:security, and @sec:ct-audit are formalized in a unified `formal/` workspace using **Lean 4.36.0** and **Mathlib v4.36.0** [@moura2021lean4; @mathlib2020]. The workspace comprises two complementary layers, both audited programmatically with **zero `sorry`s**, **zero `native_decide`**, **zero custom axioms**, and dependencies restricted strictly to Lean's three standard foundational axioms `[propext, Classical.choice, Quot.sound]`:

1. **`Formal` mathematical library (8 modules, 627 audited theorems and lemmas):** Extending the core graph, projection, scaling, wire-codec, and $\mathbb{F}_{64}$ modules with `Formal/RMCodec.lean`, `Formal/RSDecoder.lean`, and `Formal/FixedWeight.lean`, `lake build` compiles the full library in $30.0\text{ s}$ and `CheckAxioms.lean` audits all **627 theorems and lemmas** across the 8 modules. All proofs are dimension-polymorphic or cover arbitrary natural parameters, applying unchanged to Ephemeral, Static, and Static256.
2. **`IsographCore` Rust-to-Lean extraction via Cryspen `hax` (18 pure Rust functions, 443 verification theorems across 15 modules / 600 declarations):** To close the model-to-code gap for critical pure functions, Cryspen `hax` mechanically extracts 18 Rust arithmetic, constant-time mask, fixed-weight sampling, wire-codec, slice-equality, and Reed-Muller helper functions from `rust/src/` into `formal/IsographCore/Extraction/`, and `formal/IsographCore/Verification/` proves **443 verification theorems** (`600` audited declarations across `15` modules via `CheckIsographCoreAxioms.lean`) establishing bit-exact equivalence between the extracted Rust code and the formal specifications.

@tbl:lean-traceability provides the declaration traceability map across both layers.

| Paper Result / Rust Component | Module | Verified Declarations |
| :------------------------- | :----------------------------- | :------------------------------------------------- |
| **Lemma 1(a)-(d)** (Bernoulli Piling-Up Law) | `Formal/Projection` | `parityChar_add`, `parityChar_sum`, `bernProb_normalized`, `bernoulli_parity_character_sum`, `bernoulli_xor_piling_up` |
| **Prop. 1, Lemma 2, Cor. 1** (Cancellation, Spreadness, Tilted DFR, $M$ Kernel) | `Formal/Projection` | `projection_cancels_mask`, `constant_weight_vr1_even_kernel`, `spreadness_bernoulli`, `spreadness_fixed_weight`, `fixed_weight_tilted_dfr_bound`, `projection_bernoulli_law` |
| **Theorem 1(a)-(b)** ($\Omega(\lambda^2)$ Scaling Wall) | `Formal/ScalingWall` | `single_projection_quadratic_wall_log`, `single_projection_quadratic_wall_alg` |
| **Theorem 2(0),(a)-(c)** ($\mathbb{F}_2$ & $\mathbb{R}$ Host Kernels) | `Formal/GraphKernel` | `incidence_vecMul_apply`, `Walk.values_eq`, `connected_f2_left_kernel_trivial`, `connected_f2_left_kernel_iff`, `Walk.alternates`, `connected_nonbipartite_real_left_kernel_zero`, `bipartite_has_nonzero_real_left_kernel` |
| **Proposition 2 & Sec. 6.2** ($\mathbb{F}_{64}$ Algebra & CT Primitives) | `Formal/FieldCT` | `primPoly_irreducible`, `gf64Equiv`, `gfMulCt_agrees_quotient`, `gfInvCt_agrees_quotient`, `ctMaskU8_spec`, `ctIsZeroU8_spec`, `selectU8_spec`, `berlekamp_guard_equiv` |
| **Proposition 3(a)-(d)** (Combinadic Bijection & Elias-Fano) | `Formal/WireCodec` | `binom2_eq_choose`, `binom3_eq_choose`, `lexRank_strictMono`, `largestAtMost_spec`, `lexRank_lexUnrank`, `lexRankEquiv`, `efPos_strictMono`, `eliasFano_injective` |
| **Sec. 3.4 & Cor. 1** ($\mathrm{RM}(1,5)$ Distance & Walsh Decoder) | `Formal/RMCodec` | `rmMask_weight_enumerator`, `rmMask_min_dist`, `rm_balls_disjoint`, `fwht32` |
| **Sec. 3.4 & Cor. 1** (Concrete BM/Chien/Forney RS Decoder & Tail Monotonicity) | `Formal/RSDecoder` | `rs_min_dist`, `rs_locator_unique`, `berlekampMassey_spec`, `rsConcreteDecoder`, `rsTrinomialTail_monotone` |
| **Sec. 3.3 & Cor. 1** (192-bit Multiply-Shift & Backward Floyd Sampling) | `Formal/FixedWeight` | `mulShift192_no_overflow`, `ctBitU64_spec`, `floyd_card`, `floyd_distinct`, `floyd_uniform`, `floyd_mulShift192_tv_le` |
| **`hax` Rust-to-Lean Equivalence** (18 extracted pure Rust functions) | `IsographCore` (`Verification/*`) | `Scalars` (`ct_mask_u8_equiv`, `select_u8_equiv`, `select_u32_equiv`, `select_usize_equiv`), `Sampling` (`mul_shift_192_equiv`, `ct_bit_u64_equiv`), `Wire` (`lex_unrank_equiv`, `lex_rank_unrank`), `SliceEquality` (`ct_equal_ct_equiv`), `RMInput` (`rm_decode_input_scores`), `RMRange`, `RMMasks`, `RMWalsh`, `ArrayRepeat` |

: Traceability of machine-checked declarations in the unified `formal/` Lean 4.36.0 workspace (`Formal`: 8 modules, 627 theorems/lemmas; `IsographCore` via `hax`: 18 extracted Rust functions, 443 verification theorems across 15 modules / 600 declarations; 0 `sorry`, standard axioms only). {#tbl:lean-traceability}

# Open Problems and Conclusion {#sec:conclusion}

## Open Problems

Isograph's concrete security and implementation assurance leave three open problems:

1. **Provable Indistinguishability of $\mathcal{D}_{\mathrm{pk}}$ and Sparse-Factored $(r_{\mathrm{seed}}, \tilde{P})$.** While Theorem 3 reduces $\mathrm{IND\text{-}CPA}$ security tightly to constant-weight 3-Sparse LPN and Definition 1 ($\mathrm{PBC}$), and empirical audits across 50-key distinguishers (@tbl:multikey-audit), variable-parity $M = V R_1$ density/kernel checks, full-graph Hashimoto spectra, exact $\widetilde{K}_\ell^{\mathrm{bal}}$ spectra (@tbl:kikuchi-l3), and rank-clean paired $(H, T)$ SAT ablations (@tbl:paired-ht) reveal no recovery shortcut, there is currently no reduction proving that publishing $(r_{\mathrm{seed}}, \tilde{P})$ is computationally indistinguishable from publishing a uniform affine solution $T_{\mathrm{dense}}$ to $V T = G_{\mathrm{ECC}}$, nor a worst-to-average-case reduction for planted girth-8 $(3, 12)$-biregular covers.
2. **Quantum Guiding-State-Free Kikuchi Complexity on Planted Non-Commuting Covers.** Determining whether the quartic quantum Kikuchi speedup of Schmidhuber et al. [@schmidhuber2025quartic] and Schmidhuber and Hastings [@schmidhuber2026sharp] can be realized without a noisy right-hand side guiding state against unsigned non-commuting parity covers is the central post-quantum cryptanalytic question for sparse planted-cover designs. If such an attack applies with manageable polynomial prefactors, maintaining $\ge 64$ quantum bits requires scaling to the quartic-safe frontier derived in @sec:quantum ($k \ge 196\text{--}208$, $n \ge 92{,}800\text{--}105{,}600$). Static256 reaches $66.16$ bits under the tightened hypothetical quartic model. A $128$-bit target under that model would require more than $3$ GiB for the graph alone.
3. **Cross-Architecture Binary Constant-Time Verification.** Because `core::hint::black_box` operates at the Rust/LLVM optimization boundary rather than the ISA level, extending automated Valgrind Timecop or symbolic machine-code constant-time verification beyond `x86_64-unknown-linux-gnu` to `aarch64` and embedded `riscv64` backends remains open.

## Conclusion

Isograph explores what can and cannot be achieved by unstructured post-quantum public-key encryption over $\mathbb{F}_2$ without lattices, polynomial rings, or algebraic error-correcting codes. On the impossibility side, any single-projection binary parity decoder is bound by the machine-checked $m = \Omega(\lambda^2)$ scaling wall of Theorem 1, keeping public keys two orders of magnitude larger than module-lattice KEMs and roughly $2.3\text{--}2.6\times$ larger than Classic McEliece 348864 (at the opposite ciphertext trade-off of $19.9\text{--}22.1\text{ KiB}$ vs. $0.09\text{ KiB}$). Within the unstructured binary setting itself, however, combining girth-8 connected non-bipartite cubic covers, variable-parity sparse-factored subspace injection ($d_1 \in \{15, 16\}$), exact constant-weight noise $e \leftarrow \mathcal{S}_{m, w_{\mathrm{ct}}}$, Elias-Fano combinadic wire compression, and branchless $\mathrm{RM}(1,5)$-$\mathrm{RS}$ erasure decoding shrinks public keys by $4.5\text{--}5.1\times$ and ciphertexts by $68\text{--}76\times$ relative to square unstructured Dual-LPN, executes Category-1 decryption in $1.83\text{--}2.44\text{ ms}$ (and Category-5 decryption in $27.58\text{ ms}$) with CI-verified constant-time x86-64 binaries, a 5-layer Rust assurance stack (`#![forbid(unsafe_code)]`, `cargo-audit`, Miri, 5-target `cargo-fuzz`, 17/17 Kani CBMC harnesses), and a unified Lean 4.36.0 + `hax` verification suite (627 `Formal` theorems across 8 modules plus 443 `IsographCore` verification theorems across 15 modules), establishing concrete, reproducible cryptanalytic benchmarks for sparse planted covers over $\mathbb{F}_2$.

The three v0.7 parameter sets offer different trade-offs. Ephemeral and Static retain their 128-bit payloads and v1 public keys, with both clearing tightened quadratic quantum Kikuchi (`64.78` and `65.46` bits) and fixed-weight decoding failure below $2^{-40}$ and $2^{-64}$. Static256 targets Category 5 / Tier B ($\ge 320.66$ bits fixed/sparse GE, `313.62` bits `Stern` CT ISD) with a 256-bit payload, v2 public keys, and tilted fixed-weight decoding failure below $2^{-128}$. Its 3.71 MiB public key and 108.09 KiB ciphertext are about 4.0 and 70 times smaller than the matched Category-5 binary baseline. The three-preset known-answer tests cover the serialized keys, ciphertexts, and shared secrets.
