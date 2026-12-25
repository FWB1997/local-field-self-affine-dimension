# Exact Dimension Formulas for Planar Self-Affine Measures over Non-Archimedean Local Fields

**Ultrametric Ledrappier--Young Theory, Projection Rigidity, and Minimal-Subfield Obstructions**

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-purple.svg)](lean/lean-toolchain)
[![CI](https://github.com/FWB1997/local-field-self-affine-dimension/actions/workflows/ci.yml/badge.svg)](https://github.com/FWB1997/local-field-self-affine-dimension/actions/workflows/ci.yml)

This repository contains the pure-ASCII `amsart` manuscript, a machine-checked Lean 4.36.0 + Mathlib companion verification suite, and a deterministic pure-stdlib Python numerical verification suite establishing exact dimension formulas and minimal-subfield obstruction theory for planar self-affine measures and sets over arbitrary non-Archimedean local fields $`K`$ (finite extensions $`K/\mathbb{Q}_p`$ and Laurent series fields $`\mathbb{F}_q((t))`$).

---

## Main Results (`paper/main.tex`)

Let $`K`$ be any non-Archimedean local field with ring of integers $`\mathcal{O}_K`$, uniformizer $`\pi`$, and residue cardinality $`q_K`$. Let $`\Phi = \{f_a(x) = A_a x + b_a\}_{a \in \Lambda}`$ be a finite contracting planar affine IFS on $`K^2`$ whose linear semigroup $`\Gamma = \langle A_a : a \in \Lambda \rangle \subset \mathrm{GL}_2(K)`$ satisfies **(H1) strong irreducibility** and **(H2) proximality**, and let $`\mu`$ be the self-affine measure associated with a strictly positive probability vector $`\mathbf{p}`$. Denote by $`\nu_F^*`$ the unique transpose Furstenberg measure on $`\mathbb{P}^1(K)`$, by $`0 < \chi_1 < \chi_2 < \infty`$ the Lyapunov exponents, and by $`F_{\mathrm{proj}}(\Gamma) \subseteq F_{\mathrm{mat}}(\Gamma) \subseteq K`$ the minimal projective and matrix closed subfields of $`\Gamma`$.

1. **Theorem A (Self-Contained Ultrametric Ledrappier--Young Exact Dimensionality, no separation):**
   For every non-Archimedean local field $`K`$ and every strongly irreducible proximal planar self-affine measure $`\mu`$ (with no separation hypothesis), $`\mu`$, $`\pi_w \mu`$ ($`\nu_F^*`$-a.e. $`[w]`$), and the conditional fiber measures $`\mu_{y, w}`$ are exact dimensional with

$$\dim_{\mathrm{H}}(\pi_w \mu) = \frac{H(\mathbf{p}) - h_{\mathrm{proj}}}{\chi_1}, \qquad \dim_{\mathrm{H}}(\mu_{y, w}) = \frac{h_{\mathrm{proj}} - h_{\mathrm{full}}}{\chi_2}, \qquad \dim_{\mathrm{H}}(\mu) = \dim_{\mathrm{H}}(\pi_w \mu) + \dim_{\mathrm{H}}(\mu_{y, w}).$$

2. **Theorem B (Unified Projection Rigidity & Exact Dimension Formulas):**
   - **(i) Unconditional universal subfield projection lower bound (no separation):** Without assuming $`F_{\mathrm{proj}}(\Gamma) = K`$, for $`\nu_F^*`$-a.e. $`[w] \in \mathbb{P}^1(K)`$,

$$\dim_{\mathrm{H}}(\pi_w \mu) \ge \min\!\left(\frac{1}{[K : F_{\mathrm{proj}}(\Gamma)]},\, \dim_{\mathrm{H}}(\mu)\right).$$

     In particular, when $`K = \mathbb{Q}_p`$, $`F_{\mathrm{proj}}(\Gamma) = \mathbb{Q}_p`$ holds automatically, giving $`\dim_{\mathrm{H}}(\pi_w \mu) = \min(1, \dim_{\mathrm{H}}(\mu))`$ unconditionally.
   - **(ii) Full-range exact dimension formula:** Whenever $`F_{\mathrm{proj}}(\Gamma) = K`$ and $`h_{\mathrm{full}} = 0`$ (in particular under SSC or SOSC), $`\dim_{\mathrm{H}}(\mu) = \min(\dim_{\mathrm{LY}}(\mu), 2)`$; under SSC or SOSC, $`\dim_{\mathrm{H}}(K_{\mathrm{IFS}}) = \dim_{\mathrm{B}}(K_{\mathrm{IFS}}) = \min(\dim_{\mathrm{aff}}(\Phi), 2)`$.

3. **Theorem C (Minimal-Subfield Open-Span Dichotomy, Frobenius Graphs, & Uniform Obstructions):**
   - **(C1)** $`F_{\mathrm{proj}}(\Gamma) = K`$ if and only if the closed additive span is open in proximal affine charts, and if and only if the closed additive difference group has box dimension $`1`$ in every Möbius chart meeting $`\mathrm{supp}(\nu_F^*)`$ (covering characteristic $`0`$, odd characteristic $`p \ge 3`$, and the characteristic-$`2`$ degree-$`2`$ inseparable subfield $`K^2 \subsetneq K`$).
   - **(C2)** $`F_{\mathrm{proj}}(\Gamma) = K`$ if and only if no proper nonzero closed additive subgroup $`W \subsetneq K^2`$ satisfies $`\lambda W = W`$ for a scale-$`r`$ homothety ($`r \ge 1`$) and $`c_A A(W) = W`$ for all $`A \in \Gamma`$, explicitly ruling out positive-characteristic Frobenius graphs $`V_{\mathrm{Frob}} = \{(x, x^p)\}`$.
   - **(C3)** For every proper closed subfield $`F \subsetneq K`$ (arbitrary index $`[K:F] \ge 2`$ and arbitrary residue size $`q_F \ge p`$, including $`q_F > p`$, inseparable subfields, and non-monomial separable subfields), explicit strongly irreducible proximal SSC systems with $`F_{\mathrm{proj}}(\Gamma) = F_{\mathrm{mat}}(\Gamma) = F`$ exhibit strict dimension drop $`\dim_{\mathrm{H}}(\mu) < \min(\dim_{\mathrm{LY}}(\mu), 2)`$, both for $`b_a \in \mathcal{O}_F^2`$ and for full-$`F`$-span translations $`\mathrm{Span}_F\{b_a\} = \mathrm{Span}_F(K_{\mathrm{IFS}}) = K^2`$ with sparse transverse weights.

4. **Explicit Open Problems (`paper/main.tex`, Section 6):**
   - **Open Problem 1:** Exact dimension behavior in the intermediate scalar-twist window $`F_{\mathrm{proj}}(\Gamma) \subsetneq F_{\mathrm{mat}}(\Gamma) = K`$ (where numerical control C6 suggests $`1/[K:F_{\mathrm{proj}}(\Gamma)]`$ is not sharp).
   - **Open Problem 2:** Overlapping planar self-affine measures ($`h_{\mathrm{full}} > 0`$) under non-Archimedean exponential separation (analogous to Hochman--Rapaport, JEMS 2022).

---

## Honest Verification Boundary (Tier 1 vs. Tier 2)

All main theorems (Theorems A, B, and C) are proved completely in `paper/main.tex`. The accompanying Lean 4.36.0 + Mathlib library (`lean/`, 1,571 lines across 4 core modules + root umbrella, 44 public theorems, zero `sorry`, zero `native_decide`, zero custom axioms, `autoImplicit = false`) serves strictly as a machine-checked companion verifying the discrete algebraic, combinatoric, and explicit obstruction components:

| Tier | Scope | Modules / Location |
| :--- | :--- | :--- |
| **Tier 1 (Machine-checked, Lean 4.36.0 + Mathlib)** | $`2 \times 2`$ upper-triangular determinant identity & ultrametric strip-in-ball inclusion; discrete Radon--Nikodym expectation bound & Doob stopping-time tail bound; finite Shannon entropy, Gibbs inequality (`kl_div_nonneg`), Jensen--Shannon identity, conditional mutual-information sandwich, cleared-denominator TV identity, Bayes pushforward ratio (11 theorems, 422 lines). | `lean/LocalFieldSelfAffine/CartanAndEntropyCore.lean` |
| **Tier 1 (Machine-checked, Lean 4.36.0 + Mathlib)** | Homothety commutator & Case 1/Case 3 Möbius slope formulas; finite-dimensional multiplier subfield closure; degree-2 line & diagonal-conjugation descent; zero-entry product-order recovery (`hh1` and `h1h`); Proposition C2 $`\alpha_h`$-cancellation; algebraic evaluation & derivative check $`Q'(1)=1`$ for the Hensel quadratic $`Q(Y)=Y^2-Y+\delta`$ (13 theorems, 440 lines). | `lean/LocalFieldSelfAffine/ProjectiveSubfieldRigidity.lean` |
| **Tier 1 (Machine-checked, Lean 4.36.0 + Mathlib)** | Antitone filtration index telescoping & dyadic band cardinality; real-logarithmic $`1/(ef) = 1/[K:F]`$ box-dimension scaling inequality; Wedderburn orthogonal idempotents; trace scalar elimination; centralizer & characteristic-free $`2 \times 2`$ Skolem--Noether descent; semigroup-power conjugation step (8 theorems, 343 lines). | `lean/LocalFieldSelfAffine/SemigroupPowerAndTelescoping.lean` |
| **Tier 1 (Machine-checked, Lean 4.36.0 + Mathlib)** | Frobenius graph additive subgroup, shear non-invariance, & power factorization; scalar-twist $`F^2`$-invariance; uniform Theorem C3 dual-generator $`\mathrm{SL}_2(\mathcal{O}_F)`$ cross-ratio recovery (recovering both $`\pi_F`$ and $`\zeta`$ for $`q_F > p`$), linear independence of $`B_2 e_1`$, mod-$`\pi_F`$ semigroup nonvanishing, strict Lyapunov gap $`\log(q_F^4 - 2)/(2 d \log q_F) > 1/d`$, and finite product-entropy subadditivity (12 theorems, 360 lines). | `lean/LocalFieldSelfAffine/ObstructionWitnesses.lean` |
| **Tier 2 (Rigorous manuscript proofs)** | Complete-DVR Hensel lifting & valuation-lattice equality $`F \cap \pi^m \mathcal{O}_K = \pi_F^{\lceil m/e \rceil} \mathcal{O}_F`$; ultrametric Ledrappier--Young exact dimensionality (Theorem A); Benoist--Quint Furstenberg regularity & skew-product ergodicity; single joint marked weak* limit, Rokhlin disintegration, Kakutani-tower Portmanteau rigidity, and Feller-continuous measure-valued CP-process Poincaré recurrence (Theorem B); topological open-span & chart-transfer box dimension (Theorem C1--C2); full-span transverse IFS collapse & measures-to-sets variational principle (Theorem C3, Theorem B(ii)). | `paper/main.tex` (Sections 2--6) |

---

## Repository Layout

```text
local-field-self-affine-dimension/
├── .github/workflows/ci.yml      # GitHub Actions CI: static/numerical audit + live Lean 4 build & axioms
├── .zenodo.json                  # Zenodo archival metadata
├── LICENSE                       # MIT License
├── README.md                     # Project overview, verification boundary, and reproduction guide
├── paper/
│   └── main.tex                  # Complete pure-ASCII amsart manuscript
├── lean/
│   ├── lean-toolchain            # leanprover/lean4:v4.36.0
│   ├── lakefile.toml             # Pure Mathlib configuration (autoImplicit = false)
│   ├── lake-manifest.json        # Pinned Mathlib dependency manifest
│   ├── LocalFieldSelfAffine.lean # Root library umbrella (6 lines)
│   ├── AxiomsCheck.lean          # Live #print axioms audit for all 44 public theorems
│   └── LocalFieldSelfAffine/
│       ├── CartanAndEntropyCore.lean
│       ├── ProjectiveSubfieldRigidity.lean
│       ├── SemigroupPowerAndTelescoping.lean
│       └── ObstructionWitnesses.lean
└── scripts/
    ├── verify_numerical_controls.py  # Deterministic pure-stdlib C1-C9 finite-ring verification suite
    └── verify_lean_audit.py          # Automated Lean, LaTeX, Markdown, privacy, and live axiom auditor
```

---

## Reproducing All Verifications

### 1. Deterministic Numerical Controls (C1-C9, pure Python stdlib)
```bash
python3 scripts/verify_numerical_controls.py
```
Runs exact finite-ring dynamic programming (zero random seeds) across 9 positive and negative controls:
- **C1b / C2**: $`\mathbb{Q}_3^2`$ strongly irreducible positive control vs. reducible diagonal drop control.
- **C3 / C4 / C5**: $`\mathbb{F}_2((t))^2`$ positive control ($`F_{\mathrm{proj}} = K`$) vs. purely inseparable $`\mathbb{F}_2((t^2))`$ and non-monomial separable $`\mathbb{F}_2((t^2 + t^3))`$ collapses.
- **C6**: Scalar-twist Open Problem 1 witness ($`F_{\mathrm{proj}} = \mathbb{F}_2((t^2)) \subsetneq F_{\mathrm{mat}} = K`$).
- **C7**: Characteristic-2 Frobenius graph $`V_{\mathrm{Frob}} = \{(x, x^2)\}`$ break/zoom-flattening check + open-span BFS saturation.
- **C8**: Theorem C3(b) full-$`F`$-span sparse transverse-translation collapse (with both $`b_5 = (t, 0)`$ and $`b_6 = (0, t)`$, literally spanning $`K^2`$ over $`F`$).
- **C9**: Theorem C3 $`q_F = 4 > p`$ witness over $`\mathbb{F}_4((t^2)) \subsetneq \mathbb{F}_4((t))`$ verifying dual-generator cross-ratio recovery of both $`\pi_F`$ and $`\zeta`$.

### 2. Lean 4.36.0 Build and Live Axiom Audit
```bash
cd lean
lake exe cache get   # optional: fetch prebuilt Mathlib oleans
lake build
lake env lean AxiomsCheck.lean
```
All 44 public theorems depend strictly on subsets of the standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}`.

### 3. Full Repository Automated Audit
```bash
python3 scripts/verify_lean_audit.py
```
Verifies zero banned Lean tokens, `autoImplicit = false`, live `lake build` with zero warnings, live `#print axioms` on all 44 theorems, 100% pure-ASCII balanced `paper/main.tex` with complete `\label`/`\ref`/`\cite`/`\bibitem` closure, Markdown formatting hygiene, and privacy cleanliness.

---

## Attribution & Transparency

Authored by FWB1997 with AI-assisted mathematical drafting, formalization, and adversarial verification. All theorems, proofs, Lean 4 formalizations, and deterministic numerical controls were verified directly through independent machine compilation, deterministic computation, and adversarial audit.
