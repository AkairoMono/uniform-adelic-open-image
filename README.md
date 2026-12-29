# Uniform Large-Prime Adelic $\mathrm{SL}_2$ Surjectivity for Arbitrary Products of Elliptic Curves (Lean 4)

[![Lean 4 CI](https://github.com/AkairoMono/uniform-adelic-open-image/actions/workflows/ci.yml/badge.svg)](https://github.com/AkairoMono/uniform-adelic-open-image/actions/workflows/ci.yml)
[![Preprint DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25767731.svg)](https://doi.org/10.5281/zenodo.25767731)
[![Software DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25765020.svg)](https://doi.org/10.5281/zenodo.25765020)

> **Paper (Preprint v2, 17 pp.)**: [**Read PDF**](paper/uniform_adelic_sl2_surjectivity.pdf) · [Typst source](paper/uniform_adelic_sl2_surjectivity.typ) · [Zenodo Preprint v2 (`doi:10.5281/zenodo.25767731`)](https://doi.org/10.5281/zenodo.25767731) · [Latest (`doi:10.5281/zenodo.25766304`)](https://doi.org/10.5281/zenodo.25766304)

A `sorry`-free, custom-axiom-free **Lean 4** formalization deriving a **$k$-independent and curve-independent uniform large-prime adelic $\mathrm{SL}_2$ surjectivity theorem for arbitrary (finite and infinite) products of non-CM, pairwise non-$\overline{K}$-isogenous elliptic curves**, **conditionally on two statements from [`constantterm/gln`](https://github.com/constantterm/gln)** (at commit `2e2c0bfdd88e`; see also [`AndrewVSutherland/alpoge-anon-claude`](https://github.com/AndrewVSutherland/alpoge-anon-claude)):

1. `SerreUniformityQuestion.StrongUniformity` (uniform mod-$p$ open image for a single non-CM elliptic curve over any number field), and
2. `AbelianUniformBounds.Galois` (uniform Tate lifting and isogeny bounds for abelian varieties of bounded dimension over number fields of bounded degree).

Combining these two hypotheses with a self-contained Lean 4 formalization of classical group-theoretic and profinite machinery — $\mathrm{SL}_2(\mathbb{F}_p)$ / $\mathrm{PSL}_2(\mathbb{F}_p)$ automorphism classification, **Serre's Lifting Lemma**, **Goursat's & Ribet's Lemmas**, **quadratic-twist projective descent**, and **profinite Tychonoff lifting** — we obtain simultaneous large-prime adelic surjectivity over $K^{\mathrm{ab}}$ with an explicit prime threshold $B(d)$ depending **only** on the degree bound $d \ge [K:\mathbb{Q}]$.

> **Scope & attribution note**:
> - Uniform higher-dimensional Frey–Mazur (`AbelianUniformBounds.Congruent`) and single-curve uniform open image (`AbelianUniformBounds.Serre`) are already stated in `constantterm/gln` (`AbelianVarieties/UniformBounds/BoundsPolynomialInDegree.lean`), and elliptic Frey–Mazur already appears in `AndrewVSutherland/alpoge-anon-claude`. Accordingly, we do **not** claim Frey–Mazur or irreducibility as standalone new results here; `UniformOpenImage/FreyMazur.lean` serves strictly as a helper module feeding into Theorems 1 and 2 below.
> - Mathematically, passing from single-curve Serre uniformity + degree-$2d$ Frey–Mazur to multi-curve / infinite-product large-prime surjectivity combines classical techniques (Serre 1968/1972, Ribet 1975, Goursat's Lemma, Tychonoff compactness). The contribution of this repository is explicitly working out the $k$-independent / curve-independent infinite-product corollary with threshold $B(d)$ and formally verifying the entire algebraic, profinite, and Galois-theoretic argument in Lean 4.
> - Note on terminology: Theorem 2D proves full surjectivity onto $\prod_{i \in I} \prod_{p > B(d)} \mathrm{SL}_2(\mathbb{Z}_p)$ over $K^{\mathrm{ab}}$ (i.e., **large-prime adelic surjectivity away from $p \le B(d)$**); it does not bound entanglements or indices at small primes $p \le B(d)$.

---

## Main Theorems

Every theorem below is verified by the Lean 4 kernel (`v4.34.1`, pinned to Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`) with **zero `sorry`s** and **zero custom `axiom` declarations** (checked automatically in [GitHub Actions CI](.github/workflows/ci.yml)).

Define the explicit **$k$-independent and curve-independent** prime threshold depending solely on the degree bound $d$:
$$B(d) \;=\; \max\!\left(5,\; 2^{2^{2^{360 d^2 + 13}}},\; \mathrm{bound}(1, 2d)\right).$$

### Theorem 1 — Uniform Pairwise & Projective (Quadratic-Twist-Invariant) $\mathrm{SL}_2 \times \mathrm{SL}_2$ Independence
*Files*: [`UniformOpenImage/FreyMazur.lean`](UniformOpenImage/FreyMazur.lean) (`quadratic_twist_descent_of_not_pair_surj`), [`UniformOpenImage/MainTheorem.lean`](UniformOpenImage/MainTheorem.lean) (`EllipticFamilyData.uniform_pairwise_SL2_surj`)

> Assuming `StrongUniformity`, `AbelianUniformBounds.Galois`, and `EllipticFamilyData`: for every number field $K$ with $[K:\mathbb{Q}] \le d$, every pair of non-CM, non-$\overline{K}$-isogenous elliptic curves $E_1, E_2 / K$, and every prime $p > B(d)$, the joint mod-$p$ representation on $G_{K(\zeta_p)} = \ker(\chi_{\mathrm{cyc},p})$ surjects onto $\mathrm{SL}_2(\mathbb{F}_p) \times \mathrm{SL}_2(\mathbb{F}_p)$.
>
> **Mechanism**: If joint surjectivity fails, Goursat's Lemma on $\mathrm{PSL}_2(\mathbb{F}_p) \times \mathrm{PSL}_2(\mathbb{F}_p)$ combined with our full classification $\operatorname{Aut}(\mathrm{PSL}_2(\mathbb{F}_p)) \cong \mathrm{PGL}_2(\mathbb{F}_p)$ (`aut_PSL2_eq_conj_GL2`) produces a matrix $M \in \mathrm{GL}_2(\mathbb{F}_p)$ and a quadratic character $\chi : G_K \to \{\pm 1\}$ such that $\rho_{E_2,p} = \chi \cdot M \rho_{E_1,p} M^{-1}$. Passing to the quadratic (or trivial) field $L = \overline{\mathbb{Q}}^{\ker\chi}$ of degree $[L:\mathbb{Q}] \le 2d$ kills $\chi$ and yields an isomorphism $E_1[p] \cong_{G_L} E_2[p]$, which `AbelianUniformBounds.Galois` at $(g=1, 2d)$ lifts to an $L$-isogeny $E_1 \to E_2$, contradiction.

### Theorem 2 — Uniform $k$-Independent & Curve-Independent Large-Prime Adelic Surjectivity for Arbitrary (Finite & Infinite) Products of Elliptic Curves
*File*: [`UniformOpenImage/MainTheorem.lean`](UniformOpenImage/MainTheorem.lean)

Assuming `StrongUniformity`, `AbelianUniformBounds.Galois`, and `EllipticFamilyData`, let $K$ be any number field with $[K:\mathbb{Q}] \le d$, and let $\{E_i\}_{i \in I}$ be **any** nonempty family (**finite or infinite**) of non-CM, pairwise non-$\overline{K}$-isogenous elliptic curves over $K$, with threshold $B(d)$ as above:

- **Theorem 2A** (`uniform_joint_SL2_mod_p_ker_surj` & `uniform_joint_SL2_mod_p_commutator_surj`): For every finite subset $F \subseteq I$ (arbitrary size $k = |F|$) and every prime $p > B(d)$, the joint mod-$p$ representation maps both $\operatorname{Gal}(\overline{\mathbb{Q}}/K(\zeta_p))$ and the commutator subgroup $[G_K, G_K] \le \operatorname{Gal}(\overline{\mathbb{Q}}/K^{\mathrm{ab}})$ **surjectively** onto $\prod_{i \in F} \mathrm{SL}_2(\mathbb{F}_p)$.
- **Theorem 2B** (`uniform_joint_GL2_fibered_surj`): For every finite $F \subseteq I$ and every prime $p > B(d)$ unramified in $K$ ($p \nmid \operatorname{discr}(K)$), the joint representation $\operatorname{Gal}(\overline{\mathbb{Q}}/K) \to \prod_{i \in F} \mathrm{GL}_2(\mathbb{F}_p)$ surjects onto the **entire determinant-fibered product** $\{(g_i)_{i \in F} \mid \forall i,j,\; \det(g_i) = \det(g_j)\}$. *(Cyclotomic surjectivity is deduced from `StrongUniformity`, not assumed.)*
- **Theorem 2C** (`uniform_multi_prime_pow_surj`): For every finite $F \subseteq I$, every finite set of primes $Q \subseteq \{p > B(d)\}$, and every exponent $r \ge 1$, the simultaneous mod-$p^r$ representation of $\operatorname{Gal}(\overline{\mathbb{Q}}/K^{\mathrm{ab}})$ onto $\prod_{i \in F} \prod_{p \in Q} \mathrm{SL}_2(\mathbb{Z}/p^r\mathbb{Z})$ is **surjective**.
- **Theorem 2D** (`uniform_infinite_adelic_surj`): The simultaneous continuous adelic Galois representation
  $$\operatorname{Gal}(\overline{\mathbb{Q}}/K^{\mathrm{ab}}) \;\longrightarrow\; \prod_{i \in I}\; \prod_{\substack{p > B(d) \\ p \text{ prime}}} \mathrm{SL}_2(\mathbb{Z}_p)$$
  is **surjective onto the entire (possibly infinite) large-prime adelic product**.

---

## Comparison with Multi-Curve Open Image Literature

- **Serre (1972)** proved single-curve non-uniform open image; **Ribet (1975)** proved finite-product non-uniform open image.
- **Lombardo (2016)** (*J. Number Theory* **168**, 386–412) proved unconditional effective bounds for finite products of elliptic curves (both for the global adelic index and for exceptional primes), depending on the **individual curves** (Faltings heights) and, notably in the index bound, on the **number of curves $k$**.
- **Mayle–Wang (2025)** (*J. Number Theory* **274**, 140–179; arXiv:2212.11472) proved GRH-conditional effective bounds for products of principally polarized abelian varieties (in particular, products of elliptic curves), depending on the **conductors** of the factors and on **$k$**.
- Conditionally on `StrongUniformity` and `AbelianUniformBounds.Galois`, the threshold $B(d)$ here is **independent of the curves $E_i$, the field $K$ (given $[K:\mathbb{Q}] \le d$), and the cardinality $|I|$**, yielding simultaneous large-prime $\mathrm{SL}_2(\mathbb{Z}_p)$ surjectivity even for **infinite** families of elliptic curves.

---

## Transparent Accounting of Assumptions

We explicitly separate what is taken as hypothesis versus what is formally proved:

1. **External hypotheses copied verbatim from `constantterm/gln`** ([`UniformOpenImage/GlnStatements.lean`](UniformOpenImage/GlnStatements.lean)):
   - `SerreUniformityQuestion.StrongUniformity` (`AbcConjecture/SerreUniformity/Statement/SerreUniformityQuestion.lean`, also in `AndrewVSutherland/alpoge-anon-claude`) and `AbelianUniformBounds.Galois` (`AbelianVarieties/UniformBounds/{Basic,Statement}.lean`, also corresponding to `uniformGaloisIsogenyBounds` in `alpoge-anon-claude`), passed as explicit theorem parameters (never declared as `axiom`).
2. **Pure algebra, Lie lifting & profinite topology (0 extra hypotheses)**:
   - [`SL2Theory.lean`](UniformOpenImage/SL2Theory.lean): perfection, normal-subgroup dichotomy, simplicity of $\mathrm{PSL}_2(\mathbb{F}_p)$ ($p \ge 5$), exact cardinalities, pairwise non-isomorphism across distinct primes, sign-centralizer, and full automorphism classification $\operatorname{Aut}(\mathrm{PSL}_2(\mathbb{F}_p)) \cong \mathrm{PGL}_2(\mathbb{F}_p)$.
   - [`SerreLifting.lean`](UniformOpenImage/SerreLifting.lean): solvability of principal congruence kernels, **Serre's Lifting Lemma** ($p \ge 5$), perfection of $\mathrm{SL}_2(\mathbb{Z}/p^r\mathbb{Z})$, and surjectivity of reduction maps.
   - [`GoursatRibet.lean`](UniformOpenImage/GoursatRibet.lean): Goursat's Lemma for simple groups, **Ribet's Lemma** for arbitrary finite products of simple groups and of $\mathrm{SL}_2(\mathbb{F}_{p_i})$, multi-prime Serre lifting, and profinite/Tychonoff compactness lifting to infinite products $\prod_{i \in I} \prod_{p \in P} \mathrm{SL}_2(\mathbb{Z}_p)$.
3. **Algebraic-geometry bridge packaged in `EllipticFamilyData`** ([`UniformOpenImage/MainTheorem.lean`](UniformOpenImage/MainTheorem.lean)):
   - `EllipticFamilyData` packages standard algebraic-geometry / Weil-pairing properties (existence & continuity of the $p$-adic representations $\rho_{E_i,p}$, Weil-pairing determinant identity $\det \rho_{E_i,p} = \chi_{\mathrm{cyc},p}$, $p$-torsion basis comparison with Weierstrass models, 1-dimensional abelian-variety base changes over finite extensions $L/K$, the characteristic-zero finite-kernel criterion `hFinKer`, and the pairwise non-$\overline{K}$-isogenous hypothesis `hNonIsog`).
   - Instantiating `EllipticFamilyData` directly from arbitrary `WeierstrassCurve K` models is **not** formalized in this repository; Theorems 1 and 2 are conditional on this standard bridge.
   - None of the surjectivity or factorization conclusions are assumed: finite-Galois factorization of mod-$p$ representations (`exists_finiteGalois_factor`), continuity of $\chi_{\mathrm{cyc},p}$ (`galAb_le_ker_χCycAdic`), single-curve $\mathrm{SL}_2$/$\mathrm{GL}_2$ surjectivity (`single_surj_of_strongUniformity`), and cyclotomic surjectivity are all **proved** inside `MainTheorem.lean`.

---

## Repository Structure

| File | Contents |
|---|---|
| [`paper/uniform_adelic_sl2_surjectivity.pdf`](paper/uniform_adelic_sl2_surjectivity.pdf) | Companion preprint v2 (17 pp., archived at [`doi:10.5281/zenodo.25767731`](https://doi.org/10.5281/zenodo.25767731); latest: [`10.5281/zenodo.25766304`](https://doi.org/10.5281/zenodo.25766304)) and [Typst source](paper/uniform_adelic_sl2_surjectivity.typ) |
| [`UniformOpenImage/GlnStatements.lean`](UniformOpenImage/GlnStatements.lean) | Verbatim `StrongUniformity` & `AbelianUniformBounds.Galois` definitions from `constantterm/gln` |
| [`UniformOpenImage/SL2Theory.lean`](UniformOpenImage/SL2Theory.lean) | Self-contained theory of $\mathrm{SL}_2(\mathbb{F}_p)$, $\mathrm{PSL}_2(\mathbb{F}_p)$, and $\operatorname{Aut}(\mathrm{PSL}_2(\mathbb{F}_p)) \cong \mathrm{PGL}_2(\mathbb{F}_p)$ |
| [`UniformOpenImage/SerreLifting.lean`](UniformOpenImage/SerreLifting.lean) | Congruence kernels, solvability, Serre's Lifting Lemma, perfection of $\mathrm{SL}_2(\mathbb{Z}/p^r\mathbb{Z})$ |
| [`UniformOpenImage/GoursatRibet.lean`](UniformOpenImage/GoursatRibet.lean) | Goursat's Lemma, Ribet's Lemma, multi-prime lifting, profinite Tychonoff lifting |
| [`UniformOpenImage/FreyMazur.lean`](UniformOpenImage/FreyMazur.lean) | Helper lift lemmas from `AbelianUniformBounds.Galois` + Quadratic-Twist Projective Descent |
| [`UniformOpenImage/MainTheorem.lean`](UniformOpenImage/MainTheorem.lean) | Theorems 1 & 2A–2D (Pairwise Independence & Uniform Infinite-Product Large-Prime Adelic Surjectivity) |
| [`UniformOpenImage/AxiomsCheck.lean`](UniformOpenImage/AxiomsCheck.lean) | Automated `#print axioms` verification for all 28 exported theorems |
| [`.github/workflows/ci.yml`](.github/workflows/ci.yml) | GitHub Actions workflow verifying `lake build`, `AxiomsCheck.lean`, and zero `sorry`/custom axioms |
| [`UniformOpenImage.lean`](UniformOpenImage.lean) | Root module importing the full tower |

---

## Build & Verification

Requires Lean toolchain `leanprover/lean4:v4.34.1` (pinned in [`lean-toolchain`](lean-toolchain)) and Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612` (pinned in [`lakefile.toml`](lakefile.toml) and [`lake-manifest.json`](lake-manifest.json)):

```bash
lake exe cache get
lake build UniformOpenImage
lake env lean UniformOpenImage/AxiomsCheck.lean
```

Every push and pull request runs the full build, scans for forbidden keywords (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`), and verifies that all 28 theorems in [`AxiomsCheck.lean`](UniformOpenImage/AxiomsCheck.lean) depend exclusively on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.

---

## License

Apache-2.0 (matching `constantterm/gln`). See [`LICENSE`](LICENSE).
