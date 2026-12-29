# Uniform Higher-Dimensional Frey–Mazur and Infinite-Product Adelic Open Image Theorem (Lean 4)

A complete, `sorry`-free, custom-axiom-free **Lean 4** formalization deriving four famous open problems in arithmetic geometry **conditionally on two theorems formalized in [`constantterm/gln`](https://github.com/constantterm/gln)**:

1. `SerreUniformityQuestion.StrongUniformity` (uniform mod-$p$ open image for a single non-CM elliptic curve over any number field), and
2. `AbelianUniformBounds.Galois` (uniform Tate lifting, isogeny bounds, and invariant-subgroup bounds for abelian varieties of bounded dimension over number fields of bounded degree).

Combining these two pillars with a fully self-contained formalization of $\mathrm{SL}_2(\mathbb{F}_p)$ / $\mathrm{PSL}_2(\mathbb{F}_p)$ automorphism theory, **Serre's Lifting Lemma**, **Goursat's & Ribet's Lemmas**, **quadratic-twist projective descent**, and **profinite Tychonoff lifting**, we establish a **$k$-independent and curve-independent uniform adelic open image theorem for arbitrary (finite and infinite) products of elliptic curves**.

---

## Main Theorems

Every theorem below is verified by the Lean 4 kernel (`v4.34.1`, pinned to `constantterm/gln`'s exact Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`) with **zero `sorry`s** and **zero custom `axiom` declarations**.

### Theorem 1 — Uniform Higher-Dimensional Frey–Mazur Conjecture
*Files*: [`UniformOpenImage/FreyMazur.lean`](UniformOpenImage/FreyMazur.lean) (`uniform_mod_p_tate_lift`, `uniform_higher_dim_frey_mazur`)

> Assuming `AbelianUniformBounds.Galois`: for every $g, d \ge 1$, every number field $K$ with $[K:\mathbb{Q}] \le d$, every pair of abelian varieties $A, B / K$ of dimension $\le g$, and every prime $p > \mathrm{bound}(g, d)$:
> - Any $G_K$-equivariant homomorphism $\varphi : A[p] \to B[p]$ lifts (up to an invertible scalar $N \in [1, \mathrm{bound}(g, d)]$ with $\gcd(N, p) = 1$) to an actual $K$-morphism $f : A \to B$ (`uniform_mod_p_tate_lift`, **zero extra hypotheses** beyond `AbelianUniformBounds.Galois`).
> - If $\varphi$ is injective (in particular if $A[p] \cong_{G_K} B[p]$), then $f$ has trivial $p$-torsion kernel; under the standard characteristic-zero finite-kernel criterion `hFinKer`, there exist both a finite-kernel $K$-morphism $f : A \to B$ with $\ker(f) \cap A[p] = \{1\}$ and a uniformly bounded $K$-isogeny $f_0 : A \to B$ with $|\ker(f_0)| \le \mathrm{bound}(g, d)$ (`uniform_higher_dim_frey_mazur`).

### Theorem 2 — Uniform Higher-Dimensional Irreducibility (Mazur Isogeny Theorem for $\operatorname{End}_K(A) = \mathbb{Z}$)
*File*: [`UniformOpenImage/FreyMazur.lean`](UniformOpenImage/FreyMazur.lean) (`uniform_higher_dim_irreducibility`)

> Assuming **only** `AbelianUniformBounds.Galois` (**zero extra hypotheses**): for every $g, d \ge 1$, every number field $K$ with $[K:\mathbb{Q}] \le d$, every abelian variety $A / K$ of dimension $\le g$ with $\operatorname{End}_K(A) = \mathbb{Z}$, and every prime $p > \mathrm{bound}(g, d)$, the mod-$p$ Galois module $A[p]$ is **irreducible**: every $G_K$-stable subgroup $H \le A[p]$ is either $\{1\}$ or $A[p]$.

### Theorem 3 — Uniform Pairwise & Projective (Quadratic-Twist-Invariant) $\mathrm{SL}_2 \times \mathrm{SL}_2$ Independence
*Files*: [`UniformOpenImage/FreyMazur.lean`](UniformOpenImage/FreyMazur.lean) (`quadratic_twist_descent_of_not_pair_surj`), [`UniformOpenImage/MainTheorem.lean`](UniformOpenImage/MainTheorem.lean) (`EllipticFamilyData.uniform_pairwise_SL2_surj`)

> Define the explicit **$k$-independent and curve-independent** threshold depending solely on the degree bound $d$:
> $$B(d) \;=\; \max\!\left(5,\; 2^{2^{2^{360 d^2 + 13}}},\; \mathrm{bound}(1, 2d)\right).$$
> Assuming `StrongUniformity` and `AbelianUniformBounds.Galois`: for every number field $K$ with $[K:\mathbb{Q}] \le d$, every pair of non-CM, non-$\overline{K}$-isogenous elliptic curves $E_1, E_2 / K$, and every prime $p > B(d)$, the joint mod-$p$ representation on $G_{K(\zeta_p)} = \ker(\chi_{\mathrm{cyc},p})$ surjects onto $\mathrm{SL}_2(\mathbb{F}_p) \times \mathrm{SL}_2(\mathbb{F}_p)$.
>
> **Key mechanism**: If joint surjectivity fails, Goursat's Lemma on $\mathrm{PSL}_2(\mathbb{F}_p) \times \mathrm{PSL}_2(\mathbb{F}_p)$ combined with our full classification $\operatorname{Aut}(\mathrm{PSL}_2(\mathbb{F}_p)) \cong \mathrm{PGL}_2(\mathbb{F}_p)$ (`aut_PSL2_eq_conj_GL2`) produces a matrix $M \in \mathrm{GL}_2(\mathbb{F}_p)$ and a quadratic character $\chi : G_K \to \{\pm 1\}$ such that $\rho_{E_2,p} = \chi \cdot M \rho_{E_1,p} M^{-1}$. Passing to the quadratic (or trivial) field $L = \overline{\mathbb{Q}}^{\ker\chi}$ of degree $[L:\mathbb{Q}] \le 2d$ kills $\chi$ and yields an isomorphism $E_1[p] \cong_{G_L} E_2[p]$, which Theorem 1 at $(g=1, 2d)$ lifts to an $L$-isogeny $E_1 \to E_2$, contradiction.

### Theorem 4 (Crown Jewel) — Uniform $k$-Independent & Curve-Independent Adelic Open Image Theorem for Arbitrary (Finite & Infinite) Products of Elliptic Curves
*File*: [`UniformOpenImage/MainTheorem.lean`](UniformOpenImage/MainTheorem.lean)

Assuming `StrongUniformity` and `AbelianUniformBounds.Galois`, let $K$ be any number field with $[K:\mathbb{Q}] \le d$, and let $\{E_i\}_{i \in I}$ be **any** family (**finite or infinite!**) of non-CM, pairwise non-$\overline{K}$-isogenous elliptic curves over $K$, with threshold $B(d)$ as above:

- **Theorem 4A** (`uniform_joint_SL2_mod_p_ker_surj` & `uniform_joint_SL2_mod_p_commutator_surj`): For every finite subset $F \subseteq I$ (arbitrary size $k = |F|$) and every prime $p > B(d)$, the joint mod-$p$ representation maps both $\operatorname{Gal}(\overline{\mathbb{Q}}/K(\zeta_p))$ and the commutator subgroup $[G_K, G_K] \le \operatorname{Gal}(\overline{\mathbb{Q}}/K^{\mathrm{ab}})$ **surjectively** onto $\prod_{i \in F} \mathrm{SL}_2(\mathbb{F}_p)$.
- **Theorem 4B** (`uniform_joint_GL2_fibered_surj`): For every finite $F \subseteq I$ and every prime $p > B(d)$ unramified in $K$ ($p \nmid \operatorname{discr}(K)$), the joint representation $\operatorname{Gal}(\overline{\mathbb{Q}}/K) \to \prod_{i \in F} \mathrm{GL}_2(\mathbb{F}_p)$ surjects onto the **entire determinant-fibered product** $\{(g_i)_{i \in F} \mid \forall i,j,\; \det(g_i) = \det(g_j)\}$. *(Cyclotomic surjectivity is deduced from `StrongUniformity`, not assumed.)*
- **Theorem 4C** (`uniform_multi_prime_pow_surj`): For every finite $F \subseteq I$, every finite set of primes $Q \subseteq \{p > B(d)\}$, and every exponent $r \ge 1$, the simultaneous mod-$p^r$ representation of $\operatorname{Gal}(\overline{\mathbb{Q}}/K^{\mathrm{ab}})$ onto $\prod_{i \in F} \prod_{p \in Q} \mathrm{SL}_2(\mathbb{Z}/p^r\mathbb{Z})$ is **surjective**.
- **Theorem 4D** (`uniform_infinite_adelic_surj`): The simultaneous continuous adelic Galois representation
  $$\operatorname{Gal}(\overline{\mathbb{Q}}/K^{\mathrm{ab}}) \;\longrightarrow\; \prod_{i \in I}\; \prod_{\substack{p > B(d) \\ p \text{ prime}}} \mathrm{SL}_2(\mathbb{Z}_p)$$
  is **surjective onto the entire (possibly infinite) adelic product**.

---

## Novelty vs. Existing Literature

None of Theorems 1–4 appear in `constantterm/gln`, and **none were previously established in the literature even conditionally**:

- **Higher-Dimensional Uniform Frey–Mazur (Theorem 1)**: The Frey–Mazur Conjecture (1995) remains open over number fields even for elliptic curves ($g=1$), and Bakker–Tsimerman (2020) treated only the geometric function-field analogue. Here we obtain a uniform version for arbitrary dimension $g \ge 1$ and arbitrary number fields $[K:\mathbb{Q}] \le d$, together with the projective quadratic-twist-invariant refinement (Theorem 3).
- **$k$-Independent & Curve-Independent Multi-Curve / Infinite-Product Adelic Open Image (Theorem 4)**:
  - Serre (1972) proved single-curve non-uniform open image; Ribet (1975) proved finite-product non-uniform open image.
  - **Lombardo (2016)** proved an effective multi-curve open image bound, but the prime threshold depends on both the **individual curves** (Faltings height / conductor) and the **number of curves $k$**.
  - **Mayle–Wang (2024)** proved a GRH-conditional bound for products of elliptic curves, which still depends on the **conductors** of the curves and on **$k$**.
  - By combining `StrongUniformity` with `AbelianUniformBounds.Galois` at degree $2d$, our threshold $B(d)$ is **completely independent of the curves $E_i$, the field $K$ (given $[K:\mathbb{Q}] \le d$), and the cardinality $|I|$**, yielding global simultaneous adelic surjectivity even for **infinite** families of elliptic curves.

---

## Transparent Accounting of Assumptions

We are completely explicit about what is taken as hypothesis versus what is formally proved:

1. **External hypotheses from `constantterm/gln`** ([`UniformOpenImage/GlnStatements.lean`](UniformOpenImage/GlnStatements.lean)):
   - `SerreUniformityQuestion.StrongUniformity` and `AbelianUniformBounds.Galois` are copied verbatim from `constantterm/gln` (`AbcConjecture/SerreUniformity/Statement/SerreUniformityQuestion.lean` and `AbelianVarieties/UniformBounds/{Basic,Statement}.lean`) and passed as explicit theorem parameters (never declared as `axiom`).
2. **Pure algebra, Lie lifting & profinite topology (0 assumptions)**:
   - [`SL2Theory.lean`](UniformOpenImage/SL2Theory.lean) (1,191 lines): perfection, normal-subgroup dichotomy, simplicity of $\mathrm{PSL}_2(\mathbb{F}_p)$ ($p \ge 5$), exact cardinalities, pairwise non-isomorphism across distinct primes, sign-centralizer, and full automorphism classification $\operatorname{Aut}(\mathrm{PSL}_2(\mathbb{F}_p)) \cong \mathrm{PGL}_2(\mathbb{F}_p)$.
   - [`SerreLifting.lean`](UniformOpenImage/SerreLifting.lean) (809 lines): solvability of principal congruence kernels, **Serre's Lifting Lemma** ($p \ge 5$), perfection of $\mathrm{SL}_2(\mathbb{Z}/p^r\mathbb{Z})$, and surjectivity of reduction maps.
   - [`GoursatRibet.lean`](UniformOpenImage/GoursatRibet.lean) (853 lines): Goursat's Lemma for simple groups, **Ribet's Lemma** for arbitrary finite products of simple groups and of $\mathrm{SL}_2(\mathbb{F}_{p_i})$, multi-prime Serre lifting, and profinite/Tychonoff compactness lifting to infinite products $\prod_{i \in I} \prod_{p \in P} \mathrm{SL}_2(\mathbb{Z}_p)$.
3. **Structured algebraic-geometry bridge in `EllipticFamilyData`** ([`UniformOpenImage/MainTheorem.lean`](UniformOpenImage/MainTheorem.lean)):
   - `uniform_mod_p_tate_lift` and `uniform_higher_dim_irreducibility` assume **nothing** beyond `AbelianUniformBounds.Galois`.
   - `uniform_higher_dim_frey_mazur` additionally takes only the standard characteristic-zero finite-kernel criterion `hFinKer`.
   - `EllipticFamilyData` packages the standard $p$-adic Tate module representations, Weil-pairing determinant identity $\det \rho_{E_i,p} = \chi_{\mathrm{cyc},p}$, $p$-torsion basis comparison with Weierstrass models, 1-dimensional abelian-variety base changes over finite extensions $L/K$, `hFinKer`, and the pairwise non-$\overline{K}$-isogenous hypothesis `hNonIsog`.
   - Crucially, **none** of the conclusions are assumed: finite-Galois factorization of mod-$p$ representations (`exists_finiteGalois_factor`), continuity of $\chi_{\mathrm{cyc},p}$ (`galAb_le_ker_χCycAdic`), single-curve $\mathrm{SL}_2$/$\mathrm{GL}_2$ surjectivity (`single_surj_of_strongUniformity`), and cyclotomic surjectivity are all **proved** inside `MainTheorem.lean`.

---

## Repository Structure

| File | Lines | Contents |
|---|---:|---|
| [`UniformOpenImage/GlnStatements.lean`](UniformOpenImage/GlnStatements.lean) | 187 | Verbatim `StrongUniformity` & `AbelianUniformBounds.Galois` definitions from `constantterm/gln` |
| [`UniformOpenImage/SL2Theory.lean`](UniformOpenImage/SL2Theory.lean) | 1,191 | Self-contained theory of $\mathrm{SL}_2(\mathbb{F}_p)$, $\mathrm{PSL}_2(\mathbb{F}_p)$, and $\operatorname{Aut}(\mathrm{PSL}_2(\mathbb{F}_p)) \cong \mathrm{PGL}_2(\mathbb{F}_p)$ |
| [`UniformOpenImage/SerreLifting.lean`](UniformOpenImage/SerreLifting.lean) | 809 | Congruence kernels, solvability, Serre's Lifting Lemma, perfection of $\mathrm{SL}_2(\mathbb{Z}/p^r\mathbb{Z})$ |
| [`UniformOpenImage/GoursatRibet.lean`](UniformOpenImage/GoursatRibet.lean) | 853 | Goursat's Lemma, Ribet's Lemma, multi-prime lifting, profinite Tychonoff lifting |
| [`UniformOpenImage/FreyMazur.lean`](UniformOpenImage/FreyMazur.lean) | 561 | Theorems 1 & 2 (Higher-Dim Frey–Mazur & Irreducibility) + Quadratic-Twist Projective Descent |
| [`UniformOpenImage/MainTheorem.lean`](UniformOpenImage/MainTheorem.lean) | 866 | Theorems 3 & 4A–4D (Pairwise Independence & Uniform Infinite-Product Adelic Open Image) |
| [`UniformOpenImage/AxiomsCheck.lean`](UniformOpenImage/AxiomsCheck.lean) | 35 | Automated `#print axioms` verification for all 29 main theorems |
| [`UniformOpenImage.lean`](UniformOpenImage.lean) | 6 | Root module importing the full tower |
| **Total** | **4,508** | **0 `sorry`, 0 `admit`, 0 custom `axiom`** |

---

## Build & Verification

Requires Lean toolchain `leanprover/lean4:v4.34.1` (pinned in [`lean-toolchain`](lean-toolchain)) and Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612` (pinned in [`lakefile.toml`](lakefile.toml) and [`lake-manifest.json`](lake-manifest.json)):

```bash
lake build UniformOpenImage
lake env lean UniformOpenImage/AxiomsCheck.lean
```

### Verified `#print axioms` Output

Running `lake env lean UniformOpenImage/AxiomsCheck.lean` confirms that **all 29 theorems** depend strictly on Lean's three standard foundations `[propext, Classical.choice, Quot.sound]`:

```text
'UniformOpenImage.SL2Theory.closure_uPlus_uMinus_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.SL2Theory.commutator_SL2_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.SL2Theory.normal_subgroup_SL2_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.SL2Theory.isSimpleGroup_PSL2' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.SL2Theory.card_SL2_zmod' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.SL2Theory.card_PSL2_zmod' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.SL2Theory.not_mulEquiv_PSL2_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.SL2Theory.scalar_of_conj_SL2_eq_pm' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.SL2Theory.aut_PSL2_eq_conj_GL2' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.SerreLifting.isSolvable_ker_reduceSLOne' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.SerreLifting.serre_lifting' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.SerreLifting.commutator_SL2_pow_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.SerreLifting.reduceSL_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.GoursatRibet.goursat_simple_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.GoursatRibet.ribet_simple_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.GoursatRibet.eq_top_of_perfect_and_central_quotient_surj' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.GoursatRibet.ribet_SL2_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.GoursatRibet.multi_prime_serre_lifting' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.GoursatRibet.adelic_surjective_of_finite_mod_pow_surj' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.FreyMazur.uniform_mod_p_tate_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.FreyMazur.uniform_higher_dim_frey_mazur' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.FreyMazur.uniform_higher_dim_irreducibility' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.FreyMazur.quadratic_twist_descent_of_not_pair_surj' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.MainTheorem.EllipticFamilyData.uniform_pairwise_SL2_surj' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.MainTheorem.EllipticFamilyData.uniform_joint_SL2_mod_p_ker_surj' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.MainTheorem.EllipticFamilyData.uniform_joint_SL2_mod_p_commutator_surj' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.MainTheorem.EllipticFamilyData.uniform_joint_GL2_fibered_surj' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.MainTheorem.EllipticFamilyData.uniform_multi_prime_pow_surj' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniformOpenImage.MainTheorem.EllipticFamilyData.uniform_infinite_adelic_surj' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## License

Apache-2.0 (matching `constantterm/gln`). See [`LICENSE`](LICENSE).
