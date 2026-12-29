// Uniform Large-Prime Adelic SL_2 Surjectivity for Arbitrary Products of Elliptic Curves
// Publication-grade mathematical research paper formatted in AMS / arXiv style.

#let short-title = "UNIFORM LARGE-PRIME ADELIC SL₂ SURJECTIVITY"
#let author-name = "AkairoMono"

#set document(
  title: "Uniform Large-Prime Adelic SL₂ Surjectivity for Arbitrary Products of Elliptic Curves",
  author: author-name,
  date: datetime(year: 2026, month: 12, day: 30),
)

#set page(
  paper: "us-letter",
  margin: (top: 1.05in, bottom: 1.05in, left: 1.12in, right: 1.12in),
  header: context {
    let pg = counter(page).get().first()
    if pg > 1 {
      set text(size: 8.5pt, font: "New Computer Modern")
      block(
        width: 100%,
        inset: (bottom: 4pt),
        stroke: (bottom: 0.4pt + luma(145)),
      )[
        #if calc.odd(pg) {
          grid(
            columns: (1fr, auto),
            align(center)[#smallcaps(short-title)],
            [#pg],
          )
        } else {
          grid(
            columns: (auto, 1fr),
            [#pg],
            align(center)[#smallcaps(author-name)],
          )
        }
      ]
    }
  },
  footer: context {
    let pg = counter(page).get().first()
    if pg == 1 {
      align(center)[#text(size: 9pt)[#pg]]
    }
  },
)

#set text(
  font: "New Computer Modern",
  size: 10.5pt,
  lang: "en",
  hyphenate: true,
)

// Inherit text size cleanly in all math environments (titles, abstract, body, tables)
#show math.equation: set text(font: "New Computer Modern Math")
#show raw: set text(font: "DejaVu Sans Mono", size: 0.86em)

#set par(
  justify: true,
  leading: 0.62em,
  spacing: 0.65em,
  first-line-indent: (amount: 1.35em, all: false),
)

#set heading(numbering: "1.1.")
#show heading.where(level: 2): it => {
  v(1.05em, weak: true)
  set text(size: 10.5pt, weight: "bold")
  block(sticky: true, below: 0.6em)[
    #counter(heading).display() #h(0.35em) #it.body
  ]
}

#show link: set text(fill: rgb("#1a3c6e"))

// Math shorthand operators
#let SL = math.op("SL")
#let GL = math.op("GL")
#let PSL = math.op("PSL")
#let PGL = math.op("PGL")
#let Gal = math.op("Gal")
#let Aut = math.op("Aut")
#let End = math.op("End")
#let Hom = math.op("Hom")
#let Ad = math.op("Ad")
#let tr = math.op("tr")
#let discr = math.op("discr")
#let ker = math.op("ker")
#let im = math.op("im")
#let id = math.op("id")
#let ord = math.op("ord")
#let diag = math.op("diag")
#let graph = math.op("graph")
#let red = math.op("red")
#let dim = math.op("dim")
#let ab = math.upright("ab")
#let cyc = math.upright("cyc")
#let ad = math.upright("ad")
#let bound = math.op("bound")
#let ack = math.op("ack")
#let Fp = $bb(F)_p$
#let Fq = $bb(F)_q$
#let Zp = $bb(Z)_p$
#let Qbar = $overline(bb(Q))$
#let Kbar = $overline(K)$
#let Kab = $K^ab$
#let GK = $G_K$
#let GL2 = $GL_2$
#let SL2 = $SL_2$
#let PSL2 = $PSL_2$
#let PGL2 = $PGL_2$

// Clickable AMS-style citation helper & bibliography entries
#let cit(key) = link(label(key))[#text(fill: rgb("#1a3c6e"))[\[#key\]]]
#let bib-item(key, body) = block(below: 0.55em)[
  #box[#strong[\[#key\]] #label(key)] #h(0.5em) #body
]

// Number ONLY labeled display equations, and format @eq:... references as (1)
#set math.equation(numbering: "(1)", supplement: none)
#show math.equation: it => {
  if it.block and it.numbering != none and not it.has("label") {
    counter(math.equation).update(v => v - 1)
    math.equation(it.body, block: true, numbering: none)
  } else {
    it
  }
}
#show ref: it => {
  let el = it.element
  if el != none and el.func() == math.equation {
    link(it.target)[#text(fill: rgb("#1a3c6e"))[(#numbering("1", ..counter(math.equation).at(el.location())))]]
  } else {
    it
  }
}

// Unified theorem counter reset per section
#let thm-counter = counter("thm")
#show heading.where(level: 1): it => {
  thm-counter.update(0)
  v(1.3em, weak: true)
  set text(size: 11.5pt, weight: "bold")
  block(sticky: true, below: 0.55em)[
    #if it.numbering != none [#counter(heading).display() #h(0.45em)]#smallcaps(it.body)
  ]
}

// Section-numbered theorem environments (title accepts rich content!)
#let thm-env(kind, title: none, body-italic: true, body) = {
  thm-counter.step()
  let header = context {
    let sec = counter(heading).get().first()
    let num = thm-counter.get().first()
    strong[#kind #sec.#num]
    if title != none [ (#title)]
    strong[.]
  }
  block(width: 100%, above: 1.05em, below: 0.75em)[
    #set par(first-line-indent: 0em)
    #header #h(0.3em) #if body-italic { emph(body) } else { body }
  ]
}

// Headline Main Theorem environment (numbered Theorem 1, Theorem 2)
#let main-thm(num, title: none, body) = {
  block(
    width: 100%,
    inset: (left: 0.95em, right: 0.75em, top: 0.7em, bottom: 0.7em),
    stroke: (left: 1.6pt + rgb("#23395d")),
    fill: luma(249),
    above: 0.95em,
    below: 0.95em,
  )[
    #set par(first-line-indent: 0em)
    #strong[Theorem #num]#if title != none [ (#title)]#strong[.] #h(0.25em) #emph(body)
  ]
}

// External Hypothesis environment (accepts rich content for title)
#let hypothesis-box(tag, title, body) = {
  block(
    width: 100%,
    inset: (left: 0.9em, right: 0.65em, top: 0.6em, bottom: 0.6em),
    stroke: (left: 1.1pt + luma(120)),
    above: 0.85em,
    below: 0.85em,
  )[
    #set par(first-line-indent: 0em)
    #block(below: 0.35em)[#set par(justify: false); #strong[Hypothesis (#tag)] --- #strong[#title].]
    #body
  ]
}

// Proof environment with clean spacing and inline QED square
#let proof(title: "Proof", body) = {
  block(width: 100%, above: 0.45em, below: 1.05em)[
    #emph[#title.] #h(0.25em) #body #h(1fr) #box[$square.stroked$]
  ]
}

// ============================================================================
// TITLE BLOCK
// ============================================================================

#align(center)[
  #v(0.2em)
  #text(size: 14.5pt, weight: "bold", tracking: 0.01em)[
    Uniform Large-Prime Adelic $SL_2$ Surjectivity for \
    Arbitrary Products of Elliptic Curves
  ]
  #v(0.55em)
  #text(size: 10.5pt)[#smallcaps(author-name)]
  #v(0.25em)
  #text(size: 9pt, fill: luma(70))[
    Lean 4 artifact (`v1.0.0`): #link("https://doi.org/10.5281/zenodo.25765020")[`doi:10.5281/zenodo.25765020`] #h(0.6em) $dot.c$ #h(0.6em) #link("https://github.com/AkairoMono/uniform-adelic-open-image")[`github.com/AkairoMono/uniform-adelic-open-image`]
  ]
  #v(0.95em)
]

// Abstract
#pad(x: 2.0em)[
  #set text(size: 9.2pt)
  #set par(leading: 0.56em, first-line-indent: 0em)
  #strong[Abstract.] #h(0.2em)
  Assuming two uniform arithmetic-geometric statements formalized in `constantterm/gln` --- single-curve uniform mod-$p$ open image for non-CM elliptic curves over number fields (`StrongUniformity`) and uniform Galois isogeny and Tate lifting bounds for abelian varieties of bounded dimension over number fields of bounded degree (`AbelianUniformBounds.Galois`) --- we prove a curve-independent and cardinality-independent large-prime adelic $SL_2$ surjectivity theorem for arbitrary (finite or infinite) products of elliptic curves.
  Specifically, for every integer $d >= 1$, define the explicit threshold
  $ B(d) = max(5, 2^(2^(2^(360 d^2 + 13))), bound(1, 2d)), $
  depending solely on $d$. Let $K$ be any number field with $[K : bb(Q)] <= d$, and let ${E_i}_(i in I)$ be any nonempty (possibly infinite) family of non-CM, pairwise non-$Kbar$-isogenous elliptic curves over $K$.
  We first establish uniform pairwise mod-$p$ independence over $K(zeta_p)$ for every prime $p > B(d)$ (Theorem 1) via a quadratic-twist projective descent that eliminates potential quadratic entanglements by passing to extensions of degree at most $2d$.
  We then combine Goursat's lemma, Ribet's lemma, Serre's #box[$p$-adic] lifting lemma, multi-prime congruence lifting, and profinite Tychonoff compactness to prove that the simultaneous continuous adelic representation
  $ Gal(Qbar \/ Kab) -> product_(i in I) product_(p > B(d)) SL2(Zp) $
  is surjective onto the entire large-prime adelic product, together with mod-$p$ commutator surjectivity, determinant-fibered $GL2(Fp)$ surjectivity at unramified primes $p > B(d)$, and multi-prime prime-power surjectivity (Theorem 2).
  Every algebraic, profinite, and Galois-theoretic step of the argument is formally verified in Lean 4 (`v4.34.1`) with no `sorry` placeholders and no custom axioms.
]

#v(0.5em)
#pad(x: 2.0em)[
  #set text(size: 8.5pt, fill: luma(65))
  #set par(first-line-indent: 0em)
  #emph[2020 Mathematics Subject Classification.] Primary 11F80, 11G05; Secondary 11G10, 20E18, 68V20. \
  #emph[Keywords.] Elliptic curves, Galois representations, adelic open image theorem, Serre's uniformity problem, Ribet's lemma, Serre's lifting lemma, quadratic-twist descent, Lean 4 formalization.
]
#v(0.75em)

// ============================================================================
// SECTION 1: INTRODUCTION AND MAIN RESULTS
// ============================================================================

= Introduction and Main Results

Let $K$ be a number field with absolute Galois group $GK = Gal(Qbar \/ K)$, and let $E \/ K$ be an elliptic curve without complex multiplication. For each prime $p$, the Galois action on the #box[$p$-adic] Tate module $T_(p)(E) tilde.equiv Zp^2$ yields a continuous representation
$ rho_(E,p) : GK -> GL2(Zp) $
whose determinant is the #box[$p$-adic] cyclotomic character $chi_(cyc,p) : GK -> Zp^times$, with mod-$p$ reduction $overline(rho)_(E,p) : GK -> GL2(Fp)$.
Serre's celebrated Open Image Theorem #cit("Ser72") proves that for a single non-CM elliptic curve $E \/ K$, the image of the combined adelic representation $GK -> product_p GL2(Zp)$ is open; in particular, $overline(rho)_(E,p)(GK)$ contains $SL2(Fp)$ for all sufficiently large primes $p$ depending on $E$ and $K$.
Serre's Uniformity Problem asks whether this threshold can be chosen independently of $E$, depending only on the degree $d = [K : bb(Q)]$.

When passing from a single curve to a family ${E_i}_(i in I)$ of non-CM, pairwise non-$Kbar$-isogenous elliptic curves over $K$, Serre #cit("Ser72") (§6) established the open image theorem for pairs ($k = 2$), and Ribet #cit("Rib76") (Lemma 5.2.2, extending the group-theoretic methods developed for modular forms in #cit("Rib75")) provided the finite-product independence framework showing that for any finite family of size $k = |I|$, the joint Galois representation has open image in the determinant-fibered product inside $product_(i=1)^k product_p GL2(Zp)$.
Subsequent effective results made this quantitative for finite products: Lombardo #cit("Lom16") established unconditional effective bounds (both for the global adelic index and for exceptional primes) depending on the individual curves (via their Faltings heights) and, notably in the index bound, on the number of curves $k$; Mayle and Wang #cit("MW25") established GRH-conditional effective bounds for products of principally polarized abelian varieties (in particular, products of elliptic curves) depending on the conductors of the factors and on $k$.

In this paper, we ask how far uniformity extends once one assumes both single-curve Serre uniformity and uniform Galois isogeny/Tate-lifting bounds for abelian varieties --- specifically, the two statements `SerreUniformityQuestion.StrongUniformity` and `AbelianUniformBounds.Galois` formalized in `constantterm/gln` #cit("Gln26") (see also #cit("Sut26")).
Our main result shows that for large primes $p > B(d)$, the threshold becomes #emph[completely independent of the curves $E_i$, the field $K$ (given $[K : bb(Q)] <= d$), and the number (or even finiteness) of curves in the family], yielding simultaneous surjectivity onto the entire (possibly infinite) large-prime adelic product $product_(i in I) product_(p > B(d)) SL2(Zp)$ already upon restriction to $Gal(Qbar \/ Kab)$.

== External Hypotheses and Scope

Let $Qbar$ be a fixed algebraic closure of $bb(Q)$, and for any subfield $K subset.eq Qbar$ with $[K : bb(Q)] < infinity$, denote by $discr(K) in bb(Z)$ the absolute discriminant of $K$. We take the following two statements from `constantterm/gln` #cit("Gln26") as explicit conditional hypotheses throughout this paper.

#hypothesis-box("SU", [Strong Uniformity (`SerreUniformityQuestion.StrongUniformity`)])[
  For every number field $K$, every non-CM elliptic curve $E \/ K$, and every prime $p$ satisfying
  $ p > 2^(2^(2^(360 [K : bb(Q)]^2 + 13))), $
  there exists an $Fp$-basis of $E[p](Qbar)$ in which the mod-$p$ representation $overline(rho)_(E,p) : GK -> GL2(Fp)$ hits every matrix $g in GL2(Fp)$ such that either $det(g) = 1$ or $p divides.not discr(K)$.
]

#hypothesis-box("UB", [Uniform Abelian Variety Bounds (`AbelianUniformBounds.Galois`)])[
  Let $bound : bb(N) times bb(N) -> bb(N)$ be the explicit function defined in `constantterm/gln` by
  $ bound(g, d) := (ack(6, g + 9) dot.c d)^(ack(6, g + 9)), $
  where $ack$ denotes the Péter--Robinson Ackermann function (formalized as `Nat.ack` in Mathlib). Then for all integers $g, d >= 0$, every number field $K$ with $[K : bb(Q)] <= d$, and all abelian varieties $A, B \/ K$ of dimension at most $g$:
  + #emph[(Uniform Tate lifting)] There exists a positive integer $N <= bound(g, d)$ such that for every nonzero $n in bb(N)$ and every $GK$-equivariant homomorphism $phi : A[n](Qbar) -> B[n](Qbar)$, there exists a $K$-morphism of abelian varieties (i.e., a $K$-homomorphism of group schemes) $f : A -> B$ satisfying $f(P) = [N] phi(P)$ for all $P in A[n](Qbar)$.
  + #emph[(Uniform isogeny bounds)] Whenever there exists a $K$-morphism of abelian varieties $A -> B$ with finite kernel, there exists a $K$-morphism of abelian varieties $A -> B$ whose kernel has cardinality at most $bound(g, d)$.
]

#thm-env("Remark", title: [Scope, attribution, and terminology], body-italic: false)[
  Uniform higher-dimensional Frey--Mazur (`AbelianUniformBounds.Congruent`) and single-curve uniform open image (`AbelianUniformBounds.Serre`) already appear in `constantterm/gln` #cit("Gln26"), and elliptic Frey--Mazur appears in #cit("Sut26"). Accordingly, we do #emph[not] claim Frey--Mazur or irreducibility as standalone theorems here; we invoke Hypothesis (UB) solely through the short helper lift (Lemma 3.2) inside the proof of Theorem 1.
  Moreover, our main results establish #emph[large-prime adelic surjectivity away from $p <= B(d)$] over $Kab$; they do not bound indices or finite-prime entanglements at primes $p <= B(d)$.
]

== Setup for Families of Elliptic Curves

To keep the bridge between algebraic geometry and profinite group theory completely transparent (matching the structure `EllipticFamilyData` in our Lean 4 formalization #cit("Aka26")), we record the standard data attached to a family ${E_i}_(i in I)$ of elliptic curves over a number field $K$ with $[K : bb(Q)] <= d$:

+ Each $E_i \/ K$ is a smooth non-CM elliptic curve over $K$, and for $i != j$ the curves $E_i$ and $E_j$ are not isogenous over any finite extension $L \/ K$ (i.e., pairwise non-$Kbar$-isogenous).
+ For each $i in I$ and prime $p$, we are given the continuous #box[$p$-adic] Galois representation $rho_(i,p) : GK -> GL2(Zp)$ (for the Krull topology on $GK$ and the #box[$p$-adic] topology on $GL2(Zp)$), together with a common #box[$p$-adic] cyclotomic character $chi_(cyc,p) : GK -> Zp^times$ (with mod-$p$ reduction $overline(chi)_(cyc,p) := chi_(cyc,p) mod p : GK -> Fp^times$) satisfying the Weil-pairing determinant identity $det(rho_(i,p)(s)) = chi_(cyc,p)(s)$ for all $s in GK$.
+ The mod-$p$ reduction $overline(rho)_(i,p) = rho_(i,p) mod p : GK -> GL2(Fp)$ realizes the Galois action on $E_(i)[p](Qbar)$ in an $Fp$-basis, and its restriction to $G_L$ for any finite extension $L \/ K$ identifies $E_(i)[p](Qbar)$ with the $p$-torsion of the base-changed $1$-dimensional abelian variety $(E_i)_L \/ L$.
+ #emph[(Characteristic-zero finite-kernel criterion)] For any finite extension $L \/ K$, any $i, j in I$, and any #box[$L$-morphism] of elliptic curves (i.e., an $L$-homomorphism of group schemes) $f : (E_i)_L -> (E_j)_L$, if $ker(f)(Qbar) inter E_(i)[p](Qbar) = {0}$ for some prime $p$, then $ker(f)(Qbar)$ is finite. (In characteristic zero, a homomorphism between elliptic curves either is zero --- in which case $E_(i)[p] subset.eq ker(f)$ --- or has finite kernel.)

Importantly, #emph[none] of the surjectivity, continuity-of-determinant, or finite-Galois factorization conclusions are assumed in this setup: finite-Galois factorization of pairs $(overline(rho)_(i,p), overline(rho)_(j,p))$, continuity of $chi_(cyc,p)$ (when $I != emptyset$), single-curve $SL2$/$GL2$ surjectivity, and surjectivity of $overline(chi)_(cyc,p)$ at unramified primes $p > B(d)$ (when $I != emptyset$) are all #emph[proved] below.

== Statements of the Main Theorems

For every integer $d >= 1$, define the explicit $k$-independent and curve-independent threshold
$ B(d) := max(5, 2^(2^(2^(360 d^2 + 13))), bound(1, 2d)), $ <eq:threshold>
where $bound(1, 2d)$ is the bound of Hypothesis (UB) at dimension $g = 1$ and degree $2d$. Let
$ cal(P)_(> B(d)) := { p "prime" : p > B(d) }, #h(2em) G_(Kab) := overline([GK, GK]) <= GK, $
where the closure is taken in the Krull topology on $GK$.

#main-thm(1, title: [Uniform Pairwise & Projective $SL2 times SL2$ Independence])[
  Assume Hypotheses (SU) and (UB). Let $d >= 1$, let $K$ be a number field with $[K : bb(Q)] <= d$, and let ${E_i}_(i in I)$ be a family of non-CM, pairwise non-$Kbar$-isogenous elliptic curves over $K$ as in Section 1.2.
  Then for every pair of distinct indices $i != j$ in $I$ and every prime $p > B(d)$, the joint mod-$p$ representation
  $ (overline(rho)_(i,p), overline(rho)_(j,p)) : ker(overline(chi)_(cyc,p)) -> SL2(Fp) times SL2(Fp) $
  is surjective.
]

#main-thm(2, title: [Uniform Large-Prime Adelic $SL2$ Surjectivity for Arbitrary Products])[
  Assume Hypotheses (SU) and (UB), let $d >= 1$, let $K$ be a number field with $[K : bb(Q)] <= d$, and let ${E_i}_(i in I)$ be a nonempty (finite or infinite) family of non-CM, pairwise non-$Kbar$-isogenous elliptic curves over $K$ as in Section 1.2. Then:
  #v(0.25em)
  #grid(
    columns: (auto, 1fr),
    column-gutter: 0.65em,
    row-gutter: 0.55em,
    [*(A)*], [#strong[Mod-$p$ joint surjectivity over $K(zeta_p)$.] For every finite subset $F subset.eq I$ and every prime $p > B(d)$, the joint representation $ker(overline(chi)_(cyc,p)) -> product_(i in F) SL2(Fp)$ is surjective.],
    [*(A')*], [#strong[Mod-$p$ joint surjectivity on $[GK, GK]$.] For every finite subset $F subset.eq I$ and every prime $p > B(d)$, the restriction $[GK, GK] -> product_(i in F) SL2(Fp)$ is surjective.],
    [*(B)*], [#strong[Determinant-fibered $GL2$ surjectivity over $K$.] For every finite subset $F subset.eq I$ and every prime $p > B(d)$ with $p divides.not discr(K)$, the joint representation $GK -> product_(i in F) GL2(Fp)$ surjects onto the entire determinant-fibered product
      $ {(g_i)_(i in F) in product_(i in F) GL2(Fp) : det(g_i) = det(g_j) "for all" i, j in F}. $],
    [*(C)*], [#strong[Multi-prime prime-power surjectivity over $Kab$.] For every finite subset $F subset.eq I$, every finite subset $Q subset.eq cal(P)_(> B(d))$, and every integer $r >= 1$, the simultaneous mod-$p^r$ representation
      $ G_(Kab) -> product_(i in F) product_(p in Q) SL2(bb(Z) \/ p^r bb(Z)) $
      is surjective.],
    [*(D)*], [#strong[Global infinite-product large-prime adelic surjectivity.] The simultaneous continuous adelic Galois representation
      $ rho_ad : G_(Kab) -> product_(i in I) product_(p in cal(P)_(> B(d))) SL2(Zp) $
      is surjective onto the entire (possibly infinite) large-prime adelic product.],
  )
]

== Structure of the Proof

The proof is organized into five self-contained layers mirroring the modular architecture of our Lean 4 formalization:

#figure(
  kind: image,
  supplement: [Figure],
  block(
    width: 100%,
    inset: 8pt,
    stroke: 0.5pt + luma(160),
    radius: 2pt,
    fill: luma(252),
  )[
    #set text(size: 8.6pt)
    #set par(first-line-indent: 0em, justify: false)
    #grid(
      columns: (1fr, auto, 1fr, auto, 1fr),
      gutter: 6pt,
      align: center + horizon,
      box(stroke: 0.5pt + rgb("#23395d"), inset: 6pt, width: 100%, fill: white)[
        *Section 2* (`SL2Theory`) \
        $PSL2(Fp)$ simple ($p >= 5$) \
        $Ad : GL2(Fp) arrow.r.twohead Aut(PSL2(Fp))$ \
        Sign-centralizer lemma
      ],
      [$==>$],
      box(stroke: 0.5pt + rgb("#23395d"), inset: 6pt, width: 100%, fill: white)[
        *Section 3* (`FreyMazur`) \
        Quadratic-twist descent \
        Hyp. (SU) at $d$, Hyp. (UB) at $2d$ \
        $==>$ *Theorem 1*
      ],
      [$==>$],
      box(stroke: 0.5pt + rgb("#23395d"), inset: 6pt, width: 100%, fill: white)[
        *Section 4* (`GoursatRibet`) \
        Goursat + Ribet + Central lift \
        $==>$ *Theorems 2(A), 2(A'), 2(B)*
      ],
    )
    #v(3pt)
    #align(center)[
      #text(size: 8.2pt, fill: rgb("#23395d"))[
        $arrow.b.double$ #h(0.4em) #emph[via Theorem 2(A') & Corollary 4.4] #h(0.4em) $arrow.b.double$
      ]
    ]
    #v(3pt)
    #grid(
      columns: (1fr, auto, 1fr),
      gutter: 8pt,
      align: center + horizon,
      box(stroke: 0.5pt + rgb("#23395d"), inset: 6pt, width: 100%, fill: white)[
        *Section 5* (`SerreLifting` & `GoursatRibet`) \
        Serre's lifting lemma ($p >= 5$) + Perfect/solvable Goursat splitting \
        $==>$ Multi-prime lifting $==>$ *Theorem 2(C)*
      ],
      [$==>$],
      box(stroke: 0.5pt + rgb("#23395d"), inset: 6pt, width: 100%, fill: white)[
        *Section 6* (`GoursatRibet` & `MainTheorem`) \
        Krull compactness of $G_(Kab)$ + Tychonoff product topology \
        $==>$ *Theorem 2(D)* (infinite product)
      ],
    )
  ],
  caption: [Dependency architecture of the proofs of Theorems 1 and 2, with corresponding Lean 4 modules.],
)

Section 2 establishes the elementary structure and automorphism theory of $SL2(Fp)$ and $PSL2(Fp)$ for $p >= 5$. Section 3 proves the quadratic-twist projective descent theorem and deduces Theorem 1. Section 4 proves Goursat's lemma, Ribet's lemma, and central commutator lifting, yielding Theorems 2(A), 2(A'), and 2(B). Section 5 proves Serre's lifting lemma and its multi-prime extension via perfect-versus-solvable Goursat splitting, establishing Theorem 2(C). Section 6 executes the profinite Tychonoff compactness lifting to prove Theorem 2(D), and Section 7 summarizes the Lean 4 formal verification.

// ============================================================================
// SECTION 2: STRUCTURE AND AUTOMORPHISMS OF SL2(Fp) AND PSL2(Fp)
// ============================================================================

= Structure and Automorphisms of $SL2(Fp)$ and $PSL2(Fp)$

Throughout this section, let $p >= 5$ be a prime. For any commutative ring $R$, define the elementary matrices in $SL2(R)$:
$ u_+(x) = mat(1, x; 0, 1), #h(1.2em) u_-(x) = mat(1, 0; x, 1), #h(1.2em) d(a) = mat(a, 0; 0, a^(-1)), #h(1.2em) w = mat(0, 1; -1, 0), $
where $x in R$ and $a in R^times$. Direct matrix multiplication yields the identities
$ w = u_+(1) u_-(-1) u_+(1), #h(1.2em) w^2 = -I, #h(1.2em) w u_+(x) w^(-1) = u_-(-x), #h(1.2em) w u_-(x) w^(-1) = u_+(-x), $
$ d(a) u_+(x) d(a)^(-1) = u_+(a^2 x), #h(1.2em) d(a) u_-(x) d(a)^(-1) = u_-(a^(-2) x), $
and $d(a) = u_+(a) u_-(-a^(-1)) u_+(a) w^(-1)$. Let $Z = {plus.minus I} ⊴ SL2(Fp)$ and set $PSL2(Fp) = SL2(Fp) \/ Z$, with canonical quotient map $pi : SL2(Fp) -> PSL2(Fp)$. For any $M in GL2(Fp)$, conjugation $g |-> M g M^(-1)$ preserves $SL2(Fp)$ and $Z$, inducing an automorphism $Ad(M) in Aut(PSL2(Fp))$.

#thm-env("Lemma", title: [Generation and perfection of $SL2(Fp)$])[
  For every prime $p >= 5$, the group $SL2(Fp)$ is generated by ${u_+(1), u_-(1)}$ and is perfect: $[SL2(Fp), SL2(Fp)] = SL2(Fp)$.
]
#proof[
  Let $S = chevron.l u_+(1), u_-(1) chevron.r <= SL2(Fp)$. Since $u_+(x) = u_+(1)^x$ and $u_-(x) = u_-(1)^x$ for $x in Fp$, $S$ contains all $u_+(x)$ and $u_-(x)$, hence also $w$ and all $d(a)$. Let $g = mat(a, b; c, d_0) in SL2(Fp)$. If $c != 0$, then
  $ g = u_+((a - 1) c^(-1)) u_-(c) u_+((d_0 - 1) c^(-1)) in S, $
  using $a d_0 - b c = 1$. If $c = 0$, then $a != 0$, $d_0 = a^(-1)$, and $g = d(a) u_+(a^(-1) b) in S$. Thus $S = SL2(Fp)$.

  For perfection, since $p >= 5$ we have $2, 3 in Fp^times$. Letting $a = 2 in Fp^times$, direct computation gives
  $ [d(2), u_+(3^(-1))] = d(2) u_+(3^(-1)) d(2)^(-1) u_+(-3^(-1)) = u_+(4 dot.c 3^(-1) - 3^(-1)) = u_+(1), $
  $ [d(2)^(-1), u_-(3^(-1))] = u_-(4 dot.c 3^(-1) - 3^(-1)) = u_-(1). $
  Since both generators lie in $[SL2(Fp), SL2(Fp)]$, we conclude $[SL2(Fp), SL2(Fp)] = SL2(Fp)$.
]

#thm-env("Proposition", title: [Normal subgroup dichotomy and simplicity of $PSL2(Fp)$])[
  Let $p >= 5$ be prime. Every normal subgroup $N ⊴ SL2(Fp)$ satisfies either $N <= {plus.minus I}$ or $N = SL2(Fp)$. Consequently, $PSL2(Fp)$ is a non-abelian simple group of order $p(p^2 - 1) \/ 2$.
]
#proof[
  Note first that if $N ⊴ SL2(Fp)$ contains $u_+(x)$ for some $x != 0$, then $u_+(1) = u_+(x)^(x^(-1)) in N$ and $u_-(1) = w u_+(1)^(-1) w^(-1) in N$, so $N = SL2(Fp)$ by Lemma 2.1; by conjugating with $w$, the same holds if $u_-(x) in N$ for some $x != 0$.

  Suppose now $N ⊴ SL2(Fp)$ contains an element $g = mat(a, b; c, d_0) in.not {plus.minus I}$.
  #emph[Case 1: $c = 0$.] Then $d_0 = a^(-1)$. If $a^2 != 1$, then
  $ [g, u_+(1)] = g u_+(1) g^(-1) u_+(-1) = u_+(a^2 - 1) in N $
  with $a^2 - 1 != 0$, forcing $N = SL2(Fp)$. If $a^2 = 1$, then $a = d_0 = plus.minus 1$ and $b != 0$ (since $g != plus.minus I$), so $g = plus.minus u_+(a b)$. Then
  $ [d(2), g] = d(2) g d(2)^(-1) g^(-1) = u_+(3 a b) in N, $
  where the $plus.minus$ signs cancel and $3 a b != 0$ since $p >= 5$. Hence $N = SL2(Fp)$.

  #emph[Case 2: $c != 0$.] Set $t = a + d_0 = tr(g)$ and conjugate $g$ by $u_+(-a c^(-1))$ to obtain
  $ g_1 = u_+(-a c^(-1)) g u_+(a c^(-1)) = mat(0, -c^(-1); c, t) in N. $
  Conjugating $g_1$ by $d(2)$ yields $g_2 = d(2) g_1 d(2)^(-1) = mat(0, -4 c^(-1); 4^(-1) c, t) in N$, and multiplying gives
  $ h := g_1 g_2^(-1) = mat(0, -c^(-1); c, t) mat(t, 4 c^(-1); -4^(-1) c, 0) = mat(4^(-1), 0; 3 dot.c 4^(-1) c t, 4) in N. $
  Thus $w h w^(-1) in N$ is upper triangular with diagonal entries $(4, 4^(-1))$.
  If $p > 5$, then $4^2 = 16 equiv.not 1 (mod p)$, so $w h w^(-1) in.not {plus.minus I}$ falls into Case 1 and yields $N = SL2(Fp)$.
  If $p = 5$, then $4 equiv -1 (mod 5)$, so $h = mat(-1, 0; 2 c t, -1)$. If $t != 0$, then $2 c t != 0$ in $bb(F)_5$, so $w h w^(-1) in.not {plus.minus I}$ again falls into Case 1.
  If $t = 0$ and $p = 5$, then $g_1 = mat(0, -c^(-1); c, 0) in N$ satisfies $g_1^(-1) = -g_1$. Setting $g_3 = u_+(1) g_1 u_+(-1) = mat(c, -c - c^(-1); c, -c) in N$, we obtain
  $ h' := g_3 g_1^(-1) = mat(c, -c - c^(-1); c, -c) mat(0, c^(-1); -c, 0) = mat(c^2 + 1, 1; c^2, 1) in N. $
  Because $c in bb(F)_5^times$, we have $c^2 in {1, 4}$, so $h'$ has lower-left entry $c^2 != 0$ and trace $c^2 + 2 in {3, 1} != 0$. Applying the $t != 0$ argument to $h'$ gives $N = SL2(Fp)$.

  This proves the dichotomy. By the correspondence theorem, every normal subgroup of $PSL2(Fp) = SL2(Fp) \/ {plus.minus I}$ is trivial or the whole group. Moreover, $pi(u_+(1))$ and $pi(u_-(1))$ do not commute since $u_+(1) u_-(1) = mat(2, 1; 1, 1) != plus.minus mat(1, 1; 1, 2) = u_-(1) u_+(1)$ (for $p >= 5$, $2 != plus.minus 1$ in $Fp$), so $PSL2(Fp)$ is non-abelian and simple.
  Finally, counting rows of determinant $1$ over $Fp$ gives $|SL2(Fp)| = (p^2 - 1) p$, and since $-I != I$ for $p >= 5$, $|Z| = 2$ and $|PSL2(Fp)| = p(p^2 - 1) \/ 2$.
]

#thm-env("Lemma", title: [Non-isomorphism of $PSL2(Fp)$ across distinct primes])[
  If $p, q >= 5$ are distinct primes, then $PSL2(Fp) tilde.equiv.not PSL2(Fq)$.
]
#proof[
  The function $f(n) = n(n^2 - 1)$ is strictly increasing on $n >= 1$: for $n < m$, $n(n^2 - 1) < m(m^2 - 1)$. Since $p(p^2 - 1)$ and $q(q^2 - 1)$ are both even, $|PSL2(Fp)| = p(p^2 - 1) \/ 2 != q(q^2 - 1) \/ 2 = |PSL2(Fq)|$.
]

#thm-env("Lemma", title: [Sign-centralizer lemma])[
  Let $p >= 5$ be prime and let $C in GL2(Fp)$ satisfy $C g C^(-1) in {g, -g}$ for every $g in SL2(Fp)$. Then $C = c I_2$ for some $c in Fp^times$.
]
#proof[
  For any $g in SL2(Fp)$ with $tr(g) = 2$, the case $C g C^(-1) = -g$ is impossible because taking traces would give $2 = tr(g) = tr(C g C^(-1)) = -tr(g) = -2$, contradicting $4 != 0$ in $Fp$ ($p >= 5$).
  Hence $C$ commutes with both $u_+(1)$ and $u_-(1)$ (both having trace $2$). Writing $C = mat(c_(11), c_(12); c_(21), c_(22))$, the identity $C u_+(1) = u_+(1) C$ forces $c_(21) = 0$ and $c_(11) = c_(22)$, while $C u_-(1) = u_-(1) C$ forces $c_(12) = 0$. Since $det(C) = c_(11)^2 != 0$, $C = c_(11) I_2$ with $c_(11) in Fp^times$.
]

We now give a completely elementary proof of the automorphism classification of $PSL2(Fp)$ for $p >= 5$; this is the key algebraic engine behind our quadratic-twist descent in Section 3.

#thm-env("Proposition", title: [Automorphisms of $PSL2(Fp)$])[
  Let $p >= 5$ be prime. Every group automorphism $alpha in Aut(PSL2(Fp))$ is induced by conjugation by an element $M in GL2(Fp)$, i.e., there exists $M in GL2(Fp)$ such that $alpha(pi(g)) = pi(M g M^(-1))$ for all $g in SL2(Fp)$.
]
#proof[
  We proceed in four steps.

  #emph[Step 1: Unipotent characterization of order-$p$ elements.]
  We claim that any $g in SL2(Fp)$ with $g^p = I$ has $tr(g) = 2$.
  Indeed, in $M_2(Fp)$ we have $(g - I)^p = g^p + (-I)^p + sum_(k=1)^(p-1) binom(p, k) g^k (-I)^(p-k) = g^p - I = 0$, because $p$ is odd and $p | binom(p, k)$ for $1 <= k < p$.
  By Cayley--Hamilton for $g in SL2(Fp)$, $g^2 - tr(g) g + I = 0$, hence
  $ (g - I)^2 = (tr(g) - 2) g. $
  Write $p = 2m + 1$. Raising to the $(m+1)$-th power yields
  $ (tr(g) - 2)^(m+1) g^(m+1) = ((g - I)^2)^(m+1) = (g - I)^(p+1) = (g - I)^p (g - I) = 0. $
  Multiplying by $g^(-(m+1))$ forces $(tr(g) - 2)^(m+1) I = 0$, hence $tr(g) = 2$.

  #emph[Step 2: Lifting $alpha(pi(u_+(1)))$ and $alpha(pi(u_-(1)))$.]
  Since $pi(u_+(1))$ and $pi(u_-(1))$ are nontrivial elements of order $p$ in $PSL2(Fp)$, their images under $alpha$ also have order $p$. If $x in PSL2(Fp) without {1}$ satisfies $x^p = 1$, choose any lift $g_0 in SL2(Fp)$ of $x$; then $g_0^p in {I, -I}$. If $g_0^p = I$ we set $g = g_0$; if $g_0^p = -I$ we set $g = -g_0$, which still projects to $x$ and satisfies $(-g_0)^p = -g_0^p = I$ because $p$ is odd.
  Applying this to $alpha(pi(u_+(1)))$ and $alpha(pi(u_-(1)))$ yields nontrivial elements $g_1, g_2 in SL2(Fp)$ with $g_1^p = g_2^p = I$ (hence $tr(g_1) = tr(g_2) = 2$ by Step 1) lifting $alpha(pi(u_+(1)))$ and $alpha(pi(u_-(1)))$. Because $pi(u_+(1))$ and $pi(u_-(1))$ do not commute in $PSL2(Fp)$ and $alpha$ is injective, $g_1 g_2 != g_2 g_1$.

  #emph[Step 3: Simultaneous conjugation of non-commuting unipotents.]
  We show that there exist $h in SL2(Fp)$ and $a, b in Fp^times$ with $h^(-1) g_1 h = u_+(a)$ and $h^(-1) g_2 h = u_-(b)$.
  First, conjugate $g_1 = mat(x_1, y_1; z_1, w_1)$ to $u_+(a)$: from $tr(g_1) = 2$ and $det(g_1) = 1$ we have $(x_1 - 1)^2 = -y_1 z_1$.
  If $z_1 = 0$, then $x_1 = w_1 = 1$ and $y_1 != 0$ (as $g_1 != I$), so $P = I$ and $a = y_1$ work.
  If $z_1 != 0$, then $P = mat(x_1 - 1, -z_1^(-1); z_1, 0) in SL2(Fp)$ satisfies $P^(-1) g_1 P = u_+(-z_1^(-1))$, verified directly using $(x_1 - 1)^2 = -y_1 z_1$ and $w_1 = 2 - x_1$.

  Now set $g'_2 = P^(-1) g_2 P = mat(x_2, y_2; z_2, w_2)$. Then $tr(g'_2) = 2$ and $g'_2$ does not commute with $u_+(a)$, which forces $z_2 != 0$ (otherwise $g'_2 = u_+(y_2)$ would commute with $u_+(a)$).
  Put $t = (1 - x_2) z_2^(-1)$ and $h = P u_+(-t) in SL2(Fp)$. Then $h^(-1) g_1 h = u_+(t) u_+(a) u_+(-t) = u_+(a)$, while direct calculation using $w_2 = 2 - x_2$ and $(x_2 - 1)^2 = -y_2 z_2$ gives
  $ h^(-1) g_2 h = u_+(t) g'_2 u_+(-t) = mat(1, 0; z_2, 1) = u_-(z_2). $
  Setting $b = z_2 in Fp^times$ completes Step 3.

  #emph[Step 4: Normalization via $GL2(Fp)$ and rigidity on the Weyl element.]
  Let $D = mat(a^(-1), 0; 0, 1) in GL2(Fp)$ and set $M = h D^(-1) in GL2(Fp)$, so $M^(-1) = D h^(-1)$. Then
  $ M^(-1) g_1 M = D u_+(a) D^(-1) = u_+(1), #h(2em) M^(-1) g_2 M = D u_-(b) D^(-1) = u_-(a b). $
  Define $beta := Ad(M^(-1)) compose alpha in Aut(PSL2(Fp))$ and put $c := a b in Fp^times$. Then $beta(pi(u_+(1))) = pi(u_+(1))$ and $beta(pi(u_-(1))) = pi(u_-(c))$.
  Applying $beta$ to the Weyl element $w = u_+(1) u_-(1)^(-1) u_+(1)$ yields $beta(pi(w)) = pi(X)$, where
  $ X := u_+(1) u_-(-c) u_+(1) = mat(1 - c, 2 - c; -c, 1 - c) in SL2(Fp). $
  Because $pi(w)^2 = pi(-I) = 1$, we have $pi(X^2) = beta(pi(w))^2 = 1$, i.e., $X^2 in {I, -I}$.
  Note that $tr(X) = 2(1 - c)$ and $X_(21) = -c != 0$. By Cayley--Hamilton, $X^2 - tr(X) X + I = 0$:
  - If $X^2 = I$, then $tr(X) X = 2 I$. Comparing the $(2,1)$-entries gives $tr(X)(-c) = 0$, hence $tr(X) = 0$; comparing the $(1,1)$-entries then gives $0 = 2$, contradicting $p >= 5$.
  - Therefore $X^2 = -I$, so $tr(X) X = 0$. The $(2,1)$-entry gives $tr(X)(-c) = 0$, hence $2(1 - c) = tr(X) = 0$, forcing $c = 1$ since $2 != 0$ in $Fp$.

  Thus $beta$ fixes both $pi(u_+(1))$ and $pi(u_-(1))$. By Lemma 2.1, these generate $PSL2(Fp)$, so $beta = id$. Hence $alpha = Ad(M)$. (Together with Lemma 2.4, which identifies $ker(Ad) = Fp^times I_2$, this shows $PGL2(Fp) tilde.equiv Aut(PSL2(Fp))$.)
]

// ============================================================================
// SECTION 3: QUADRATIC-TWIST PROJECTIVE DESCENT AND PROOF OF THEOREM 1
// ============================================================================

= Quadratic-Twist Projective Descent and Proof of Theorem 1

We begin by deriving the two local ingredients needed for Theorem 1 from Hypotheses (SU) and (UB), and then execute the quadratic-twist descent.

#thm-env("Lemma", title: [Single-factor surjectivity and finite-Galois factorization])[
  Let $K$ be a number field with $[K : bb(Q)] <= d$ and let ${E_i}_(i in I)$ be a family of elliptic curves as in Section 1.2.
  + For every $i, j in I$ and every prime $p$, there exists a finite Galois extension $F \/ K$ inside $Qbar$ such that $Gal(Qbar \/ F) <= ker(overline(rho)_(i,p)) inter ker(overline(rho)_(j,p))$.
  + Assume Hypothesis (SU). For every $i in I$, every prime $p > B(d)$, and every $g in GL2(Fp)$ satisfying $det(g) = 1$ or $p divides.not discr(K)$, there exists $s in GK$ with $overline(rho)_(i,p)(s) = g$. In particular, $overline(rho)_(i,p)$ maps $ker(overline(chi)_(cyc,p))$ surjectively onto $SL2(Fp)$.
]
#proof[
  (1) By definition of the #box[$p$-adic] topology on $Zp$, an entry $x in Zp$ maps to $0 in Fp$ if and only if $p | x$, i.e., $|x|_p < 1$. Therefore
  $ ker(overline(rho)_(i,p)) = inter.big_(a, b in {1, 2}) { s in GK : |rho_(i,p)(s)_(a b) - delta_(a b)|_p < 1 } $
  is a finite intersection of preimages of open balls under continuous matrix-entry maps, hence an open subgroup of $GK$ in the Krull topology. Thus $ker(overline(rho)_(i,p)) inter ker(overline(rho)_(j,p))$ is an open neighborhood of $1$ in $GK$. By definition of the Krull topology, it contains $Gal(Qbar \/ F)$ for some finite Galois extension $F \/ K$.

  (2) Since $n := [K : bb(Q)] <= d$ and $p > B(d) >= 2^(2^(2^(360 d^2 + 13))) >= 2^(2^(2^(360 n^2 + 13)))$, Hypothesis (SU) produces an $Fp$-basis $e_1 : Fp^2 tilde.equiv E_(i)[p](Qbar)$ realizing every $g' in GL2(Fp)$ with $det(g') = 1$ or $p divides.not discr(K)$. Comparing $e_1$ with the basis $e_0$ attached to $overline(rho)_(i,p)$ gives a change-of-basis matrix $C in GL2(Fp)$ with $e_1(v) = e_0(C v)$ for all $v in Fp^2$. Setting $g' = C^(-1) g C$, we have $det(g') = det(g)$, so Hypothesis (SU) yields $s in GK$ acting as $g'$ in the basis $e_1$; hence $overline(rho)_(i,p)(s) = C g' C^(-1) = g$. When $g in SL2(Fp)$, we have $overline(chi)_(cyc,p)(s) = det(overline(rho)_(i,p)(s)) = det(g) = 1$, so $s in ker(overline(chi)_(cyc,p))$.
]

#thm-env("Lemma", title: [Helper finite-kernel lift from Hypothesis (UB)])[
  Assume Hypothesis (UB). Let $g, d >= 0$, let $L$ be a number field with $[L : bb(Q)] <= d$, let $A, B \/ L$ be abelian varieties of dimension at most $g$, and let $p > bound(g, d)$ be a prime. Suppose $phi : A[p](Qbar) -> B[p](Qbar)$ is an injective $G_L$-equivariant homomorphism, and suppose $A, B$ satisfy the characteristic-zero finite-kernel criterion of Section 1.2 (item 4). Then there exists an #box[$L$-morphism] of abelian varieties $f : A -> B$ with finite kernel.
]
#proof[
  By Hypothesis (UB)(1), there exist $1 <= N <= bound(g, d)$ and an #box[$L$-morphism] of abelian varieties $f : A -> B$ such that $f(P) = [N] phi(P)$ for all $P in A[p](Qbar)$. Since $p > bound(g, d) >= N >= 1$ and $p$ is prime, $gcd(N, p) = 1$. If $P in A[p](Qbar)$ satisfies $f(P) = 0$, then $[N] phi(P) = 0$ and $[p] phi(P) = phi([p] P) = 0$, so $ord(phi(P)) | gcd(N, p) = 1$; hence $phi(P) = 0$ and thus $P = 0$ by injectivity of $phi$. Therefore $ker(f)(Qbar) inter A[p](Qbar) = {0}$, and the finite-kernel criterion implies that $ker(f)(Qbar)$ is finite.
]

Before stating the quadratic-twist descent proposition, we recall two short group-theoretic lemmas whose full self-contained proofs appear in Section 4 (Lemmas 4.1 and 4.3, which depend only on Section 2 and not on Section 3):
- #emph[(Goursat's lemma for simple groups, Lemma 4.1(2))]: any subgroup $J <= Q_1 times Q_2$ of a product of two simple groups projecting surjectively onto both factors is either $Q_1 times Q_2$ or the graph of an isomorphism $alpha : Q_1 tilde.equiv Q_2$.
- #emph[(Central commutator lifting, Lemma 4.3)]: if $S_1, S_2$ are perfect groups with central subgroups $Z_i <= Z(S_i)$, then any subgroup $Delta <= S_1 times S_2$ surjecting onto $(S_1 \/ Z_1) times (S_2 \/ Z_2)$ equals $S_1 times S_2$.

#thm-env("Proposition", title: [Quadratic-twist projective descent])[
  Let $d >= 1$, let $K$ be a number field with $[K : bb(Q)] <= d$, and let $p >= 5$ be a prime. Suppose $rho_1, rho_2 : GK -> GL2(Fp)$ and $chi_cyc : GK -> Fp^times$ are homomorphisms satisfying:
  + $det(rho_1(s)) = det(rho_2(s)) = chi_(cyc)(s)$ for all $s in GK$;
  + there exists a finite Galois extension $F \/ K$ with $Gal(Qbar \/ F) <= ker(rho_1) inter ker(rho_2)$;
  + both $rho_1$ and $rho_2$ map $H := ker(chi_cyc)$ surjectively onto $SL2(Fp)$.
  If the joint map $(rho_1, rho_2) : H -> SL2(Fp) times SL2(Fp)$ is #emph[not] surjective, then there exist a quadratic (or trivial) field extension $L \/ K$ inside $Qbar$ with $[L : bb(Q)] <= 2d$ and a matrix $M in GL2(Fp)$ such that
  $ rho_2(s) = M rho_1(s) M^(-1) #h(1.5em) "for all" s in G_L = Gal(Qbar \/ L). $
]
#proof[
  Let $Delta := im((rho_1, rho_2)|_H) <= SL2(Fp) times SL2(Fp)$, so $Delta != SL2(Fp) times SL2(Fp)$ by hypothesis, and let $J := (pi times pi)(Delta) <= PSL2(Fp) times PSL2(Fp)$. Both projections $J -> PSL2(Fp)$ are surjective because $rho_1(H) = rho_2(H) = SL2(Fp)$.
  If $J = PSL2(Fp) times PSL2(Fp)$, then since $SL2(Fp)$ is perfect (Lemma 2.1) and $Z = {plus.minus I}$ is central, central commutator lifting (Lemma 4.3) would force $Delta = SL2(Fp) times SL2(Fp)$, contradiction. Hence $J != PSL2(Fp) times PSL2(Fp)$.

  Since $PSL2(Fp)$ is simple (Proposition 2.2), Goursat's lemma for simple groups (Lemma 4.1(2)) implies that $J = graph(alpha)$ for some automorphism $alpha in Aut(PSL2(Fp))$.
  By Proposition 2.5, there exists $M in GL2(Fp)$ such that $alpha(pi(g)) = pi(M g M^(-1))$ for all $g in SL2(Fp)$. Unpacking $pi(rho_2(h)) = alpha(pi(rho_1(h)))$ gives
  $ rho_2(h) = plus.minus M rho_1(h) M^(-1) #h(1.5em) "for all" h in H. $ <eq:pm-on-H>

  We now extend @eq:pm-on-H from $H = ker(chi_cyc)$ to all of $GK$ using the normality of $H ⊴ GK$. Fix any $s in GK$ and put $A_s := M rho_1(s) M^(-1) in GL2(Fp)$ and $C_s := A_s^(-1) rho_2(s) in GL2(Fp)$.
  For any $g in SL2(Fp)$, surjectivity of $rho_1|_H$ provides $h in H$ with $rho_1(h) = M^(-1) g M$, i.e., $M rho_1(h) M^(-1) = g$. Since $H ⊴ GK$, we also have $s h s^(-1) in H$. Applying @eq:pm-on-H to both $h$ and $s h s^(-1)$ gives
  $ rho_2(h) = epsilon_1 g #h(1.5em) "and" #h(1.5em) rho_2(s) rho_2(h) rho_2(s)^(-1) = rho_2(s h s^(-1)) = epsilon_2 A_s g A_s^(-1) $
  for signs $epsilon_1, epsilon_2 in {plus.minus 1}$. Substituting $rho_2(h) = epsilon_1 g$ and conjugating by $A_s^(-1)$ yields
  $ C_s g C_s^(-1) = A_s^(-1) (rho_2(s) g rho_2(s)^(-1)) A_s = epsilon_1 epsilon_2 g in {g, -g}. $
  As $g in SL2(Fp)$ was arbitrary, Lemma 2.4 forces $C_s = chi(s) I_2$ for a scalar $chi(s) in Fp^times$, which is unique because $A_s$ is invertible. Thus
  $ rho_2(s) = chi(s) dot.c M rho_1(s) M^(-1) #h(1.5em) "for all" s in GK. $ <eq:twist-GK>

  Taking determinants in @eq:twist-GK and using assumption (1), we obtain
  $ chi_(cyc)(s) = det(rho_2(s)) = chi(s)^2 det(M rho_1(s) M^(-1)) = chi(s)^2 chi_(cyc)(s), $
  so $chi(s)^2 = 1$, i.e., $chi(s) in {1, -1} subset.eq Fp^times$. By uniqueness of the scalar in @eq:twist-GK, $chi : GK -> {plus.minus 1}$ is a group homomorphism, and assumption (2) implies $chi(s) = 1$ for all $s in Gal(Qbar \/ F)$.

  Hence $chi$ descends to a homomorphism $chi_F : Gal(F \/ K) -> {plus.minus 1}$. Since $|im(chi_F)| <= 2$, the subgroup $ker(chi_F) <= Gal(F \/ K)$ has index at most $2$. Let $L := F^(ker(chi_F))$ be its fixed field in $F subset.eq Qbar$. By finite Galois theory, $[L : K] = [Gal(F \/ K) : ker(chi_F)] <= 2$, so $[L : bb(Q)] = [K : bb(Q)] dot.c [L : K] <= 2d$.
  Finally, for any $s in G_L = Gal(Qbar \/ L)$, its restriction $s|_F in Gal(F \/ K)$ fixes $L$ and hence lies in $ker(chi_F)$; therefore $chi(s) = chi_(F)(s|_F) = 1$, and @eq:twist-GK becomes $rho_2(s) = M rho_1(s) M^(-1)$.
]

#proof(title: "Proof of Theorem 1")[
  Suppose for contradiction that for some $i != j$ in $I$ and some prime $p > B(d)$, the joint map $(overline(rho)_(i,p), overline(rho)_(j,p)) : ker(overline(chi)_(cyc,p)) -> SL2(Fp) times SL2(Fp)$ fails to be surjective.
  By @eq:threshold, $p > B(d) >= 5$. Lemma 3.1 provides both a finite Galois extension $F \/ K$ trivializing $overline(rho)_(i,p)$ and $overline(rho)_(j,p)$, and individual surjectivity of $overline(rho)_(i,p)$ and $overline(rho)_(j,p)$ from $ker(overline(chi)_(cyc,p))$ onto $SL2(Fp)$.

  Applying Proposition 3.3 yields a number field $L \/ K$ with $[L : bb(Q)] <= 2d$ and a matrix $M in GL2(Fp)$ such that $overline(rho)_(j,p)(s) = M overline(rho)_(i,p)(s) M^(-1)$ for all $s in G_L$.
  Via the $G_L$-equivariant basis identifications $E_(i)[p](Qbar) tilde.equiv Fp^2$ and $E_(j)[p](Qbar) tilde.equiv Fp^2$, multiplication by $M$ induces an injective $G_L$-equivariant homomorphism
  $ phi : (E_i)_(L)[p](Qbar) arrow.r.hook (E_j)_(L)[p](Qbar) $
  because for every $s in G_L$ and $v in Fp^2$, $M(overline(rho)_(i,p)(s) v) = (M overline(rho)_(i,p)(s) M^(-1))(M v) = overline(rho)_(j,p)(s)(M v)$.
  Since $dim((E_i)_L) = dim((E_j)_L) = 1$, $[L : bb(Q)] <= 2d$, and $p > B(d) >= bound(1, 2d)$, Lemma 3.2 yields an $L$-morphism $f : (E_i)_L -> (E_j)_L$ with finite kernel. This contradicts the pairwise non-$Kbar$-isogeny assumption on $E_i$ and $E_j$.
]

// ============================================================================
// SECTION 4: GOURSAT-RIBET MACHINERY AND THEOREMS 2A, 2A', 2B
// ============================================================================

= Goursat--Ribet Machinery and Proofs of Theorems 2(A), 2(A'), and 2(B)

We now establish the finite-product group-theoretic machinery needed to pass from pairwise surjectivity (Theorem 1) to arbitrary finite products and multi-prime products.

#thm-env("Lemma", title: [Goursat's lemma and specialization to simple groups])[
  Let $G_1, G_2$ be groups and let $J <= G_1 times G_2$ be a subgroup projecting surjectively onto both $G_1$ and $G_2$. Set $N_1 := {x in G_1 : (x, 1) in J}$ and $N_2 := {y in G_2 : (1, y) in J}$.
  + Then $N_1 ⊴ G_1$, $N_2 ⊴ G_2$, and there is a canonical isomorphism $G_1 \/ N_1 tilde.equiv G_2 \/ N_2$ sending $x N_1 |-> y N_2$ whenever $(x, y) in J$.
  + If in addition $G_1, G_2$ are simple groups, then either $J = G_1 times G_2$ or there exists a group isomorphism $alpha : G_1 tilde.equiv G_2$ such that $J = {(x, alpha(x)) : x in G_1}$. In particular, if $G_1 tilde.equiv.not G_2$, then necessarily $J = G_1 times G_2$.
]
#proof[
  (1) For any $x in N_1$ and $g in G_1$, surjectivity of $J -> G_1$ gives $(g, h) in J$, whence $(g x g^(-1), 1) = (g, h)(x, 1)(g, h)^(-1) in J$; thus $N_1 ⊴ G_1$, and symmetrically $N_2 ⊴ G_2$.
  For $(x, y), (x', y') in J$, we have
  $ x^(-1) x' in N_1 <==> (x^(-1) x', 1) in J <==> (1, y^(-1) y') in J <==> y^(-1) y' in N_2, $
  where the middle equivalence multiplies by $(x^(-1) x', y^(-1) y')^(-1) in J$.
  Hence the rule $psi(x N_1) := y N_2$ (for any $(x, y) in J$) is a well-defined injective map $G_1 \/ N_1 -> G_2 \/ N_2$; it is a homomorphism because $J$ is a subgroup, and surjective because $J -> G_2$ is surjective.

  (2) Assume now that $G_1, G_2$ are simple. By simplicity of $G_2$, either $N_2 = G_2$ or $N_2 = {1}$.
  - If $N_2 = G_2$, then for any $(x, y) in G_1 times G_2$, pick $(x, y_0) in J$ by surjectivity onto $G_1$; since $(1, y_0^(-1) y) in {1} times N_2 subset.eq J$, we obtain $(x, y) = (x, y_0)(1, y_0^(-1) y) in J$, so $J = G_1 times G_2$.
  - If $N_2 = {1}$, then $G_1 \/ N_1 tilde.equiv G_2$ is nontrivial (as simple groups are nontrivial), so $N_1 != G_1$, forcing $N_1 = {1}$ by simplicity of $G_1$. Hence for each $x in G_1$ there is a unique $y = alpha(x) in G_2$ with $(x, y) in J$, defining an isomorphism $alpha : G_1 tilde.equiv G_2$ with $J = graph(alpha)$.
  This establishes the dichotomy, and the final assertion follows immediately.
]

#thm-env("Proposition", title: [Ribet's lemma for finite products of non-abelian simple groups; cf. #cit("Rib76"), Lemma 5.2.2])[
  Let $Q_1, dots, Q_n$ be non-abelian simple groups ($n >= 0$), and let $H <= product_(i=1)^n Q_i$ be a subgroup such that:
  + every single-coordinate projection $H -> Q_i$ is surjective ($1 <= i <= n$), and
  + every pairwise projection $H -> Q_i times Q_j$ is surjective ($1 <= i < j <= n$).
  Then $H = product_(i=1)^n Q_i$.
]
#proof[
  We induct on $n$. The cases $n = 0, 1$ are immediate. Assume $n >= 1$ and the claim holds for $n$; let $H <= product_(i=1)^(n+1) Q_i$ satisfy (1) and (2).
  Put $A = product_(i=1)^n Q_i$ and $B = Q_(n+1)$, and view $H <= A times B$. By the induction hypothesis applied to the projection of $H$ onto $A$, the projections $H -> A$ and $H -> B$ are both surjective.

  Let $N_2 := {b in B : (1, b) in H} ⊴ B$. Since $B$ is simple, either $N_2 = B$ or $N_2 = {1}$.
  If $N_2 = B$, then as in Lemma 4.1(2), for any $(a, b) in A times B$ we pick $(a, b_0) in H$ and multiply by $(1, b_0^(-1) b) in H$ to get $(a, b) in H$, so $H = A times B$.

  Suppose for contradiction that $N_2 = {1}$. Then for each $a in A$ there exists a unique $phi(a) in B$ with $(a, phi(a)) in H$, defining a surjective homomorphism $phi : A -> B$.
  For each $1 <= i <= n$, let $iota_i : Q_i -> A$ be the $i$-th coordinate inclusion and put $K_i := im(phi compose iota_i) <= B$. Since $iota_(i)(Q_i) ⊴ A$ and $phi$ is surjective, $K_i ⊴ B$, so simplicity of $B$ forces $K_i = {1}$ or $K_i = B$.
  Since $B$ is nontrivial and $A$ is generated by $union.big_(i=1)^n iota_(i)(Q_i)$, there must exist at least one index $i_0 in {1, dots, n}$ with $K_(i_0) = B$.
  Now take any $j != i_0$ in ${1, dots, n}$. Elements of $iota_(i_0)(Q_(i_0))$ and $iota_(j)(Q_j)$ commute in $A$, so elements of $K_(i_0) = B$ and $K_j$ commute in $B$. If $K_j = B$, then $B$ would be abelian, contradicting the non-abelian hypothesis; hence $K_j = {1}$ for every $j != i_0$.

  Consequently, $phi(a_1, dots, a_n)$ depends solely on $a_(i_0)$; in particular, $a_(i_0) = 1 ==> phi(a) = 1$.
  Choose any $b_0 in B without {1}$. By pairwise surjectivity of $H -> Q_(i_0) times Q_(n+1)$, there exists $g = (a, b) in H$ with $a_(i_0) = 1$ and $b = b_0$. Then $b_0 = b = phi(a) = 1$, a contradiction. Thus $N_2 = B$ and $H = product_(i=1)^(n+1) Q_i$.
]

#thm-env("Lemma", title: [Commutator lifting for perfect central extensions])[
  Let $S_1, dots, S_n$ be perfect groups ($n >= 0$), and for each $i$ let $Z_i <= Z(S_i)$ be a central subgroup with quotient $pi_i : S_i -> S_i \/ Z_i$. If $H <= product_(i=1)^n S_i$ maps surjectively onto $product_(i=1)^n (S_i \/ Z_i)$, then $H = product_(i=1)^n S_i$.
]
#proof[
  Let $a, b in product_(i=1)^n S_i$ be arbitrary. By surjectivity onto the quotient product, there exist $h_1, h_2 in H$ and $z_1, z_2 in product_(i=1)^n Z_i$ such that $a = h_1 z_1$ and $b = h_2 z_2$. Because $z_1, z_2$ are central, all central factors cancel in the commutator:
  $ [a, b] = [h_1 z_1, h_2 z_2] = [h_1, h_2] in H. $
  In particular, for every $i$ and every pair $x, y in S_i$, the coordinate embedding $iota_(i)([x, y]) = [iota_(i)(x), iota_(i)(y)]$ lies in $H$. Since each $S_i = [S_i, S_i]$ is generated by commutators, $iota_(i)(S_i) <= H$ for all $i$, and therefore $H = product_(i=1)^n S_i$.
]

#thm-env("Corollary", title: [Ribet's lemma for products of $SL2(bb(F)_(p_lambda))$])[
  Let $Lambda$ be a finite index set, let $(p_lambda)_(lambda in Lambda)$ be a family of primes with $p_lambda >= 5$ (not necessarily distinct), and let $H <= product_(lambda in Lambda) SL2(bb(F)_(p_lambda))$. Suppose:
  + for every $lambda in Lambda$, the projection $H -> SL2(bb(F)_(p_lambda))$ is surjective;
  + for every $lambda != mu$ with $p_lambda = p_mu$, the pairwise projection $H -> SL2(bb(F)_(p_lambda)) times SL2(bb(F)_(p_mu))$ is surjective.
  Then $H = product_(lambda in Lambda) SL2(bb(F)_(p_lambda))$.
]
#proof[
  Let $overline(H) <= product_(lambda in Lambda) PSL2(bb(F)_(p_lambda))$ be the image of $H$ under the coordinatewise projection $pi_lambda$. Each $PSL2(bb(F)_(p_lambda))$ is non-abelian simple (Proposition 2.2), and single-coordinate projections of $overline(H)$ are surjective by (1).
  For distinct $lambda != mu$: if $p_lambda = p_mu$, pairwise surjectivity of $overline(H)$ onto $PSL2(bb(F)_(p_lambda)) times PSL2(bb(F)_(p_mu))$ follows from (2); if $p_lambda != p_mu$, then $PSL2(bb(F)_(p_lambda)) tilde.equiv.not PSL2(bb(F)_(p_mu))$ by Lemma 2.3, so pairwise surjectivity holds automatically by Lemma 4.1(2).
  Hence Proposition 4.2 gives $overline(H) = product_(lambda in Lambda) PSL2(bb(F)_(p_lambda))$. Since each $SL2(bb(F)_(p_lambda))$ is perfect (Lemma 2.1) with central kernel ${plus.minus I}$, Lemma 4.3 concludes $H = product_(lambda in Lambda) SL2(bb(F)_(p_lambda))$.
]

We can now prove Parts (A), (A'), and (B) of Theorem 2 immediately.

#proof(title: "Proof of Theorem 2(A), 2(A'), and 2(B)")[
  Let $F subset.eq I$ be finite and let $p > B(d)$ be prime (so $p >= 5$).

  #emph[Part (A).] Let $Phi : ker(overline(chi)_(cyc,p)) -> product_(i in F) SL2(Fp)$ be the joint mod-$p$ representation $s |-> (overline(rho)_(i,p)(s))_(i in F)$, and set $H = im(Phi)$. For every $i in F$, the projection $H -> SL2(Fp)$ is surjective by Lemma 3.1(2). For every $i != j$ in $F$, the pairwise projection $H -> SL2(Fp) times SL2(Fp)$ is surjective by Theorem 1. Applying Corollary 4.4 (with constant prime function $p_i = p$) yields $H = product_(i in F) SL2(Fp)$.

  #emph[Part (A').] By Lemma 2.1, each factor $SL2(Fp)$ is perfect, and hence the finite direct product $P := product_(i in F) SL2(Fp)$ is also perfect: $P = [P, P]$. Given any commutator $[a, b] in P$, Part (A) furnishes $s_1, s_2 in ker(overline(chi)_(cyc,p))$ with $Phi(s_1) = a$ and $Phi(s_2) = b$. Then $[s_1, s_2] in [ker(overline(chi)_(cyc,p)), ker(overline(chi)_(cyc,p))] <= [GK, GK]$ satisfies $Phi([s_1, s_2]) = [a, b]$. Since $P$ is generated by commutators and $Phi$ is a homomorphism, $Phi([GK, GK]) = P$.

  #emph[Part (B).] Suppose $p divides.not discr(K)$ and let $(g_i)_(i in F) in product_(i in F) GL2(Fp)$ satisfy $det(g_i) = det(g_j)$ for all $i, j in F$. If $F = emptyset$, $s = 1$ works trivially. Otherwise pick any $i_0 in F$.
  Since $p divides.not discr(K)$, Lemma 3.1(2) yields $s_0 in GK$ such that $overline(rho)_(i_0, p)(s_0) = g_(i_0)$ (note that we do not assume surjectivity of $overline(chi)_(cyc,p)$ separately; it is deduced directly from Hypothesis (SU)).
  For every $i in F$, put $h_i := g_i dot.c overline(rho)_(i,p)(s_0)^(-1) in GL2(Fp)$. By the common Weil-pairing determinant identity,
  $ det(h_i) = det(g_i) dot.c overline(chi)_(cyc,p)(s_0)^(-1) = det(g_(i_0)) dot.c det(overline(rho)_(i_0, p)(s_0))^(-1) = 1, $
  so $h_i in SL2(Fp)$ for all $i in F$. By Part (A), there exists $t in ker(overline(chi)_(cyc,p))$ such that $overline(rho)_(i,p)(t) = h_i$ for all $i in F$. Setting $s := t s_0 in GK$, we obtain
  $ overline(rho)_(i,p)(s) = overline(rho)_(i,p)(t) overline(rho)_(i,p)(s_0) = h_i overline(rho)_(i,p)(s_0) = g_i $
  for every $i in F$, completing the proof of Parts (A), (A'), and (B).
]

// ============================================================================
// SECTION 5: SERRE'S LIFTING LEMMA AND MULTI-PRIME LIFTING (THEOREM 2C)
// ============================================================================

= Serre's Lifting Lemma and Multi-Prime Lifting (Theorem 2(C))

For any prime $p$ and integers $1 <= m <= n$, denote by
$ red_(m, n) : SL2(bb(Z) \/ p^n bb(Z)) -> SL2(bb(Z) \/ p^m bb(Z)) $
the entrywise reduction homomorphism, and write $red_(1, r) : SL2(bb(Z) \/ p^r bb(Z)) -> SL2(Fp)$.
For each $r >= 1$, define three elements in the step congruence kernel $K_r := ker(red_(r, r+1)) <= SL2(bb(Z) \/ p^(r+1) bb(Z))$:
$ k_+(r) = mat(1, p^r; 0, 1), #h(1.4em) k_-(r) = mat(1, 0; p^r, 1), #h(1.4em) k_(d)(r) = mat(1 + p^r, 0; 0, 1 - p^r). $
Note that $det(k_(d)(r)) = 1 - p^(2r) equiv 1 (mod p^(r+1))$ because $2r >= r + 1$ for all $r >= 1$.

#thm-env("Lemma", title: [Structure and solvability of congruence kernels])[
  Let $p$ be a prime and $r >= 1$.
  + Every element of $K_r = ker(red_(r, r+1))$ has the form $I + p^r A$ with $A in M_2(bb(Z) \/ p^(r+1) bb(Z))$ satisfying $p^r tr(A) = 0$. The group $K_r$ is abelian and generated by ${k_+(r), k_-(r), k_(d)(r)}$.
  + The principal congruence kernel $ker(red_(1, r)) <= SL2(bb(Z) \/ p^r bb(Z))$ is solvable.
]
#proof[
  (1) Any $g in K_r$ satisfies $g equiv I (mod p^r)$, so $g = I + p^r A$ in $M_2(bb(Z) \/ p^(r+1) bb(Z))$. Since $p^(2r) = 0$ in $bb(Z) \/ p^(r+1) bb(Z)$, multiplication in $K_r$ is additive:
  $ (I + p^r A)(I + p^r B) = I + p^r (A + B), $
  showing immediately that $K_r$ is abelian. Expanding $1 = det(I + p^r A) = 1 + p^r (a_(11) + a_(22))$ gives $p^r a_(22) = -p^r a_(11)$. Since $p^r a_(i j)$ in $bb(Z) \/ p^(r+1) bb(Z)$ depends only on $a_(i j) mod p$, we may replace $a_(11), a_(12), a_(21)$ by their canonical representatives in ${0, dots, p - 1}$ and obtain
  $ I + p^r A = k_+(r)^(a_(12)) dot.c k_-(r)^(a_(21)) dot.c k_(d)(r)^(a_(11)) in chevron.l k_+(r), k_-(r), k_(d)(r) chevron.r. $

  (2) We induct on $r >= 1$. For $r = 1$, $ker(red_(1, 1)) = {I}$ is trivial, hence solvable. For $r >= 1$, the restriction of $red_(r, r+1)$ to $ker(red_(1, r+1))$ has kernel $K_r$ (abelian, hence solvable by (1)) and image contained in $ker(red_(1, r))$ (solvable by the induction hypothesis). Since an extension of a solvable group by a solvable group is solvable, $ker(red_(1, r+1))$ is solvable.
]

#thm-env("Proposition", title: [Serre's lifting lemma for $p >= 5$; cf. #cit("Ser68"), IV-23, Lemma 3])[
  Let $p >= 5$ be a prime and $r >= 1$. If $H <= SL2(bb(Z) \/ p^r bb(Z))$ satisfies $red_(1, r)(H) = SL2(Fp)$, then $H = SL2(bb(Z) \/ p^r bb(Z))$.
]
#proof[
  We induct on $r >= 1$. For $r = 1$, $red_(1, 1)$ is the identity, so $H = SL2(Fp)$.
  Now assume the result for $r >= 1$ and let $H <= SL2(bb(Z) \/ p^(r+1) bb(Z))$ satisfy $red_(1, r+1)(H) = SL2(Fp)$.
  Since $red_(1, r) compose red_(r, r+1) = red_(1, r+1)$, the induction hypothesis applied to $red_(r, r+1)(H)$ yields
  $ red_(r, r+1)(H) = SL2(bb(Z) \/ p^r bb(Z)). $ <eq:ih-surj>
  By @eq:ih-surj, to show $H = SL2(bb(Z) \/ p^(r+1) bb(Z))$ it suffices to prove $K_r <= H$, i.e., that the three generators $k_+(r), k_-(r), k_(d)(r)$ of Lemma 5.1(1) lie in $H$. We distinguish $r = 1$ and $r >= 2$.

  #emph[Case $r = 1$ (lifting from $Fp$ to $bb(Z) \/ p^2 bb(Z)$).]
  Let $U = u_+(1) = I + E_(12) in SL2(bb(Z) \/ p^2 bb(Z))$. By @eq:ih-surj, choose $g_u in H$ with $red_(1, 2)(g_u) = u_+(1)$, and write $g_u = U + p B$ in $M_2(bb(Z) \/ p^2 bb(Z))$.
  Since $p^2 = 0$ in $bb(Z) \/ p^2 bb(Z)$, expanding the $p$-th power gives
  $ g_u^p = (U + p B)^p = U^p + p sum_(j=0)^(p-1) U^j B U^(p - 1 - j). $
  Because $E_(12)^2 = 0$, we have $U^j = I + j E_(12)$ for every $j >= 0$, so $U^p = I + p E_(12) = k_+(1)$ and
  $ sum_(j=0)^(p-1) U^j B U^(p - 1 - j) = p B + (sum_(j=0)^(p-1) j) E_(12) B + (sum_(j=0)^(p-1) (p - 1 - j)) B E_(12) + (sum_(j=0)^(p-1) j(p - 1 - j)) E_(12) B E_(12). $
  Crucially, $p$ divides every scalar coefficient on the right-hand side:
  - $sum_(j=0)^(p-1) j = sum_(j=0)^(p-1) (p - 1 - j) = p(p - 1) \/ 2$ is divisible by $p$ since $p$ is odd;
  - $sum_(j=0)^(p-1) j(p - 1 - j) = binom(p, 3) = p(p - 1)(p - 2) \/ 6$ is divisible by $p$ because $p >= 5$ implies $gcd(6, p) = 1$ while $6 | p(p - 1)(p - 2)$.
  #emph[(Note that this last divisibility fails at $p = 3$, which is why Serre's lifting lemma requires $p >= 5$.)]
  Multiplying by $p$ kills the entire sum modulo $p^2$, leaving $k_+(1) = U^p = g_u^p in H$.

  Next, observe that if $h, M in SL2(bb(Z) \/ p^2 bb(Z))$ satisfy $red_(1, 2)(h) = red_(1, 2)(M)$, then $h = M + p C_1$ and $h^(-1) = M^(-1) + p C_2$, whence
  $ h k_+(1) h^(-1) = h (I + p E_(12)) h^(-1) = I + p h E_(12) h^(-1) = I + p M E_(12) M^(-1) = M k_+(1) M^(-1) $
  in $SL2(bb(Z) \/ p^2 bb(Z))$ because all $p^2$-terms vanish.
  Using @eq:ih-surj, pick lifts $h_w, h_v in H$ of $w$ and $u_-(1)$ respectively. Then:
  $ h_w k_+(1) h_w^(-1) = w k_+(1) w^(-1) = k_-(1)^(-1) in H, $
  so $k_-(1) in H$; and direct matrix multiplication modulo $p^2$ gives
  $ h_v k_+(1) h_v^(-1) = u_-(1) k_+(1) u_-(-1) = mat(1 - p, p; -p, 1 + p) = k_+(1) k_-(1)^(-1) k_(d)(1)^(-1) in H. $
  Since $k_+(1), k_-(1) in H$, we deduce $k_(d)(1) in H$. Hence $K_1 <= H$.

  #emph[Case $r >= 2$ (lifting from $bb(Z) \/ p^r bb(Z)$ to $bb(Z) \/ p^(r+1) bb(Z)$).]
  First we show that for any $X in M_2(bb(Z) \/ p^(r+1) bb(Z))$,
  $ (I + p^(r-1) X)^p = I + p^r X #h(1.5em) "in" M_2(bb(Z) \/ p^(r+1) bb(Z)). $ <eq:p-power-lift>
  By the binomial theorem, $(I + p^(r-1) X)^p = I + p^r X + sum_(k=2)^p binom(p, k) p^((r-1)k) X^k$. For $2 <= k < p$, we have $p | binom(p, k)$, so the scalar factor is divisible by $p^((r-1)k + 1)$, and since $r >= 2$,
  $ (r - 1)k + 1 >= 2(r - 1) + 1 = 2r - 1 >= r + 1. $
  For $k = p >= 5$, the scalar factor is $p^((r-1)p)$ with $(r - 1)p >= 5(r - 1) >= r + 1$ (since $r >= 2$). Thus every term with $k >= 2$ vanishes modulo $p^(r+1)$, proving @eq:p-power-lift.

  Now let $A in {E_(12), E_(21), diag(1, -1)}$, so $I + p^(r-1) A$ is one of the three generators $k_+(r-1), k_-(r-1), k_(d)(r-1) in SL2(bb(Z) \/ p^r bb(Z))$.
  By @eq:ih-surj, there exists $g in H$ with $red_(r, r+1)(g) = I + p^(r-1) A$, which means $g = I + p^(r-1)(A + p B)$ in $M_2(bb(Z) \/ p^(r+1) bb(Z))$ for some matrix $B$.
  Applying @eq:p-power-lift with $X = A + p B$ gives
  $ g^p = I + p^r (A + p B) = I + p^r A in H $
  since $p^(r+1) = 0$. Taking $A = E_(12), E_(21), diag(1, -1)$ yields $k_+(r), k_-(r), k_(d)(r) in H$, hence $K_r <= H$. This completes the induction.
]

#thm-env("Corollary", title: [Perfection of $SL2(bb(Z) \/ p^r bb(Z))$])[
  For every prime $p >= 5$ and every $r >= 1$, the group $SL2(bb(Z) \/ p^r bb(Z))$ is perfect.
]
#proof[
  Since $red_(1, r)$ is surjective (by lifting the generators $u_+(1), u_-(1)$ from $Fp$ to $bb(Z) \/ p^r bb(Z)$), the image of $[SL2(bb(Z) \/ p^r bb(Z)), SL2(bb(Z) \/ p^r bb(Z))]$ under $red_(1, r)$ equals $[SL2(Fp), SL2(Fp)] = SL2(Fp)$ by Lemma 2.1. Applying Proposition 5.2 yields $[SL2(bb(Z) \/ p^r bb(Z)), SL2(bb(Z) \/ p^r bb(Z))] = SL2(bb(Z) \/ p^r bb(Z))$.
]

We now lift simultaneous mod-$p$ surjectivity across arbitrarily many coordinates and primes to arbitrary prime powers, using a Goursat splitting between perfect groups and solvable congruence kernels.

#thm-env("Proposition", title: [Multi-prime prime-power lifting])[
  Let $Lambda$ be a finite index set, let $(p_lambda)_(lambda in Lambda)$ be primes with $p_lambda >= 5$ (not necessarily distinct), and let $(r_lambda)_(lambda in Lambda)$ be positive integers.
  If $H <= product_(lambda in Lambda) SL2(bb(Z) \/ p_lambda^(r_lambda) bb(Z))$ projects surjectively onto $product_(lambda in Lambda) SL2(bb(F)_(p_lambda))$, then
  $ H = product_(lambda in Lambda) SL2(bb(Z) \/ p_lambda^(r_lambda) bb(Z)). $
]
#proof[
  It suffices to show that for every fixed index $mu in Lambda$, the coordinate subgroup $iota_(mu)(SL2(bb(Z) \/ p_mu^(r_mu) bb(Z)))$ is contained in $H$.
  Put
  $ A := SL2(bb(Z) \/ p_mu^(r_mu) bb(Z)), #h(2em) B := product_(lambda != mu) ker(red_(1, r_lambda) : SL2(bb(Z) \/ p_lambda^(r_lambda) bb(Z)) -> SL2(bb(F)_(p_lambda))), $
  and let $L := H inter (A times B) <= A times B$ (under the obvious regrouping of coordinates).

  First, let $L_A <= A$ be the projection of $L$ onto $A$. For any $y in SL2(bb(F)_(p_mu))$, the mod-$p$ surjectivity hypothesis on $H$ produces $g in H$ whose $mu$-th coordinate reduces to $y$ modulo $p_mu$ and whose $lambda$-th coordinate reduces to $I$ modulo $p_lambda$ for every $lambda != mu$. By definition of $B$, this element $g$ lies in $L$, so $red_(1, r_mu)(L_A) = SL2(bb(F)_(p_mu))$. By Serre's lifting lemma (Proposition 5.2), $L_A = A$; i.e., $L$ projects surjectively onto $A$.

  Second, let $B' <= B$ be the projection of $L$ onto $B$, so $L <= A times B'$ projects surjectively onto both $A$ and $B'$. By Lemma 5.1(2), $B$ is a finite product of solvable groups, hence solvable, and therefore its subgroup $B'$ is solvable.
  Let $N_1 = {a in A : (a, 1) in L} ⊴ A$ and $N_2 = {b in B' : (1, b) in L} ⊴ B'$. By Goursat's lemma (Lemma 4.1(1)),
  $ A \/ N_1 tilde.equiv B' \/ N_2. $
  On the one hand, $A$ is perfect (Corollary 5.3), so its quotient $A \/ N_1$ is perfect. On the other hand, $B'$ is solvable, so its quotient $B' \/ N_2$ is solvable. A group that is simultaneously perfect and solvable must be trivial (its derived series is constant yet reaches ${1}$). Thus $A \/ N_1 = {1}$, so $N_1 = A$. This means $A times {1} <= L <= H$, i.e., $iota_(mu)(A) <= H$. Since $mu in Lambda$ was arbitrary, $H = product_(lambda in Lambda) SL2(bb(Z) \/ p_lambda^(r_lambda) bb(Z))$.
]

#proof(title: "Proof of Theorem 2(C)")[
  First we verify that $G_(Kab) = overline([GK, GK]) <= ker(chi_(cyc,p))$ for every prime $p$.
  Since $I$ is nonempty, pick any $i_0 in I$. (Note that if $I = emptyset$, the target product is a one-point group and Theorem 2 holds vacuously; assuming $I != emptyset$ lets us deduce continuity of the shared character $chi_(cyc,p)$ directly from $det compose rho_(i_0, p)$, matching `hI : Nonempty I` in the Lean formalization.) By the Weil-pairing determinant identity,
  $ chi_(cyc,p)(s) = det(rho_(i_0, p)(s)) = rho_(i_0, p)(s)_(11) rho_(i_0, p)(s)_(22) - rho_(i_0, p)(s)_(12) rho_(i_0, p)(s)_(21), $
  which is continuous on $GK$ (because each entry of $rho_(i_0, p)$ is continuous). Hence $ker(chi_(cyc,p)) = chi_(cyc,p)^(-1)({1})$ is a closed subgroup of $GK$. Because $Zp^times$ is abelian, $[GK, GK] <= ker(chi_(cyc,p))$, and taking Krull closures gives $G_(Kab) = overline([GK, GK]) <= ker(chi_(cyc,p))$. Thus for every $i in I$ and every prime $p$, $rho_(i,p)$ restricts to a continuous homomorphism $rho_(i,p)^ab : G_(Kab) -> SL2(Zp)$.

  Now let $F subset.eq I$ and $Q subset.eq cal(P)_(> B(d))$ be finite sets and let $r >= 1$. Put $Lambda := F times Q$, and for $lambda = (i, q) in Lambda$ set $p_lambda := q >= 5$. Consider the homomorphism
  $ Psi : G_(Kab) -> product_(lambda = (i, q) in Lambda) SL2(bb(Z) \/ q^r bb(Z)), #h(1.5em) gamma |-> (rho_(i, q)^(ab)(gamma) mod q^r)_((i, q) in Lambda), $
  and let $overline(H) <= product_(lambda in Lambda) SL2(bb(F)_(p_lambda))$ be the mod-$p_lambda$ reduction of $im(Psi)$.
  We check the two hypotheses of Corollary 4.4 for $overline(H)$:
  - #emph[Single-coordinate surjectivity]: for any $(i, q) in Lambda$, Theorem 2(A') applied to the singleton ${i}$ and prime $q > B(d)$ shows that $[GK, GK] <= G_(Kab)$ already surjects onto $SL2(Fq)$.
  - #emph[Equal-prime pairwise surjectivity]: if $lambda = (i, q) != (j, q') = mu$ satisfy $q = q'$, then necessarily $i != j$. Applying Theorem 2(A') to the pair ${i, j}$ and prime $q > B(d)$ shows that $[GK, GK] <= G_(Kab)$ surjects onto $SL2(Fq) times SL2(Fq)$.

  By Corollary 4.4, $overline(H) = product_(lambda in Lambda) SL2(bb(F)_(p_lambda))$. Finally, Proposition 5.4 lifts this mod-$p$ surjectivity to $im(Psi) = product_((i, q) in F times Q) SL2(bb(Z) \/ q^r bb(Z))$.
]

// ============================================================================
// SECTION 6: PROFINITE COMPACTNESS LIFTING AND PROOF OF THEOREM 2D
// ============================================================================

= Profinite Compactness Lifting and Proof of Theorem 2(D)

To pass from arbitrary finite subsets of curves and primes (Theorem 2(C)) to the full infinite adelic product over $I times cal(P)_(> B(d))$, we use a clean compactness-and-density principle for the Tychonoff product topology. (Note that because a number field $K$ is countable, any pairwise non-$Kbar$-isogenous family of elliptic curves over $K$ satisfies $|I| <= aleph_0$, so $I times cal(P)_(> B(d))$ is countably infinite; the abstract compactness principle Proposition 6.1 below, however, requires no countability assumption on $I$.)

#thm-env("Proposition", title: [Profinite density-to-surjectivity principle])[
  Let $Gamma$ be a compact topological group, let $I$ be an arbitrary (finite or infinite) index set, and let $P$ be any set of primes. Equip each $SL2(Zp) subset.eq M_2(Zp)$ with the subspace topology inherited from the product #box[$p$-adic] topology on $M_2(Zp) tilde.equiv Zp^4$, and equip
  $ X := product_(i in I) product_(p in P) SL2(Zp) $
  with the Tychonoff product topology. Suppose $rho : Gamma -> X$ is a continuous homomorphism such that for every finite $F subset.eq I$, every finite $Q subset.eq P$, and every integer $r >= 1$, the composite projection
  $ Gamma limits(->)^rho X -> product_(i in F) product_(p in Q) SL2(bb(Z) \/ p^r bb(Z)) $
  is surjective. Then $rho : Gamma -> X$ is surjective.
]
#proof[
  Each $Zp$ is a metric space (hence Hausdorff), so $M_2(Zp)$ and its subspace $SL2(Zp)$ are Hausdorff, and therefore the product space $X$ is Hausdorff. Since $Gamma$ is compact and $rho$ is continuous, the image $rho(Gamma)$ is compact in the Hausdorff space $X$, hence closed.

  It therefore suffices to prove that $rho(Gamma)$ is dense in $X$. Let $x = (x_(i,p)) in X$ and let $U subset.eq X$ be an open neighborhood of $x$. By definition of the product topology on $X = product_(i in I) (product_(p in P) SL2(Zp))$, there exist a finite subset $F subset.eq I$, and for each $i in F$ a finite subset $Q_i subset.eq P$ and open neighborhoods $W_(i,p) subset.eq SL2(Zp)$ of $x_(i,p)$ ($p in Q_i$), such that
  $ { y in X : forall i in F, forall p in Q_i, y_(i,p) in W_(i,p) } subset.eq U. $
  For each $i in F$ and $p in Q_i$, since $W_(i,p)$ is open in the subspace topology of $SL2(Zp) subset.eq M_2(Zp)$, there exists a real number $epsilon_(i,p) > 0$ such that any $g in SL2(Zp)$ satisfying $|g_(a b) - (x_(i,p))_(a b)|_p < epsilon_(i,p)$ for all $a, b in {1, 2}$ belongs to $W_(i,p)$.
  Choose an integer $r_(i,p) >= 1$ large enough that $p^(-r_(i,p)) < epsilon_(i,p)$ (for instance, taking $r_(i,p) > 1 \/ epsilon_(i,p)$ gives $p^(r_(i,p)) >= 2^(r_(i,p)) > r_(i,p) > 1 \/ epsilon_(i,p)$).

  Set $Q := union.big_(i in F) Q_i$ (a finite subset of $P$) and
  $ R := max({1} union {r_(i,p) : i in F, p in Q_i}) >= 1. $
  By the finite mod-$p^R$ surjectivity hypothesis applied to $(F, Q, R)$, there exists $gamma in Gamma$ such that for every $i in F$ and every $p in Q$,
  $ rho(gamma)_(i,p) equiv x_(i,p) (mod p^R). $
  Then for every $i in F$, every $p in Q_i subset.eq Q$, and every matrix entry $(a, b)$, we have $p^R | ((rho(gamma)_(i,p))_(a b) - (x_(i,p))_(a b))$ in $Zp$, hence
  $ |(rho(gamma)_(i,p))_(a b) - (x_(i,p))_(a b)|_p <= p^(-R) <= p^(-r_(i,p)) < epsilon_(i,p). $
  Thus $rho(gamma)_(i,p) in W_(i,p)$ for all $i in F$ and $p in Q_i$, which yields $rho(gamma) in U$. Hence $rho(Gamma)$ is both closed and dense in $X$, so $rho(Gamma) = X$.
]

#proof(title: "Proof of Theorem 2(D)")[
  Endow $GK = Gal(Qbar \/ K)$ with the Krull topology; as a profinite group, $GK$ is compact. The subgroup $G_(Kab) = overline([GK, GK])$ is a closed subset of the compact space $GK$, hence compact.
  For every $i in I$ and every $p in cal(P)_(> B(d))$, each matrix entry of $rho_(i,p)^ab : G_(Kab) -> SL2(Zp)$ is the restriction of the continuous entry map $s |-> rho_(i,p)(s)_(a b)$ on $GK$, hence continuous. By the universal property of the product and subspace topologies, the simultaneous adelic homomorphism
  $ rho_ad : G_(Kab) -> product_(i in I) product_(p in cal(P)_(> B(d))) SL2(Zp), #h(1.5em) gamma |-> (rho_(i,p)^(ab)(gamma))_(i, p) $
  is continuous.
  By Theorem 2(C), every finite mod-$p^r$ projection of $rho_ad$ (for finite $F subset.eq I$, finite $Q subset.eq cal(P)_(> B(d))$, and $r >= 1$) is surjective. Applying Proposition 6.1 concludes that $rho_ad$ is surjective onto the entire large-prime adelic product.
]

#thm-env("Remark", title: [Why the threshold $B(d)$ is $k$-independent and curve-independent], body-italic: false)[
  In classical effective multi-curve open image arguments (e.g., #cit("Lom16"), #cit("MW25")), dependence on the individual curves enters through heights, conductors, and the single-curve Serre or isogeny thresholds, while dependence on $k$ can enter through index bounds or through $k$-dimensional product arguments.
  Here, Ribet's lemma (Proposition 4.2 / Corollary 4.4) reduces arbitrary finite products strictly to #emph[pairs] of elliptic curves, and Proposition 3.3 absorbs all quadratic twists at the fixed degree cost $d |-> 2d$ while staying in dimension $g = 1$. Consequently, Hypothesis (UB) is invoked only at $(g, d') = (1, 2d)$, and Hypothesis (SU) only at degree $d$, making $B(d)$ completely independent of both the individual curves and the cardinality $|I|$.
]

// ============================================================================
// SECTION 7: FORMAL VERIFICATION IN LEAN 4
// ============================================================================

= Formal Verification in Lean 4

Every theorem, proposition, lemma, and corollary in Sections 2--6 has been formally verified in Lean 4 (`leanprover/lean4:v4.34.1`, pinned to `constantterm/gln`'s exact Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`) in the open-source repository `AkairoMono/uniform-adelic-open-image` (`v1.0.0`, archived at `doi:10.5281/zenodo.25765020` #cit("Aka26")).

The external hypotheses (SU) and (UB) are copied verbatim from `constantterm/gln` #cit("Gln26") in `UniformOpenImage/GlnStatements.lean` and passed explicitly as theorem parameters rather than declared as Lean `axiom`s. Likewise, the standard algebraic-geometry and Weil-pairing bridge of Section 1.2 is packaged as the explicit structure parameter `EllipticFamilyData` in `UniformOpenImage/MainTheorem.lean`; constructing an instance of `EllipticFamilyData` directly from arbitrary Weierstrass curve models is not formalized in the repository, so the Lean proofs of Theorems 1 and 2 are conditional on this standard bridge in addition to Hypotheses (SU) and (UB). An automated GitHub Actions CI pipeline builds the full library, scans all source files to ensure the absence of `sorry`, `admit`, `axiom`, `native_decide`, and `unsafe`, and runs `UniformOpenImage/AxiomsCheck.lean` to audit 28 top-level theorems via `#print axioms`, verifying that every theorem depends exclusively on Lean's three standard foundations `[propext, Classical.choice, Quot.sound]`. Table 1 lists the corresponding Lean 4 declarations (including supporting lemmas) for every numbered result in Sections 2--6.

#figure(
  {
    set text(size: 8.3pt)
    set par(justify: false, first-line-indent: 0em)
    table(
      columns: (26%, 22%, 52%),
      inset: 4.5pt,
      align: (left, left, left),
      stroke: (x, y) => if y == 0 { (top: 0.9pt, bottom: 0.6pt) } else if y == 15 { (bottom: 0.9pt) } else { (bottom: 0.25pt + luma(210)) },
      table.header(
        [*Paper Result*], [*Lean 4 Module*], [*Verified Declaration*],
      ),
      [Lemma 2.1], [`SL2Theory.lean`], [`closure_uPlus_uMinus_eq_top`, \ `commutator_SL2_eq_top`],
      [Proposition 2.2], [`SL2Theory.lean`], [`normal_subgroup_SL2_dichotomy`, `isSimpleGroup_PSL2`, \ `card_SL2_zmod`, `card_PSL2_zmod`],
      [Lemma 2.3], [`SL2Theory.lean`], [`not_mulEquiv_PSL2_of_ne`],
      [Lemma 2.4], [`SL2Theory.lean`], [`scalar_of_conj_SL2_eq_pm`],
      [Proposition 2.5], [`SL2Theory.lean`], [`aut_PSL2_eq_conj_GL2`],
      [Lemma 3.1], [`MainTheorem.lean`], [`exists_finiteGalois_factor`, `single_SL2_surj_on_ker`, \ `single_surj_of_strongUniformity`],
      [Lemma 3.2], [`FreyMazur.lean`], [`uniform_mod_p_tate_lift` (invoked with `hFinKer` \ via `uniform_higher_dim_frey_mazur`)],
      [Proposition 3.3], [`FreyMazur.lean`], [`quadratic_twist_descent_of_not_pair_surj`],
      [*Theorem 1*], [`MainTheorem.lean`], [`EllipticFamilyData.uniform_pairwise_SL2_surj`],
      [Lemma 4.1, Prop. 4.2], [`GoursatRibet.lean`], [`goursat_simple_pair`, `ribet_simple_pi`],
      [Lemma 4.3, Cor. 4.4], [`GoursatRibet.lean`], [`eq_top_of_perfect_and_central_quotient_surj`, \ `ribet_SL2_pi`],
      [Lemma 5.1, Prop. 5.2, \ Corollary 5.3], [`SerreLifting.lean`], [`ker_reduceSL_eq_closure`, `comm_ker_reduceSL`, \ `isSolvable_ker_reduceSLOne`, `serre_lifting`, \ `commutator_SL2_pow_eq_top`],
      [Proposition 5.4], [`GoursatRibet.lean`], [`multi_prime_serre_lifting`],
      [Proposition 6.1], [`GoursatRibet.lean`], [`adelic_surjective_of_finite_mod_pow_surj`],
      [*Theorem 2 (A--D)*], [`MainTheorem.lean`], [`uniform_joint_SL2_mod_p_ker_surj`, \ `uniform_joint_SL2_mod_p_commutator_surj`, \ `uniform_joint_GL2_fibered_surj`, \ `uniform_multi_prime_pow_surj`, \ `uniform_infinite_adelic_surj`],
    )
  },
  caption: [Correspondence between numbered results in Sections 2--6 and verified Lean 4 declarations in `UniformOpenImage` (`v1.0.0`).],
)

// ============================================================================
// REFERENCES
// ============================================================================

#v(0.8em)
#heading(level: 1, numbering: none)[References]
#v(0.15em)

#set text(size: 9.5pt)
#set par(first-line-indent: 0em, hanging-indent: 3.6em, leading: 0.56em, spacing: 0.55em)

#bib-item("Aka26")[
  AkairoMono, #emph[Uniform Large-Prime Adelic $SL_2$ Surjectivity for Arbitrary Products of Elliptic Curves (Lean 4 Formalization)], version `v1.0.0`, 2026, #link("https://doi.org/10.5281/zenodo.25765020")[`doi:10.5281/zenodo.25765020`], #link("https://github.com/AkairoMono/uniform-adelic-open-image")[`github.com/AkairoMono/uniform-adelic-open-image`].
]

#bib-item("Gln26")[
  `constantterm/gln`, GitHub repository (commit `2e2c0bfdd88e`), modules `AbcConjecture.SerreUniformity` and `AbelianVarieties.UniformBounds`, #link("https://github.com/constantterm/gln")[`github.com/constantterm/gln`].
]

#bib-item("Lom16")[
  D. Lombardo, #emph[An explicit open image theorem for products of elliptic curves], J. Number Theory #strong[168] (2016), 386--412; see also #emph[Bounds for Serre's open image theorem for elliptic curves over number fields], Algebra & Number Theory #strong[9] (2015), no. 10, 2347--2395.
]

#bib-item("MW25")[
  J. Mayle and T. Wang, #emph[An effective open image theorem for products of principally polarized abelian varieties], J. Number Theory #strong[274] (2025), 140--179 (arXiv:2212.11472).
]

#bib-item("Rib75")[
  K. A. Ribet, #emph[On $l$-adic representations attached to modular forms], Invent. Math. #strong[28] (1975), 245--275.
]

#bib-item("Rib76")[
  K. A. Ribet, #emph[Galois action on division points of Abelian varieties with real multiplications], Amer. J. Math. #strong[98] (1976), no. 3, 751--804.
]

#bib-item("Ser68")[
  J.-P. Serre, #emph[Abelian $l$-Adic Representations and Elliptic Curves], W. A. Benjamin, New York--Amsterdam, 1968.
]

#bib-item("Ser72")[
  J.-P. Serre, #emph[Propriétés galoisiennes des points d'ordre fini des courbes elliptiques], Invent. Math. #strong[15] (1972), no. 4, 259--331.
]

#bib-item("Sut26")[
  A. V. Sutherland, #emph[`alpoge-anon-claude`], GitHub repository, #link("https://github.com/AndrewVSutherland/alpoge-anon-claude")[`github.com/AndrewVSutherland/alpoge-anon-claude`].
]
