/-
Main Theorems:
  1. Uniform Higher-Dimensional Frey–Mazur Conjecture (`FreyMazur.uniform_higher_dim_frey_mazur`)
  2. Uniform Higher-Dimensional Irreducibility (`FreyMazur.uniform_higher_dim_irreducibility`)
  3. Uniform Pairwise & Projective Mod-`p` Independence for Elliptic Curves (`uniform_pairwise_SL2_surj`)
  4. Uniform `k`-Independent & Curve-Independent Adelic Open Image Theorem for Arbitrary
     (Finite & Infinite) Products of Non-CM, Pairwise Non-`K̄`-Isogenous Elliptic Curves:
       - Theorem A: Mod-`p` joint surjectivity onto `∏_{i ∈ F} SL₂(𝔽_p)` over `K(ζ_p)` and `K^ab`
       - Theorem B: Full determinant-fibered `GL₂(𝔽_p)` product surjectivity over `K` (`p ∤ discr K`)
       - Theorem C: Multi-prime prime-power surjectivity over `K^ab` onto
                    `∏_{i ∈ F} ∏_{p ∈ Q} SL₂(ℤ / p^r ℤ)`
       - Theorem D: Global Infinite-Product Adelic Surjectivity of `Gal(K̄ / K^ab)` onto
                    `∏_{i ∈ I} ∏_{p > B(d)} SL₂(ℤ_[p])`

All theorems derive directly from `constantterm/gln`'s `SerreUniformityQuestion.StrongUniformity`
and `AbelianUniformBounds.Galois` with zero `sorry`s and zero custom axioms.
-/

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import UniformOpenImage.FreyMazur

set_option autoImplicit false

namespace UniformOpenImage.MainTheorem

open AbelianTheorem AbelianUniformBounds SerreUniformityQuestion SerreUniformityQuestion.GaloisImages
open CategoryTheory NumberField Module Matrix
open UniformOpenImage.SL2Theory UniformOpenImage.SerreLifting UniformOpenImage.GoursatRibet
open UniformOpenImage.FreyMazur
open scoped MatrixGroups Topology commutatorElement CategoryTheory.MonObj Classical

/-! ### 1. Explicit `k`-Independent & Curve-Independent Uniform Threshold `B(d)` -/

/-- Explicit prime threshold depending **only** on the number field degree bound `d`:
completely independent of the number field `K`, the elliptic curves `E_i`, and the number
(or cardinality) of curves in the family! -/
noncomputable def uniformThreshold (d : ℕ) : ℕ :=
  max 5 (max (2 ^ 2 ^ 2 ^ (360 * d ^ 2 + 13)) (AbelianUniformBounds.bound 1 (2 * d)))

lemma five_le_of_uniformThreshold_lt {d p : ℕ} (h : uniformThreshold d < p) : 5 ≤ p := by
  have h1 : 5 ≤ uniformThreshold d := le_max_left _ _
  omega

lemma serre_bound_lt_of_uniformThreshold_lt {d p n : ℕ} (hn : n ≤ d)
    (h : uniformThreshold d < p) : 2 ^ 2 ^ 2 ^ (360 * n ^ 2 + 13) < p := by
  have hmono : ∀ a b : ℕ, a ≤ b → 2 ^ a ≤ 2 ^ b := fun a b hab =>
    Nat.pow_le_pow_right (by norm_num) hab
  have hsq : 360 * n ^ 2 + 13 ≤ 360 * d ^ 2 + 13 := by
    have : n ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hn 2
    omega
  have h1 : 2 ^ 2 ^ 2 ^ (360 * n ^ 2 + 13) ≤ 2 ^ 2 ^ 2 ^ (360 * d ^ 2 + 13) :=
    hmono _ _ (hmono _ _ (hmono _ _ hsq))
  have h2 : 2 ^ 2 ^ 2 ^ (360 * d ^ 2 + 13) ≤ uniformThreshold d :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  exact lt_of_le_of_lt (le_trans h1 h2) h

lemma abelian_bound_lt_of_uniformThreshold_lt {d p : ℕ} (h : uniformThreshold d < p) :
    AbelianUniformBounds.bound 1 (2 * d) < p :=
  lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) h

/-! ### 2. Algebraic Closure & Matrix Homomorphism Utilities -/

/-- The Galois group `Gal(ℚ̄ / K)` for `K : Ground`. -/
abbrev GalK (K : Ground) := Algebraic ≃ₐ[K] Algebraic

/-- The maximal abelian quotient kernel `Gal(ℚ̄ / K^ab) = closure([Gal(ℚ̄ / K), Gal(ℚ̄ / K)])`. -/
noncomputable def galAb (K : Ground) : Subgroup (GalK K) :=
  (commutator (GalK K)).topologicalClosure

instance instAlgebraIsAlgebraicGround (K : Ground) : Algebra.IsAlgebraic K Algebraic :=
  ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).tower_top K⟩

instance instIsAlgClosureGround (K : Ground) : IsAlgClosure K Algebraic :=
  ⟨inferInstance, instAlgebraIsAlgebraicGround K⟩

instance instNormalGround (K : Ground) : Normal K Algebraic :=
  IsAlgClosure.normal K Algebraic

instance instIsGaloisGround (K : Ground) : IsGalois K Algebraic :=
  ⟨⟩

instance instCompactSpaceGalAb (K : Ground) : CompactSpace (galAb K) :=
  isCompact_iff_compactSpace.mp
    ((Subgroup.isClosed_topologicalClosure (commutator (GalK K))).isCompact)

/-- Fixed `K`-algebra isomorphism `AlgebraicClosure K ≃ₐ[K] Algebraic`. -/
noncomputable def algClosureEquiv (K : Ground) : AlgebraicClosure K ≃ₐ[K] Algebraic :=
  IsAlgClosure.equiv K (AlgebraicClosure K) Algebraic

/-- Functorial `GL₂` homomorphism induced by a ring homomorphism `f : R →+* S`. -/
def glMapRingHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    GL (Fin 2) R →* GL (Fin 2) S where
  toFun g :=
    { val := g.1.map f
      inv := g⁻¹.1.map f
      val_inv := by
        rw [← Matrix.map_mul, show g.1 * g⁻¹.1 = 1 from by exact_mod_cast g.mul_inv]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      inv_val := by
        rw [← Matrix.map_mul, show g⁻¹.1 * g.1 = 1 from by exact_mod_cast g.inv_mul]
        ext i j; fin_cases i <;> fin_cases j <;> simp }
  map_one' := by
    apply Units.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' g₁ g₂ := by
    apply Units.ext
    change (g₁.1 * g₂.1).map f = g₁.1.map f * g₂.1.map f
    exact Matrix.map_mul

@[simp] lemma glMapRingHom_apply_coe {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : GL (Fin 2) R) : (glMapRingHom f g).1 = g.1.map f := rfl

lemma toZMod_eq_castHom_comp_toZModPow (p : ℕ) [Fact p.Prime] (r : ℕ) (hr : 1 ≤ r) :
    (ZMod.castHom (by simpa using pow_dvd_pow p hr) (ZMod p)).comp (PadicInt.toZModPow (p := p) r) =
      PadicInt.toZMod := by
  apply ZMod.ringHom_eq_of_ker_eq
  ext x
  rw [RingHom.mem_ker, RingHom.mem_ker, RingHom.comp_apply]
  have hcast : ZMod.castHom (by simpa using pow_dvd_pow p hr) (ZMod p) (PadicInt.toZModPow r x) =
      ZMod.castHom (show p ∣ p ^ 1 by simp) (ZMod p) (PadicInt.toZModPow 1 x) := by
    have h1 := RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow (p := p) 1 r hr) x
    rw [RingHom.comp_apply] at h1
    rw [← h1]
    exact (RingHom.congr_fun
      (ZMod.castHom_comp (show p ∣ p ^ 1 by simp) (pow_dvd_pow p hr))
      (PadicInt.toZModPow r x)).symm
  rw [hcast]
  have hiff : ZMod.castHom (show p ∣ p ^ 1 by simp) (ZMod p) (PadicInt.toZModPow 1 x) = 0 ↔
      PadicInt.toZModPow 1 x = 0 := by
    constructor
    · intro h0
      have h1 : (ZMod.castHom (show p ^ 1 ∣ p by simp) (ZMod (p ^ 1)))
          (ZMod.castHom (show p ∣ p ^ 1 by simp) (ZMod p) (PadicInt.toZModPow 1 x)) = 0 := by
        rw [h0, map_zero]
      simpa [ZMod.castHom_apply] using h1
    · intro h0; rw [h0, map_zero]
  rw [hiff]
  change x ∈ RingHom.ker (PadicInt.toZModPow (p := p) 1) ↔ x ∈ RingHom.ker (PadicInt.toZMod (p := p))
  rw [PadicInt.ker_toZModPow, pow_one, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]

lemma reduceSLOne_padicToZModPowSL (p : ℕ) [Fact p.Prime] (r : ℕ) (hr : 1 ≤ r)
    (g : SL(2, ℤ_[p])) :
    reduceSLOne (p := p) r hr (padicToZModPowSL p r g) =
      Matrix.SpecialLinearGroup.map PadicInt.toZMod g := by
  ext i j
  have h := RingHom.congr_fun (toZMod_eq_castHom_comp_toZModPow p r hr) (g.1 i j)
  simpa [reduceSLOne, padicToZModPowSL, Matrix.SpecialLinearGroup.map_apply_coe] using h

/-- Change of basis between any two `𝔽_p`-bases of the `p`-torsion of an additive group. -/
lemma change_of_basis_ZMod_fin2 {p : ℕ} [Fact p.Prime] {P : Type*} [AddCommGroup P]
    (e₀ e₁ : (Fin 2 → ZMod p) →+ P)
    (he₀_inj : Function.Injective e₀) (he₀_surj : ∀ T, p • T = 0 → T ∈ e₀.range)
    (he₁_inj : Function.Injective e₁) (he₁_surj : ∀ T, p • T = 0 → T ∈ e₁.range) :
    ∃ C : GL (Fin 2) (ZMod p), ∀ v, e₁ v = e₀ (C.1 *ᵥ v) := by
  have hp_smul_zero : ∀ v : Fin 2 → ZMod p, p • v = 0 := by
    intro v; ext i; simp [nsmul_eq_mul]
  have h10 : ∀ v, ∃ w, e₀ w = e₁ v := fun v =>
    he₀_surj (e₁ v) (by rw [← map_nsmul, hp_smul_zero, map_zero])
  have h01 : ∀ v, ∃ w, e₁ w = e₀ v := fun v =>
    he₁_surj (e₀ v) (by rw [← map_nsmul, hp_smul_zero, map_zero])
  choose φ_fn hφ_fn using h10
  choose ψ_fn hψ_fn using h01
  have hφ_add : ∀ u v, φ_fn (u + v) = φ_fn u + φ_fn v := fun u v =>
    he₀_inj (by rw [map_add, hφ_fn, hφ_fn, hφ_fn, map_add])
  have hφ_smul : ∀ (c : ZMod p) v, φ_fn (c • v) = c • φ_fn v := by
    intro c v
    have hnsmul : ∀ (n : ℕ) (w : Fin 2 → ZMod p), φ_fn (n • w) = n • φ_fn w := by
      intro n w
      induction n with
      | zero => simpa using he₀_inj (by rw [hφ_fn, map_zero, map_zero])
      | succ n ih => rw [succ_nsmul, hφ_add, ih, succ_nsmul]
    have hc : c • v = c.val • v := by
      ext i; simp [nsmul_eq_mul]
    have hc' : c • φ_fn v = c.val • φ_fn v := by
      ext i; simp [nsmul_eq_mul]
    rw [hc, hc', hnsmul]
  have hψ_add : ∀ u v, ψ_fn (u + v) = ψ_fn u + ψ_fn v := fun u v =>
    he₁_inj (by rw [map_add, hψ_fn, hψ_fn, hψ_fn, map_add])
  have hψ_smul : ∀ (c : ZMod p) v, ψ_fn (c • v) = c • ψ_fn v := by
    intro c v
    have hnsmul : ∀ (n : ℕ) (w : Fin 2 → ZMod p), ψ_fn (n • w) = n • ψ_fn w := by
      intro n w
      induction n with
      | zero => simpa using he₁_inj (by rw [hψ_fn, map_zero, map_zero])
      | succ n ih => rw [succ_nsmul, hψ_add, ih, succ_nsmul]
    have hc : c • v = c.val • v := by
      ext i; simp [nsmul_eq_mul]
    have hc' : c • ψ_fn v = c.val • ψ_fn v := by
      ext i; simp [nsmul_eq_mul]
    rw [hc, hc', hnsmul]
  let φL : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p) := ⟨⟨φ_fn, hφ_add⟩, hφ_smul⟩
  let ψL : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p) := ⟨⟨ψ_fn, hψ_add⟩, hψ_smul⟩
  have hφψ : ∀ v, φL (ψL v) = v := fun v => he₀_inj (by rw [show φL (ψL v) = φ_fn (ψ_fn v) from rfl, hφ_fn, hψ_fn])
  have hψφ : ∀ v, ψL (φL v) = v := fun v => he₁_inj (by rw [show ψL (φL v) = ψ_fn (φ_fn v) from rfl, hψ_fn, hφ_fn])
  let A : Matrix (Fin 2) (Fin 2) (ZMod p) := LinearMap.toMatrix' φL
  let B : Matrix (Fin 2) (Fin 2) (ZMod p) := LinearMap.toMatrix' ψL
  have hAB : A * B = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : φL.comp ψL = LinearMap.id := LinearMap.ext hφψ
    rw [hcomp, LinearMap.toMatrix'_id]
  have hBA : B * A = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : ψL.comp φL = LinearMap.id := LinearMap.ext hψφ
    rw [hcomp, LinearMap.toMatrix'_id]
  refine ⟨⟨A, B, hAB, hBA⟩, fun v => ?_⟩
  change e₁ v = e₀ (LinearMap.toMatrix' φL *ᵥ v)
  have hmul : LinearMap.toMatrix' φL *ᵥ v = φL v := by
    have hv : v = ∑ j : Fin 2, v j • Pi.single j (1 : ZMod p) := by
      ext i; fin_cases i <;> simp [Fin.sum_univ_two]
    conv_rhs => rw [hv]
    rw [map_sum]
    ext i
    simp only [Matrix.mulVec, dotProduct, LinearMap.toMatrix'_apply, Finset.sum_apply,
      map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hmul]
  exact (hφ_fn v).symm

/-- Perfection of a finite product of perfect groups. -/
lemma commutator_pi_eq_top {J : Type*} [Fintype J] [DecidableEq J]
    (G : J → Type*) [∀ i, Group (G i)] (hPerf : ∀ i, commutator (G i) = ⊤) :
    commutator (∀ i, G i) = ⊤ := by
  apply pi_mem_of_piSingleHom_mem
  intro i x
  have hx : x ∈ commutator (G i) := hPerf i ▸ Subgroup.mem_top x
  rw [commutator, Subgroup.commutator_def] at hx
  refine Subgroup.closure_induction (p := fun y _ => piSingleHom G i y ∈ commutator (∀ j, G j))
    ?_ (by simp) ?_ ?_ hx
  · rintro _ ⟨a, _, b, _, rfl⟩
    have heq : piSingleHom G i ⁅a, b⁆ = ⁅piSingleHom G i a, piSingleHom G i b⁆ := by
      simp [commutatorElement_def]
    rw [heq]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  · intro a b _ _ ha hb; rw [map_mul]; exact Subgroup.mul_mem _ ha hb
  · intro a _ ha; rw [map_inv]; exact Subgroup.inv_mem _ ha

/-! ### 3. Structured Family Data for Elliptic Curves over a Number Field `K` -/

/-- A family `{E_i}_{i ∈ I}` of non-CM, pairwise non-`K̄`-isogenous elliptic curves over a
number field `K : Ground`, equipped with their standard `p`-adic Galois representations
`ρAdic i p : Gal(ℚ̄ / K) →* GL₂(ℤ_p)` (continuous for the Krull topology, with common Weil-pairing
cyclotomic determinant `χCycAdic p`), their `p`-torsion basis identification with the Weierstrass
models `W i`, and their 1-dimensional abelian-variety base changes over finite extensions `L / K`.

Every field represents standard algebraic-geometry / Weil-pairing data for elliptic curves;
**none** of the open-image, Frey–Mazur, or surjectivity conclusions are assumed. -/
structure EllipticFamilyData (K : Ground) [NumberField K] (I : Type*) where
  /-- Weierstrass equations over `K`. -/
  W : I → WeierstrassCurve K
  /-- Non-singularity `Δ(W i) ≠ 0`. -/
  hΔ : ∀ i, (W i).Δ ≠ 0
  /-- Every curve in the family has no complex multiplication. -/
  hNoCM : ∀ i, WithoutComplexMultiplication (W i)
  /-- Continuous `p`-adic Tate module Galois representations `Gal(ℚ̄ / K) →* GL₂(ℤ_p)`. -/
  ρAdic : ∀ (i : I) (p : ℕ) [Fact p.Prime], GalK K →* GL (Fin 2) ℤ_[p]
  /-- Continuity of each matrix entry for the Krull topology on `Gal(ℚ̄ / K)`. -/
  hCont : ∀ (i : I) (p : ℕ) [Fact p.Prime] (a b : Fin 2),
    Continuous (fun s : GalK K => (ρAdic i p s).1 a b)
  /-- Common `p`-adic cyclotomic character `χ_cyc,p : Gal(ℚ̄ / K) →* ℤ_pˣ`. -/
  χCycAdic : ∀ (p : ℕ) [Fact p.Prime], GalK K →* ℤ_[p]ˣ
  /-- Weil pairing determinant identity `det(ρ_{E_i, p}(s)) = χ_{cyc, p}(s)`. -/
  hDet : ∀ (i : I) (p : ℕ) [Fact p.Prime] (s : GalK K),
    (ρAdic i p s).1.det = (χCycAdic p s : ℤ_[p])
  /-- Basis of `(W i)[p]` over `AlgebraicClosure K` realizing `ρAdic i p mod p`. -/
  torsionBasis : ∀ (i : I) (p : ℕ) [Fact p.Prime],
    (Fin 2 → ZMod p) →+ ((W i).baseChange (AlgebraicClosure K)).toAffine.Point
  torsionBasis_inj : ∀ (i : I) (p : ℕ) [Fact p.Prime], Function.Injective (torsionBasis i p)
  torsionBasis_surj : ∀ (i : I) (p : ℕ) [Fact p.Prime] (T : Points (W i)),
    p • T = 0 → T ∈ (torsionBasis i p).range
  torsionBasis_equivar : ∀ (i : I) (p : ℕ) [Fact p.Prime] (s : GalK K) (v : Fin 2 → ZMod p),
    arithmeticAction (W i) ((algClosureEquiv K).trans (s.trans (algClosureEquiv K).symm))
      (torsionBasis i p v) =
      torsionBasis i p ((glMapRingHom PadicInt.toZMod (ρAdic i p s)).1 *ᵥ v)
  /-- 1-dimensional abelian-variety base change `E_i ×_K L` over any finite extension `L / K`. -/
  av : ∀ (i : I) (L : Ground) [NumberField L], K ≤ L → AbelianVariety L
  av_dim : ∀ (i : I) (L : Ground) [NumberField L] (hKL : K ≤ L), (av i L hKL).dimension ≤ 1
  /-- `G_L`-equivariant identification of `(av i L)[p]` with `Fin 2 → ZMod p` via `ρAdic i p mod p`. -/
  avTorsion : ∀ (i : I) (L : Ground) [NumberField L] (hKL : K ≤ L) (p : ℕ) [Fact p.Prime],
    (Fin 2 → ZMod p) → Geo (av i L hKL)
  avTorsion_add : ∀ (i : I) (L : Ground) [NumberField L] (hKL : K ≤ L) (p : ℕ) [Fact p.Prime]
    (u v : Fin 2 → ZMod p),
    avTorsion i L hKL p (u + v) = avTorsion i L hKL p u * avTorsion i L hKL p v
  avTorsion_inj : ∀ (i : I) (L : Ground) [NumberField L] (hKL : K ≤ L) (p : ℕ) [Fact p.Prime],
    Function.Injective (avTorsion i L hKL p)
  avTorsion_surj : ∀ (i : I) (L : Ground) [NumberField L] (hKL : K ≤ L) (p : ℕ) [Fact p.Prime]
    (P : Geo (av i L hKL)), P ^ p = 1 → ∃ u, avTorsion i L hKL p u = P
  avTorsion_equivar : ∀ (i : I) (L : Ground) [NumberField L] (hKL : K ≤ L) (p : ℕ) [Fact p.Prime]
    (s : Algebraic ≃ₐ[L] Algebraic) (u : Fin 2 → ZMod p),
    act s (avTorsion i L hKL p u) =
      avTorsion i L hKL p ((glMapRingHom PadicInt.toZMod (ρAdic i p (restrictGround hKL s))).1 *ᵥ u)
  /-- Characteristic-zero finite-kernel criterion for morphisms between 1-dimensional abelian varieties. -/
  hFinKer : ∀ (i j : I) (L : Ground) [NumberField L] (hKL : K ≤ L) (p : ℕ) [Fact p.Prime]
    (f : (av i L hKL).toGrp ⟶ (av j L hKL).toGrp),
    (∀ P : Geo (av i L hKL), P ^ p = 1 → P ≫ f.hom.hom = 1 → P = 1) →
    (kernel (algebraMap L Algebraic) f).Finite
  /-- **Pairwise non-`K̄`-isogenous hypothesis**: for `i ≠ j` and every finite extension `L / K`,
  there is no `L`-isogeny `E_i → E_j`. -/
  hNonIsog : ∀ {i j : I}, i ≠ j → ∀ (L : Ground) [NumberField L] (hKL : K ≤ L),
    ¬ ∃ f : (av i L hKL).toGrp ⟶ (av j L hKL).toGrp, (kernel (algebraMap L Algebraic) f).Finite

namespace EllipticFamilyData

noncomputable section

variable {K : Ground} [NumberField K] {I : Type*} (E : EllipticFamilyData K I)

/-- Mod-`p` representation `ρ_{E_i, p} mod p : Gal(ℚ̄ / K) →* GL₂(𝔽_p)`. -/
def ρMod (i : I) (p : ℕ) [Fact p.Prime] : GalK K →* GL (Fin 2) (ZMod p) :=
  (glMapRingHom PadicInt.toZMod).comp (E.ρAdic i p)

/-- Mod-`p` cyclotomic character `χ_{cyc, p} mod p : Gal(ℚ̄ / K) →* 𝔽_pˣ`. -/
def χCycMod (p : ℕ) [Fact p.Prime] : GalK K →* (ZMod p)ˣ :=
  (Units.map PadicInt.toZMod.toMonoidHom).comp (E.χCycAdic p)

lemma det_ρMod (i : I) (p : ℕ) [Fact p.Prime] (s : GalK K) :
    (E.ρMod i p s).1.det = (E.χCycMod p s : ZMod p) := by
  change ((E.ρAdic i p s).1.map PadicInt.toZMod).det = PadicInt.toZMod (E.χCycAdic p s : ℤ_[p])
  rw [← E.hDet i p s, Matrix.det_fin_two, Matrix.det_fin_two, map_sub, map_mul, map_mul]
  rfl

/-- Continuity of `ρAdic` implies `ker(ρMod i p)` is an open subgroup in the Krull topology. -/
lemma isOpen_ker_ρMod (i : I) (p : ℕ) [Fact p.Prime] :
    IsOpen ((E.ρMod i p).ker : Set (GalK K)) := by
  have heq : ((E.ρMod i p).ker : Set (GalK K)) =
      ⋂ (a : Fin 2) (b : Fin 2),
        (fun s : GalK K => (E.ρAdic i p s).1 a b) ⁻¹'
          Metric.ball ((1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) a b) 1 := by
    ext s
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter, Set.mem_preimage,
      Metric.mem_ball, dist_eq_norm]
    constructor
    · intro h a b
      have h1 := congrArg (fun M : GL (Fin 2) (ZMod p) => M.1 a b) h
      have hker : (E.ρAdic i p s).1 a b - (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) a b ∈
          RingHom.ker (PadicInt.toZMod (p := p)) := by
        rw [RingHom.mem_ker, map_sub, sub_eq_zero]
        have h1' : PadicInt.toZMod ((E.ρAdic i p s).1 a b) =
            (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) a b := h1
        rw [h1']
        fin_cases a <;> fin_cases b <;> simp
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hker
      exact (PadicInt.norm_lt_one_iff_dvd _).mpr hker
    · intro h
      apply Units.ext
      ext a b
      have hdvd : (p : ℤ_[p]) ∣ (E.ρAdic i p s).1 a b - (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) a b :=
        (PadicInt.norm_lt_one_iff_dvd _).mp (h a b)
      have hker : (E.ρAdic i p s).1 a b - (1 : Matrix (Fin 2) (Fin 2) ℤ_[p]) a b ∈
          RingHom.ker (PadicInt.toZMod (p := p)) := by
        rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
        exact hdvd
      rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hker
      change PadicInt.toZMod ((E.ρAdic i p s).1 a b) = (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) a b
      rw [hker]
      fin_cases a <;> fin_cases b <;> simp
  rw [heq]
  exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
    Metric.isOpen_ball.preimage (E.hCont i p a b)

/-- Any pair of mod-`p` representations factors through a common finite Galois extension `F / K`. -/
lemma exists_finiteGalois_factor (i j : I) (p : ℕ) [Fact p.Prime] :
    ∃ F : IntermediateField K Algebraic, FiniteDimensional K F ∧ IsGalois K F ∧
      ∀ s : GalK K, (∀ x ∈ F, s x = x) → E.ρMod i p s = 1 ∧ E.ρMod j p s = 1 := by
  have hopen : IsOpen (((E.ρMod i p).ker : Set (GalK K)) ∩ ((E.ρMod j p).ker : Set (GalK K))) :=
    (E.isOpen_ker_ρMod i p).inter (E.isOpen_ker_ρMod j p)
  have hnhds : ((E.ρMod i p).ker : Set (GalK K)) ∩ ((E.ρMod j p).ker : Set (GalK K)) ∈ 𝓝 (1 : GalK K) :=
    hopen.mem_nhds ⟨(E.ρMod i p).ker.one_mem, (E.ρMod j p).ker.one_mem⟩
  obtain ⟨L, hsub⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp hnhds
  refine ⟨L.toIntermediateField, inferInstance, inferInstance, fun s hs => ?_⟩
  have hsFix : s ∈ L.toIntermediateField.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mpr hs
  have hmem := hsub hsFix
  exact ⟨MonoidHom.mem_ker.mp hmem.1, MonoidHom.mem_ker.mp hmem.2⟩

/-- Single-factor surjectivity derived directly from `constantterm/gln`'s
`SerreUniformityQuestion.StrongUniformity` via change-of-basis on `E_i[p]`. -/
lemma single_surj_of_strongUniformity
    (hSerre : SerreUniformityQuestion.StrongUniformity)
    {d : ℕ} (hd : finrank ℚ K ≤ d) (i : I)
    {p : ℕ} [Fact p.Prime] (hp : uniformThreshold d < p)
    (g : GL (Fin 2) (ZMod p))
    (hg : g.1.det = 1 ∨ ¬ (p : ℤ) ∣ discr K) :
    ∃ s : GalK K, E.ρMod i p s = g := by
  have hprime : p.Prime := Fact.out
  have hbound : 2 ^ 2 ^ 2 ^ (360 * finrank ℚ K ^ 2 + 13) < p :=
    serre_bound_lt_of_uniformThreshold_lt hd hp
  obtain ⟨e₁, ⟨he₁_inj, he₁_surj⟩, hImage⟩ :=
    hSerre K (E.W i) p (E.hΔ i) (E.hNoCM i) hprime hbound
  obtain ⟨C, hC⟩ := change_of_basis_ZMod_fin2 (E.torsionBasis i p) e₁
    (E.torsionBasis_inj i p) (E.torsionBasis_surj i p) he₁_inj he₁_surj
  let g' : GL (Fin 2) (ZMod p) := C⁻¹ * g * C
  have hdet_eq : g'.1.det = g.1.det := by
    change (C⁻¹.1 * g.1 * C.1).det = g.1.det
    rw [Matrix.det_mul, Matrix.det_mul]
    have hCC : C⁻¹.1.det * C.1.det = 1 := by
      rw [← Matrix.det_mul, show C⁻¹.1 * C.1 = 1 from by exact_mod_cast C.inv_mul, Matrix.det_one]
    linear_combination g.1.det * hCC
  have hg' : g'.1.det = 1 ∨ ¬ (p : ℤ) ∣ discr K := by rwa [hdet_eq]
  obtain ⟨σ, hσ⟩ := hImage g' hg'
  let s : GalK K := (algClosureEquiv K).symm.trans (σ.trans (algClosureEquiv K))
  have hconj : ((algClosureEquiv K).trans (s.trans (algClosureEquiv K).symm)) = σ := by
    ext x
    simp [s]
  refine ⟨s, ?_⟩
  apply Units.ext
  -- Show (E.ρMod i p s).1 *ᵥ (C.1 *ᵥ v) = g.1 *ᵥ (C.1 *ᵥ v) for all v
  have hmul_eq : ∀ v : Fin 2 → ZMod p, (E.ρMod i p s).1 *ᵥ (C.1 *ᵥ v) = g.1 *ᵥ (C.1 *ᵥ v) := by
    intro v
    apply E.torsionBasis_inj i p
    have h1 := E.torsionBasis_equivar i p s (C.1 *ᵥ v)
    rw [hconj] at h1
    change arithmeticAction (E.W i) σ (E.torsionBasis i p (C.1 *ᵥ v)) =
      E.torsionBasis i p ((E.ρMod i p s).1 *ᵥ (C.1 *ᵥ v)) at h1
    rw [← h1, ← hC v]
    have h2 : arithmeticAction (E.W i) σ (e₁ v) = e₁ (g'.1 *ᵥ v) := hσ v
    rw [h2, hC (g'.1 *ᵥ v)]
    congr 1
    rw [Matrix.mulVec_mulVec]
    have hCg' : C.1 * g'.1 = g.1 * C.1 := by
      change C.1 * (C⁻¹.1 * g.1 * C.1) = g.1 * C.1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
        show C.1 * C⁻¹.1 = 1 from by exact_mod_cast C.mul_inv, Matrix.one_mul]
    rw [hCg', Matrix.mulVec_mulVec]
  -- Apply to v = C⁻¹.1 *ᵥ Pi.single b 1 to compare column by column
  ext a b
  have hv := hmul_eq (C⁻¹.1 *ᵥ Pi.single b 1)
  have hCC : C.1 *ᵥ (C⁻¹.1 *ᵥ Pi.single b 1) = Pi.single b 1 := by
    rw [Matrix.mulVec_mulVec, show C.1 * C⁻¹.1 = 1 from by exact_mod_cast C.mul_inv,
      Matrix.one_mulVec]
  rw [hCC] at hv
  have hcol := congrFun hv a
  simpa [Matrix.mulVec_single] using hcol

/-- Single-factor `SL₂(𝔽_p)` surjectivity on `ker(χ_cyc,p)` from `StrongUniformity`. -/
lemma single_SL2_surj_on_ker
    (hSerre : SerreUniformityQuestion.StrongUniformity)
    {d : ℕ} (hd : finrank ℚ K ≤ d) (i : I)
    {p : ℕ} [Fact p.Prime] (hp : uniformThreshold d < p) :
    ∀ g : SL(2, ZMod p), ∃ s ∈ (E.χCycMod p).ker, (E.ρMod i p s).1 = g.1 := by
  intro g
  let gGL : GL (Fin 2) (ZMod p) :=
    ⟨g.1, (g⁻¹ : SL(2, ZMod p)).1,
      by change (g * g⁻¹ : SL(2, ZMod p)).1 = 1; rw [mul_inv_cancel]; rfl,
      by change (g⁻¹ * g : SL(2, ZMod p)).1 = 1; rw [inv_mul_cancel]; rfl⟩
  obtain ⟨s, hs⟩ := E.single_surj_of_strongUniformity hSerre hd i hp gGL (Or.inl g.2)
  refine ⟨s, ?_, by rw [hs]⟩
  rw [MonoidHom.mem_ker]
  apply Units.ext
  have hd := E.det_ρMod i p s
  rw [hs] at hd
  exact hd.symm.trans g.2

/-- Every element of `galAb K = closure([Gal(ℚ̄/K), Gal(ℚ̄/K)])` lies in `ker(χCycAdic p)`
(whenever `I` is nonempty so `χCycAdic p` is continuous via `det(ρAdic i₀ p)`). -/
lemma galAb_le_ker_χCycAdic (hI : Nonempty I) (p : ℕ) [Fact p.Prime] :
    galAb K ≤ (E.χCycAdic p).ker := by
  obtain ⟨i₀⟩ := hI
  have hdet_cont : Continuous (fun s : GalK K => (E.χCycAdic p s : ℤ_[p])) := by
    have heq : (fun s : GalK K => (E.χCycAdic p s : ℤ_[p])) =
        fun s => (E.ρAdic i₀ p s).1 0 0 * (E.ρAdic i₀ p s).1 1 1 -
          (E.ρAdic i₀ p s).1 0 1 * (E.ρAdic i₀ p s).1 1 0 := by
      funext s
      rw [← E.hDet i₀ p s, Matrix.det_fin_two]
    rw [heq]
    exact ((E.hCont i₀ p 0 0).mul (E.hCont i₀ p 1 1)).sub
      ((E.hCont i₀ p 0 1).mul (E.hCont i₀ p 1 0))
  have hker_closed : IsClosed ((E.χCycAdic p).ker : Set (GalK K)) := by
    have heq : ((E.χCycAdic p).ker : Set (GalK K)) =
        (fun s : GalK K => (E.χCycAdic p s : ℤ_[p])) ⁻¹' {1} := by
      ext s
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, Set.mem_singleton_iff,
        Units.ext_iff, Units.val_one]
    rw [heq]
    exact isClosed_singleton.preimage hdet_cont
  have hcomm_le : commutator (GalK K) ≤ (E.χCycAdic p).ker := by
    rw [commutator, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
      mul_right_comm (E.χCycAdic p a), mul_inv_cancel, one_mul, mul_inv_cancel]
  exact (commutator (GalK K)).topologicalClosure_minimal hcomm_le hker_closed

/-- `p`-adic `SL₂(ℤ_p)` representation restricted to `Gal(ℚ̄ / K^ab)`. -/
def ρAdicSLAb (hI : Nonempty I) (i : I) (p : ℕ) [Fact p.Prime] :
    galAb K →* SL(2, ℤ_[p]) where
  toFun γ := ⟨(E.ρAdic i p γ.1).1, by
    rw [E.hDet i p γ.1, MonoidHom.mem_ker.mp (E.galAb_le_ker_χCycAdic hI p γ.2)]; rfl⟩
  map_one' := by apply Subtype.ext; exact congrArg Units.val (map_one (E.ρAdic i p))
  map_mul' γ₁ γ₂ := by apply Subtype.ext; exact congrArg Units.val (map_mul (E.ρAdic i p) γ₁.1 γ₂.1)

/-- Mod-`p` `SL₂(𝔽_p)` representation restricted to `ker(χ_cyc,p)`. -/
def ρModSLKer (i : I) (p : ℕ) [Fact p.Prime] :
    (E.χCycMod p).ker →* SL(2, ZMod p) where
  toFun γ := ⟨(E.ρMod i p γ.1).1, by
    rw [E.det_ρMod i p γ.1, MonoidHom.mem_ker.mp γ.2]; rfl⟩
  map_one' := by apply Subtype.ext; exact congrArg Units.val (map_one (E.ρMod i p))
  map_mul' γ₁ γ₂ := by apply Subtype.ext; exact congrArg Units.val (map_mul (E.ρMod i p) γ₁.1 γ₂.1)

lemma galAb_le_ker_χCycMod (hI : Nonempty I) (p : ℕ) [Fact p.Prime] :
    galAb K ≤ (E.χCycMod p).ker := by
  intro γ hγ
  rw [MonoidHom.mem_ker]
  have h := MonoidHom.mem_ker.mp (E.galAb_le_ker_χCycAdic hI p hγ)
  change Units.map PadicInt.toZMod.toMonoidHom (E.χCycAdic p γ) = 1
  rw [h, map_one]

/-! ### 4. Theorem 3: Uniform Pairwise `SL₂ × SL₂` Independence (via Projective Frey–Mazur) -/

/-- **Uniform Pairwise `SL₂(𝔽_p) × SL₂(𝔽_p)` Independence**:
Assuming `SerreUniformityQuestion.StrongUniformity` and `AbelianUniformBounds.Galois`,
for EVERY `i ≠ j` in `I` and EVERY prime `p > uniformThreshold d`, the joint representation
on `ker(χ_cyc,p)` surjects onto `SL₂(𝔽_p) × SL₂(𝔽_p)`!

Proof by contradiction: if not, our `quadratic_twist_descent_of_not_pair_surj` produces a
quadratic (or trivial) extension `L / K` with `[L : ℚ] ≤ 2d` and a matrix `M ∈ GL₂(𝔽_p)`
conjugating `ρMod i p |_{G_L}` to `ρMod j p |_{G_L}`, hence an injective `G_L`-equivariant
homomorphism `E_i[p] ↪ E_j[p]`. Applying `uniform_higher_dim_frey_mazur` at `(g = 1, 2d)`
forces an `L`-isogeny `E_i → E_j`, contradicting `hNonIsog`! -/
theorem uniform_pairwise_SL2_surj
    (hSerre : SerreUniformityQuestion.StrongUniformity)
    (hGalois : AbelianUniformBounds.Galois)
    {d : ℕ} (hd : finrank ℚ K ≤ d)
    {i j : I} (hij : i ≠ j)
    {p : ℕ} [Fact p.Prime] (hp : uniformThreshold d < p) :
    ∀ g₁ g₂ : SL(2, ZMod p),
      ∃ s ∈ (E.χCycMod p).ker, (E.ρMod i p s).1 = g₁.1 ∧ (E.ρMod j p s).1 = g₂.1 := by
  by_contra hNotPair
  have hp5 : 5 ≤ p := five_le_of_uniformThreshold_lt hp
  obtain ⟨L, hNF_L, hKL, M, hdeg_L, hConj⟩ :=
    quadratic_twist_descent_of_not_pair_surj hd hp5 (E.ρMod i p) (E.ρMod j p) (E.χCycMod p)
      (E.det_ρMod i p) (E.det_ρMod j p) (E.exists_finiteGalois_factor i j p)
      (E.single_SL2_surj_on_ker hSerre hd i hp) (E.single_SL2_surj_on_ker hSerre hd j hp)
      hNotPair
  have : NumberField L := hNF_L
  -- Construct G_L-equivariant injective p-torsion map φ : Geo (av i L) → Geo (av j L)
  classical
  let φ : Geo (E.av i L hKL) → Geo (E.av j L hKL) := fun P =>
    if hP : P ^ p = 1 then
      E.avTorsion j L hKL p (M.1 *ᵥ (E.avTorsion_surj i L hKL p P hP).choose)
    else 1
  have hφ_on : ∀ u : Fin 2 → ZMod p,
      φ (E.avTorsion i L hKL p u) = E.avTorsion j L hKL p (M.1 *ᵥ u) := by
    intro u
    have hpow : (E.avTorsion i L hKL p u) ^ p = 1 := by
      have h0 : E.avTorsion i L hKL p 0 = 1 := by
        have h := E.avTorsion_add i L hKL p 0 0
        rw [add_zero] at h
        exact mul_left_cancel (h.symm.trans (mul_one _).symm)
      have hmul : ∀ n : ℕ, (E.avTorsion i L hKL p u) ^ n = E.avTorsion i L hKL p (n • u) := by
        intro n
        induction n with
        | zero => simp [h0]
        | succ n ih => rw [pow_succ, ih, ← E.avTorsion_add, succ_nsmul]
      rw [hmul p]
      have hp0 : p • u = 0 := by ext k; simp [nsmul_eq_mul]
      rw [hp0, h0]
    simp only [φ, hpow, ↓reduceDIte]
    congr 2
    exact E.avTorsion_inj i L hKL p (E.avTorsion_surj i L hKL p _ hpow).choose_spec
  have hφ_hom : OnTorsion p φ := by
    intro P Q hP hQ
    obtain ⟨u, rfl⟩ := E.avTorsion_surj i L hKL p P hP
    obtain ⟨v, rfl⟩ := E.avTorsion_surj i L hKL p Q hQ
    rw [← E.avTorsion_add, hφ_on, hφ_on, hφ_on, Matrix.mulVec_add, E.avTorsion_add]
  have hφ_gal : ∀ (s : Algebraic ≃ₐ[L] Algebraic) (P : Geo (E.av i L hKL)),
      P ^ p = 1 → φ (act s P) = act s (φ P) := by
    intro s P hP
    obtain ⟨u, rfl⟩ := E.avTorsion_surj i L hKL p P hP
    rw [E.avTorsion_equivar, hφ_on, hφ_on, E.avTorsion_equivar]
    change E.avTorsion j L hKL p (M.1 *ᵥ (E.ρMod i p (restrictGround hKL s)).1 *ᵥ u) =
      E.avTorsion j L hKL p ((E.ρMod j p (restrictGround hKL s)).1 *ᵥ M.1 *ᵥ u)
    rw [hConj s]
    congr 1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hMM : (M * E.ρMod i p (restrictGround hKL s) * M⁻¹).1 * M.1 =
        M.1 * (E.ρMod i p (restrictGround hKL s)).1 := by
      change (M.1 * (E.ρMod i p (restrictGround hKL s)).1 * M⁻¹.1) * M.1 = _
      rw [Matrix.mul_assoc, Matrix.mul_assoc,
        show M⁻¹.1 * M.1 = 1 from by exact_mod_cast M.inv_mul, Matrix.mul_one]
    rw [hMM]
  have hφ_inj : ∀ P : Geo (E.av i L hKL), P ^ p = 1 → φ P = 1 → P = 1 := by
    intro P hP hφ1
    obtain ⟨u, rfl⟩ := E.avTorsion_surj i L hKL p P hP
    have h0j : E.avTorsion j L hKL p 0 = 1 := by
      have h := E.avTorsion_add j L hKL p 0 0
      rw [add_zero] at h
      exact mul_left_cancel (h.symm.trans (mul_one _).symm)
    have h0i : E.avTorsion i L hKL p 0 = 1 := by
      have h := E.avTorsion_add i L hKL p 0 0
      rw [add_zero] at h
      exact mul_left_cancel (h.symm.trans (mul_one _).symm)
    rw [hφ_on, ← h0j] at hφ1
    have hMu0 : M.1 *ᵥ u = 0 := E.avTorsion_inj j L hKL p hφ1
    have hu0 : u = 0 := by
      calc u = (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ u := (Matrix.one_mulVec u).symm
        _ = (M⁻¹.1 * M.1) *ᵥ u := by rw [show M⁻¹.1 * M.1 = 1 from by exact_mod_cast M.inv_mul]
        _ = M⁻¹.1 *ᵥ (M.1 *ᵥ u) := (Matrix.mulVec_mulVec u M⁻¹.1 M.1).symm
        _ = 0 := by rw [hMu0, Matrix.mulVec_zero]
    rw [hu0, h0i]
  -- Apply Theorem 1 (Uniform Higher-Dimensional Frey–Mazur) at g = 1, degree 2*d!
  obtain ⟨⟨f, hfin, _⟩, _⟩ := uniform_higher_dim_frey_mazur hGalois
    (E.av i L hKL) (E.av j L hKL) hdeg_L (E.av_dim i L hKL) (E.av_dim j L hKL)
    (Fact.out : p.Prime) (abelian_bound_lt_of_uniformThreshold_lt hp)
    φ hφ_hom hφ_gal hφ_inj (E.hFinKer i j L hKL p)
  exact E.hNonIsog hij L hKL ⟨f, hfin⟩

/-! ### 5. Theorem 4A: Uniform Mod-`p` Joint `SL₂` Surjectivity over `K(ζ_p)` and `K^ab` -/

/-- **Theorem 4A (Mod-`p` Joint Surjectivity over `K(ζ_p)`)**:
For EVERY finite subset `F : Finset I` (arbitrary size `k = |F|`) and EVERY prime
`p > uniformThreshold d`, the joint mod-`p` map from `ker(χ_cyc,p) = Gal(ℚ̄ / K(ζ_p))` to
`∏_{i ∈ F} SL₂(𝔽_p)` is **surjective**! -/
theorem uniform_joint_SL2_mod_p_ker_surj
    (hSerre : SerreUniformityQuestion.StrongUniformity)
    (hGalois : AbelianUniformBounds.Galois)
    {d : ℕ} (hd : finrank ℚ K ≤ d)
    (F : Finset I) {p : ℕ} [Fact p.Prime] (hp : uniformThreshold d < p) :
    Function.Surjective (fun s : (E.χCycMod p).ker => fun i : F => E.ρModSLKer i.1 p s) := by
  classical
  let Φ : (E.χCycMod p).ker →* (∀ i : F, SL(2, ZMod p)) :=
    { toFun := fun s i => E.ρModSLKer i.1 p s
      map_one' := funext fun i => map_one (E.ρModSLKer i.1 p)
      map_mul' := fun s t => funext fun i => map_mul (E.ρModSLKer i.1 p) s t }
  change Function.Surjective Φ
  rw [← MonoidHom.range_eq_top]
  apply ribet_SL2_pi (fun _ : F => p) (fun _ => five_le_of_uniformThreshold_lt hp) Φ.range
  · intro i g
    obtain ⟨s, hs, hsg⟩ := E.single_SL2_surj_on_ker hSerre hd i.1 hp g
    exact ⟨⟨Φ ⟨s, hs⟩, ⟨⟨s, hs⟩, rfl⟩⟩, Subtype.ext hsg⟩
  · intro i j hij _ ⟨g₁, g₂⟩
    have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    obtain ⟨s, hs, hs1, hs2⟩ := E.uniform_pairwise_SL2_surj hSerre hGalois hd hij' hp g₁ g₂
    exact ⟨⟨Φ ⟨s, hs⟩, ⟨⟨s, hs⟩, rfl⟩⟩, Prod.ext (Subtype.ext hs1) (Subtype.ext hs2)⟩

/-- **Theorem 4A' (Mod-`p` Joint Surjectivity over `K^ab`)**:
Even after restricting to `[Gal(ℚ̄ / K), Gal(ℚ̄ / K)]` (and hence to `Gal(ℚ̄ / K^ab)`),
the joint mod-`p` representation onto `∏_{i ∈ F} SL₂(𝔽_p)` remains **surjective**! -/
theorem uniform_joint_SL2_mod_p_commutator_surj
    (hSerre : SerreUniformityQuestion.StrongUniformity)
    (hGalois : AbelianUniformBounds.Galois)
    {d : ℕ} (hd : finrank ℚ K ≤ d)
    (F : Finset I) {p : ℕ} [Fact p.Prime] (hp : uniformThreshold d < p) :
    ∀ target : ∀ i : F, SL(2, ZMod p),
      ∃ s ∈ commutator (GalK K), ∀ i : F, (E.ρMod i.1 p s).1 = (target i).1 := by
  classical
  let Φ : (E.χCycMod p).ker →* (∀ i : F, SL(2, ZMod p)) :=
    { toFun := fun s i => E.ρModSLKer i.1 p s
      map_one' := funext fun i => map_one (E.ρModSLKer i.1 p)
      map_mul' := fun s t => funext fun i => map_mul (E.ρModSLKer i.1 p) s t }
  have hΦ_surj : Function.Surjective Φ :=
    E.uniform_joint_SL2_mod_p_ker_surj hSerre hGalois hd F hp
  have hPerf : commutator (∀ i : F, SL(2, ZMod p)) = ⊤ :=
    commutator_pi_eq_top _ (fun _ => commutator_SL2_eq_top (five_le_of_uniformThreshold_lt hp))
  intro target
  have hmem : target ∈ commutator (∀ i : F, SL(2, ZMod p)) := hPerf ▸ Subgroup.mem_top target
  -- Lift each element of commutator (∏ SL₂) along Φ from commutator (ker χ_cyc) ≤ commutator (GalK K)
  rw [commutator, Subgroup.commutator_def] at hmem
  refine Subgroup.closure_induction
    (p := fun y _ => ∃ s ∈ commutator (GalK K), ∀ i : F, (E.ρMod i.1 p s).1 = (y i).1)
    ?_ ⟨1, (commutator (GalK K)).one_mem, fun _ => by simp⟩ ?_ ?_ hmem
  · rintro _ ⟨a, _, b, _, rfl⟩
    obtain ⟨⟨s₁, hs₁⟩, rfl⟩ := hΦ_surj a
    obtain ⟨⟨s₂, hs₂⟩, rfl⟩ := hΦ_surj b
    refine ⟨⁅s₁, s₂⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top s₁) (Subgroup.mem_top s₂),
      fun i => ?_⟩
    have hcomm_eq : (Φ ⟨⁅s₁, s₂⁆, by
        rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
          MonoidHom.mem_ker.mp hs₁, MonoidHom.mem_ker.mp hs₂]
        simp⟩ i).1 = (⁅Φ ⟨s₁, hs₁⟩, Φ ⟨s₂, hs₂⟩⁆ i).1 := by
      have : (⟨⁅s₁, s₂⁆, by
        rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
          MonoidHom.mem_ker.mp hs₁, MonoidHom.mem_ker.mp hs₂]
        simp⟩ : (E.χCycMod p).ker) = ⁅(⟨s₁, hs₁⟩ : (E.χCycMod p).ker), ⟨s₂, hs₂⟩⁆ := by
        apply Subtype.ext; rfl
      rw [this, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
        ← commutatorElement_def]
    exact hcomm_eq
  · rintro y₁ y₂ _ _ ⟨s₁, hs₁, h1⟩ ⟨s₂, hs₂, h2⟩
    refine ⟨s₁ * s₂, Subgroup.mul_mem _ hs₁ hs₂, fun i => ?_⟩
    simp only [map_mul, Units.val_mul, Pi.mul_apply, Matrix.SpecialLinearGroup.coe_mul, h1 i, h2 i]
  · rintro y _ ⟨s, hs, h1⟩
    refine ⟨s⁻¹, Subgroup.inv_mem _ hs, fun i => ?_⟩
    have hmul : (E.ρMod i.1 p s⁻¹).1 * (y i).1 = 1 := by
      rw [← h1 i, map_inv]
      exact_mod_cast (E.ρMod i.1 p s).inv_mul
    have hmul' : ((y i)⁻¹ : SL(2, ZMod p)).1 * (y i).1 = 1 := by
      change ((y i)⁻¹ * y i : SL(2, ZMod p)).1 = 1; rw [inv_mul_cancel]; rfl
    have hright : (y i).1 * ((y i)⁻¹ : SL(2, ZMod p)).1 = 1 := by
      change (y i * (y i)⁻¹ : SL(2, ZMod p)).1 = 1; rw [mul_inv_cancel]; rfl
    calc (E.ρMod i.1 p s⁻¹).1
        = (E.ρMod i.1 p s⁻¹).1 * ((y i).1 * ((y i)⁻¹ : SL(2, ZMod p)).1) := by rw [hright, Matrix.mul_one]
      _ = ((E.ρMod i.1 p s⁻¹).1 * (y i).1) * ((y i)⁻¹ : SL(2, ZMod p)).1 := (Matrix.mul_assoc _ _ _).symm
      _ = ((y i)⁻¹ : SL(2, ZMod p)).1 := by rw [hmul, Matrix.one_mul]

/-! ### 6. Theorem 4B: Full Determinant-Fibered `GL₂(𝔽_p)` Product Surjectivity over `K` -/

/-- **Theorem 4B (Uniform Full Determinant-Fibered `GL₂(𝔽_p)` Product Surjectivity over `K`)**:
For EVERY finite subset `F : Finset I` and EVERY prime `p > uniformThreshold d` unramified in `K`
(`¬ (p : ℤ) ∣ discr K`), the joint mod-`p` representation `Gal(ℚ̄ / K) → ∏_{i ∈ F} GL₂(𝔽_p)`
surjects onto the **entire** determinant-fibered product
`{(g_i)_{i ∈ F} | ∀ i j ∈ F, det(g_i) = det(g_j)}`!

Notice: surjectivity of the cyclotomic determinant `χ_cyc,p` is NOT assumed — it is deduced
directly from `StrongUniformity` itself! -/
theorem uniform_joint_GL2_fibered_surj
    (hSerre : SerreUniformityQuestion.StrongUniformity)
    (hGalois : AbelianUniformBounds.Galois)
    {d : ℕ} (hd : finrank ℚ K ≤ d)
    (F : Finset I) {p : ℕ} [Fact p.Prime] (hp : uniformThreshold d < p)
    (hunram : ¬ (p : ℤ) ∣ discr K)
    (g : F → GL (Fin 2) (ZMod p))
    (hdet_eq : ∀ i j : F, (g i).1.det = (g j).1.det) :
    ∃ s : GalK K, ∀ i : F, E.ρMod i.1 p s = g i := by
  by_cases hF : F.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hF
    -- Step 1: Use StrongUniformity at i₀ to find s₀ with ρMod i₀ p s₀ = g ⟨i₀, hi₀⟩
    obtain ⟨s₀, hs₀⟩ := E.single_surj_of_strongUniformity hSerre hd i₀ hp (g ⟨i₀, hi₀⟩) (Or.inr hunram)
    -- Step 2: For every i ∈ F, h_i := g i * (ρMod i p s₀)⁻¹ has determinant 1!
    let hSL : ∀ i : F, SL(2, ZMod p) := fun i =>
      ⟨(g i * (E.ρMod i.1 p s₀)⁻¹).1, by
        change ((g i).1 * ((E.ρMod i.1 p s₀)⁻¹).1).det = 1
        rw [Matrix.det_mul, hdet_eq i ⟨i₀, hi₀⟩, ← hs₀, E.det_ρMod i₀ p s₀]
        have hdet_inv : ((E.ρMod i.1 p s₀)⁻¹).1.det * (E.ρMod i.1 p s₀).1.det = 1 := by
          rw [← Matrix.det_mul,
            show ((E.ρMod i.1 p s₀)⁻¹).1 * (E.ρMod i.1 p s₀).1 = 1 from by
              exact_mod_cast (E.ρMod i.1 p s₀).inv_mul,
            Matrix.det_one]
        rw [E.det_ρMod i.1 p s₀] at hdet_inv
        rwa [mul_comm]⟩
    -- Step 3: By Theorem 4A, pick t ∈ ker(χ_cyc,p) matching hSL on all of F!
    obtain ⟨⟨t, ht⟩, ht_eq⟩ := E.uniform_joint_SL2_mod_p_ker_surj hSerre hGalois hd F hp hSL
    refine ⟨t * s₀, fun i => ?_⟩
    rw [map_mul]
    have hti : E.ρMod i.1 p t = g i * (E.ρMod i.1 p s₀)⁻¹ := by
      apply Units.ext
      exact congrArg (fun M : SL(2, ZMod p) => M.1) (congrFun ht_eq i)
    rw [hti, mul_assoc, inv_mul_cancel, mul_one]
  · refine ⟨1, fun i => absurd ⟨i.1, i.2⟩ hF⟩

/-! ### 7. Theorem 4C & Theorem 4D: Multi-Prime Prime-Power & Global Infinite Adelic Surjectivity -/

/-- The set of all primes exceeding the uniform threshold `B(d)`. -/
def LargePrimes (d : ℕ) : Set ℕ := {p : ℕ | uniformThreshold d < p ∧ p.Prime}

instance instFactPrimeLargePrimes (d : ℕ) (p : LargePrimes d) : Fact p.1.Prime := ⟨p.2.2⟩

/-- **Theorem 4C (Uniform Multi-Prime Prime-Power Surjectivity over `K^ab`)**:
For EVERY finite subset of curves `F : Finset I`, EVERY finite set of primes
`Q : Finset (LargePrimes d)`, and EVERY exponent `r ≥ 1`, the simultaneous mod-`p^r`
representation of `Gal(ℚ̄ / K^ab)` onto `∏_{i ∈ F} ∏_{p ∈ Q} SL₂(ℤ / p^r ℤ)` is **surjective**! -/
theorem uniform_multi_prime_pow_surj
    (hSerre : SerreUniformityQuestion.StrongUniformity)
    (hGalois : AbelianUniformBounds.Galois)
    {d : ℕ} (hd : finrank ℚ K ≤ d)
    (hI : Nonempty I)
    (F : Finset I) (Q : Finset (LargePrimes d)) (r : ℕ) (hr : 1 ≤ r) :
    Function.Surjective (fun γ : galAb K => fun (i : F) (p : Q) =>
      padicToZModPowSL p.1.1 r (E.ρAdicSLAb hI i.1 p.1.1 γ)) := by
  classical
  -- Uncurry F × Q into a single finite index type Idx
  let Idx := F × Q
  let pFn : Idx → ℕ := fun x => x.2.1.1
  have : ∀ x : Idx, Fact (pFn x).Prime := fun x => ⟨x.2.1.2.2⟩
  have hp5 : ∀ x : Idx, 5 ≤ pFn x := fun x => five_le_of_uniformThreshold_lt x.2.1.2.1
  let Ψ : galAb K →* (∀ x : Idx, SL(2, ZMod (pFn x ^ r))) :=
    { toFun := fun γ x => padicToZModPowSL (pFn x) r (E.ρAdicSLAb hI x.1.1 (pFn x) γ)
      map_one' := funext fun x => by simp
      map_mul' := fun γ₁ γ₂ => funext fun x => by simp }
  let redAll : (∀ x : Idx, SL(2, ZMod (pFn x ^ r))) →* (∀ x : Idx, SL(2, ZMod (pFn x))) :=
    { toFun := fun g x => reduceSLOne (p := pFn x) r hr (g x)
      map_one' := funext fun x => map_one (reduceSLOne (p := pFn x) r hr)
      map_mul' := fun g₁ g₂ => funext fun x => map_mul (reduceSLOne (p := pFn x) r hr) (g₁ x) (g₂ x) }
  -- Step 1: Mod-p image (Ψ.range).map redAll equals ⊤ via ribet_SL2_pi!
  have hModP_top : Ψ.range.map redAll = ⊤ := by
    apply ribet_SL2_pi pFn hp5 (Ψ.range.map redAll)
    · -- Single-coordinate surjectivity from Theorem 4A' (commutator ≤ galAb)!
      intro x g
      obtain ⟨s, hsComm, hsg⟩ :=
        E.uniform_joint_SL2_mod_p_commutator_surj hSerre hGalois hd {x.1.1} x.2.1.2.1
          (fun _ => g)
      have hsAb : s ∈ galAb K := Subgroup.le_topologicalClosure _ hsComm
      refine ⟨⟨redAll (Ψ ⟨s, hsAb⟩), ⟨Ψ ⟨s, hsAb⟩, ⟨⟨s, hsAb⟩, rfl⟩, rfl⟩⟩, ?_⟩
      change reduceSLOne (p := pFn x) r hr (padicToZModPowSL (pFn x) r (E.ρAdicSLAb hI x.1.1 (pFn x) ⟨s, hsAb⟩)) = g
      rw [reduceSLOne_padicToZModPowSL]
      ext a b
      have h1 := congrFun (congrFun (hsg ⟨x.1.1, Finset.mem_singleton_self _⟩) a) b
      exact h1
    · -- Pairwise surjectivity for equal primes pFn x = pFn y (x ≠ y implies x.1 ≠ y.1!)
      intro x y hxy hpeq ⟨g₁, g₂⟩
      have hne_i : x.1.1 ≠ y.1.1 := by
        intro heq
        apply hxy
        apply Prod.ext (Subtype.ext heq)
        exact Subtype.ext (Subtype.ext hpeq)
      let pairF : Finset I := {x.1.1, y.1.1}
      let target : ∀ i : pairF, SL(2, ZMod (pFn x)) := fun i =>
        if i.1 = x.1.1 then g₁ else hpeq.symm ▸ g₂
      obtain ⟨s, hsComm, hst⟩ :=
        E.uniform_joint_SL2_mod_p_commutator_surj hSerre hGalois hd pairF x.2.1.2.1 target
      have hsAb : s ∈ galAb K := Subgroup.le_topologicalClosure _ hsComm
      refine ⟨⟨redAll (Ψ ⟨s, hsAb⟩), ⟨Ψ ⟨s, hsAb⟩, ⟨⟨s, hsAb⟩, rfl⟩, rfl⟩⟩, ?_⟩
      apply Prod.ext
      · change reduceSLOne (p := pFn x) r hr (padicToZModPowSL (pFn x) r (E.ρAdicSLAb hI x.1.1 (pFn x) ⟨s, hsAb⟩)) = g₁
        rw [reduceSLOne_padicToZModPowSL]
        ext a b
        have h1 := hst ⟨x.1.1, Finset.mem_insert_self _ _⟩
        simp only [target, ↓reduceIte] at h1
        exact congrFun (congrFun h1 a) b
      · change reduceSLOne (p := pFn y) r hr (padicToZModPowSL (pFn y) r (E.ρAdicSLAb hI y.1.1 (pFn y) ⟨s, hsAb⟩)) = g₂
        rw [reduceSLOne_padicToZModPowSL]
        have h1 := hst ⟨y.1.1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        simp only [target, hne_i.symm, ↓reduceIte] at h1
        -- Transport along hpeq : pFn x = pFn y
        cases y with
        | mk yi yp =>
          cases x with
          | mk xi xp =>
            dsimp [pFn] at hpeq h1 ⊢
            have hQeq : xp = yp := Subtype.ext (Subtype.ext hpeq)
            subst hQeq
            ext a b
            exact congrFun (congrFun h1 a) b
  -- Step 2: Lift from mod p to mod p^r via multi_prime_serre_lifting!
  have hΨ_top : Ψ.range = ⊤ := by
    apply multi_prime_serre_lifting pFn hp5 (fun _ => r) (fun _ => hr) Ψ.range
    intro y
    have hy : y ∈ Ψ.range.map redAll := hModP_top ▸ Subgroup.mem_top y
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hy
    exact ⟨⟨g, hg⟩, rfl⟩
  -- Step 3: Unpack curried target
  intro target
  have hmem : (fun x : Idx => target x.1 x.2) ∈ Ψ.range := hΨ_top ▸ Subgroup.mem_top _
  obtain ⟨γ, hγ⟩ := hmem
  exact ⟨γ, funext fun i => funext fun p => congrFun hγ (i, p)⟩

/-- Simultaneous global adelic representation on `Gal(ℚ̄ / K^ab)` into the (possibly infinite)
product `∏_{i ∈ I} ∏_{p > B(d)} SL₂(ℤ_p)`. -/
def adelicRepAb (hI : Nonempty I) (d : ℕ) :
    galAb K →* (∀ i : I, ∀ p : LargePrimes d, SL(2, ℤ_[p.1])) where
  toFun γ i p := E.ρAdicSLAb hI i p.1 γ
  map_one' := funext fun i => funext fun p => map_one (E.ρAdicSLAb hI i p.1)
  map_mul' γ₁ γ₂ := funext fun i => funext fun p => map_mul (E.ρAdicSLAb hI i p.1) γ₁ γ₂

lemma continuous_adelicRepAb (hI : Nonempty I) (d : ℕ) :
    Continuous (E.adelicRepAb hI d) := by
  refine continuous_pi fun i => continuous_pi fun p => ?_
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun a => continuous_pi fun b => ?_
  exact (E.hCont i p.1 a b).comp continuous_subtype_val

/-- **Theorem 4D (Crown Jewel — Global Uniform Infinite-Product Adelic Open Image Theorem)**:
Assuming `constantterm/gln`'s `SerreUniformityQuestion.StrongUniformity` and
`AbelianUniformBounds.Galois`:

Let `K` be ANY number field of degree `≤ d`, and let `{E_i}_{i ∈ I}` be ANY family
(finite **or infinite**!) of non-CM, pairwise non-`K̄`-isogenous elliptic curves over `K`.
Then with the explicit `k`-independent and curve-independent threshold
`B(d) = max(5, 2^2^2^(360 d² + 13), bound(1, 2d))`:

The simultaneous continuous adelic Galois representation
`Gal(ℚ̄ / K^ab) →* ∏_{i ∈ I} ∏_{p > B(d)} SL₂(ℤ_p)`
is **SURJECTIVE** onto the entire adelic product! -/
theorem uniform_infinite_adelic_surj
    (hSerre : SerreUniformityQuestion.StrongUniformity)
    (hGalois : AbelianUniformBounds.Galois)
    {d : ℕ} (hd : finrank ℚ K ≤ d)
    (hI : Nonempty I) :
    Function.Surjective (E.adelicRepAb hI d) := by
  exact adelic_surjective_of_finite_mod_pow_surj (E.adelicRepAb hI d)
    (E.continuous_adelicRepAb hI d)
    (fun F Q r hr => E.uniform_multi_prime_pow_surj hSerre hGalois hd hI F Q r hr)

end

end EllipticFamilyData

end UniformOpenImage.MainTheorem
