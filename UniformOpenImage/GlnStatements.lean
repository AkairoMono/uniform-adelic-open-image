/-
Verbatim statements from `constantterm/gln` (https://github.com/constantterm/gln, Apache-2.0):
  1. `SerreUniformityQuestion.StrongUniformity` (from
     `AbcConjecture/SerreUniformity/Statement/SerreUniformityQuestion.lean`)
  2. `AbelianUniformBounds.Galois` and its supporting definitions (from
     `AbelianVarieties/EffectiveTheta/Variety/Defs.lean`,
     `AbelianVarieties/UniformBounds/Basic.lean`, and
     `AbelianVarieties/UniformBounds/Statement.lean`)

Only the top-level `import Mathlib` has been narrowed to the exact Mathlib submodules
required by these definitions so the project compiles cleanly on standard hardware.
-/

import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Spec
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.Computability.Ackermann
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Order.KrullDimension

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! ### 1. Verbatim `SerreUniformityQuestion` from `constantterm/gln` -/

namespace SerreUniformityQuestion

section

open NumberField IsDedekindDomain Module WeierstrassCurve Matrix Real

open scoped Classical MatrixGroups

namespace GaloisImages

variable {F : Type} [Field F]

abbrev Points (W : WeierstrassCurve F) := (W.baseChange (AlgebraicClosure F)).toAffine.Point

noncomputable def arithmeticAction (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    Points W →+ Points W :=
  Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

def WithoutComplexMultiplication (W : WeierstrassCurve F) : Prop :=
  ∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 → ∀ α : ℂ,
    (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n

def ContainsSpecialLinear (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ Points W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : SL(2, ZMod p), ∃ σ, ∀ v, arithmeticAction W σ (e v) = e (g.1 *ᵥ v)

def Full (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ Points W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : GL (Fin 2) (ZMod p), ∃ σ, ∀ v, arithmeticAction W σ (e v) = e (g.1 *ᵥ v)

end GaloisImages

end

section

open NumberField Module WeierstrassCurve

open scoped Classical

def StrongUniformity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 →
    (∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → 2 ^ 2 ^ 2 ^ (360 * finrank ℚ F ^ 2 + 13) < p →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure F)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 ∨ ¬ (p : ℤ) ∣ discr F →
          ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ v,
            Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e v) =
              e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

end

open NumberField Module GaloisImages in
def LargeImageAbove (c : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    WithoutComplexMultiplication W → ∀ p : ℕ, p.Prime →
      c * finrank ℚ F ^ 4 < p → ContainsSpecialLinear W p ∧ (¬(p : ℤ) ∣ discr F → Full W p)

end SerreUniformityQuestion

/-! ### 2. Verbatim `AbelianTheorem` & `AbelianUniformBounds.Galois` from `constantterm/gln` -/

namespace AbelianTheorem

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Module

abbrev Algebraic := AlgebraicClosure ℚ

abbrev Ground := IntermediateField ℚ Algebraic

structure AbelianVariety (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {R S : Type} [CommRing R] [CommRing S]

noncomputable abbrev specMap (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom i)

namespace AbelianVariety

abbrev Point {F : Type} [Field F] (A : AbelianVariety F) (i : F →+* R) : Type :=
  Over.mk (specMap i) ⟶ A.X

noncomputable def dimension {K : Ground} (A : AbelianVariety K) : ℕ :=
  ((topologicalKrullDim A.X.left).unbotD 0).toNat

end AbelianVariety

end AbelianTheorem

noncomputable section

namespace AbelianUniformBounds

open AbelianTheorem CategoryTheory AlgebraicGeometry MonObj NumberField Module

def bound (g d : ℕ) : ℕ := (ack 6 (g + 9) * d) ^ ack 6 (g + 9)

section
variable {F : Type} [Field F] (i : F →+* Algebraic) (G H : Grp (Over (Spec (.of F))))

def IsEnd (R : Type) [Ring R] : Prop := ∃ φ : R ≃ (G ⟶ G), ∀ a b,
  φ (a * b) = φ b ≫ φ a ∧ (φ (a + b)).hom.hom = (φ a).hom.hom * (φ b).hom.hom

variable {G H} in
def kernel (f : G ⟶ H) : Set (Over.mk (specMap i) ⟶ G.X) := {P | P ≫ f.hom.hom = 1}

def Near (X : ℕ) : Prop := (∃ f : G ⟶ H, (kernel i f).Finite) → ∃ f : G ⟶ H, (kernel i f).encard ≤ X
end

variable {K : Ground} (X : ℕ) (A B : AbelianVariety K)

abbrev bar : Grp (Over (Spec (.of Algebraic))) :=
  (Over.pullback (specMap (algebraMap K Algebraic))).mapGrp.obj A.toGrp

abbrev Geo : Type := A.Point (algebraMap K Algebraic)

variable {A} in
def act (s : Algebraic ≃ₐ[K] Algebraic) (P : Geo A) : Geo A :=
  (Over.homMk (specMap (s : Algebraic →+* Algebraic)) (by
    simp only [Over.mk_hom, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)) :
    Over.mk (specMap (algebraMap K Algebraic)) ⟶ Over.mk (specMap (algebraMap K Algebraic))) ≫ P

variable {A B} in
def OnTorsion (n : ℕ) (φ : Geo A → Geo B) : Prop :=
  ∀ P Q, P ^ n = 1 → Q ^ n = 1 → φ (P * Q) = φ P * φ Q

def IsCM (x : Algebraic) : Prop :=
  ∃ y, ∀ e : Algebraic →+* ℂ, e y = starRingEnd ℂ (e x)

def IsogenyBounds : Prop :=
  Near (algebraMap K Algebraic) A.toGrp B.toGrp X ∧ Near (RingHom.id _) (bar A) (bar B) X

def Tate : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ n ≠ 0, ∀ φ : Geo A → Geo B, OnTorsion n φ →
  (∀ s P, P ^ n = 1 → φ (act s P) = act s (φ P)) →
    ∃ f : A.toGrp ⟶ B.toGrp, ∀ P : Geo A, P ^ n = 1 → P ≫ f.hom.hom = φ P ^ N

def Subgroups : Prop := ∀ n ≠ 0, ∀ H : Subgroup (Geo A),
  (∀ P ∈ H, P ^ n = 1 ∧ ∀ s, act s P ∈ H) →
    ∃ (N : ℕ) (u : A.toGrp ⟶ A.toGrp), 0 < N ∧ N ≤ X ∧
      (∀ P : Geo A, P ^ n = 1 → P ≫ u.hom.hom ∈ H) ∧
      (∀ P ∈ H, ∃ Q : Geo A, Q ^ n = 1 ∧ Q ≫ u.hom.hom = P ^ N) ∧
      (n.Prime → X < n → ∀ P ∈ H, P ≫ u.hom.hom = P)

def Image : Prop := ∀ n ≠ 0, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ φ : Geo A → Geo A, OnTorsion n φ →
  (∀ (u : A.toGrp ⟶ A.toGrp) (P : Geo A), P ^ n = 1 → φ (P ≫ u.hom.hom) = φ P ≫ u.hom.hom) →
    ∃ l : List (Algebraic ≃ₐ[K] Algebraic), ∀ P, P ^ n = 1 → φ P ^ N = (l.map (act · P)).prod

def TorsionOverCMCompositum : Prop :=
  {P : Geo A | IsOfFinOrder P ∧ ∀ s, (∀ x, IsCM x → s x = x) → act s P = P}.encard ≤ X ∧
    {P : A.Point (RingHom.id K) | IsOfFinOrder P}.encard ≤ X

def Constrained : Prop := A.dimension ≠ 0 → ∀ l : ℕ, l.Prime →
  (∀ s : Algebraic ≃ₐ[K] Algebraic, (∀ ζ, IsOfFinOrder ζ → s ζ = ζ) →
    ∃ k, ∀ P : Geo A, P ^ l = 1 → act (s ^ l ^ k) P = P) → l ≤ X

def Galois : Prop := ∀ g d (K : Ground) [NumberField K] (A B : AbelianVariety K),
  finrank ℚ K ≤ d → A.dimension ≤ g → B.dimension ≤ g →
    IsogenyBounds (bound g d) A B ∧ Tate (bound g d) A B ∧ Subgroups (bound g d) A ∧
    Image (bound g d) A ∧ TorsionOverCMCompositum (bound g d) A ∧ Constrained (bound g d) A

end AbelianUniformBounds

end
