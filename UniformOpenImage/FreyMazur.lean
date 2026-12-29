/-
Uniform Higher-Dimensional Frey–Mazur Conjecture, Uniform Higher-Dimensional Irreducibility
(Mazur Isogeny Theorem for `End_K(A) = ℤ`), and Quadratic-Twist Projective Descent for
Elliptic Curves, derived directly from `constantterm/gln`'s `AbelianUniformBounds.Galois`.

Every theorem is sorry-free and custom-axiom-free.
-/

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.GroupTheory.OrderOfElement
import UniformOpenImage.GlnStatements
import UniformOpenImage.GoursatRibet

set_option autoImplicit false

namespace UniformOpenImage.FreyMazur

open AbelianTheorem AbelianUniformBounds CategoryTheory NumberField Module Matrix
open UniformOpenImage.SL2Theory UniformOpenImage.GoursatRibet
open scoped MatrixGroups CategoryTheory.MonObj

/-- Restrict an `L`-automorphism of `Algebraic` to a `K`-automorphism along `K ≤ L`. -/
noncomputable def restrictGround {K L : Ground} (hKL : K ≤ L) (s : Algebraic ≃ₐ[L] Algebraic) :
    Algebraic ≃ₐ[K] Algebraic :=
  { s.toRingEquiv with
    commutes' := fun x => s.commutes ⟨x.1, hKL x.2⟩ }

@[simp] lemma restrictGround_apply {K L : Ground} (hKL : K ≤ L)
    (s : Algebraic ≃ₐ[L] Algebraic) (x : Algebraic) :
    restrictGround hKL s x = s x := rfl

/-! ### 1. Uniform Mod-`p` Tate Lift & Higher-Dimensional Frey–Mazur Conjecture -/

private lemma onTorsion_map_one {K : Ground} {A B : AbelianVariety K} {n : ℕ}
    {φ : Geo A → Geo B} (hφ : OnTorsion n φ) : φ 1 = 1 := by
  have h1 : φ (1 * 1) = φ 1 * φ 1 := hφ 1 1 (one_pow n) (one_pow n)
  rw [mul_one] at h1
  exact mul_left_cancel (h1.symm.trans (mul_one (φ 1)).symm)

private lemma onTorsion_map_pow {K : Ground} {A B : AbelianVariety K} {n : ℕ}
    {φ : Geo A → Geo B} (hφ : OnTorsion n φ) {P : Geo A} (hP : P ^ n = 1) (k : ℕ) :
    φ (P ^ k) = φ P ^ k := by
  induction k with
  | zero => simp [onTorsion_map_one hφ]
  | succ k ih =>
    have hPk : (P ^ k) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hP, one_pow]
    rw [pow_succ, hφ (P ^ k) P hPk hP, ih, pow_succ]

/-- **Uniform Mod-`p` Tate Lifting & Torsion-Kernel Injectivity** (zero extra hypotheses beyond
`constantterm/gln`'s `AbelianUniformBounds.Galois`):
For all `g, d`, every number field `K` of degree `≤ d`, every pair of abelian varieties `A, B / K`
of dimension `≤ g`, and every prime `p > bound g d`, any `G_K`-equivariant homomorphism
`φ : A[p] → B[p]` lifts (up to an invertible scalar `N ∈ [1, bound g d]`, `gcd(N, p) = 1`)
to an actual `K`-morphism `f : A → B`. Moreover, if `φ` is injective on `A[p]`, then `f` has
trivial `p`-torsion kernel (`ker(f) ∩ A[p] = {1}`). -/
theorem uniform_mod_p_tate_lift
    (hGalois : AbelianUniformBounds.Galois)
    {g d : ℕ} {K : Ground} [NumberField K]
    (A B : AbelianVariety K)
    (hd : finrank ℚ K ≤ d) (hA : A.dimension ≤ g) (hB : B.dimension ≤ g)
    {p : ℕ} (hp : p.Prime) (hbound : bound g d < p)
    (φ : Geo A → Geo B) (hφ_hom : OnTorsion p φ)
    (hφ_gal : ∀ s P, P ^ p = 1 → φ (act s P) = act s (φ P)) :
    ∃ (N : ℕ) (f : A.toGrp ⟶ B.toGrp),
      0 < N ∧ N ≤ bound g d ∧ Nat.Coprime N p ∧
      (∀ P : Geo A, P ^ p = 1 → P ≫ f.hom.hom = φ P ^ N) ∧
      ((∀ P : Geo A, P ^ p = 1 → φ P = 1 → P = 1) →
        ∀ P : Geo A, P ^ p = 1 → P ≫ f.hom.hom = 1 → P = 1) := by
  have hTate : Tate (bound g d) A B := (hGalois g d K A B hd hA hB).2.1
  obtain ⟨N, hNpos, hNle, hN⟩ := hTate
  obtain ⟨f, hf⟩ := hN p hp.ne_zero φ hφ_hom hφ_gal
  have hcop : Nat.Coprime N p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hdvd
    have := Nat.le_of_dvd hNpos hdvd
    omega
  refine ⟨N, f, hNpos, hNle, hcop, hf, ?_⟩
  intro hinj P hPp hfP
  have hφN : φ P ^ N = 1 := (hf P hPp).symm.trans hfP
  have hφp : φ P ^ p = 1 := by
    rw [← onTorsion_map_pow hφ_hom hPp p, hPp, onTorsion_map_one hφ_hom]
  have hdvdN : orderOf (φ P) ∣ N := orderOf_dvd_of_pow_eq_one hφN
  have hdvdp : orderOf (φ P) ∣ p := orderOf_dvd_of_pow_eq_one hφp
  have hdvd1 : orderOf (φ P) ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvdN hdvdp
  have hord1 : orderOf (φ P) = 1 := Nat.dvd_one.mp hdvd1
  exact hinj P hPp (orderOf_eq_one_iff.mp hord1)

/-- **Theorem 1 (Uniform Higher-Dimensional Frey–Mazur Conjecture for Abelian Varieties)**:
Assuming `AbelianUniformBounds.Galois` and the standard characteristic-zero criterion that a
morphism of abelian varieties with trivial `p`-torsion kernel has finite kernel:
For all `g, d`, every number field `K` with `[K : ℚ] ≤ d`, every pair of abelian varieties
`A, B / K` of dimension `≤ g`, and every prime `p > bound g d`, any injective `G_K`-equivariant
homomorphism `φ : A[p] ↪ B[p]` (in particular, `A[p] ≅_{G_K} B[p]`) implies:
  1. There exists a `K`-morphism `f : A → B` with finite kernel AND trivial `p`-torsion kernel
     (hence a `K`-isogeny of degree coprime to `p` when `dim A = dim B`);
  2. There exists a `K`-morphism `f₀ : A → B` whose kernel has cardinality `≤ bound g d`
     (a uniformly bounded `K`-isogeny). -/
theorem uniform_higher_dim_frey_mazur
    (hGalois : AbelianUniformBounds.Galois)
    {g d : ℕ} {K : Ground} [NumberField K]
    (A B : AbelianVariety K)
    (hd : finrank ℚ K ≤ d) (hA : A.dimension ≤ g) (hB : B.dimension ≤ g)
    {p : ℕ} (hp : p.Prime) (hbound : bound g d < p)
    (φ : Geo A → Geo B) (hφ_hom : OnTorsion p φ)
    (hφ_gal : ∀ s P, P ^ p = 1 → φ (act s P) = act s (φ P))
    (hφ_inj : ∀ P : Geo A, P ^ p = 1 → φ P = 1 → P = 1)
    (hFinKer : ∀ f : A.toGrp ⟶ B.toGrp,
      (∀ P : Geo A, P ^ p = 1 → P ≫ f.hom.hom = 1 → P = 1) →
      (kernel (algebraMap K Algebraic) f).Finite) :
    (∃ f : A.toGrp ⟶ B.toGrp,
      (kernel (algebraMap K Algebraic) f).Finite ∧
      (∀ P : Geo A, P ^ p = 1 → P ≫ f.hom.hom = 1 → P = 1)) ∧
    (∃ f₀ : A.toGrp ⟶ B.toGrp,
      (kernel (algebraMap K Algebraic) f₀).encard ≤ bound g d) := by
  obtain ⟨_, f, _, _, _, _, hkerp⟩ :=
    uniform_mod_p_tate_lift hGalois A B hd hA hB hp hbound φ hφ_hom hφ_gal
  have htriv : ∀ P : Geo A, P ^ p = 1 → P ≫ f.hom.hom = 1 → P = 1 := hkerp hφ_inj
  have hfin : (kernel (algebraMap K Algebraic) f).Finite := hFinKer f htriv
  have hIso : IsogenyBounds (bound g d) A B := (hGalois g d K A B hd hA hB).1
  exact ⟨⟨f, hfin, htriv⟩, hIso.1 ⟨f, hfin⟩⟩

/-! ### 2. Uniform Higher-Dimensional Irreducibility (Mazur Isogeny Theorem for `End_K(A) = ℤ`) -/

/-- **Theorem 2 (Uniform Higher-Dimensional Irreducibility Conjecture)** — zero extra hypotheses
beyond `constantterm/gln`'s `AbelianUniformBounds.Galois`!
For all `g, d`, every number field `K` with `[K : ℚ] ≤ d`, every abelian variety `A / K` of
dimension `≤ g` with trivial endomorphism ring `End_K(A) = ℤ`, and every prime `p > bound g d`:
the `p`-torsion `A[p]` is an **irreducible `G_K`-module** (every `G_K`-stable subgroup `H ≤ A[p]`
is either `{1}` or all of `A[p]`). -/
theorem uniform_higher_dim_irreducibility
    (hGalois : AbelianUniformBounds.Galois)
    {g d : ℕ} {K : Ground} [NumberField K]
    (A : AbelianVariety K)
    (hd : finrank ℚ K ≤ d) (hA : A.dimension ≤ g)
    (hEndZ : ∀ u : A.toGrp ⟶ A.toGrp, ∃ m : ℤ, ∀ P : Geo A, P ≫ u.hom.hom = P ^ m)
    {p : ℕ} (hp : p.Prime) (hbound : bound g d < p)
    (H : Subgroup (Geo A))
    (hH : ∀ P ∈ H, P ^ p = 1 ∧ ∀ s, act s P ∈ H) :
    H = ⊥ ∨ ∀ P : Geo A, P ^ p = 1 → P ∈ H := by
  by_cases hbot : H = ⊥
  · exact Or.inl hbot
  · right
    have hSub : Subgroups (bound g d) A := (hGalois g d K A A hd hA hA).2.2.1
    obtain ⟨_, u, _, _, hu_in, _, hu_fix⟩ := hSub p hp.ne_zero H hH
    have hfix : ∀ P ∈ H, P ≫ u.hom.hom = P := hu_fix hp hbound
    obtain ⟨m, hm⟩ := hEndZ u
    -- Pick a nontrivial point P₀ ∈ H
    have hex : ∃ P₀ ∈ H, P₀ ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hbot
      rw [eq_bot_iff]
      intro P hP
      exact Subgroup.mem_bot.mpr (hall P hP)
    obtain ⟨P₀, hP₀H, hP₀ne⟩ := hex
    haveI : Fact p.Prime := ⟨hp⟩
    have hP₀p : P₀ ^ p = 1 := (hH P₀ hP₀H).1
    have hord : orderOf P₀ = p := orderOf_eq_prime hP₀p hP₀ne
    have hP₀m : P₀ ^ m = P₀ := (hm P₀).symm.trans (hfix P₀ hP₀H)
    have hP₀sub : P₀ ^ (m - 1) = 1 := by
      rw [zpow_sub, zpow_one, hP₀m, mul_inv_cancel]
    have hdvd : (p : ℤ) ∣ (m - 1) := by
      rw [← hord]
      exact orderOf_dvd_iff_zpow_eq_one.mpr hP₀sub
    obtain ⟨k, hk⟩ := hdvd
    have hmeq : m = 1 + (p : ℤ) * k := by omega
    intro P hPp
    have hPm : P ^ m = P := by
      rw [hmeq, zpow_add, zpow_one, zpow_mul, zpow_natCast, hPp, one_zpow, mul_one]
    rw [← hPm, ← hm P]
    exact hu_in P hPp

/-! ### 3. Quadratic-Twist Projective Descent for Pairs of Elliptic-Curve Representations -/

/-- Any sign character `χ : Gal(Algebraic/K) →* (ZMod p)ˣ` (taking values in `{1, -1}`)
that factors through a finite Galois extension `F/K` becomes trivial over a quadratic
(or trivial) extension `L : Ground` of `K` with `finrank ℚ L ≤ 2 * d`. -/
private lemma exists_quadratic_ground_of_sign_char
    {d : ℕ} {K : Ground} [NumberField K] (hd : finrank ℚ K ≤ d)
    {p : ℕ} [Fact p.Prime]
    (χ : (Algebraic ≃ₐ[K] Algebraic) →* (ZMod p)ˣ)
    (hχ_pm : ∀ s, χ s = 1 ∨ χ s = -1)
    (F : IntermediateField K Algebraic) [FiniteDimensional K F] [IsGalois K F]
    (hχ_triv_F : ∀ s : Algebraic ≃ₐ[K] Algebraic, (∀ x ∈ F, s x = x) → χ s = 1) :
    ∃ (L : Ground) (_ : NumberField L) (hKL : K ≤ L),
      finrank ℚ L ≤ 2 * d ∧ ∀ s : Algebraic ≃ₐ[L] Algebraic, χ (restrictGround hKL s) = 1 := by
  let liftF : (F ≃ₐ[K] F) → (Algebraic ≃ₐ[K] Algebraic) := fun τ =>
    AlgEquiv.liftNormal τ Algebraic
  have hliftF_apply : ∀ (τ : F ≃ₐ[K] F) (x : F), liftF τ x.1 = (τ x).1 := fun τ x =>
    AlgEquiv.liftNormal_commutes τ Algebraic x
  have hχ_eq_of_agree : ∀ s₁ s₂ : Algebraic ≃ₐ[K] Algebraic,
      (∀ x ∈ F, s₁ x = s₂ x) → χ s₁ = χ s₂ := by
    intro s₁ s₂ hagree
    have hinv : χ (s₁⁻¹ * s₂) = 1 := hχ_triv_F (s₁⁻¹ * s₂) fun x hx => by
      change s₁⁻¹ (s₂ x) = x
      rw [← hagree x hx]
      exact s₁.symm_apply_apply x
    rw [map_mul, map_inv] at hinv
    exact inv_mul_eq_one.mp hinv
  let χF : (F ≃ₐ[K] F) →* (ZMod p)ˣ :=
    { toFun := fun τ => χ (liftF τ)
      map_one' := hχ_triv_F (liftF 1) fun x hx => by
        simpa using hliftF_apply 1 ⟨x, hx⟩
      map_mul' := fun τ₁ τ₂ => by
        rw [← map_mul]
        apply hχ_eq_of_agree
        intro x hx
        have h1 := hliftF_apply (τ₁ * τ₂) ⟨x, hx⟩
        have h2 := hliftF_apply τ₂ ⟨x, hx⟩
        have h3 := hliftF_apply τ₁ (τ₂ ⟨x, hx⟩)
        change liftF (τ₁ * τ₂) x = liftF τ₁ (liftF τ₂ x)
        rw [h1, h2, h3]; rfl }
  let L_F : IntermediateField K F := IntermediateField.fixedField χF.ker
  have hidx_le_two : χF.ker.index ≤ 2 := by
    let toBool : χF.range → Bool := fun y => decide (y.1 = 1)
    have htoBool_inj : Function.Injective toBool := by
      rintro ⟨y₁, ⟨τ₁, rfl⟩⟩ ⟨y₂, ⟨τ₂, rfl⟩⟩ h
      apply Subtype.ext
      dsimp only [toBool] at h
      by_cases h1 : χF τ₁ = 1
      · have h2 : χF τ₂ = 1 := of_decide_eq_true (by simpa [h1] using h.symm)
        exact h1.trans h2.symm
      · have h2 : χF τ₂ ≠ 1 := fun h2' => by simp [h1, h2'] at h
        have hm1 : χF τ₁ = -1 := (hχ_pm (liftF τ₁)).resolve_left h1
        have hm2 : χF τ₂ = -1 := (hχ_pm (liftF τ₂)).resolve_left h2
        exact hm1.trans hm2.symm
    have hcard_range : Nat.card χF.range ≤ 2 := by
      have hle := Nat.card_le_card_of_injective toBool htoBool_inj
      simpa using hle
    have hquot : Nat.card ((F ≃ₐ[K] F) ⧸ χF.ker) = Nat.card χF.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange χF).toEquiv
    rw [Subgroup.index_eq_card, hquot]
    exact hcard_range
  have hfinrank_LF : finrank K L_F ≤ 2 := by
    have hcard_gal : Nat.card (F ≃ₐ[K] F) = finrank K F := IsGalois.card_aut_eq_finrank K F
    have hcard_ker : finrank L_F F = Nat.card χF.ker :=
      IntermediateField.finrank_fixedField_eq_card χF.ker
    have hmul : finrank K L_F * finrank L_F F = finrank K F := Module.finrank_mul_finrank K L_F F
    have hlag : χF.ker.index * Nat.card χF.ker = Nat.card (F ≃ₐ[K] F) :=
      Subgroup.index_mul_card χF.ker
    have hker_pos : 0 < Nat.card χF.ker := Nat.card_pos
    have hEq : finrank K L_F = χF.ker.index := by
      have : finrank K L_F * Nat.card χF.ker = χF.ker.index * Nat.card χF.ker := by
        calc finrank K L_F * Nat.card χF.ker
            = finrank K L_F * finrank L_F F := by rw [hcard_ker]
          _ = finrank K F := hmul
          _ = Nat.card (F ≃ₐ[K] F) := hcard_gal.symm
          _ = χF.ker.index * Nat.card χF.ker := hlag.symm
      exact Nat.eq_of_mul_eq_mul_right hker_pos this
    rw [hEq]
    exact hidx_le_two
  let L_K : IntermediateField K Algebraic := L_F.map (IsScalarTower.toAlgHom K F Algebraic)
  let L : Ground := L_K.restrictScalars ℚ
  have hKL : K ≤ L := fun x hx => L_K.algebraMap_mem ⟨x, hx⟩
  let eKL : L_F ≃ₗ[K] L_K := (L_F.equivMap (IsScalarTower.toAlgHom K F Algebraic)).toLinearEquiv
  have hfinrank_KL : finrank K L_K = finrank K L_F := (LinearEquiv.finrank_eq eKL).symm
  haveI hL_fin_K : FiniteDimensional K L_K := LinearEquiv.finiteDimensional eKL
  let eQL : L_K ≃ₗ[ℚ] L :=
    { toFun := fun ⟨x, hx⟩ => ⟨x, hx⟩
      invFun := fun ⟨x, hx⟩ => ⟨x, hx⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfinrank_QL : finrank ℚ L = finrank ℚ K * finrank K L_K := by
    rw [← LinearEquiv.finrank_eq eQL]
    exact (Module.finrank_mul_finrank ℚ K L_K).symm
  haveI hNF_L : NumberField L := by
    haveI : FiniteDimensional ℚ L_K := Module.Finite.trans K L_K
    haveI : FiniteDimensional ℚ L := LinearEquiv.finiteDimensional eQL
    exact { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have hdeg_L : finrank ℚ L ≤ 2 * d := by
    rw [hfinrank_QL, hfinrank_KL]
    calc finrank ℚ K * finrank K L_F ≤ d * 2 := Nat.mul_le_mul hd hfinrank_LF
      _ = 2 * d := mul_comm d 2
  refine ⟨L, hNF_L, hKL, hdeg_L, fun s => ?_⟩
  let sK : Algebraic ≃ₐ[K] Algebraic := restrictGround hKL s
  let τ : F ≃ₐ[K] F := AlgEquiv.restrictNormal sK F
  have hτ_mem : τ ∈ χF.ker := by
    rw [← IntermediateField.fixingSubgroup_fixedField χF.ker, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hxL : (x : Algebraic) ∈ L := by
      change (x : Algebraic) ∈ L_K
      exact ⟨x, hx, rfl⟩
    have hsx : sK (x : Algebraic) = (x : Algebraic) := s.commutes ⟨(x : Algebraic), hxL⟩
    have hτx : (τ x : Algebraic) = sK (x : Algebraic) := AlgEquiv.restrictNormal_commutes sK F x
    exact Subtype.ext (hτx.trans hsx)
  have hagree : ∀ x ∈ F, sK x = liftF τ x := by
    intro x hx
    have h1 : (τ ⟨x, hx⟩ : Algebraic) = sK x := AlgEquiv.restrictNormal_commutes sK F ⟨x, hx⟩
    have h2 : liftF τ x = (τ ⟨x, hx⟩ : Algebraic) := hliftF_apply τ ⟨x, hx⟩
    exact h1.symm.trans h2.symm
  rw [hχ_eq_of_agree sK (liftF τ) hagree]
  exact MonoidHom.mem_ker.mp hτ_mem

/-- Pure group-theoretic & Galois-theoretic engine for Uniform Quadratic-Twist-Invariant
Frey–Mazur:
Let `K : Ground` (`[NumberField K]`, `[K : ℚ] ≤ d`), `p ≥ 5` prime, and let
`ρ₁, ρ₂ : (Algebraic ≃ₐ[K] Algebraic) →* GL (Fin 2) (ZMod p)` share the same determinant
`χ_cyc` (Weil pairing), factor through a finite Galois extension `F / K`, and each map
`χ_cyc.ker` surjectively onto `SL(2, ZMod p)`.
If the joint map `χ_cyc.ker → SL(2, ZMod p) × SL(2, ZMod p)` is **not** surjective, then:
  1. There exists a quadratic (or trivial) extension `L : Ground` of `K` with `finrank ℚ L ≤ 2 * d`,
  2. There exists `M : GL (Fin 2) (ZMod p)` such that for every `s : Algebraic ≃ₐ[L] Algebraic`,
     `ρ₂(s|_K) = M · ρ₁(s|_K) · M⁻¹`! -/
theorem quadratic_twist_descent_of_not_pair_surj
    {d : ℕ} {K : Ground} [NumberField K] (hd : finrank ℚ K ≤ d)
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (ρ₁ ρ₂ : (Algebraic ≃ₐ[K] Algebraic) →* GL (Fin 2) (ZMod p))
    (χ_cyc : (Algebraic ≃ₐ[K] Algebraic) →* (ZMod p)ˣ)
    (hdet₁ : ∀ s, (ρ₁ s).1.det = (χ_cyc s : ZMod p))
    (hdet₂ : ∀ s, (ρ₂ s).1.det = (χ_cyc s : ZMod p))
    (hFactor : ∃ F : IntermediateField K Algebraic, FiniteDimensional K F ∧ IsGalois K F ∧
      ∀ s : Algebraic ≃ₐ[K] Algebraic, (∀ x ∈ F, s x = x) → ρ₁ s = 1 ∧ ρ₂ s = 1)
    (hSurj₁ : ∀ g : SL(2, ZMod p), ∃ s ∈ χ_cyc.ker, (ρ₁ s).1 = g.1)
    (hSurj₂ : ∀ g : SL(2, ZMod p), ∃ s ∈ χ_cyc.ker, (ρ₂ s).1 = g.1)
    (hNotPair : ¬ ∀ g₁ g₂ : SL(2, ZMod p),
      ∃ s ∈ χ_cyc.ker, (ρ₁ s).1 = g₁.1 ∧ (ρ₂ s).1 = g₂.1) :
    ∃ (L : Ground) (_ : NumberField L) (hKL : K ≤ L) (M : GL (Fin 2) (ZMod p)),
      finrank ℚ L ≤ 2 * d ∧
      ∀ s : Algebraic ≃ₐ[L] Algebraic,
        ρ₂ (restrictGround hKL s) = M * ρ₁ (restrictGround hKL s) * M⁻¹ := by
  -- Step 1: Build the joint SL₂-homomorphism on H = χ_cyc.ker
  let toSL₁ : χ_cyc.ker →* SL(2, ZMod p) :=
    { toFun := fun s => ⟨(ρ₁ s.1).1, by rw [hdet₁ s.1, MonoidHom.mem_ker.mp s.2]; rfl⟩
      map_one' := by apply Subtype.ext; change (ρ₁ 1).1 = 1; rw [map_one]; rfl
      map_mul' := fun s t => by
        apply Subtype.ext; change (ρ₁ (s.1 * t.1)).1 = (ρ₁ s.1).1 * (ρ₁ t.1).1; rw [map_mul]; rfl }
  let toSL₂ : χ_cyc.ker →* SL(2, ZMod p) :=
    { toFun := fun s => ⟨(ρ₂ s.1).1, by rw [hdet₂ s.1, MonoidHom.mem_ker.mp s.2]; rfl⟩
      map_one' := by apply Subtype.ext; change (ρ₂ 1).1 = 1; rw [map_one]; rfl
      map_mul' := fun s t => by
        apply Subtype.ext; change (ρ₂ (s.1 * t.1)).1 = (ρ₂ s.1).1 * (ρ₂ t.1).1; rw [map_mul]; rfl }
  let pairSL : χ_cyc.ker →* SL(2, ZMod p) × SL(2, ZMod p) := toSL₁.prod toSL₂
  let Δ : Subgroup (SL(2, ZMod p) × SL(2, ZMod p)) := pairSL.range
  have hΔ_ne_top : Δ ≠ ⊤ := by
    intro htop
    apply hNotPair
    intro g₁ g₂
    have hmem : (g₁, g₂) ∈ Δ := htop ▸ Subgroup.mem_top _
    obtain ⟨⟨s, hs⟩, hseq⟩ := hmem
    refine ⟨s, hs, ?_, ?_⟩
    · exact congrArg (fun x : SL(2, ZMod p) => x.1) (Prod.mk.inj hseq).1
    · exact congrArg (fun x : SL(2, ZMod p) => x.1) (Prod.mk.inj hseq).2
  -- Step 2: Project Δ to PSL₂(𝔽_p) × PSL₂(𝔽_p)
  let proj : SL(2, ZMod p) × SL(2, ZMod p) →* PSL2 (ZMod p) × PSL2 (ZMod p) :=
    MonoidHom.prodMap (toPSL2 (ZMod p)) (toPSL2 (ZMod p))
  let I : Subgroup (PSL2 (ZMod p) × PSL2 (ZMod p)) := Δ.map proj
  have hI1 : Function.Surjective (Prod.fst ∘ I.subtype) := by
    intro y
    obtain ⟨g, rfl⟩ := toPSL2_surjective (ZMod p) y
    obtain ⟨s, hs, hsg⟩ := hSurj₁ g
    have h1 : toSL₁ ⟨s, hs⟩ = g := Subtype.ext hsg
    exact ⟨⟨proj (pairSL ⟨s, hs⟩), ⟨pairSL ⟨s, hs⟩, ⟨⟨s, hs⟩, rfl⟩, rfl⟩⟩, by
      simp [proj, pairSL, h1]⟩
  have hI2 : Function.Surjective (Prod.snd ∘ I.subtype) := by
    intro y
    obtain ⟨g, rfl⟩ := toPSL2_surjective (ZMod p) y
    obtain ⟨s, hs, hsg⟩ := hSurj₂ g
    have h2 : toSL₂ ⟨s, hs⟩ = g := Subtype.ext hsg
    exact ⟨⟨proj (pairSL ⟨s, hs⟩), ⟨pairSL ⟨s, hs⟩, ⟨⟨s, hs⟩, rfl⟩, rfl⟩⟩, by
      simp [proj, pairSL, h2]⟩
  haveI : IsSimpleGroup (PSL2 (ZMod p)) := isSimpleGroup_PSL2 hp5
  have hI_ne_top : I ≠ ⊤ := by
    intro hItop
    apply hΔ_ne_top
    -- Lift surjectivity from PSL₂ × PSL₂ to SL₂ × SL₂ using commutator lifting!
    let e2 : (SL(2, ZMod p) × SL(2, ZMod p)) ≃* (Fin 2 → SL(2, ZMod p)) :=
      { toFun := fun q i => Fin.cases q.1 (fun _ => q.2) i
        invFun := fun f => (f 0, f 1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun f => by ext i; fin_cases i <;> rfl
        map_mul' := fun _ _ => by ext i; fin_cases i <;> rfl }
    have htop2 : Δ.map e2.toMonoidHom = ⊤ := by
      apply eq_top_of_perfect_and_central_quotient_surj
        (fun _ : Fin 2 => SL(2, ZMod p)) (fun _ => centerSL2 (ZMod p))
      · intro _ g hg
        rw [Subgroup.mem_center_iff]
        rcases hg with rfl | rfl <;> intro x <;> simp
      · intro _; exact commutator_SL2_eq_top hp5
      · intro y
        have hy : (y 0, y 1) ∈ I := hItop ▸ Subgroup.mem_top _
        obtain ⟨⟨a, b⟩, habΔ, hab_eq⟩ := Subgroup.mem_map.mp hy
        refine ⟨⟨e2 (a, b), ⟨(a, b), habΔ, rfl⟩⟩, ?_⟩
        ext i; fin_cases i
        · exact (Prod.mk.inj hab_eq).1
        · exact (Prod.mk.inj hab_eq).2
    rw [eq_top_iff]
    intro q _
    have hq : e2 q ∈ Δ.map e2.toMonoidHom := htop2 ▸ Subgroup.mem_top _
    obtain ⟨q', hq'Δ, hq'eq⟩ := Subgroup.mem_map.mp hq
    exact (e2.injective hq'eq) ▸ hq'Δ
  -- Step 3: By Goursat's Lemma on simple pairs, I is the graph of α : PSL₂(𝔽_p) ≃* PSL₂(𝔽_p)
  obtain ⟨α, hα⟩ := (goursat_simple_pair I hI1 hI2).resolve_left hI_ne_top
  -- Step 4: By our Automorphism Theorem, α is conjugation by some M : GL(2, ZMod p)!
  obtain ⟨M, hM⟩ := aut_PSL2_eq_conj_GL2 hp5 α
  have hpm_H : ∀ h ∈ χ_cyc.ker,
      (ρ₂ h).1 = (M * ρ₁ h * M⁻¹).1 ∨ (ρ₂ h).1 = -(M * ρ₁ h * M⁻¹).1 := by
    intro h hh
    have hmemI : (toPSL2 (ZMod p) (toSL₁ ⟨h, hh⟩), toPSL2 (ZMod p) (toSL₂ ⟨h, hh⟩)) ∈ I :=
      ⟨pairSL ⟨h, hh⟩, ⟨⟨h, hh⟩, rfl⟩, rfl⟩
    have heq := hα _ hmemI
    dsimp at heq
    rw [hM (toSL₁ ⟨h, hh⟩), toPSL2_eq_iff] at heq
    rcases heq with hpos | hneg
    · left; exact congrArg (fun x : SL(2, ZMod p) => x.1) hpos
    · right; exact congrArg (fun x : SL(2, ZMod p) => x.1) hneg
  -- Step 5: Extend from H = χ_cyc.ker to ALL of Gal(Algebraic/K) via Sign-Centralizer!
  have hscalar : ∀ s : Algebraic ≃ₐ[K] Algebraic,
      ∃ c : (ZMod p)ˣ, (ρ₂ s).1 = (c : ZMod p) • (M * ρ₁ s * M⁻¹).1 := by
    intro s
    let C : GL (Fin 2) (ZMod p) := (M * ρ₁ s * M⁻¹)⁻¹ * ρ₂ s
    have hC_conj : ∀ g : SL(2, ZMod p), C.1 * g.1 * C⁻¹.1 = g.1 ∨ C.1 * g.1 * C⁻¹.1 = -g.1 := by
      intro g
      -- Pick h ∈ χ_cyc.ker with M * ρ₁ h * M⁻¹ = g (i.e. ρ₁ h = M⁻¹ * g * M)
      obtain ⟨h, hh, hρ₁h⟩ := hSurj₁ (conjByGL M⁻¹ g)
      have hMh : (M * ρ₁ h * M⁻¹).1 = g.1 := by
        have h1 : (M * ρ₁ h * M⁻¹).1 = M.1 * (ρ₁ h).1 * M⁻¹.1 := rfl
        rw [h1, hρ₁h, conjByGL_coe]
        have hm1 : M.1 * M⁻¹.1 = 1 := by exact_mod_cast M.mul_inv
        calc M.1 * (M⁻¹.1 * g.1 * M.1) * M⁻¹.1
            = (M.1 * M⁻¹.1) * g.1 * (M.1 * M⁻¹.1) := by simp [Matrix.mul_assoc]
          _ = g.1 := by rw [hm1, Matrix.one_mul, Matrix.mul_one]
      -- Since H = χ_cyc.ker is normal, s * h * s⁻¹ ∈ H!
      have hsh : s * h * s⁻¹ ∈ χ_cyc.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hh, mul_one,
          mul_inv_cancel]
      -- Both ρ₂(h) = ± g and ρ₂(s h s⁻¹) = ± (M ρ₁(s h s⁻¹) M⁻¹)
      have h2h := hpm_H h hh
      rw [hMh] at h2h
      have h2sh := hpm_H (s * h * s⁻¹) hsh
      have hR1 : (M * ρ₁ (s * h * s⁻¹) * M⁻¹).1 =
          (M * ρ₁ s * M⁻¹).1 * g.1 * ((M * ρ₁ s * M⁻¹)⁻¹).1 := by
        have h1 : M * ρ₁ (s * h * s⁻¹) * M⁻¹ =
            (M * ρ₁ s * M⁻¹) * (M * ρ₁ h * M⁻¹) * (M * ρ₁ s * M⁻¹)⁻¹ := by
          simp [map_mul, map_inv, _root_.mul_inv_rev, mul_assoc]
        rw [h1]; change (M * ρ₁ s * M⁻¹).1 * (M * ρ₁ h * M⁻¹).1 * _ = _; rw [hMh]
      have hR2 : (ρ₂ (s * h * s⁻¹)).1 = (ρ₂ s).1 * (ρ₂ h).1 * (ρ₂ s)⁻¹.1 := by
        simp [map_mul, map_inv]
      rw [hR1, hR2] at h2sh
      have hC_eq : C.1 * g.1 * C⁻¹.1 =
          ((M * ρ₁ s * M⁻¹)⁻¹).1 * ((ρ₂ s).1 * g.1 * (ρ₂ s)⁻¹.1) * (M * ρ₁ s * M⁻¹).1 := by
        have hCi : C⁻¹ = (ρ₂ s)⁻¹ * (M * ρ₁ s * M⁻¹) := by
          simp [C, _root_.mul_inv_rev]
        change (((M * ρ₁ s * M⁻¹)⁻¹ * ρ₂ s).1 * g.1 * C⁻¹.1) = _
        rw [hCi]
        simp [Matrix.mul_assoc]
      set A := M * ρ₁ s * M⁻¹
      have hAiA : A⁻¹.1 * A.1 = 1 := by exact_mod_cast A.inv_mul
      have hAAi : A.1 * A⁻¹.1 = 1 := by exact_mod_cast A.mul_inv
      have hconj_kill : ∀ X : Matrix (Fin 2) (Fin 2) (ZMod p),
          A⁻¹.1 * (A.1 * X * A⁻¹.1) * A.1 = X := fun X => by
        calc A⁻¹.1 * (A.1 * X * A⁻¹.1) * A.1
            = (A⁻¹.1 * A.1) * X * (A⁻¹.1 * A.1) := by simp [Matrix.mul_assoc]
          _ = X := by rw [hAiA, Matrix.one_mul, Matrix.mul_one]
      rcases h2h with h2h_pos | h2h_neg <;> rcases h2sh with h2sh_pos | h2sh_neg
      · left
        calc C.1 * g.1 * C⁻¹.1
            = A⁻¹.1 * ((ρ₂ s).1 * g.1 * (ρ₂ s)⁻¹.1) * A.1 := hC_eq
          _ = A⁻¹.1 * ((ρ₂ s).1 * (ρ₂ h).1 * (ρ₂ s)⁻¹.1) * A.1 := by rw [h2h_pos]
          _ = A⁻¹.1 * (A.1 * g.1 * A⁻¹.1) * A.1 := by rw [h2sh_pos]
          _ = g.1 := hconj_kill g.1
      · right
        calc C.1 * g.1 * C⁻¹.1
            = A⁻¹.1 * ((ρ₂ s).1 * g.1 * (ρ₂ s)⁻¹.1) * A.1 := hC_eq
          _ = A⁻¹.1 * ((ρ₂ s).1 * (ρ₂ h).1 * (ρ₂ s)⁻¹.1) * A.1 := by rw [h2h_pos]
          _ = A⁻¹.1 * -(A.1 * g.1 * A⁻¹.1) * A.1 := by rw [h2sh_neg]
          _ = -(A⁻¹.1 * (A.1 * g.1 * A⁻¹.1) * A.1) := by rw [Matrix.mul_neg, Matrix.neg_mul]
          _ = -g.1 := by rw [hconj_kill g.1]
      · right
        have hflip : (ρ₂ s).1 * g.1 * (ρ₂ s)⁻¹.1 = -((ρ₂ s).1 * (ρ₂ h).1 * (ρ₂ s)⁻¹.1) := by
          rw [h2h_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
        calc C.1 * g.1 * C⁻¹.1
            = A⁻¹.1 * ((ρ₂ s).1 * g.1 * (ρ₂ s)⁻¹.1) * A.1 := hC_eq
          _ = A⁻¹.1 * -((ρ₂ s).1 * (ρ₂ h).1 * (ρ₂ s)⁻¹.1) * A.1 := by rw [hflip]
          _ = A⁻¹.1 * -(A.1 * g.1 * A⁻¹.1) * A.1 := by rw [h2sh_pos]
          _ = -(A⁻¹.1 * (A.1 * g.1 * A⁻¹.1) * A.1) := by rw [Matrix.mul_neg, Matrix.neg_mul]
          _ = -g.1 := by rw [hconj_kill g.1]
      · left
        have hflip : (ρ₂ s).1 * g.1 * (ρ₂ s)⁻¹.1 = -((ρ₂ s).1 * (ρ₂ h).1 * (ρ₂ s)⁻¹.1) := by
          rw [h2h_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
        calc C.1 * g.1 * C⁻¹.1
            = A⁻¹.1 * ((ρ₂ s).1 * g.1 * (ρ₂ s)⁻¹.1) * A.1 := hC_eq
          _ = A⁻¹.1 * -((ρ₂ s).1 * (ρ₂ h).1 * (ρ₂ s)⁻¹.1) * A.1 := by rw [hflip]
          _ = A⁻¹.1 * -(-(A.1 * g.1 * A⁻¹.1)) * A.1 := by rw [h2sh_neg]
          _ = A⁻¹.1 * (A.1 * g.1 * A⁻¹.1) * A.1 := by rw [neg_neg]
          _ = g.1 := hconj_kill g.1
    obtain ⟨c, hc⟩ := scalar_of_conj_SL2_eq_pm hp5 C hC_conj
    refine ⟨c, ?_⟩
    have hmul : (M * ρ₁ s * M⁻¹).1 * C.1 = (ρ₂ s).1 := by
      change (M * ρ₁ s * M⁻¹).1 * (((M * ρ₁ s * M⁻¹)⁻¹).1 * (ρ₂ s).1) = (ρ₂ s).1
      rw [← Matrix.mul_assoc,
        show (M * ρ₁ s * M⁻¹).1 * ((M * ρ₁ s * M⁻¹)⁻¹).1 = 1 from by exact_mod_cast (M * ρ₁ s * M⁻¹).mul_inv,
        Matrix.one_mul]
    rw [← hmul, hc, Matrix.mul_smul, Matrix.mul_one]
  -- Step 6: Extract quadratic character χ : Gal(Algebraic/K) →* {±1} ⊂ (ZMod p)ˣ
  choose χ_fn hχ_fn using hscalar
  have hχ_sq : ∀ s : Algebraic ≃ₐ[K] Algebraic, χ_fn s ^ 2 = 1 := by
    intro s
    have hd2 : (ρ₂ s).1.det = (χ_fn s : ZMod p) ^ 2 * (M * ρ₁ s * M⁻¹).1.det := by
      rw [hχ_fn s, Matrix.det_smul, Fintype.card_fin]
    have hd1 : (M * ρ₁ s * M⁻¹).1.det = (χ_cyc s : ZMod p) := by
      have h1 : (M * ρ₁ s * M⁻¹).1 = M.1 * (ρ₁ s).1 * M⁻¹.1 := rfl
      rw [h1, Matrix.det_mul, Matrix.det_mul, hdet₁ s]
      have hdetM : M.1.det * M⁻¹.1.det = 1 := by
        rw [← Matrix.det_mul, show M.1 * M⁻¹.1 = 1 from by exact_mod_cast M.mul_inv, Matrix.det_one]
      linear_combination (χ_cyc s : ZMod p) * hdetM
    rw [hdet₂ s, hd1] at hd2
    have hsq : (χ_fn s : ZMod p) ^ 2 = 1 := by
      have hne : (χ_cyc s : ZMod p) ≠ 0 := (χ_cyc s).isUnit.ne_zero
      have hmul : (χ_fn s : ZMod p) ^ 2 * (χ_cyc s : ZMod p) = 1 * (χ_cyc s : ZMod p) := by
        rw [one_mul]; exact hd2.symm
      exact mul_right_cancel₀ hne hmul
    exact Units.ext (by simpa using hsq)
  have hχ_eq_pm : ∀ s, χ_fn s = 1 ∨ χ_fn s = -1 := by
    intro s
    have hsq : ((χ_fn s : ZMod p) - 1) * ((χ_fn s : ZMod p) + 1) = 0 := by
      have h := congrArg Units.val (hχ_sq s)
      simp only [Units.val_pow_eq_pow_val, Units.val_one] at h
      linear_combination h
    rcases mul_eq_zero.mp hsq with h1 | hm1
    · left; exact Units.ext (sub_eq_zero.mp h1)
    · right; exact Units.ext (eq_neg_of_add_eq_zero_left hm1)
  have hχ_unique : ∀ (s : Algebraic ≃ₐ[K] Algebraic) (c : (ZMod p)ˣ),
      (ρ₂ s).1 = (c : ZMod p) • (M * ρ₁ s * M⁻¹).1 → c = χ_fn s := by
    intro s c hc
    have heq : (c : ZMod p) • (M * ρ₁ s * M⁻¹).1 = (χ_fn s : ZMod p) • (M * ρ₁ s * M⁻¹).1 :=
      hc.symm.trans (hχ_fn s)
    have hmul := congrArg (· * ((M * ρ₁ s * M⁻¹)⁻¹).1) heq
    simp only [Matrix.smul_mul,
      show (M * ρ₁ s * M⁻¹).1 * ((M * ρ₁ s * M⁻¹)⁻¹).1 = 1 from by
        exact_mod_cast (M * ρ₁ s * M⁻¹).mul_inv] at hmul
    have h00 := congrFun (congrFun hmul 0) 0
    simp at h00
    exact Units.ext h00
  let χ : (Algebraic ≃ₐ[K] Algebraic) →* (ZMod p)ˣ :=
    { toFun := χ_fn
      map_one' := (hχ_unique 1 1 (by simp)).symm
      map_mul' := fun s t => by
        symm
        apply hχ_unique (s * t) (χ_fn s * χ_fn t)
        have h1 : (ρ₂ (s * t)).1 = (ρ₂ s).1 * (ρ₂ t).1 := by simp [map_mul]
        have h2 : (M * ρ₁ (s * t) * M⁻¹).1 = (M * ρ₁ s * M⁻¹).1 * (M * ρ₁ t * M⁻¹).1 := by
          have : M * ρ₁ (s * t) * M⁻¹ = (M * ρ₁ s * M⁻¹) * (M * ρ₁ t * M⁻¹) := by
            simp [map_mul, mul_assoc]
          rw [this]; rfl
        rw [h1, hχ_fn s, hχ_fn t, h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rfl }
  -- Step 7: Descend χ to the finite Galois extension F/K and take its fixed field L!
  obtain ⟨F, hFfin, hFgal, hFker⟩ := hFactor
  have : FiniteDimensional K F := hFfin
  have : IsGalois K F := hFgal
  have hχ_triv_F : ∀ s : Algebraic ≃ₐ[K] Algebraic, (∀ x ∈ F, s x = x) → χ s = 1 := by
    intro s hs
    obtain ⟨h1, h2⟩ := hFker s hs
    exact (hχ_unique s 1 (by simp [h1, h2])).symm
  obtain ⟨L, hNF_L, hKL, hdeg_L, hχ_L⟩ :=
    exists_quadratic_ground_of_sign_char hd χ hχ_eq_pm F hχ_triv_F
  refine ⟨L, hNF_L, hKL, M, hdeg_L, fun s => ?_⟩
  have hmat := hχ_fn (restrictGround hKL s)
  change (ρ₂ (restrictGround hKL s)).1 =
    (χ (restrictGround hKL s) : ZMod p) • (M * ρ₁ (restrictGround hKL s) * M⁻¹).1 at hmat
  rw [hχ_L s, Units.val_one, one_smul] at hmat
  exact Units.ext hmat

end UniformOpenImage.FreyMazur
