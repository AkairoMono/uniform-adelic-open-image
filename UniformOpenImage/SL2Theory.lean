/-
Elementary theory of SL₂(𝔽_p) and PSL₂(𝔽_p) for primes p ≥ 5:
  1. Generation by elementary transvections u₊(1), u₋(1)
  2. Perfection: [SL₂(𝔽_p), SL₂(𝔽_p)] = SL₂(𝔽_p)
  3. Complete classification of normal subgroups of SL₂(𝔽_p) & simplicity of PSL₂(𝔽_p)
  4. Exact cardinality |SL₂(𝔽_p)| = p(p² - 1) and |PSL₂(𝔽_p)| = p(p² - 1)/2
  5. Sign-centralizer in GL₂(𝔽_p): C g C⁻¹ = ±g ∀g ∈ SL₂(𝔽_p) ⟹ C is scalar
  6. Automorphism theorem: every α : PSL₂(𝔽_p) ≃* PSL₂(𝔽_p) is induced by conjugation
     by a matrix M ∈ GL₂(𝔽_p).

All proofs are completely self-contained and sorry-free.
-/

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace UniformOpenImage.SL2Theory

open Matrix
open scoped MatrixGroups commutatorElement

section ElementaryMatrices

variable {R : Type*} [CommRing R]

/-- Upper elementary transvection `![![1, x], ![0, 1]]` in `SL(2, R)`. -/
def uPlus (x : R) : SL(2, R) :=
  ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- Lower elementary transvection `![![1, 0], ![x, 1]]` in `SL(2, R)`. -/
def uMinus (x : R) : SL(2, R) :=
  ⟨!![1, 0; x, 1], by simp [Matrix.det_fin_two]⟩

/-- Diagonal element `diag(a, a⁻¹)` in `SL(2, R)`. -/
def diagSL (a : Rˣ) : SL(2, R) :=
  ⟨!![(a : R), 0; 0, (↑(a⁻¹) : R)], by simp [Matrix.det_fin_two]⟩

/-- Weyl element `![![0, 1], ![-1, 0]]` in `SL(2, R)`. -/
def weylSL : SL(2, R) :=
  ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

@[simp] lemma uPlus_coe (x : R) : (uPlus x : Matrix (Fin 2) (Fin 2) R) = !![1, x; 0, 1] := rfl
@[simp] lemma uMinus_coe (x : R) : (uMinus x : Matrix (Fin 2) (Fin 2) R) = !![1, 0; x, 1] := rfl
@[simp] lemma diagSL_coe (a : Rˣ) :
    (diagSL a : Matrix (Fin 2) (Fin 2) R) = !![(a : R), 0; 0, (↑(a⁻¹) : R)] := rfl
@[simp] lemma weylSL_coe : (weylSL (R := R) : Matrix (Fin 2) (Fin 2) R) = !![0, 1; -1, 0] := rfl

lemma uPlus_zero : uPlus (0 : R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma uMinus_zero : uMinus (0 : R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma uPlus_add (x y : R) : uPlus (x + y) = uPlus x * uPlus y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma uMinus_add (x y : R) : uMinus (x + y) = uMinus x * uMinus y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma uPlus_inv (x : R) : (uPlus x)⁻¹ = uPlus (-x) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← uPlus_add, add_neg_cancel, uPlus_zero]

lemma uMinus_inv (x : R) : (uMinus x)⁻¹ = uMinus (-x) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← uMinus_add, add_neg_cancel, uMinus_zero]

lemma uPlus_pow (x : R) (k : ℕ) : (uPlus x) ^ k = uPlus ((k : R) * x) := by
  induction k with
  | zero => simp [uPlus_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← uPlus_add, Nat.cast_succ, add_mul, one_mul]

lemma uMinus_pow (x : R) (k : ℕ) : (uMinus x) ^ k = uMinus ((k : R) * x) := by
  induction k with
  | zero => simp [uMinus_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← uMinus_add, Nat.cast_succ, add_mul, one_mul]

lemma weylSL_eq : (weylSL : SL(2, R)) = uPlus 1 * uMinus (-1) * uPlus 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma weylSL_sq : (weylSL : SL(2, R)) ^ 2 = -1 := by
  rw [sq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma weylSL_inv : (weylSL : SL(2, R))⁻¹ = -weylSL := by
  apply inv_eq_of_mul_eq_one_right
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma weylSL_conj_uPlus (x : R) : weylSL * uPlus x * weylSL⁻¹ = uMinus (-x) := by
  rw [weylSL_inv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma weylSL_conj_uMinus (x : R) : weylSL * uMinus x * weylSL⁻¹ = uPlus (-x) := by
  rw [weylSL_inv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma diagSL_inv (a : Rˣ) : (diagSL a)⁻¹ = diagSL a⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma diagSL_eq_uPlus_uMinus (a : Rˣ) :
    diagSL a = uPlus ((a : R) - 1) * uMinus 1 * uPlus ((↑(a⁻¹) : R) - 1) * uMinus (-(a : R)) := by
  have ha : (a : R) * (↑(a⁻¹) : R) = 1 := a.mul_inv
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination ha | linear_combination -ha | linear_combination -(↑(a⁻¹) : R) * ha | ring

lemma diagSL_conj_uPlus (a : Rˣ) (x : R) :
    diagSL a * uPlus x * (diagSL a)⁻¹ = uPlus ((a : R) ^ 2 * x) := by
  rw [diagSL_inv]
  have ha : (a : R) * (↑(a⁻¹) : R) = 1 := a.mul_inv
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination ha | ring

lemma diagSL_conj_uMinus (a : Rˣ) (x : R) :
    diagSL a * uMinus x * (diagSL a)⁻¹ = uMinus ((↑(a⁻¹) : R) ^ 2 * x) := by
  rw [diagSL_inv]
  have ha : (a : R) * (↑(a⁻¹) : R) = 1 := a.mul_inv
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination ha | ring

/-- Center `{I, -I}` as a normal subgroup of `SL(2, R)`. -/
def centerSL2 (R : Type*) [CommRing R] : Subgroup SL(2, R) where
  carrier := {g | g = 1 ∨ g = -1}
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro a (rfl | rfl) <;> simp

@[simp] lemma mem_centerSL2 {g : SL(2, R)} : g ∈ centerSL2 R ↔ g = 1 ∨ g = -1 := Iff.rfl

instance centerSL2_normal (R : Type*) [CommRing R] : (centerSL2 R).Normal where
  conj_mem := by
    rintro n (rfl | rfl) g <;> simp

/-- Conjugation action of `GL(2, R)` on `SL(2, R)` as a group automorphism. -/
def conjByGL (M : GL (Fin 2) R) : SL(2, R) ≃* SL(2, R) where
  toFun g := ⟨M.1 * g.1 * M⁻¹.1, by
    rw [Matrix.det_mul, Matrix.det_mul, g.2, mul_one, ← Matrix.det_mul,
      show M.1 * M⁻¹.1 = 1 from by exact_mod_cast M.mul_inv, Matrix.det_one]⟩
  invFun g := ⟨M⁻¹.1 * g.1 * M.1, by
    rw [Matrix.det_mul, Matrix.det_mul, g.2, mul_one, ← Matrix.det_mul,
      show M⁻¹.1 * M.1 = 1 from by exact_mod_cast M.inv_mul, Matrix.det_one]⟩
  left_inv g := by
    ext i j
    change (M⁻¹.1 * (M.1 * g.1 * M⁻¹.1) * M.1) i j = g.1 i j
    have h1 : M⁻¹.1 * M.1 = 1 := by exact_mod_cast M.inv_mul
    have h2 : M⁻¹.1 * (M.1 * g.1 * M⁻¹.1) * M.1 = (M⁻¹.1 * M.1) * g.1 * (M⁻¹.1 * M.1) := by
      simp [Matrix.mul_assoc]
    rw [h2, h1, Matrix.one_mul, Matrix.mul_one]
  right_inv g := by
    ext i j
    change (M.1 * (M⁻¹.1 * g.1 * M.1) * M⁻¹.1) i j = g.1 i j
    have h1 : M.1 * M⁻¹.1 = 1 := by exact_mod_cast M.mul_inv
    have h2 : M.1 * (M⁻¹.1 * g.1 * M.1) * M⁻¹.1 = (M.1 * M⁻¹.1) * g.1 * (M.1 * M⁻¹.1) := by
      simp [Matrix.mul_assoc]
    rw [h2, h1, Matrix.one_mul, Matrix.mul_one]
  map_mul' g h := by
    ext i j
    change (M.1 * (g.1 * h.1) * M⁻¹.1) i j = ((M.1 * g.1 * M⁻¹.1) * (M.1 * h.1 * M⁻¹.1)) i j
    have h1 : M⁻¹.1 * M.1 = 1 := by exact_mod_cast M.inv_mul
    have h2 : (M.1 * g.1 * M⁻¹.1) * (M.1 * h.1 * M⁻¹.1) =
        M.1 * g.1 * (M⁻¹.1 * M.1) * h.1 * M⁻¹.1 := by
      simp [Matrix.mul_assoc]
    rw [h2, h1, Matrix.mul_one]
    simp [Matrix.mul_assoc]

@[simp] lemma conjByGL_coe (M : GL (Fin 2) R) (g : SL(2, R)) :
    (conjByGL M g : Matrix (Fin 2) (Fin 2) R) = M.1 * g.1 * M⁻¹.1 := rfl

/-- Projective special linear group `PSL₂(R) = SL₂(R) / {±I}`. -/
abbrev PSL2 (R : Type*) [CommRing R] := SL(2, R) ⧸ centerSL2 R

/-- Quotient projection `SL₂(R) →* PSL₂(R)`. -/
def toPSL2 (R : Type*) [CommRing R] : SL(2, R) →* PSL2 R :=
  QuotientGroup.mk' (centerSL2 R)

lemma toPSL2_surjective (R : Type*) [CommRing R] : Function.Surjective (toPSL2 R) :=
  QuotientGroup.mk'_surjective _

lemma toPSL2_eq_iff {g h : SL(2, R)} :
    toPSL2 R g = toPSL2 R h ↔ g = h ∨ g = -h := by
  rw [toPSL2, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
  simp only [mem_centerSL2]
  constructor
  · rintro (h1 | h1)
    · left; exact inv_mul_eq_one.mp h1
    · right
      have : g⁻¹ * (-h) = 1 := by rw [mul_neg, h1, neg_neg]
      exact inv_mul_eq_one.mp this
  · rintro (rfl | rfl)
    · left; simp
    · right; simp

/-- Conjugation by `M ∈ GL(2, R)` descends to an automorphism of `PSL₂(R)`. -/
def conjPSL2ByGL (M : GL (Fin 2) R) : PSL2 R ≃* PSL2 R :=
  QuotientGroup.congr (centerSL2 R) (centerSL2 R) (conjByGL M) (by
    ext g
    simp only [Subgroup.mem_map, mem_centerSL2]
    constructor
    · rintro ⟨x, rfl | rfl, rfl⟩
      · left; exact map_one _
      · right
        ext i j
        simp [conjByGL_coe, show M.1 * M⁻¹.1 = 1 from by exact_mod_cast M.mul_inv]
    · rintro (rfl | rfl)
      · exact ⟨1, Or.inl rfl, map_one _⟩
      · refine ⟨-1, Or.inr rfl, ?_⟩
        ext i j
        simp [conjByGL_coe, show M.1 * M⁻¹.1 = 1 from by exact_mod_cast M.mul_inv])

@[simp] lemma conjPSL2ByGL_toPSL2 (M : GL (Fin 2) R) (g : SL(2, R)) :
    conjPSL2ByGL M (toPSL2 R g) = toPSL2 R (conjByGL M g) := rfl

/-- Cayley–Hamilton identity `X² - tr(X)·X + I = 0` for `X ∈ SL(2, R)`. -/
lemma cayley_hamilton_SL2 (g : SL(2, R)) :
    (g : Matrix (Fin 2) (Fin 2) R) ^ 2 = (g 0 0 + g 1 1) • (g : Matrix (Fin 2) (Fin 2) R) - 1 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.2; rwa [Matrix.det_fin_two] at h
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination -hdet | ring

/-- Key identity `(g - I)² = (tr(g) - 2)·g` for `g ∈ SL(2, R)`. -/
lemma sub_one_sq_SL2 (g : SL(2, R)) :
    ((g : Matrix (Fin 2) (Fin 2) R) - 1) ^ 2 =
      (g 0 0 + g 1 1 - 2) • (g : Matrix (Fin 2) (Fin 2) R) := by
  have hch := cayley_hamilton_SL2 g
  have hexp : ((g : Matrix (Fin 2) (Fin 2) R) - 1) ^ 2 =
      (g : Matrix (Fin 2) (Fin 2) R) ^ 2 - (2 : R) • (g : Matrix (Fin 2) (Fin 2) R) + 1 := by
    rw [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      ← sq, two_smul]
    abel_nf
    simp
  rw [hexp, hch, sub_smul]
  abel

end ElementaryMatrices

section PrimeField

variable {p : ℕ} [Fact p.Prime]

lemma natCast_ne_zero_of_lt {k : ℕ} (hk0 : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd hk0 h) (not_le_of_gt hkp)

lemma two_ne_zero_of_five_le (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 :=
  natCast_ne_zero_of_lt (k := 2) (by norm_num) (by omega)

lemma three_ne_zero_of_five_le (hp5 : 5 ≤ p) : (3 : ZMod p) ≠ 0 :=
  natCast_ne_zero_of_lt (k := 3) (by norm_num) (by omega)

lemma four_ne_zero_of_five_le (hp5 : 5 ≤ p) : (4 : ZMod p) ≠ 0 :=
  natCast_ne_zero_of_lt (k := 4) (by norm_num) (by omega)

lemma neg_one_ne_one_zmod (hp5 : 5 ≤ p) : (-1 : ZMod p) ≠ 1 := by
  intro h
  have h2 : (2 : ZMod p) = 0 := by linear_combination -h
  exact two_ne_zero_of_five_le hp5 h2

lemma neg_one_ne_one_SL2 (hp5 : 5 ≤ p) : (-1 : SL(2, ZMod p)) ≠ 1 := by
  intro h
  have h00 : ((-1 : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 =
      ((1 : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 := congrArg (fun M => M.1 0 0) h
  simp at h00
  exact neg_one_ne_one_zmod hp5 h00

/-! ### 1. Generation of `SL(2, ZMod p)` by `uPlus 1` and `uMinus 1` -/

lemma uPlus_mem_closure_generators (x : ZMod p) :
    uPlus x ∈ Subgroup.closure ({uPlus (1 : ZMod p), uMinus (1 : ZMod p)} : Set SL(2, ZMod p)) := by
  have hx : uPlus x = (uPlus (1 : ZMod p)) ^ x.val := by
    rw [uPlus_pow, mul_one, ZMod.natCast_zmod_val]
  rw [hx]
  exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _

lemma uMinus_mem_closure_generators (x : ZMod p) :
    uMinus x ∈ Subgroup.closure ({uPlus (1 : ZMod p), uMinus (1 : ZMod p)} : Set SL(2, ZMod p)) := by
  have hx : uMinus x = (uMinus (1 : ZMod p)) ^ x.val := by
    rw [uMinus_pow, mul_one, ZMod.natCast_zmod_val]
  rw [hx]
  exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _

theorem closure_uPlus_uMinus_eq_top :
    Subgroup.closure ({uPlus (1 : ZMod p), uMinus (1 : ZMod p)} : Set SL(2, ZMod p)) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  set S := Subgroup.closure ({uPlus (1 : ZMod p), uMinus (1 : ZMod p)} : Set SL(2, ZMod p))
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.2; rwa [Matrix.det_fin_two] at h
  by_cases hc : g 1 0 = 0
  · have ha : g 0 0 ≠ 0 := by
      intro h0; rw [h0, hc] at hdet; simp at hdet
    let a : (ZMod p)ˣ := Units.mk0 (g 0 0) ha
    have ha_val : (a : ZMod p) = g 0 0 := rfl
    have ha_inv_mul : (↑(a⁻¹) : ZMod p) * (a : ZMod p) = 1 := by exact_mod_cast a.inv_mul
    have ha_mul_inv : (a : ZMod p) * (↑(a⁻¹) : ZMod p) = 1 := by exact_mod_cast a.mul_inv
    have hd : g 1 1 = (↑(a⁻¹) : ZMod p) := by
      rw [hc, mul_zero, sub_zero] at hdet
      have : (a : ZMod p) * g 1 1 = 1 := hdet
      calc g 1 1 = (↑(a⁻¹) : ZMod p) * ((a : ZMod p) * g 1 1) := by
            rw [← mul_assoc, ha_inv_mul, one_mul]
        _ = (↑(a⁻¹) : ZMod p) := by rw [this, mul_one]
    have hg : g = diagSL a * uPlus ((↑(a⁻¹) : ZMod p) * g 0 1) := by
      ext i j
      change g.1 i j = ((diagSL a).1 * (uPlus ((↑(a⁻¹) : ZMod p) * g 0 1)).1) i j
      fin_cases i <;> fin_cases j <;>
        simp [diagSL_coe, uPlus_coe, Matrix.mul_apply, Fin.sum_univ_two, ha_val, hc, hd,
          ← mul_assoc, ha]
    rw [hg, diagSL_eq_uPlus_uMinus]
    refine Subgroup.mul_mem S (Subgroup.mul_mem S (Subgroup.mul_mem S (Subgroup.mul_mem S ?_ ?_) ?_) ?_) ?_
    · exact uPlus_mem_closure_generators _
    · exact uMinus_mem_closure_generators _
    · exact uPlus_mem_closure_generators _
    · exact uMinus_mem_closure_generators _
    · exact uPlus_mem_closure_generators _
  · have hg : g = uPlus ((g 0 0 - 1) / g 1 0) * uMinus (g 1 0) * uPlus ((g 1 1 - 1) / g 1 0) := by
      ext i j; fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hc]; ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [hc]
        linear_combination -hdet
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hc]; ring
    rw [hg]
    exact Subgroup.mul_mem S (Subgroup.mul_mem S (uPlus_mem_closure_generators _)
      (uMinus_mem_closure_generators _)) (uPlus_mem_closure_generators _)

/-! ### 2. Perfection of `SL(2, ZMod p)` for `p ≥ 5` -/

theorem commutator_SL2_eq_top (hp5 : 5 ≤ p) : commutator (SL(2, ZMod p)) = ⊤ := by
  rw [eq_top_iff, ← closure_uPlus_uMinus_eq_top, Subgroup.closure_le]
  rintro x (rfl | rfl)
  · let a : (ZMod p)ˣ := Units.mk0 2 (two_ne_zero_of_five_le hp5)
    have h3 : (3 : ZMod p) ≠ 0 := three_ne_zero_of_five_le hp5
    have hcomm : ⁅diagSL a, uPlus ((3 : ZMod p)⁻¹)⁆ = uPlus (1 : ZMod p) := by
      rw [commutatorElement_def, diagSL_conj_uPlus, uPlus_inv, ← uPlus_add]
      congr 1
      simp only [a, Units.val_mk0]
      field_simp [h3]
      ring
    rw [← hcomm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  · let a : (ZMod p)ˣ := Units.mk0 2 (two_ne_zero_of_five_le hp5)
    have h3 : (3 : ZMod p) ≠ 0 := three_ne_zero_of_five_le hp5
    have hcomm : ⁅(diagSL a)⁻¹, uMinus ((3 : ZMod p)⁻¹)⁆ = uMinus (1 : ZMod p) := by
      rw [commutatorElement_def, diagSL_inv, diagSL_conj_uMinus, uMinus_inv,
        ← uMinus_add]
      congr 1
      simp only [a, inv_inv, Units.val_mk0]
      field_simp [h3]
      ring
    rw [← hcomm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-! ### 3. Normal Subgroup Dichotomy & Simplicity of `PSL(2, ZMod p)` -/

lemma eq_top_of_normal_uPlus_mem {N : Subgroup SL(2, ZMod p)} [N.Normal]
    {x : ZMod p} (hx : x ≠ 0) (hmem : uPlus x ∈ N) : N = ⊤ := by
  have hu1 : uPlus (1 : ZMod p) ∈ N := by
    have hpow : (uPlus x) ^ (x⁻¹).val = uPlus (1 : ZMod p) := by
      rw [uPlus_pow, ZMod.natCast_zmod_val, inv_mul_cancel₀ hx]
    rw [← hpow]
    exact Subgroup.pow_mem N hmem _
  have hum1 : uMinus (1 : ZMod p) ∈ N := by
    have h1 : weylSL * (uPlus (1 : ZMod p))⁻¹ * weylSL⁻¹ = uMinus (1 : ZMod p) := by
      rw [uPlus_inv, weylSL_conj_uPlus, neg_neg]
    rw [← h1]
    exact Subgroup.Normal.conj_mem ‹_› _ (Subgroup.inv_mem N hu1) weylSL
  rw [eq_top_iff, ← closure_uPlus_uMinus_eq_top, Subgroup.closure_le]
  rintro g (rfl | rfl) <;> assumption

lemma eq_top_of_normal_uMinus_mem {N : Subgroup SL(2, ZMod p)} [N.Normal]
    {x : ZMod p} (hx : x ≠ 0) (hmem : uMinus x ∈ N) : N = ⊤ := by
  have h1 : weylSL * uMinus x * weylSL⁻¹ = uPlus (-x) := weylSL_conj_uMinus x
  have hmem' : uPlus (-x) ∈ N := h1 ▸ Subgroup.Normal.conj_mem ‹_› _ hmem weylSL
  exact eq_top_of_normal_uPlus_mem (neg_ne_zero.mpr hx) hmem'

private lemma normal_eq_top_of_lower_left_ne_zero (hp5 : 5 ≤ p)
    {N : Subgroup SL(2, ZMod p)} [N.Normal]
    {g : SL(2, ZMod p)} (hg : g ∈ N) (hc : g 1 0 ≠ 0) : N = ⊤ := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.2; rwa [Matrix.det_fin_two] at h
  -- Step 1: Conjugate g by uPlus (-g 0 0 / g 1 0) to zero out (0,0) entry
  let t : ZMod p := -g 0 0 / g 1 0
  let g₁ : SL(2, ZMod p) := uPlus t * g * (uPlus t)⁻¹
  have hg₁N : g₁ ∈ N := Subgroup.Normal.conj_mem ‹_› g hg (uPlus t)
  have hg₁_val : (g₁ : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      !![0, -(g 1 0)⁻¹; g 1 0, g 0 0 + g 1 1] := by
    change (uPlus t * g * (uPlus t)⁻¹ : SL(2, ZMod p)).1 = _
    rw [uPlus_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, t] <;>
      field_simp [hc] <;> first | linear_combination -hdet | ring
  set c := g 1 0
  set tr := g 0 0 + g 1 1
  -- Step 2: Use s = 2 ∈ (ZMod p)ˣ
  let s : (ZMod p)ˣ := Units.mk0 2 (two_ne_zero_of_five_le hp5)
  let g₂ : SL(2, ZMod p) := diagSL s * g₁ * (diagSL s)⁻¹
  have hg₂N : g₂ ∈ N := Subgroup.Normal.conj_mem ‹_› g₁ hg₁N (diagSL s)
  let h : SL(2, ZMod p) := g₁ * g₂⁻¹
  have hhN : h ∈ N := Subgroup.mul_mem N hg₁N (Subgroup.inv_mem N hg₂N)
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_of_five_le hp5
  have h4ne : (4 : ZMod p) ≠ 0 := four_ne_zero_of_five_le hp5
  have hs_inv : (↑(s⁻¹) : ZMod p) = (2 : ZMod p)⁻¹ := by
    have hmul : (2 : ZMod p) * (↑(s⁻¹) : ZMod p) = 1 := s.mul_inv
    calc (↑(s⁻¹) : ZMod p) = (2 : ZMod p)⁻¹ * ((2 : ZMod p) * (↑(s⁻¹) : ZMod p)) := by
          rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
      _ = (2 : ZMod p)⁻¹ := by rw [hmul, mul_one]
  have hg₂_val : (g₂ : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      !![0, -(4 * c⁻¹); (4 : ZMod p)⁻¹ * c, tr] := by
    change (diagSL s * g₁ * (diagSL s)⁻¹ : SL(2, ZMod p)).1 = _
    rw [diagSL_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hg₁_val, hs_inv, s] <;>
      field_simp [h2ne, h4ne] <;> ring
  have hh_val : (h : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      !![(4 : ZMod p)⁻¹, 0; tr * (1 - (4 : ZMod p)⁻¹) * c, 4] := by
    change (g₁ * g₂⁻¹ : SL(2, ZMod p)).1 = _
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Matrix.adjugate_fin_two, hg₁_val, hg₂_val] <;>
      field_simp [hc, h4ne] <;> ring
  by_cases h15 : (15 : ZMod p) = 0
  · -- Case p = 5: 4 = -1 in ZMod 5, so 4⁻¹ = -1 and h = !![-1, 0; 2*tr*c, -1]
    have hp5eq : p = 5 := by
      have h15' : ((15 : ℕ) : ZMod p) = 0 := h15
      rw [ZMod.natCast_eq_zero_iff] at h15'
      have hprime : p.Prime := Fact.out
      rcases hprime.dvd_mul.mp (show p ∣ 3 * 5 from h15') with h3 | h5
      · exfalso; have := Nat.le_of_dvd (by norm_num) h3; omega
      · exact le_antisymm (Nat.le_of_dvd (by norm_num) h5) hp5
    have h4eq : (4 : ZMod p) = -1 := by
      have h5 : ((5 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff 5 p).mpr (by rw [hp5eq])
      norm_num at h5
      linear_combination h5
    have h4inv : (4 : ZMod p)⁻¹ = -1 := by rw [h4eq]; simp
    by_cases htr : tr = 0
    · -- Replace g₁ by commutator [g₁, uPlus 1] which has nonzero lower-left entry and nonzero trace
      let w : SL(2, ZMod p) := g₁ * uPlus 1 * g₁⁻¹ * (uPlus 1)⁻¹
      have hwN : w ∈ N := by
        have h1 : g₁ * (uPlus 1 * g₁⁻¹ * (uPlus 1)⁻¹) ∈ N :=
          Subgroup.mul_mem N hg₁N (Subgroup.Normal.conj_mem ‹_› _ (Subgroup.inv_mem N hg₁N) (uPlus 1))
        simpa [w, mul_assoc] using h1
      have hw_val : (w : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![1, -1; -(c ^ 2), 1 + c ^ 2] := by
        change (g₁ * uPlus 1 * g₁⁻¹ * (uPlus 1)⁻¹ : SL(2, ZMod p)).1 = _
        rw [uPlus_inv]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
            Matrix.adjugate_fin_two, hg₁_val, htr] <;>
          field_simp [hc] <;> ring
      let t' : ZMod p := -1 / (-(c ^ 2))
      have hc' : -(c ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hc)
      let w₁ : SL(2, ZMod p) := uPlus t' * w * (uPlus t')⁻¹
      have hw₁N : w₁ ∈ N := Subgroup.Normal.conj_mem ‹_› w hwN (uPlus t')
      let w₂ : SL(2, ZMod p) := diagSL s * w₁ * (diagSL s)⁻¹
      have hw₂N : w₂ ∈ N := Subgroup.Normal.conj_mem ‹_› w₁ hw₁N (diagSL s)
      let h' : SL(2, ZMod p) := w₁ * w₂⁻¹
      have hh'N : h' ∈ N := Subgroup.mul_mem N hw₁N (Subgroup.inv_mem N hw₂N)
      have hw₁_val : (w₁ : Matrix (Fin 2) (Fin 2) (ZMod p)) =
          !![0, -(-(c ^ 2))⁻¹; -(c ^ 2), 2 + c ^ 2] := by
        change (uPlus t' * w * (uPlus t')⁻¹ : SL(2, ZMod p)).1 = _
        rw [uPlus_inv]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hw_val, t'] <;>
          field_simp [hc'] <;> ring
      have hw₂_val : (w₂ : Matrix (Fin 2) (Fin 2) (ZMod p)) =
          !![0, -(4 * (-(c ^ 2))⁻¹); (4 : ZMod p)⁻¹ * (-(c ^ 2)), 2 + c ^ 2] := by
        change (diagSL s * w₁ * (diagSL s)⁻¹ : SL(2, ZMod p)).1 = _
        rw [diagSL_inv]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hw₁_val, hs_inv, s] <;>
          field_simp [h2ne, h4ne] <;> ring
      have hh'_val : (h' : Matrix (Fin 2) (Fin 2) (ZMod p)) =
          !![-1, 0; (2 + c ^ 2) * 2 * (-(c ^ 2)), -1] := by
        change (w₁ * w₂⁻¹ : SL(2, ZMod p)).1 = _
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
            Matrix.adjugate_fin_two, hw₁_val, hw₂_val, h4eq, h4inv] <;>
          field_simp [hc'] <;> ring
      have hh'sq : h' ^ 2 = uMinus (-2 * ((2 + c ^ 2) * 2 * (-(c ^ 2)))) := by
        rw [sq]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hh'_val] <;> ring
      have htrw : (2 : ZMod p) + c ^ 2 ≠ 0 := by
        have h5 : ∀ x : ZMod 5, x ≠ 0 → (2 : ZMod 5) + x ^ 2 ≠ 0 := by decide
        subst hp5eq
        exact h5 c hc
      have hnz : -2 * ((2 + c ^ 2) * 2 * (-(c ^ 2))) ≠ 0 := by
        refine mul_ne_zero (neg_ne_zero.mpr h2ne) ?_
        exact mul_ne_zero (mul_ne_zero htrw h2ne) hc'
      exact eq_top_of_normal_uMinus_mem hnz (hh'sq ▸ Subgroup.pow_mem N hh'N 2)
    · -- tr ≠ 0, p = 5: h = !![-1, 0; 2*tr*c, -1], so h^2 = uMinus (-4*tr*c) ∈ N!
      have hsq : h ^ 2 = uMinus (-(2 * (tr * (1 - (-1)) * c))) := by
        rw [sq]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hh_val, h4eq, h4inv] <;>
          ring
      have hnz : -(2 * (tr * (1 - (-1)) * c)) ≠ 0 := by
        rw [sub_neg_eq_add, show (1 : ZMod p) + 1 = 2 by norm_num]
        exact neg_ne_zero.mpr (mul_ne_zero h2ne (mul_ne_zero (mul_ne_zero htr h2ne) hc))
      exact eq_top_of_normal_uMinus_mem hnz (hsq ▸ Subgroup.pow_mem N hhN 2)
  · -- General case: 15 ≠ 0 in ZMod p, so 4² - 1 = 15 ≠ 0 and [h, uMinus 1] = uMinus 15 ∈ N!
    have hcomm : h * uMinus 1 * h⁻¹ * (uMinus 1)⁻¹ = uMinus (15 : ZMod p) := by
      rw [uMinus_inv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          Matrix.adjugate_fin_two, hh_val] <;>
        field_simp [h4ne] <;> ring
    have hmem : uMinus (15 : ZMod p) ∈ N := by
      rw [← hcomm]
      have h1 : h * (uMinus 1 * h⁻¹ * (uMinus 1)⁻¹) ∈ N :=
        Subgroup.mul_mem N hhN (Subgroup.Normal.conj_mem ‹_› _ (Subgroup.inv_mem N hhN) (uMinus 1))
      simpa [mul_assoc] using h1
    exact eq_top_of_normal_uMinus_mem h15 hmem

theorem normal_subgroup_SL2_dichotomy (hp5 : 5 ≤ p)
    (N : Subgroup SL(2, ZMod p)) [N.Normal] :
    N ≤ centerSL2 (ZMod p) ∨ N = ⊤ := by
  by_cases hle : N ≤ centerSL2 (ZMod p)
  · exact Or.inl hle
  · right
    rw [SetLike.not_le_iff_exists] at hle
    obtain ⟨g, hgN, hgC⟩ := hle
    rw [mem_centerSL2, not_or] at hgC
    by_cases hc : g 1 0 ≠ 0
    · exact normal_eq_top_of_lower_left_ne_zero hp5 hgN hc
    · push_neg at hc
      have hdet : g 0 0 * g 1 1 = 1 := by
        have h := g.2
        rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at h
        exact h
      by_cases ha : g 0 0 = 1 ∨ g 0 0 = -1
      · rcases ha with ha1 | ham1
        · have hd1 : g 1 1 = 1 := by simpa [ha1] using hdet
          have hb : g 0 1 ≠ 0 := by
            intro hb0
            apply hgC.1
            ext i j; fin_cases i <;> fin_cases j <;> simp [ha1, hb0, hc, hd1]
          have hg_eq : g = uPlus (g 0 1) := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [ha1, hc, hd1]
          exact eq_top_of_normal_uPlus_mem hb (hg_eq ▸ hgN)
        · have hdm1 : g 1 1 = -1 := by
            have : -(g 1 1) = 1 := by simpa [ham1] using hdet
            exact neg_eq_iff_eq_neg.mp this
          have hb : g 0 1 ≠ 0 := by
            intro hb0
            apply hgC.2
            ext i j; fin_cases i <;> fin_cases j <;> simp [ham1, hb0, hc, hdm1]
          have hgsq : g ^ 2 = uPlus (-(2 * g 0 1)) := by
            rw [sq]
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Fin.sum_univ_two, ham1, hc, hdm1] <;> ring
          have hnz : -(2 * g 0 1) ≠ 0 :=
            neg_ne_zero.mpr (mul_ne_zero (two_ne_zero_of_five_le hp5) hb)
          exact eq_top_of_normal_uPlus_mem hnz (hgsq ▸ Subgroup.pow_mem N hgN 2)
      · -- g is upper triangular with g 0 0 ≠ ±1, so [g, uPlus 1] = uPlus (g 0 0 ^ 2 - 1) ≠ 1!
        push_neg at ha
        have ha0 : g 0 0 ≠ 0 := by intro h0; rw [h0, zero_mul] at hdet; exact zero_ne_one hdet
        have ha2 : g 0 0 ^ 2 - 1 ≠ 0 := by
          intro h0
          have : (g 0 0 - 1) * (g 0 0 + 1) = 0 := by linear_combination h0
          rcases mul_eq_zero.mp this with h1 | h2
          · exact ha.1 (sub_eq_zero.mp h1)
          · exact ha.2 (eq_neg_of_add_eq_zero_left h2)
        have hcomm : g * uPlus 1 * g⁻¹ * (uPlus 1)⁻¹ = uPlus (g 0 0 ^ 2 - 1) := by
          rw [uPlus_inv]
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
              Matrix.adjugate_fin_two, hc] <;>
            first | linear_combination hdet | linear_combination g 0 0 * hdet | linear_combination -hdet | ring
        have hmem : uPlus (g 0 0 ^ 2 - 1) ∈ N := by
          rw [← hcomm]
          have h1 : g * (uPlus 1 * g⁻¹ * (uPlus 1)⁻¹) ∈ N :=
            Subgroup.mul_mem N hgN (Subgroup.Normal.conj_mem ‹_› _ (Subgroup.inv_mem N hgN) (uPlus 1))
          simpa [mul_assoc] using h1
        exact eq_top_of_normal_uPlus_mem ha2 hmem

/-- `PSL₂(𝔽_p)` is a simple group for all primes `p ≥ 5`. -/
theorem isSimpleGroup_PSL2 (hp5 : 5 ≤ p) : IsSimpleGroup (PSL2 (ZMod p)) := by
  have hnt : Nontrivial (PSL2 (ZMod p)) := by
    refine ⟨⟨toPSL2 _ (uPlus 1), 1, ?_⟩⟩
    intro h
    have hmem : uPlus (1 : ZMod p) ∈ centerSL2 (ZMod p) :=
      (QuotientGroup.eq_one_iff _).mp h
    rcases hmem with h1 | h1
    · have := congrArg (fun M : SL(2, ZMod p) => M.1 0 1) h1; simp at this
    · have := congrArg (fun M : SL(2, ZMod p) => M.1 0 1) h1; simp at this
  refine ⟨fun N hN => ?_⟩
  let M : Subgroup SL(2, ZMod p) := N.comap (toPSL2 (ZMod p))
  haveI : M.Normal := Subgroup.Normal.comap hN (toPSL2 (ZMod p))
  rcases normal_subgroup_SL2_dichotomy hp5 M with hle | htop
  · left
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨g, rfl⟩ := toPSL2_surjective (ZMod p) x
    have hgM : g ∈ M := hx
    exact (QuotientGroup.eq_one_iff g).mpr (hle hgM)
  · right
    rw [eq_top_iff]
    intro x _
    obtain ⟨g, rfl⟩ := toPSL2_surjective (ZMod p) x
    have : g ∈ M := htop ▸ Subgroup.mem_top g
    exact this

/-- `PSL₂(𝔽_p)` is non-abelian for all primes `p ≥ 5`. -/
theorem not_comm_PSL2 (hp5 : 5 ≤ p) :
    toPSL2 (ZMod p) (uPlus 1) * toPSL2 (ZMod p) (uMinus 1) ≠
      toPSL2 (ZMod p) (uMinus 1) * toPSL2 (ZMod p) (uPlus 1) := by
  intro h
  rw [← map_mul, ← map_mul, toPSL2_eq_iff] at h
  rcases h with h | h
  · have h00 := congrArg (fun M : SL(2, ZMod p) => M.1 0 0) h
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
  · have h01 := congrArg (fun M : SL(2, ZMod p) => M.1 0 1) h
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
    exact neg_one_ne_one_zmod hp5 h01.symm

/-! ### 4. Cardinality of `SL₂(𝔽_p)` and `PSL₂(𝔽_p)` (Distinguishing Distinct Primes!) -/

theorem card_SL2_zmod : Fintype.card SL(2, ZMod p) = p * (p ^ 2 - 1) := by
  classical
  -- Bijection between SL(2, ZMod p) and {v : ZMod p × ZMod p // v ≠ (0, 0)} × ZMod p
  let Base := {v : ZMod p × ZMod p // v ≠ (0, 0)}
  -- Given v = (a, c) ≠ (0, 0) and t : ZMod p, pick canonical (b₀, d₀) with a*d₀ - b₀*c = 1
  -- and shift by t * (a, c): (b, d) = (b₀ + t*a, d₀ + t*c).
  let f : Base × ZMod p → SL(2, ZMod p) := fun ⟨⟨(a, c), hv⟩, t⟩ =>
    if ha : a ≠ 0 then
      ⟨!![a, t * a; c, a⁻¹ + t * c], by
        simp [Matrix.det_fin_two]; field_simp [ha]; ring⟩
    else
      have hc : c ≠ 0 := fun hc0 => hv (Prod.ext (not_not.mp ha) hc0)
      ⟨!![0, -c⁻¹; c, t * c], by
        simp [Matrix.det_fin_two]; field_simp [hc]⟩
  let g : SL(2, ZMod p) → Base × ZMod p := fun M =>
    let hv : (M.1 0 0, M.1 1 0) ≠ (0, 0) := by
      intro h0
      have hdet := M.2
      rw [Matrix.det_fin_two, (Prod.mk.inj h0).1, (Prod.mk.inj h0).2] at hdet
      simp at hdet
    if _ : M.1 0 0 ≠ 0 then
      (⟨(M.1 0 0, M.1 1 0), hv⟩, M.1 0 1 / M.1 0 0)
    else
      (⟨(M.1 0 0, M.1 1 0), hv⟩, M.1 1 1 / M.1 1 0)
  have hf_pos : ∀ (a c : ZMod p) (hv : (a, c) ≠ (0, 0)) (t : ZMod p) (ha : a ≠ 0),
      (f (⟨(a, c), hv⟩, t)).1 = !![a, t * a; c, a⁻¹ + t * c] := by
    intro a c hv t ha
    have h : f (⟨(a, c), hv⟩, t) = ⟨!![a, t * a; c, a⁻¹ + t * c], by
        simp [Matrix.det_fin_two]; field_simp [ha]; ring⟩ := by
      dsimp only [f]; simp [ha]; exact Subtype.ext rfl
    rw [h]
  have hf_neg : ∀ (a c : ZMod p) (hv : (a, c) ≠ (0, 0)) (t : ZMod p) (ha : ¬ a ≠ 0),
      (f (⟨(a, c), hv⟩, t)).1 = !![0, -c⁻¹; c, t * c] := by
    intro a c hv t ha
    have hc : c ≠ 0 := fun hc0 => hv (Prod.ext (not_not.mp ha) hc0)
    have h : f (⟨(a, c), hv⟩, t) = ⟨!![0, -c⁻¹; c, t * c], by
        simp [Matrix.det_fin_two]; field_simp [hc]⟩ := by
      dsimp only [f]; simp [ha]; exact Subtype.ext rfl
    rw [h]
  have hfg : Function.LeftInverse g f := by
    rintro ⟨⟨⟨a, c⟩, hv⟩, t⟩
    by_cases ha : a ≠ 0
    · have hf1 := hf_pos a c hv t ha
      have h00 : (f (⟨(a, c), hv⟩, t)).1 0 0 = a := by rw [hf1]; rfl
      have h01 : (f (⟨(a, c), hv⟩, t)).1 0 1 = t * a := by rw [hf1]; rfl
      have h10 : (f (⟨(a, c), hv⟩, t)).1 1 0 = c := by rw [hf1]; rfl
      dsimp only [g]
      split_ifs with h1
      · refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_
        · exact h00
        · exact h10
        · change (f (⟨(a, c), hv⟩, t)).1 0 1 / (f (⟨(a, c), hv⟩, t)).1 0 0 = t
          rw [h01, h00, mul_div_cancel_right₀ _ ha]
      · exfalso; exact h1 (h00.symm ▸ ha)
    · have hc : c ≠ 0 := fun hc0 => hv (Prod.ext (not_not.mp ha) hc0)
      have ha0 : a = 0 := not_not.mp ha
      have hf1 := hf_neg a c hv t ha
      have h00 : (f (⟨(a, c), hv⟩, t)).1 0 0 = 0 := by rw [hf1]; rfl
      have h10 : (f (⟨(a, c), hv⟩, t)).1 1 0 = c := by rw [hf1]; rfl
      have h11 : (f (⟨(a, c), hv⟩, t)).1 1 1 = t * c := by rw [hf1]; rfl
      dsimp only [g]
      split_ifs with h1
      · exfalso; exact h1 h00
      · refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_
        · exact h00.trans ha0.symm
        · exact h10
        · change (f (⟨(a, c), hv⟩, t)).1 1 1 / (f (⟨(a, c), hv⟩, t)).1 1 0 = t
          rw [h11, h10, mul_div_cancel_right₀ _ hc]
  have hgf : Function.RightInverse g f := by
    intro M
    have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
      have h := M.2; rwa [Matrix.det_fin_two] at h
    have hv : (M.1 0 0, M.1 1 0) ≠ (0, 0) := by
      intro h0; rw [(Prod.mk.inj h0).1, (Prod.mk.inj h0).2] at hdet; simp at hdet
    apply Subtype.ext
    by_cases ha : M.1 0 0 ≠ 0
    · have hgM : g M = (⟨(M.1 0 0, M.1 1 0), hv⟩, M.1 0 1 / M.1 0 0) := by
        dsimp only [g]; split_ifs; rfl
      rw [hgM, hf_pos (M.1 0 0) (M.1 1 0) hv (M.1 0 1 / M.1 0 0) ha]
      ext i j; fin_cases i <;> fin_cases j <;> simp
      · exact div_mul_cancel₀ _ ha
      · field_simp [ha]; linear_combination -hdet
    · have ha0 : M.1 0 0 = 0 := not_not.mp ha
      have hc : M.1 1 0 ≠ 0 := by
        intro hc0; rw [ha0, hc0] at hdet; simp at hdet
      have hgM : g M = (⟨(M.1 0 0, M.1 1 0), hv⟩, M.1 1 1 / M.1 1 0) := by
        dsimp only [g]; split_ifs; rfl
      rw [hgM, hf_neg (M.1 0 0) (M.1 1 0) hv (M.1 1 1 / M.1 1 0) ha]
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha0]
      · have : -(M.1 0 1 * M.1 1 0) = 1 := by simpa [ha0] using hdet
        have h1 : M.1 0 1 * M.1 1 0 = -1 := by linear_combination -this
        calc -(M.1 1 0)⁻¹ = (-1) * (M.1 1 0)⁻¹ := by ring
          _ = (M.1 0 1 * M.1 1 0) * (M.1 1 0)⁻¹ := by rw [h1]
          _ = M.1 0 1 := by simp [hc]
      · exact div_mul_cancel₀ _ hc
  have e : Base × ZMod p ≃ SL(2, ZMod p) := ⟨f, g, hfg, hgf⟩
  rw [← Fintype.card_congr e, Fintype.card_prod, ZMod.card]
  have hBase : Fintype.card Base = p ^ 2 - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, ZMod.card, Fintype.card_unique, sq]
  rw [hBase, mul_comm]

theorem card_PSL2_zmod (hp5 : 5 ≤ p) : Nat.card (PSL2 (ZMod p)) = p * (p ^ 2 - 1) / 2 := by
  classical
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (centerSL2 (ZMod p))
  have hcardC : Nat.card (centerSL2 (ZMod p)) = 2 := by
    rw [Nat.card_eq_fintype_card]
    have hfin : (centerSL2 (ZMod p) : Set SL(2, ZMod p)).toFinset = {1, -1} := by
      ext g; simp [mem_centerSL2]
    calc Fintype.card ↥(centerSL2 (ZMod p))
        = (centerSL2 (ZMod p) : Set SL(2, ZMod p)).toFinset.card := (Set.toFinset_card _).symm
      _ = ({1, -1} : Finset SL(2, ZMod p)).card := by rw [hfin]
      _ = 2 := Finset.card_pair (neg_one_ne_one_SL2 hp5).symm
  rw [Nat.card_eq_fintype_card, card_SL2_zmod, hcardC] at hlag
  change Nat.card (SL(2, ZMod p) ⧸ centerSL2 (ZMod p)) = p * (p ^ 2 - 1) / 2
  omega

theorem not_mulEquiv_PSL2_of_ne {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp5 : 5 ≤ p) (hq5 : 5 ≤ q) (hne : p ≠ q) :
    IsEmpty (PSL2 (ZMod p) ≃* PSL2 (ZMod q)) := by
  refine ⟨fun e => hne ?_⟩
  have hc := Nat.card_congr e.toEquiv
  rw [card_PSL2_zmod hp5, card_PSL2_zmod hq5] at hc
  have heven_p : 2 ∣ p * (p ^ 2 - 1) := by
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
    have : (p ^ 2 - 1) % 2 = 0 := by
      have h1 : p ^ 2 % 2 = 1 := by simp [sq, Nat.mul_mod, hp_odd]
      have h2 : 1 ≤ p ^ 2 := by nlinarith
      omega
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero this) p
  have heven_q : 2 ∣ q * (q ^ 2 - 1) := by
    have hq_odd : q % 2 = 1 := Nat.odd_iff.mp ((Fact.out : q.Prime).odd_of_ne_two (by omega))
    have : (q ^ 2 - 1) % 2 = 0 := by
      have h1 : q ^ 2 % 2 = 1 := by simp [sq, Nat.mul_mod, hq_odd]
      have h2 : 1 ≤ q ^ 2 := by nlinarith
      omega
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero this) q
  have heq : p * (p ^ 2 - 1) = q * (q ^ 2 - 1) := by
    have := congrArg (· * 2) hc
    rwa [Nat.div_mul_cancel heven_p, Nat.div_mul_cancel heven_q] at this
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · have h1 : p ^ 2 - 1 < q ^ 2 - 1 := by
      have : p ^ 2 < q ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
      have : 1 ≤ p ^ 2 := by nlinarith
      omega
    have : p * (p ^ 2 - 1) < q * (q ^ 2 - 1) :=
      Nat.mul_lt_mul_of_lt_of_lt hlt h1
    omega
  · rfl
  · have h1 : q ^ 2 - 1 < p ^ 2 - 1 := by
      have : q ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hgt (by norm_num)
      have : 1 ≤ q ^ 2 := by nlinarith
      omega
    have : q * (q ^ 2 - 1) < p * (p ^ 2 - 1) :=
      Nat.mul_lt_mul_of_lt_of_lt hgt h1
    omega

/-! ### 5. Sign-Centralizer of `SL₂(𝔽_p)` in `GL₂(𝔽_p)` -/

theorem scalar_of_conj_SL2_eq_pm (hp5 : 5 ≤ p) (C : GL (Fin 2) (ZMod p))
    (hC : ∀ g : SL(2, ZMod p), C.1 * g.1 * C⁻¹.1 = g.1 ∨ C.1 * g.1 * C⁻¹.1 = -g.1) :
    ∃ c : (ZMod p)ˣ, C.1 = (c : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have htr : ∀ g : SL(2, ZMod p), (C.1 * g.1 * C⁻¹.1).trace = g.1.trace := fun g => by
    rw [Matrix.trace_mul_cycle, show C⁻¹.1 * C.1 = 1 from by exact_mod_cast C.inv_mul,
      Matrix.one_mul]
  have hpos : ∀ g : SL(2, ZMod p), g.1.trace = 2 → C.1 * g.1 * C⁻¹.1 = g.1 := by
    intro g hg
    rcases hC g with h | h
    · exact h
    · exfalso
      have h1 := htr g
      rw [h, Matrix.trace_neg, hg] at h1
      have : (4 : ZMod p) = 0 := by linear_combination -h1
      exact four_ne_zero_of_five_le hp5 this
  have hcomm_plus : C.1 * (uPlus (1 : ZMod p)).1 = (uPlus (1 : ZMod p)).1 * C.1 := by
    have h1 := hpos (uPlus 1) (by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num)
    calc C.1 * (uPlus 1).1 = (C.1 * (uPlus 1).1 * C⁻¹.1) * C.1 := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc,
            show C⁻¹.1 * C.1 = 1 from by exact_mod_cast C.inv_mul, Matrix.mul_one]
      _ = (uPlus 1).1 * C.1 := by rw [h1]
  have hcomm_minus : C.1 * (uMinus (1 : ZMod p)).1 = (uMinus (1 : ZMod p)).1 * C.1 := by
    have h1 := hpos (uMinus 1) (by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num)
    calc C.1 * (uMinus 1).1 = (C.1 * (uMinus 1).1 * C⁻¹.1) * C.1 := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc,
            show C⁻¹.1 * C.1 = 1 from by exact_mod_cast C.inv_mul, Matrix.mul_one]
      _ = (uMinus 1).1 * C.1 := by rw [h1]
  have h10 : C.1 1 0 = 0 := by
    have := congrFun (congrFun hcomm_plus 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    exact this
  have h01 : C.1 0 1 = 0 := by
    have := congrFun (congrFun hcomm_minus 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    exact this
  have hdiag : C.1 0 0 = C.1 1 1 := by
    have := congrFun (congrFun hcomm_plus 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    linear_combination this
  have hc0 : C.1 0 0 ≠ 0 := by
    intro h0
    have hdet : C.1.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det C.1).mp C.isUnit |>.ne_zero
    rw [Matrix.det_fin_two, h0, h01, h10] at hdet
    simp at hdet
  refine ⟨Units.mk0 (C.1 0 0) hc0, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h01, hdiag]

/-! ### 6. Classification of Automorphisms of `PSL₂(𝔽_p)` (`Aut(PSL₂(𝔽_p)) ≅ PGL₂(𝔽_p)`) -/

/-- Order-`p` characterization in `SL₂(𝔽_p)`: `g^p = 1 ↔ tr(g) = 2`. -/
lemma trace_eq_two_of_pow_prime_eq_one (hp5 : 5 ≤ p) (g : SL(2, ZMod p)) (hgp : g ^ p = 1) :
    g 0 0 + g 1 1 = 2 := by
  let X : Matrix (Fin 2) (Fin 2) (ZMod p) := g.1
  have hXp : X ^ p = 1 := by
    change ((g ^ p : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = 1
    rw [hgp]; rfl
  have hsubp : (X - 1) ^ p = 0 := by
    have hcomm : Commute X (-1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      simp [Commute, SemiconjBy]
    rw [sub_eq_add_neg, hcomm.add_pow]
    have hsplit : ∑ k ∈ Finset.range (p + 1),
        X ^ k * (-1 : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ (p - k) * (p.choose k) =
        X ^ p + (-1 : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ p +
          ∑ k ∈ Finset.Ico 1 p,
            X ^ k * (-1 : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ (p - k) * (p.choose k) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Matrix.mul_one, Nat.choose_self,
        Nat.cast_one, mul_one]
      have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp), Nat.sub_zero, pow_zero, Matrix.one_mul,
        Nat.choose_zero_right, Nat.cast_one, mul_one]
      abel
    rw [hsplit]
    have hmid : ∑ k ∈ Finset.Ico 1 p,
        X ^ k * (-1 : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ (p - k) * (p.choose k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      have hdvd : p ∣ p.choose k := Nat.Prime.dvd_choose_self (Fact.out : p.Prime) (by omega) hk.2
      have hcast : (p.choose k : Matrix (Fin 2) (Fin 2) (ZMod p)) = 0 := by
        ext i j
        simp only [Matrix.natCast_apply, Matrix.diagonal_apply, Matrix.zero_apply]
        split_ifs
        · exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
        · simp
      rw [hcast, Matrix.mul_zero]
    rw [hmid, add_zero, hXp]
    have hpodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    rw [hpodd.neg_pow, one_pow, add_neg_cancel]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, p = 2 * m + 1 := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hsq : (X - 1) ^ 2 = (g 0 0 + g 1 1 - 2) • X := sub_one_sq_SL2 g
  have h0 : (g 0 0 + g 1 1 - 2) ^ (m + 1) • X ^ (m + 1) = 0 := by
    calc (g 0 0 + g 1 1 - 2) ^ (m + 1) • X ^ (m + 1)
        = ((g 0 0 + g 1 1 - 2) • X) ^ (m + 1) := by rw [smul_pow]
      _ = ((X - 1) ^ 2) ^ (m + 1) := by rw [hsq]
      _ = (X - 1) ^ (2 * (m + 1)) := by rw [← pow_mul]
      _ = (X - 1) ^ (p + 1) := by congr 1; omega
      _ = (X - 1) ^ p * (X - 1) := by rw [pow_succ]
      _ = 0 := by rw [hsubp, Matrix.zero_mul]
  have h0' : (g 0 0 + g 1 1 - 2) ^ (m + 1) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) = 0 := by
    have hinv : X ^ (m + 1) * (g⁻¹ : SL(2, ZMod p)).1 ^ (m + 1) = 1 := by
      have h1 : X * (g⁻¹ : SL(2, ZMod p)).1 = 1 := by
        change (g * g⁻¹ : SL(2, ZMod p)).1 = 1; rw [mul_inv_cancel]; rfl
      have hcomm' : Commute X (g⁻¹ : SL(2, ZMod p)).1 := by
        change X * (g⁻¹ : SL(2, ZMod p)).1 = (g⁻¹ : SL(2, ZMod p)).1 * X
        have h2 : (g⁻¹ : SL(2, ZMod p)).1 * X = 1 := by
          change (g⁻¹ * g : SL(2, ZMod p)).1 = 1; rw [inv_mul_cancel]; rfl
        rw [h1, h2]
      rw [← hcomm'.mul_pow, h1, one_pow]
    calc (g 0 0 + g 1 1 - 2) ^ (m + 1) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))
        = (g 0 0 + g 1 1 - 2) ^ (m + 1) • (X ^ (m + 1) * (g⁻¹ : SL(2, ZMod p)).1 ^ (m + 1)) := by
          rw [hinv]
      _ = ((g 0 0 + g 1 1 - 2) ^ (m + 1) • X ^ (m + 1)) * (g⁻¹ : SL(2, ZMod p)).1 ^ (m + 1) := by
          rw [Matrix.smul_mul]
      _ = 0 := by rw [h0, Matrix.zero_mul]
  have h00 := congrFun (congrFun h0' 0) 0
  simp at h00
  exact sub_eq_zero.mp h00

/-- Every order-`p` element of `PSL₂(𝔽_p)` lifts to a nontrivial element of `SL₂(𝔽_p)` of order `p`. -/
lemma exists_lift_pow_prime_eq_one (hp5 : 5 ≤ p) {x : PSL2 (ZMod p)}
    (hxne : x ≠ 1) (hxp : x ^ p = 1) :
    ∃ g : SL(2, ZMod p), toPSL2 (ZMod p) g = x ∧ g ≠ 1 ∧ g ^ p = 1 := by
  obtain ⟨g₀, rfl⟩ := toPSL2_surjective (ZMod p) x
  have hg0ne : g₀ ≠ 1 ∧ g₀ ≠ -1 := by
    constructor <;> rintro rfl <;> apply hxne <;> exact (QuotientGroup.eq_one_iff _).mpr (by simp)
  have hpow : g₀ ^ p ∈ centerSL2 (ZMod p) := by
    rw [← QuotientGroup.eq_one_iff]
    change toPSL2 (ZMod p) (g₀ ^ p) = 1
    rw [map_pow]; exact hxp
  rcases hpow with h1 | hm1
  · exact ⟨g₀, rfl, hg0ne.1, h1⟩
  · refine ⟨-g₀, ?_, ?_, ?_⟩
    · rw [toPSL2_eq_iff]; exact Or.inr rfl
    · intro h; apply hg0ne.2; exact neg_eq_iff_eq_neg.mp h
    · have hpodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
      ext i j
      change ((-g₀ : SL(2, ZMod p)).1 ^ p) i j = (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j
      rw [Matrix.SpecialLinearGroup.coe_neg, hpodd.neg_pow]
      change (-(g₀ ^ p : SL(2, ZMod p)).1) i j = _
      rw [hm1]; simp

/-- Two non-commuting unipotent elements of `SL₂(𝔽_p)` are simultaneously conjugate in `SL₂(𝔽_p)`
to `(uPlus a, uMinus b)` for nonzero `a, b`. -/
lemma simultaneous_conj_unipotents {g₁ g₂ : SL(2, ZMod p)}
    (hg₁ : g₁ ≠ 1) (htr₁ : g₁ 0 0 + g₁ 1 1 = 2)
    (htr₂ : g₂ 0 0 + g₂ 1 1 = 2) (hnc : g₁ * g₂ ≠ g₂ * g₁) :
    ∃ (h : SL(2, ZMod p)) (a b : ZMod p), a ≠ 0 ∧ b ≠ 0 ∧
      h⁻¹ * g₁ * h = uPlus a ∧ h⁻¹ * g₂ * h = uMinus b := by
  -- Step 1: Conjugate g₁ to uPlus a
  have h1_step : ∃ (P : SL(2, ZMod p)) (a : ZMod p), a ≠ 0 ∧ P⁻¹ * g₁ * P = uPlus a := by
    have hdet₁ : g₁ 0 0 * g₁ 1 1 - g₁ 0 1 * g₁ 1 0 = 1 := by
      have h := g₁.2; rwa [Matrix.det_fin_two] at h
    have hsq1 : (g₁ 0 0 - 1) ^ 2 = -(g₁ 0 1 * g₁ 1 0) := by
      have hd : g₁ 1 1 = 2 - g₁ 0 0 := by linear_combination htr₁
      rw [hd] at hdet₁; linear_combination -hdet₁
    by_cases hc : g₁ 1 0 = 0
    · rw [hc, mul_zero, neg_zero] at hsq1
      have ha1 : g₁ 0 0 = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq1)
      have hd1 : g₁ 1 1 = 1 := by linear_combination htr₁ - ha1
      have hb0 : g₁ 0 1 ≠ 0 := by
        intro hb; apply hg₁; ext i j; fin_cases i <;> fin_cases j <;> simp [ha1, hb, hc, hd1]
      refine ⟨1, g₁ 0 1, hb0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha1, hc, hd1]
    · -- g₁ 1 0 ≠ 0: eigenvector v = ![g₁ 0 0 - 1, g₁ 1 0], complete with ![-(g₁ 1 0)⁻¹, 0]
      let P : SL(2, ZMod p) := ⟨!![g₁ 0 0 - 1, -(g₁ 1 0)⁻¹; g₁ 1 0, 0], by
        simp [Matrix.det_fin_two, hc]⟩
      refine ⟨P, -(g₁ 1 0)⁻¹, neg_ne_zero.mpr (inv_ne_zero hc), ?_⟩
      have hd : g₁ 1 1 = 2 - g₁ 0 0 := by linear_combination htr₁
      ext i j
      change ((P⁻¹ : SL(2, ZMod p)).1 * g₁.1 * P.1) i j = (uPlus (-(g₁ 1 0)⁻¹)).1 i j
      rw [Matrix.SpecialLinearGroup.coe_inv]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          Matrix.adjugate_fin_two, P, hd] <;>
        field_simp [hc] <;>
          first | linear_combination -g₁ 1 0 * hsq1 | linear_combination (g₁ 0 0 - 1) * hsq1 | linear_combination hsq1 | ring
  obtain ⟨P, a, ha0, hP1⟩ := h1_step
  -- Step 2: Set g₂' = P⁻¹ * g₂ * P, which has trace 2 and does not commute with uPlus a
  let g₂' : SL(2, ZMod p) := P⁻¹ * g₂ * P
  have htr₂' : g₂' 0 0 + g₂' 1 1 = 2 := by
    have htr : g₂'.1.trace = g₂.1.trace := by
      have h1 : g₂'.1 = (P⁻¹ : SL(2, ZMod p)).1 * g₂.1 * P.1 := rfl
      have h2 : P.1 * (P⁻¹ : SL(2, ZMod p)).1 = 1 := by
        change (P * P⁻¹ : SL(2, ZMod p)).1 = 1; rw [mul_inv_cancel]; rfl
      rw [h1, Matrix.trace_mul_cycle, h2, Matrix.one_mul]
    have htr2 : g₂.1.trace = 2 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr₂
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr.trans htr2
  have hdet₂' : g₂' 0 0 * g₂' 1 1 - g₂' 0 1 * g₂' 1 0 = 1 := by
    have h := g₂'.2; rwa [Matrix.det_fin_two] at h
  have hz : g₂' 1 0 ≠ 0 := by
    intro hz0
    have hd : g₂' 1 1 = 2 - g₂' 0 0 := by linear_combination htr₂'
    have hsq : (g₂' 0 0 - 1) ^ 2 = 0 := by
      rw [hd, hz0, mul_zero, sub_zero] at hdet₂'; linear_combination -hdet₂'
    have hx1 : g₂' 0 0 = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
    have hy1 : g₂' 1 1 = 1 := by linear_combination htr₂' - hx1
    have hg₂'u : g₂' = uPlus (g₂' 0 1) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hx1, hz0, hy1]
    apply hnc
    have hcomm' : (P⁻¹ * g₁ * P) * g₂' = g₂' * (P⁻¹ * g₁ * P) := by
      rw [hP1, hg₂'u, ← uPlus_add, ← uPlus_add, add_comm]
    have hcomm'' : P⁻¹ * (g₁ * g₂) * P = P⁻¹ * (g₂ * g₁) * P := by
      simpa [g₂', mul_assoc] using hcomm'
    exact mul_left_cancel (mul_right_cancel hcomm'')
  -- Step 3: Conjugate by uPlus (-t) where t = (1 - g₂' 0 0) / g₂' 1 0
  let t : ZMod p := (1 - g₂' 0 0) / g₂' 1 0
  refine ⟨P * uPlus (-t), a, g₂' 1 0, ha0, hz, ?_, ?_⟩
  · have : (P * uPlus (-t))⁻¹ * g₁ * (P * uPlus (-t)) =
        uPlus t * (P⁻¹ * g₁ * P) * (uPlus t)⁻¹ := by
      rw [_root_.mul_inv_rev, uPlus_inv, neg_neg, uPlus_inv]; group
    rw [this, hP1, uPlus_inv, ← uPlus_add, ← uPlus_add]
    congr 1; ring
  · have : (P * uPlus (-t))⁻¹ * g₂ * (P * uPlus (-t)) = uPlus t * g₂' * uPlus (-t) := by
      rw [_root_.mul_inv_rev, uPlus_inv, neg_neg]; simp [g₂', mul_assoc]
    rw [this]
    have hd : g₂' 1 1 = 2 - g₂' 0 0 := by linear_combination htr₂'
    have hsq : (g₂' 0 0 - 1) ^ 2 = -(g₂' 0 1 * g₂' 1 0) := by
      rw [hd] at hdet₂'; linear_combination -hdet₂'
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, t, hd] <;>
      field_simp [hz] <;> first | linear_combination hsq | linear_combination -hsq | ring

/-- **Automorphism Theorem for `PSL₂(𝔽_p)` (`p ≥ 5`)**: every automorphism of `PSL₂(𝔽_p)`
is induced by conjugation by an element `M ∈ GL₂(𝔽_p)`. -/
theorem aut_PSL2_eq_conj_GL2 (hp5 : 5 ≤ p) (α : PSL2 (ZMod p) ≃* PSL2 (ZMod p)) :
    ∃ M : GL (Fin 2) (ZMod p), ∀ g : SL(2, ZMod p),
      α (toPSL2 (ZMod p) g) = toPSL2 (ZMod p) (conjByGL M g) := by
  have hu1_ne : toPSL2 (ZMod p) (uPlus 1) ≠ 1 := by
    intro h
    rcases (QuotientGroup.eq_one_iff _).mp h with h1 | h1 <;>
      (have := congrArg (fun M : SL(2, ZMod p) => M.1 0 1) h1; simp at this)
  have hum1_ne : toPSL2 (ZMod p) (uMinus 1) ≠ 1 := by
    intro h
    rcases (QuotientGroup.eq_one_iff _).mp h with h1 | h1 <;>
      (have := congrArg (fun M : SL(2, ZMod p) => M.1 1 0) h1; simp at this)
  have hu1_pow : (toPSL2 (ZMod p) (uPlus 1)) ^ p = 1 := by
    rw [← map_pow, uPlus_pow, mul_one, ZMod.natCast_self, uPlus_zero, map_one]
  have hum1_pow : (toPSL2 (ZMod p) (uMinus 1)) ^ p = 1 := by
    rw [← map_pow, uMinus_pow, mul_one, ZMod.natCast_self, uMinus_zero, map_one]
  obtain ⟨g₁, hg₁_eq, hg₁_ne, hg₁_pow⟩ :=
    exists_lift_pow_prime_eq_one (x := α (toPSL2 (ZMod p) (uPlus 1))) hp5
      (fun h => hu1_ne (α.injective (h.trans (map_one α).symm)))
      (by rw [← map_pow, hu1_pow, map_one])
  obtain ⟨g₂, hg₂_eq, hg₂_ne, hg₂_pow⟩ :=
    exists_lift_pow_prime_eq_one (x := α (toPSL2 (ZMod p) (uMinus 1))) hp5
      (fun h => hum1_ne (α.injective (h.trans (map_one α).symm)))
      (by rw [← map_pow, hum1_pow, map_one])
  have htr₁ : g₁ 0 0 + g₁ 1 1 = 2 := trace_eq_two_of_pow_prime_eq_one hp5 g₁ hg₁_pow
  have htr₂ : g₂ 0 0 + g₂ 1 1 = 2 := trace_eq_two_of_pow_prime_eq_one hp5 g₂ hg₂_pow
  have hnc : g₁ * g₂ ≠ g₂ * g₁ := by
    intro hcomm
    apply not_comm_PSL2 hp5
    apply α.injective
    rw [map_mul, map_mul, ← hg₁_eq, ← hg₂_eq, ← map_mul, ← map_mul, hcomm]
  obtain ⟨h, a, b, ha0, hb0, hconj₁, hconj₂⟩ :=
    simultaneous_conj_unipotents hg₁_ne htr₁ htr₂ hnc
  -- Diagonal matrix D = diag(a⁻¹, 1) ∈ GL(2, ZMod p) scales uPlus a to uPlus 1 and uMinus b to uMinus (a*b)
  let D : GL (Fin 2) (ZMod p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![a⁻¹, 0; 0, 1] (by
    simp [Matrix.det_fin_two, ha0])
  have hDinv : D⁻¹.1 = !![a, 0; 0, 1] := by
    have hmul : D.1 * !![a, 0; 0, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, Matrix.mul_apply, Fin.sum_univ_two, ha0]
    have : D⁻¹.1 * (D.1 * !![a, 0; 0, 1]) = D⁻¹.1 := by rw [hmul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, show D⁻¹.1 * D.1 = 1 from by exact_mod_cast D.inv_mul,
      Matrix.one_mul] at this
    exact this.symm
  let Hgl : GL (Fin 2) (ZMod p) := Matrix.SpecialLinearGroup.toGL h
  let M : GL (Fin 2) (ZMod p) := Hgl * D⁻¹
  have hMinv : M⁻¹ = D * Hgl⁻¹ := by simp [M, _root_.mul_inv_rev]
  have hconjGL_H : ∀ g : SL(2, ZMod p), conjByGL Hgl⁻¹ g = h⁻¹ * g * h := fun g => by
    have hHinv : Hgl⁻¹.1 = (h⁻¹ : SL(2, ZMod p)).1 := by
      have hm1 : Hgl.1 * (h⁻¹ : SL(2, ZMod p)).1 = 1 := by
        change (h * h⁻¹ : SL(2, ZMod p)).1 = 1; rw [mul_inv_cancel]; rfl
      have hm2 : Hgl⁻¹.1 * Hgl.1 = 1 := by exact_mod_cast Hgl.inv_mul
      calc Hgl⁻¹.1 = Hgl⁻¹.1 * (Hgl.1 * (h⁻¹ : SL(2, ZMod p)).1) := by rw [hm1, Matrix.mul_one]
        _ = (Hgl⁻¹.1 * Hgl.1) * (h⁻¹ : SL(2, ZMod p)).1 := by rw [Matrix.mul_assoc]
        _ = (h⁻¹ : SL(2, ZMod p)).1 := by rw [hm2, Matrix.one_mul]
    ext i j
    change (Hgl⁻¹.1 * g.1 * (Hgl⁻¹)⁻¹.1) i j = ((h⁻¹ : SL(2, ZMod p)).1 * g.1 * h.1) i j
    rw [inv_inv, hHinv]; rfl
  have hM1 : conjByGL M⁻¹ g₁ = uPlus 1 := by
    have h1 : conjByGL M⁻¹ g₁ = conjByGL D (conjByGL Hgl⁻¹ g₁) := by
      ext i j; simp [conjByGL_coe, hMinv, Matrix.mul_assoc]
    rw [h1, hconjGL_H, hconj₁]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [conjByGL_coe, D, hDinv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, ha0]
  have hM2 : conjByGL M⁻¹ g₂ = uMinus (a * b) := by
    have h1 : conjByGL M⁻¹ g₂ = conjByGL D (conjByGL Hgl⁻¹ g₂) := by
      ext i j; simp [conjByGL_coe, hMinv, Matrix.mul_assoc]
    rw [h1, hconjGL_H, hconj₂]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [conjByGL_coe, D, hDinv, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, ha0, mul_comm]
  -- Define β = conjPSL2ByGL M⁻¹ ∘ α : PSL₂(𝔽_p) ≃* PSL₂(𝔽_p)
  let β : PSL2 (ZMod p) ≃* PSL2 (ZMod p) := α.trans (conjPSL2ByGL M⁻¹)
  have hβ1 : β (toPSL2 (ZMod p) (uPlus 1)) = toPSL2 (ZMod p) (uPlus 1) := by
    change conjPSL2ByGL M⁻¹ (α (toPSL2 (ZMod p) (uPlus 1))) = _
    rw [← hg₁_eq, conjPSL2ByGL_toPSL2, hM1]
  have hβ2 : β (toPSL2 (ZMod p) (uMinus 1)) = toPSL2 (ZMod p) (uMinus (a * b)) := by
    change conjPSL2ByGL M⁻¹ (α (toPSL2 (ZMod p) (uMinus 1))) = _
    rw [← hg₂_eq, conjPSL2ByGL_toPSL2, hM2]
  -- Evaluate β on weylSL = uPlus 1 * (uMinus 1)⁻¹ * uPlus 1 to force c = a * b = 1!
  set c : ZMod p := a * b
  have hc0 : c ≠ 0 := mul_ne_zero ha0 hb0
  let X : SL(2, ZMod p) := uPlus 1 * uMinus (-c) * uPlus 1
  have hXval : (X : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![1 - c, 2 - c; -c, 1 - c] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring
  have hβw : β (toPSL2 (ZMod p) weylSL) = toPSL2 (ZMod p) X := by
    have hw : weylSL = uPlus (1 : ZMod p) * (uMinus 1)⁻¹ * uPlus 1 := by
      rw [uMinus_inv, weylSL_eq]
    rw [hw, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, hβ1, hβ2,
      ← map_inv, uMinus_inv, ← map_mul, ← map_mul]
  have hXsq_mem : X ^ 2 ∈ centerSL2 (ZMod p) := by
    rw [← QuotientGroup.eq_one_iff]
    have hwsq : (toPSL2 (ZMod p) weylSL) ^ 2 = 1 := by
      rw [← map_pow, weylSL_sq]
      exact (QuotientGroup.eq_one_iff _).mpr (Or.inr rfl)
    calc toPSL2 (ZMod p) (X ^ 2) = (toPSL2 (ZMod p) X) ^ 2 := map_pow _ _ _
      _ = (β (toPSL2 (ZMod p) weylSL)) ^ 2 := by rw [hβw]
      _ = β ((toPSL2 (ZMod p) weylSL) ^ 2) := (map_pow β _ _).symm
      _ = 1 := by rw [hwsq, map_one]
  have htrX : X 0 0 + X 1 1 = 2 * (1 - c) := by
    rw [hXval]; simp; ring
  have hc1 : c = 1 := by
    have hch := cayley_hamilton_SL2 X
    rcases hXsq_mem with h1 | hm1
    · exfalso
      have hsq1 : (X : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ 2 = 1 := by
        change ((X ^ 2 : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = 1
        rw [h1]; rfl
      rw [hsq1] at hch
      have h2eq : (X 0 0 + X 1 1) • (X : Matrix (Fin 2) (Fin 2) (ZMod p)) = (2 : ZMod p) • 1 := by
        have h' : (X 0 0 + X 1 1) • (X : Matrix (Fin 2) (Fin 2) (ZMod p)) = 1 + 1 :=
          eq_add_of_sub_eq hch.symm
        rw [h', two_smul]
      have h10 := congrFun (congrFun h2eq 1) 0
      simp only [Matrix.smul_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        smul_eq_mul, mul_zero] at h10
      have hX10 : X 1 0 = -c := by rw [hXval]; simp
      rw [hX10] at h10
      have htr0 : X 0 0 + X 1 1 = 0 :=
        (mul_eq_zero.mp h10).resolve_right (neg_ne_zero.mpr hc0)
      have h00 := congrFun (congrFun h2eq 0) 0
      simp [htr0] at h00
      exact two_ne_zero_of_five_le hp5 h00.symm
    · have hsqm1 : (X : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ 2 = -1 := by
        change ((X ^ 2 : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = -1
        rw [hm1]; rfl
      rw [hsqm1] at hch
      have h0eq : (X 0 0 + X 1 1) • (X : Matrix (Fin 2) (Fin 2) (ZMod p)) = 0 := by
        have h' : (X 0 0 + X 1 1) • (X : Matrix (Fin 2) (Fin 2) (ZMod p)) = -1 + 1 :=
          eq_add_of_sub_eq hch.symm
        simpa using h'
      have h10 := congrFun (congrFun h0eq 1) 0
      simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at h10
      have hX10 : X 1 0 = -c := by rw [hXval]; simp
      rw [hX10] at h10
      have htr0 : X 0 0 + X 1 1 = 0 :=
        (mul_eq_zero.mp h10).resolve_right (neg_ne_zero.mpr hc0)
      rw [htrX] at htr0
      have h1mc : 1 - c = 0 := (mul_eq_zero.mp htr0).resolve_left (two_ne_zero_of_five_le hp5)
      exact (sub_eq_zero.mp h1mc).symm
  -- Now β fixes both generators uPlus 1 and uMinus 1, so β = id!
  have hβ_id : ∀ g : SL(2, ZMod p), β (toPSL2 (ZMod p) g) = toPSL2 (ZMod p) g := by
    let eqSub : Subgroup SL(2, ZMod p) :=
      MonoidHom.eqLocus (β.toMonoidHom.comp (toPSL2 (ZMod p))) (toPSL2 (ZMod p))
    have htop : eqSub = ⊤ := by
      rw [eq_top_iff, ← closure_uPlus_uMinus_eq_top, Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact hβ1
      · change β (toPSL2 (ZMod p) (uMinus 1)) = toPSL2 (ZMod p) (uMinus 1)
        simpa [c, hc1] using hβ2
    intro g
    have hgmem : g ∈ eqSub := htop ▸ Subgroup.mem_top g
    exact hgmem
  refine ⟨M, fun g => ?_⟩
  have h1 := hβ_id g
  change conjPSL2ByGL M⁻¹ (α (toPSL2 (ZMod p) g)) = toPSL2 (ZMod p) g at h1
  have h2 := congrArg (conjPSL2ByGL M) h1
  have hcancel : ∀ x : PSL2 (ZMod p), conjPSL2ByGL M (conjPSL2ByGL M⁻¹ x) = x := by
    intro x
    obtain ⟨y, rfl⟩ := toPSL2_surjective (ZMod p) x
    simp only [conjPSL2ByGL_toPSL2]
    congr 1
    ext i j
    simp only [conjByGL_coe, inv_inv]
    have hm1 : M.1 * M⁻¹.1 = 1 := by exact_mod_cast M.mul_inv
    have hassoc : M.1 * (M⁻¹.1 * y.1 * M.1) * M⁻¹.1 = (M.1 * M⁻¹.1) * y.1 * (M.1 * M⁻¹.1) := by
      simp [Matrix.mul_assoc]
    rw [hassoc, hm1, Matrix.one_mul, Matrix.mul_one]
  rw [hcancel] at h2
  exact h2

end PrimeField

end UniformOpenImage.SL2Theory
