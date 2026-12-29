/-
Serre's Lifting Lemma (Serre, *Abelian ℓ-adic Representations*, IV-23, Lemma 3),
perfection of `SL₂(ℤ/p^r ℤ)`, and solvability of principal congruence kernels
for all primes `p ≥ 5` and all `r ≥ 1`.

All proofs are completely self-contained and sorry-free.
-/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.LinearCombination
import UniformOpenImage.SL2Theory

set_option autoImplicit false

namespace UniformOpenImage.SerreLifting

open Matrix UniformOpenImage.SL2Theory
open scoped MatrixGroups BigOperators commutatorElement

section ReductionMaps

variable {p : ℕ} [Fact p.Prime]

/-- Reduction homomorphism `SL(2, ZMod (p^n)) →* SL(2, ZMod (p^m))` for `m ≤ n`. -/
def reduceSL (m n : ℕ) (h : m ≤ n) : SL(2, ZMod (p ^ n)) →* SL(2, ZMod (p ^ m)) :=
  Matrix.SpecialLinearGroup.map (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)))

/-- Mod-`p` reduction homomorphism `SL(2, ZMod (p^r)) →* SL(2, ZMod p)` for `1 ≤ r`. -/
def reduceSLOne (r : ℕ) (hr : 1 ≤ r) : SL(2, ZMod (p ^ r)) →* SL(2, ZMod p) :=
  Matrix.SpecialLinearGroup.map
    (ZMod.castHom (by simpa using pow_dvd_pow p hr) (ZMod p))

lemma castHom_pow_one_inj {a b : ZMod (p ^ 1)}
    (h : ZMod.castHom (show p ∣ p ^ 1 by simp) (ZMod p) a =
      ZMod.castHom (show p ∣ p ^ 1 by simp) (ZMod p) b) : a = b := by
  have h1 := congrArg (ZMod.castHom (show p ^ 1 ∣ p by simp) (ZMod (p ^ 1))) h
  have hcomp : (ZMod.castHom (show p ^ 1 ∣ p by simp) (ZMod (p ^ 1))).comp
      (ZMod.castHom (show p ∣ p ^ 1 by simp) (ZMod p)) = RingHom.id (ZMod (p ^ 1)) := by
    rw [ZMod.castHom_comp, ZMod.castHom_self]
  have ha := RingHom.congr_fun hcomp a
  have hb := RingHom.congr_fun hcomp b
  exact ha.symm.trans (h1.trans hb)

lemma reduceSLOne_comp_reduceSL (r : ℕ) (hr : 1 ≤ r) :
    (reduceSLOne (p := p) r hr).comp (reduceSL (p := p) r (r + 1) (Nat.le_succ r)) =
      reduceSLOne (p := p) (r + 1) (by omega) := by
  ext g i j
  simp only [MonoidHom.comp_apply, reduceSLOne, reduceSL,
    Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply]
  exact RingHom.congr_fun
    (ZMod.castHom_comp (show p ∣ p ^ r by simpa using pow_dvd_pow p hr)
      (pow_dvd_pow p (Nat.le_succ r))) (g.1 i j)

lemma reduceSLOne_uPlus (r : ℕ) (hr : 1 ≤ r) (x : ZMod (p ^ r)) :
    reduceSLOne (p := p) r hr (uPlus x) =
      uPlus (ZMod.castHom (by simpa using pow_dvd_pow p hr) (ZMod p) x) := by
  ext i j
  simp only [reduceSLOne, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
    Matrix.map_apply, uPlus_coe]
  fin_cases i <;> fin_cases j <;> simp [-ZMod.castHom_apply]

lemma reduceSLOne_uMinus (r : ℕ) (hr : 1 ≤ r) (x : ZMod (p ^ r)) :
    reduceSLOne (p := p) r hr (uMinus x) =
      uMinus (ZMod.castHom (by simpa using pow_dvd_pow p hr) (ZMod p) x) := by
  ext i j
  simp only [reduceSLOne, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
    Matrix.map_apply, uMinus_coe]
  fin_cases i <;> fin_cases j <;> simp [-ZMod.castHom_apply]

lemma reduceSLOne_surjective (r : ℕ) (hr : 1 ≤ r) :
    Function.Surjective (reduceSLOne (p := p) r hr) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_uPlus_uMinus_eq_top, Subgroup.closure_le]
  rintro g (rfl | rfl)
  · refine ⟨uPlus 1, ?_⟩
    rw [reduceSLOne_uPlus (p := p) r hr 1, map_one]
  · refine ⟨uMinus 1, ?_⟩
    rw [reduceSLOne_uMinus (p := p) r hr 1, map_one]

/-- Standard congruence kernel generators at level `r ≥ 1` in `SL(2, ZMod (p^(r+1)))`. -/
def kPlus (r : ℕ) : SL(2, ZMod (p ^ (r + 1))) := uPlus ((p : ZMod (p ^ (r + 1))) ^ r)

def kMinus (r : ℕ) : SL(2, ZMod (p ^ (r + 1))) := uMinus ((p : ZMod (p ^ (r + 1))) ^ r)

lemma p_pow_two_mul_eq_zero (r : ℕ) (hr : 1 ≤ r) :
    ((p : ZMod (p ^ (r + 1))) ^ r) * ((p : ZMod (p ^ (r + 1))) ^ r) = 0 := by
  rw [← pow_add, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow p (by omega)

def kDiag (r : ℕ) (hr : 1 ≤ r) : SL(2, ZMod (p ^ (r + 1))) :=
  ⟨!![1 + (p : ZMod (p ^ (r + 1))) ^ r, 0; 0, 1 - (p : ZMod (p ^ (r + 1))) ^ r], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero]
    have h0 := p_pow_two_mul_eq_zero (p := p) r hr
    linear_combination -h0⟩

@[simp] lemma kPlus_coe (r : ℕ) :
    (kPlus (p := p) r : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (r + 1)))) =
      !![1, (p : ZMod (p ^ (r + 1))) ^ r; 0, 1] := rfl

@[simp] lemma kMinus_coe (r : ℕ) :
    (kMinus (p := p) r : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (r + 1)))) =
      !![1, 0; (p : ZMod (p ^ (r + 1))) ^ r, 1] := rfl

@[simp] lemma kDiag_coe (r : ℕ) (hr : 1 ≤ r) :
    (kDiag (p := p) r hr : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (r + 1)))) =
      !![1 + (p : ZMod (p ^ (r + 1))) ^ r, 0; 0, 1 - (p : ZMod (p ^ (r + 1))) ^ r] := rfl

lemma kDiag_pow (r : ℕ) (hr : 1 ≤ r) (k : ℕ) :
    ((kDiag (p := p) r hr ^ k : SL(2, ZMod (p ^ (r + 1)))).1) =
      !![1 + (k : ZMod (p ^ (r + 1))) * (p : ZMod (p ^ (r + 1))) ^ r, 0;
         0, 1 - (k : ZMod (p ^ (r + 1))) * (p : ZMod (p ^ (r + 1))) ^ r] := by
  have h0 := p_pow_two_mul_eq_zero (p := p) r hr
  have h0_2 : (p : ZMod (p ^ (r + 1))) ^ (r * 2) = 0 := by rw [pow_mul, sq]; exact h0
  induction k with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ (kDiag (p := p) r hr), Matrix.SpecialLinearGroup.coe_mul, ih, kDiag_coe]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.cast_succ]
    · ring_nf; simp [h0_2]
    · ring_nf; simp [h0_2]

private lemma castHom_p_pow_eq_zero (r : ℕ) :
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ r)) (ZMod (p ^ r))
      ((p : ZMod (p ^ (r + 1))) ^ r) = 0 := by
  rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]

lemma kPlus_mem_ker (r : ℕ) :
    kPlus (p := p) r ∈ (reduceSL (p := p) r (r + 1) (Nat.le_succ r)).ker := by
  rw [MonoidHom.mem_ker]
  ext i j
  simp only [reduceSL, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
    Matrix.map_apply, kPlus_coe, Matrix.SpecialLinearGroup.coe_one]
  fin_cases i <;> fin_cases j <;> simp [-ZMod.castHom_apply, castHom_p_pow_eq_zero]

lemma kMinus_mem_ker (r : ℕ) :
    kMinus (p := p) r ∈ (reduceSL (p := p) r (r + 1) (Nat.le_succ r)).ker := by
  rw [MonoidHom.mem_ker]
  ext i j
  simp only [reduceSL, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
    Matrix.map_apply, kMinus_coe, Matrix.SpecialLinearGroup.coe_one]
  fin_cases i <;> fin_cases j <;> simp [-ZMod.castHom_apply, castHom_p_pow_eq_zero]

lemma kDiag_mem_ker (r : ℕ) (hr : 1 ≤ r) :
    kDiag (p := p) r hr ∈ (reduceSL (p := p) r (r + 1) (Nat.le_succ r)).ker := by
  rw [MonoidHom.mem_ker]
  ext i j
  simp only [reduceSL, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
    Matrix.map_apply, kDiag_coe, Matrix.SpecialLinearGroup.coe_one]
  fin_cases i <;> fin_cases j <;> simp [-ZMod.castHom_apply, castHom_p_pow_eq_zero]

/-- Every element in `ker(SL(2, ZMod (p^(r+1))) → SL(2, ZMod (p^r)))` is generated by
`kPlus r`, `kMinus r`, and `kDiag r`. -/
lemma ker_reduceSL_eq_closure (r : ℕ) (hr : 1 ≤ r) :
    (reduceSL (p := p) r (r + 1) (Nat.le_succ r)).ker =
      Subgroup.closure {kPlus (p := p) r, kMinus (p := p) r, kDiag (p := p) r hr} := by
  apply le_antisymm
  · intro g hg
    rw [MonoidHom.mem_ker] at hg
    have hentry : ∀ i j,
        ∃ c : ℕ, g.1 i j = (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (r + 1)))) i j +
          (c : ZMod (p ^ (r + 1))) * (p : ZMod (p ^ (r + 1))) ^ r := by
      intro i j
      set diff := g.1 i j - (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (r + 1)))) i j
      have hcast : ZMod.castHom (pow_dvd_pow p (Nat.le_succ r)) (ZMod (p ^ r)) diff = 0 := by
        have h1 := congrArg (fun M : SL(2, ZMod (p ^ r)) => M.1 i j) hg
        simp only [reduceSL, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
          Matrix.map_apply, Matrix.SpecialLinearGroup.coe_one] at h1
        dsimp only [diff]
        rw [map_sub, h1]
        fin_cases i <;> fin_cases j <;> simp [-ZMod.castHom_apply]
      have hdvd : p ^ r ∣ diff.val := by
        rw [← ZMod.natCast_eq_zero_iff]
        have h2 : ZMod.castHom (pow_dvd_pow p (Nat.le_succ r)) (ZMod (p ^ r)) (diff.val : ZMod (p ^ (r + 1))) = 0 := by
          rwa [ZMod.natCast_zmod_val]
        rwa [map_natCast] at h2
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨c, ?_⟩
      have hdiff : diff = (c : ZMod (p ^ (r + 1))) * (p : ZMod (p ^ (r + 1))) ^ r := by
        rw [← ZMod.natCast_zmod_val diff, hc, Nat.cast_mul, Nat.cast_pow, mul_comm]
      linear_combination hdiff
    obtain ⟨a, ha⟩ := hentry 0 0
    obtain ⟨b, hb⟩ := hentry 0 1
    obtain ⟨c, hc⟩ := hentry 1 0
    obtain ⟨d, hd⟩ := hentry 1 1
    simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at ha hb hc hd
    have h0 := p_pow_two_mul_eq_zero (p := p) r hr
    have h0_2 : (p : ZMod (p ^ (r + 1))) ^ (r * 2) = 0 := by rw [pow_mul, sq]; exact h0
    have h0_3 : (p : ZMod (p ^ (r + 1))) ^ (r * 3) = 0 := by
      rw [show r * 3 = r * 2 + r by ring, pow_add (p : ZMod (p ^ (r + 1))), h0_2, zero_mul]
    have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      have h := g.2; rwa [Matrix.det_fin_two] at h
    have htrace0 : ((a : ZMod (p ^ (r + 1))) + (d : ZMod (p ^ (r + 1)))) *
        (p : ZMod (p ^ (r + 1))) ^ r = 0 := by
      rw [ha, hb, hc, hd] at hdet
      linear_combination hdet - ((a : ZMod (p ^ (r + 1))) * d - b * c) * h0
    have hd_eq : (d : ZMod (p ^ (r + 1))) * (p : ZMod (p ^ (r + 1))) ^ r =
        -((a : ZMod (p ^ (r + 1))) * (p : ZMod (p ^ (r + 1))) ^ r) := by
      linear_combination htrace0
    have hg_eq : g = (kPlus (p := p) r) ^ b * (kMinus (p := p) r) ^ c * (kDiag (p := p) r hr) ^ a := by
      ext i j
      change g.1 i j =
        (((kPlus (p := p) r) ^ b).1 * ((kMinus (p := p) r) ^ c).1 * ((kDiag (p := p) r hr) ^ a).1) i j
      rw [kPlus, uPlus_pow, kMinus, uMinus_pow, kDiag_pow]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hc, hd, hd_eq] <;>
        (ring_nf <;> simp [h0_2, h0_3])
    rw [hg_eq]
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_
    · exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _
    · exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _
    · exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _
  · rw [Subgroup.closure_le]
    rintro g (rfl | rfl | rfl)
    · exact kPlus_mem_ker r
    · exact kMinus_mem_ker r
    · exact kDiag_mem_ker r hr

/-- `ker(SL(2, ZMod (p^(r+1))) → SL(2, ZMod (p^r)))` is commutative (for `r ≥ 1`). -/
lemma comm_ker_reduceSL (r : ℕ) (hr : 1 ≤ r) :
    ∀ x y : (reduceSL (p := p) r (r + 1) (Nat.le_succ r)).ker, x * y = y * x := by
  have h0 := p_pow_two_mul_eq_zero (p := p) r hr
  have hgen_comm : ∀ g ∈ ({kPlus (p := p) r, kMinus (p := p) r, kDiag (p := p) r hr} :
      Set SL(2, ZMod (p ^ (r + 1)))),
      ∀ h ∈ ({kPlus (p := p) r, kMinus (p := p) r, kDiag (p := p) r hr} :
      Set SL(2, ZMod (p ^ (r + 1)))), g * h = h * g := by
    rintro g (rfl | rfl | rfl) h (rfl | rfl | rfl) <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | rfl | linear_combination h0 | linear_combination -h0 | linear_combination 2 * h0 | linear_combination -(2 * h0))
  intro ⟨x, hx⟩ ⟨y, hy⟩
  apply Subtype.ext
  rw [ker_reduceSL_eq_closure r hr] at hx hy
  change x * y = y * x
  refine Subgroup.closure_induction (p := fun a _ => a * y = y * a) ?_ (by simp) ?_ ?_ hx
  · intro a ha
    refine Subgroup.closure_induction (p := fun b _ => a * b = b * a) ?_ (by simp) ?_ ?_ hy
    · intro b hb; exact hgen_comm a ha b hb
    · intro b₁ b₂ _ _ h1 h2; rw [← mul_assoc, h1, mul_assoc, h2, ← mul_assoc]
    · intro b _ hb
      calc a * b⁻¹ = b⁻¹ * (b * a) * b⁻¹ := by group
        _ = b⁻¹ * (a * b) * b⁻¹ := by rw [hb]
        _ = b⁻¹ * a := by group
  · intro a₁ a₂ _ _ h1 h2; rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
  · intro a _ ha
    calc a⁻¹ * y = a⁻¹ * (y * a) * a⁻¹ := by group
      _ = a⁻¹ * (a * y) * a⁻¹ := by rw [← ha]
      _ = y * a⁻¹ := by group

lemma isSolvable_ker_reduceSL (r : ℕ) (hr : 1 ≤ r) :
    Group.IsSolvable (reduceSL (p := p) r (r + 1) (Nat.le_succ r)).ker := by
  letI : CommGroup (reduceSL (p := p) r (r + 1) (Nat.le_succ r)).ker :=
    { mul_comm := comm_ker_reduceSL r hr }
  infer_instance

/-- The principal congruence kernel `ker(SL(2, ZMod (p^r)) → SL(2, ZMod p))` is solvable! -/
theorem isSolvable_ker_reduceSLOne (r : ℕ) (hr : 1 ≤ r) :
    Group.IsSolvable (reduceSLOne (p := p) r hr).ker := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      have : Subsingleton (reduceSLOne (p := p) 1 le_rfl).ker := by
        refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
        apply Subtype.ext
        rw [MonoidHom.mem_ker] at ha hb
        have ha1 : a = 1 := by
          ext i j
          have h := congrArg (fun M : SL(2, ZMod p) => M.1 i j) ha
          simp only [reduceSLOne, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
            Matrix.map_apply, Matrix.SpecialLinearGroup.coe_one] at h
          apply castHom_pow_one_inj
          rw [h]
          fin_cases i <;> fin_cases j <;> simp [-ZMod.castHom_apply]
        have hb1 : b = 1 := by
          ext i j
          have h := congrArg (fun M : SL(2, ZMod p) => M.1 i j) hb
          simp only [reduceSLOne, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
            Matrix.map_apply, Matrix.SpecialLinearGroup.coe_one] at h
          apply castHom_pow_one_inj
          rw [h]
          fin_cases i <;> fin_cases j <;> simp [-ZMod.castHom_apply]
        exact ha1.trans hb1.symm
      infer_instance
    · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
      have : Group.IsSolvable (reduceSLOne (p := p) r hr1).ker := ih hr1
      have : Group.IsSolvable (reduceSL (p := p) r (r + 1) (Nat.le_succ r)).ker :=
        isSolvable_ker_reduceSL r hr1
      -- Restrict reduceSL r (r+1) to ker(reduceSLOne (r+1)) → ker(reduceSLOne r)
      let f : (reduceSLOne (p := p) (r + 1) hr).ker →* (reduceSLOne (p := p) r hr1).ker :=
        { toFun := fun ⟨x, hx⟩ =>
            ⟨reduceSL (p := p) r (r + 1) (Nat.le_succ r) x, by
              rw [MonoidHom.mem_ker] at hx ⊢
              have hcomp := congrArg (fun φ => φ x) (reduceSLOne_comp_reduceSL (p := p) r hr1)
              simpa [MonoidHom.comp_apply, hx] using hcomp⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
      have : Group.IsSolvable f.ker := by
        let ι : f.ker →* (reduceSL (p := p) r (r + 1) (Nat.le_succ r)).ker :=
          { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, by
              rw [MonoidHom.mem_ker] at hx ⊢
              exact congrArg Subtype.val hx⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl }
        have hinj : Function.Injective ι := fun ⟨⟨x, _⟩, _⟩ ⟨⟨y, _⟩, _⟩ h =>
          Subtype.ext (Subtype.ext (congrArg (fun z : (reduceSL (p := p) r (r + 1) (Nat.le_succ r)).ker => z.1) h))
        exact Group.isSolvable_of_isSolvable_injective hinj
      exact Group.isSolvable_of_ker_le_range f.ker.subtype f (by simp)

/-! ### Serre's Lifting Lemma (`p ≥ 5`) -/

/-- First-order expansion `(A + p·B)^k = A^k + p·∑_{j<k} A^j B A^{k-1-j}` in `M₂(ℤ/p²ℤ)`. -/
private lemma add_p_mul_pow_mod_sq (A B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2))) (k : ℕ) :
    (A + (p : ZMod (p ^ 2)) • B) ^ k =
      A ^ k + (p : ZMod (p ^ 2)) • ∑ j ∈ Finset.range k, A ^ j * B * A ^ (k - 1 - j) := by
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (A + (p : ZMod (p ^ 2)) • B), ih, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    have hquad : ((p : ZMod (p ^ 2)) • ∑ j ∈ Finset.range k, A ^ j * B * A ^ (k - 1 - j)) *
        ((p : ZMod (p ^ 2)) • B) = 0 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hp2, zero_smul]
    rw [hquad, add_zero, Matrix.mul_smul, Matrix.smul_mul, ← pow_succ A, add_assoc, ← smul_add]
    congr 2
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.mul_one, add_comm]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < k := Finset.mem_range.mp hj
    rw [Matrix.mul_assoc, ← pow_succ A]
    congr 2
    omega

private lemma dvd_sum_range_self (hp3 : 3 ≤ p) : p ∣ ∑ j ∈ Finset.range p, j := by
  have hsum : 2 * ∑ j ∈ Finset.range p, j = p * (p - 1) := by
    have h := Finset.sum_range_id_mul_two p
    linarith
  have hdvd : p ∣ 2 * ∑ j ∈ Finset.range p, j := ⟨p - 1, hsum⟩
  have hcop : Nat.Coprime p 2 := by
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd).mpr (fun h => by
      have := Nat.le_of_dvd (by norm_num) h; omega)
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma dvd_sum_range_sq (hp5 : 5 ≤ p) : p ∣ ∑ j ∈ Finset.range p, j ^ 2 := by
  have hsum : ∀ n : ℕ, 6 * ∑ j ∈ Finset.range (n + 1), j ^ 2 = n * (n + 1) * (2 * n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hp_eq : (p - 1) + 1 = p := Nat.sub_add_cancel (by omega)
  have hdvd : p ∣ 6 * ∑ j ∈ Finset.range p, j ^ 2 := by
    refine ⟨(p - 1) * (2 * (p - 1) + 1), ?_⟩
    have h := hsum (p - 1)
    rw [hp_eq] at h
    rw [h]
    ring
  have hcop : Nat.Coprime p 6 := by
    refine ((Fact.out : p.Prime).coprime_iff_not_dvd).mpr fun h => ?_
    have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) h
    have hprime : p.Prime := Fact.out
    have h56 : p = 5 ∨ p = 6 := by omega
    rcases h56 with rfl | rfl
    · norm_num at h
    · exact absurd hprime (by decide)
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma dvd_sum_range_prod (hp5 : 5 ≤ p) :
    p ∣ ∑ j ∈ Finset.range p, j * (p - 1 - j) := by
  have hsum : (∑ j ∈ Finset.range p, j * (p - 1 - j)) + (∑ j ∈ Finset.range p, j ^ 2) =
      (p - 1) * ∑ j ∈ Finset.range p, j := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ p - 1 := by have := Finset.mem_range.mp hj; omega
    have hmul : j * (p - 1 - j) + j * j = j * (p - 1) := by
      rw [← mul_add, Nat.sub_add_cancel hjle]
    simpa [sq, mul_comm] using hmul
  have h1 : p ∣ (p - 1) * ∑ j ∈ Finset.range p, j :=
    dvd_mul_of_dvd_right (dvd_sum_range_self (by omega)) _
  have h2 : p ∣ ∑ j ∈ Finset.range p, j ^ 2 := dvd_sum_range_sq hp5
  exact (Nat.dvd_add_left h2).mp (hsum ▸ h1)

/-- Base lift (`r = 1`, `p ≥ 5`): if `g ∈ SL(2, ZMod (p²))` reduces to `uPlus 1 mod p`,
then `g ^ p = kPlus 1 = uPlus p`. -/
lemma pow_p_of_reduce_eq_uPlus (hp5 : 5 ≤ p) (g : SL(2, ZMod (p ^ 2)))
    (hg : reduceSLOne (p := p) 2 (by norm_num) g = uPlus 1) :
    g ^ p = kPlus (p := p) 1 := by
  let E12 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) := !![0, 1; 0, 0]
  let U : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) := 1 + E12
  have hE2 : E12 * E12 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E12, Matrix.mul_apply, Fin.sum_univ_two]
  have hUpow : ∀ k : ℕ, U ^ k = 1 + (k : ZMod (p ^ 2)) • E12 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ U, ih]
      dsimp [U]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, hE2, smul_zero, add_zero, Nat.cast_succ, add_smul,
        one_smul, add_assoc]
  have hexB : ∃ B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)), g.1 = U + (p : ZMod (p ^ 2)) • B := by
    have hcoeff : ∀ i j, ∃ c : ZMod (p ^ 2), g.1 i j = U i j + (p : ZMod (p ^ 2)) * c := by
      intro i j
      set diff := g.1 i j - U i j
      have hcast : ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p) diff = 0 := by
        have h1 := congrArg (fun M : SL(2, ZMod p) => M.1 i j) hg
        simp only [reduceSLOne, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
          Matrix.map_apply] at h1
        dsimp only [diff]
        rw [map_sub, h1]
        fin_cases i <;> fin_cases j <;> simp [-ZMod.castHom_apply, U, E12]
      have hdvd : p ∣ diff.val := by
        rw [← ZMod.natCast_eq_zero_iff]
        have h2 : ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)
            (diff.val : ZMod (p ^ 2)) = 0 := by
          rwa [ZMod.natCast_zmod_val]
        rwa [map_natCast] at h2
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨c, ?_⟩
      have hdiff : diff = (p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2)) := by
        rw [← ZMod.natCast_zmod_val diff, hc, Nat.cast_mul]
      linear_combination hdiff
    choose B hB using hcoeff
    exact ⟨Matrix.of B, by ext i j; simp [hB]⟩
  obtain ⟨B, hB⟩ := hexB
  have hp_mul_zero : ∀ n : ℕ, p ∣ n → (p : ZMod (p ^ 2)) * (n : ZMod (p ^ 2)) = 0 := by
    rintro n ⟨k, rfl⟩
    rw [Nat.cast_mul, ← mul_assoc, ← sq, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  have hsum_vanish : (p : ZMod (p ^ 2)) •
      ∑ j ∈ Finset.range p, U ^ j * B * U ^ (p - 1 - j) = 0 := by
    have hterm : ∀ j ∈ Finset.range p,
        U ^ j * B * U ^ (p - 1 - j) =
          B + (j : ZMod (p ^ 2)) • (E12 * B) + ((p - 1 - j : ℕ) : ZMod (p ^ 2)) • (B * E12) +
            ((j * (p - 1 - j) : ℕ) : ZMod (p ^ 2)) • (E12 * B * E12) := by
      intro j _
      rw [hUpow j, hUpow (p - 1 - j)]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, Nat.cast_mul, Matrix.mul_assoc]
      rw [mul_comm ((p - 1 - j : ℕ) : ZMod (p ^ 2)) (j : ZMod (p ^ 2))]
      abel
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.sum_smul,
      ← Nat.cast_smul_eq_nsmul (ZMod (p ^ 2)), smul_add, smul_smul]
    have h1 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := hp_mul_zero p dvd_rfl
    have h2 : (p : ZMod (p ^ 2)) * (∑ j ∈ Finset.range p, (j : ZMod (p ^ 2))) = 0 := by
      rw [← Nat.cast_sum]; exact hp_mul_zero _ (dvd_sum_range_self (by omega))
    have h3 : (p : ZMod (p ^ 2)) * (∑ j ∈ Finset.range p, ((p - 1 - j : ℕ) : ZMod (p ^ 2))) = 0 := by
      rw [← Nat.cast_sum]
      have hrev : ∑ j ∈ Finset.range p, (p - 1 - j) = ∑ j ∈ Finset.range p, j := by
        exact Finset.sum_range_reflect (fun j => j) p
      rw [hrev]; exact hp_mul_zero _ (dvd_sum_range_self (by omega))
    have h4 : (p : ZMod (p ^ 2)) * (∑ j ∈ Finset.range p, ((j * (p - 1 - j) : ℕ) : ZMod (p ^ 2))) = 0 := by
      rw [← Nat.cast_sum]; exact hp_mul_zero _ (dvd_sum_range_prod hp5)
    rw [h1, h2, h3, h4]
    simp
  ext i j
  change (g.1 ^ p) i j = (kPlus (p := p) 1).1 i j
  rw [hB, add_p_mul_pow_mod_sq, hsum_vanish, add_zero, hUpow p]
  fin_cases i <;> fin_cases j <;> simp [E12]

/-- Inductive lift (`r ≥ 2`, `p ≥ 5`): if `g = 1 + p^(r-1) · X` in `M₂(ℤ/p^(r+1)ℤ)`,
then `g ^ p = 1 + p^r · X`. -/
private lemma one_add_p_pow_pow_p (hp5 : 5 ≤ p) (r : ℕ) (hr : 2 ≤ r)
    (X : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (r + 1)))) :
    (1 + ((p : ZMod (p ^ (r + 1))) ^ (r - 1)) • X) ^ p =
      1 + ((p : ZMod (p ^ (r + 1))) ^ r) • X := by
  have hcomm : Commute (((p : ZMod (p ^ (r + 1))) ^ (r - 1)) • X)
      (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (r + 1)))) := Commute.one_right _
  rw [add_comm (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (r + 1)))), hcomm.add_pow]
  have hsplit : ∑ k ∈ Finset.range (p + 1),
      (((p : ZMod (p ^ (r + 1))) ^ (r - 1)) • X) ^ k *
        (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (r + 1)))) ^ (p - k) * (p.choose k) =
      1 + ((p : ZMod (p ^ (r + 1))) ^ r) • X +
        ∑ k ∈ Finset.Ico 2 (p + 1),
          (((p : ZMod (p ^ (r + 1))) ^ (r - 1)) • X) ^ k * (p.choose k) := by
    rw [show Finset.range (p + 1) = {0, 1} ∪ Finset.Ico 2 (p + 1) by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_Ico]; omega]
    rw [Finset.sum_union (by simp [Finset.disjoint_left])]
    rw [Finset.sum_pair (by norm_num)]
    simp only [one_pow, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_one, Nat.choose_one_right]
    congr 1
    congr 1
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.natCast_apply, Matrix.diagonal_apply,
      smul_eq_mul, apply_ite Nat.cast, Nat.cast_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [mul_comm _ (p : ZMod (p ^ (r + 1))), ← mul_assoc,
      mul_comm (p : ZMod (p ^ (r + 1))), ← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [hsplit]
  have htail : ∑ k ∈ Finset.Ico 2 (p + 1),
      (((p : ZMod (p ^ (r + 1))) ^ (r - 1)) • X) ^ k * (p.choose k) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    rw [smul_pow, ← pow_mul, Matrix.smul_mul]
    have hzero : ((p : ZMod (p ^ (r + 1))) ^ ((r - 1) * k)) * (p.choose k : ZMod (p ^ (r + 1))) = 0 := by
      by_cases hkp : k = p
      · rw [hkp, Nat.choose_self, Nat.cast_one, mul_one, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
        apply pow_dvd_pow p
        have h1 : (r - 1) * 5 ≤ (r - 1) * p := Nat.mul_le_mul_left (r - 1) hp5
        omega
      · have hklt : k < p := by omega
        have hdvd_choose : p ∣ p.choose k :=
          Nat.Prime.dvd_choose_self (Fact.out : p.Prime) (by omega) hklt
        obtain ⟨m, hm⟩ := hdvd_choose
        rw [hm, Nat.cast_mul, ← mul_assoc, ← pow_succ, ← Nat.cast_pow]
        have hpow0 : ((p ^ ((r - 1) * k + 1) : ℕ) : ZMod (p ^ (r + 1))) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]
          apply pow_dvd_pow p
          have h1 : (r - 1) * 2 ≤ (r - 1) * k := Nat.mul_le_mul_left (r - 1) hk.1
          omega
        rw [hpow0, zero_mul]
    ext i j
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.natCast_apply, Matrix.diagonal_apply,
      smul_eq_mul, apply_ite Nat.cast, Nat.cast_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.zero_apply]
    rw [mul_comm ((X ^ k) i j), ← mul_assoc, hzero, zero_mul]
  rw [htail, add_zero]

/-- **Serre's Lifting Lemma (`p ≥ 5`, `r ≥ 1`)**: any subgroup `H ≤ SL(2, ZMod (p^r))`
surjecting onto `SL(2, ZMod p)` equals the entire group `SL(2, ZMod (p^r))`. -/
theorem serre_lifting (hp5 : 5 ≤ p) (r : ℕ) (hr : 1 ≤ r)
    (H : Subgroup SL(2, ZMod (p ^ r)))
    (hsurj : H.map (reduceSLOne (p := p) r hr) = ⊤) : H = ⊤ := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      rw [eq_top_iff]
      intro g _
      have hg : reduceSLOne (p := p) 1 le_rfl g ∈ H.map (reduceSLOne (p := p) 1 le_rfl) :=
        hsurj ▸ Subgroup.mem_top _
      obtain ⟨h, hhH, hheq⟩ := Subgroup.mem_map.mp hg
      have heq : h = g := by
        ext i j
        have h1 := congrArg (fun M : SL(2, ZMod p) => M.1 i j) hheq
        simp only [reduceSLOne, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
          Matrix.map_apply] at h1
        exact castHom_pow_one_inj h1
      exact heq ▸ hhH
    · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
      -- Image of H in SL(2, ZMod (p^r)) is ⊤ by IH
      have hH_red : H.map (reduceSL (p := p) r (r + 1) (Nat.le_succ r)) = ⊤ := by
        apply ih hr1
        rw [Subgroup.map_map, reduceSLOne_comp_reduceSL (p := p) r hr1]
        exact hsurj
      -- Step A: Show the three kernel generators kPlus r, kMinus r, kDiag r lie in H
      have hker_le : (reduceSL (p := p) r (r + 1) (Nat.le_succ r)).ker ≤ H := by
        rw [ker_reduceSL_eq_closure r hr1, Subgroup.closure_le]
        -- Helper: lift any element of SL(2, ZMod (p^r)) into H
        have hlift : ∀ y : SL(2, ZMod (p ^ r)), ∃ g ∈ H,
            reduceSL (p := p) r (r + 1) (Nat.le_succ r) g = y := fun y => by
          have hy : y ∈ H.map (reduceSL (p := p) r (r + 1) (Nat.le_succ r)) :=
            hH_red ▸ Subgroup.mem_top y
          exact Subgroup.mem_map.mp hy
        by_cases hr1eq : r = 1
        · subst hr1eq
          -- Case r = 1: SL(2, ZMod (p^2))
          obtain ⟨g_u, hg_uH, hg_u_eq⟩ := hlift (uPlus 1)
          have hkPlus : kPlus (p := p) 1 ∈ H := by
            have hg1 : reduceSLOne (p := p) 2 (by norm_num) g_u = uPlus 1 := by
              have hcomp := congrArg (fun φ => φ g_u) (reduceSLOne_comp_reduceSL (p := p) 1 le_rfl)
              rw [MonoidHom.comp_apply, hg_u_eq] at hcomp
              rw [← hcomp]
              ext i j
              simp only [reduceSLOne, Matrix.SpecialLinearGroup.map_apply_coe,
                RingHom.mapMatrix_apply, Matrix.map_apply, uPlus_coe]
              fin_cases i <;> fin_cases j <;> simp [-ZMod.castHom_apply]
            rw [← pow_p_of_reduce_eq_uPlus hp5 g_u hg1]
            exact Subgroup.pow_mem H hg_uH p
          -- Helper: conjugating 1 + p·A by any lift h of M gives 1 + p·(M A M⁻¹) mod p²
          have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
            rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
          have hlift_diff : ∀ (h : SL(2, ZMod (p ^ 2))) (M : SL(2, ZMod (p ^ 2))),
              reduceSL (p := p) 1 2 (by norm_num) h = reduceSL (p := p) 1 2 (by norm_num) M →
              ∃ C : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)), h.1 = M.1 + (p : ZMod (p ^ 2)) • C := by
            intro h M heq
            have hcoeff : ∀ i j, ∃ c : ZMod (p ^ 2), h.1 i j = M.1 i j + (p : ZMod (p ^ 2)) * c := by
              intro i j
              set diff := h.1 i j - M.1 i j
              have hcast : ZMod.castHom (pow_dvd_pow p (by norm_num : 1 ≤ 2)) (ZMod (p ^ 1)) diff = 0 := by
                have h1 := congrArg (fun X : SL(2, ZMod (p ^ 1)) => X.1 i j) heq
                simp only [reduceSL, Matrix.SpecialLinearGroup.map_apply_coe,
                  RingHom.mapMatrix_apply, Matrix.map_apply] at h1
                dsimp only [diff]
                rw [map_sub, h1, sub_self]
              have hdvd : p ∣ diff.val := by
                have h1 : p ^ 1 ∣ diff.val := by
                  rw [← ZMod.natCast_eq_zero_iff]
                  have h2 : ZMod.castHom (pow_dvd_pow p (by norm_num : 1 ≤ 2)) (ZMod (p ^ 1))
                      (diff.val : ZMod (p ^ 2)) = 0 := by
                    rwa [ZMod.natCast_zmod_val]
                  rwa [map_natCast] at h2
                simpa using h1
              obtain ⟨c, hc⟩ := hdvd
              refine ⟨c, ?_⟩
              have hdiff : diff = (p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2)) := by
                rw [← ZMod.natCast_zmod_val diff, hc, Nat.cast_mul]
              linear_combination hdiff
            choose C hC using hcoeff
            exact ⟨Matrix.of C, by ext i j; simp [hC]⟩
          have hconj_eq : ∀ (h M : SL(2, ZMod (p ^ 2))),
              reduceSL (p := p) 1 2 (by norm_num) h = reduceSL (p := p) 1 2 (by norm_num) M →
              h * kPlus (p := p) 1 * h⁻¹ = M * kPlus (p := p) 1 * M⁻¹ := by
            intro h M heq
            obtain ⟨C₁, hC₁⟩ := hlift_diff h M heq
            obtain ⟨C₂, hC₂⟩ := hlift_diff h⁻¹ M⁻¹ (by rw [map_inv, map_inv, heq])
            let E12 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ 2)) := !![0, 1; 0, 0]
            have hk_eq : (kPlus (p := p) 1).1 = 1 + (p : ZMod (p ^ 2)) • E12 := by
              ext i j; fin_cases i <;> fin_cases j <;> simp [E12]
            have hhh : h.1 * h⁻¹.1 = 1 := by
              rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
            have hMM : M.1 * M⁻¹.1 = 1 := by
              rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
            ext i j
            change (h.1 * (kPlus (p := p) 1).1 * h⁻¹.1) i j =
              (M.1 * (kPlus (p := p) 1).1 * M⁻¹.1) i j
            simp only [hk_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hhh, hMM]
            congr 1
            rw [hC₁, hC₂]
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add,
              smul_add, smul_smul, hp2, zero_smul, add_zero]
          -- Conjugate kPlus 1 by lift of weylSL to get (kMinus 1)⁻¹ ∈ H
          obtain ⟨hw, hwH, hw_eq⟩ := hlift (reduceSL (p := p) 1 2 (by norm_num) weylSL)
          have hkMinus : kMinus (p := p) 1 ∈ H := by
            have hconj := hconj_eq hw weylSL hw_eq
            have hweyl : weylSL * kPlus (p := p) 1 * weylSL⁻¹ = (kMinus (p := p) 1)⁻¹ := by
              rw [kPlus, kMinus, weylSL_conj_uPlus, uMinus_inv]
            have hinv_mem : (kMinus (p := p) 1)⁻¹ ∈ H := by
              rw [← hweyl, ← hconj]
              exact Subgroup.mul_mem H (Subgroup.mul_mem H hwH hkPlus) (Subgroup.inv_mem H hwH)
            simpa using Subgroup.inv_mem H hinv_mem
          -- Conjugate kPlus 1 by lift of uMinus 1 to get kDiag 1 ∈ H
          obtain ⟨hv, hvH, hv_eq⟩ := hlift (reduceSL (p := p) 1 2 (by norm_num) (uMinus 1))
          have hkDiag : kDiag (p := p) 1 le_rfl ∈ H := by
            have hconj := hconj_eq hv (uMinus 1) hv_eq
            have hcalc : uMinus (1 : ZMod (p ^ 2)) * kPlus (p := p) 1 * (uMinus 1)⁻¹ =
                kPlus (p := p) 1 * (kMinus (p := p) 1)⁻¹ * (kDiag (p := p) 1 le_rfl)⁻¹ := by
              have hkDinv : ((kDiag (p := p) 1 le_rfl)⁻¹ : SL(2, ZMod (p ^ 2))).1 =
                  !![1 - (p : ZMod (p ^ 2)), 0; 0, 1 + (p : ZMod (p ^ 2))] := by
                rw [Matrix.SpecialLinearGroup.coe_inv]
                ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
              have hp2' : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
              have hp3' : (p : ZMod (p ^ 2)) ^ 3 = 0 := by
                rw [pow_succ (p : ZMod (p ^ 2)), hp2', zero_mul]
              rw [uMinus_inv]
              ext i j
              change ((uMinus (1 : ZMod (p ^ 2))).1 * (kPlus (p := p) 1).1 * (uMinus (-1 : ZMod (p ^ 2))).1) i j =
                ((kPlus (p := p) 1).1 * ((kMinus (p := p) 1)⁻¹ : SL(2, ZMod (p ^ 2))).1 *
                  ((kDiag (p := p) 1 le_rfl)⁻¹ : SL(2, ZMod (p ^ 2))).1) i j
              rw [Matrix.SpecialLinearGroup.coe_inv (kMinus (p := p) 1)]
              fin_cases i <;> fin_cases j <;>
                simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, hkDinv] <;>
                (ring_nf <;> simp [hp2', hp3'])
            have hprod_mem : kPlus (p := p) 1 * (kMinus (p := p) 1)⁻¹ *
                (kDiag (p := p) 1 le_rfl)⁻¹ ∈ H := by
              rw [← hcalc, ← hconj]
              exact Subgroup.mul_mem H (Subgroup.mul_mem H hvH hkPlus) (Subgroup.inv_mem H hvH)
            have hinv_mem : (kDiag (p := p) 1 le_rfl)⁻¹ ∈ H := by
              have h1 := Subgroup.mul_mem H (Subgroup.inv_mem H
                (Subgroup.mul_mem H hkPlus (Subgroup.inv_mem H hkMinus))) hprod_mem
              simpa [mul_assoc] using h1
            simpa using Subgroup.inv_mem H hinv_mem
          rintro x (rfl | rfl | rfl)
          · exact hkPlus
          · exact hkMinus
          · exact hkDiag
        · -- Case r ≥ 2: write r = m + 1 with 1 ≤ m, and raise lifts of kPlus m, kMinus m, kDiag m to the p-th power!
          obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel hr1).symm⟩
          have hm1 : 1 ≤ m := by omega
          have hr2 : 2 ≤ m + 1 := by omega
          have hpow_lift : ∀ (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (m + 1 + 1))))
              (y : SL(2, ZMod (p ^ (m + 1)))),
              (∀ i j, y.1 i j = (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (m + 1)))) i j +
                (p : ZMod (p ^ (m + 1))) ^ m *
                  ZMod.castHom (pow_dvd_pow p (Nat.le_succ (m + 1))) (ZMod (p ^ (m + 1))) (A i j)) →
              ∀ g : SL(2, ZMod (p ^ (m + 1 + 1))),
                reduceSL (p := p) (m + 1) (m + 1 + 1) (Nat.le_succ (m + 1)) g = y →
                (g ^ p).1 = 1 + ((p : ZMod (p ^ (m + 1 + 1))) ^ (m + 1)) • A := by
            intro A y hy g hg
            have hexX : ∃ B : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (m + 1 + 1))),
                g.1 = 1 + ((p : ZMod (p ^ (m + 1 + 1))) ^ m) •
                  (A + (p : ZMod (p ^ (m + 1 + 1))) • B) := by
              have hcoeff : ∀ i j, ∃ c : ZMod (p ^ (m + 1 + 1)),
                  g.1 i j = (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (m + 1 + 1)))) i j +
                    (p : ZMod (p ^ (m + 1 + 1))) ^ m *
                      (A i j + (p : ZMod (p ^ (m + 1 + 1))) * c) := by
                intro i j
                set M0 := (1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (m + 1 + 1)))) i j +
                  (p : ZMod (p ^ (m + 1 + 1))) ^ m * A i j
                set diff := g.1 i j - M0
                have hcast : ZMod.castHom (pow_dvd_pow p (Nat.le_succ (m + 1)))
                    (ZMod (p ^ (m + 1))) diff = 0 := by
                  have h1 := congrArg (fun M : SL(2, ZMod (p ^ (m + 1))) => M.1 i j) hg
                  simp only [reduceSL, Matrix.SpecialLinearGroup.map_apply_coe,
                    RingHom.mapMatrix_apply, Matrix.map_apply] at h1
                  dsimp only [diff]
                  rw [map_sub, h1, hy i j]
                  dsimp only [M0]
                  rw [map_add, map_mul, map_pow, map_natCast]
                  fin_cases i <;> fin_cases j <;> simp [-ZMod.castHom_apply]
                have hdvd : p ^ (m + 1) ∣ diff.val := by
                  rw [← ZMod.natCast_eq_zero_iff]
                  have h2 : ZMod.castHom (pow_dvd_pow p (Nat.le_succ (m + 1))) (ZMod (p ^ (m + 1)))
                      (diff.val : ZMod (p ^ (m + 1 + 1))) = 0 := by
                    rwa [ZMod.natCast_zmod_val]
                  rwa [map_natCast] at h2
                obtain ⟨c, hc⟩ := hdvd
                refine ⟨c, ?_⟩
                have hdiff : diff = (p : ZMod (p ^ (m + 1 + 1))) ^ (m + 1) *
                    (c : ZMod (p ^ (m + 1 + 1))) := by
                  rw [← ZMod.natCast_zmod_val diff, hc, Nat.cast_mul, Nat.cast_pow]
                have hpr_eq : (p : ZMod (p ^ (m + 1 + 1))) ^ m * (p : ZMod (p ^ (m + 1 + 1))) =
                    (p : ZMod (p ^ (m + 1 + 1))) ^ (m + 1) := by
                  rw [← pow_succ]
                dsimp [diff, M0] at hdiff
                linear_combination hdiff - (c : ZMod (p ^ (m + 1 + 1))) * hpr_eq
              choose B hB using hcoeff
              refine ⟨Matrix.of B, ?_⟩
              ext i j
              simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
              exact hB i j
            obtain ⟨B, hB⟩ := hexX
            change g.1 ^ p = _
            have hpow_step := one_add_p_pow_pow_p hp5 (m + 1) hr2 (A + (p : ZMod (p ^ (m + 1 + 1))) • B)
            rw [hB]
            refine hpow_step.trans ?_
            rw [smul_add, smul_smul, ← pow_succ]
            have hp0 : (p : ZMod (p ^ (m + 1 + 1))) ^ (m + 1 + 1) = 0 := by
              rw [← Nat.cast_pow, ZMod.natCast_self]
            rw [hp0, zero_smul, add_zero]
          have hkP : kPlus (p := p) (m + 1) ∈ H := by
            obtain ⟨g, hgH, hg_eq⟩ := hlift (kPlus (p := p) m)
            have hpow : g ^ p = kPlus (p := p) (m + 1) := by
              ext i j
              have h := hpow_lift !![0, 1; 0, 0] (kPlus (p := p) m) (fun a b => by
                fin_cases a <;> fin_cases b <;> simp [-ZMod.castHom_apply]) g hg_eq
              rw [h]; fin_cases i <;> fin_cases j <;> simp
            exact hpow ▸ Subgroup.pow_mem H hgH p
          have hkM : kMinus (p := p) (m + 1) ∈ H := by
            obtain ⟨g, hgH, hg_eq⟩ := hlift (kMinus (p := p) m)
            have hpow : g ^ p = kMinus (p := p) (m + 1) := by
              ext i j
              have h := hpow_lift !![0, 0; 1, 0] (kMinus (p := p) m) (fun a b => by
                fin_cases a <;> fin_cases b <;> simp [-ZMod.castHom_apply]) g hg_eq
              rw [h]; fin_cases i <;> fin_cases j <;> simp
            exact hpow ▸ Subgroup.pow_mem H hgH p
          have hkD : kDiag (p := p) (m + 1) hr1 ∈ H := by
            obtain ⟨g, hgH, hg_eq⟩ := hlift (kDiag (p := p) m hm1)
            have hpow : g ^ p = kDiag (p := p) (m + 1) hr1 := by
              ext i j
              have h := hpow_lift !![1, 0; 0, -1] (kDiag (p := p) m hm1) (fun a b => by
                fin_cases a <;> fin_cases b <;> simp [-ZMod.castHom_apply, sub_eq_add_neg]) g hg_eq
              rw [h]; fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]
            exact hpow ▸ Subgroup.pow_mem H hgH p
          rintro x (rfl | rfl | rfl)
          · exact hkP
          · exact hkM
          · exact hkD
      -- Step B: Combine surjectivity mod p^r and ker ≤ H to conclude H = ⊤!
      rw [eq_top_iff]
      intro g _
      have hg_red : reduceSL (p := p) r (r + 1) (Nat.le_succ r) g ∈
          H.map (reduceSL (p := p) r (r + 1) (Nat.le_succ r)) :=
        hH_red ▸ Subgroup.mem_top _
      obtain ⟨h, hhH, hheq⟩ := Subgroup.mem_map.mp hg_red
      have hker : h⁻¹ * g ∈ (reduceSL (p := p) r (r + 1) (Nat.le_succ r)).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hheq, inv_mul_cancel]
      have hg_mem : h * (h⁻¹ * g) ∈ H := Subgroup.mul_mem H hhH (hker_le hker)
      simpa [mul_assoc] using hg_mem

/-- **Perfection of `SL₂(ℤ/p^r ℤ)` (`p ≥ 5`, `r ≥ 1`)**: immediate corollary of Serre's Lifting Lemma! -/
theorem commutator_SL2_pow_eq_top (hp5 : 5 ≤ p) (r : ℕ) (hr : 1 ≤ r) :
    commutator (SL(2, ZMod (p ^ r))) = ⊤ := by
  apply serre_lifting hp5 r hr
  rw [eq_top_iff, ← commutator_SL2_eq_top (p := p) hp5, commutator, Subgroup.commutator_le]
  intro a _ b _
  obtain ⟨a', rfl⟩ := reduceSLOne_surjective (p := p) r hr a
  obtain ⟨b', rfl⟩ := reduceSLOne_surjective (p := p) r hr b
  exact ⟨⁅a', b'⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _),
    by simp [commutatorElement_def]⟩

/-- Surjectivity of reduction `SL(2, ZMod (p^n)) → SL(2, ZMod (p^m))` for `1 ≤ m ≤ n` (`p ≥ 5`). -/
theorem reduceSL_surjective (hp5 : 5 ≤ p) (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    Function.Surjective (reduceSL (p := p) m n hmn) := by
  rw [← MonoidHom.range_eq_top]
  apply serre_lifting hp5 m hm
  rw [MonoidHom.map_range]
  have hcomp : (reduceSLOne (p := p) m hm).comp (reduceSL (p := p) m n hmn) =
      reduceSLOne (p := p) n (le_trans hm hmn) := by
    ext g i j
    simp only [MonoidHom.comp_apply, reduceSLOne, reduceSL,
      Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply]
    exact RingHom.congr_fun
      (ZMod.castHom_comp (show p ∣ p ^ m by simpa using pow_dvd_pow p hm)
        (pow_dvd_pow p hmn)) (g.1 i j)
  rw [hcomp, MonoidHom.range_eq_top]
  exact reduceSLOne_surjective (p := p) n (le_trans hm hmn)

end ReductionMaps

end UniformOpenImage.SerreLifting
