/-
Goursat's Lemma, Ribet's Lemma for arbitrary finite products of non-abelian simple groups,
commutator lifting for perfect central extensions, multi-prime prime-power Serre–Goursat
lifting, and profinite / Tychonoff compactness lifting to infinite adelic products.

All proofs are completely self-contained and sorry-free.
-/

import Mathlib.GroupTheory.Goursat
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Instances.Matrix
import UniformOpenImage.SerreLifting

set_option autoImplicit false

namespace UniformOpenImage.GoursatRibet

open Matrix UniformOpenImage.SL2Theory UniformOpenImage.SerreLifting
open scoped MatrixGroups BigOperators commutatorElement

/-! ### 1. Basic Group Theory Helpers: Single-Coordinate Embeddings & Perfect vs. Solvable -/

/-- Canonical inclusion of the `i`-th factor into a dependent product of groups. -/
def piSingleHom {ι : Type*} [DecidableEq ι] (G : ι → Type*) [∀ i, Group (G i)] (i : ι) :
    G i →* (∀ j, G j) where
  toFun x := Function.update 1 i x
  map_one' := by
    ext j; by_cases h : j = i
    · subst h; simp
    · simp [h]
  map_mul' x y := by
    ext j; by_cases h : j = i
    · subst h; simp
    · simp [h]

@[simp] lemma piSingleHom_apply_same {ι : Type*} [DecidableEq ι] (G : ι → Type*)
    [∀ i, Group (G i)] (i : ι) (x : G i) :
    piSingleHom G i x i = x := by
  simp [piSingleHom]

@[simp] lemma piSingleHom_apply_ne {ι : Type*} [DecidableEq ι] (G : ι → Type*)
    [∀ i, Group (G i)] {i j : ι} (h : j ≠ i) (x : G i) :
    piSingleHom G i x j = 1 := by
  simp [piSingleHom, h]

lemma piSingleHom_commute {ι : Type*} [DecidableEq ι] (G : ι → Type*) [∀ i, Group (G i)]
    {i j : ι} (hij : i ≠ j) (x : G i) (y : G j) :
    piSingleHom G i x * piSingleHom G j y = piSingleHom G j y * piSingleHom G i x := by
  ext k
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [Ne.symm hij]
    · simp [hki, hkj]

lemma piSingleHom_conj_mem {ι : Type*} [DecidableEq ι] (G : ι → Type*) [∀ i, Group (G i)]
    (i : ι) (a : ∀ j, G j) (x : G i) :
    a * piSingleHom G i x * a⁻¹ = piSingleHom G i (a i * x * (a i)⁻¹) := by
  ext k
  by_cases hki : k = i
  · subst hki; simp
  · simp [hki]

lemma pi_mem_of_piSingleHom_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ι → Type*) [∀ i, Group (G i)] (H : Subgroup (∀ j, G j))
    (hH : ∀ i x, piSingleHom G i x ∈ H) : H = ⊤ := by
  rw [eq_top_iff]
  intro g _
  -- Induction on finite support of g
  have hfin : ∀ (S : Finset ι) (f : ∀ j, G j), (∀ j, j ∉ S → f j = 1) → f ∈ H := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro f hf
      have hf1 : f = 1 := by ext j; exact hf j (Finset.notMem_empty j)
      exact hf1 ▸ H.one_mem
    | @insert a s has ih =>
      intro f hf
      let f' : ∀ j, G j := Function.update f a 1
      have hf'_mem : f' ∈ H := ih f' fun j hj => by
        by_cases hja : j = a
        · subst hja; simp [f']
        · simp [f', hja]; exact hf j (by simp [hja, hj])
      have hdecomp : f = piSingleHom G a (f a) * f' := by
        ext j
        by_cases hja : j = a
        · subst hja; simp [f']
        · simp [f', hja]
      rw [hdecomp]
      exact H.mul_mem (hH a (f a)) hf'_mem
  exact hfin Finset.univ g (fun j hj => absurd (Finset.mem_univ j) hj)

/-- A group that is both perfect (`commutator G = ⊤`) and solvable (`Group.IsSolvable G`) is trivial. -/
lemma subsingleton_of_perfect_of_isSolvable {G : Type*} [Group G]
    (hPerf : commutator G = ⊤) [Group.IsSolvable G] : Subsingleton G := by
  have hder : ∀ n : ℕ, derivedSeries G n = ⊤ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [derivedSeries_succ, ih]
      exact hPerf
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := G)
  have hteb : (⊤ : Subgroup G) = ⊥ := (hder n).symm.trans hn
  refine ⟨fun a b => ?_⟩
  have ha : a = 1 := Subgroup.mem_bot.mp (hteb ▸ Subgroup.mem_top a)
  have hb : b = 1 := Subgroup.mem_bot.mp (hteb ▸ Subgroup.mem_top b)
  rw [ha, hb]

/-- The image of a perfect group under a surjective homomorphism is perfect. -/
lemma commutator_eq_top_of_surjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (hG : commutator G = ⊤) :
    commutator H = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := hf y
  have hx : x ∈ commutator G := hG ▸ Subgroup.mem_top x
  rw [commutator, Subgroup.commutator_def] at hx
  refine Subgroup.closure_induction (p := fun a _ => f a ∈ commutator H) ?_ (by simp) ?_ ?_ hx
  · rintro _ ⟨a, _, b, _, rfl⟩
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top (f a)) (Subgroup.mem_top (f b))
  · intro a b _ _ ha hb; rw [map_mul]; exact Subgroup.mul_mem _ ha hb
  · intro a _ ha; rw [map_inv]; exact Subgroup.inv_mem _ ha

/-- A finite product of solvable groups is solvable. -/
instance isSolvable_pi_fintype {ι : Type*} [Fintype ι] (G : ι → Type*)
    [∀ i, Group (G i)] [∀ i, Group.IsSolvable (G i)] : Group.IsSolvable (∀ i, G i) := by
  classical
  have hfin : ∀ (S : Finset ι), Group.IsSolvable (∀ i : S, G i.1) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have : Subsingleton (∀ i : (∅ : Finset ι), G i.1) :=
        ⟨fun a b => funext fun ⟨i, hi⟩ => absurd hi (Finset.notMem_empty i)⟩
      infer_instance
    | @insert a s has ih =>
      have : Group.IsSolvable (∀ i : s, G i.1) := ih
      have : Group.IsSolvable (G a × (∀ i : s, G i.1)) := inferInstance
      let f : (∀ i : (insert a s : Finset ι), G i.1) →* G a × (∀ i : s, G i.1) :=
        { toFun := fun g => (g ⟨a, Finset.mem_insert_self a s⟩,
            fun i => g ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      have hfinj : Function.Injective f := by
        intro g₁ g₂ h
        funext ⟨i, hi⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact (Prod.mk.inj h).1
        · exact congrFun (Prod.mk.inj h).2 ⟨i, his⟩
      exact Group.isSolvable_of_isSolvable_injective hfinj
  have : Group.IsSolvable (∀ i : (Finset.univ : Finset ι), G i.1) := hfin Finset.univ
  let f : (∀ i : ι, G i) →* (∀ i : (Finset.univ : Finset ι), G i.1) :=
    { toFun := fun g i => g i.1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hfinj : Function.Injective f := fun g₁ g₂ h =>
    funext fun i => congrFun h ⟨i, Finset.mem_univ i⟩
  exact Group.isSolvable_of_isSolvable_injective hfinj

/-! ### 2. Goursat Dichotomy for Pairs of Simple Groups -/

/-- For two simple groups `Q₁, Q₂`, a subgroup `I ≤ Q₁ × Q₂` surjecting onto both factors
is either all of `Q₁ × Q₂` or the graph of an isomorphism `Q₁ ≃* Q₂`. -/
theorem goursat_simple_pair {Q₁ Q₂ : Type*} [Group Q₁] [Group Q₂]
    [IsSimpleGroup Q₁] [IsSimpleGroup Q₂]
    (I : Subgroup (Q₁ × Q₂))
    (h1 : Function.Surjective (Prod.fst ∘ I.subtype))
    (h2 : Function.Surjective (Prod.snd ∘ I.subtype)) :
    I = ⊤ ∨ ∃ α : Q₁ ≃* Q₂, ∀ g ∈ I, g.2 = α g.1 := by
  have hN1 : I.goursatFst.Normal := Subgroup.normal_goursatFst h1
  have hN2 : I.goursatSnd.Normal := Subgroup.normal_goursatSnd h2
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal I.goursatSnd hN2 with hbot2 | htop2
  · -- I.goursatSnd = ⊥
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal I.goursatFst hN1 with hbot1 | htop1
    · -- Both kernels are ⊥: I is the graph of an isomorphism Q₁ ≃* Q₂!
      right
      have huniq1 : ∀ x : Q₁, ∃! y : Q₂, (x, y) ∈ I := by
        intro x
        obtain ⟨⟨⟨x', y⟩, hmem⟩, hx⟩ := h1 x
        dsimp at hx; subst hx
        refine ⟨y, hmem, fun y' hy' => ?_⟩
        have hdiv : (1, y⁻¹ * y') ∈ I := by
          simpa using I.mul_mem (I.inv_mem hmem) hy'
        have hmem2 : y⁻¹ * y' ∈ I.goursatSnd := I.mem_goursatSnd.mpr hdiv
        rw [hbot2, Subgroup.mem_bot] at hmem2
        exact (inv_mul_eq_one.mp hmem2).symm
      have huniq2 : ∀ y : Q₂, ∃! x : Q₁, (x, y) ∈ I := by
        intro y
        obtain ⟨⟨⟨x, y'⟩, hmem⟩, hy⟩ := h2 y
        dsimp at hy; subst hy
        refine ⟨x, hmem, fun x' hx' => ?_⟩
        have hdiv : (x⁻¹ * x', 1) ∈ I := by
          simpa using I.mul_mem (I.inv_mem hmem) hx'
        have hmem1 : x⁻¹ * x' ∈ I.goursatFst := I.mem_goursatFst.mpr hdiv
        rw [hbot1, Subgroup.mem_bot] at hmem1
        exact (inv_mul_eq_one.mp hmem1).symm
      choose f hf hf_uniq using huniq1
      choose g hg hg_uniq using huniq2
      refine ⟨{
        toFun := f
        invFun := g
        left_inv := fun x => (hg_uniq (f x) x (hf x)).symm
        right_inv := fun y => (hf_uniq (g y) y (hg y)).symm
        map_mul' := fun x₁ x₂ => by
          exact (hf_uniq (x₁ * x₂) (f x₁ * f x₂) (I.mul_mem (hf x₁) (hf x₂))).symm
      }, fun p hp => hf_uniq p.1 p.2 hp⟩
    · -- I.goursatFst = ⊤: then I = ⊤
      left
      rw [eq_top_iff]
      rintro ⟨a, b⟩ _
      obtain ⟨⟨⟨a₀, b'⟩, hmem⟩, hb⟩ := h2 b
      dsimp at hb; subst hb
      have ha : a * a₀⁻¹ ∈ I.goursatFst := htop1 ▸ Subgroup.mem_top _
      have ha' : (a * a₀⁻¹, 1) ∈ I := I.mem_goursatFst.mp ha
      simpa using I.mul_mem ha' hmem
  · -- I.goursatSnd = ⊤: then I = ⊤
    left
    rw [eq_top_iff]
    rintro ⟨a, b⟩ _
    obtain ⟨⟨⟨a', b₀⟩, hmem⟩, ha⟩ := h1 a
    dsimp at ha; subst ha
    have hb : b₀⁻¹ * b ∈ I.goursatSnd := htop2 ▸ Subgroup.mem_top _
    have hb' : (1, b₀⁻¹ * b) ∈ I := I.mem_goursatSnd.mp hb
    simpa using I.mul_mem hmem hb'

/-- Automatic pairwise surjectivity for non-isomorphic simple groups. -/
theorem surj_pair_of_not_mulEquiv_simple {Q₁ Q₂ : Type*} [Group Q₁] [Group Q₂]
    [IsSimpleGroup Q₁] [IsSimpleGroup Q₂] (hne : IsEmpty (Q₁ ≃* Q₂))
    (I : Subgroup (Q₁ × Q₂))
    (h1 : Function.Surjective (Prod.fst ∘ I.subtype))
    (h2 : Function.Surjective (Prod.snd ∘ I.subtype)) : I = ⊤ := by
  rcases goursat_simple_pair I h1 h2 with htop | ⟨α, _⟩
  · exact htop
  · exact hne.elim α

/-! ### 3. Ribet's Lemma for Arbitrary Finite Products of Non-Abelian Simple Groups -/

private theorem ribet_simple_fin : ∀ (n : ℕ) (Q : Fin n → Type*) [∀ i, Group (Q i)]
    [∀ i, IsSimpleGroup (Q i)] (_hNonAb : ∀ i, ¬ ∀ x y : Q i, x * y = y * x)
    (H : Subgroup (∀ i, Q i))
    (_hSingle : ∀ i, Function.Surjective (fun g : H => g.1 i))
    (_hPair : ∀ i j, i ≠ j → Function.Surjective (fun g : H => (g.1 i, g.1 j))),
    H = ⊤ := by
  intro n
  induction n with
  | zero =>
    intro Q _ _ _ H _ _
    rw [eq_top_iff]
    intro g _
    have : g = 1 := funext fun i => i.elim0
    exact this ▸ H.one_mem
  | succ n ih =>
    intro Q _ _ hNonAb H hSingle hPair
    by_cases hn0 : n = 0
    · subst hn0
      rw [eq_top_iff]
      intro g _
      obtain ⟨⟨h, hhH⟩, heq⟩ := hSingle 0 (g 0)
      have hge : g = h := by
        ext i; fin_cases i; exact heq.symm
      exact hge ▸ hhH
    · -- Split Fin (n + 1) into A = (∀ i : Fin n, Q i.castSucc) and B = Q (Fin.last n)
      let A := ∀ i : Fin n, Q i.castSucc
      let B := Q (Fin.last n)
      let split : (∀ i : Fin (n + 1), Q i) ≃* A × B :=
        { toFun := fun g => (fun i => g i.castSucc, g (Fin.last n))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun g => by
            ext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp
            · simp
          right_inv := fun ⟨a, b⟩ => by
            ext
            · simp
            · simp
          map_mul' := fun _ _ => rfl }
      let I : Subgroup (A × B) := H.map split.toMonoidHom
      -- Projection of I onto A is ⊤ by IH
      have hI1 : Function.Surjective (Prod.fst ∘ I.subtype) := by
        let H_A : Subgroup A := I.map (MonoidHom.fst A B)
        have hHA_top : H_A = ⊤ := by
          apply ih (fun i => Q i.castSucc) (fun i => hNonAb i.castSucc) H_A
          · intro i y
            obtain ⟨⟨g, hgH⟩, hgy⟩ := hSingle i.castSucc y
            exact ⟨⟨fun j => g j.castSucc, ⟨(fun j => g j.castSucc, g (Fin.last n)),
              ⟨g, hgH, rfl⟩, rfl⟩⟩, hgy⟩
          · intro i j hij p
            obtain ⟨⟨g, hgH⟩, hgp⟩ := hPair i.castSucc j.castSucc (Fin.castSucc_injective n |>.ne hij) p
            exact ⟨⟨fun k => g k.castSucc, ⟨(fun k => g k.castSucc, g (Fin.last n)),
              ⟨g, hgH, rfl⟩, rfl⟩⟩, hgp⟩
        intro a
        have ha : a ∈ H_A := hHA_top ▸ Subgroup.mem_top a
        obtain ⟨⟨a', b⟩, hmem, rfl⟩ := Subgroup.mem_map.mp ha
        exact ⟨⟨(a', b), hmem⟩, rfl⟩
      have hI2 : Function.Surjective (Prod.snd ∘ I.subtype) := by
        intro b
        obtain ⟨⟨g, hgH⟩, hgb⟩ := hSingle (Fin.last n) b
        exact ⟨⟨split g, ⟨g, hgH, rfl⟩⟩, hgb⟩
      have hN2 : I.goursatSnd.Normal := Subgroup.normal_goursatSnd hI2
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal I.goursatSnd hN2 with hbot | htop
      · -- I.goursatSnd = ⊥: I is the graph of a surjective homomorphism φ : A →* B
        exfalso
        have huniq : ∀ a : A, ∃! b : B, (a, b) ∈ I := by
          intro a
          obtain ⟨⟨⟨a', b⟩, hmem⟩, ha⟩ := hI1 a
          dsimp at ha; subst ha
          refine ⟨b, hmem, fun b' hb' => ?_⟩
          have hdiv : (1, b⁻¹ * b') ∈ I := by simpa using I.mul_mem (I.inv_mem hmem) hb'
          have h2 : b⁻¹ * b' ∈ I.goursatSnd := I.mem_goursatSnd.mpr hdiv
          rw [hbot, Subgroup.mem_bot] at h2
          exact (inv_mul_eq_one.mp h2).symm
        choose φ_fn hφ_mem hφ_uniq using huniq
        let φ : A →* B :=
          { toFun := φ_fn
            map_one' := (hφ_uniq 1 1 I.one_mem).symm
            map_mul' := fun a₁ a₂ =>
              (hφ_uniq (a₁ * a₂) (φ_fn a₁ * φ_fn a₂) (I.mul_mem (hφ_mem a₁) (hφ_mem a₂))).symm }
        have hφ_surj : Function.Surjective φ := by
          intro b
          obtain ⟨⟨⟨a, b'⟩, hmem⟩, hb⟩ := hI2 b
          dsimp at hb; subst hb
          exact ⟨a, (hφ_uniq a b' hmem).symm⟩
        -- For each i : Fin n, the range K i = (φ ∘ ι_i).range is normal in B, hence ⊥ or ⊤
        have hnormal_K : ∀ i : Fin n, ((φ.comp (piSingleHom (fun k => Q k.castSucc) i)).range).Normal := by
          intro i
          refine ⟨fun y hy b => ?_⟩
          obtain ⟨x, rfl⟩ := hy
          obtain ⟨a, rfl⟩ := hφ_surj b
          refine ⟨a i * x * (a i)⁻¹, ?_⟩
          simp only [MonoidHom.comp_apply]
          rw [← map_inv, ← map_mul, ← map_mul, piSingleHom_conj_mem]
        have hK_dich : ∀ i : Fin n,
            (φ.comp (piSingleHom (fun k => Q k.castSucc) i)).range = ⊥ ∨
            (φ.comp (piSingleHom (fun k => Q k.castSucc) i)).range = ⊤ := fun i =>
          IsSimpleGroup.eq_bot_or_eq_top_of_normal _ (hnormal_K i)
        -- At least one coordinate i₀ has range = ⊤ (otherwise φ = 1, contradicting surjectivity onto nontrivial B)
        have hex_top : ∃ i₀ : Fin n, (φ.comp (piSingleHom (fun k => Q k.castSucc) i₀)).range = ⊤ := by
          by_contra hall
          push Not at hall
          have hbot_all : ∀ i : Fin n, (φ.comp (piSingleHom (fun k => Q k.castSucc) i)).range = ⊥ :=
            fun i => (hK_dich i).resolve_right (hall i)
          have hker_top : φ.ker = ⊤ := by
            apply pi_mem_of_piSingleHom_mem
            intro i x
            rw [MonoidHom.mem_ker]
            have hx : φ (piSingleHom (fun k => Q k.castSucc) i x) ∈
                (φ.comp (piSingleHom (fun k => Q k.castSucc) i)).range := ⟨x, rfl⟩
            rw [hbot_all i, Subgroup.mem_bot] at hx
            exact hx
          obtain ⟨b₁, b₂, hne⟩ := exists_pair_ne B
          obtain ⟨a₁, rfl⟩ := hφ_surj b₁
          obtain ⟨a₂, rfl⟩ := hφ_surj b₂
          have h1 : φ a₁ = 1 := MonoidHom.mem_ker.mp (hker_top ▸ Subgroup.mem_top a₁)
          have h2 : φ a₂ = 1 := MonoidHom.mem_ker.mp (hker_top ▸ Subgroup.mem_top a₂)
          exact hne (h1.trans h2.symm)
        obtain ⟨i₀, hi₀⟩ := hex_top
        -- Every other coordinate j ≠ i₀ has range = ⊥ (otherwise B would be abelian!)
        have hother_bot : ∀ j : Fin n, j ≠ i₀ →
            (φ.comp (piSingleHom (fun k => Q k.castSucc) j)).range = ⊥ := by
          intro j hji
          rcases hK_dich j with hbotj | htopj
          · exact hbotj
          · exfalso
            apply hNonAb (Fin.last n)
            intro b₁ b₂
            have hb₁ : b₁ ∈ (φ.comp (piSingleHom (fun k => Q k.castSucc) i₀)).range :=
              hi₀ ▸ Subgroup.mem_top b₁
            have hb₂ : b₂ ∈ (φ.comp (piSingleHom (fun k => Q k.castSucc) j)).range :=
              htopj ▸ Subgroup.mem_top b₂
            obtain ⟨x, rfl⟩ := hb₁
            obtain ⟨y, rfl⟩ := hb₂
            simp only [MonoidHom.comp_apply, ← map_mul]
            rw [piSingleHom_commute _ hji.symm]
        -- Therefore φ a depends only on a i₀; in particular a i₀ = 1 ⟹ φ a = 1!
        have hφ_of_one : ∀ a : A, a i₀ = 1 → φ a = 1 := by
          intro a hai
          -- Every a with a i₀ = 1 lies in the subgroup generated by piSingleHom j (j ≠ i₀)
          let K : Subgroup A := φ.ker
          have hgen : ∀ (S : Finset (Fin n)) (f : A), (∀ j, j ∉ S → f j = 1) → f i₀ = 1 → f ∈ K := by
            intro S
            induction S using Finset.induction_on with
            | empty =>
              intro f hf _
              have : f = 1 := by ext j; exact hf j (Finset.notMem_empty j)
              exact this ▸ K.one_mem
            | @insert c s hcs ihS =>
              intro f hf hfi0
              by_cases hci : c = i₀
              · subst hci
                exact ihS f (fun j hj => by
                  by_cases hjc : j = c
                  · subst hjc; exact hfi0
                  · exact hf j (by simp [hjc, hj])) hfi0
              · let f' : A := Function.update f c 1
                have hf'K : f' ∈ K := ihS f' (fun j hj => by
                  by_cases hjc : j = c
                  · subst hjc; simp [f']
                  · simp [f', hjc]; exact hf j (by simp [hjc, hj])) (by simp [f', Ne.symm hci, hfi0])
                have hfcK : piSingleHom (fun k => Q k.castSucc) c (f c) ∈ K := by
                  rw [MonoidHom.mem_ker]
                  have hx : φ (piSingleHom (fun k => Q k.castSucc) c (f c)) ∈
                      (φ.comp (piSingleHom (fun k => Q k.castSucc) c)).range := ⟨f c, rfl⟩
                  rw [hother_bot c hci, Subgroup.mem_bot] at hx
                  exact hx
                have hdecomp : f = piSingleHom (fun k => Q k.castSucc) c (f c) * f' := by
                  funext j; rw [Pi.mul_apply]
                  by_cases hjc : j = c
                  · subst hjc; simp [f']
                  · simp [f', hjc]
                rw [hdecomp]
                exact K.mul_mem hfcK hf'K
          exact hgen Finset.univ a (fun j hj => absurd (Finset.mem_univ j) hj) hai
        -- Contradict pairwise surjectivity at (i₀.castSucc, Fin.last n)!
        obtain ⟨b₁, b₂, hne⟩ := exists_pair_ne B
        have hb0 : ∃ b₀ : B, b₀ ≠ 1 := by
          by_cases h1 : b₁ = 1
          · exact ⟨b₂, fun h2 => hne (h1.trans h2.symm)⟩
          · exact ⟨b₁, h1⟩
        obtain ⟨b₀, hb₀⟩ := hb0
        obtain ⟨⟨g, hgH⟩, hgp⟩ := hPair i₀.castSucc (Fin.last n) (Fin.castSucc_ne_last i₀) (1, b₀)
        have hg1 : g i₀.castSucc = 1 := (Prod.mk.inj hgp).1
        have hg2 : g (Fin.last n) = b₀ := (Prod.mk.inj hgp).2
        have hmemI : (fun j : Fin n => g j.castSucc, g (Fin.last n)) ∈ I := ⟨g, hgH, rfl⟩
        have heq : g (Fin.last n) = φ (fun j : Fin n => g j.castSucc) := hφ_uniq _ _ hmemI
        rw [hg2, hφ_of_one _ hg1] at heq
        exact hb₀ heq
      · -- I.goursatSnd = ⊤: I = ⊤, hence H = ⊤!
        have hItop : I = ⊤ := by
          rw [eq_top_iff]
          rintro ⟨a, b⟩ _
          obtain ⟨⟨⟨a', b₀⟩, hmem⟩, ha⟩ := hI1 a
          dsimp at ha; subst ha
          have hb : (1, b₀⁻¹ * b) ∈ I := I.mem_goursatSnd.mp (htop ▸ Subgroup.mem_top _)
          simpa using I.mul_mem hmem hb
        rw [eq_top_iff]
        intro g _
        have hgI : split g ∈ I := hItop ▸ Subgroup.mem_top _
        obtain ⟨h, hhH, hheq⟩ := Subgroup.mem_map.mp hgI
        exact (split.injective hheq) ▸ hhH

/-- **Ribet's Lemma for arbitrary finite products of non-abelian simple groups**. -/
theorem ribet_simple_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : ι → Type*) [∀ i, Group (Q i)] [∀ i, IsSimpleGroup (Q i)]
    (hNonAb : ∀ i, ¬ ∀ x y : Q i, x * y = y * x)
    (H : Subgroup (∀ i, Q i))
    (hSingle : ∀ i, Function.Surjective (fun g : H => g.1 i))
    (hPair : ∀ i j, i ≠ j → Function.Surjective (fun g : H => (g.1 i, g.1 j))) :
    H = ⊤ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let reidx : (∀ i : ι, Q i) ≃* (∀ k : Fin (Fintype.card ι), Q (e.symm k)) :=
    { toFun := fun g k => g (e.symm k)
      invFun := fun g i => e.symm_apply_apply i ▸ g (e i)
      left_inv := fun g => funext fun i => by
        dsimp
        exact eq_of_heq ((eqRec_heq (e.symm_apply_apply i) (g (e.symm (e i)))).trans
          (by rw [Equiv.symm_apply_apply]))
      right_inv := fun g => funext fun k => by
        dsimp
        exact eq_of_heq ((eqRec_heq (e.symm_apply_apply (e.symm k)) (g (e (e.symm k)))).trans
          (by rw [Equiv.apply_symm_apply]))
      map_mul' := fun _ _ => rfl }
  have htop : H.map reidx.toMonoidHom = ⊤ := by
    apply ribet_simple_fin (Fintype.card ι) (fun k => Q (e.symm k))
      (fun k => hNonAb (e.symm k))
    · intro k y
      obtain ⟨⟨g, hgH⟩, hgy⟩ := hSingle (e.symm k) y
      exact ⟨⟨reidx g, ⟨g, hgH, rfl⟩⟩, hgy⟩
    · intro k₁ k₂ hne p
      obtain ⟨⟨g, hgH⟩, hgp⟩ := hPair (e.symm k₁) (e.symm k₂) (e.symm.injective.ne hne) p
      exact ⟨⟨reidx g, ⟨g, hgH, rfl⟩⟩, hgp⟩
  rw [eq_top_iff]
  intro g _
  have hg : reidx g ∈ H.map reidx.toMonoidHom := htop ▸ Subgroup.mem_top _
  obtain ⟨h, hhH, hheq⟩ := Subgroup.mem_map.mp hg
  exact (reidx.injective hheq) ▸ hhH

/-! ### 4. Commutator Lifting for Perfect Central Extensions -/

/-- If each `S i` is perfect and `Z i` is central in `S i`, then any subgroup `H ≤ ∏ᵢ S i`
surjecting onto `∏ᵢ (S i / Z i)` equals `⊤`. -/
theorem eq_top_of_perfect_and_central_quotient_surj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Type*) [∀ i, Group (S i)]
    (Z : ∀ i, Subgroup (S i)) [∀ i, (Z i).Normal]
    (hZ : ∀ i, Z i ≤ Subgroup.center (S i))
    (hPerf : ∀ i, commutator (S i) = ⊤)
    (H : Subgroup (∀ i, S i))
    (hSurj : Function.Surjective (fun g : H => fun i => (QuotientGroup.mk (g.1 i) : S i ⧸ Z i))) :
    H = ⊤ := by
  have hcomm_mem : ∀ a b : ∀ i, S i, ⁅a, b⁆ ∈ H := by
    intro a b
    obtain ⟨⟨h₁, hh₁⟩, heq₁⟩ := hSurj (fun i => QuotientGroup.mk (a i))
    obtain ⟨⟨h₂, hh₂⟩, heq₂⟩ := hSurj (fun i => QuotientGroup.mk (b i))
    have hz₁ : ∀ i, (h₁ i)⁻¹ * a i ∈ Z i := fun i =>
      QuotientGroup.eq.mp (congrFun heq₁ i)
    have hz₂ : ∀ i, (h₂ i)⁻¹ * b i ∈ Z i := fun i =>
      QuotientGroup.eq.mp (congrFun heq₂ i)
    have heq : ⁅a, b⁆ = ⁅h₁, h₂⁆ := by
      ext i
      have c₁ : ∀ x : S i, ((h₁ i)⁻¹ * a i) * x = x * ((h₁ i)⁻¹ * a i) := fun x =>
        (Subgroup.mem_center_iff.mp (hZ i (hz₁ i)) x).symm
      have c₂ : ∀ x : S i, ((h₂ i)⁻¹ * b i) * x = x * ((h₂ i)⁻¹ * b i) := fun x =>
        (Subgroup.mem_center_iff.mp (hZ i (hz₂ i)) x).symm
      have ha : a i = h₁ i * ((h₁ i)⁻¹ * a i) := by group
      have hb : b i = h₂ i * ((h₂ i)⁻¹ * b i) := by group
      set z₁ := (h₁ i)⁻¹ * a i
      set z₂ := (h₂ i)⁻¹ * b i
      simp only [commutatorElement_def, Pi.mul_apply, Pi.inv_apply]
      rw [ha, hb, _root_.mul_inv_rev (h₁ i) z₁, _root_.mul_inv_rev (h₂ i) z₂]
      calc (h₁ i * z₁) * (h₂ i * z₂) * (z₁⁻¹ * (h₁ i)⁻¹) * (z₂⁻¹ * (h₂ i)⁻¹)
          = h₁ i * (z₁ * h₂ i) * z₂ * z₁⁻¹ * (h₁ i)⁻¹ * z₂⁻¹ * (h₂ i)⁻¹ := by group
        _ = h₁ i * (h₂ i * z₁) * z₂ * z₁⁻¹ * (h₁ i)⁻¹ * z₂⁻¹ * (h₂ i)⁻¹ := by rw [c₁]
        _ = h₁ i * h₂ i * (z₁ * z₂) * z₁⁻¹ * (h₁ i)⁻¹ * z₂⁻¹ * (h₂ i)⁻¹ := by group
        _ = h₁ i * h₂ i * (z₂ * z₁) * z₁⁻¹ * (h₁ i)⁻¹ * z₂⁻¹ * (h₂ i)⁻¹ := by rw [c₁]
        _ = h₁ i * h₂ i * (z₂ * (h₁ i)⁻¹) * z₂⁻¹ * (h₂ i)⁻¹ := by group
        _ = h₁ i * h₂ i * ((h₁ i)⁻¹ * z₂) * z₂⁻¹ * (h₂ i)⁻¹ := by rw [c₂]
        _ = h₁ i * h₂ i * (h₁ i)⁻¹ * (h₂ i)⁻¹ := by group
    rw [heq]
    exact H.mul_mem (H.mul_mem (H.mul_mem hh₁ hh₂) (H.inv_mem hh₁)) (H.inv_mem hh₂)
  apply pi_mem_of_piSingleHom_mem
  intro i x
  have hx : x ∈ commutator (S i) := hPerf i ▸ Subgroup.mem_top x
  rw [commutator, Subgroup.commutator_def] at hx
  refine Subgroup.closure_induction (p := fun y _ => piSingleHom S i y ∈ H) ?_ (by simp) ?_ ?_ hx
  · rintro _ ⟨a, _, b, _, rfl⟩
    have : piSingleHom S i ⁅a, b⁆ = ⁅piSingleHom S i a, piSingleHom S i b⁆ := by
      simp [commutatorElement_def]
    rw [this]
    exact hcomm_mem _ _
  · intro y₁ y₂ _ _ h1 h2; rw [map_mul]; exact H.mul_mem h1 h2
  · intro y _ hy; rw [map_inv]; exact H.inv_mem hy

/-- Combining Ribet's Lemma + Commutator Lifting for `∏ᵢ SL₂(𝔽_{pᵢ})`. -/
theorem ribet_SL2_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] (hp5 : ∀ i, 5 ≤ p i)
    (H : Subgroup (∀ i, SL(2, ZMod (p i))))
    (hSingle : ∀ i, Function.Surjective (fun g : H => g.1 i))
    (hPair : ∀ i j, i ≠ j → p i = p j →
      Function.Surjective (fun g : H => (g.1 i, g.1 j))) :
    H = ⊤ := by
  haveI : ∀ i, IsSimpleGroup (PSL2 (ZMod (p i))) := fun i => isSimpleGroup_PSL2 (hp5 i)
  have hNonAb : ∀ i, ¬ ∀ x y : PSL2 (ZMod (p i)), x * y = y * x := fun i hcomm =>
    not_comm_PSL2 (hp5 i) (hcomm _ _)
  let proj : (∀ i, SL(2, ZMod (p i))) →* (∀ i, PSL2 (ZMod (p i))) :=
    { toFun := fun g i => toPSL2 (ZMod (p i)) (g i)
      map_one' := by ext i; exact map_one _
      map_mul' := fun g₁ g₂ => by ext i; exact map_mul _ _ _ }
  have hProjTop : H.map proj = ⊤ := by
    apply ribet_simple_pi (fun i => PSL2 (ZMod (p i))) hNonAb (H.map proj)
    · intro i y
      obtain ⟨g, rfl⟩ := toPSL2_surjective (ZMod (p i)) y
      obtain ⟨⟨h, hhH⟩, heq⟩ := hSingle i g
      dsimp at heq
      exact ⟨⟨proj h, ⟨h, hhH, rfl⟩⟩, by simp [proj, heq]⟩
    · intro i j hij
      by_cases hpeq : p i = p j
      · rintro ⟨y₁, y₂⟩
        obtain ⟨g₁, rfl⟩ := toPSL2_surjective (ZMod (p i)) y₁
        obtain ⟨g₂, rfl⟩ := toPSL2_surjective (ZMod (p j)) y₂
        obtain ⟨⟨h, hhH⟩, heq⟩ := hPair i j hij hpeq (g₁, g₂)
        dsimp at heq
        exact ⟨⟨proj h, ⟨h, hhH, rfl⟩⟩, by
          ext
          · simp [proj, (Prod.mk.inj heq).1]
          · simp [proj, (Prod.mk.inj heq).2]⟩
      · -- Distinct primes p i ≠ p j: automatic surjectivity since PSL₂(𝔽_{p_i}) ≇ PSL₂(𝔽_{p_j})!
        let pairHom : (∀ k, PSL2 (ZMod (p k))) →* PSL2 (ZMod (p i)) × PSL2 (ZMod (p j)) :=
          { toFun := fun g => (g i, g j)
            map_one' := rfl
            map_mul' := fun _ _ => rfl }
        let I : Subgroup (PSL2 (ZMod (p i)) × PSL2 (ZMod (p j))) := (H.map proj).map pairHom
        have hI1 : Function.Surjective (Prod.fst ∘ I.subtype) := by
          intro y
          obtain ⟨g, rfl⟩ := toPSL2_surjective (ZMod (p i)) y
          obtain ⟨⟨h, hhH⟩, heq⟩ := hSingle i g
          dsimp at heq
          exact ⟨⟨pairHom (proj h), ⟨proj h, ⟨h, hhH, rfl⟩, rfl⟩⟩, by simp [pairHom, proj, heq]⟩
        have hI2 : Function.Surjective (Prod.snd ∘ I.subtype) := by
          intro y
          obtain ⟨g, rfl⟩ := toPSL2_surjective (ZMod (p j)) y
          obtain ⟨⟨h, hhH⟩, heq⟩ := hSingle j g
          dsimp at heq
          exact ⟨⟨pairHom (proj h), ⟨proj h, ⟨h, hhH, rfl⟩, rfl⟩⟩, by simp [pairHom, proj, heq]⟩
        have hItop : I = ⊤ :=
          surj_pair_of_not_mulEquiv_simple (not_mulEquiv_PSL2_of_ne (hp5 i) (hp5 j) hpeq) I hI1 hI2
        intro q
        have hq : q ∈ I := hItop ▸ Subgroup.mem_top q
        obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hq
        exact ⟨⟨x, hx⟩, rfl⟩
  apply eq_top_of_perfect_and_central_quotient_surj (fun i => SL(2, ZMod (p i)))
    (fun i => centerSL2 (ZMod (p i)))
  · intro i g hg
    rw [Subgroup.mem_center_iff]
    rcases hg with rfl | rfl <;> intro x <;> simp
  · intro i; exact commutator_SL2_eq_top (hp5 i)
  · intro y
    have hy : y ∈ H.map proj := hProjTop ▸ Subgroup.mem_top y
    obtain ⟨g, hgH, rfl⟩ := Subgroup.mem_map.mp hy
    exact ⟨⟨g, hgH⟩, rfl⟩

/-! ### 5. Multi-Prime Prime-Power Goursat–Serre Lifting -/

/-- Abstract Goursat splitting: if `A` is perfect, `B` is solvable, and `L ≤ A × B`
projects surjectively onto `A`, then `A × {1} ≤ L`. -/
private lemma goursat_fst_eq_top_of_perfect_of_isSolvable {A B : Type*} [Group A] [Group B]
    (hPerf : commutator A = ⊤) [Group.IsSolvable B]
    (L : Subgroup (A × B)) (hL1 : Function.Surjective (Prod.fst ∘ L.subtype)) :
    ∀ x : A, (x, (1 : B)) ∈ L := by
  let B' : Subgroup B := L.map (MonoidHom.snd A B)
  have : Group.IsSolvable B' := inferInstance
  let L' : Subgroup (A × B') :=
    { carrier := {p | (p.1, p.2.1) ∈ L}
      one_mem' := L.one_mem
      mul_mem' := fun h1 h2 => L.mul_mem h1 h2
      inv_mem' := fun h => L.inv_mem h }
  have hL'1 : Function.Surjective (Prod.fst ∘ L'.subtype) := by
    intro a
    obtain ⟨⟨⟨a', b⟩, hmem⟩, ha⟩ := hL1 a
    dsimp at ha; subst ha
    exact ⟨⟨(a', ⟨b, ⟨(a', b), hmem, rfl⟩⟩), hmem⟩, rfl⟩
  have hL'2 : Function.Surjective (Prod.snd ∘ L'.subtype) := by
    rintro ⟨b, ⟨⟨a, b'⟩, hmem, rfl⟩⟩
    exact ⟨⟨(a, ⟨b', ⟨(a, b'), hmem, rfl⟩⟩), hmem⟩, rfl⟩
  have : L'.goursatFst.Normal := Subgroup.normal_goursatFst hL'1
  have : L'.goursatSnd.Normal := Subgroup.normal_goursatSnd hL'2
  obtain ⟨eG, _⟩ := Subgroup.goursat_surjective hL'1 hL'2
  have : Group.IsSolvable (B' ⧸ L'.goursatSnd) := inferInstance
  have : Group.IsSolvable (A ⧸ L'.goursatFst) :=
    Group.isSolvable_of_isSolvable_injective (f := eG.toMonoidHom) eG.injective
  have hPerfQ : commutator (A ⧸ L'.goursatFst) = ⊤ :=
    commutator_eq_top_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _) hPerf
  haveI : Subsingleton (A ⧸ L'.goursatFst) := subsingleton_of_perfect_of_isSolvable hPerfQ
  intro x
  have hx1 : (QuotientGroup.mk x : A ⧸ L'.goursatFst) = 1 := Subsingleton.elim _ _
  have hxN : x ∈ L'.goursatFst := (QuotientGroup.eq_one_iff x).mp hx1
  exact L'.mem_goursatFst.mp hxN

/-- **Multi-Prime Prime-Power Lifting Theorem**:
Let `p : ι → ℕ` be primes `≥ 5` and `r : ι → ℕ` exponents `≥ 1` on a finite index set `ι`.
If `H ≤ ∏ᵢ SL₂(ℤ / pᵢ^{rᵢ} ℤ)` surjects onto `∏ᵢ SL₂(𝔽_{pᵢ})`, then `H = ⊤`! -/
theorem multi_prime_serre_lifting {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] (hp5 : ∀ i, 5 ≤ p i)
    (r : ι → ℕ) (hr : ∀ i, 1 ≤ r i)
    (H : Subgroup (∀ i, SL(2, ZMod (p i ^ r i))))
    (hModP : Function.Surjective
      (fun g : H => fun i => reduceSLOne (p := p i) (r i) (hr i) (g.1 i))) :
    H = ⊤ := by
  apply pi_mem_of_piSingleHom_mem
  intro j
  -- Consider L_j ≤ A × B consisting of g ∈ H with g i ∈ ker(reduceSLOne) for all i ≠ j
  let A := SL(2, ZMod (p j ^ r j))
  let B := ∀ i : {i : ι // i ≠ j}, (reduceSLOne (p := p i.1) (r i.1) (hr i.1)).ker
  let L : Subgroup (A × B) :=
    { carrier := {ab | ∃ g ∈ H, g j = ab.1 ∧ ∀ i : {i : ι // i ≠ j}, g i.1 = (ab.2 i).1}
      one_mem' := ⟨1, H.one_mem, rfl, fun _ => rfl⟩
      mul_mem' := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨g₁, hg₁, h₁j, h₁o⟩ ⟨g₂, hg₂, h₂j, h₂o⟩
        exact ⟨g₁ * g₂, H.mul_mem hg₁ hg₂, by simp [h₁j, h₂j], fun i => by
          rw [Pi.mul_apply, h₁o i, h₂o i]; rfl⟩
      inv_mem' := by
        rintro ⟨a, b⟩ ⟨g, hg, hj, ho⟩
        exact ⟨g⁻¹, H.inv_mem hg, by simp [hj], fun i => by
          rw [Pi.inv_apply, ho i]; rfl⟩ }
  -- Step 1: Projection of L onto A is all of A (by Serre's Lifting Lemma!)
  have hL1 : Function.Surjective (Prod.fst ∘ L.subtype) := by
    let LA : Subgroup A := L.map (MonoidHom.fst A B)
    have hLA_top : LA = ⊤ := by
      apply serre_lifting (hp5 j) (r j) (hr j) LA
      rw [eq_top_iff]
      intro y _
      obtain ⟨⟨g, hgH⟩, hgy⟩ := hModP (Function.update 1 j y)
      have hker : ∀ i : {i : ι // i ≠ j}, g i.1 ∈ (reduceSLOne (p := p i.1) (r i.1) (hr i.1)).ker := by
        intro i
        rw [MonoidHom.mem_ker]
        have := congrFun hgy i.1
        simpa [i.2] using this
      let b : B := fun i => ⟨g i.1, hker i⟩
      have hmemL : (g j, b) ∈ L := ⟨g, hgH, rfl, fun _ => rfl⟩
      have hmemLA : g j ∈ LA := ⟨(g j, b), hmemL, rfl⟩
      have hgj : reduceSLOne (p := p j) (r j) (hr j) (g j) = y := by
        have := congrFun hgy j
        simpa using this
      exact ⟨g j, hmemLA, hgj⟩
    intro a
    have ha : a ∈ LA := hLA_top ▸ Subgroup.mem_top a
    obtain ⟨⟨a', b⟩, hmem, rfl⟩ := Subgroup.mem_map.mp ha
    exact ⟨⟨(a', b), hmem⟩, rfl⟩
  -- Step 2: B is a finite product of solvable congruence kernels, hence solvable!
  have hSolvB : Group.IsSolvable B := by
    have : ∀ i : {i : ι // i ≠ j}, Group.IsSolvable (reduceSLOne (p := p i.1) (r i.1) (hr i.1)).ker :=
      fun i => isSolvable_ker_reduceSLOne (r i.1) (hr i.1)
    exact isSolvable_pi_fintype _
  -- Step 3: Apply abstract Goursat splitting (A perfect, B solvable) to get (x, 1) ∈ L!
  intro x
  have hxL : (x, (1 : B)) ∈ L :=
    goursat_fst_eq_top_of_perfect_of_isSolvable (commutator_SL2_pow_eq_top (hp5 j) (r j) (hr j)) L hL1 x
  obtain ⟨g, hgH, hgj, hgo⟩ := hxL
  have hgeq : g = piSingleHom (fun i => SL(2, ZMod (p i ^ r i))) j x := by
    funext i
    by_cases hij : i = j
    · subst hij; simp [hgj]
    · simp only [piSingleHom_apply_ne _ hij]
      exact hgo ⟨i, hij⟩
  exact hgeq ▸ hgH

/-! ### 6. Profinite / Tychonoff Compactness Lifting to Infinite Adelic Products -/

/-- Entrywise `mod p^r` reduction `SL(2, ℤ_[p]) →* SL(2, ZMod (p^r))`. -/
noncomputable def padicToZModPowSL (p : ℕ) [Fact p.Prime] (r : ℕ) :
    SL(2, ℤ_[p]) →* SL(2, ZMod (p ^ r)) :=
  Matrix.SpecialLinearGroup.map (PadicInt.toZModPow r)

/-- **Profinite / Adelic Density-to-Surjectivity Lifting Theorem**:
Let `Γ` be a compact topological group, `I` any index type (finite or infinite), and
`P` any set of primes. If `ρ : Γ →* ∀ i : I, ∀ p : P, SL(2, ℤ_[p.1])` is continuous and
for every finite `F : Finset I`, finite `Q : Finset P`, and `r ≥ 1` the mod-`p^r` projection
onto `∀ i : F, ∀ p : Q, SL(2, ZMod (p.1 ^ r))` is surjective, then `ρ` is **surjective** onto
the entire (possibly infinite) adelic product `∀ i : I, ∀ p : P, SL(2, ℤ_[p.1])`! -/
theorem adelic_surjective_of_finite_mod_pow_surj
    {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
    {I : Type*} {P : Set ℕ} [∀ p : P, Fact p.1.Prime]
    (ρ : Γ →* ∀ i : I, ∀ p : P, SL(2, ℤ_[p.1]))
    (hCont : Continuous ρ)
    (hFinSurj : ∀ (F : Finset I) (Q : Finset P) (r : ℕ), 1 ≤ r →
      Function.Surjective (fun γ : Γ => fun (i : F) (p : Q) =>
        padicToZModPowSL p.1.1 r (ρ γ i.1 p.1))) :
    Function.Surjective ρ := by
  intro x
  -- The range of ρ is compact (continuous image of compact Γ) in a T2 space, hence closed.
  have hClosed : IsClosed (Set.range ρ) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image hCont).isClosed
  -- Show x ∈ closure (Set.range ρ) = Set.range ρ
  rw [← Set.mem_range, ← hClosed.closure_eq, mem_closure_iff]
  intro U hUopen hxU
  -- Unpack product topology on I
  rw [isOpen_pi_iff] at hUopen
  obtain ⟨F, V, hV, hFV_sub⟩ := hUopen x hxU
  -- For each i ∈ F, unpack product topology on P
  have hV_pi : ∀ i ∈ F, ∃ (Q : Finset P) (W : (p : P) → Set (SL(2, ℤ_[p.1]))),
      (∀ p ∈ Q, IsOpen (W p) ∧ x i p ∈ W p) ∧
      Set.pi (↑Q) W ⊆ V i := by
    intro i hi
    have ⟨hVopen, hxV⟩ := hV i hi
    rw [isOpen_pi_iff] at hVopen
    exact hVopen (x i) hxV
  choose Qf Wf hWf hWf_sub using hV_pi
  -- Union of all finite prime sets over i ∈ F
  classical
  let Q : Finset P := F.biUnion (fun i => if hi : i ∈ F then Qf i hi else ∅)
  -- For each i ∈ F and p ∈ Qf i hi, Wf i hi p is open in SL(2, ℤ_[p]) ⊆ Matrix (Fin 2) (Fin 2) ℤ_[p]
  -- Extract a uniform exponent r ≥ 1 such that congruence mod p^r lands inside Wf i hi p!
  have hrad : ∀ (i : I) (hi : i ∈ F) (p : P) (hp : p ∈ Qf i hi),
      ∃ r : ℕ, 1 ≤ r ∧ ∀ g : SL(2, ℤ_[p.1]),
        padicToZModPowSL p.1 r g = padicToZModPowSL p.1 r (x i p) → g ∈ Wf i hi p := by
    intro i hi p hp
    have ⟨hWopen, hxW⟩ := hWf i hi p hp
    obtain ⟨T, hTopen, hT_eq⟩ :=
      ((Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℤ_[p.1])).isInducing.isOpen_iff).mp hWopen
    have hxT : (x i p).1 ∈ T := by
      change x i p ∈ Subtype.val ⁻¹' T
      rw [hT_eq]; exact hxW
    -- Unpack product topology on Matrix (Fin 2) (Fin 2) ℤ_[p] = Fin 2 → Fin 2 → ℤ_[p]
    obtain ⟨Ia, Ta, hTa, hTa_sub⟩ :=
      isOpen_pi_iff.mp (hTopen : @IsOpen (Fin 2 → Fin 2 → ℤ_[p.1]) Pi.topologicalSpace T) (x i p).1 hxT
    have hTa_pi : ∀ a : Fin 2, ∃ (U : Fin 2 → Set ℤ_[p.1]),
        (∀ b : Fin 2, IsOpen (U b) ∧ (x i p).1 a b ∈ U b) ∧
        (∀ row : Fin 2 → ℤ_[p.1], (∀ b, row b ∈ U b) → a ∈ Ia → row ∈ Ta a) := by
      intro a
      by_cases ha : a ∈ Ia
      · obtain ⟨hTa_open, hxTa⟩ := hTa a ha
        rw [isOpen_pi_iff] at hTa_open
        obtain ⟨Ib, U, hU, hU_sub⟩ := hTa_open ((x i p).1 a) hxTa
        refine ⟨fun b => if b ∈ Ib then U b else Set.univ, fun b => ?_, fun row hrow _ => ?_⟩
        · by_cases hb : b ∈ Ib
          · simp [hb, hU b hb]
          · simp [hb]
        · apply hU_sub
          intro b hb
          have hb' : b ∈ Ib := hb
          simpa [hb'] using hrow b
      · exact ⟨fun _ => Set.univ, fun _ => ⟨isOpen_univ, trivial⟩, fun _ _ ha' => absurd ha' ha⟩
    choose U hU hU_sub using hTa_pi
    have hBall : ∀ a b : Fin 2, ∃ ε : ℝ, 0 < ε ∧ Metric.ball ((x i p).1 a b) ε ⊆ U a b :=
      fun a b => Metric.isOpen_iff.mp (hU a b).1 ((x i p).1 a b) (hU a b).2
    choose εFn hεpos hεsub using hBall
    let ε : ℝ := min (min (εFn 0 0) (εFn 0 1)) (min (εFn 1 0) (εFn 1 1))
    have hε_pos : 0 < ε :=
      lt_min (lt_min (hεpos 0 0) (hεpos 0 1)) (lt_min (hεpos 1 0) (hεpos 1 1))
    have hε_le : ∀ a b : Fin 2, ε ≤ εFn a b := by
      intro a b; fin_cases a <;> fin_cases b
      · exact le_trans (min_le_left _ _) (min_le_left _ _)
      · exact le_trans (min_le_left _ _) (min_le_right _ _)
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact le_trans (min_le_right _ _) (min_le_right _ _)
    -- Pick r ≥ 1 so that (p : ℝ) ^ (-(r : ℤ)) < ε
    obtain ⟨r₀, hr₀⟩ := exists_nat_gt (1 / ε)
    let r : ℕ := max 1 r₀
    have hlt : (p.1 : ℝ) ^ (-(r : ℤ)) < ε := by
      have hp2 : (2 : ℕ) ≤ p.1 := (Fact.out : p.1.Prime).two_le
      have hpow_gt : (r₀ : ℝ) < (p.1 : ℝ) ^ r := by
        have h1 : r₀ ≤ r := le_max_right 1 r₀
        have h2 : r < 2 ^ r := Nat.lt_two_pow_self
        have h3 : 2 ^ r ≤ p.1 ^ r := Nat.pow_le_pow_left hp2 r
        exact_mod_cast lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
      have hpos : (0 : ℝ) < (p.1 : ℝ) ^ r := by positivity
      have h1 : 1 / ε < (p.1 : ℝ) ^ r := lt_trans hr₀ hpow_gt
      rw [zpow_neg, zpow_natCast, inv_lt_comm₀ hpos hε_pos]
      simpa [one_div] using h1
    refine ⟨r, le_max_left _ _, fun g hcongr => ?_⟩
    rw [← hT_eq]
    change g.1 ∈ T
    apply hTa_sub
    intro a ha
    apply hU_sub a (g.1 a) _ ha
    intro b
    apply hεsub a b
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff_ker : g.1 a b - (x i p).1 a b ∈ RingHom.ker (PadicInt.toZModPow (p := p.1) r) := by
      rw [RingHom.mem_ker, map_sub, sub_eq_zero]
      have := congrArg (fun M : SL(2, ZMod (p.1 ^ r)) => M.1 a b) hcongr
      simpa [padicToZModPowSL, Matrix.SpecialLinearGroup.map_apply_coe,
        RingHom.mapMatrix_apply] using this
    rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at hdiff_ker
    exact lt_of_le_of_lt hdiff_ker (lt_of_lt_of_le hlt (hε_le a b))
  -- Choose a single uniform R ≥ 1 dominating all r(i, p) over the finite set F × Q
  let rFn : I → P → ℕ := fun i p =>
    if hi : i ∈ F then
      if hp : p ∈ Qf i hi then (hrad i hi p hp).choose else 1
    else 1
  let R : ℕ := max 1 (F.sup fun i => Q.sup fun p => rFn i p)
  have hR1 : 1 ≤ R := le_max_left _ _
  -- Apply finite mod-p^R surjectivity on F and Q!
  obtain ⟨γ, hγ⟩ := hFinSurj F Q R hR1 (fun i p => padicToZModPowSL p.1.1 R (x i.1 p.1))
  refine ⟨ρ γ, ?_, γ, rfl⟩
  apply hFV_sub
  intro i hi
  have hi' : i ∈ F := hi
  apply hWf_sub i hi'
  intro p hp
  have hp' : p ∈ Qf i hi' := hp
  have hpQ : p ∈ Q := Finset.mem_biUnion.mpr ⟨i, hi', by simp [hi', hp']⟩
  have hr_le : rFn i p ≤ R := by
    have h1 : rFn i p ≤ Q.sup (fun q => rFn i q) := Finset.le_sup (f := fun q => rFn i q) hpQ
    have h2 : Q.sup (fun q => rFn i q) ≤ F.sup (fun j => Q.sup (fun q => rFn j q)) :=
      Finset.le_sup (f := fun j => Q.sup (fun q => rFn j q)) hi'
    exact le_trans (le_trans h1 h2) (le_max_right _ _)
  set r_ip := (hrad i hi' p hp').choose
  have hspec := (hrad i hi' p hp').choose_spec
  have hreq : rFn i p = r_ip := by simp [rFn, hi', hp', r_ip]
  rw [hreq] at hr_le
  apply hspec.2
  have hγ_ip : padicToZModPowSL p.1 R (ρ γ i p) = padicToZModPowSL p.1 R (x i p) :=
    congrFun (congrFun hγ ⟨i, hi'⟩) ⟨p, hpQ⟩
  -- Reduce congruence from mod p^R down to mod p^{r(i, p)}
  ext a b
  have h1 := congrArg (fun M : SL(2, ZMod (p.1 ^ R)) => M.1 a b) hγ_ip
  simp only [padicToZModPowSL, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
    Matrix.map_apply] at h1 ⊢
  have h2 := congrArg (ZMod.castHom (pow_dvd_pow p.1 hr_le) (ZMod (p.1 ^ r_ip))) h1
  have hcomp := PadicInt.zmod_cast_comp_toZModPow (p := p.1) r_ip R hr_le
  exact (RingHom.congr_fun hcomp ((ρ γ i p).1 a b)).symm.trans
    (h2.trans (RingHom.congr_fun hcomp ((x i p).1 a b)))

end UniformOpenImage.GoursatRibet
