-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KronheimerMrowkaFloerComparison.Defs.Core
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace KronheimerMrowkaFloerComparison

open scoped BigOperators TensorProduct
open Filter Topology

/-! ## Part 1: Laurent Poincaré polynomial cancellation and spectral-sequence collapse -/

private theorem poincarePoly_single (s : ℤ) (m : ℕ) :
    poincarePoly (Finsupp.single s m) = LaurentPolynomial.C (m : ℤ) * LaurentPolynomial.T s := by
  unfold poincarePoly
  rw [Finsupp.sum_single_index]
  simp

private theorem poincarePoly_add (f g : ℤ →₀ ℕ) :
    poincarePoly (f + g) = poincarePoly f + poincarePoly g := by
  unfold poincarePoly
  rw [Finsupp.sum_add_index']
  · intro s; simp
  · intro s a b
    rw [Nat.cast_add, map_add, add_mul]

private theorem equivMapDomain_add (e : ℤ ≃ ℤ) (a b : ℤ →₀ ℕ) :
    Finsupp.equivMapDomain e (a + b) =
      Finsupp.equivMapDomain e a + Finsupp.equivMapDomain e b := by
  ext x
  simp [Finsupp.equivMapDomain_apply]

private theorem poincarePoly_shift (f : ℤ →₀ ℕ) :
    poincarePoly (Finsupp.equivMapDomain (Equiv.addRight (-1 : ℤ)) f) =
      LaurentPolynomial.T (-1 : ℤ) * poincarePoly f := by
  induction f using Finsupp.induction with
  | zero =>
    simp [poincarePoly]
  | single_add s m g _ _ ih =>
    rw [equivMapDomain_add, poincarePoly_add, poincarePoly_add, mul_add, ← ih]
    congr 1
    rw [Finsupp.equivMapDomain_single, poincarePoly_single, poincarePoly_single]
    simp only [Equiv.coe_addRight]
    rw [mul_left_comm, ← LaurentPolynomial.T_add, add_comm (-1 : ℤ) s]

private theorem totalGradDim_add (f g : ℤ →₀ ℕ) :
    totalGradDim (f + g) = totalGradDim f + totalGradDim g := by
  unfold totalGradDim
  rw [Finsupp.sum_add_index']
  · intro _; rfl
  · intro _ _ _; rfl

private theorem totalGradDim_shift (f : ℤ →₀ ℕ) :
    totalGradDim (Finsupp.equivMapDomain (Equiv.addRight (-1 : ℤ)) f) = totalGradDim f := by
  induction f using Finsupp.induction with
  | zero =>
    simp [totalGradDim]
  | single_add s m g _ _ ih =>
    rw [equivMapDomain_add, totalGradDim_add, totalGradDim_add, ih]
    congr 1
    rw [Finsupp.equivMapDomain_single]
    simp [totalGradDim]

private theorem poincarePoly_stabilizeGradDim (f : ℤ →₀ ℕ) (n : ℕ) :
    poincarePoly (stabilizeGradDim f n) =
      (1 + LaurentPolynomial.T (-1 : ℤ)) ^ n * poincarePoly f := by
  induction n with
  | zero =>
    simp [stabilizeGradDim]
  | succ n ih =>
    simp only [stabilizeGradDim]
    rw [poincarePoly_add, poincarePoly_shift, ih]
    ring

private theorem totalGradDim_stabilizeGradDim (f : ℤ →₀ ℕ) (n : ℕ) :
    totalGradDim (stabilizeGradDim f n) = 2 ^ n * totalGradDim f := by
  induction n with
  | zero =>
    simp [stabilizeGradDim]
  | succ n ih =>
    simp only [stabilizeGradDim]
    rw [totalGradDim_add, totalGradDim_shift, ih]
    ring

private theorem poincarePoly_coeff (f : ℤ →₀ ℕ) (s : ℤ) :
    (poincarePoly f).coeff s = (f s : ℤ) := by
  induction f using Finsupp.induction with
  | zero =>
    simp [poincarePoly]
  | single_add t m g _ _ ih =>
    rw [poincarePoly_add, poincarePoly_single, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
    simp only [Finsupp.add_apply, Finsupp.single_apply, Nat.cast_add]
    split_ifs <;> simp

private theorem one_add_T_neg_one_ne_zero :
    (1 + LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial ℤ) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : LaurentPolynomial ℤ => p.coeff 0) h
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  have h1 : (1 : LaurentPolynomial ℤ).coeff 0 = 1 := by
    have : (1 : LaurentPolynomial ℤ) = AddMonoidAlgebra.single (0 : ℤ) (1 : ℤ) := by
      rw [LaurentPolynomial.single_eq_C_mul_T, map_one, LaurentPolynomial.T_zero, mul_one]
    rw [this, AddMonoidAlgebra.coeff_single]
    simp
  have h2 : (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial ℤ).coeff 0 = 0 := by
    have : (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial ℤ) =
        AddMonoidAlgebra.single (-1 : ℤ) (1 : ℤ) := by
      rw [LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul]
    rw [this, AddMonoidAlgebra.coeff_single]
    simp
  rw [h1, h2] at hc
  omega

private theorem stabilizeGradDim_injective (f g : ℤ →₀ ℕ) (n : ℕ)
    (h : stabilizeGradDim f n = stabilizeGradDim g n) : f = g := by
  have hp : poincarePoly (stabilizeGradDim f n) = poincarePoly (stabilizeGradDim g n) :=
    congrArg poincarePoly h
  rw [poincarePoly_stabilizeGradDim, poincarePoly_stabilizeGradDim] at hp
  have hfac : (1 + LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial ℤ) ^ n ≠ 0 :=
    pow_ne_zero n one_add_T_neg_one_ne_zero
  have hpeq : poincarePoly f = poincarePoly g := mul_left_cancel₀ hfac hp
  ext s
  have hc := congrArg (fun p : LaurentPolynomial ℤ => p.coeff s) hpeq
  rw [poincarePoly_coeff, poincarePoly_coeff] at hc
  exact Int.ofNat.inj hc

/-- Exact rank-nullity identity for a finite-dimensional complex chain complex:
`dim H(C) + 2 * dim(im d) = dim V`. -/
theorem finDimComplex_homologyDim_add_two_range (C : FinDimComplex) :
    C.homologyDim + 2 * Module.finrank ℂ (LinearMap.range C.d) = C.chainDim := by
  have hle : LinearMap.range C.d ≤ C.cycles := by
    rintro _ ⟨x, rfl⟩
    change C.d (C.d x) = 0
    have := LinearMap.congr_fun C.d_sq x
    simpa [LinearMap.comp_apply] using this
  have hmap : C.boundaries.map C.cycles.subtype = LinearMap.range C.d := by
    change ((LinearMap.range C.d).comap C.cycles.subtype).map C.cycles.subtype = LinearMap.range C.d
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_eq_right.mpr hle
  have hbdry_rank : Module.finrank ℂ C.boundaries = Module.finrank ℂ (LinearMap.range C.d) := by
    have e := Submodule.equivMapOfInjective C.cycles.subtype Subtype.val_injective C.boundaries
    rw [e.finrank_eq, hmap]
  have hquot := Submodule.finrank_quotient_add_finrank C.boundaries
  have hrn := LinearMap.finrank_range_add_finrank_ker C.d
  change C.homologyDim + Module.finrank ℂ C.boundaries = Module.finrank ℂ C.cycles at hquot
  change Module.finrank ℂ (LinearMap.range C.d) + Module.finrank ℂ C.cycles = C.chainDim at hrn
  omega

theorem finDimComplex_homologyDim_le_chainDim (C : FinDimComplex) :
    C.homologyDim ≤ C.chainDim := by
  have h := finDimComplex_homologyDim_add_two_range C
  omega

private theorem finDimComplex_d_eq_zero_of_homologyDim_eq (C : FinDimComplex)
    (heq : C.homologyDim = C.chainDim) : C.d = 0 := by
  have h := finDimComplex_homologyDim_add_two_range C
  have hr0 : Module.finrank ℂ (LinearMap.range C.d) = 0 := by omega
  have hbot : LinearMap.range C.d = ⊥ := Submodule.finrank_eq_zero.mp hr0
  ext x
  have hx : C.d x ∈ (⊥ : Submodule ℂ C.V) := hbot ▸ LinearMap.mem_range_self C.d x
  simpa using hx

private theorem ss_page_finrank_antitone (ss : FiniteSpectralSequence) :
    ∀ {k m : ℕ}, k ≤ m →
      Module.finrank ℂ (ss.page m).V ≤ Module.finrank ℂ (ss.page k).V := by
  intro k m hkm
  induction hkm with
  | refl => exact le_rfl
  | @step m _ ih =>
    obtain ⟨e⟩ := ss.next_iso m
    have hstep : Module.finrank ℂ (ss.page (m + 1)).V = (ss.page m).homologyDim := e.finrank_eq
    have hle := finDimComplex_homologyDim_le_chainDim (ss.page m)
    exact le_trans (hstep.le.trans hle) ih

theorem finiteSpectralSequence_eInf_le_and_collapse (ss : FiniteSpectralSequence) :
    Module.finrank ℂ ss.eInf ≤ Module.finrank ℂ (ss.page 0).V ∧
    (Module.finrank ℂ (ss.page 0).V = Module.finrank ℂ ss.eInf → ss.CollapsesAtE2) := by
  obtain ⟨K, hKzero, ⟨eK⟩⟩ := ss.stabilizes
  have hKeq : Module.finrank ℂ (ss.page K).V = Module.finrank ℂ ss.eInf := eK.finrank_eq
  have hle0 : Module.finrank ℂ ss.eInf ≤ Module.finrank ℂ (ss.page 0).V := by
    rw [← hKeq]
    exact ss_page_finrank_antitone ss (Nat.zero_le K)
  refine ⟨hle0, fun heq k => ?_⟩
  by_cases hk : K ≤ k
  · exact hKzero k hk
  · have hk1 : k + 1 ≤ K := by omega
    have h1 := ss_page_finrank_antitone ss hk1
    have h2 := ss_page_finrank_antitone ss (Nat.zero_le k)
    obtain ⟨ek⟩ := ss.next_iso k
    have hstep : Module.finrank ℂ (ss.page (k + 1)).V = (ss.page k).homologyDim := ek.finrank_eq
    have hle : (ss.page k).homologyDim ≤ Module.finrank ℂ (ss.page k).V :=
      finDimComplex_homologyDim_le_chainDim (ss.page k)
    have hchain : (ss.page k).homologyDim = (ss.page k).chainDim := by
      change (ss.page k).homologyDim = Module.finrank ℂ (ss.page k).V
      omega
    exact finDimComplex_d_eq_zero_of_homologyDim_eq (ss.page k) hchain

theorem gradedSpectralSequence_collapse (gss : GradedSpectralSequence)
    (hsum : ∑ s ∈ gss.supp, Module.finrank ℂ ((gss.slice s).page 0).V =
      ∑ s ∈ gss.supp, Module.finrank ℂ (gss.slice s).eInf) :
    gss.CollapsesAtE2 ∧
    ∀ s : ℤ,
      Module.finrank ℂ ((gss.slice s).page 0).V = Module.finrank ℂ (gss.slice s).eInf := by
  have hle : ∀ s ∈ gss.supp,
      Module.finrank ℂ (gss.slice s).eInf ≤ Module.finrank ℂ ((gss.slice s).page 0).V :=
    fun s _ => (finiteSpectralSequence_eInf_le_and_collapse (gss.slice s)).1
  have hpt_supp : ∀ s ∈ gss.supp,
      Module.finrank ℂ (gss.slice s).eInf = Module.finrank ℂ ((gss.slice s).page 0).V :=
    (Finset.sum_eq_sum_iff_of_le hle).mp hsum.symm
  have hpt : ∀ s : ℤ,
      Module.finrank ℂ ((gss.slice s).page 0).V = Module.finrank ℂ (gss.slice s).eInf := by
    intro s
    by_cases hs : s ∈ gss.supp
    · exact (hpt_supp s hs).symm
    · obtain ⟨h0, h1⟩ := gss.outside_zero s hs
      rw [h0, h1]
  refine ⟨fun s => (finiteSpectralSequence_eInf_le_and_collapse (gss.slice s)).2 (hpt s), hpt⟩

theorem core_laurent_cancellation_and_ss_collapse_proof :
    (∀ (f : ℤ →₀ ℕ) (n : ℕ),
      poincarePoly (stabilizeGradDim f n) =
        (1 + LaurentPolynomial.T (-1 : ℤ)) ^ n * poincarePoly f ∧
      totalGradDim (stabilizeGradDim f n) = 2 ^ n * totalGradDim f) ∧
    (∀ (f g : ℤ →₀ ℕ) (n : ℕ),
      stabilizeGradDim f n = stabilizeGradDim g n → f = g) ∧
    (∀ ss : FiniteSpectralSequence,
      Module.finrank ℂ ss.eInf ≤ Module.finrank ℂ (ss.page 0).V ∧
      (Module.finrank ℂ (ss.page 0).V = Module.finrank ℂ ss.eInf → ss.CollapsesAtE2)) ∧
    (∀ gss : GradedSpectralSequence,
      (∑ s ∈ gss.supp, Module.finrank ℂ ((gss.slice s).page 0).V =
        ∑ s ∈ gss.supp, Module.finrank ℂ (gss.slice s).eInf) →
      gss.CollapsesAtE2 ∧
      ∀ s : ℤ,
        Module.finrank ℂ ((gss.slice s).page 0).V = Module.finrank ℂ (gss.slice s).eInf) :=
  ⟨fun f n => ⟨poincarePoly_stabilizeGradDim f n, totalGradDim_stabilizeGradDim f n⟩,
   stabilizeGradDim_injective,
   finiteSpectralSequence_eInf_le_and_collapse,
   gradedSpectralSequence_collapse⟩

/-! ## Part 2: Homological vanishing, spanning tree, and Euler-characteristic suite -/

private theorem surj_int_to_fin_int_forces_one
    (b : ℕ) (H2 : Type) [AddCommGroup H2] [Subsingleton H2]
    (bdryMap : ℤ →+ (Fin b → ℤ)) (jmap : (Fin b → ℤ) →+ H2)
    (hb : 1 ≤ b) (hexact : ∀ y, jmap y = 0 → ∃ x, bdryMap x = y) : b = 1 := by
  by_contra hne
  have hb2 : 2 ≤ b := by omega
  let i0 : Fin b := ⟨0, by omega⟩
  let i1 : Fin b := ⟨1, by omega⟩
  have hi : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let e0 : Fin b → ℤ := fun i => if i = i0 then 1 else 0
  let e1 : Fin b → ℤ := fun i => if i = i1 then 1 else 0
  obtain ⟨x0, hx0⟩ := hexact e0 (Subsingleton.elim _ _)
  obtain ⟨x1, hx1⟩ := hexact e1 (Subsingleton.elim _ _)
  have hscale : ∀ (x : ℤ) (i : Fin b), bdryMap x i = x * bdryMap 1 i := by
    intro x i
    have hx : bdryMap (x • (1 : ℤ)) = x • bdryMap 1 := map_zsmul bdryMap x 1
    simp only [zsmul_eq_mul, mul_one] at hx
    have hxi := congrFun hx i
    simpa [Pi.smul_apply, zsmul_eq_mul] using hxi
  have h00 : x0 * bdryMap 1 i0 = 1 := by
    have := congrFun hx0 i0
    rw [hscale] at this
    simpa [e0] using this
  have h10 : x1 * bdryMap 1 i0 = 0 := by
    have := congrFun hx1 i0
    rw [hscale] at this
    simpa [e1, hi] using this
  have h11 : x1 * bdryMap 1 i1 = 1 := by
    have := congrFun hx1 i1
    rw [hscale] at this
    simpa [e1] using this
  have hb10 : bdryMap 1 i0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h00
    omega
  have hx1_zero : x1 = 0 := (mul_eq_zero.mp h10).resolve_right hb10
  rw [hx1_zero, zero_mul] at h11
  omega

private theorem subsingleton_finset_induction
    (m : ℕ) (G : Finset (Fin m) → Type) [∀ I, AddCommGroup (G I)]
    (h0 : Subsingleton (G ∅))
    (hstep : ∀ (I : Finset (Fin m)) (k : Fin m), k ∈ I →
      ∃ ι : G I →+ G (I.erase k), Function.Injective ι) :
    ∀ I : Finset (Fin m), Subsingleton (G I) := by
  intro I
  induction I using Finset.induction_on with
  | empty => exact h0
  | @insert k s hk ih =>
    obtain ⟨ι, hι⟩ := hstep (insert k s) k (Finset.mem_insert_self k s)
    have : Subsingleton (G ((insert k s).erase k)) := by
      rw [Finset.erase_insert hk]
      exact ih
    exact Function.Injective.subsingleton hι

private theorem dual_rat_tensor_subsingleton
    (A : Type) [AddCommGroup A] [Subsingleton A] :
    Subsingleton (Module.Dual ℚ (TensorProduct ℤ ℚ A)) := by
  have : Subsingleton (TensorProduct ℤ ℚ A) := by
    refine ⟨fun x y => ?_⟩
    have hzero : ∀ z : TensorProduct ℤ ℚ A, z = 0 := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul q a =>
        have ha : a = 0 := Subsingleton.elim a 0
        simp [ha]
      | add z1 z2 ih1 ih2 => simp [ih1, ih2]
    rw [hzero x, hzero y]
  refine ⟨fun f g => LinearMap.ext fun x => ?_⟩
  rw [Subsingleton.elim x 0, map_zero, map_zero]

private theorem hom_int_subsingleton_of_finite
    (A : Type) [AddCommGroup A] [Finite A] : Subsingleton (A →+ ℤ) := by
  refine ⟨fun f g => AddMonoidHom.ext fun a => ?_⟩
  have hzero : ∀ (h : A →+ ℤ) (x : A), h x = 0 := by
    intro h x
    obtain ⟨m, n, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => k • x)
    have hm := congrArg h heq
    rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at hm
    have hdiff : ((m : ℤ) - (n : ℤ)) * h x = 0 := by linarith
    have hne' : (m : ℤ) - (n : ℤ) ≠ 0 := by
      intro h0
      exact hne (Int.ofNat.inj (sub_eq_zero.mp h0))
    exact (mul_eq_zero.mp hdiff).resolve_left hne'
  rw [hzero f a, hzero g a]

private theorem hom_int_subsingleton_of_surj_finite
    (A B : Type) [AddCommGroup A] [Finite A] [AddCommGroup B]
    (q : A →+ B) (hq : Function.Surjective q) : Subsingleton (B →+ ℤ) := by
  have : Finite B := Finite.of_surjective q hq
  exact hom_int_subsingleton_of_finite B

private theorem finite_nonempty_spanning_tree (V : Type) [Fintype V] (hne : Nonempty V) :
    ∃ T : SimpleGraph V, T.IsTree ∧ Nat.card T.edgeSet + 1 = Fintype.card V := by
  have htop : (⊤ : SimpleGraph V).Connected := by
    refine ⟨fun u v => ?_⟩
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable (by simp [huv])
  obtain ⟨T, _, hT⟩ := htop.exists_isTree_le
  have hcard : Nat.card T.edgeSet + 1 = Nat.card V :=
    (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
  rw [Nat.card_eq_fintype_card (α := V)] at hcard
  exact ⟨T, hT, hcard⟩

theorem core_homological_vanishing_suite_proof :
    (∀ (b : ℕ) (H2 : Type) [AddCommGroup H2] [Subsingleton H2]
        (bdryMap : ℤ →+ (Fin b → ℤ)) (jmap : (Fin b → ℤ) →+ H2),
      1 ≤ b → (∀ y, jmap y = 0 → ∃ x, bdryMap x = y) → b = 1) ∧
    (∀ (m : ℕ) (G : Finset (Fin m) → Type) [∀ I, AddCommGroup (G I)],
      Subsingleton (G ∅) →
      (∀ (I : Finset (Fin m)) (k : Fin m), k ∈ I →
        ∃ ι : G I →+ G (I.erase k), Function.Injective ι) →
      ∀ I : Finset (Fin m), Subsingleton (G I)) ∧
    (∀ (A : Type) [AddCommGroup A] [Subsingleton A],
      Subsingleton (Module.Dual ℚ (TensorProduct ℤ ℚ A))) ∧
    (∀ (A : Type) [AddCommGroup A] [Finite A], Subsingleton (A →+ ℤ)) ∧
    (∀ (A B : Type) [AddCommGroup A] [Finite A] [AddCommGroup B]
        (q : A →+ B), Function.Surjective q → Subsingleton (B →+ ℤ)) ∧
    (∀ (V : Type) [Fintype V], Nonempty V →
      ∃ T : SimpleGraph V, T.IsTree ∧ Nat.card T.edgeSet + 1 = Fintype.card V) ∧
    ((∀ g : ℕ, (1 : ℤ) - (1 - 2 * (g : ℤ)) = 2 * (g : ℤ)) ∧
      (∀ chiP chiM : ℤ, chiP = chiM →
        ((chiP - 1 + 0) + 1 - 1) = ((chiM - 1 + 0) + 1 - 1))) :=
  ⟨surj_int_to_fin_int_forces_one,
   subsingleton_finset_induction,
   dual_rat_tensor_subsingleton,
   hom_int_subsingleton_of_finite,
   hom_int_subsingleton_of_surj_finite,
   finite_nonempty_spanning_tree,
   ⟨fun g => by ring, fun _ _ h => by omega⟩⟩

/-! ## Part 3: Exact triangle rank additivity and linear slope limit (Lemma 3.3(2)) -/

private theorem exactTriangle_finrank_add
    (A B C : Type)
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
    (T : ExactTriangle A B C) (hh : T.h = 0) :
    Module.finrank ℂ B = Module.finrank ℂ A + Module.finrank ℂ C := by
  have hker_f : LinearMap.ker T.f = ⊥ := by
    rw [← T.exact_hf, hh, LinearMap.range_zero]
  have hrange_g : LinearMap.range T.g = ⊤ := by
    rw [T.exact_gh, hh, LinearMap.ker_zero]
  have hrf : Module.finrank ℂ (LinearMap.range T.f) = Module.finrank ℂ A := by
    have hrn := LinearMap.finrank_range_add_finrank_ker T.f
    rw [hker_f, finrank_bot, add_zero] at hrn
    exact hrn
  have hrg : Module.finrank ℂ (LinearMap.range T.g) = Module.finrank ℂ C := by
    rw [hrange_g, finrank_top]
  have hrng := LinearMap.finrank_range_add_finrank_ker T.g
  rw [hrg, ← T.exact_fg, hrf] at hrng
  omega

private theorem linear_step_telescope_and_tendsto
    (a : ℕ → ℕ) (d n0 : ℕ) (hstep : ∀ n : ℕ, n0 ≤ n → a (n + 1) = a n + d) :
    (∀ n : ℕ, n0 ≤ n → a n = (n - n0) * d + a n0) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (nhds (d : ℝ)) := by
  have htel : ∀ n : ℕ, n0 ≤ n → a n = (n - n0) * d + a n0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : n0 ≤ n0 + k := Nat.le_add_right n0 k
      rw [← add_assoc, hstep (n0 + k) hk, ih hk]
      have h1 : n0 + k - n0 = k := Nat.add_sub_cancel_left n0 k
      have h2 : n0 + k + 1 - n0 = k + 1 := by omega
      rw [h1, h2]
      ring
  refine ⟨htel, ?_⟩
  let c : ℝ := (a n0 : ℝ) - (n0 : ℝ) * (d : ℝ)
  have hlim_c : Tendsto (fun n : ℕ => (d : ℝ) + c / (n : ℝ)) atTop (nhds ((d : ℝ) + 0)) := by
    exact tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at hlim_c
  refine hlim_c.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max n0 1)] with n hn
  have hn0 : n0 ≤ n := le_trans (le_max_left n0 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right n0 1) hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have han : (a n : ℝ) = ((n : ℝ) - (n0 : ℝ)) * (d : ℝ) + (a n0 : ℝ) := by
    have := htel n hn0
    have hsub : ((n - n0 : ℕ) : ℝ) = (n : ℝ) - (n0 : ℝ) := Nat.cast_sub hn0
    exact_mod_cast (by
      rw [this, Nat.cast_add, Nat.cast_mul, hsub] :
        (a n : ℝ) = ((n : ℝ) - (n0 : ℝ)) * (d : ℝ) + (a n0 : ℝ))
  rw [han]
  dsimp only [c]
  field_simp [hn_ne]
  ring

theorem core_exact_triangle_and_linear_slope_proof :
    (∀ (A B C : Type)
        [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
        [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
        [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
        (T : ExactTriangle A B C),
      T.h = 0 → Module.finrank ℂ B = Module.finrank ℂ A + Module.finrank ℂ C) ∧
    (∀ (a : ℕ → ℕ) (d n0 : ℕ),
      (∀ n : ℕ, n0 ≤ n → a (n + 1) = a n + d) →
      (∀ n : ℕ, n0 ≤ n → a n = (n - n0) * d + a n0) ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (nhds (d : ℝ))) :=
  ⟨exactTriangle_finrank_add, linear_step_telescope_and_tendsto⟩

end KronheimerMrowkaFloerComparison
