-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KronheimerMrowkaFloerComparison.Defs.Core
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace KronheimerMrowkaFloerComparison

open scoped BigOperators
open Filter Topology

/-! ## Section 4.2--4.3: Dual functionals via Baer's criterion, admissibility, and winding separation -/

/-- `ℚ` satisfies Baer's criterion as a `ℤ`-module, since `ℤ` is a principal ideal domain
and `ℚ` is divisible. -/
private lemma baer_int_rat : Module.Baer ℤ ℚ := by
  intro I g
  set d : ℤ := Submodule.IsPrincipal.generator I
  have hd_mem : d ∈ I := Submodule.IsPrincipal.generator_mem I
  have hspan : Submodule.span ℤ ({d} : Set ℤ) = I :=
    Submodule.IsPrincipal.span_singleton_generator I
  by_cases hd0 : d = 0
  · refine ⟨0, fun x hx => ?_⟩
    have hx_span : x ∈ Submodule.span ℤ ({d} : Set ℤ) := hspan.symm ▸ hx
    rw [Submodule.mem_span_singleton] at hx_span
    rcases hx_span with ⟨k, rfl⟩
    have hzk : k • d = 0 := by rw [hd0, smul_zero]
    have hsub : (⟨k • d, hx⟩ : I) = 0 := Subtype.ext hzk
    rw [hsub, map_zero]
    simp
  · let q : ℚ := g ⟨d, hd_mem⟩ / (d : ℚ)
    let extMap : ℤ →ₗ[ℤ] ℚ :=
      { toFun := fun k => (k : ℚ) * q
        map_add' := fun a b => by push_cast; ring
        map_smul' := fun r a => by
          change ((r * a : ℤ) : ℚ) * q = r • ((a : ℚ) * q)
          rw [zsmul_eq_mul]
          push_cast
          ring }
    refine ⟨extMap, fun x hx => ?_⟩
    have hx_span : x ∈ Submodule.span ℤ ({d} : Set ℤ) := hspan.symm ▸ hx
    rw [Submodule.mem_span_singleton] at hx_span
    rcases hx_span with ⟨k, rfl⟩
    have hsub : (⟨k • d, hx⟩ : I) = k • (⟨d, hd_mem⟩ : I) := rfl
    have hd_q : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd0
    change ((k • d : ℤ) : ℚ) * q = g ⟨k • d, hx⟩
    rw [hsub, map_zsmul]
    simp only [smul_eq_mul, zsmul_eq_mul, q]
    push_cast
    field_simp [hd_q]

private lemma zsmul_indep_of_group_data
    {X : Type} [Fintype X] {F : Type} [AddCommGroup F]
    (W : WindingGroupData X F) (n : ℕ) (a b : ℤ) :
    (a • W.μ + b • W.lam = 0 → a = 0 ∧ b = 0) ∧
    (a • W.μ + b • (W.lam + (W.ε * (n : ℤ)) • W.μ) = 0 → a = 0 ∧ b = 0) := by
  have h1 : ∀ a' b' : ℤ, a' • W.μ + b' • W.lam = 0 → a' = 0 ∧ b' = 0 := by
    intro a' b' h
    have hb_eq : b' • W.lam = (-a') • W.μ := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_right h
    have hb0 : b' = 0 := W.hlam_mod_μ_inf b' ⟨-a', hb_eq⟩
    subst hb0
    simp only [zero_smul, add_zero] at h
    exact ⟨W.hμ_inf a' h, rfl⟩
  refine ⟨h1 a b, fun h => ?_⟩
  have hrewrite : (a + b * (W.ε * (n : ℤ))) • W.μ + b • W.lam = 0 := by
    rw [add_smul, mul_smul]
    rw [smul_add] at h
    abel_nf at h ⊢
    exact h
  obtain ⟨ha', hb0⟩ := h1 (a + b * (W.ε * (n : ℤ))) b hrewrite
  subst hb0
  simp only [zero_mul, add_zero] at ha'
  exact ⟨ha', rfl⟩

private lemma exists_dual_rat_functionals
    {X : Type} [Fintype X] {F : Type} [AddCommGroup F]
    (W : WindingGroupData X F) :
    ∃ φ_lam φ_μ : F →+ ℚ,
      φ_lam W.lam = 1 ∧ φ_lam W.μ = 0 ∧ φ_μ W.μ = 1 ∧ φ_μ W.lam = 0 := by
  let emb : (ℤ × ℤ) →+ F :=
    { toFun := fun p => p.1 • W.μ + p.2 • W.lam
      map_zero' := by simp
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel }
  have hemb_inj : Function.Injective emb := by
    intro p q hpq
    have hzero : (p.1 - q.1) • W.μ + (p.2 - q.2) • W.lam = 0 := by
      have h1 : emb p - emb q = 0 := sub_eq_zero.mpr hpq
      have h2 : emb p - emb q = (p.1 - q.1) • W.μ + (p.2 - q.2) • W.lam := by
        simp only [emb, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sub_smul]
        abel
      rwa [← h2]
    obtain ⟨h1, h2⟩ := (zsmul_indep_of_group_data W 0 (p.1 - q.1) (p.2 - q.2)).1 hzero
    exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  let gLam : (ℤ × ℤ) →+ ℚ :=
    { toFun := fun p => (p.2 : ℚ)
      map_zero' := by simp
      map_add' := fun p q => by simp [Prod.snd_add] }
  let gMu : (ℤ × ℤ) →+ ℚ :=
    { toFun := fun p => (p.1 : ℚ)
      map_zero' := by simp
      map_add' := fun p q => by simp [Prod.fst_add] }
  obtain ⟨φ_lam, hlam⟩ := baer_int_rat.extension_property_addMonoidHom emb hemb_inj gLam
  obtain ⟨φ_μ, hmu⟩ := baer_int_rat.extension_property_addMonoidHom emb hemb_inj gMu
  refine ⟨φ_lam, φ_μ, ?_, ?_, ?_, ?_⟩
  · have h := DFunLike.congr_fun hlam (0, 1)
    simpa [emb, gLam] using h
  · have h := DFunLike.congr_fun hlam (1, 0)
    simpa [emb, gLam] using h
  · have h := DFunLike.congr_fun hmu (1, 0)
    simpa [emb, gMu] using h
  · have h := DFunLike.congr_fun hmu (0, 1)
    simpa [emb, gMu] using h

private lemma thinLobeCombination_eval {k : ℕ} (c : Fin k → ℤ) (j : Fin k) (b : Bool) :
    thinLobeCombination c (j, b) = if b then c j else -c j := by
  unfold thinLobeCombination thinLobeDomain
  rw [Finset.sum_eq_single j]
  · cases b <;> simp
  · intro j' _ hj'
    have hne : j ≠ j' := hj'.symm
    simp [hne]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma thinLobe_admissibility {k : ℕ} (c : Fin k → ℤ) (hc : c ≠ 0) :
    ∃ p1 p2 : Fin k × Bool,
      0 < thinLobeCombination c p1 ∧ thinLobeCombination c p2 < 0 := by
  have hex : ∃ j : Fin k, c j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hc (funext hall)
  rcases hex with ⟨j, hj⟩
  rcases lt_or_gt_of_ne hj with hneg | hpos
  · refine ⟨(j, false), (j, true), ?_, ?_⟩
    · rw [thinLobeCombination_eval]; simp; omega
    · rw [thinLobeCombination_eval]; simp; omega
  · refine ⟨(j, true), (j, false), ?_, ?_⟩
    · rw [thinLobeCombination_eval]; simp; omega
    · rw [thinLobeCombination_eval]; simp; omega

private lemma exists_nat_bound_rat {α : Type} [Fintype α] (g : α → ℚ) :
    ∃ B : ℕ, ∀ a : α, |g a| < (B : ℚ) := by
  classical
  have h : ∀ s : Finset α, ∃ B : ℕ, ∀ a ∈ s, |g a| < (B : ℚ) := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨1, fun _ hm => by simp at hm⟩
    | @insert a s _ ih =>
      rcases ih with ⟨B1, hB1⟩
      obtain ⟨B2, hB2⟩ := exists_nat_gt |g a|
      refine ⟨max B1 B2, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact lt_of_lt_of_le hB2 (Nat.cast_le.mpr (le_max_right _ _))
      · exact lt_of_lt_of_le (hB1 x hxs) (Nat.cast_le.mpr (le_max_left _ _))
  obtain ⟨B, hB⟩ := h Finset.univ
  exact ⟨B, fun a => hB a (Finset.mem_univ a)⟩

private lemma winding_buffer_forces_zero_multiple
    {X : Type} [Fintype X] {F : Type} [AddCommGroup F]
    (W : WindingGroupData X F) :
    ∃ B : ℕ, ∀ (n : ℕ) (x y : X) (i j : ℕ),
      i < n → j < n → B < i → i + B < n →
      WindingRelGroup W n (x, i) (y, j) →
      W.diff x y + (W.ε * ((i : ℤ) - (j : ℤ))) • W.μ = 0 := by
  obtain ⟨_, φ_μ, _, _, hφ_μ_μ, hφ_μ_lam⟩ := exists_dual_rat_functionals W
  obtain ⟨B, hB⟩ := exists_nat_bound_rat (fun p : X × X => φ_μ (W.diff p.1 p.2))
  refine ⟨B, fun n x y i j hin hjn hBi hiBn hrel => ?_⟩
  rcases hrel with ⟨q, hq⟩
  have hle : |φ_μ (W.diff x y)| < (B : ℚ) := hB (x, y)
  have hmu := congrArg φ_μ hq
  simp only [map_add, map_zsmul, hφ_μ_μ, hφ_μ_lam, zero_add, zsmul_eq_mul, mul_one] at hmu
  have hdiff_eq : (q : ℚ) * (n : ℚ) - ((i : ℚ) - (j : ℚ)) = (W.ε : ℚ) * φ_μ (W.diff x y) := by
    rcases W.hε with hε | hε <;> simp [hε] at hmu ⊢ <;> linarith
  have habs_rhs : |(W.ε : ℚ) * φ_μ (W.diff x y)| < (B : ℚ) := by
    rcases W.hε with hε | hε <;> simp [hε, hle]
  have hbounds : -(B : ℚ) < (q : ℚ) * (n : ℚ) - ((i : ℚ) - (j : ℚ)) ∧
      (q : ℚ) * (n : ℚ) - ((i : ℚ) - (j : ℚ)) < (B : ℚ) := by
    rw [hdiff_eq]
    exact abs_lt.mp habs_rhs
  have hq0 : q = 0 := by
    by_contra hqne
    have hn_pos : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    have hj_nonneg : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
    have hj_lt : (j : ℚ) < (n : ℚ) := Nat.cast_lt.mpr hjn
    have hBi_q : (B : ℚ) < (i : ℚ) := Nat.cast_lt.mpr hBi
    have hiBn_q : (i : ℚ) + (B : ℚ) < (n : ℚ) := by
      have h := Nat.cast_lt (α := ℚ).mpr hiBn
      simpa only [Nat.cast_add] using h
    rcases lt_or_gt_of_ne hqne with hqneg | hqpos
    · have hqle : (q : ℚ) ≤ -1 := by exact_mod_cast (show q ≤ -1 by omega)
      have hqn : (q : ℚ) * (n : ℚ) ≤ -(n : ℚ) := by nlinarith
      linarith
    · have hqge : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (show 1 ≤ q by omega)
      have hqn : (n : ℚ) ≤ (q : ℚ) * (n : ℚ) := by nlinarith
      linarith
  subst hq0
  simpa using hq

private lemma canonShift_diff_eq
    {OldGen OldClass F : Type} [Fintype OldGen] [AddCommGroup F]
    (W : WindingGroupData OldGen F) (oldClass : OldGen → OldClass)
    (hsame : ∀ x y : OldGen, oldClass x = oldClass y ↔ ∃ t : ℤ, W.diff x y = t • W.μ)
    (x y : OldGen) (hxy : oldClass x = oldClass y) :
    W.diff x y = (canonShift W oldClass hsame x - canonShift W oldClass hsame y) • W.μ := by
  classical
  let rep : OldGen → OldGen := fun z =>
    Classical.choose (⟨z, rfl⟩ : ∃ r : OldGen, oldClass r = oldClass z)
  have hrep_eq : rep x = rep y := by
    simp only [rep, hxy]
  have hx_spec : W.diff x (rep x) = (canonShift W oldClass hsame x) • W.μ :=
    Classical.choose_spec
      ((hsame x (rep x)).mp (Classical.choose_spec (⟨x, rfl⟩ : ∃ r, oldClass r = oldClass x)).symm)
  have hy_spec : W.diff y (rep y) = (canonShift W oldClass hsame y) • W.μ :=
    Classical.choose_spec
      ((hsame y (rep y)).mp (Classical.choose_spec (⟨y, rfl⟩ : ∃ r, oldClass r = oldClass y)).symm)
  rw [← hrep_eq] at hy_spec
  have hadd := W.diff_add x y (rep x)
  rw [hx_spec, hy_spec] at hadd
  rw [sub_smul]
  exact eq_sub_of_add_eq hadd

private lemma cleanCopyFinset_bounds_and_unused_partition
    {OldGen OldClass F : Type} [Fintype OldGen] [DecidableEq OldGen]
    [Fintype OldClass] [DecidableEq OldClass] [AddCommGroup F]
    (W : WindingGroupData OldGen F) (oldClass : OldGen → OldClass)
    (hsame : ∀ x y : OldGen, oldClass x = oldClass y ↔ ∃ t : ℤ, W.diff x y = t • W.μ) :
    let shift := canonShift W oldClass hsame
    ∃ C : ℕ, ∀ (NewSpinC OutsideGen : Type) [Fintype OutsideGen]
        (endBuf n K_out : ℕ)
        (liftSpinC : OldGen × ℕ → NewSpinC)
        (outsideSpinC : OutsideGen → NewSpinC),
      (2 ≤ n → ∀ a b : OldGen × ℕ, a.2 < n → b.2 < n →
        (liftSpinC a = liftSpinC b ↔ WindingRelGroup W n a b)) →
      Fintype.card OutsideGen ≤ K_out →
      2 ≤ n →
      (∀ s : OldClass,
        (cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf s n).card ≤ n ∧
        n ≤ (cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf s n).card +
          (2 * max C endBuf + K_out)) ∧
      Nat.card (UnusedGen W oldClass shift liftSpinC outsideSpinC endBuf n) +
        (∑ s : OldClass,
          (cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf s n).card *
            Fintype.card {x : OldGen // oldClass x = s}) =
        n * Fintype.card OldGen + Fintype.card OutsideGen := by
  classical
  dsimp only
  set shift := canonShift W oldClass hsame
  have hshift_same : ∀ x y : OldGen, oldClass x = oldClass y →
      W.diff x y = (shift x - shift y) • W.μ :=
    fun x y hxy => canonShift_diff_eq W oldClass hsame x y hxy
  obtain ⟨B, hB⟩ := winding_buffer_forces_zero_multiple W
  set Ms : ℕ := Finset.univ.sup fun x : OldGen => Int.natAbs (shift x)
  refine ⟨B + Ms + 1, fun NewSpinC OutsideGen _ endBuf n K_out liftSpinC outsideSpinC hlift hout hn2 => ?_⟩
  set C : ℕ := B + Ms + 1
  set Mbuf : ℕ := max C endBuf
  have hC_le_M : C ≤ Mbuf := le_max_left C endBuf
  have hend_le_M : endBuf ≤ Mbuf := le_max_right C endBuf
  constructor
  · intro s
    have hupper : (cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf s n).card ≤ n := by
      have h1 : (cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf s n).card ≤
          (Finset.Ico endBuf (n - endBuf)).card := Finset.card_filter_le _ _
      have h2 : (Finset.Ico endBuf (n - endBuf)).card = (n - endBuf) - endBuf :=
        Nat.card_Ico endBuf (n - endBuf)
      omega
    have hpart12 : ∀ k ∈ Finset.Ico Mbuf (n - Mbuf),
        (∀ x : OldGen, oldClass x = s →
          0 ≤ (k : ℤ) - W.ε * shift x ∧ (k : ℤ) - W.ε * shift x < (n : ℤ)) ∧
        (∀ (x y : OldGen) (j : ℕ), oldClass x = s → j < n →
          WindingRelGroup W n (x, Int.toNat ((k : ℤ) - W.ε * shift x)) (y, j) →
          oldClass y = s ∧ (j : ℤ) = (k : ℤ) - W.ε * shift y) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hk_lo : C ≤ k := le_trans hC_le_M hk.1
      have hk_hi : k + C < n := by omega
      constructor
      · intro x _
        have hmx : Int.natAbs (shift x) ≤ Ms :=
          Finset.le_sup (f := fun z : OldGen => Int.natAbs (shift z)) (Finset.mem_univ x)
        have hεx : -(Ms : ℤ) ≤ W.ε * shift x ∧ W.ε * shift x ≤ (Ms : ℤ) := by
          rcases W.hε with hε | hε <;> rw [hε] <;> omega
        omega
      · intro x y j hxs hjn hrel
        have hmx : Int.natAbs (shift x) ≤ Ms :=
          Finset.le_sup (f := fun z : OldGen => Int.natAbs (shift z)) (Finset.mem_univ x)
        have hεx : -(Ms : ℤ) ≤ W.ε * shift x ∧ W.ε * shift x ≤ (Ms : ℤ) := by
          rcases W.hε with hε | hε <;> rw [hε] <;> omega
        set i : ℕ := Int.toNat ((k : ℤ) - W.ε * shift x)
        have hi_cast : (i : ℤ) = (k : ℤ) - W.ε * shift x := Int.toNat_of_nonneg (by omega)
        have hi_lt : i < n := by omega
        have hBi : B < i := by omega
        have hiBn : i + B < n := by omega
        have hzero := hB n x y i j hi_lt hjn hBi hiBn hrel
        have hdiff_mu : W.diff x y = (-(W.ε * ((i : ℤ) - (j : ℤ)))) • W.μ := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_left hzero
        have hsame_xy : oldClass x = oldClass y := (hsame x y).mpr ⟨_, hdiff_mu⟩
        have hys : oldClass y = s := hsame_xy.symm.trans hxs
        have hsh := hshift_same x y hsame_xy
        rw [hsh, ← add_smul] at hzero
        have hcoef : (shift x - shift y) + W.ε * ((i : ℤ) - (j : ℤ)) = 0 := W.hμ_inf _ hzero
        have hj_eq : (j : ℤ) = (k : ℤ) - W.ε * shift y := by
          rcases W.hε with hε | hε <;> rw [hε] at hcoef hi_cast ⊢ <;> linarith
        exact ⟨hys, hj_eq⟩
    let bad : Finset ℕ := (Finset.Ico Mbuf (n - Mbuf)).filter (fun k =>
      ∃ (x : OldGen) (o : OutsideGen), oldClass x = s ∧
        outsideSpinC o = liftSpinC (x, Int.toNat ((k : ℤ) - W.ε * shift x)))
    have hbad_le : bad.card ≤ K_out := by
      let witness : {k // k ∈ bad} → OutsideGen := fun k =>
        Classical.choose (Classical.choose_spec (Finset.mem_filter.mp k.2).2)
      have hwit_inj : Function.Injective witness := by
        intro k1 k2 heq
        have h1 := (Finset.mem_filter.mp k1.2).1
        have h2 := (Finset.mem_filter.mp k2.2).1
        set x1 := Classical.choose (Finset.mem_filter.mp k1.2).2
        set x2 := Classical.choose (Finset.mem_filter.mp k2.2).2
        have hx1 : oldClass x1 = s ∧
            outsideSpinC (witness k1) =
              liftSpinC (x1, Int.toNat ((k1.1 : ℤ) - W.ε * shift x1)) :=
          Classical.choose_spec (Classical.choose_spec (Finset.mem_filter.mp k1.2).2)
        have hx2 : oldClass x2 = s ∧
            outsideSpinC (witness k2) =
              liftSpinC (x2, Int.toNat ((k2.1 : ℤ) - W.ε * shift x2)) :=
          Classical.choose_spec (Classical.choose_spec (Finset.mem_filter.mp k2.2).2)
        have hlift_eq :
            liftSpinC (x1, Int.toNat ((k1.1 : ℤ) - W.ε * shift x1)) =
              liftSpinC (x2, Int.toNat ((k2.1 : ℤ) - W.ε * shift x2)) := by
          rw [← hx1.2, heq, hx2.2]
        have h1bounds := (hpart12 k1.1 h1).1 x1 hx1.1
        have h2bounds := (hpart12 k2.1 h2).1 x2 hx2.1
        have hi1_cast : (Int.toNat ((k1.1 : ℤ) - W.ε * shift x1) : ℤ) =
            (k1.1 : ℤ) - W.ε * shift x1 := Int.toNat_of_nonneg h1bounds.1
        have hi2_cast : (Int.toNat ((k2.1 : ℤ) - W.ε * shift x2) : ℤ) =
            (k2.1 : ℤ) - W.ε * shift x2 := Int.toNat_of_nonneg h2bounds.1
        have hi1_lt : Int.toNat ((k1.1 : ℤ) - W.ε * shift x1) < n := by omega
        have hi2_lt : Int.toNat ((k2.1 : ℤ) - W.ε * shift x2) < n := by omega
        have hrel := (hlift hn2 _ _ hi1_lt hi2_lt).mp hlift_eq
        have hres := (hpart12 k1.1 h1).2 x1 x2 _ hx1.1 hi2_lt hrel
        apply Subtype.ext
        have : (k2.1 : ℤ) = (k1.1 : ℤ) := by linarith [hi2_cast, hres.2]
        omega
      have hcard_le : Fintype.card {k // k ∈ bad} ≤ Fintype.card OutsideGen :=
        Fintype.card_le_of_injective witness hwit_inj
      rw [Fintype.card_coe] at hcard_le
      exact le_trans hcard_le hout
    have hsub : (Finset.Ico Mbuf (n - Mbuf)) \ bad ⊆
        cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf s n := by
      intro k hk
      rw [Finset.mem_sdiff] at hk
      have hk_ico := hk.1
      have hk_not_bad := hk.2
      rw [Finset.mem_Ico] at hk_ico
      have hk_end : k ∈ Finset.Ico endBuf (n - endBuf) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      unfold cleanCopyFinset
      rw [Finset.mem_filter]
      refine ⟨hk_end, (hpart12 k hk.1).1, (hpart12 k hk.1).2, ?_⟩
      intro x o hxs heq
      apply hk_not_bad
      exact Finset.mem_filter.mpr ⟨hk.1, ⟨x, o, hxs, heq⟩⟩
    have hcard_sub : ((Finset.Ico Mbuf (n - Mbuf)) \ bad).card ≤
        (cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf s n).card :=
      Finset.card_le_card hsub
    have hico : (Finset.Ico Mbuf (n - Mbuf)).card = (n - Mbuf) - Mbuf :=
      Nat.card_Ico Mbuf (n - Mbuf)
    have hcov : Finset.Ico Mbuf (n - Mbuf) ⊆ ((Finset.Ico Mbuf (n - Mbuf)) \ bad) ∪ bad := by
      intro x hx
      by_cases hxb : x ∈ bad
      · exact Finset.mem_union_right _ hxb
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxb⟩)
    have hcard_ico : (Finset.Ico Mbuf (n - Mbuf)).card ≤
        ((Finset.Ico Mbuf (n - Mbuf)) \ bad).card + bad.card :=
      le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
    exact ⟨hupper, by omega⟩
  · let P : (OldGen × Fin n) ⊕ OutsideGen → Prop := fun p =>
      match p with
      | Sum.inl (x, i) =>
          ¬ ∃ k ∈ cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf (oldClass x) n,
              (i.1 : ℤ) = (k : ℤ) - W.ε * shift x
      | Sum.inr _ => True
    let UsedTy := {p : (OldGen × Fin n) ⊕ OutsideGen // ¬ P p}
    let IdxTy := Σ s : OldClass,
      {k : ℕ // k ∈ cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf s n} ×
        {x : OldGen // oldClass x = s}
    let eUsed : IdxTy ≃ UsedTy :=
      { toFun := fun ⟨s, ⟨k, hk⟩, ⟨x, hxs⟩⟩ =>
          have hclean : IsCleanCopy W oldClass shift liftSpinC outsideSpinC s n k :=
            (Finset.mem_filter.mp hk).2
          have hb := hclean.1 x hxs
          let iVal : ℕ := Int.toNat ((k : ℤ) - W.ε * shift x)
          have hi_cast : (iVal : ℤ) = (k : ℤ) - W.ε * shift x := Int.toNat_of_nonneg hb.1
          have hi_lt : iVal < n := by omega
          ⟨Sum.inl (x, ⟨iVal, hi_lt⟩), by
            simp only [P, not_not]
            exact ⟨k, by rwa [hxs], hi_cast⟩⟩
        invFun := fun ⟨p, hp⟩ =>
          match p, hp with
          | Sum.inl (x, i), hp =>
            have hex : ∃ k ∈ cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf
                (oldClass x) n, (i.1 : ℤ) = (k : ℤ) - W.ε * shift x := not_not.mp hp
            ⟨oldClass x, ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩, ⟨x, rfl⟩⟩
          | Sum.inr _, hp => absurd trivial hp
        left_inv := fun ⟨s, ⟨k, hk⟩, ⟨x, hxs⟩⟩ => by
          dsimp only
          have hclean : IsCleanCopy W oldClass shift liftSpinC outsideSpinC s n k :=
            (Finset.mem_filter.mp hk).2
          have hb := hclean.1 x hxs
          have hi_cast : (Int.toNat ((k : ℤ) - W.ε * shift x) : ℤ) = (k : ℤ) - W.ε * shift x :=
            Int.toNat_of_nonneg hb.1
          have hex : ∃ k' ∈ cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf
              (oldClass x) n,
              (Int.toNat ((k : ℤ) - W.ε * shift x) : ℤ) = (k' : ℤ) - W.ε * shift x :=
            ⟨k, by rwa [hxs], hi_cast⟩
          have hk'_eq : Classical.choose hex = k := by
            have hspec := (Classical.choose_spec hex).2
            have hcast : ((Classical.choose hex : ℕ) : ℤ) = (k : ℤ) := by linarith [hi_cast, hspec]
            omega
          cases hxs
          congr 1
          apply Prod.ext
          · exact Subtype.ext hk'_eq
          · rfl
        right_inv := fun ⟨p, hp⟩ => by
          cases p with
          | inr o => exact absurd trivial hp
          | inl xi =>
            rcases xi with ⟨x, i⟩
            have hex : ∃ k ∈ cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf
                (oldClass x) n, (i.1 : ℤ) = (k : ℤ) - W.ε * shift x := not_not.mp hp
            have hspec := (Classical.choose_spec hex).2
            apply Subtype.ext
            show Sum.inl (x, ⟨Int.toNat (((Classical.choose hex : ℕ) : ℤ) - W.ε * shift x), _⟩) =
              Sum.inl (x, i)
            congr 1
            refine Prod.ext rfl (Fin.ext ?_)
            dsimp only
            have : (Int.toNat (((Classical.choose hex : ℕ) : ℤ) - W.ε * shift x) : ℤ) = (i.1 : ℤ) := by
              rw [← hspec]
              exact Int.toNat_of_nonneg (Int.natCast_nonneg i.1)
            omega }
    have hsplit : Fintype.card ((OldGen × Fin n) ⊕ OutsideGen) =
        Fintype.card {p // P p} + Fintype.card UsedTy := by
      have hc : Fintype.card UsedTy =
          Fintype.card ((OldGen × Fin n) ⊕ OutsideGen) - Fintype.card {p // P p} :=
        Fintype.card_subtype_compl P
      have hle : Fintype.card {p // P p} ≤ Fintype.card ((OldGen × Fin n) ⊕ OutsideGen) :=
        Fintype.card_subtype_le P
      omega
    have hunused : Nat.card (UnusedGen W oldClass shift liftSpinC outsideSpinC endBuf n) =
        Fintype.card {p // P p} := by
      change Nat.card {p // P p} = Fintype.card {p // P p}
      exact Nat.card_eq_fintype_card
    have hused : Fintype.card UsedTy =
        ∑ s : OldClass,
          (cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf s n).card *
            Fintype.card {x : OldGen // oldClass x = s} := by
      rw [← Fintype.card_congr eUsed, Fintype.card_sigma]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Fintype.card_prod, Fintype.card_coe]
    have htot : Fintype.card ((OldGen × Fin n) ⊕ OutsideGen) =
        n * Fintype.card OldGen + Fintype.card OutsideGen := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring
    rw [hunused, ← hused, ← hsplit, htot]

private lemma cleanCopy_exact_fiber_and_distinct
    {OldGen OldClass F : Type} [Fintype OldGen] [DecidableEq OldGen]
    [Fintype OldClass] [DecidableEq OldClass] [AddCommGroup F]
    (W : WindingGroupData OldGen F) (oldClass : OldGen → OldClass)
    (hsame : ∀ x y : OldGen, oldClass x = oldClass y ↔ ∃ t : ℤ, W.diff x y = t • W.μ)
    (hsurj : Function.Surjective oldClass)
    (NewSpinC OutsideGen : Type) (endBuf n : ℕ)
    (liftSpinC : OldGen × ℕ → NewSpinC) (outsideSpinC : OutsideGen → NewSpinC)
    (_hn2 : 2 ≤ n)
    (hlift : ∀ a b : OldGen × ℕ, a.2 < n → b.2 < n →
      (liftSpinC a = liftSpinC b ↔ WindingRelGroup W n a b)) :
    let shift := canonShift W oldClass hsame
    (∀ (s : OldClass) (k : ℕ),
      k ∈ cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf s n →
      ∃ l : NewSpinC, ∀ g : (OldGen × Fin n) ⊕ OutsideGen,
        genSpinC liftSpinC outsideSpinC g = l ↔ inCleanCopy W oldClass shift s n k g) ∧
    (∀ (s1 s2 : OldClass) (k1 k2 : ℕ) (l1 l2 : NewSpinC),
      k1 ∈ cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf s1 n →
      k2 ∈ cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf s2 n →
      (∀ g : (OldGen × Fin n) ⊕ OutsideGen,
        genSpinC liftSpinC outsideSpinC g = l1 ↔ inCleanCopy W oldClass shift s1 n k1 g) →
      (∀ g : (OldGen × Fin n) ⊕ OutsideGen,
        genSpinC liftSpinC outsideSpinC g = l2 ↔ inCleanCopy W oldClass shift s2 n k2 g) →
      l1 = l2 → s1 = s2 ∧ k1 = k2) := by
  classical
  dsimp only
  set shift := canonShift W oldClass hsame
  constructor
  · intro s k hk
    have hclean : IsCleanCopy W oldClass shift liftSpinC outsideSpinC s n k := by
      unfold cleanCopyFinset at hk
      exact (Finset.mem_filter.mp hk).2
    obtain ⟨x0, hx0⟩ := hsurj s
    have hb0 := hclean.1 x0 hx0
    set i0 : ℕ := Int.toNat ((k : ℤ) - W.ε * shift x0)
    have hi0_cast : (i0 : ℤ) = (k : ℤ) - W.ε * shift x0 := Int.toNat_of_nonneg hb0.1
    have hi0_lt : i0 < n := by omega
    refine ⟨liftSpinC (x0, i0), fun g => ?_⟩
    constructor
    · intro hEq
      cases g with
      | inr o =>
        exact False.elim (hclean.2.2 x0 o hx0 hEq)
      | inl yj =>
        rcases yj with ⟨y, j⟩
        have hrel : WindingRelGroup W n (x0, i0) (y, j.1) :=
          (hlift (x0, i0) (y, j.1) hi0_lt j.2).mp hEq.symm
        exact hclean.2.1 x0 y j.1 hx0 j.2 hrel
    · intro hg
      cases g with
      | inr o => exact False.elim hg
      | inl yj =>
        rcases yj with ⟨y, j⟩
        rcases hg with ⟨hys, hj_eq⟩
        have hrel : WindingRelGroup W n (y, j.1) (x0, i0) := by
          refine ⟨0, ?_⟩
          have hdiff := canonShift_diff_eq W oldClass hsame y x0 (hys.trans hx0.symm)
          rw [hdiff, ← add_smul, hj_eq, hi0_cast]
          have hzero : (shift y - shift x0) +
              W.ε * (((k : ℤ) - W.ε * shift y) - ((k : ℤ) - W.ε * shift x0)) = 0 := by
            rcases W.hε with hε | hε <;> rw [hε] <;> ring
          rw [hzero, zero_smul, zero_smul]
        exact (hlift (y, j.1) (x0, i0) j.2 hi0_lt).mpr hrel
  · intro s1 s2 k1 k2 l1 l2 hk1 _ hl1 hl2 hl_eq
    have hclean1 : IsCleanCopy W oldClass shift liftSpinC outsideSpinC s1 n k1 := by
      unfold cleanCopyFinset at hk1
      exact (Finset.mem_filter.mp hk1).2
    obtain ⟨x1, hx1⟩ := hsurj s1
    have hb1 := hclean1.1 x1 hx1
    set i1 : ℕ := Int.toNat ((k1 : ℤ) - W.ε * shift x1)
    have hi1_cast : (i1 : ℤ) = (k1 : ℤ) - W.ε * shift x1 := Int.toNat_of_nonneg hb1.1
    have hi1_lt : i1 < n := by omega
    let g : (OldGen × Fin n) ⊕ OutsideGen := Sum.inl (x1, ⟨i1, hi1_lt⟩)
    have hg1 : inCleanCopy W oldClass shift s1 n k1 g := ⟨hx1, hi1_cast⟩
    have hg_l1 : genSpinC liftSpinC outsideSpinC g = l1 := (hl1 g).mpr hg1
    have hg2 : inCleanCopy W oldClass shift s2 n k2 g := (hl2 g).mp (hg_l1.trans hl_eq)
    rcases hg2 with ⟨hx1_s2, hi1_k2⟩
    refine ⟨hx1.symm.trans hx1_s2, ?_⟩
    have : (k1 : ℤ) = (k2 : ℤ) := by linarith [hi1_cast, hi1_k2]
    omega

/-- Proof of `core_admissibility_and_winding_separation` (§§4.2--4.3). -/
theorem core_admissibility_and_winding_separation_proof :
    (∀ (X : Type) [Fintype X] (F : Type) [AddCommGroup F] (W : WindingGroupData X F),
      ∃ φ_lam φ_μ : F →+ ℚ,
        φ_lam W.lam = 1 ∧ φ_lam W.μ = 0 ∧ φ_μ W.μ = 1 ∧ φ_μ W.lam = 0) ∧
    (∀ (X : Type) [Fintype X] (F : Type) [AddCommGroup F] (W : WindingGroupData X F)
        (n : ℕ) (a b : ℤ),
      (a • W.μ + b • W.lam = 0 → a = 0 ∧ b = 0) ∧
      (a • W.μ + b • (W.lam + (W.ε * (n : ℤ)) • W.μ) = 0 → a = 0 ∧ b = 0)) ∧
    (∀ (k : ℕ) (c : Fin k → ℤ),
      c ≠ 0 →
      ∃ p1 p2 : Fin k × Bool,
        0 < thinLobeCombination c p1 ∧ thinLobeCombination c p2 < 0) ∧
    (∀ (X : Type) [Fintype X] (F : Type) [AddCommGroup F] (W : WindingGroupData X F),
      ∃ B : ℕ, ∀ (n : ℕ) (x y : X) (i j : ℕ),
        i < n → j < n → B < i → i + B < n →
        WindingRelGroup W n (x, i) (y, j) →
        W.diff x y + (W.ε * ((i : ℤ) - (j : ℤ))) • W.μ = 0) ∧
    (∀ (OldGen OldClass F : Type) [Fintype OldGen] [DecidableEq OldGen]
        [Fintype OldClass] [DecidableEq OldClass] [AddCommGroup F]
        (W : WindingGroupData OldGen F)
        (oldClass : OldGen → OldClass)
        (hsame : ∀ x y : OldGen, oldClass x = oldClass y ↔ ∃ t : ℤ, W.diff x y = t • W.μ),
      let shift := canonShift W oldClass hsame
      (∀ x y : OldGen, oldClass x = oldClass y → W.diff x y = (shift x - shift y) • W.μ) ∧
      (Function.Surjective oldClass →
        ∀ (NewSpinC OutsideGen : Type) (endBuf n : ℕ)
          (liftSpinC : OldGen × ℕ → NewSpinC) (outsideSpinC : OutsideGen → NewSpinC),
          2 ≤ n →
          (∀ a b : OldGen × ℕ, a.2 < n → b.2 < n →
            (liftSpinC a = liftSpinC b ↔ WindingRelGroup W n a b)) →
          (∀ (s : OldClass) (k : ℕ),
            k ∈ cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf s n →
            ∃ l : NewSpinC, ∀ g : (OldGen × Fin n) ⊕ OutsideGen,
              genSpinC liftSpinC outsideSpinC g = l ↔ inCleanCopy W oldClass shift s n k g) ∧
          (∀ (s1 s2 : OldClass) (k1 k2 : ℕ) (l1 l2 : NewSpinC),
            k1 ∈ cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf s1 n →
            k2 ∈ cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf s2 n →
            (∀ g : (OldGen × Fin n) ⊕ OutsideGen,
              genSpinC liftSpinC outsideSpinC g = l1 ↔ inCleanCopy W oldClass shift s1 n k1 g) →
            (∀ g : (OldGen × Fin n) ⊕ OutsideGen,
              genSpinC liftSpinC outsideSpinC g = l2 ↔ inCleanCopy W oldClass shift s2 n k2 g) →
            l1 = l2 → s1 = s2 ∧ k1 = k2)) ∧
      ∃ C : ℕ, ∀ (NewSpinC OutsideGen : Type) [Fintype OutsideGen]
          (endBuf n K_out : ℕ)
          (liftSpinC : OldGen × ℕ → NewSpinC)
          (outsideSpinC : OutsideGen → NewSpinC),
        (2 ≤ n → ∀ a b : OldGen × ℕ, a.2 < n → b.2 < n →
          (liftSpinC a = liftSpinC b ↔ WindingRelGroup W n a b)) →
        Fintype.card OutsideGen ≤ K_out →
        2 ≤ n →
        (∀ s : OldClass,
          (cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf s n).card ≤ n ∧
          n ≤ (cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf s n).card +
            (2 * max C endBuf + K_out)) ∧
        Nat.card (UnusedGen W oldClass shift liftSpinC outsideSpinC endBuf n) +
          (∑ s : OldClass,
            (cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf s n).card *
              Fintype.card {x : OldGen // oldClass x = s}) =
          n * Fintype.card OldGen + Fintype.card OutsideGen) :=
  ⟨fun _ _ _ _ W => exists_dual_rat_functionals W,
   fun _ _ _ _ W n a b => zsmul_indep_of_group_data W n a b,
   fun _ c hc => thinLobe_admissibility c hc,
   fun _ _ _ _ W => winding_buffer_forces_zero_multiple W,
   fun _ _ _ _ _ _ _ _ W oldClass hsame =>
     ⟨fun x y hxy => canonShift_diff_eq W oldClass hsame x y hxy,
      fun hsurj NewSpinC OutsideGen endBuf n liftSpinC outsideSpinC hn2 hlift =>
        cleanCopy_exact_fiber_and_distinct W oldClass hsame hsurj
          NewSpinC OutsideGen endBuf n liftSpinC outsideSpinC hn2 hlift,
      cleanCopyFinset_bounds_and_unused_partition W oldClass hsame⟩⟩

/-! ## Section 4.4--4.5: Sign gauges, polygon Leibniz maps, area-filtered matrices, and O(1) slope -/

private lemma finDimComplex_homologyDim_le (C : FinDimComplex) :
    C.homologyDim ≤ C.chainDim := by
  have hq := LinearMap.finrank_range_add_finrank_ker C.boundaries.mkQ
  have hr : LinearMap.range C.boundaries.mkQ = ⊤ :=
    LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective C.boundaries)
  rw [hr, finrank_top, Submodule.ker_mkQ] at hq
  have hc := Submodule.finrank_le C.cycles
  change C.homologyDim + Module.finrank ℂ C.boundaries = Module.finrank ℂ C.cycles at hq
  change Module.finrank ℂ C.cycles ≤ C.chainDim at hc
  omega

private lemma chainMap_bijective_homology_iso {C D : FinDimComplex} (f : ChainMap C D)
    (hbij : Function.Bijective f.toLinearMap) :
    Nonempty (C.Homology ≃ₗ[ℂ] D.Homology) ∧ C.homologyDim = D.homologyDim := by
  let eV : C.V ≃ₗ[ℂ] D.V := LinearEquiv.ofBijective f.toLinearMap hbij
  have hcomm : ∀ x : C.V, D.d (eV x) = eV (C.d x) := fun x =>
    LinearMap.congr_fun f.comm x
  have hcomm_symm : ∀ y : D.V, C.d (eV.symm y) = eV.symm (D.d y) := by
    intro y
    apply eV.injective
    rw [← hcomm, eV.apply_symm_apply, eV.apply_symm_apply]
  let eCyc : C.cycles ≃ₗ[ℂ] D.cycles :=
    { toFun := fun x => ⟨eV x.1, by
        change D.d (eV x.1) = 0
        rw [hcomm, show C.d x.1 = 0 from x.2, map_zero]⟩
      invFun := fun y => ⟨eV.symm y.1, by
        change C.d (eV.symm y.1) = 0
        rw [hcomm_symm, show D.d y.1 = 0 from y.2, map_zero]⟩
      left_inv := fun x => Subtype.ext (eV.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eV.apply_symm_apply y.1)
      map_add' := fun x y => Subtype.ext (map_add eV x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul eV c x.1) }
  have hmap : C.boundaries.map eCyc.toLinearMap = D.boundaries := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hx with ⟨v, hv⟩
      refine ⟨eV v, ?_⟩
      change D.d (eV v) = eV x.1
      rw [hcomm, hv]
      rfl
    · intro hy
      rcases hy with ⟨w, hw⟩
      refine ⟨eCyc.symm y, ?_, eCyc.apply_symm_apply y⟩
      refine ⟨eV.symm w, ?_⟩
      change C.d (eV.symm w) = eV.symm y.1
      rw [hcomm_symm, hw]
      rfl
  let eHom : C.Homology ≃ₗ[ℂ] D.Homology :=
    Submodule.Quotient.equiv C.boundaries D.boundaries eCyc hmap
  exact ⟨⟨eHom⟩, eHom.finrank_eq⟩

private lemma sign_gauge_chain_iso
    {S : Type} [Fintype S] [DecidableEq S] (R : SignRatioData S)
    (C1 C2 : FinDimComplex)
    (b1 : C1.V ≃ₗ[ℂ] (S → ℂ)) (b2 : C2.V ≃ₗ[ℂ] (S → ℂ))
    (M1 M2 : Matrix S S ℂ)
    (h1 : b1.toLinearMap.comp C1.d = (Matrix.toLin' M1).comp b1.toLinearMap)
    (h2 : b2.toLinearMap.comp C2.d = (Matrix.toLin' M2).comp b2.toLinearMap)
    (hratio : ∀ i j : S, M1 i j ≠ 0 ∨ M2 i j ≠ 0 →
      M2 i j = ((R.ratio i j : ℤ) : ℂ) * M1 i j) :
    Nonempty (C1.Homology ≃ₗ[ℂ] C2.Homology) ∧ C1.homologyDim = C2.homologyDim := by
  have hall : ∀ i j : S, M2 i j = ((R.ratio i j : ℤ) : ℂ) * M1 i j := by
    intro i j
    by_cases hnz : M1 i j ≠ 0 ∨ M2 i j ≠ 0
    · exact hratio i j hnz
    · push Not at hnz
      rw [hnz.1, hnz.2, mul_zero]
  by_cases hne : Nonempty S
  · rcases hne with ⟨v0⟩
    let g : S → ℤˣ := fun x => R.ratio v0 x
    have hmul_g : ∀ i j : S,
        ((g i : ℤ) : ℂ) * ((R.ratio i j : ℤ) : ℂ) = ((g j : ℤ) : ℂ) := by
      intro i j
      have h : g i * R.ratio i j = g j := R.ratio_mul v0 i j
      have hZ : (g i : ℤ) * (R.ratio i j : ℤ) = (g j : ℤ) := by
        rw [← Units.val_mul, h]
      exact_mod_cast hZ
    have hg_sq : ∀ i : S, ((g i : ℤ) : ℂ) * (((g i)⁻¹ : ℤˣ) : ℤ) = 1 := by
      intro i
      have hZ : (g i : ℤ) * (((g i)⁻¹ : ℤˣ) : ℤ) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact_mod_cast hZ
    have hg_sq' : ∀ i : S, ((((g i)⁻¹ : ℤˣ) : ℤ) : ℂ) * ((g i : ℤ) : ℂ) = 1 := by
      intro i
      rw [mul_comm]
      exact hg_sq i
    let D : (S → ℂ) ≃ₗ[ℂ] (S → ℂ) :=
      { toFun := fun v i => ((g i : ℤ) : ℂ) * v i
        invFun := fun v i => ((((g i)⁻¹ : ℤˣ) : ℤ) : ℂ) * v i
        left_inv := fun v => by
          ext i; dsimp only; rw [← mul_assoc, hg_sq', one_mul]
        right_inv := fun v => by
          ext i; dsimp only; rw [← mul_assoc, hg_sq, one_mul]
        map_add' := fun u v => by ext i; simp only [Pi.add_apply]; ring
        map_smul' := fun c v => by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hDcomm : D.toLinearMap.comp (Matrix.toLin' M2) =
        (Matrix.toLin' M1).comp D.toLinearMap := by
      apply LinearMap.ext
      intro v
      funext i
      simp only [LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, D,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hall i j]
      calc ((g i : ℤ) : ℂ) * (((R.ratio i j : ℤ) : ℂ) * M1 i j * v j)
          = (((g i : ℤ) : ℂ) * ((R.ratio i j : ℤ) : ℂ)) * M1 i j * v j := by ring
        _ = ((g j : ℤ) : ℂ) * M1 i j * v j := by rw [hmul_g i j]
        _ = M1 i j * (((g j : ℤ) : ℂ) * v j) := by ring
    let fEquiv : C2.V ≃ₗ[ℂ] C1.V := (b2.trans D).trans b1.symm
    have hfcomm : C1.d.comp fEquiv.toLinearMap = fEquiv.toLinearMap.comp C2.d := by
      apply LinearMap.ext
      intro x
      apply b1.injective
      have h1x := LinearMap.congr_fun h1 (fEquiv x)
      have h2x := LinearMap.congr_fun h2 x
      have hDx := LinearMap.congr_fun hDcomm (b2 x)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, fEquiv,
        LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at h1x h2x hDx ⊢
      rw [h1x, ← hDx, ← h2x]
    let fCM : ChainMap C2 C1 := ⟨fEquiv.toLinearMap, hfcomm⟩
    obtain ⟨⟨eHom⟩, hdim⟩ := chainMap_bijective_homology_iso fCM fEquiv.bijective
    exact ⟨⟨eHom.symm⟩, hdim.symm⟩
  · have : IsEmpty S := not_nonempty_iff.mp hne
    let fEquiv : C1.V ≃ₗ[ℂ] C2.V := b1.trans b2.symm
    have hfcomm : C2.d.comp fEquiv.toLinearMap = fEquiv.toLinearMap.comp C1.d := by
      apply LinearMap.ext
      intro x
      apply b2.injective
      funext i
      exact IsEmpty.elim inferInstance i
    let fCM : ChainMap C1 C2 := ⟨fEquiv.toLinearMap, hfcomm⟩
    exact chainMap_bijective_homology_iso fCM fEquiv.bijective

private lemma areaFilteredMatrix_sort_and_invertible
    {S : Type} [Fintype S] [DecidableEq S] (A : AreaFilteredMatrix S) :
    (∃ (e : Fin (Fintype.card S) ≃ S) (U : UnitDiagTriangularMatrix (Fintype.card S)),
      ∀ i j : Fin (Fintype.card S), U.M i j = A.M (e i) (e j)) ∧
    IsUnit A.M.det ∧ IsUnit A.M ∧
    IsUnit (A.M.map (Int.castRingHom ℂ)).det ∧
    Function.Bijective (complexLinearOfIntMatrixOn A.M) := by
  let e0 : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let σ : Equiv.Perm (Fin (Fintype.card S)) := Tuple.sort (fun k => A.area (e0 k))
  let e : Fin (Fintype.card S) ≃ S := σ.trans e0
  have hmono : Monotone (fun k : Fin (Fintype.card S) => A.area (e k)) :=
    Tuple.monotone_sort (fun k => A.area (e0 k))
  let U : UnitDiagTriangularMatrix (Fintype.card S) :=
    { M := A.M.submatrix e e
      upper := fun i j hij => by
        by_contra hne
        rcases A.filtered (e i) (e j) hne with heq | hlt
        · exact (ne_of_gt hij) (e.injective heq)
        · exact not_lt_of_ge (hmono (le_of_lt hij)) hlt
      unit_diag := fun i => A.unit_diag (e i) }
  have htri : U.M.BlockTriangular id := fun i j hij => U.upper i j hij
  have hUdet_eq : U.M.det = ∏ i : Fin (Fintype.card S), U.M i i :=
    Matrix.det_of_isUpperTriangular htri
  have hUdet_unit : IsUnit U.M.det := by
    rw [hUdet_eq]
    refine Finset.prod_induction (fun i : Fin (Fintype.card S) => U.M i i)
      (fun x : ℤ => IsUnit x) (fun _ _ ha hb => ha.mul hb) isUnit_one (fun i _ => ?_)
    rcases U.unit_diag i with h1 | hneg
    · rw [h1]; exact isUnit_one
    · rw [hneg]; exact isUnit_one.neg
  have hdet_eq : U.M.det = A.M.det := Matrix.det_submatrix_equiv_self e A.M
  have hdet_unit : IsUnit A.M.det := hdet_eq ▸ hUdet_unit
  have hM_unit : IsUnit A.M := (Matrix.isUnit_iff_isUnit_det A.M).mpr hdet_unit
  have hC_det_unit : IsUnit (A.M.map (Int.castRingHom ℂ)).det := by
    change IsUnit ((Int.castRingHom ℂ).mapMatrix A.M).det
    rw [← RingHom.map_det]
    exact hdet_unit.map (Int.castRingHom ℂ)
  have hC_unit : IsUnit (A.M.map (Int.castRingHom ℂ)) :=
    (Matrix.isUnit_iff_isUnit_det (A.M.map (Int.castRingHom ℂ))).mpr hC_det_unit
  rcases hC_unit with ⟨u, hu⟩
  have hbij : Function.Bijective (complexLinearOfIntMatrixOn A.M) := by
    unfold complexLinearOfIntMatrixOn
    rw [← hu]
    refine ⟨Function.LeftInverse.injective (g := Matrix.toLin' (↑u⁻¹ : Matrix S S ℂ)) ?_,
      Function.RightInverse.surjective (g := Matrix.toLin' (↑u⁻¹ : Matrix S S ℂ)) ?_⟩
    · intro x
      change (Matrix.toLin' (↑u⁻¹ : Matrix S S ℂ)).comp
        (Matrix.toLin' (↑u : Matrix S S ℂ)) x = x
      rw [← Matrix.toLin'_mul, Units.inv_mul, Matrix.toLin'_one]
      rfl
    · intro x
      change (Matrix.toLin' (↑u : Matrix S S ℂ)).comp
        (Matrix.toLin' (↑u⁻¹ : Matrix S S ℂ)) x = x
      rw [← Matrix.toLin'_mul, Units.mul_inv, Matrix.toLin'_one]
      rfl
  exact ⟨⟨e, U, fun _ _ => rfl⟩, hdet_unit, hM_unit, hC_det_unit, hbij⟩

private lemma tendsto_slope_of_bounded_err (f : ℕ → ℕ) (d K : ℕ)
    (hK : ∀ n : ℕ, 2 ≤ n → Int.natAbs ((f n : ℤ) - (n : ℤ) * (d : ℤ)) ≤ K) :
    Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ)) atTop (nhds (d : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 2 (Nat.ceil ((K : ℝ) / ε) + 1), fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbound_int : Int.natAbs ((f n : ℤ) - (n : ℤ) * (d : ℤ)) ≤ K := hK n hn2
  have hbound_real : |(f n : ℝ) - (n : ℝ) * (d : ℝ)| ≤ (K : ℝ) := by
    have h1 : (Int.natAbs ((f n : ℤ) - (n : ℤ) * (d : ℤ)) : ℝ) ≤ (K : ℝ) :=
      Nat.cast_le.mpr hbound_int
    have hcast : (((f n : ℤ) - (n : ℤ) * (d : ℤ) : ℤ) : ℝ) = (f n : ℝ) - (n : ℝ) * (d : ℝ) := by
      push_cast
      rfl
    have h2 : |(f n : ℝ) - (n : ℝ) * (d : ℝ)| =
        (Int.natAbs ((f n : ℤ) - (n : ℤ) * (d : ℤ)) : ℝ) := by
      rw [← hcast, ← Int.cast_abs, Int.abs_eq_natAbs]
      simp
    linarith
  have hdist : dist ((f n : ℝ) / (n : ℝ)) (d : ℝ) =
      |(f n : ℝ) - (n : ℝ) * (d : ℝ)| / (n : ℝ) := by
    rw [Real.dist_eq]
    have hsub : (f n : ℝ) / (n : ℝ) - (d : ℝ) = ((f n : ℝ) - (n : ℝ) * (d : ℝ)) / (n : ℝ) := by
      field_simp [ne_of_gt hn_pos]
    rw [hsub, abs_div, abs_of_pos hn_pos]
  rw [hdist]
  have hKdiv : (K : ℝ) / ε < (n : ℝ) := by
    have h1 : (K : ℝ) / ε ≤ (Nat.ceil ((K : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil ((K : ℝ) / ε) + 1 ≤ n := le_trans (le_max_right _ _) hn
    have h3 : (Nat.ceil ((K : ℝ) / ε) : ℝ) < (n : ℝ) :=
      Nat.cast_lt.mpr (by omega)
    linarith
  have hKn : (K : ℝ) / (n : ℝ) < ε := by
    rw [div_lt_iff₀ hn_pos]
    have hmul := (div_lt_iff₀ hε).mp hKdiv
    linarith
  have hstep : |(f n : ℝ) - (n : ℝ) * (d : ℝ)| / (n : ℝ) ≤ (K : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right hbound_real (le_of_lt hn_pos)
  linarith

/-- Chain-level direct-sum homology commutation for any block-diagonal matrix complex:
`H(matrixComplex D hD) ≃ₗ[ℂ] ∀ b : Block, H(restrictComplex D hD (fun g => part g = b))`. -/
theorem matrixComplex_homology_pi_equiv
    {G Block : Type} [Fintype G] [DecidableEq G] [Fintype Block] [DecidableEq Block]
    (D : Matrix G G ℂ) (hD : D * D = 0)
    (part : G → Block) (hpart : ∀ g1 g2 : G, D g1 g2 ≠ 0 → part g1 = part g2) :
    Nonempty ((matrixComplex D hD).Homology ≃ₗ[ℂ]
      ∀ b : Block,
        (restrictComplex D hD (fun g => part g = b) (part_homog_iff D part hpart b)).Homology) := by
  let C : FinDimComplex := matrixComplex D hD
  let Cb : Block → FinDimComplex := fun b =>
    restrictComplex D hD (fun g => part g = b) (part_homog_iff D part hpart b)
  let proj : ∀ b : Block, C.V →ₗ[ℂ] (Cb b).V := fun b =>
    { toFun := fun v g => v g.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let reassemble : (∀ b : Block, (Cb b).V) →ₗ[ℂ] C.V :=
    { toFun := fun w g => w (part g) ⟨g, rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hproj_reassemble : ∀ (w : ∀ b : Block, (Cb b).V) (b : Block),
      proj b (reassemble w) = w b := by
    intro w b
    funext g
    rcases g with ⟨g, hg⟩
    change w (part g) ⟨g, rfl⟩ = w b ⟨g, hg⟩
    subst hg
    rfl
  have hreassemble_proj : ∀ (v : C.V), reassemble (fun b => proj b v) = v := by
    intro v
    rfl
  have hcomm : ∀ (b : Block) (v : C.V), (Cb b).d (proj b v) = proj b (C.d v) := by
    intro b v
    funext g1
    change (∑ g2 : {g : G // part g = b}, D g1.1 g2.1 * v g2.1) = ∑ g2 : G, D g1.1 g2 * v g2
    calc ∑ g2 : {g : G // part g = b}, D g1.1 g2.1 * v g2.1
        = ∑ g2 ∈ Finset.univ.filter (fun g => part g = b), D g1.1 g2 * v g2 :=
          (Finset.sum_subtype (Finset.univ.filter (fun g => part g = b))
            (by simp) (fun g2 => D g1.1 g2 * v g2)).symm
      _ = ∑ g2 : G, D g1.1 g2 * v g2 := by
          refine Finset.sum_subset (Finset.filter_subset _ _) (fun g2 _ hg2 => ?_)
          have hne_b : part g2 ≠ b := by simpa using hg2
          have hd0 : D g1.1 g2 = 0 := by
            by_contra hnz
            exact hne_b ((hpart g1.1 g2 hnz).symm.trans g1.2)
          rw [hd0, zero_mul]
  let Φ : C.cycles →ₗ[ℂ] (∀ b : Block, (Cb b).Homology) :=
    { toFun := fun x b =>
        Submodule.Quotient.mk ⟨proj b x.1, by
          change (Cb b).d (proj b x.1) = 0
          rw [hcomm b x.1, show C.d x.1 = 0 from x.2, map_zero]⟩
      map_add' := fun x y => by
        funext b
        rfl
      map_smul' := fun c x => by
        funext b
        rfl }
  have hΦ_surj : Function.Surjective Φ := by
    intro q
    have hchoose : ∀ b : Block, ∃ wb : (Cb b).cycles, Submodule.Quotient.mk wb = q b :=
      fun b => Submodule.Quotient.mk_surjective _ (q b)
    let wb : ∀ b : Block, (Cb b).cycles := fun b => Classical.choose (hchoose b)
    have hwb : ∀ b : Block, Submodule.Quotient.mk (wb b) = q b :=
      fun b => Classical.choose_spec (hchoose b)
    let v : C.V := reassemble (fun b => (wb b).1)
    have hv_cyc : v ∈ C.cycles := by
      change C.d v = 0
      rw [← hreassemble_proj (C.d v)]
      have hzero : (fun b => proj b (C.d v)) = 0 := by
        funext b
        rw [← hcomm b v, hproj_reassemble (fun b' => (wb b').1) b]
        exact (wb b).2
      rw [hzero, map_zero]
    refine ⟨⟨v, hv_cyc⟩, ?_⟩
    funext b
    change Submodule.Quotient.mk ⟨proj b v, _⟩ = q b
    have hsub : (⟨proj b v, by
        change (Cb b).d (proj b v) = 0
        rw [hcomm b v, show C.d v = 0 from hv_cyc, map_zero]⟩ : (Cb b).cycles) = wb b :=
      Subtype.ext (hproj_reassemble (fun b' => (wb b').1) b)
    rw [hsub, hwb b]
  have hΦ_ker : LinearMap.ker Φ = C.boundaries := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx
      have hbd_each : ∀ b : Block, ∃ ub : (Cb b).V, (Cb b).d ub = proj b x.1 := by
        intro b
        have hqb : Submodule.Quotient.mk (p := (Cb b).boundaries)
            ⟨proj b x.1, by
              change (Cb b).d (proj b x.1) = 0
              rw [hcomm b x.1, show C.d x.1 = 0 from x.2, map_zero]⟩ = 0 :=
          congrFun hx b
        rw [Submodule.Quotient.mk_eq_zero] at hqb
        rcases hqb with ⟨ub, hub⟩
        exact ⟨ub, hub⟩
      let u : C.V := reassemble (fun b => Classical.choose (hbd_each b))
      refine ⟨u, ?_⟩
      change C.d u = x.1
      rw [← hreassemble_proj (C.d u), ← hreassemble_proj x.1]
      congr 1
      funext b
      rw [← hcomm b u, hproj_reassemble (fun b' => Classical.choose (hbd_each b')) b]
      exact Classical.choose_spec (hbd_each b)
    · rintro ⟨u, hu⟩
      funext b
      change Submodule.Quotient.mk (p := (Cb b).boundaries) ⟨proj b x.1, _⟩ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨proj b u, ?_⟩
      change (Cb b).d (proj b u) = proj b x.1
      rw [hcomm b u, show C.d u = x.1 from hu]
  let e1 : C.Homology ≃ₗ[ℂ] (C.cycles ⧸ LinearMap.ker Φ) :=
    Submodule.quotEquivOfEq C.boundaries (LinearMap.ker Φ) hΦ_ker.symm
  let e2 : (C.cycles ⧸ LinearMap.ker Φ) ≃ₗ[ℂ] (∀ b : Block, (Cb b).Homology) :=
    Φ.quotKerEquivOfSurjective hΦ_surj
  exact ⟨e1.trans e2⟩

/-- Proof of `core_sign_gauge_and_triangular_chain_iso` (§§4.4--4.5). -/
theorem core_sign_gauge_and_triangular_chain_iso_proof :
    (∀ (S : Type) [Fintype S] [DecidableEq S] (R : SignRatioData S)
        (C1 C2 : FinDimComplex)
        (b1 : C1.V ≃ₗ[ℂ] (S → ℂ)) (b2 : C2.V ≃ₗ[ℂ] (S → ℂ))
        (M1 M2 : Matrix S S ℂ),
      b1.toLinearMap.comp C1.d = (Matrix.toLin' M1).comp b1.toLinearMap →
      b2.toLinearMap.comp C2.d = (Matrix.toLin' M2).comp b2.toLinearMap →
      (∀ i j : S, M1 i j ≠ 0 ∨ M2 i j ≠ 0 →
        M2 i j = ((R.ratio i j : ℤ) : ℂ) * M1 i j) →
      Nonempty (C1.Homology ≃ₗ[ℂ] C2.Homology) ∧ C1.homologyDim = C2.homologyDim) ∧
    (∀ (k : ℕ) (V : Type) [AddCommGroup V] (τ σ : Fin k → ℤˣ) (v : Fin k → V),
      ∑ j : Fin k,
        ((((τ j : ℤ) * (σ j : ℤ)) • v j) + (((τ j : ℤ) * (-(σ j : ℤ))) • v j)) = 0) ∧
    (∀ (C1 C2 C3 : FinDimComplex) (P : C1.V →ₗ[ℂ] C1.V) (μ : C1.V →ₗ[ℂ] C2.V →ₗ[ℂ] C3.V),
      (∀ x y, C3.d (μ x y) = μ (C1.d x) y + μ (P x) (C2.d y)) →
      ∀ θ : C2.V, C2.d θ = 0 →
        ∃ f : ChainMap C1 C3, ∀ x : C1.V, f.toLinearMap x = μ x θ) ∧
    (∀ (S : Type) [Fintype S] [DecidableEq S] (A : AreaFilteredMatrix S),
      (∃ (e : Fin (Fintype.card S) ≃ S) (U : UnitDiagTriangularMatrix (Fintype.card S)),
        ∀ i j : Fin (Fintype.card S), U.M i j = A.M (e i) (e j)) ∧
      IsUnit A.M.det ∧ IsUnit A.M ∧
      IsUnit (A.M.map (Int.castRingHom ℂ)).det ∧
      Function.Bijective (complexLinearOfIntMatrixOn A.M)) ∧
    (∀ C : FinDimComplex, C.homologyDim ≤ C.chainDim) ∧
    (∀ (C D : FinDimComplex) (f : ChainMap C D),
      Function.Bijective f.toLinearMap →
      Nonempty (C.Homology ≃ₗ[ℂ] D.Homology) ∧ C.homologyDim = D.homologyDim) ∧
    (∀ (G Block : Type) [Fintype G] [DecidableEq G] [Fintype Block] [DecidableEq Block]
        (D : Matrix G G ℂ) (hD : D * D = 0)
        (part : G → Block) (hpart : ∀ g1 g2 : G, D g1 g2 ≠ 0 → part g1 = part g2),
      Nonempty ((matrixComplex D hD).Homology ≃ₗ[ℂ]
        ∀ b : Block,
          (restrictComplex D hD (fun g => part g = b) (part_homog_iff D part hpart b)).Homology)) ∧
    (∀ (f : ℕ → ℕ) (d K : ℕ),
      (∀ n : ℕ, 2 ≤ n → Int.natAbs ((f n : ℤ) - (n : ℤ) * (d : ℤ)) ≤ K) →
      Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ)) atTop (nhds (d : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S _ _ R C1 C2 b1 b2 M1 M2 h1 h2 hratio
    exact sign_gauge_chain_iso R C1 C2 b1 b2 M1 M2 h1 h2 hratio
  · intro k V _ τ σ v
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [← add_smul]
    have h0 : (τ j : ℤ) * (σ j : ℤ) + (τ j : ℤ) * (-(σ j : ℤ)) = 0 := by ring
    rw [h0, zero_smul]
  · intro C1 C2 C3 P μ hleib θ hθ
    refine ⟨⟨μ.flip θ, ?_⟩, fun _ => rfl⟩
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, hleib x θ, hθ, map_zero, add_zero]
  · intro S _ _ A
    exact areaFilteredMatrix_sort_and_invertible A
  · intro C
    exact finDimComplex_homologyDim_le C
  · intro C D f hbij
    exact chainMap_bijective_homology_iso f hbij
  · intro G Block _ _ _ _ D hD part hpart
    exact matrixComplex_homology_pi_equiv D hD part hpart
  · intro f d K hK
    exact tendsto_slope_of_bounded_err f d K hK

/-- Reusable helper for Theorem 4.1: a `DirectedAreaFilteredChainMap` in either direction
(`oldToNew` or `newToOld`) derives `∂θ = 0` and the `ChainMap` property from `hbdry` and `hleib`,
then induces equal complex homology dimensions via unsorted `AreaFilteredMatrix` invertibility. -/
theorem directedAreaFilteredChainMap_homologyDim_eq
    {C D : FinDimComplex} {S : Type} [Fintype S] [DecidableEq S]
    {bC : C.V ≃ₗ[ℂ] (S → ℂ)} {bD : D.V ≃ₗ[ℂ] (S → ℂ)}
    (m : DirectedAreaFilteredChainMap C D S bC bD) :
    D.homologyDim = C.homologyDim := by
  cases m with
  | oldToNew C_aux θ k τ σ v hbdry P μ hleib A hmat =>
    have hθ0 : C_aux.d θ = 0 := by
      rw [hbdry]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [← add_smul]
      have h0 : (τ j : ℤ) * (σ j : ℤ) + (τ j : ℤ) * (-(σ j : ℤ)) = 0 := by ring
      rw [h0, zero_smul]
    let f : ChainMap C D :=
      ⟨LinearMap.flip μ θ, by
        apply LinearMap.ext
        intro x
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, hleib x θ, hθ0, map_zero, add_zero]⟩
    have hAbij : Function.Bijective (complexLinearOfIntMatrixOn A.M) :=
      (areaFilteredMatrix_sort_and_invertible A).2.2.2.2
    have hcomp : Function.Bijective (bD.toLinearMap.comp f.toLinearMap) := by
      rw [show bD.toLinearMap.comp f.toLinearMap =
            (complexLinearOfIntMatrixOn A.M).comp bC.toLinearMap from hmat]
      exact hAbij.comp bC.bijective
    have hfbij : Function.Bijective f.toLinearMap := by
      have h1 : f.toLinearMap = bD.symm.toLinearMap.comp (bD.toLinearMap.comp f.toLinearMap) := by
        ext x; simp
      rw [h1]
      exact bD.symm.bijective.comp hcomp
    exact (chainMap_bijective_homology_iso f hfbij).2.symm
  | newToOld C_aux θ k τ σ v hbdry P μ hleib A hmat =>
    have hθ0 : C_aux.d θ = 0 := by
      rw [hbdry]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [← add_smul]
      have h0 : (τ j : ℤ) * (σ j : ℤ) + (τ j : ℤ) * (-(σ j : ℤ)) = 0 := by ring
      rw [h0, zero_smul]
    let f : ChainMap D C :=
      ⟨LinearMap.flip μ θ, by
        apply LinearMap.ext
        intro x
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, hleib x θ, hθ0, map_zero, add_zero]⟩
    have hAbij : Function.Bijective (complexLinearOfIntMatrixOn A.M) :=
      (areaFilteredMatrix_sort_and_invertible A).2.2.2.2
    have hcomp : Function.Bijective (bC.toLinearMap.comp f.toLinearMap) := by
      rw [show bC.toLinearMap.comp f.toLinearMap =
            (complexLinearOfIntMatrixOn A.M).comp bD.toLinearMap from hmat]
      exact hAbij.comp bD.bijective
    have hfbij : Function.Bijective f.toLinearMap := by
      have h1 : f.toLinearMap = bC.symm.toLinearMap.comp (bC.toLinearMap.comp f.toLinearMap) := by
        ext x; simp
      rw [h1]
      exact bC.symm.bijective.comp hcomp
    exact (chainMap_bijective_homology_iso f hfbij).2

/-! ## Remark 5.4: Quantitative obstructions beyond `H_2 = 0` -/

/-- Proof of `core_rem_5_4_obstructions` (Remark 5.4). -/
theorem core_rem_5_4_obstructions_proof :
    (∀ L : ℕ, 2 ≤ L → 1 ≤ L - 1) ∧
    (Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds (0 : ℝ)) ∧
      (0 : ℝ) ≠ (2 : ℝ) ∧
      ¬ ∃ K : ℕ, ∀ n : ℕ, 2 ≤ n → Int.natAbs ((1 : ℤ) - (n : ℤ) * (2 : ℤ)) ≤ K) ∧
    (∀ r0 : ℕ,
      (r0, r0 + 2) ≠ (r0 + 2, r0) ∧
      ({r0, r0 + 2} : Finset ℕ) = ({r0 + 2, r0} : Finset ℕ)) := by
  refine ⟨fun L hL => by omega, ⟨?_, by norm_num, ?_⟩, fun r0 => ⟨?_, Finset.pair_comm r0 (r0 + 2)⟩⟩
  · exact tendsto_one_div_atTop_nhds_zero_nat
  · rintro ⟨K, hK⟩
    have h := hK (K + 2) (by omega)
    omega
  · intro heq
    have hfst := congrArg Prod.fst heq
    dsimp at hfst
    omega

end KronheimerMrowkaFloerComparison
