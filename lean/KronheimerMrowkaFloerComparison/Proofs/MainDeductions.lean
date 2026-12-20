-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KronheimerMrowkaFloerComparison.Defs.Core
public import KronheimerMrowkaFloerComparison.Defs.FloerInterface
public import KronheimerMrowkaFloerComparison.Proofs.AlgebraicCores
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace KronheimerMrowkaFloerComparison

open scoped BigOperators TensorProduct
open Filter Topology

/-! ## Section 2: Lemma 2.1, Lemma 2.2, and Theorem 2.3 -/

theorem lem_2_1_alex_graded_knot_proof
    (knotIn : KnotS3AlexanderInput) (K : knotIn.KnotS3) :
    ∀ s : ℤ, knotIn.khiGradDim K s = knotIn.hfkGradDim K s := by
  obtain ⟨n, gss, h0, hinf⟩ := knotIn.blsy26_thm_1_6 K
  have hsum_hfk :
      ∑ s ∈ gss.supp, Module.finrank ℂ ((gss.slice s).page 0).V =
        totalGradDim (stabilizeGradDim (knotIn.hfkGradDim K) n) := by
    unfold totalGradDim
    rw [Finsupp.sum_of_support_subset _ (s := gss.supp)]
    · refine Finset.sum_congr rfl fun s _ => h0 s
    · intro s hs
      by_contra hnot
      have hz := (gss.outside_zero s hnot).1
      rw [h0 s] at hz
      exact (Finsupp.mem_support_iff.mp hs) hz
    · intro _ _; rfl
  have hsum_khi :
      ∑ s ∈ gss.supp, Module.finrank ℂ (gss.slice s).eInf =
        totalGradDim (stabilizeGradDim (knotIn.khiGradDim K) n) := by
    unfold totalGradDim
    rw [Finsupp.sum_of_support_subset _ (s := gss.supp)]
    · refine Finset.sum_congr rfl fun s _ => hinf s
    · intro s hs
      by_contra hnot
      have hz := (gss.outside_zero s hnot).2
      rw [hinf s] at hz
      exact (Finsupp.mem_support_iff.mp hs) hz
    · intro _ _; rfl
  have hcore := core_laurent_cancellation_and_ss_collapse_proof
  have htot_eq :
      ∑ s ∈ gss.supp, Module.finrank ℂ ((gss.slice s).page 0).V =
        ∑ s ∈ gss.supp, Module.finrank ℂ (gss.slice s).eInf := by
    rw [hsum_hfk, hsum_khi, (hcore.1 _ n).2, (hcore.1 _ n).2, knotIn.jia26_thm_1_3 K]
  have hpt := (hcore.2.2.2 gss htot_eq).2
  have hstab_eq :
      stabilizeGradDim (knotIn.khiGradDim K) n = stabilizeGradDim (knotIn.hfkGradDim K) n := by
    ext s
    rw [← hinf s, ← h0 s, hpt s]
  have hfun_eq := hcore.2.1 (knotIn.khiGradDim K) (knotIn.hfkGradDim K) n hstab_eq
  intro s
  exact congrArg (fun f => f s) hfun_eq

private theorem pob_reduce_to_connected_binding
    (ctx : SuturedFloerContext) (knotIn : KnotS3AlexanderInput)
    (hbIn : HandlebodyBaseInput ctx knotIn) (H : ctx.Sutured) :
    ∀ (k : ℕ) (pob : hbIn.PartialOpenBook H),
      hbIn.numBoundaryComponents pob = k + 1 →
      ∃ pob' : hbIn.PartialOpenBook H, hbIn.numBoundaryComponents pob' = 1 := by
  intro k
  induction k with
  | zero =>
    intro pob hpob
    exact ⟨pob, hpob⟩
  | succ k ih =>
    intro pob hpob
    have h2 : 2 ≤ hbIn.numBoundaryComponents pob := by omega
    obtain ⟨pob1, hpob1⟩ := hbIn.eo08_positive_stabilization pob h2
    exact ih pob1 (by omega)

private theorem contact_chain_inv
    (ctx : SuturedFloerContext) (knotIn : KnotS3AlexanderInput)
    (hbIn : HandlebodyBaseInput ctx knotIn)
    (r : ℕ) (chain : Fin (r + 1) → ctx.Sutured)
    (hrel : ∀ i : Fin r, hbIn.ContactOneHandleRel (chain i.castSucc) (chain i.succ)) :
    ∀ (j : ℕ) (hj : j ≤ r),
      ctx.iDim (chain 0) = ctx.iDim (chain ⟨j, Nat.lt_succ_of_le hj⟩) ∧
      ctx.hDim (chain 0) = ctx.hDim (chain ⟨j, Nat.lt_succ_of_le hj⟩) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨rfl, rfl⟩
  | succ j ih =>
    intro hj
    have hj' : j ≤ r := Nat.le_of_succ_le hj
    obtain ⟨hi, hh⟩ := ih hj'
    have hstep := hbIn.bs16b_juh06_one_handle_inv (hrel ⟨j, hj⟩)
    exact ⟨hi.trans hstep.1, hh.trans hstep.2⟩

theorem lem_2_2_handlebody_to_seifert_proof
    (ctx : SuturedFloerContext) (knotIn : KnotS3AlexanderInput)
    (hbIn : HandlebodyBaseInput ctx knotIn)
    (H : ctx.Sutured)
    (hne : ctx.IsNonempty H) (hconn : ctx.IsConnected H) (hhb : ctx.IsHandlebody H) :
    ∃ (K : knotIn.KnotS3) (S : hbIn.SeifertSurface K) (r : ℕ)
      (chain : Fin (r + 1) → ctx.Sutured),
      chain 0 = H ∧
      chain (Fin.last r) = hbIn.seifertComplement S ∧
      (∀ i : Fin r, hbIn.ContactOneHandleRel (chain i.castSucc) (chain i.succ)) ∧
      ctx.iDim H = ctx.iDim (hbIn.seifertComplement S) ∧
      ctx.hDim H = ctx.hDim (hbIn.seifertComplement S) := by
  obtain ⟨pob⟩ := hbIn.eo08_compatible_pob H hne hconn hhb
  have hpos := hbIn.pos_boundary pob
  obtain ⟨pob', hpob'⟩ :=
    pob_reduce_to_connected_binding ctx knotIn hbIn H
      (hbIn.numBoundaryComponents pob - 1) pob (by omega)
  obtain ⟨K, S, r, chain, h0, hlast, hrel⟩ := hbIn.jz20_connected_binding_transfer pob' hpob'
  obtain ⟨hi, hh⟩ := contact_chain_inv ctx knotIn hbIn r chain hrel r le_rfl
  have hlast' : chain ⟨r, Nat.lt_succ_self r⟩ = hbIn.seifertComplement S := hlast
  rw [h0, hlast'] at hi hh
  exact ⟨K, S, r, chain, h0, hlast, hrel, hi, hh⟩

theorem thm_2_3_handlebody_base_case_proof
    (ctx : SuturedFloerContext) (knotIn : KnotS3AlexanderInput)
    (hbIn : HandlebodyBaseInput ctx knotIn)
    (H : ctx.Sutured)
    (hne : ctx.IsNonempty H) (hconn : ctx.IsConnected H) (hhb : ctx.IsHandlebody H) :
    ctx.iDim H = ctx.hDim H := by
  obtain ⟨K, S, _, _, _, _, _, hi, hh⟩ :=
    lem_2_2_handlebody_to_seifert_proof ctx knotIn hbIn H hne hconn hhb
  rw [hi, hh, hbIn.ly24_blsy26_shi_surface_decomp K S, hbIn.juh08_sfh_surface_decomp K S]
  exact lem_2_1_alex_graded_knot_proof knotIn K (hbIn.seifertGenus S : ℤ)

/-! ## Section 3: Lemma 3.1, Lemma 3.2, and Lemma 3.3 -/

private theorem connected_reduction_aux
    (ctx : SuturedFloerContext) (connIn : ConnectedReductionInput ctx) :
    ∀ (k : ℕ) (M : ctx.Sutured),
      ctx.IsNonempty M → ctx.HasH2Zero M → ctx.numComponents M = k + 1 →
      ∃ M' : ctx.Sutured,
        ctx.IsNonempty M' ∧
        ctx.IsConnected M' ∧
        ctx.HasH2Zero M' ∧
        ctx.chiRPlus M' = ctx.chiRPlus M - (k : ℤ) ∧
        ctx.chiRMinus M' = ctx.chiRMinus M - (k : ℤ) ∧
        ctx.chiRPlus M' = ctx.chiRMinus M' ∧
        ctx.iDim M' = ctx.iDim M ∧
        ctx.hDim M' = ctx.hDim M := by
  intro k
  induction k with
  | zero =>
    intro M hne hh2 hc
    have hconn : ctx.IsConnected M := (ctx.connected_iff M hne).mpr hc
    refine ⟨M, hne, hconn, hh2, by simp, by simp, ctx.balanced M hne, rfl, rfl⟩
  | succ k ih =>
    intro M hne hh2 hc
    have hc2 : 2 ≤ ctx.numComponents M := by omega
    obtain ⟨M1, hne1, hh21, hc1, hp1, hm1, hi1, hh1⟩ :=
      connIn.attach_bridge_one_handle M hne hh2 hc2
    obtain ⟨M', hne', hconn', hh2', hp', hm', hbal', hi', hh'⟩ :=
      ih M1 hne1 hh21 (by omega)
    refine ⟨M', hne', hconn', hh2', ?_, ?_, hbal', hi'.trans hi1, hh'.trans hh1⟩
    · rw [hp', hp1]; push_cast; ring
    · rw [hm', hm1]; push_cast; ring

theorem lem_3_1_connected_reduction_proof
    (ctx : SuturedFloerContext) (connIn : ConnectedReductionInput ctx)
    (M : ctx.Sutured) (hne : ctx.IsNonempty M) (hh2 : ctx.HasH2Zero M) :
    ∃ M' : ctx.Sutured,
      ctx.IsNonempty M' ∧
      ctx.IsConnected M' ∧
      ctx.HasH2Zero M' ∧
      ctx.chiRPlus M' = ctx.chiRPlus M - ((ctx.numComponents M - 1 : ℕ) : ℤ) ∧
      ctx.chiRMinus M' = ctx.chiRMinus M - ((ctx.numComponents M - 1 : ℕ) : ℤ) ∧
      ctx.chiRPlus M' = ctx.chiRMinus M' ∧
      ctx.iDim M' = ctx.iDim M ∧
      ctx.hDim M' = ctx.hDim M := by
  have hpos := ctx.pos_components M hne
  exact connected_reduction_aux ctx connIn (ctx.numComponents M - 1) M hne hh2 (by omega)

theorem lem_3_2_vertical_drilling_proof
    (ctx : SuturedFloerContext) (drill : VerticalDrillingInput ctx)
    (M : ctx.Sutured)
    (hne : ctx.IsNonempty M) (hconn : ctx.IsConnected M) (hh2 : ctx.HasH2Zero M) :
    drill.numBoundaryComps M = 1 ∧
    (∃ (m : ℕ) (T : drill.VerticalTangle M m),
      ctx.IsHandlebody (drill.partialExterior T Finset.univ)) ∧
    (∀ (m : ℕ) (T : drill.VerticalTangle M m) (I : Finset (Fin m)),
      ctx.HasH2Zero (drill.partialExterior T I) ∧
      ∀ (k : Fin m) (hk : k ∉ I), drill.arcClassQ T I k hk = 0) := by
  have hhom := core_homological_vanishing_suite_proof
  have hsubM : Subsingleton (drill.H2Int M) := (drill.h2zero_iff_subsingleton M).mp hh2
  have hb1 : drill.numBoundaryComps M = 1 := by
    obtain ⟨bdryMap, jmap, hexact⟩ := drill.boundary_les_surj_data M hne hconn
    exact hhom.1 (drill.numBoundaryComps M) (drill.H2Int M) bdryMap jmap
      (drill.pos_boundary_comps M hne hconn) hexact
  have htangle : ∃ (m : ℕ) (T : drill.VerticalTangle M m),
      ctx.IsHandlebody (drill.partialExterior T Finset.univ) := by
    obtain ⟨m, ⟨T⟩⟩ := drill.handle_decomp_vertical_tangle M hne hconn hb1
    exact ⟨m, T, drill.full_exterior_handlebody T⟩
  refine ⟨hb1, htangle, fun m T I => ?_⟩
  have h0 : Subsingleton (drill.H2Int (drill.partialExterior T ∅)) := by
    rw [drill.partialExterior_empty T]
    exact hsubM
  have hinj_step : ∀ (J : Finset (Fin m)) (k : Fin m), k ∈ J →
      ∃ ι : drill.H2Int (drill.partialExterior T J) →+
        drill.H2Int (drill.partialExterior T (J.erase k)),
        Function.Injective ι := by
    intro J k hk
    have hsub3 : Subsingleton (drill.H3Rel T J k) := drill.excision_h3_zero T J k hk
    obtain ⟨δ, ι, hexact⟩ := drill.pair_les_h2_exact T J k hk
    refine ⟨ι, fun x y hxy => ?_⟩
    have hsub0 : ι (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨z, hz⟩ := hexact (x - y) hsub0
    have hz0 : z = 0 := Subsingleton.elim z 0
    rw [hz0, map_zero] at hz
    exact sub_eq_zero.mp hz.symm
  have hsubI : Subsingleton (drill.H2Int (drill.partialExterior T I)) :=
    hhom.2.1 m (fun J => drill.H2Int (drill.partialExterior T J)) h0 hinj_step I
  have hh2I : ctx.HasH2Zero (drill.partialExterior T I) :=
    (drill.h2zero_iff_subsingleton (drill.partialExterior T I)).mpr hsubI
  have hdual :
      Subsingleton (Module.Dual ℚ (TensorProduct ℤ ℚ (drill.H2Int (drill.partialExterior T I)))) :=
    hhom.2.2.1 (drill.H2Int (drill.partialExterior T I))
  obtain ⟨eQ⟩ := drill.poincare_lefschetz_uct_q T I
  have : Subsingleton (drill.H1RelQ T I) := eQ.injective.subsingleton
  exact ⟨hh2I, fun k hk => Subsingleton.elim _ _⟩

theorem lem_3_3_shi_slope_proof
    (ctx : SuturedFloerContext) (drill : VerticalDrillingInput ctx)
    (shiIn : InstantonSlopeInput ctx drill)
    (M : ctx.Sutured) (m : ℕ)
    (hne : ctx.IsNonempty M) (hconn : ctx.IsConnected M) (hh2 : ctx.HasH2Zero M)
    (T : drill.VerticalTangle M (m + 1)) :
    (∀ n : ℕ,
      let Mn := shiIn.twistedManifold hne hconn hh2 T n
      ctx.IsNonempty Mn ∧
      ctx.IsConnected Mn ∧
      ctx.HasH2Zero Mn ∧
      ctx.chiRPlus Mn = ctx.chiRMinus Mn ∧
      ∃ T' : drill.VerticalTangle Mn m,
        ctx.underlying (drill.partialExterior T' Finset.univ) =
          ctx.underlying (drill.partialExterior T Finset.univ) ∧
        ctx.IsHandlebody (drill.partialExterior T' Finset.univ)) ∧
    (∃ n0 : ℕ,
      (∀ n : ℕ, n0 ≤ n →
        ctx.iDim (ctx.rev (shiIn.twistedManifold hne hconn hh2 T (n + 1))) =
          ctx.iDim (ctx.rev (shiIn.twistedManifold hne hconn hh2 T n)) +
          ctx.iDim (ctx.rev M)) ∧
      Tendsto
        (fun n : ℕ => (ctx.iDim (ctx.rev (shiIn.twistedManifold hne hconn hh2 T n)) : ℝ) / (n : ℝ))
        atTop (nhds (ctx.iDim (ctx.rev M) : ℝ))) := by
  have hdrill := (lem_3_2_vertical_drilling_proof ctx drill M hne hconn hh2).2.2
  refine ⟨fun n => ?_, ?_⟩
  · have hne_n := shiIn.twisted_nonempty hne hconn hh2 T n
    have hconn_n := shiIn.twisted_connected hne hconn hh2 T n
    have hh2_0 : ctx.HasH2Zero (drill.partialExterior T {0}) := (hdrill (m + 1) T {0}).1
    have hsub_0 : Subsingleton (drill.H2Int (drill.partialExterior T {0})) :=
      (drill.h2zero_iff_subsingleton _).mp hh2_0
    obtain ⟨e_h2⟩ := shiIn.twisted_underlying_h2 hne hconn hh2 T n
    have hsub_n : Subsingleton (drill.H2Int (shiIn.twistedManifold hne hconn hh2 T n)) :=
      e_h2.injective.subsingleton
    have hh2_n : ctx.HasH2Zero (shiIn.twistedManifold hne hconn hh2 T n) :=
      (drill.h2zero_iff_subsingleton _).mpr hsub_n
    obtain ⟨T', hunder⟩ := shiIn.twisted_remaining_tangle hne hconn hh2 T n
    exact ⟨hne_n, hconn_n, hh2_n, ctx.balanced _ hne_n,
      ⟨T', hunder, drill.full_exterior_handlebody T'⟩⟩
  · have harc0 : drill.arcClassQ T ∅ 0 (Finset.notMem_empty 0) = 0 :=
      (hdrill (m + 1) T ∅).2 0 (Finset.notMem_empty 0)
    obtain ⟨n0, tri, hzero⟩ := shiIn.ly24_exact_triangle hne hconn hh2 T harc0
    have hex := core_exact_triangle_and_linear_slope_proof
    have hstep : ∀ n : ℕ, n0 ≤ n →
        ctx.iDim (ctx.rev (shiIn.twistedManifold hne hconn hh2 T (n + 1))) =
          ctx.iDim (ctx.rev (shiIn.twistedManifold hne hconn hh2 T n)) +
          ctx.iDim (ctx.rev M) := by
      intro n hn
      exact hex.1 _ _ _ (tri n) (hzero n hn)
    exact ⟨n0, hstep, (hex.2 _ (ctx.iDim (ctx.rev M)) n0 hstep).2⟩

/-! ## Section 4 & Section 5: Theorem 4.1, Theorem 5.1, Corollaries 5.2--5.3
    (deriving all old/new direct-sum homology decompositions and regroupings directly from
    one Spin^c-homogeneous total matrix complex at each end) -/

private theorem fiber_card_sum {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) :
    ∑ b : β, Fintype.card {a : α // f a = b} = Fintype.card α := by
  classical
  have h1 : ∀ b : β, Fintype.card {a : α // f a = b} = (Finset.univ.filter fun a => f a = b).card :=
    fun b => by rw [Fintype.card_subtype]
  simp_rw [h1]
  rw [← Finset.card_biUnion]
  · congr 1
    ext a
    simp
  · intro b1 _ b2 _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
    exact hne (ha1.symm.trans ha2)

private theorem finrank_homology_finite (C : FinDimComplex) :
    FiniteDimensional ℂ C.Homology := by
  change FiniteDimensional ℂ (C.cycles ⧸ C.boundaries)
  infer_instance

private theorem restrictComplex_chainMap_of_iff
    {G : Type} [Fintype G] [DecidableEq G]
    (D : Matrix G G ℂ) (hD : D * D = 0)
    (P Q : G → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ g1 g2, D g1 g2 ≠ 0 → (P g1 ↔ P g2))
    (hQ : ∀ g1 g2, D g1 g2 ≠ 0 → (Q g1 ↔ Q g2))
    (hiff : ∀ g, P g ↔ Q g) :
    ∃ f : ChainMap (restrictComplex D hD P hP) (restrictComplex D hD Q hQ),
      Function.Bijective f.toLinearMap := by
  let e : {g : G // P g} ≃ {g : G // Q g} := Equiv.subtypeEquivRight hiff
  let φ : ({g : G // P g} → ℂ) ≃ₗ[ℂ] ({g : G // Q g} → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ e.symm
  refine ⟨{ toLinearMap := φ.toLinearMap, comm := LinearMap.ext fun v => funext fun j => ?_ },
    φ.bijective⟩
  change ((restrictMatrix D Q).mulVec (fun y => v (e.symm y))) j =
    ((restrictMatrix D P).mulVec v) (e.symm j)
  simp only [Matrix.mulVec, dotProduct, restrictMatrix]
  exact (Fintype.sum_equiv e (fun x => D j.1 x.1 * v x)
    (fun y => D j.1 y.1 * v (e.symm y)) (fun x => by simp [e])).symm

theorem thm_4_1_sfh_slope_of
    (hclean_core :
      ∀ (OldGen OldClass F : Type) [Fintype OldGen] [DecidableEq OldGen]
          [Fintype OldClass] [DecidableEq OldClass] [AddCommGroup F]
          (W : WindingGroupData OldGen F)
          (oldClass : OldGen → OldClass)
          (hsame : ∀ x y : OldGen, oldClass x = oldClass y ↔ ∃ t : ℤ, W.diff x y = t • W.μ),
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
            n * Fintype.card OldGen + Fintype.card OutsideGen)
    (harea_bij : ∀ (S : Type) [Fintype S] [DecidableEq S] (A : AreaFilteredMatrix S),
      Function.Bijective (complexLinearOfIntMatrixOn A.M))
    (hch_iso : ∀ (C D : FinDimComplex) (f : ChainMap C D),
      Function.Bijective f.toLinearMap → C.homologyDim = D.homologyDim)
    (hdirect_sum :
      ∀ (G Block : Type) [Fintype G] [DecidableEq G] [Fintype Block] [DecidableEq Block]
          (D : Matrix G G ℂ) (hD : D * D = 0)
          (part : G → Block) (hpart : ∀ g1 g2 : G, D g1 g2 ≠ 0 → part g1 = part g2),
        Nonempty ((matrixComplex D hD).Homology ≃ₗ[ℂ]
          ∀ b : Block,
            (restrictComplex D hD (fun g => part g = b) (part_homog_iff D part hpart b)).Homology))
    (hlim_O1 : ∀ (f : ℕ → ℕ) (d K : ℕ),
      (∀ n : ℕ, 2 ≤ n → Int.natAbs ((f n : ℤ) - (n : ℤ) * (d : ℤ)) ≤ K) →
      Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ)) atTop (nhds (d : ℝ)))
    (ctx : SuturedFloerContext) (M : ctx.Sutured) (family : ℕ → ctx.Sutured)
    (data : SignedSFHSlopeData ctx M family) :
    (∃ K : ℕ, ∀ n : ℕ, 2 ≤ n →
      Int.natAbs ((ctx.hDim (family n) : ℤ) - (n : ℤ) * (ctx.hDim M : ℤ)) ≤ K) ∧
    Tendsto (fun n : ℕ => (ctx.hDim (family n) : ℝ) / (n : ℝ))
      atTop (nhds (ctx.hDim M : ℝ)) := by
  let shift := canonShift data.W data.oldClass data.same_class_iff
  let K_out : ℕ := Fintype.card data.OutsidePool
  obtain ⟨C, hC⟩ :=
    hclean_core data.OldGen data.OldClass data.F data.W data.oldClass data.same_class_iff
  let oldBlock : data.OldClass → FinDimComplex :=
    fun s => oldBlockComplex data.oldClass data.oldDiff data.oldDiff_sq data.oldDiff_homog s
  have : ∀ s : data.OldClass, FiniteDimensional ℂ (oldBlock s).Homology :=
    fun s => finrank_homology_finite (oldBlock s)
  have : ∀ s : data.OldClass,
      FiniteDimensional ℂ
        (restrictComplex data.oldDiff data.oldDiff_sq (fun g => data.oldClass g = s)
          (part_homog_iff data.oldDiff data.oldClass data.oldDiff_homog s)).Homology :=
    fun s => finrank_homology_finite _
  have hold_sum : ctx.hDim M = ∑ s : data.OldClass, (oldBlock s).homologyDim := by
    rw [← data.dual_hDim]
    obtain ⟨e_sfh⟩ := data.old_sfh_equiv
    obtain ⟨e_ds⟩ :=
      hdirect_sum data.OldGen data.OldClass data.oldDiff data.oldDiff_sq data.oldClass
        data.oldDiff_homog
    change Module.finrank ℂ (ctx.SFH data.dualManifold) = _
    rw [(e_sfh.trans e_ds).finrank_eq, Module.finrank_pi_fintype]
    rfl
  let margin : ℕ := 2 * max C data.endBuf + K_out
  let L_unused : ℕ := margin * Fintype.card data.OldGen + K_out
  let L_lost : ℕ := ∑ s : data.OldClass, margin * (oldBlock s).homologyDim
  let K : ℕ := max L_unused L_lost
  have hbound : ∀ n : ℕ, 2 ≤ n →
      Int.natAbs ((ctx.hDim (family n) : ℤ) - (n : ℤ) * (ctx.hDim M : ℤ)) ≤ K := by
    intro n hn
    classical
    have hout_le : Fintype.card (data.OutsideGen n) ≤ K_out :=
      Fintype.card_le_of_injective (data.outsideEmbed n) (data.outsideEmbed_inj n)
    obtain ⟨hclean_s, hpart⟩ :=
      hC (data.NewSpinC n) (data.OutsideGen n) data.endBuf n K_out
        (data.liftSpinC n) (data.outsideSpinC n)
        (fun hn' a b ha hb => data.liftSpinC_eq_iff n a b hn' ha hb)
        hout_le hn
    let CleanFin : data.OldClass → Finset ℕ :=
      fun s => cleanCopyFinset data.W data.oldClass shift
        (data.liftSpinC n) (data.outsideSpinC n) data.endBuf s n
    let Block := (Σ s : data.OldClass, {k : ℕ // k ∈ CleanFin s}) ⊕ Unit
    let regroup : (data.OldGen × Fin n) ⊕ data.OutsideGen n → Block := fun g =>
      match g with
      | Sum.inl (x, i) =>
        if h : ∃ k ∈ CleanFin (data.oldClass x), (i.1 : ℤ) = (k : ℤ) - data.W.ε * shift x then
          Sum.inl ⟨data.oldClass x, ⟨Classical.choose h, (Classical.choose_spec h).1⟩⟩
        else
          Sum.inr ()
      | Sum.inr _ => Sum.inr ()
    have hregroup_copy :
        ∀ (s : data.OldClass) (k : ℕ) (hk : k ∈ CleanFin s)
          (g : (data.OldGen × Fin n) ⊕ data.OutsideGen n),
          regroup g = Sum.inl ⟨s, ⟨k, hk⟩⟩ ↔ inCleanCopy data.W data.oldClass shift s n k g := by
      intro s k hk g
      cases g with
      | inr o =>
        simp [regroup, inCleanCopy]
      | inl xi =>
        rcases xi with ⟨x, i⟩
        dsimp only [regroup, inCleanCopy]
        split_ifs with h
        · constructor
          · intro heq
            have hsig : (⟨data.oldClass x, ⟨Classical.choose h, (Classical.choose_spec h).1⟩⟩ :
                Σ s : data.OldClass, {k : ℕ // k ∈ CleanFin s}) = ⟨s, ⟨k, hk⟩⟩ :=
              Sum.inl.inj heq
            have hs : data.oldClass x = s := congrArg Sigma.fst hsig
            subst hs
            have hk_eq : Classical.choose h = k := by
              have hval := eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
              exact congrArg Subtype.val hval
            exact ⟨rfl, hk_eq ▸ (Classical.choose_spec h).2⟩
          · rintro ⟨hs, hi⟩
            subst hs
            have hk_eq : Classical.choose h = k := by
              have h2 := (Classical.choose_spec h).2
              omega
            congr 1
            refine Sigma.ext rfl (heq_of_eq (Subtype.ext hk_eq))
        · constructor
          · intro heq; exact absurd heq (by simp)
          · rintro ⟨hs, hi⟩
            subst hs
            exact False.elim (h ⟨k, hk, hi⟩)
    have hregroup_unused :
        ∀ g : (data.OldGen × Fin n) ⊕ data.OutsideGen n,
          regroup g = Sum.inr () ↔
            match g with
            | Sum.inl (x, i) =>
                ¬ ∃ k ∈ CleanFin (data.oldClass x), (i.1 : ℤ) = (k : ℤ) - data.W.ε * shift x
            | Sum.inr _ => True := by
      intro g
      cases g with
      | inr o => simp [regroup]
      | inl xi =>
        rcases xi with ⟨x, i⟩
        dsimp only [regroup]
        split_ifs with h <;> simp [h]
    have hregroup_homog :
        ∀ g1 g2 : (data.OldGen × Fin n) ⊕ data.OutsideGen n,
          data.newDiff n g1 g2 ≠ 0 → regroup g1 = regroup g2 := by
      intro g1 g2 hne
      cases h1 : regroup g1 with
      | inl sk =>
        rcases sk with ⟨s, ⟨k, hk⟩⟩
        have hin1 : inCleanCopy data.W data.oldClass shift s n k g1 :=
          (hregroup_copy s k hk g1).mp h1
        have hin2 : inCleanCopy data.W data.oldClass shift s n k g2 :=
          (inCleanCopy_homog data.W data.oldClass shift (data.liftSpinC n) (data.outsideSpinC n)
            data.endBuf n s k hn (fun a b ha hb => data.liftSpinC_eq_iff n a b hn ha hb) hk
            (data.newDiff n) (data.newDiff_homog n) g1 g2 hne).mp hin1
        exact ((hregroup_copy s k hk g2).mpr hin2).symm
      | inr u =>
        cases u
        cases h2 : regroup g2 with
        | inr u2 => cases u2; rfl
        | inl sk =>
          rcases sk with ⟨s, ⟨k, hk⟩⟩
          have hin2 : inCleanCopy data.W data.oldClass shift s n k g2 :=
            (hregroup_copy s k hk g2).mp h2
          have hin1 : inCleanCopy data.W data.oldClass shift s n k g1 :=
            (inCleanCopy_homog data.W data.oldClass shift (data.liftSpinC n) (data.outsideSpinC n)
              data.endBuf n s k hn (fun a b ha hb => data.liftSpinC_eq_iff n a b hn ha hb) hk
              (data.newDiff n) (data.newDiff_homog n) g1 g2 hne).mpr hin2
          have h1' : regroup g1 = Sum.inl ⟨s, ⟨k, hk⟩⟩ := (hregroup_copy s k hk g1).mpr hin1
          rw [h1] at h1'
          exact absurd h1' (by simp)
    have hcopy_eq :
        ∀ (s : data.OldClass) (k : ℕ) (hk : k ∈ CleanFin s),
          (newCopyBlockComplex data.W data.oldClass shift (data.liftSpinC n) (data.outsideSpinC n)
            data.endBuf n hn (fun a b ha hb => data.liftSpinC_eq_iff n a b hn ha hb)
            (data.newDiff n) (data.newDiff_sq n) (data.newDiff_homog n) s k hk).homologyDim =
            (oldBlock s).homologyDim := by
      intro s k hk
      let cBasis := copyBasisEquiv data.W data.oldClass shift (data.liftSpinC n)
        (data.outsideSpinC n) data.endBuf n s k hk
      cases hdir : data.directedAreaMap s n k hn hk with
      | oldToNew C_aux θ k_ann τ σ v hbdry P μ hleib A hmat =>
        have hdθ : C_aux.d θ = 0 := by
          rw [hbdry]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [← add_zsmul]
          have h0 : (τ j : ℤ) * (σ j : ℤ) + (τ j : ℤ) * (-(σ j : ℤ)) = 0 := by ring
          rw [h0, zero_zsmul]
        let f : ChainMap (oldBlock s)
            (newCopyBlockComplex data.W data.oldClass shift (data.liftSpinC n) (data.outsideSpinC n)
              data.endBuf n hn (fun a b ha hb => data.liftSpinC_eq_iff n a b hn ha hb)
              (data.newDiff n) (data.newDiff_sq n) (data.newDiff_homog n) s k hk) :=
          { toLinearMap := LinearMap.flip μ θ
            comm := LinearMap.ext fun x => by
              simp only [LinearMap.comp_apply, LinearMap.flip_apply]
              rw [hleib x θ, hdθ, map_zero, add_zero] }
        have hbij_comp : Function.Bijective (cBasis.toLinearMap.comp f.toLinearMap) := by
          have h1 : Function.Bijective
              ((complexLinearOfIntMatrixOn A.M).comp
                (LinearEquiv.refl ℂ (oldBlockComplex data.oldClass data.oldDiff data.oldDiff_sq
                  data.oldDiff_homog s).V).toLinearMap) :=
            (harea_bij _ A).comp (LinearEquiv.refl ℂ _).bijective
          rw [← hmat] at h1
          exact h1
        have hbij_f : Function.Bijective f.toLinearMap := by
          have hcomp : ⇑cBasis.symm ∘ ⇑(cBasis.toLinearMap.comp f.toLinearMap) = ⇑f.toLinearMap := by
            funext x
            change cBasis.symm (cBasis (f.toLinearMap x)) = f.toLinearMap x
            exact cBasis.symm_apply_apply _
          rw [← hcomp]
          exact cBasis.symm.bijective.comp hbij_comp
        exact (hch_iso _ _ f hbij_f).symm
      | newToOld C_aux θ k_ann τ σ v hbdry P μ hleib A hmat =>
        have hdθ : C_aux.d θ = 0 := by
          rw [hbdry]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [← add_zsmul]
          have h0 : (τ j : ℤ) * (σ j : ℤ) + (τ j : ℤ) * (-(σ j : ℤ)) = 0 := by ring
          rw [h0, zero_zsmul]
        let f : ChainMap
            (newCopyBlockComplex data.W data.oldClass shift (data.liftSpinC n) (data.outsideSpinC n)
              data.endBuf n hn (fun a b ha hb => data.liftSpinC_eq_iff n a b hn ha hb)
              (data.newDiff n) (data.newDiff_sq n) (data.newDiff_homog n) s k hk)
            (oldBlock s) :=
          { toLinearMap := LinearMap.flip μ θ
            comm := LinearMap.ext fun x => by
              simp only [LinearMap.comp_apply, LinearMap.flip_apply]
              rw [hleib x θ, hdθ, map_zero, add_zero] }
        have hbij_f : Function.Bijective f.toLinearMap := by
          have h2 : Function.Bijective
              ((LinearEquiv.refl ℂ (oldBlockComplex data.oldClass data.oldDiff data.oldDiff_sq
                data.oldDiff_homog s).V).toLinearMap.comp (LinearMap.flip μ θ)) := by
            rw [show (LinearEquiv.refl ℂ (oldBlockComplex data.oldClass data.oldDiff data.oldDiff_sq
              data.oldDiff_homog s).V).toLinearMap.comp (LinearMap.flip μ θ) =
              (complexLinearOfIntMatrixOn A.M).comp
                (copyBasisEquiv data.W data.oldClass (canonShift data.W data.oldClass data.same_class_iff)
                  (data.liftSpinC n) (data.outsideSpinC n) data.endBuf n s k hk).toLinearMap from hmat]
            exact (harea_bij _ A).comp
              (copyBasisEquiv data.W data.oldClass (canonShift data.W data.oldClass data.same_class_iff)
                (data.liftSpinC n) (data.outsideSpinC n) data.endBuf n s k hk).bijective
          simpa [f] using h2
        exact hch_iso _ _ f hbij_f
    let blockComplex : Block → FinDimComplex := fun b =>
      restrictComplex (data.newDiff n) (data.newDiff_sq n) (fun g => regroup g = b)
        (part_homog_iff (data.newDiff n) regroup hregroup_homog b)
    have : ∀ b : Block, FiniteDimensional ℂ (blockComplex b).Homology :=
      fun b => finrank_homology_finite (blockComplex b)
    obtain ⟨e_new_sfh⟩ := data.new_sfh_equiv n hn
    obtain ⟨e_new_ds⟩ :=
      hdirect_sum ((data.OldGen × Fin n) ⊕ data.OutsideGen n) Block
        (data.newDiff n) (data.newDiff_sq n) regroup hregroup_homog
    have hnew_sum : ctx.hDim (family n) = ∑ b : Block, (blockComplex b).homologyDim := by
      change Module.finrank ℂ (ctx.SFH (family n)) = _
      rw [(e_new_sfh.trans e_new_ds).finrank_eq, Module.finrank_pi_fintype]
      rfl
    have hblock_copy_eq :
        ∀ (s : data.OldClass) (k : {k : ℕ // k ∈ CleanFin s}),
          (blockComplex (Sum.inl ⟨s, k⟩)).homologyDim = (oldBlock s).homologyDim := by
      intro s k
      obtain ⟨f_id, hf_bij⟩ :=
        restrictComplex_chainMap_of_iff (data.newDiff n) (data.newDiff_sq n)
          (fun g => regroup g = Sum.inl ⟨s, k⟩)
          (inCleanCopy data.W data.oldClass shift s n k.1)
          (part_homog_iff (data.newDiff n) regroup hregroup_homog (Sum.inl ⟨s, k⟩))
          (inCleanCopy_homog data.W data.oldClass shift (data.liftSpinC n) (data.outsideSpinC n)
            data.endBuf n s k.1 hn (fun a b ha hb => data.liftSpinC_eq_iff n a b hn ha hb) k.2
            (data.newDiff n) (data.newDiff_homog n))
          (hregroup_copy s k.1 k.2)
      exact (hch_iso _ _ f_id hf_bij).trans (hcopy_eq s k.1 k.2)
    have hnew :
        ctx.hDim (family n) =
          (∑ s : data.OldClass, (CleanFin s).card * (oldBlock s).homologyDim) +
            (blockComplex (Sum.inr ())).homologyDim := by
      rw [hnew_sum, Fintype.sum_sum_type, Fintype.sum_sigma]
      simp only [Fintype.sum_unique]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      calc
        ∑ k : {k : ℕ // k ∈ CleanFin s}, (blockComplex (Sum.inl ⟨s, k⟩)).homologyDim
            = ∑ _k : {k : ℕ // k ∈ CleanFin s}, (oldBlock s).homologyDim :=
              Finset.sum_congr rfl fun k _ => hblock_copy_eq s k
        _ = (CleanFin s).card * (oldBlock s).homologyDim := by
              simp [Finset.sum_const, smul_eq_mul]
    have hunused_dim :
        (blockComplex (Sum.inr ())).chainDim =
          Nat.card (UnusedGen data.W data.oldClass shift
            (data.liftSpinC n) (data.outsideSpinC n) data.endBuf n) := by
      let e_un :
          {g : (data.OldGen × Fin n) ⊕ data.OutsideGen n // regroup g = Sum.inr ()} ≃
            UnusedGen data.W data.oldClass shift (data.liftSpinC n) (data.outsideSpinC n)
              data.endBuf n :=
        { toFun := fun ⟨g, hg⟩ =>
            ⟨g, by
              have h := (hregroup_unused g).mp hg
              cases g with
              | inl xi => exact h
              | inr o => trivial⟩
          invFun := fun ⟨g, hg⟩ =>
            ⟨g, (hregroup_unused g).mpr (by
              cases g with
              | inl xi => exact hg
              | inr o => trivial)⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      change Module.finrank ℂ
        ({g : (data.OldGen × Fin n) ⊕ data.OutsideGen n // regroup g = Sum.inr ()} → ℂ) = _
      rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_congr e_un]
    have hfib_sum :
        ∑ s : data.OldClass,
          n * Fintype.card {x : data.OldGen // data.oldClass x = s} =
          n * Fintype.card data.OldGen := by
      rw [← Finset.mul_sum, fiber_card_sum]
    have hfib_lower :
        n * Fintype.card data.OldGen ≤
          (∑ s : data.OldClass,
            (CleanFin s).card * Fintype.card {x : data.OldGen // data.oldClass x = s}) +
            margin * Fintype.card data.OldGen := by
      rw [← hfib_sum, ← fiber_card_sum data.oldClass, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (hclean_s s).2
    have hunused_bound : (blockComplex (Sum.inr ())).homologyDim ≤ L_unused := by
      have h1 := finDimComplex_homologyDim_le_chainDim (blockComplex (Sum.inr ()))
      rw [hunused_dim] at h1
      dsimp only [L_unused, CleanFin, shift] at h1 hfib_lower hpart ⊢
      omega
    have hold : n * ctx.hDim M = ∑ s : data.OldClass, n * (oldBlock s).homologyDim := by
      rw [hold_sum, Finset.mul_sum]
    have hsum_le :
        ∑ s : data.OldClass, (CleanFin s).card * (oldBlock s).homologyDim ≤
          ∑ s : data.OldClass, n * (oldBlock s).homologyDim :=
      Finset.sum_le_sum fun s _ => Nat.mul_le_mul_right _ (hclean_s s).1
    have hsum_ge :
        ∑ s : data.OldClass, n * (oldBlock s).homologyDim ≤
          (∑ s : data.OldClass, (CleanFin s).card * (oldBlock s).homologyDim) + L_lost := by
      dsimp only [L_lost]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (hclean_s s).2
    have hup : ctx.hDim (family n) ≤ n * ctx.hDim M + K := by
      have hKU : L_unused ≤ K := le_max_left _ _
      omega
    have hlo : n * ctx.hDim M ≤ ctx.hDim (family n) + K := by
      have hKL : L_lost ≤ K := le_max_right _ _
      omega
    omega
  exact ⟨⟨K, hbound⟩, hlim_O1 (fun n => ctx.hDim (family n)) (ctx.hDim M) K hbound⟩

private theorem thm_5_1_connected_ind
    (hclean_core :
      ∀ (OldGen OldClass F : Type) [Fintype OldGen] [DecidableEq OldGen]
          [Fintype OldClass] [DecidableEq OldClass] [AddCommGroup F]
          (W : WindingGroupData OldGen F)
          (oldClass : OldGen → OldClass)
          (hsame : ∀ x y : OldGen, oldClass x = oldClass y ↔ ∃ t : ℤ, W.diff x y = t • W.μ),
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
            n * Fintype.card OldGen + Fintype.card OutsideGen)
    (harea_bij : ∀ (S : Type) [Fintype S] [DecidableEq S] (A : AreaFilteredMatrix S),
      Function.Bijective (complexLinearOfIntMatrixOn A.M))
    (hch_iso : ∀ (C D : FinDimComplex) (f : ChainMap C D),
      Function.Bijective f.toLinearMap → C.homologyDim = D.homologyDim)
    (hdirect_sum :
      ∀ (G Block : Type) [Fintype G] [DecidableEq G] [Fintype Block] [DecidableEq Block]
          (D : Matrix G G ℂ) (hD : D * D = 0)
          (part : G → Block) (hpart : ∀ g1 g2 : G, D g1 g2 ≠ 0 → part g1 = part g2),
        Nonempty ((matrixComplex D hD).Homology ≃ₗ[ℂ]
          ∀ b : Block,
            (restrictComplex D hD (fun g => part g = b) (part_homog_iff D part hpart b)).Homology))
    (hlim_O1 : ∀ (f : ℕ → ℕ) (d K : ℕ),
      (∀ n : ℕ, 2 ≤ n → Int.natAbs ((f n : ℤ) - (n : ℤ) * (d : ℤ)) ≤ K) →
      Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ)) atTop (nhds (d : ℝ)))
    (ctx : SuturedFloerContext)
    (knotIn : KnotS3AlexanderInput)
    (hbIn : HandlebodyBaseInput ctx knotIn)
    (drill : VerticalDrillingInput ctx)
    (shiIn : InstantonSlopeInput ctx drill)
    (sfhIn : SignedSFHSlopeInput ctx drill shiIn) :
    ∀ (m : ℕ) (M : ctx.Sutured),
      ctx.IsNonempty M → ctx.IsConnected M → ctx.HasH2Zero M →
      Nonempty (drill.VerticalTangle M m) →
      ctx.iDim M = ctx.hDim M := by
  intro m
  induction m with
  | zero =>
    intro M hne hconn _ ⟨T⟩
    have hhb : ctx.IsHandlebody M := by
      have hfull := drill.full_exterior_handlebody T
      have huniv : (Finset.univ : Finset (Fin 0)) = ∅ := by ext x; exact Fin.elim0 x
      rw [huniv, drill.partialExterior_empty T] at hfull
      exact hfull
    exact thm_2_3_handlebody_base_case_proof ctx knotIn hbIn M hne hconn hhb
  | succ m ih =>
    intro M hne hconn hh2 ⟨T⟩
    let M' := ctx.rev M
    have hne' : ctx.IsNonempty M' := ctx.rev_nonempty M hne
    have hconn' : ctx.IsConnected M' := ctx.rev_connected M hconn
    have hh2' : ctx.HasH2Zero M' := ctx.rev_h2zero M hh2
    let T' : drill.VerticalTangle M' (m + 1) := drill.tangle_rev T
    let family : ℕ → ctx.Sutured :=
      fun n => ctx.rev (shiIn.twistedManifold hne' hconn' hh2' T' n)
    have hshi := lem_3_3_shi_slope_proof ctx drill shiIn M' m hne' hconn' hh2' T'
    have hind_eq : ∀ n : ℕ, ctx.iDim (family n) = ctx.hDim (family n) := by
      intro n
      obtain ⟨hne_n, hconn_n, hh2_n, _, T_rem, _, _⟩ := hshi.1 n
      exact ih (family n)
        (ctx.rev_nonempty _ hne_n)
        (ctx.rev_connected _ hconn_n)
        (ctx.rev_h2zero _ hh2_n)
        ⟨drill.tangle_rev T_rem⟩
    have hlim_shi :
        Tendsto (fun n : ℕ => (ctx.iDim (family n) : ℝ) / (n : ℝ))
          atTop (nhds (ctx.iDim M : ℝ)) := by
      obtain ⟨_, _, hlim⟩ := hshi.2
      have hrevM : ctx.rev M' = M := ctx.rev_involutive M
      rw [hrevM] at hlim
      exact hlim
    have hlim_sfh :
        Tendsto (fun n : ℕ => (ctx.hDim (family n) : ℝ) / (n : ℝ))
          atTop (nhds (ctx.hDim M : ℝ)) :=
      (thm_4_1_sfh_slope_of hclean_core harea_bij hch_iso hdirect_sum hlim_O1 ctx M family
        (sfhIn.sfh_slope_data hne hconn hh2 T')).2
    have hlim_sfh' :
        Tendsto (fun n : ℕ => (ctx.iDim (family n) : ℝ) / (n : ℝ))
          atTop (nhds (ctx.hDim M : ℝ)) := by
      refine hlim_sfh.congr fun n => ?_
      rw [hind_eq n]
    have hreal : (ctx.iDim M : ℝ) = (ctx.hDim M : ℝ) :=
      tendsto_nhds_unique hlim_shi hlim_sfh'
    exact Nat.cast_injective hreal

theorem thm_5_1_main_sutured_comparison_of
    (hclean_core :
      ∀ (OldGen OldClass F : Type) [Fintype OldGen] [DecidableEq OldGen]
          [Fintype OldClass] [DecidableEq OldClass] [AddCommGroup F]
          (W : WindingGroupData OldGen F)
          (oldClass : OldGen → OldClass)
          (hsame : ∀ x y : OldGen, oldClass x = oldClass y ↔ ∃ t : ℤ, W.diff x y = t • W.μ),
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
            n * Fintype.card OldGen + Fintype.card OutsideGen)
    (harea_bij : ∀ (S : Type) [Fintype S] [DecidableEq S] (A : AreaFilteredMatrix S),
      Function.Bijective (complexLinearOfIntMatrixOn A.M))
    (hch_iso : ∀ (C D : FinDimComplex) (f : ChainMap C D),
      Function.Bijective f.toLinearMap → C.homologyDim = D.homologyDim)
    (hdirect_sum :
      ∀ (G Block : Type) [Fintype G] [DecidableEq G] [Fintype Block] [DecidableEq Block]
          (D : Matrix G G ℂ) (hD : D * D = 0)
          (part : G → Block) (hpart : ∀ g1 g2 : G, D g1 g2 ≠ 0 → part g1 = part g2),
        Nonempty ((matrixComplex D hD).Homology ≃ₗ[ℂ]
          ∀ b : Block,
            (restrictComplex D hD (fun g => part g = b) (part_homog_iff D part hpart b)).Homology))
    (hlim_O1 : ∀ (f : ℕ → ℕ) (d K : ℕ),
      (∀ n : ℕ, 2 ≤ n → Int.natAbs ((f n : ℤ) - (n : ℤ) * (d : ℤ)) ≤ K) →
      Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ)) atTop (nhds (d : ℝ)))
    (ctx : SuturedFloerContext)
    (knotIn : KnotS3AlexanderInput)
    (hbIn : HandlebodyBaseInput ctx knotIn)
    (connIn : ConnectedReductionInput ctx)
    (drill : VerticalDrillingInput ctx)
    (shiIn : InstantonSlopeInput ctx drill)
    (sfhIn : SignedSFHSlopeInput ctx drill shiIn)
    (jiaIn : JiaSpectralSequenceInput ctx)
    (M : ctx.Sutured) (hne : ctx.IsNonempty M) (hh2 : ctx.HasH2Zero M) :
    ctx.iDim M = ctx.hDim M ∧
    Nonempty (ctx.SHI M ≃ₗ[ℂ] ctx.SFH M) ∧
    (∀ ss : FiniteSpectralSequence,
      Nonempty ((ss.page 0).V ≃ₗ[ℂ] ctx.SFH M) →
      Nonempty (ss.eInf ≃ₗ[ℂ] ctx.SHI M) →
      ss.CollapsesAtE2) ∧
    ∃ ss : FiniteSpectralSequence,
      Nonempty ((ss.page 0).V ≃ₗ[ℂ] ctx.SFH M) ∧
      Nonempty (ss.eInf ≃ₗ[ℂ] ctx.SHI M) ∧
      ss.CollapsesAtE2 := by
  obtain ⟨M', hne', hconn', hh2', _, _, _, hi', hh'⟩ :=
    lem_3_1_connected_reduction_proof ctx connIn M hne hh2
  obtain ⟨m, T, _⟩ := (lem_3_2_vertical_drilling_proof ctx drill M' hne' hconn' hh2').2.1
  have hdim' : ctx.iDim M' = ctx.hDim M' :=
    thm_5_1_connected_ind hclean_core harea_bij hch_iso hdirect_sum hlim_O1
      ctx knotIn hbIn drill shiIn sfhIn m M' hne' hconn' hh2' ⟨T⟩
  have hdim : ctx.iDim M = ctx.hDim M := by
    rw [← hi', ← hh']
    exact hdim'
  have hiso : Nonempty (ctx.SHI M ≃ₗ[ℂ] ctx.SFH M) :=
    ⟨LinearEquiv.ofFinrankEq (ctx.SHI M) (ctx.SFH M) hdim⟩
  have hcollapse : ∀ ss : FiniteSpectralSequence,
      Nonempty ((ss.page 0).V ≃ₗ[ℂ] ctx.SFH M) →
      Nonempty (ss.eInf ≃ₗ[ℂ] ctx.SHI M) →
      ss.CollapsesAtE2 := by
    intro ss ⟨e0⟩ ⟨einf⟩
    have heq : Module.finrank ℂ (ss.page 0).V = Module.finrank ℂ ss.eInf := by
      rw [e0.finrank_eq, einf.finrank_eq]
      exact hdim.symm
    exact (finiteSpectralSequence_eInf_le_and_collapse ss).2 heq
  obtain ⟨ss, hs0, hsinf⟩ := jiaIn.jia26_cor_1_2 M hne hh2
  exact ⟨hdim, hiso, hcollapse, ⟨ss, hs0, hsinf, hcollapse ss hs0 hsinf⟩⟩

theorem cor_5_2_qhs3_comparison_of
    (hclean_core :
      ∀ (OldGen OldClass F : Type) [Fintype OldGen] [DecidableEq OldGen]
          [Fintype OldClass] [DecidableEq OldClass] [AddCommGroup F]
          (W : WindingGroupData OldGen F)
          (oldClass : OldGen → OldClass)
          (hsame : ∀ x y : OldGen, oldClass x = oldClass y ↔ ∃ t : ℤ, W.diff x y = t • W.μ),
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
            n * Fintype.card OldGen + Fintype.card OutsideGen)
    (harea_bij : ∀ (S : Type) [Fintype S] [DecidableEq S] (A : AreaFilteredMatrix S),
      Function.Bijective (complexLinearOfIntMatrixOn A.M))
    (hch_iso : ∀ (C D : FinDimComplex) (f : ChainMap C D),
      Function.Bijective f.toLinearMap → C.homologyDim = D.homologyDim)
    (hdirect_sum :
      ∀ (G Block : Type) [Fintype G] [DecidableEq G] [Fintype Block] [DecidableEq Block]
          (D : Matrix G G ℂ) (hD : D * D = 0)
          (part : G → Block) (hpart : ∀ g1 g2 : G, D g1 g2 ≠ 0 → part g1 = part g2),
        Nonempty ((matrixComplex D hD).Homology ≃ₗ[ℂ]
          ∀ b : Block,
            (restrictComplex D hD (fun g => part g = b) (part_homog_iff D part hpart b)).Homology))
    (hlim_O1 : ∀ (f : ℕ → ℕ) (d K : ℕ),
      (∀ n : ℕ, 2 ≤ n → Int.natAbs ((f n : ℤ) - (n : ℤ) * (d : ℤ)) ≤ K) →
      Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ)) atTop (nhds (d : ℝ)))
    (ctx : SuturedFloerContext)
    (knotIn : KnotS3AlexanderInput)
    (hbIn : HandlebodyBaseInput ctx knotIn)
    (connIn : ConnectedReductionInput ctx)
    (drill : VerticalDrillingInput ctx)
    (shiIn : InstantonSlopeInput ctx drill)
    (sfhIn : SignedSFHSlopeInput ctx drill shiIn)
    (jiaIn : JiaSpectralSequenceInput ctx)
    (qhs : QHS3AndKnotInput ctx drill)
    (Y : qhs.QHS3) :
    Nonempty (qhs.Isharp Y ≃ₗ[ℂ] qhs.HFhat Y) ∧
    Module.finrank ℂ (qhs.Isharp Y) = Module.finrank ℂ (qhs.HFhat Y) ∧
    (Module.finrank ℂ (qhs.Isharp Y) = Nat.card (qhs.H1Y Y) ↔
      Module.finrank ℂ (qhs.HFhat Y) = Nat.card (qhs.H1Y Y)) := by
  have : Subsingleton (qhs.H1Y Y →+ ℤ) :=
    core_homological_vanishing_suite_proof.2.2.2.1 (qhs.H1Y Y)
  obtain ⟨eh2⟩ := qhs.Y1_h2_iso Y
  have hsub : Subsingleton (drill.H2Int (qhs.Y1 Y)) := eh2.injective.subsingleton
  have hh2 : ctx.HasH2Zero (qhs.Y1 Y) := (drill.h2zero_iff_subsingleton _).mpr hsub
  obtain ⟨_, ⟨e_sut⟩, _, _⟩ :=
    thm_5_1_main_sutured_comparison_of hclean_core harea_bij hch_iso hdirect_sum hlim_O1
      ctx knotIn hbIn connIn drill shiIn sfhIn jiaIn (qhs.Y1 Y) (qhs.Y1_nonempty Y) hh2
  obtain ⟨e_i⟩ := qhs.isharp_iso_shi Y
  obtain ⟨e_h⟩ := qhs.hfhat_iso_sfh Y
  let e_total : qhs.Isharp Y ≃ₗ[ℂ] qhs.HFhat Y := e_i.trans (e_sut.trans e_h.symm)
  have hrank : Module.finrank ℂ (qhs.Isharp Y) = Module.finrank ℂ (qhs.HFhat Y) :=
    e_total.finrank_eq
  exact ⟨⟨e_total⟩, hrank, by rw [hrank]⟩

theorem cor_5_3_knots_qhs3_comparison_of
    (hclean_core :
      ∀ (OldGen OldClass F : Type) [Fintype OldGen] [DecidableEq OldGen]
          [Fintype OldClass] [DecidableEq OldClass] [AddCommGroup F]
          (W : WindingGroupData OldGen F)
          (oldClass : OldGen → OldClass)
          (hsame : ∀ x y : OldGen, oldClass x = oldClass y ↔ ∃ t : ℤ, W.diff x y = t • W.μ),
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
            n * Fintype.card OldGen + Fintype.card OutsideGen)
    (harea_bij : ∀ (S : Type) [Fintype S] [DecidableEq S] (A : AreaFilteredMatrix S),
      Function.Bijective (complexLinearOfIntMatrixOn A.M))
    (hch_iso : ∀ (C D : FinDimComplex) (f : ChainMap C D),
      Function.Bijective f.toLinearMap → C.homologyDim = D.homologyDim)
    (hdirect_sum :
      ∀ (G Block : Type) [Fintype G] [DecidableEq G] [Fintype Block] [DecidableEq Block]
          (D : Matrix G G ℂ) (hD : D * D = 0)
          (part : G → Block) (hpart : ∀ g1 g2 : G, D g1 g2 ≠ 0 → part g1 = part g2),
        Nonempty ((matrixComplex D hD).Homology ≃ₗ[ℂ]
          ∀ b : Block,
            (restrictComplex D hD (fun g => part g = b) (part_homog_iff D part hpart b)).Homology))
    (hlim_O1 : ∀ (f : ℕ → ℕ) (d K : ℕ),
      (∀ n : ℕ, 2 ≤ n → Int.natAbs ((f n : ℤ) - (n : ℤ) * (d : ℤ)) ≤ K) →
      Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ)) atTop (nhds (d : ℝ)))
    (ctx : SuturedFloerContext)
    (knotIn : KnotS3AlexanderInput)
    (hbIn : HandlebodyBaseInput ctx knotIn)
    (connIn : ConnectedReductionInput ctx)
    (drill : VerticalDrillingInput ctx)
    (shiIn : InstantonSlopeInput ctx drill)
    (sfhIn : SignedSFHSlopeInput ctx drill shiIn)
    (jiaIn : JiaSpectralSequenceInput ctx)
    (qhs : QHS3AndKnotInput ctx drill)
    (Y : qhs.QHS3) (K : qhs.KnotIn Y) :
    Nonempty (qhs.KHI Y K ≃ₗ[ℂ] qhs.HFKhat Y K) ∧
    Module.finrank ℂ (qhs.KHI Y K) = Module.finrank ℂ (qhs.HFKhat Y K) := by
  have hsub0 : Subsingleton (qhs.H0RedK Y K) := qhs.h0_red_zero Y K
  obtain ⟨q, bdry, hexact⟩ := qhs.h1_pair_les_exact Y K
  have hq : Function.Surjective q := fun y => hexact y (Subsingleton.elim _ _)
  have : Subsingleton (qhs.H1RelYK Y K →+ ℤ) :=
    core_homological_vanishing_suite_proof.2.2.2.2.1 (qhs.H1Y Y) (qhs.H1RelYK Y K) q hq
  obtain ⟨eh2⟩ := qhs.YK_h2_iso Y K
  have hsub : Subsingleton (drill.H2Int (qhs.YK Y K)) := eh2.injective.subsingleton
  have hh2 : ctx.HasH2Zero (qhs.YK Y K) := (drill.h2zero_iff_subsingleton _).mpr hsub
  obtain ⟨_, ⟨e_sut⟩, _, _⟩ :=
    thm_5_1_main_sutured_comparison_of hclean_core harea_bij hch_iso hdirect_sum hlim_O1
      ctx knotIn hbIn connIn drill shiIn sfhIn jiaIn (qhs.YK Y K) (qhs.YK_nonempty Y K) hh2
  obtain ⟨e_i⟩ := qhs.khi_iso_shi Y K
  obtain ⟨e_h⟩ := qhs.hfk_iso_sfh Y K
  let e_total : qhs.KHI Y K ≃ₗ[ℂ] qhs.HFKhat Y K := e_i.trans (e_sut.trans e_h.symm)
  exact ⟨⟨e_total⟩, e_total.finrank_eq⟩

end KronheimerMrowkaFloerComparison
