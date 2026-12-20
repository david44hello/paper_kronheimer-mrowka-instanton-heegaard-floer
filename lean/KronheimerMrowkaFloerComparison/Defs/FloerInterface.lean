-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KronheimerMrowkaFloerComparison.Defs.Core
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic

@[expose] public section

namespace KronheimerMrowkaFloerComparison

open scoped BigOperators TensorProduct

/-! ## Explicit topological and Floer-homology interface structures

Every geometric/analytic primitive absent from pinned Mathlib v4.35.0—both cited theorems from
the literature and this paper's geometric/analytic constructions (3-manifold handlebodies, contact
structures, partial open books, singular homology/duality of manifolds, holomorphic curve counts,
and sutured/instanton/Heegaard Floer homologies)—enters explicitly as a named field below.
All algebraic, homological-algebraic, graph-theoretic, combinatorial, winding-separation,
matrix-invertibility, and asymptotic-slope arguments are proved unconditionally in Lean.
Zero custom kernel postulates are used anywhere in the library. -/

/-- Abstract container for balanced sutured three-manifolds and their complex Floer homologies
`SHI(M, γ)` and `SFH(M, γ; ℂ)`. -/
structure SuturedFloerContext where
  Sutured : Type
  Underlying : Type
  underlying : Sutured → Underlying
  IsNonempty : Sutured → Prop
  IsConnected : Sutured → Prop
  IsHandlebody : Sutured → Prop
  HasH2Zero : Sutured → Prop
  numComponents : Sutured → ℕ
  chiRPlus : Sutured → ℤ
  chiRMinus : Sutured → ℤ
  balanced : ∀ M, IsNonempty M → chiRPlus M = chiRMinus M
  connected_iff : ∀ M, IsNonempty M → (IsConnected M ↔ numComponents M = 1)
  pos_components : ∀ M, IsNonempty M → 1 ≤ numComponents M
  rev : Sutured → Sutured
  rev_involutive : ∀ M, rev (rev M) = M
  rev_nonempty : ∀ M, IsNonempty M → IsNonempty (rev M)
  rev_connected : ∀ M, IsConnected M → IsConnected (rev M)
  rev_h2zero : ∀ M, HasH2Zero M → HasH2Zero (rev M)
  rev_handlebody : ∀ M, IsHandlebody M → IsHandlebody (rev M)
  SHI : Sutured → Type
  SFH : Sutured → Type
  [instAddSHI : ∀ M, AddCommGroup (SHI M)]
  [instModSHI : ∀ M, Module ℂ (SHI M)]
  [instFinSHI : ∀ M, FiniteDimensional ℂ (SHI M)]
  [instAddSFH : ∀ M, AddCommGroup (SFH M)]
  [instModSFH : ∀ M, Module ℂ (SFH M)]
  [instFinSFH : ∀ M, FiniteDimensional ℂ (SFH M)]

attribute [instance] SuturedFloerContext.instAddSHI SuturedFloerContext.instModSHI
  SuturedFloerContext.instFinSHI SuturedFloerContext.instAddSFH SuturedFloerContext.instModSFH
  SuturedFloerContext.instFinSFH

/-- Complex dimension `i(M, γ) = dim_ℂ SHI(M, γ)`. -/
noncomputable def SuturedFloerContext.iDim (ctx : SuturedFloerContext) (M : ctx.Sutured) : ℕ :=
  Module.finrank ℂ (ctx.SHI M)

/-- Complex dimension `h(M, γ) = dim_ℂ SFH(M, γ; ℂ)`. -/
noncomputable def SuturedFloerContext.hDim (ctx : SuturedFloerContext) (M : ctx.Sutured) : ℕ :=
  Module.finrank ℂ (ctx.SFH M)

/-- External inputs for Lemma 2.1 (Alexander-graded equality for knots in `S^3`):
- Cited (`BLSY26` Thm 1.6): stabilized Alexander-graded spectral sequence
  `HFKhat(S^3, K; ℂ) ⊗ W^{\otimes n} ⟹ KHI(K) ⊗ W^{\otimes n}` preserving the Alexander grading.
- Cited (`Jia26` Thm 1.3): total complex rank equality `dim_ℂ KHI(K) = dim_ℂ HFKhat(S^3, K; ℂ)`. -/
structure KnotS3AlexanderInput where
  KnotS3 : Type
  khiGradDim : KnotS3 → (ℤ →₀ ℕ)
  hfkGradDim : KnotS3 → (ℤ →₀ ℕ)
  blsy26_thm_1_6 :
    ∀ K : KnotS3, ∃ (n : ℕ) (gss : GradedSpectralSequence),
      (∀ s : ℤ, Module.finrank ℂ ((gss.slice s).page 0).V = stabilizeGradDim (hfkGradDim K) n s) ∧
      (∀ s : ℤ, Module.finrank ℂ (gss.slice s).eInf = stabilizeGradDim (khiGradDim K) n s)
  jia26_thm_1_3 :
    ∀ K : KnotS3, totalGradDim (khiGradDim K) = totalGradDim (hfkGradDim K)

/-- External contact-topology, geometric transfer, and surface-decomposition inputs for
Lemma 2.2 and Theorem 2.3 (requiring 3-manifold handlebodies, contact structures, partial open
books, and Floer surface decompositions absent from Mathlib v4.35.0):
- Cited (`EO08` §1, `HKM09` Thm 1.1, `BS16b` Thm 2.22): compatible partial open book on `(H_2, -γ)`.
- Cited (`EO08` Def 1.10 & Lem 1.11, `BS16b` Def 2.24): positive stabilization reducing
  `|π_0(∂S)|` by 1 while preserving the balanced sutured manifold.
- Paper-specific geometric input (`JZ20` §§4.1--4.2, `BS16b` §§3.2--3.3): standard embedding
  `H_1 ⊂ S^3` and transfer of `r` contact 2-handles of a connected-binding partial open book on
  `(H_2, -γ)` across to `(H_1, γ)` as `r` dual contact 1-handles reaching a Seifert surface
  complement `S^3(Σ)` of a compact connected oriented Seifert surface `Σ` of genus `g` with `∂Σ = K`.
- Cited (`BS16b` Def 3.2 and `Juh06` Lem 9.13): contact 1-handle invariance of `SHI` and `SFH(·; ℂ)`.
- Cited (`LY24` Thm 2.4(2), `LY22` Thm 2.21(2), `BLSY26` Lem 2.13(3),(6), and `Juh08` Thm 1.5):
  surface decomposition along `Σ_K` identifies `SHI(S^3(Σ))` and `SFH(S^3(Σ); ℂ)` with the
  Alexander grading `g(Σ)` summands `KHI(K, g)` and `HFKhat(S^3, K, g; ℂ)` (all `g ≥ 0`). -/
structure HandlebodyBaseInput (ctx : SuturedFloerContext) (knotIn : KnotS3AlexanderInput) where
  PartialOpenBook : ctx.Sutured → Type
  numBoundaryComponents : ∀ {H}, PartialOpenBook H → ℕ
  pos_boundary : ∀ {H} (pob : PartialOpenBook H), 1 ≤ numBoundaryComponents pob
  eo08_compatible_pob :
    ∀ H, ctx.IsNonempty H → ctx.IsConnected H → ctx.IsHandlebody H → Nonempty (PartialOpenBook H)
  eo08_positive_stabilization :
    ∀ {H} (pob : PartialOpenBook H), 2 ≤ numBoundaryComponents pob →
      ∃ pob' : PartialOpenBook H, numBoundaryComponents pob' + 1 = numBoundaryComponents pob
  SeifertSurface : knotIn.KnotS3 → Type
  seifertGenus : ∀ {K}, SeifertSurface K → ℕ
  seifertComplement : ∀ {K}, SeifertSurface K → ctx.Sutured
  ContactOneHandleRel : ctx.Sutured → ctx.Sutured → Prop
  bs16b_juh06_one_handle_inv :
    ∀ {M M'}, ContactOneHandleRel M M' →
      ctx.iDim M = ctx.iDim M' ∧ ctx.hDim M = ctx.hDim M'
  jz20_connected_binding_transfer :
    ∀ {H} (pob : PartialOpenBook H), numBoundaryComponents pob = 1 →
      ∃ (K : knotIn.KnotS3) (S : SeifertSurface K) (r : ℕ) (chain : Fin (r + 1) → ctx.Sutured),
        chain 0 = H ∧
        chain (Fin.last r) = seifertComplement S ∧
        (∀ i : Fin r, ContactOneHandleRel (chain i.castSucc) (chain i.succ))
  ly24_blsy26_shi_surface_decomp :
    ∀ (K : knotIn.KnotS3) (S : SeifertSurface K),
      ctx.iDim (seifertComplement S) = knotIn.khiGradDim K (seifertGenus S : ℤ)
  juh08_sfh_surface_decomp :
    ∀ (K : knotIn.KnotS3) (S : SeifertSurface K),
      ctx.hDim (seifertComplement S) = knotIn.hfkGradDim K (seifertGenus S : ℤ)

/-- Single contact 1-handle attachment step joining two distinct components (Lemma 3.1):
packages the 3-manifold contact 1-handle bridge step (combining the paper's disk-pair choice
with `BS16b` Def 3.2 and `Juh06` Lem 9.13 / Prop 2.9; 3-manifold boundary connected sums and
contact handle attachments are absent from Mathlib v4.35.0). -/
structure ConnectedReductionInput (ctx : SuturedFloerContext) where
  attach_bridge_one_handle :
    ∀ M, ctx.IsNonempty M → ctx.HasH2Zero M → 2 ≤ ctx.numComponents M →
      ∃ M',
        ctx.IsNonempty M' ∧
        ctx.HasH2Zero M' ∧
        ctx.numComponents M' + 1 = ctx.numComponents M ∧
        ctx.chiRPlus M' = ctx.chiRPlus M - 1 ∧
        ctx.chiRMinus M' = ctx.chiRMinus M - 1 ∧
        ctx.iDim M' = ctx.iDim M ∧
        ctx.hDim M' = ctx.hDim M

/-- Topological inputs for Lemma 3.2 (requiring relative singular homology of manifolds, excision,
Poincaré--Lefschetz duality, handle decompositions of 3-manifolds, and ambient isotopy on surfaces,
all absent from Mathlib v4.35.0):
- Exact sequence `H_3(M, ∂M; ℤ) → H_2(∂M; ℤ) → H_2(M; ℤ)` with `H_3(M, ∂M) ≃ ℤ` and
  `H_2(∂M) ≃ (Fin b → ℤ)` where `b = |π_0(∂M)| ≥ 1`.
- Paper-specific geometric input: handle decomposition + isotopy of 2-handle cocore endpoints on
  connected `∂M` into `R_±(γ)` yielding an `m`-arc vertical tangle `T` whose full exterior
  `partialExterior T Finset.univ` is a handlebody (`full_exterior_handlebody`).
- Excision `H_3(M_{I \ {k}}, M_I; ℤ) = 0` + long exact sequence of `(M_{I \ {k}}, M_I)` +
  Poincaré--Lefschetz duality and UCT over `ℚ`. -/
structure VerticalDrillingInput (ctx : SuturedFloerContext) where
  numBoundaryComps : ctx.Sutured → ℕ
  pos_boundary_comps : ∀ M, ctx.IsNonempty M → ctx.IsConnected M → 1 ≤ numBoundaryComps M
  H2Int : ctx.Sutured → Type
  [instAddH2 : ∀ M, AddCommGroup (H2Int M)]
  h2zero_iff_subsingleton : ∀ M, ctx.HasH2Zero M ↔ Subsingleton (H2Int M)
  boundary_les_surj_data :
    ∀ M, ctx.IsNonempty M → ctx.IsConnected M →
      ∃ (bdryMap : ℤ →+ (Fin (numBoundaryComps M) → ℤ))
        (jmap : (Fin (numBoundaryComps M) → ℤ) →+ H2Int M),
        ∀ y, jmap y = 0 → ∃ x, bdryMap x = y
  /-- Abstract `m`-arc vertical tangle in `M` whose full exterior `partialExterior T univ`
  is a handlebody. -/
  VerticalTangle : ctx.Sutured → ℕ → Type
  tangle_rev : ∀ {M m}, VerticalTangle M m → VerticalTangle (ctx.rev M) m
  handle_decomp_vertical_tangle :
    ∀ M, ctx.IsNonempty M → ctx.IsConnected M → numBoundaryComps M = 1 →
      ∃ m : ℕ, Nonempty (VerticalTangle M m)
  partialExterior : ∀ {M m}, VerticalTangle M m → Finset (Fin m) → ctx.Sutured
  partialExterior_empty : ∀ {M m} (T : VerticalTangle M m), partialExterior T ∅ = M
  full_exterior_handlebody :
    ∀ {M m} (T : VerticalTangle M m), ctx.IsHandlebody (partialExterior T Finset.univ)
  H3Rel : ∀ {M m}, VerticalTangle M m → Finset (Fin m) → Fin m → Type
  [instAddH3Rel : ∀ {M m} (T : VerticalTangle M m) (I : Finset (Fin m)) (k : Fin m),
    AddCommGroup (H3Rel T I k)]
  excision_h3_zero :
    ∀ {M m} (T : VerticalTangle M m) (I : Finset (Fin m)) (k : Fin m), k ∈ I →
      Subsingleton (H3Rel T I k)
  pair_les_h2_exact :
    ∀ {M m} (T : VerticalTangle M m) (I : Finset (Fin m)) (k : Fin m), k ∈ I →
      ∃ (δ : H3Rel T I k →+ H2Int (partialExterior T I))
        (ι : H2Int (partialExterior T I) →+ H2Int (partialExterior T (I.erase k))),
        ∀ x, ι x = 0 → ∃ z, δ z = x
  H1RelQ : ∀ {M m}, VerticalTangle M m → Finset (Fin m) → Type
  [instAddH1Q : ∀ {M m} (T : VerticalTangle M m) (I : Finset (Fin m)), AddCommGroup (H1RelQ T I)]
  [instModH1Q : ∀ {M m} (T : VerticalTangle M m) (I : Finset (Fin m)), Module ℚ (H1RelQ T I)]
  arcClassQ : ∀ {M m} (T : VerticalTangle M m) (I : Finset (Fin m)) (k : Fin m), k ∉ I → H1RelQ T I
  poincare_lefschetz_uct_q :
    ∀ {M m} (T : VerticalTangle M m) (I : Finset (Fin m)),
      Nonempty (H1RelQ T I ≃ₗ[ℚ] Module.Dual ℚ (TensorProduct ℤ ℚ (H2Int (partialExterior T I))))

attribute [instance] VerticalDrillingInput.instAddH2 VerticalDrillingInput.instAddH3Rel
  VerticalDrillingInput.instAddH1Q VerticalDrillingInput.instModH1Q

/-- External inputs for Lemma 3.3 (`LY24` §3.1, Lemmas 3.6 & 3.8; `LY22` Lemmas 3.21--3.22):
single-arc banded twist construction `(M_a, Γ_n)` preserving the underlying handlebody exterior
while sutures vary with `n`, and instanton surgery exact triangle with eventual vanishing
`G_n = 0` for `n ≥ n_0`. -/
structure InstantonSlopeInput (ctx : SuturedFloerContext) (drill : VerticalDrillingInput ctx) where
  twistedManifold :
    ∀ {M m}, ctx.IsNonempty M → ctx.IsConnected M → ctx.HasH2Zero M →
      drill.VerticalTangle M (m + 1) → ℕ → ctx.Sutured
  twisted_nonempty :
    ∀ {M m} (hne : ctx.IsNonempty M) (hconn : ctx.IsConnected M) (hh2 : ctx.HasH2Zero M)
      (T : drill.VerticalTangle M (m + 1)) (n : ℕ),
      ctx.IsNonempty (twistedManifold hne hconn hh2 T n)
  twisted_connected :
    ∀ {M m} (hne : ctx.IsNonempty M) (hconn : ctx.IsConnected M) (hh2 : ctx.HasH2Zero M)
      (T : drill.VerticalTangle M (m + 1)) (n : ℕ),
      ctx.IsConnected (twistedManifold hne hconn hh2 T n)
  twisted_underlying_h2 :
    ∀ {M m} (hne : ctx.IsNonempty M) (hconn : ctx.IsConnected M) (hh2 : ctx.HasH2Zero M)
      (T : drill.VerticalTangle M (m + 1)) (n : ℕ),
      Nonempty (drill.H2Int (twistedManifold hne hconn hh2 T n) ≃+
        drill.H2Int (drill.partialExterior T {0}))
  twisted_remaining_tangle :
    ∀ {M m} (hne : ctx.IsNonempty M) (hconn : ctx.IsConnected M) (hh2 : ctx.HasH2Zero M)
      (T : drill.VerticalTangle M (m + 1)) (n : ℕ),
      ∃ T' : drill.VerticalTangle (twistedManifold hne hconn hh2 T n) m,
        ctx.underlying (drill.partialExterior T' Finset.univ) =
          ctx.underlying (drill.partialExterior T Finset.univ)
  ly24_exact_triangle :
    ∀ {M m} (hne : ctx.IsNonempty M) (hconn : ctx.IsConnected M) (hh2 : ctx.HasH2Zero M)
      (T : drill.VerticalTangle M (m + 1)),
      drill.arcClassQ T ∅ 0 (Finset.notMem_empty 0) = 0 →
      ∃ (n0 : ℕ)
        (tri : ∀ n : ℕ,
          ExactTriangle
            (ctx.SHI (ctx.rev (twistedManifold hne hconn hh2 T n)))
            (ctx.SHI (ctx.rev (twistedManifold hne hconn hh2 T (n + 1))))
            (ctx.SHI (ctx.rev M))),
        ∀ n : ℕ, n0 ≤ n → (tri n).h = 0

/-- Geometric/analytic Heegaard-triple data for Theorem 4.1 (built on `Juh16`, `AM25`, `KS06`,
`Per08`, `OS04`, `OS11` and the paper's §§4.1--4.5 geometric/analytic constructions, which require
sutured Heegaard triples, symmetric products, holomorphic curve counts, and Gromov compactness
absent from pinned Mathlib v4.35.0).

Crucially, ONLY ONE total chain complex is supplied at each end—homogeneous for individual `Spin^c`
labels per `Juh06` Corollary 4.8 and Definitions 7.1, 7.3--7.4—and ZERO finite regrouping,
direct-sum homology splitting, or algebraic/combinatorial bounds are assumed:
- Dual rational functionals `φ_λ, φ_μ : F →+ ℚ` are derived via `Module.Baer ℤ ℚ`;
- Integer offsets `shift : OldGen → ℤ` are derived via `canonShift`;
- Outside-generator cardinality bound is derived via injection `outsideEmbed : OutsideGen n → OutsidePool`;
- Two-sided exact `NewSpinC` fiber identity (including `q = 0` converse and pairwise distinctness
  across `(s, k)`), uniform margin `C`, and clean-copy bounds are derived for any fixed `endBuf`;
- Chain-level block restriction, direct-sum homology commutation `H(⨁_b C_b) ≃ₗ[ℂ] ∏_b H(C_b)`,
  and finite regrouping of individual `NewSpinC` fibers into the actual restricted clean-copy
  blocks and the actual restricted `UnusedGen` complement are ALL proved in pure Mathlib;
- `∂Θ = 0`, `ChainMap` commutation (from graded `AM25` (32)--(33) Leibniz with `Θ` in slot 2),
  and unsorted `AreaFilteredMatrix` invertibility are proved in pure Mathlib on the actual
  restricted subcomplexes `oldBlockComplex` and `newCopyBlockComplex`. -/
structure SignedSFHSlopeData (ctx : SuturedFloerContext)
    (M : ctx.Sutured) (family : ℕ → ctx.Sutured) where
  dualManifold : ctx.Sutured
  dual_hDim : ctx.hDim dualManifold = ctx.hDim M
  OldGen : Type
  [instFinGen : Fintype OldGen]
  [instDecGen : DecidableEq OldGen]
  OldClass : Type
  [instFinOld : Fintype OldClass]
  [instDecOld : DecidableEq OldClass]
  oldClass : OldGen → OldClass
  oldClass_surj : Function.Surjective oldClass
  F : Type
  [instAddF : AddCommGroup F]
  W : WindingGroupData OldGen F
  same_class_iff : ∀ x y : OldGen, oldClass x = oldClass y ↔ ∃ t : ℤ, W.diff x y = t • W.μ
  oldDiff : Matrix OldGen OldGen ℂ
  oldDiff_sq : oldDiff * oldDiff = 0
  oldDiff_homog : ∀ x y : OldGen, oldDiff x y ≠ 0 → oldClass x = oldClass y
  old_sfh_equiv :
    Nonempty (ctx.SFH dualManifold ≃ₗ[ℂ] (matrixComplex oldDiff oldDiff_sq).Homology)
  NewSpinC : ℕ → Type
  liftSpinC : ∀ n : ℕ, OldGen × ℕ → NewSpinC n
  liftSpinC_eq_iff : ∀ (n : ℕ) (a b : OldGen × ℕ),
    2 ≤ n → a.2 < n → b.2 < n →
      (liftSpinC n a = liftSpinC n b ↔ WindingRelGroup W n a b)
  OutsidePool : Type
  [instFinPool : Fintype OutsidePool]
  OutsideGen : ℕ → Type
  [instFinOut : ∀ n, Fintype (OutsideGen n)]
  [instDecOut : ∀ n, DecidableEq (OutsideGen n)]
  outsideEmbed : ∀ n : ℕ, OutsideGen n → OutsidePool
  outsideEmbed_inj : ∀ n : ℕ, Function.Injective (outsideEmbed n)
  outsideSpinC : ∀ n : ℕ, OutsideGen n → NewSpinC n
  endBuf : ℕ
  newDiff :
    ∀ n : ℕ, Matrix ((OldGen × Fin n) ⊕ OutsideGen n) ((OldGen × Fin n) ⊕ OutsideGen n) ℂ
  newDiff_sq : ∀ n : ℕ, newDiff n * newDiff n = 0
  newDiff_homog :
    ∀ (n : ℕ) (g1 g2 : (OldGen × Fin n) ⊕ OutsideGen n),
      newDiff n g1 g2 ≠ 0 →
        genSpinC (liftSpinC n) (outsideSpinC n) g1 =
          genSpinC (liftSpinC n) (outsideSpinC n) g2
  new_sfh_equiv :
    ∀ n : ℕ, 2 ≤ n →
      Nonempty (ctx.SFH (family n) ≃ₗ[ℂ] (matrixComplex (newDiff n) (newDiff_sq n)).Homology)
  directedAreaMap :
    ∀ (s : OldClass) (n k : ℕ) (hn : 2 ≤ n)
      (hk : k ∈ cleanCopyFinset W oldClass (canonShift W oldClass same_class_iff)
                  (liftSpinC n) (outsideSpinC n) endBuf s n),
      DirectedAreaFilteredChainMap
        (oldBlockComplex oldClass oldDiff oldDiff_sq oldDiff_homog s)
        (newCopyBlockComplex W oldClass (canonShift W oldClass same_class_iff)
          (liftSpinC n) (outsideSpinC n) endBuf n hn
          (fun a b ha hb => liftSpinC_eq_iff n a b hn ha hb)
          (newDiff n) (newDiff_sq n) (newDiff_homog n) s k hk)
        {x : OldGen // oldClass x = s}
        (LinearEquiv.refl ℂ _)
        (copyBasisEquiv W oldClass (canonShift W oldClass same_class_iff)
          (liftSpinC n) (outsideSpinC n) endBuf n s k hk)

attribute [instance] SignedSFHSlopeData.instFinGen SignedSFHSlopeData.instDecGen
  SignedSFHSlopeData.instFinOld SignedSFHSlopeData.instDecOld SignedSFHSlopeData.instAddF
  SignedSFHSlopeData.instFinPool SignedSFHSlopeData.instFinOut SignedSFHSlopeData.instDecOut

/-- Bundle supplying `SignedSFHSlopeData` for the orientation-reversed twisted family
`(-M'_a, -Γ'_n)` in the inductive step of Theorem 5.1. -/
structure SignedSFHSlopeInput (ctx : SuturedFloerContext)
    (drill : VerticalDrillingInput ctx) (shiIn : InstantonSlopeInput ctx drill) where
  sfh_slope_data :
    ∀ {M m} (hne : ctx.IsNonempty M) (hconn : ctx.IsConnected M) (hh2 : ctx.HasH2Zero M)
      (T : drill.VerticalTangle (ctx.rev M) (m + 1)),
      SignedSFHSlopeData ctx M
        (fun n => ctx.rev (shiIn.twistedManifold
          (ctx.rev_nonempty M hne) (ctx.rev_connected M hconn) (ctx.rev_h2zero M hh2) T n))

/-- External input for the `E^2`-collapse corollary in Theorem 5.1 (`Jia26` Corollary 1.2):
spectral sequence `E^2 ≅ SFH(M, γ; ℂ) ⟹ gr^F SHI(M, γ)`. -/
structure JiaSpectralSequenceInput (ctx : SuturedFloerContext) where
  jia26_cor_1_2 :
    ∀ M, ctx.IsNonempty M → ctx.HasH2Zero M →
      ∃ ss : FiniteSpectralSequence,
        Nonempty ((ss.page 0).V ≃ₗ[ℂ] ctx.SFH M) ∧
        Nonempty (ss.eInf ≃ₗ[ℂ] ctx.SHI M)

/-- External inputs for Corollaries 5.2 and 5.3 (requiring excision, Poincaré--Lefschetz duality,
UCT for 3-manifolds, and cited sutured Floer identifications absent from Mathlib v4.35.0):
- Punctured 3-sphere `Y(1)` (`Juh06` Ex 2.3), `H_2(Y(1); ℤ) ≃ Hom_ℤ(H_1(Y; ℤ), ℤ)`,
  `I^#(Y; ℂ) ≃ SHI(Y(1))` (`LY22` Def 2.17, `KM10b` §7.4), and `HFhat(Y; ℂ) ≃ SFH(Y(1); ℂ)`
  (`Juh06` Prop 9.1, `AM25` §7.2).
- Knot exterior `Y(K)` (`Juh06` Ex 2.4), surjection `H_1(Y; ℤ) ↠ H_1(Y, K; ℤ)` from `H̃_0(K) = 0`,
  `H_2(Y(K); ℤ) ≃ Hom_ℤ(H_1(Y, K; ℤ), ℤ)`, `KHI(Y, K) ≃ SHI(Y(K))` (`KM10b` Def 7.13), and
  `HFKhat(Y, K; ℂ) ≃ SFH(Y(K); ℂ)` (`Juh06` Prop 9.2, `AM25` §7.3). -/
structure QHS3AndKnotInput (ctx : SuturedFloerContext) (drill : VerticalDrillingInput ctx) where
  QHS3 : Type
  H1Y : QHS3 → Type
  [instAddH1Y : ∀ Y, AddCommGroup (H1Y Y)]
  [instFinH1Y : ∀ Y, Finite (H1Y Y)]
  Y1 : QHS3 → ctx.Sutured
  Y1_nonempty : ∀ Y, ctx.IsNonempty (Y1 Y)
  Y1_h2_iso : ∀ Y, Nonempty (drill.H2Int (Y1 Y) ≃+ (H1Y Y →+ ℤ))
  Isharp : QHS3 → Type
  HFhat : QHS3 → Type
  [instAddIsharp : ∀ Y, AddCommGroup (Isharp Y)]
  [instModIsharp : ∀ Y, Module ℂ (Isharp Y)]
  [instFinIsharp : ∀ Y, FiniteDimensional ℂ (Isharp Y)]
  [instAddHFhat : ∀ Y, AddCommGroup (HFhat Y)]
  [instModHFhat : ∀ Y, Module ℂ (HFhat Y)]
  [instFinHFhat : ∀ Y, FiniteDimensional ℂ (HFhat Y)]
  isharp_iso_shi : ∀ Y, Nonempty (Isharp Y ≃ₗ[ℂ] ctx.SHI (Y1 Y))
  hfhat_iso_sfh : ∀ Y, Nonempty (HFhat Y ≃ₗ[ℂ] ctx.SFH (Y1 Y))
  KnotIn : QHS3 → Type
  H1RelYK : ∀ Y, KnotIn Y → Type
  [instAddH1Rel : ∀ Y K, AddCommGroup (H1RelYK Y K)]
  H0RedK : ∀ Y, KnotIn Y → Type
  [instAddH0RedK : ∀ Y K, AddCommGroup (H0RedK Y K)]
  h0_red_zero : ∀ Y K, Subsingleton (H0RedK Y K)
  h1_pair_les_exact :
    ∀ Y (K : KnotIn Y),
      ∃ (q : H1Y Y →+ H1RelYK Y K) (bdry : H1RelYK Y K →+ H0RedK Y K),
        ∀ y, bdry y = 0 → ∃ x, q x = y
  YK : ∀ Y, KnotIn Y → ctx.Sutured
  YK_nonempty : ∀ Y K, ctx.IsNonempty (YK Y K)
  YK_h2_iso : ∀ Y K, Nonempty (drill.H2Int (YK Y K) ≃+ (H1RelYK Y K →+ ℤ))
  KHI : ∀ Y, KnotIn Y → Type
  HFKhat : ∀ Y, KnotIn Y → Type
  [instAddKHI : ∀ Y K, AddCommGroup (KHI Y K)]
  [instModKHI : ∀ Y K, Module ℂ (KHI Y K)]
  [instFinKHI : ∀ Y K, FiniteDimensional ℂ (KHI Y K)]
  [instAddHFK : ∀ Y K, AddCommGroup (HFKhat Y K)]
  [instModHFK : ∀ Y K, Module ℂ (HFKhat Y K)]
  [instFinHFK : ∀ Y K, FiniteDimensional ℂ (HFKhat Y K)]
  khi_iso_shi : ∀ Y K, Nonempty (KHI Y K ≃ₗ[ℂ] ctx.SHI (YK Y K))
  hfk_iso_sfh : ∀ Y K, Nonempty (HFKhat Y K ≃ₗ[ℂ] ctx.SFH (YK Y K))

attribute [instance] QHS3AndKnotInput.instAddH1Y QHS3AndKnotInput.instFinH1Y
  QHS3AndKnotInput.instAddIsharp QHS3AndKnotInput.instModIsharp QHS3AndKnotInput.instFinIsharp
  QHS3AndKnotInput.instAddHFhat QHS3AndKnotInput.instModHFhat QHS3AndKnotInput.instFinHFhat
  QHS3AndKnotInput.instAddH1Rel QHS3AndKnotInput.instAddH0RedK
  QHS3AndKnotInput.instAddKHI QHS3AndKnotInput.instModKHI
  QHS3AndKnotInput.instFinKHI QHS3AndKnotInput.instAddHFK QHS3AndKnotInput.instModHFK
  QHS3AndKnotInput.instFinHFK

end KronheimerMrowkaFloerComparison
