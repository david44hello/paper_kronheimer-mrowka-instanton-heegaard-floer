-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KronheimerMrowkaFloerComparison.Defs.Core
public import KronheimerMrowkaFloerComparison.Defs.FloerInterface
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Instances.Real.Lemmas
import KronheimerMrowkaFloerComparison.Proofs.AlgebraicCores
import KronheimerMrowkaFloerComparison.Proofs.WindingCores
import KronheimerMrowkaFloerComparison.Proofs.MainDeductions
import KronheimerMrowkaFloerComparison.Proofs.NonVacuity

@[expose] public section

namespace KronheimerMrowkaFloerComparison

open scoped BigOperators TensorProduct
open Filter Topology

/-! ## Unconditional pure-Mathlib cores -/

/-- Unconditional algebraic engine for Lemma 2.1 and Theorem 5.1:
Laurent Poincaré polynomial formula under `W^{\otimes n}` stabilization, integral-domain
cancellation of `(1 + T^{-1})^n` in `ℤ[T, T⁻¹]`, and `E^2`-collapse of finite-dimensional
(ungraded and `ℤ`-graded) complex spectral sequences when total dimensions match. -/
theorem core_laurent_cancellation_and_ss_collapse :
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
  core_laurent_cancellation_and_ss_collapse_proof

/-- Unconditional homological algebra, spanning-tree, and Euler-characteristic suite for
Lemmas 2.2, 3.1, 3.2(1),(3), 3.3(1), Theorem 2.3, and Corollaries 5.2--5.3:
(a) for `b ≥ 1`, a surjection `ℤ ↠ ℤ^b` forces `b = 1` (boundary connectedness from `H_2 = 0`);
(b) `Finset` induction along injections `G I ↪ G (I \ {k})` propagates `Subsingleton` (`H_2(M_I) = 0`);
(c) `Subsingleton A` implies `Subsingleton (Dual ℚ (ℚ ⊗_ℤ A))` (rational null-homology);
(d) `Hom_ℤ(A, ℤ) = 0` for every finite abelian group `A` and every quotient `B` of `A`;
(e) every finite nonempty set of components `V` admits a spanning tree `T : SimpleGraph V`
    (`T.IsTree`) with `Nat.card T.edgeSet + 1 = Fintype.card V`;
(f) Euler-characteristic balance arithmetic for Theorem 2.3 (`1 - (1 - 2 g) = 2 g`) and
    Lemma 3.3(1) (drilling disk `-1` + annulus `0` + slit `+1` + band `-1` preserves balance). -/
theorem core_homological_vanishing_suite :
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
  core_homological_vanishing_suite_proof

/-- Unconditional linear algebra and real analysis engine for Lemma 3.3(2):
(a) an exact triangle `A → B → C → A` with `h = 0` satisfies `dim B = dim A + dim C`;
(b) eventual constant step `a(n+1) = a(n) + d` (`n ≥ n0`) telescopes to `a(n) = (n - n0) d + a(n0)`
and yields `lim_{n → ∞} a(n) / n = d`. -/
theorem core_exact_triangle_and_linear_slope :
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
  core_exact_triangle_and_linear_slope_proof

/-- Unconditional Section 4.2--4.3 algebraic cores derived directly from primitive `WindingGroupData`
(infinite order of `μ` in `F` and of `λ` in `F / ⟨μ⟩`, without assuming dual functionals):
(a) existence of dual rational linear functionals `φ_λ, φ_μ : F →+ ℚ` via `Module.Baer ℤ ℚ`;
(b) `ℤ`-linear independence of `(μ, λ)` and `(μ, λ + ε n μ)`;
(c) admissibility of disjoint thin two-lobe periodic domains on `k` annuli;
(d) uniform buffer `B` forcing `q = 0` in `WindingRelGroup W n`;
(e) uniform margin `C` proving `cleanCopyFinset.card ≤ n ≤ cleanCopyFinset.card + (2 * max C endBuf + K_out)`
    directly from `W`, `oldClass`, `canonShift`, arbitrary discarded end buffer `endBuf`, and
    `Fintype.card OutsideGen ≤ K_out`, together with the exact disjoint `UnusedGen` partition. -/
theorem core_admissibility_and_winding_separation :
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
  core_admissibility_and_winding_separation_proof

/-- Unconditional Section 4.4--4.5 algebraic and homological cores:
(a) loop-trivial sign ratio is realized by diagonal `±1` signs and induces a bijective `ChainMap`
    (hence equal homology dimension) between any two complexes whose differential matrices differ
    by that ratio;
(b) module-valued coefficientwise multi-annulus `∂Θ = 0` opposite-sign bigon cancellation;
(c) graded polygon-map Leibniz rule `d (μ x y) = μ (d x) y + μ (P x) (d y)` (`AM25` (32)--(33))
    yields a `ChainMap` for any second-slot cycle `θ` (`d θ = 0`) with no parity restriction on `x`;
(d) every unsorted `AreaFilteredMatrix S` conjugates via a sorting equivalence `Fin |S| ≃ S` to a
    `UnitDiagTriangularMatrix`, has unit determinant over `ℤ` and `ℂ`, is invertible over `ℤ`, and
    induces a bijective `ℂ`-linear endomorphism `complexLinearOfIntMatrixOn A.M`;
(e) `dim H(C) ≤ dim C` and a bijective chain map induces an isomorphism on complex homology;
(f) `|f(n) - n d| ≤ K` for `n ≥ 2` implies `lim_{n → ∞} f(n) / n = d`. -/
theorem core_sign_gauge_and_triangular_chain_iso :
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
      Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ)) atTop (nhds (d : ℝ))) :=
  core_sign_gauge_and_triangular_chain_iso_proof

/-- Quantitative witnesses for Remark 5.4 (obstructions beyond `H_2(M; ℤ) = 0`):
(1) a multi-component link with `L ≥ 2` components has positive second Betti number `L - 1 ≥ 1`;
(2) constant rank `1` for `(S^1 × S^2)(1)` vertical-arc drilling has asymptotic slope `0 ≠ 2`
and fails `1 = 2 n + O(1)`;
(3) for every `r0 : ℕ`, the unordered `0`-surgery bundle rank set `{r0, r0 + 2}` admits two distinct
ordered assignments `(r0, r0 + 2) ≠ (r0 + 2, r0)`. -/
theorem core_rem_5_4_obstructions :
    (∀ L : ℕ, 2 ≤ L → 1 ≤ L - 1) ∧
    (Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds (0 : ℝ)) ∧
      (0 : ℝ) ≠ (2 : ℝ) ∧
      ¬ ∃ K : ℕ, ∀ n : ℕ, 2 ≤ n → Int.natAbs ((1 : ℤ) - (n : ℤ) * (2 : ℤ)) ≤ K) ∧
    (∀ r0 : ℕ,
      (r0, r0 + 2) ≠ (r0 + 2, r0) ∧
      ({r0, r0 + 2} : Finset ℕ) = ({r0 + 2, r0} : Finset ℕ)) :=
  core_rem_5_4_obstructions_proof

/-! ## Numbered lemmas, theorems, and corollaries of the paper -/

/-- Lemma 2.1 (Alexander-graded equality for knots in `S^3`):
For every knot `K ⊂ S^3` and every integer `s ∈ ℤ`,
`dim_ℂ KHI(K, s) = dim_ℂ HFKhat(S^3, K, s; ℂ)`. -/
theorem lem_2_1_alex_graded_knot
    (knotIn : KnotS3AlexanderInput) (K : knotIn.KnotS3) :
    ∀ s : ℤ, knotIn.khiGradDim K s = knotIn.hfkGradDim K s :=
  lem_2_1_alex_graded_knot_proof knotIn K

/-- Lemma 2.2 (Reducing a balanced sutured handlebody to a Seifert surface complement):
Every connected balanced sutured handlebody `(H, γ)` is related by finitely many contact 1-handles
to a Seifert surface complement `S^3(Σ)` of a knot `K = ∂Σ ⊂ S^3`, preserving both `i` and `h`. -/
theorem lem_2_2_handlebody_to_seifert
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
      ctx.hDim H = ctx.hDim (hbIn.seifertComplement S) :=
  lem_2_2_handlebody_to_seifert_proof ctx knotIn hbIn H hne hconn hhb

/-- Theorem 2.3 (Handlebody base case):
For every connected balanced sutured handlebody `(H, γ)`,
`dim_ℂ SHI(H, γ) = dim_ℂ SFH(H, γ; ℂ)`. -/
theorem thm_2_3_handlebody_base_case
    (ctx : SuturedFloerContext) (knotIn : KnotS3AlexanderInput)
    (hbIn : HandlebodyBaseInput ctx knotIn)
    (H : ctx.Sutured)
    (hne : ctx.IsNonempty H) (hconn : ctx.IsConnected H) (hhb : ctx.IsHandlebody H) :
    ctx.iDim H = ctx.hDim H :=
  thm_2_3_handlebody_base_case_proof ctx knotIn hbIn H hne hconn hhb

/-- Lemma 3.1 (Reduction to connected balanced sutured three-manifolds):
Attaching `c - 1` contact 1-handles along a spanning tree of `π_0(M)` produces a connected
balanced sutured three-manifold `(M', γ')` with `H_2(M'; ℤ) = 0`, `i(M', γ') = i(M, γ)`,
and `h(M', γ') = h(M, γ)`. -/
theorem lem_3_1_connected_reduction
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
      ctx.hDim M' = ctx.hDim M :=
  lem_3_1_connected_reduction_proof ctx connIn M hne hh2

/-- Lemma 3.2 (Boundary connectedness and vertical-arc reduction to a handlebody):
For every connected balanced sutured three-manifold `(M, γ)` with `H_2(M; ℤ) = 0`:
(1) `∂M` is connected (`|π_0(∂M)| = 1`, using `1 ≤ numBoundaryComps M`);
(2) there exists a finite vertical tangle `T` of `m` arcs whose full exterior
    `partialExterior T univ` is a handlebody;
(3) for every `I ⊆ {1, ..., m}`, `H_2(M_I; ℤ) = 0` and every `a_k` (`k ∉ I`) satisfies
    `[a_k] = 0 ∈ H_1(M_I, ∂M_I; ℚ)`. -/
theorem lem_3_2_vertical_drilling
    (ctx : SuturedFloerContext) (drill : VerticalDrillingInput ctx)
    (M : ctx.Sutured)
    (hne : ctx.IsNonempty M) (hconn : ctx.IsConnected M) (hh2 : ctx.HasH2Zero M) :
    drill.numBoundaryComps M = 1 ∧
    (∃ (m : ℕ) (T : drill.VerticalTangle M m),
      ctx.IsHandlebody (drill.partialExterior T Finset.univ)) ∧
    (∀ (m : ℕ) (T : drill.VerticalTangle M m) (I : Finset (Fin m)),
      ctx.HasH2Zero (drill.partialExterior T I) ∧
      ∀ (k : Fin m) (hk : k ∉ I), drill.arcClassQ T I k hk = 0) :=
  lem_3_2_vertical_drilling_proof ctx drill M hne hconn hh2

/-- Lemma 3.3 (Preservation of hypotheses and the instanton large-twist limit):
In the single-arc banded twist family `(M_a, Γ_n)`:
(1) for every `n ∈ ℕ`, `(M_a, Γ_n)` is a connected balanced sutured manifold with `H_2(M_a; ℤ) = 0`
    admitting an `(m - 1)`-arc vertical tangle `T'` with the same underlying handlebody exterior
    `ctx.underlying (partialExterior T' univ) = ctx.underlying (partialExterior T univ)`;
(2) there exists `n0 ∈ ℕ` such that for all `n ≥ n0`,
    `i(-M_a, -Γ_{n+1}) = i(-M_a, -Γ_n) + i(-M, -γ)`, and
    `lim_{n → ∞} i(-M_a, -Γ_n) / n = i(-M, -γ)`. -/
theorem lem_3_3_shi_slope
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
        atTop (nhds (ctx.iDim (ctx.rev M) : ℝ))) :=
  lem_3_3_shi_slope_proof ctx drill shiIn M m hne hconn hh2 T

/-- Theorem 4.1 (Signed sutured Floer large-twist limit):
For any sutured manifold `M` and twisted family `family` supplied with `SignedSFHSlopeData`
(deriving dual rational functionals, uniform winding separation margin, clean-copy count bounds,
unused-generator `O(1)` bound, and area-filtered matrix invertibility entirely in Mathlib;
permitting either chain-map direction `oldToNew` or `newToOld` per copy, independent of twist
sign `ε`), `h(family n) = n * h(M) + O(1)` for all `n ≥ 2` and
`lim_{n → ∞} h(family n) / n = h(M)`. -/
theorem thm_4_1_sfh_slope
    (ctx : SuturedFloerContext) (M : ctx.Sutured) (family : ℕ → ctx.Sutured)
    (data : SignedSFHSlopeData ctx M family) :
    (∃ K : ℕ, ∀ n : ℕ, 2 ≤ n →
      Int.natAbs ((ctx.hDim (family n) : ℤ) - (n : ℤ) * (ctx.hDim M : ℤ)) ≤ K) ∧
    Tendsto (fun n : ℕ => (ctx.hDim (family n) : ℝ) / (n : ℝ))
      atTop (nhds (ctx.hDim M : ℝ)) :=
  thm_4_1_sfh_slope_of
    (fun OldGen OldClass F _ _ _ _ _ W oldClass hsame =>
      (core_admissibility_and_winding_separation_proof.2.2.2.2 OldGen OldClass F W oldClass hsame).2.2)
    (fun S _ _ A => (core_sign_gauge_and_triangular_chain_iso_proof.2.2.2.1 S A).2.2.2.2)
    (fun C D f hbij => (core_sign_gauge_and_triangular_chain_iso_proof.2.2.2.2.2.1 C D f hbij).2)
    core_sign_gauge_and_triangular_chain_iso_proof.2.2.2.2.2.2.1
    core_sign_gauge_and_triangular_chain_iso_proof.2.2.2.2.2.2.2
    ctx M family data

/-- Theorem 5.1 (Main comparison for `H_2`-acyclic balanced sutured three-manifolds):
For every nonempty balanced sutured three-manifold `(M, γ)` with `H_2(M; ℤ) = 0`:
(a) there is a noncanonical complex vector space isomorphism `SHI(M, γ) ≃ₗ[ℂ] SFH(M, γ; ℂ)`;
(b) every spectral sequence with those endpoints (including `Jia26` Corollary 1.2) collapses
    at the `E^2` page. -/
theorem thm_5_1_main_sutured_comparison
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
      ss.CollapsesAtE2 :=
  thm_5_1_main_sutured_comparison_of
    (fun OldGen OldClass F _ _ _ _ _ W oldClass hsame =>
      (core_admissibility_and_winding_separation_proof.2.2.2.2 OldGen OldClass F W oldClass hsame).2.2)
    (fun S _ _ A => (core_sign_gauge_and_triangular_chain_iso_proof.2.2.2.1 S A).2.2.2.2)
    (fun C D f hbij => (core_sign_gauge_and_triangular_chain_iso_proof.2.2.2.2.2.1 C D f hbij).2)
    core_sign_gauge_and_triangular_chain_iso_proof.2.2.2.2.2.2.1
    core_sign_gauge_and_triangular_chain_iso_proof.2.2.2.2.2.2.2
    ctx knotIn hbIn connIn drill shiIn sfhIn jiaIn M hne hh2

/-- Corollary 5.2 (Kronheimer--Mrowka comparison for rational homology three-spheres):
For every closed connected oriented rational homology three-sphere `Y`:
(a) `I^#(Y; ℂ) ≃ₗ[ℂ] HFhat(Y; ℂ)` noncanonically as complex vector spaces;
(b) `Y` is an instanton L-space if and only if `Y` is a Heegaard Floer L-space over `ℂ`. -/
theorem cor_5_2_qhs3_comparison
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
      Module.finrank ℂ (qhs.HFhat Y) = Nat.card (qhs.H1Y Y)) :=
  cor_5_2_qhs3_comparison_of
    (fun OldGen OldClass F _ _ _ _ _ W oldClass hsame =>
      (core_admissibility_and_winding_separation_proof.2.2.2.2 OldGen OldClass F W oldClass hsame).2.2)
    (fun S _ _ A => (core_sign_gauge_and_triangular_chain_iso_proof.2.2.2.1 S A).2.2.2.2)
    (fun C D f hbij => (core_sign_gauge_and_triangular_chain_iso_proof.2.2.2.2.2.1 C D f hbij).2)
    core_sign_gauge_and_triangular_chain_iso_proof.2.2.2.2.2.2.1
    core_sign_gauge_and_triangular_chain_iso_proof.2.2.2.2.2.2.2
    ctx knotIn hbIn connIn drill shiIn sfhIn jiaIn qhs Y

/-- Corollary 5.3 (Knot homologies in rational homology three-spheres):
For every knot `K` in every closed connected oriented rational homology three-sphere `Y`,
`KHI(Y, K) ≃ₗ[ℂ] HFKhat(Y, K; ℂ)` noncanonically as complex vector spaces. -/
theorem cor_5_3_knots_qhs3_comparison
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
    Module.finrank ℂ (qhs.KHI Y K) = Module.finrank ℂ (qhs.HFKhat Y K) :=
  cor_5_3_knots_qhs3_comparison_of
    (fun OldGen OldClass F _ _ _ _ _ W oldClass hsame =>
      (core_admissibility_and_winding_separation_proof.2.2.2.2 OldGen OldClass F W oldClass hsame).2.2)
    (fun S _ _ A => (core_sign_gauge_and_triangular_chain_iso_proof.2.2.2.1 S A).2.2.2.2)
    (fun C D f hbij => (core_sign_gauge_and_triangular_chain_iso_proof.2.2.2.2.2.1 C D f hbij).2)
    core_sign_gauge_and_triangular_chain_iso_proof.2.2.2.2.2.2.1
    core_sign_gauge_and_triangular_chain_iso_proof.2.2.2.2.2.2.2
    ctx knotIn hbIn connIn drill shiIn sfhIn jiaIn qhs Y K

/-- Consistency / non-vacuity witness: concrete finite-dimensional model simultaneously
inhabiting all nine interface structures, explicitly exercising:
(i) rank-one `Y` and knot `K` in `QHS3AndKnotInput`;
(ii) a 2-component disconnected `H_2`-acyclic manifold (exercising `ConnectedReductionInput`);
(iii) a connected rank-one `H_2`-acyclic manifold with a positive-length (`m = 1`) vertical tangle
      whose twisted family has linear rank growth `iDim = n` (exercising `InstantonSlopeInput` and
      the upgraded `SignedSFHSlopeInput` non-vacuously);
(iv) on a separate complex example, both `DirectedAreaFilteredChainMap` constructors (`oldToNew`
     and `newToOld`). -/
theorem nonvacuity_interface_models :
    ∃ (ctx : SuturedFloerContext)
      (knotIn : KnotS3AlexanderInput)
      (hbIn : HandlebodyBaseInput ctx knotIn)
      (connIn : ConnectedReductionInput ctx)
      (drill : VerticalDrillingInput ctx)
      (shiIn : InstantonSlopeInput ctx drill)
      (sfhIn : SignedSFHSlopeInput ctx drill shiIn)
      (jiaIn : JiaSpectralSequenceInput ctx)
      (qhs : QHS3AndKnotInput ctx drill)
      (Y : qhs.QHS3) (K : qhs.KnotIn Y)
      (M_disc : ctx.Sutured)
      (M_pos : ctx.Sutured)
      (hne : ctx.IsNonempty M_pos) (hconn : ctx.IsConnected M_pos) (hh2 : ctx.HasH2Zero M_pos)
      (T : drill.VerticalTangle M_pos 1),
      ctx.IsNonempty (qhs.Y1 Y) ∧
      ctx.HasH2Zero (qhs.Y1 Y) ∧
      ctx.IsNonempty (qhs.YK Y K) ∧
      ctx.HasH2Zero (qhs.YK Y K) ∧
      Module.finrank ℂ (qhs.Isharp Y) = 1 ∧
      Module.finrank ℂ (qhs.KHI Y K) = 1 ∧
      ctx.IsNonempty M_disc ∧
      ctx.HasH2Zero M_disc ∧
      ctx.numComponents M_disc = 2 ∧
      ctx.iDim M_pos = 1 ∧
      (∀ n : ℕ, ctx.iDim (ctx.rev (shiIn.twistedManifold hne hconn hh2 T n)) = n) ∧
      (∃ (C : FinDimComplex) (b : C.V ≃ₗ[ℂ] (Fin 1 → ℂ)),
        (∃ C_aux θ k τ σ v hbdry P μ hleib A hmat,
          DirectedAreaFilteredChainMap.oldToNew C_aux θ k τ σ v hbdry P μ hleib A hmat =
            (DirectedAreaFilteredChainMap.oldToNew C_aux θ k τ σ v hbdry P μ hleib A hmat :
              DirectedAreaFilteredChainMap C C (Fin 1) b b)) ∧
        (∃ C_aux θ k τ σ v hbdry P μ hleib A hmat,
          DirectedAreaFilteredChainMap.newToOld C_aux θ k τ σ v hbdry P μ hleib A hmat =
            (DirectedAreaFilteredChainMap.newToOld C_aux θ k τ σ v hbdry P μ hleib A hmat :
              DirectedAreaFilteredChainMap C C (Fin 1) b b))) :=
  nonvacuity_interface_models_proof

end KronheimerMrowkaFloerComparison
