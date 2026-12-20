-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace KronheimerMrowkaFloerComparison

open scoped BigOperators

/-! ## Finite-dimensional complex chain complexes and spectral sequences -/

/-- A finite-dimensional complex chain complex `(V, d)` with `d ∘ d = 0`. -/
structure FinDimComplex where
  V : Type
  [instAdd : AddCommGroup V]
  [instMod : Module ℂ V]
  [instFin : FiniteDimensional ℂ V]
  d : V →ₗ[ℂ] V
  d_sq : d.comp d = 0

attribute [instance] FinDimComplex.instAdd FinDimComplex.instMod FinDimComplex.instFin

/-- The submodule of cycles `ker d` of a finite-dimensional complex chain complex. -/
def FinDimComplex.cycles (C : FinDimComplex) : Submodule ℂ C.V :=
  LinearMap.ker C.d

/-- The submodule of boundaries `im d` viewed inside `ker d`. -/
def FinDimComplex.boundaries (C : FinDimComplex) : Submodule ℂ C.cycles :=
  (LinearMap.range C.d).comap C.cycles.subtype

/-- The homology vector space `ker d / im d` over `ℂ`. -/
def FinDimComplex.Homology (C : FinDimComplex) : Type :=
  C.cycles ⧸ C.boundaries

noncomputable instance (C : FinDimComplex) : AddCommGroup C.Homology :=
  Submodule.Quotient.addCommGroup C.boundaries

noncomputable instance (C : FinDimComplex) : Module ℂ C.Homology :=
  Submodule.Quotient.module C.boundaries

/-- The complex dimension of the underlying chain space. -/
noncomputable def FinDimComplex.chainDim (C : FinDimComplex) : ℕ :=
  Module.finrank ℂ C.V

/-- The complex dimension of the homology of `C`. -/
noncomputable def FinDimComplex.homologyDim (C : FinDimComplex) : ℕ :=
  Module.finrank ℂ C.Homology

/-- A chain map between finite-dimensional complex chain complexes. -/
structure ChainMap (C D : FinDimComplex) where
  toLinearMap : C.V →ₗ[ℂ] D.V
  comm : D.d.comp toLinearMap = toLinearMap.comp C.d

/-- A finite-dimensional complex spectral sequence starting at the `E^2` page (`page 0`)
and converging to a finite-dimensional abutment `eInf`. -/
structure FiniteSpectralSequence where
  page : ℕ → FinDimComplex
  next_iso : ∀ k : ℕ, Nonempty ((page (k + 1)).V ≃ₗ[ℂ] (page k).Homology)
  eInf : Type
  [instAddInf : AddCommGroup eInf]
  [instModInf : Module ℂ eInf]
  [instFinInf : FiniteDimensional ℂ eInf]
  stabilizes : ∃ K : ℕ, (∀ k : ℕ, K ≤ k → (page k).d = 0) ∧ Nonempty ((page K).V ≃ₗ[ℂ] eInf)

attribute [instance] FiniteSpectralSequence.instAddInf FiniteSpectralSequence.instModInf
  FiniteSpectralSequence.instFinInf

/-- Collapse of a spectral sequence at the `E^2` page: every higher differential vanishes. -/
def FiniteSpectralSequence.CollapsesAtE2 (ss : FiniteSpectralSequence) : Prop :=
  ∀ k : ℕ, (ss.page k).d = 0

/-- A `ℤ`-graded finite-dimensional spectral sequence preserving the grading `s ∈ ℤ`
with finite support `supp`. -/
structure GradedSpectralSequence where
  supp : Finset ℤ
  slice : ℤ → FiniteSpectralSequence
  outside_zero :
    ∀ s : ℤ, s ∉ supp →
      Module.finrank ℂ ((slice s).page 0).V = 0 ∧
      Module.finrank ℂ (slice s).eInf = 0

/-- Collapse of a `ℤ`-graded spectral sequence at `E^2` in every grading. -/
def GradedSpectralSequence.CollapsesAtE2 (gss : GradedSpectralSequence) : Prop :=
  ∀ s : ℤ, (gss.slice s).CollapsesAtE2

/-! ## Laurent Poincaré polynomials and `W^{\otimes n}` stabilization (Lemma 2.1) -/

/-- The Laurent Poincaré polynomial `∑ s, (f s : ℤ) * T^s` in `ℤ[T, T⁻¹]`. -/
noncomputable def poincarePoly (f : ℤ →₀ ℕ) : LaurentPolynomial ℤ :=
  f.sum fun s m => LaurentPolynomial.C (m : ℤ) * LaurentPolynomial.T s

/-- Stabilized graded dimension of `V ⊗ W^{\otimes n}` where `W = ℂ_0 ⊕ ℂ_{-1}`. -/
noncomputable def stabilizeGradDim : (ℤ →₀ ℕ) → ℕ → (ℤ →₀ ℕ)
  | f, 0 => f
  | f, n + 1 =>
    stabilizeGradDim f n +
      Finsupp.equivMapDomain (Equiv.addRight (-1 : ℤ)) (stabilizeGradDim f n)

/-- Total dimension of a finitely supported `ℤ`-graded dimension function. -/
def totalGradDim (f : ℤ →₀ ℕ) : ℕ :=
  f.sum fun _ m => m

/-! ## Exact triangles of finite-dimensional complex vector spaces (Lemma 3.3) -/

/-- An exact triangle `A → B → C → A` of finite-dimensional complex vector spaces. -/
structure ExactTriangle (A B C : Type)
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C] where
  f : A →ₗ[ℂ] B
  g : B →ₗ[ℂ] C
  h : C →ₗ[ℂ] A
  exact_fg : LinearMap.range f = LinearMap.ker g
  exact_gh : LinearMap.range g = LinearMap.ker h
  exact_hf : LinearMap.range h = LinearMap.ker f

/-! ## Admissibility, winding-copy separation, sign gauges, and area-filtered matrices (§4) -/

/-- The thin two-lobe periodic domain `P_j` on `k` pairwise disjoint translated annuli,
taking value `+1` on the positive lobe `(j, true)`, `-1` on the negative lobe `(j, false)`,
and `0` on all other annuli. -/
def thinLobeDomain {k : ℕ} (j : Fin k) (p : Fin k × Bool) : ℤ :=
  if p.1 = j then (if p.2 then 1 else -1) else 0

/-- A linear combination of the `k` disjoint thin two-lobe periodic domains. -/
def thinLobeCombination {k : ℕ} (c : Fin k → ℤ) (p : Fin k × Bool) : ℤ :=
  ∑ j : Fin k, c j * thinLobeDomain j p

/-- Primitive homological data on `F = H_1(Σ; ℤ) / ⟨α, β'⟩` (§4.2--§4.3):
only infinite order of `μ` in `F` and infinite order of `λ` in `F / ⟨μ⟩` are assumed;
dual rational linear functionals `φ_λ, φ_μ : F →+ ℚ` are constructed in Mathlib via
`Module.Baer ℤ ℚ` rather than taken as inputs. -/
structure WindingGroupData (X : Type) [Fintype X] (F : Type) [AddCommGroup F] where
  μ : F
  lam : F
  ε : ℤ
  hε : ε = 1 ∨ ε = -1
  hμ_inf : ∀ a : ℤ, a • μ = 0 → a = 0
  hlam_mod_μ_inf : ∀ b : ℤ, (∃ a : ℤ, b • lam = a • μ) → b = 0
  diff : X → X → F
  diff_self : ∀ x, diff x x = 0
  diff_add : ∀ x y z, diff x y + diff y z = diff x z

/-- Relative `Spin^c` equivalence of winding lifts `(x, i)` and `(y, j)` in `F / ⟨λ + ε n μ⟩`. -/
def WindingRelGroup {X : Type} [Fintype X] {F : Type} [AddCommGroup F]
    (W : WindingGroupData X F) (n : ℕ) (a b : X × ℕ) : Prop :=
  ∃ q : ℤ,
    W.diff a.1 b.1 + (W.ε * ((a.2 : ℤ) - (b.2 : ℤ))) • W.μ =
      q • (W.lam + (W.ε * (n : ℤ)) • W.μ)

/-- Canonical integer offset `shift x : ℤ` derived purely from the cocycle `W.diff` and
the old relative `Spin^c` class equivalence `oldClass x = oldClass y ↔ ∃ t : ℤ, W.diff x y = t • W.μ`
by choosing a representative in each nonempty old class (§4.3). -/
noncomputable def canonShift {OldGen OldClass F : Type} [Fintype OldGen] [AddCommGroup F]
    (W : WindingGroupData OldGen F) (oldClass : OldGen → OldClass)
    (hsame : ∀ x y : OldGen, oldClass x = oldClass y ↔ ∃ t : ℤ, W.diff x y = t • W.μ)
    (x : OldGen) : ℤ :=
  open Classical in
  let rep : OldGen := Classical.choose (⟨x, rfl⟩ : ∃ r : OldGen, oldClass r = oldClass x)
  have hrep : oldClass x = oldClass rep := (Classical.choose_spec (⟨x, rfl⟩ : ∃ r, oldClass r = oldClass x)).symm
  Classical.choose ((hsame x rep).mp hrep)

/-- Predicate characterizing a clean interior winding copy `(s, k)` at twist `n`:
every old generator `x` in old relative `Spin^c` class `s` has a valid lift index
`Int.toNat ((k : ℤ) - W.ε * shift x) < n`, these lifts form a complete `WindingRelGroup`
equivalence class among all winding lifts `OldGen × Fin n`, and no outside generator lands
in this relative `Spin^c` class (§4.3). -/
def IsCleanCopy {OldGen OldClass F NewSpinC OutsideGen : Type}
    [Fintype OldGen] [AddCommGroup F]
    (W : WindingGroupData OldGen F)
    (oldClass : OldGen → OldClass) (shift : OldGen → ℤ)
    (liftSpinC : OldGen × ℕ → NewSpinC)
    (outsideSpinC : OutsideGen → NewSpinC)
    (s : OldClass) (n k : ℕ) : Prop :=
  (∀ x : OldGen, oldClass x = s →
    0 ≤ (k : ℤ) - W.ε * shift x ∧ (k : ℤ) - W.ε * shift x < (n : ℤ)) ∧
  (∀ (x y : OldGen) (j : ℕ), oldClass x = s → j < n →
    WindingRelGroup W n (x, Int.toNat ((k : ℤ) - W.ε * shift x)) (y, j) →
    oldClass y = s ∧ (j : ℤ) = (k : ℤ) - W.ε * shift y) ∧
  (∀ (x : OldGen) (o : OutsideGen), oldClass x = s →
    outsideSpinC o ≠ liftSpinC (x, Int.toNat ((k : ℤ) - W.ε * shift x)))

/-- The finite set of clean interior copy indices `k ∈ [endBuf, n - endBuf)` for old class `s`
at twist `n`, discarding the fixed end buffer `endBuf` (matching §4.3). -/
noncomputable def cleanCopyFinset {OldGen OldClass F NewSpinC OutsideGen : Type}
    [Fintype OldGen] [AddCommGroup F]
    (W : WindingGroupData OldGen F)
    (oldClass : OldGen → OldClass) (shift : OldGen → ℤ)
    (liftSpinC : OldGen × ℕ → NewSpinC)
    (outsideSpinC : OutsideGen → NewSpinC)
    (endBuf : ℕ) (s : OldClass) (n : ℕ) : Finset ℕ :=
  open Classical in
  (Finset.Ico endBuf (n - endBuf)).filter (fun k =>
    IsCleanCopy W oldClass shift liftSpinC outsideSpinC s n k)

/-- Explicit subtype of unused new generators at twist `n`: every generator in the disjoint union
`(OldGen × Fin n) ⊕ OutsideGen` that does not lie in any clean interior copy in
`cleanCopyFinset ... endBuf` (§4.3). -/
def UnusedGen {OldGen OldClass F NewSpinC OutsideGen : Type}
    [Fintype OldGen] [AddCommGroup F]
    (W : WindingGroupData OldGen F)
    (oldClass : OldGen → OldClass) (shift : OldGen → ℤ)
    (liftSpinC : OldGen × ℕ → NewSpinC)
    (outsideSpinC : OutsideGen → NewSpinC)
    (endBuf : ℕ) (n : ℕ) : Type :=
  { p : (OldGen × Fin n) ⊕ OutsideGen //
      match p with
      | Sum.inl (x, i) =>
          ¬ ∃ k ∈ cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf (oldClass x) n,
              (i.1 : ℤ) = (k : ℤ) - W.ε * shift x
      | Sum.inr _ => True }

/-- Loop-trivial ratio of two coherent sign assignments on a connected diagram (§4.4). -/
structure SignRatioData (V : Type) where
  ratio : V → V → ℤˣ
  ratio_self : ∀ x, ratio x x = 1
  ratio_mul : ∀ x y z, ratio x y * ratio y z = ratio x z

/-- An upper-triangular integer matrix with `±1` diagonal entries on `Fin r`. -/
structure UnitDiagTriangularMatrix (r : ℕ) where
  M : Matrix (Fin r) (Fin r) ℤ
  upper : ∀ i j : Fin r, j < i → M i j = 0
  unit_diag : ∀ i : Fin r, M i i = 1 ∨ M i i = -1

/-- An integer matrix on an arbitrary finite generator set `S` filtered by a real area functional
`area : S → ℝ` with `±1` diagonal entries (§4.5), without assuming `S` is pre-sorted. -/
structure AreaFilteredMatrix (S : Type) [Fintype S] where
  M : Matrix S S ℤ
  area : S → ℝ
  filtered : ∀ i j : S, M i j ≠ 0 → i = j ∨ area i < area j
  unit_diag : ∀ i : S, M i i = 1 ∨ M i i = -1

/-- The complex linear map induced by base-changing an integer matrix on `S` to `ℂ`. -/
noncomputable def complexLinearOfIntMatrixOn {S : Type} [Fintype S] [DecidableEq S]
    (M : Matrix S S ℤ) : (S → ℂ) →ₗ[ℂ] (S → ℂ) :=
  Matrix.toLin' (M.map (Int.castRingHom ℂ))

/-- A signed triangle product between an old relative `Spin^c` summand `C` and a clean
interior winding copy `D`, permitted in either direction (`oldToNew` or `newToOld`, matching §4.4
with the auxiliary cycle `θ` always in the second slot as in `AM25` (32)--(33)):
supplies the auxiliary complex `C_aux` and element `θ` whose boundary is a sum of cancelling
opposite-sign bigon pairs (`hbdry`), a parity operator `P` and bilinear polygon product `μ`
satisfying the graded Leibniz identity `d (μ x y) = μ (d x) y + μ (P x) (d y)` (`hleib`),
and an unsorted `AreaFilteredMatrix` representing `x ↦ μ x θ` in the generator bases (`hmat`).
The `ChainMap` property is DERIVED in Lean from `hbdry` and `hleib`, not assumed. -/
inductive DirectedAreaFilteredChainMap (C D : FinDimComplex)
    (S : Type) [Fintype S] [DecidableEq S]
    (bC : C.V ≃ₗ[ℂ] (S → ℂ))
    (bD : D.V ≃ₗ[ℂ] (S → ℂ)) where
  | oldToNew (C_aux : FinDimComplex) (θ : C_aux.V)
      (k : ℕ) (τ σ : Fin k → ℤˣ) (v : Fin k → C_aux.V)
      (hbdry : C_aux.d θ =
        ∑ j : Fin k,
          ((((τ j : ℤ) * (σ j : ℤ)) • v j) + (((τ j : ℤ) * (-(σ j : ℤ))) • v j)))
      (P : C.V →ₗ[ℂ] C.V) (μ : C.V →ₗ[ℂ] C_aux.V →ₗ[ℂ] D.V)
      (hleib : ∀ x y, D.d (μ x y) = μ (C.d x) y + μ (P x) (C_aux.d y))
      (A : AreaFilteredMatrix S)
      (hmat : bD.toLinearMap.comp (LinearMap.flip μ θ) =
        (complexLinearOfIntMatrixOn A.M).comp bC.toLinearMap)
  | newToOld (C_aux : FinDimComplex) (θ : C_aux.V)
      (k : ℕ) (τ σ : Fin k → ℤˣ) (v : Fin k → C_aux.V)
      (hbdry : C_aux.d θ =
        ∑ j : Fin k,
          ((((τ j : ℤ) * (σ j : ℤ)) • v j) + (((τ j : ℤ) * (-(σ j : ℤ))) • v j)))
      (P : D.V →ₗ[ℂ] D.V) (μ : D.V →ₗ[ℂ] C_aux.V →ₗ[ℂ] C.V)
      (hleib : ∀ x y, C.d (μ x y) = μ (D.d x) y + μ (P x) (C_aux.d y))
      (A : AreaFilteredMatrix S)
      (hmat : bC.toLinearMap.comp (LinearMap.flip μ θ) =
        (complexLinearOfIntMatrixOn A.M).comp bD.toLinearMap)

/-- The finite-dimensional complex chain complex on `G → ℂ` with differential given by a
square-zero matrix `D : Matrix G G ℂ`. -/
noncomputable def matrixComplex {G : Type} [Fintype G] [DecidableEq G]
    (D : Matrix G G ℂ) (hD : D * D = 0) : FinDimComplex where
  V := G → ℂ
  d := Matrix.toLin' D
  d_sq := (Matrix.toLin'_mul D D).symm.trans ((congrArg Matrix.toLin' hD).trans (map_zero Matrix.toLin'))

/-- The restricted differential matrix `D|_P` on the subtype `{g : G // P g}`. -/
def restrictMatrix {G : Type} (D : Matrix G G ℂ) (P : G → Prop) :
    Matrix {g : G // P g} {g : G // P g} ℂ :=
  fun i j => D i.1 j.1

/-- If `D * D = 0` and `D` is block-diagonal with respect to `P`, then `D|_P * D|_P = 0`. -/
theorem restrictMatrix_sq {G : Type} [Fintype G]
    (D : Matrix G G ℂ) (hD : D * D = 0)
    (P : G → Prop) [DecidablePred P]
    (hP : ∀ g1 g2 : G, D g1 g2 ≠ 0 → (P g1 ↔ P g2)) :
    restrictMatrix D P * restrictMatrix D P = 0 := by
  ext i j
  simp only [Matrix.mul_apply, restrictMatrix, Matrix.zero_apply]
  have hzero : (D * D) i.1 j.1 = 0 := by rw [hD]; rfl
  rw [← hzero, Matrix.mul_apply]
  calc
    ∑ k : {g : G // P g}, D i.1 k.1 * D k.1 j.1
        = ∑ k ∈ Finset.univ.filter P, D i.1 k * D k j.1 :=
          (Finset.sum_subtype (Finset.univ.filter P) (by simp) (fun k => D i.1 k * D k j.1)).symm
    _ = ∑ k : G, D i.1 k * D k j.1 := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
          have hnotP : ¬ P k := by simpa using hk
          have hd0 : D i.1 k = 0 := by
            by_contra hne
            exact hnotP ((hP i.1 k hne).mp i.2)
          rw [hd0, zero_mul]

/-- The actual restricted subcomplex on `{g : G // P g} → ℂ` with restricted differential `D|_P`. -/
noncomputable def restrictComplex {G : Type} [Fintype G] [DecidableEq G]
    (D : Matrix G G ℂ) (hD : D * D = 0)
    (P : G → Prop) [DecidablePred P]
    (hP : ∀ g1 g2 : G, D g1 g2 ≠ 0 → (P g1 ↔ P g2)) : FinDimComplex :=
  matrixComplex (restrictMatrix D P) (restrictMatrix_sq D hD P hP)

/-- Individual `NewSpinC` label on the total generator set `(OldGen × Fin n) ⊕ OutsideGen`. -/
def genSpinC {OldGen NewSpinC OutsideGen : Type} {n : ℕ}
    (liftSpinC : OldGen × ℕ → NewSpinC) (outsideSpinC : OutsideGen → NewSpinC) :
    (OldGen × Fin n) ⊕ OutsideGen → NewSpinC
  | Sum.inl (x, i) => liftSpinC (x, i.1)
  | Sum.inr o => outsideSpinC o

/-- Membership of a new generator `g ∈ (OldGen × Fin n) ⊕ OutsideGen` in the clean copy `(s, k)`. -/
def inCleanCopy {OldGen OldClass F : Type} [Fintype OldGen] [AddCommGroup F]
    (W : WindingGroupData OldGen F) (oldClass : OldGen → OldClass) (shift : OldGen → ℤ)
    (s : OldClass) (n k : ℕ) : {OutsideGen : Type} → (OldGen × Fin n) ⊕ OutsideGen → Prop
  | _, Sum.inl (x, i) => oldClass x = s ∧ (i.1 : ℤ) = (k : ℤ) - W.ε * shift x
  | _, Sum.inr _ => False

instance instDecidableInCleanCopy {OldGen OldClass F OutsideGen : Type}
    [Fintype OldGen] [DecidableEq OldClass] [AddCommGroup F]
    (W : WindingGroupData OldGen F) (oldClass : OldGen → OldClass) (shift : OldGen → ℤ)
    (s : OldClass) (n k : ℕ) :
    DecidablePred (inCleanCopy (OutsideGen := OutsideGen) W oldClass shift s n k) := by
  intro g
  cases g with
  | inl xi =>
    cases xi with
    | mk x i =>
      change Decidable (oldClass x = s ∧ (i.1 : ℤ) = (k : ℤ) - W.ε * shift x)
      infer_instance
  | inr _ =>
    change Decidable False
    infer_instance

/-- Any `genSpinC`-homogeneous differential matrix on `(OldGen × Fin n) ⊕ OutsideGen` is
block-diagonal with respect to every clean copy `inCleanCopy s n k` (`n ≥ 2`). -/
theorem inCleanCopy_homog {OldGen OldClass F NewSpinC OutsideGen : Type}
    [Fintype OldGen] [AddCommGroup F]
    (W : WindingGroupData OldGen F) (oldClass : OldGen → OldClass) (shift : OldGen → ℤ)
    (liftSpinC : OldGen × ℕ → NewSpinC) (outsideSpinC : OutsideGen → NewSpinC)
    (endBuf s_n : ℕ) (s : OldClass) (k : ℕ)
    (_hn : 2 ≤ s_n)
    (hlift : ∀ a b : OldGen × ℕ, a.2 < s_n → b.2 < s_n →
      (liftSpinC a = liftSpinC b ↔ WindingRelGroup W s_n a b))
    (hk : k ∈ cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf s s_n)
    (D : Matrix ((OldGen × Fin s_n) ⊕ OutsideGen) ((OldGen × Fin s_n) ⊕ OutsideGen) ℂ)
    (hD_homog : ∀ g1 g2, D g1 g2 ≠ 0 →
      genSpinC liftSpinC outsideSpinC g1 = genSpinC liftSpinC outsideSpinC g2) :
    ∀ g1 g2, D g1 g2 ≠ 0 →
      (inCleanCopy W oldClass shift s s_n k g1 ↔ inCleanCopy W oldClass shift s s_n k g2) := by
  have hclean : IsCleanCopy W oldClass shift liftSpinC outsideSpinC s s_n k := by
    classical
    unfold cleanCopyFinset at hk
    exact (Finset.mem_filter.mp hk).2
  have hdir :
      ∀ g1 g2, genSpinC liftSpinC outsideSpinC g1 = genSpinC liftSpinC outsideSpinC g2 →
        inCleanCopy W oldClass shift s s_n k g1 → inCleanCopy W oldClass shift s s_n k g2 := by
    intro g1 g2 hEq h1
    cases g1 with
    | inr o => exact False.elim h1
    | inl xi =>
      rcases xi with ⟨x, i⟩
      rcases h1 with ⟨hx, hi⟩
      have hi_nat : i.1 = Int.toNat ((k : ℤ) - W.ε * shift x) := by
        have h0 : 0 ≤ (k : ℤ) - W.ε * shift x := (hclean.1 x hx).1
        omega
      cases g2 with
      | inr o =>
        have hbad : outsideSpinC o = liftSpinC (x, Int.toNat ((k : ℤ) - W.ε * shift x)) := by
          rw [← hi_nat]
          exact hEq.symm
        exact False.elim (hclean.2.2 x o hx hbad)
      | inl yj =>
        rcases yj with ⟨y, j⟩
        have hrel : WindingRelGroup W s_n (x, Int.toNat ((k : ℤ) - W.ε * shift x)) (y, j.1) := by
          rw [← hi_nat]
          exact (hlift (x, i.1) (y, j.1) i.2 j.2).mp hEq
        exact hclean.2.1 x y j.1 hx j.2 hrel
  intro g1 g2 hne
  have hEq := hD_homog g1 g2 hne
  exact ⟨hdir g1 g2 hEq, hdir g2 g1 hEq.symm⟩

/-- Canonical bijection between the restricted new copy generators `{g // inCleanCopy s n k g}`
and the old class generators `{x // oldClass x = s}`. -/
noncomputable def copyLiftEquiv {OldGen OldClass F NewSpinC OutsideGen : Type}
    [Fintype OldGen] [AddCommGroup F]
    (W : WindingGroupData OldGen F) (oldClass : OldGen → OldClass) (shift : OldGen → ℤ)
    (liftSpinC : OldGen × ℕ → NewSpinC) (outsideSpinC : OutsideGen → NewSpinC)
    (endBuf s_n : ℕ) (s : OldClass) (k : ℕ)
    (hk : k ∈ cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf s s_n) :
    {g : (OldGen × Fin s_n) ⊕ OutsideGen // inCleanCopy W oldClass shift s s_n k g} ≃
      {x : OldGen // oldClass x = s} where
  toFun g :=
    match g with
    | ⟨Sum.inl (x, _), h⟩ => ⟨x, h.1⟩
    | ⟨Sum.inr _, h⟩ => False.elim h
  invFun x :=
    have hclean : IsCleanCopy W oldClass shift liftSpinC outsideSpinC s s_n k := by
      classical
      unfold cleanCopyFinset at hk
      exact (Finset.mem_filter.mp hk).2
    have hbounds := hclean.1 x.1 x.2
    ⟨Sum.inl (x.1, ⟨Int.toNat ((k : ℤ) - W.ε * shift x.1), by omega⟩),
      ⟨x.2, by dsimp; omega⟩⟩
  left_inv g := by
    rcases g with ⟨g, hg⟩
    cases g with
    | inr o => exact False.elim hg
    | inl xi =>
      rcases xi with ⟨x, i⟩
      rcases hg with ⟨hx, hi⟩
      apply Subtype.ext
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and]
      apply Fin.ext
      dsimp
      omega
  right_inv x := by
    rcases x with ⟨x, hx⟩
    rfl

/-- Canonical `ℂ`-linear basis equivalence for the restricted new copy subcomplex. -/
noncomputable def copyBasisEquiv {OldGen OldClass F NewSpinC OutsideGen : Type}
    [Fintype OldGen] [AddCommGroup F]
    (W : WindingGroupData OldGen F) (oldClass : OldGen → OldClass) (shift : OldGen → ℤ)
    (liftSpinC : OldGen × ℕ → NewSpinC) (outsideSpinC : OutsideGen → NewSpinC)
    (endBuf s_n : ℕ) (s : OldClass) (k : ℕ)
    (hk : k ∈ cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf s s_n) :
    ({g : (OldGen × Fin s_n) ⊕ OutsideGen // inCleanCopy W oldClass shift s s_n k g} → ℂ) ≃ₗ[ℂ]
      ({x : OldGen // oldClass x = s} → ℂ) :=
  LinearEquiv.funCongrLeft ℂ ℂ
    (copyLiftEquiv W oldClass shift liftSpinC outsideSpinC endBuf s_n s k hk).symm

/-- Helper converting partition homogeneity `D g1 g2 ≠ 0 → part g1 = part g2` to block-diagonality
on each fiber `part g = b`. -/
theorem part_homog_iff {G Block : Type} (D : Matrix G G ℂ) (part : G → Block)
    (hpart : ∀ g1 g2 : G, D g1 g2 ≠ 0 → part g1 = part g2) (b : Block) :
    ∀ g1 g2 : G, D g1 g2 ≠ 0 → (part g1 = b ↔ part g2 = b) :=
  fun g1 g2 hne => (hpart g1 g2 hne) ▸ Iff.rfl

/-- The actual restricted old relative `Spin^c` subcomplex for class `s`. -/
noncomputable def oldBlockComplex {OldGen OldClass : Type}
    [Fintype OldGen] [DecidableEq OldGen] [DecidableEq OldClass]
    (oldClass : OldGen → OldClass)
    (oldDiff : Matrix OldGen OldGen ℂ) (hOldSq : oldDiff * oldDiff = 0)
    (hOldHomog : ∀ x y : OldGen, oldDiff x y ≠ 0 → oldClass x = oldClass y)
    (s : OldClass) : FinDimComplex :=
  restrictComplex oldDiff hOldSq (fun x => oldClass x = s)
    (fun x y hne => by rw [hOldHomog x y hne])

/-- The actual restricted new clean-copy subcomplex for `(s, k)` (`n ≥ 2`). -/
noncomputable def newCopyBlockComplex {OldGen OldClass F NewSpinC OutsideGen : Type}
    [Fintype OldGen] [DecidableEq OldGen] [DecidableEq OldClass] [AddCommGroup F]
    [Fintype OutsideGen] [DecidableEq OutsideGen]
    (W : WindingGroupData OldGen F) (oldClass : OldGen → OldClass) (shift : OldGen → ℤ)
    (liftSpinC : OldGen × ℕ → NewSpinC) (outsideSpinC : OutsideGen → NewSpinC)
    (endBuf s_n : ℕ) (hn : 2 ≤ s_n)
    (hlift : ∀ a b : OldGen × ℕ, a.2 < s_n → b.2 < s_n →
      (liftSpinC a = liftSpinC b ↔ WindingRelGroup W s_n a b))
    (newDiff : Matrix ((OldGen × Fin s_n) ⊕ OutsideGen) ((OldGen × Fin s_n) ⊕ OutsideGen) ℂ)
    (hNewSq : newDiff * newDiff = 0)
    (hNewHomog : ∀ g1 g2, newDiff g1 g2 ≠ 0 →
      genSpinC liftSpinC outsideSpinC g1 = genSpinC liftSpinC outsideSpinC g2)
    (s : OldClass) (k : ℕ)
    (hk : k ∈ cleanCopyFinset W oldClass shift liftSpinC outsideSpinC endBuf s s_n) :
    FinDimComplex :=
  restrictComplex newDiff hNewSq (inCleanCopy W oldClass shift s s_n k)
    (inCleanCopy_homog W oldClass shift liftSpinC outsideSpinC endBuf s_n s k hn hlift hk
      newDiff hNewHomog)

end KronheimerMrowkaFloerComparison
