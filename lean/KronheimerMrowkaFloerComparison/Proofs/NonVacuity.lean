-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KronheimerMrowkaFloerComparison.Defs.Core
public import KronheimerMrowkaFloerComparison.Defs.FloerInterface
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases

@[expose] public section

namespace KronheimerMrowkaFloerComparison

open scoped BigOperators TensorProduct

namespace NonVacuityModel

/-! ## Concrete finite-dimensional consistency model (non-vacuity witness) -/

/-- The zero-differential complex on `Fin d → ℂ`. -/
def zeroComplex (d : ℕ) : FinDimComplex where
  V := Fin d → ℂ
  d := 0
  d_sq := by ext; simp

/-- Explicit linear equivalence `(Fin d → ℂ) ≃ₗ[ℂ] (zeroComplex d).Homology`. -/
noncomputable def zeroComplexHomologyEquiv (d : ℕ) :
    (Fin d → ℂ) ≃ₗ[ℂ] (zeroComplex d).Homology where
  toFun := fun v => Submodule.Quotient.mk ⟨v, rfl⟩
  invFun :=
    Submodule.liftQ (zeroComplex d).boundaries (zeroComplex d).cycles.subtype (by
      rintro x ⟨v, hv⟩
      change x.1 = 0
      exact hv.symm)
  left_inv := fun _ => rfl
  right_inv := fun q => Quotient.inductionOn' q (fun _ => rfl)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- Explicit linear equivalence `(G → ℂ) ≃ₗ[ℂ] (matrixComplex (0 : Matrix G G ℂ) _).Homology`. -/
noncomputable def zeroMatrixHomologyEquiv (G : Type) [Fintype G] [DecidableEq G]
    (h0 : (0 : Matrix G G ℂ) * (0 : Matrix G G ℂ) = 0) :
    (G → ℂ) ≃ₗ[ℂ] (matrixComplex (0 : Matrix G G ℂ) h0).Homology where
  toFun := fun v => Submodule.Quotient.mk ⟨v, by change Matrix.toLin' 0 v = 0; simp⟩
  invFun :=
    Submodule.liftQ (matrixComplex (0 : Matrix G G ℂ) h0).boundaries
      (matrixComplex (0 : Matrix G G ℂ) h0).cycles.subtype (by
        rintro x ⟨v, hv⟩
        change x.1 = 0
        have hzero : Matrix.toLin' (0 : Matrix G G ℂ) v = 0 := by rw [map_zero]; rfl
        exact hv.symm.trans hzero)
  left_inv := fun _ => rfl
  right_inv := fun q => Quotient.inductionOn' q (fun _ => rfl)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- Bilinear product `(x, y) ↦ (y 0) • (e x)` for any linear equivalence `e : V1 ≃ₗ[ℂ] V2`. -/
def equivBilinear {V1 V2 : Type} [AddCommGroup V1] [Module ℂ V1] [AddCommGroup V2] [Module ℂ V2]
    (e : V1 ≃ₗ[ℂ] V2) : V1 →ₗ[ℂ] (Fin 1 → ℂ) →ₗ[ℂ] V2 where
  toFun := fun x =>
    { toFun := fun y => (y 0) • e x
      map_add' := fun y1 y2 => by simp [add_smul]
      map_smul' := fun c y => by simp [mul_smul] }
  map_add' := fun x1 x2 => by
    apply LinearMap.ext; intro y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, smul_add]
  map_smul' := fun c x => by
    apply LinearMap.ext; intro y
    change (y 0) • e (c • x) = c • ((y 0) • e x)
    rw [map_smul, smul_comm]

lemma restrictMatrix_zero {G : Type} (P : G → Prop) :
    restrictMatrix (0 : Matrix G G ℂ) P = 0 := rfl

/-- The identity matrix as an `AreaFilteredMatrix` on any finite type `S`. -/
def idAreaFiltered (S : Type) [Fintype S] [DecidableEq S] : AreaFilteredMatrix S where
  M := 1
  area := fun _ => 0
  filtered := fun i j hne => by
    by_cases h : i = j
    · exact Or.inl h
    · exfalso; exact hne (by simp [h])
  unit_diag := fun _ => Or.inl (by simp)

lemma complexLinearOfIntMatrixOn_one (S : Type) [Fintype S] [DecidableEq S] :
    complexLinearOfIntMatrixOn (1 : Matrix S S ℤ) = LinearMap.id := by
  unfold complexLinearOfIntMatrixOn
  have hmap : (1 : Matrix S S ℤ).map (Int.castRingHom ℂ) = (1 : Matrix S S ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [hmap, Matrix.toLin'_one]

/-- Constant spectral sequence concentrated on `Fin d → ℂ` with all differentials zero. -/
noncomputable def constSpectralSeq (d : ℕ) : FiniteSpectralSequence where
  page := fun _ => zeroComplex d
  next_iso := fun _ => ⟨zeroComplexHomologyEquiv d⟩
  eInf := Fin d → ℂ
  stabilizes := ⟨0, fun _ _ => rfl, ⟨LinearEquiv.refl ℂ (Fin d → ℂ)⟩⟩

/-- Concrete split short exact triangle
`(Fin (n * d) → ℂ) → (Fin ((n + 1) * d) → ℂ) → (Fin d → ℂ) → 0`. -/
def splitExactTriangle (n d : ℕ) :
    ExactTriangle (Fin (n * d) → ℂ) (Fin ((n + 1) * d) → ℂ) (Fin d → ℂ) where
  f :=
    { toFun := fun v i => if hi : i.1 < n * d then v ⟨i.1, hi⟩ else 0
      map_add' := fun v w => by
        ext i; by_cases hi : i.1 < n * d <;> simp [hi]
      map_smul' := fun c v => by
        ext i; by_cases hi : i.1 < n * d <;> simp [hi] }
  g :=
    { toFun := fun w j => w ⟨n * d + j.1, by
        have hj := j.2
        have hmul : (n + 1) * d = n * d + d := Nat.succ_mul n d
        omega⟩
      map_add' := fun _ _ => by ext j; rfl
      map_smul' := fun _ _ => by ext j; rfl }
  h := 0
  exact_fg := by
    ext w
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨v, rfl⟩
      ext j
      have hnot : ¬ (n * d + j.1 < n * d) := by omega
      simp [hnot]
    · intro hgw
      refine ⟨fun i => w ⟨i.1, by
        have hi := i.2
        have hmul : (n + 1) * d = n * d + d := Nat.succ_mul n d
        omega⟩, ?_⟩
      ext i
      by_cases hi : i.1 < n * d
      · simp [hi]
      · simp only [hi, ↓reduceDIte]
        have hi_lt := i.2
        have hmul : (n + 1) * d = n * d + d := Nat.succ_mul n d
        have hj_lt : i.1 - n * d < d := by omega
        have h0 := congrFun hgw ⟨i.1 - n * d, hj_lt⟩
        have heq : (⟨n * d + (i.1 - n * d), by omega⟩ : Fin ((n + 1) * d)) = i := by
          apply Fin.ext
          dsimp only
          omega
        rw [heq] at h0
        exact h0.symm
  exact_gh := by
    ext u
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.zero_apply, iff_true,
      LinearMap.coe_mk, AddHom.coe_mk]
    refine ⟨fun i => if hi : n * d ≤ i.1 then u ⟨i.1 - n * d, by
      have hi_lt := i.2
      have hmul : (n + 1) * d = n * d + d := Nat.succ_mul n d
      omega⟩ else 0, ?_⟩
    ext j
    have hge : n * d ≤ n * d + j.1 := Nat.le_add_right _ _
    simp only [hge, ↓reduceDIte]
    congr 1
    apply Fin.ext
    dsimp only
    omega
  exact_hf := by
    ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.zero_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨_, rfl⟩
      ext i
      by_cases hi : i.1 < n * d <;> simp [hi]
    · intro hv
      refine ⟨0, ?_⟩
      ext i
      have h0 := congrFun hv ⟨i.1, by
        have hi := i.2
        have hmul : (n + 1) * d = n * d + d := Nat.succ_mul n d
        omega⟩
      simpa [i.2] using h0.symm

/-- Concrete `SuturedFloerContext` with `Sutured := ℕ × ℕ` (`(dim, numComponents)`). -/
def modelCtx : SuturedFloerContext where
  Sutured := ℕ × ℕ
  Underlying := Unit
  underlying := fun _ => ()
  IsNonempty := fun M => 1 ≤ M.2
  IsConnected := fun M => M.2 = 1
  IsHandlebody := fun _ => True
  HasH2Zero := fun _ => True
  numComponents := fun M => M.2
  chiRPlus := fun M => (M.2 : ℤ)
  chiRMinus := fun M => (M.2 : ℤ)
  balanced := fun _ _ => rfl
  connected_iff := fun _ _ => Iff.rfl
  pos_components := fun _ h => h
  rev := fun M => M
  rev_involutive := fun _ => rfl
  rev_nonempty := fun _ h => h
  rev_connected := fun _ h => h
  rev_h2zero := fun _ h => h
  rev_handlebody := fun _ h => h
  SHI := fun M => Fin M.1 → ℂ
  SFH := fun M => Fin M.1 → ℂ

lemma modelCtx_iDim (M : modelCtx.Sutured) : modelCtx.iDim M = M.1 :=
  Module.finrank_fin_fun ℂ

lemma modelCtx_hDim (M : modelCtx.Sutured) : modelCtx.hDim M = M.1 :=
  Module.finrank_fin_fun ℂ

noncomputable def modelKnotIn : KnotS3AlexanderInput where
  KnotS3 := ℕ
  khiGradDim := fun d => Finsupp.single (0 : ℤ) d
  hfkGradDim := fun d => Finsupp.single (0 : ℤ) d
  blsy26_thm_1_6 := fun d => by
    refine ⟨0,
      { supp := {0}
        slice := fun s => constSpectralSeq (Finsupp.single (0 : ℤ) d s)
        outside_zero := fun s hs => by
          have hne : s ≠ 0 := by simpa using hs
          have h0 : Finsupp.single (0 : ℤ) d s = 0 := Finsupp.single_eq_of_ne hne
          constructor
          · change Module.finrank ℂ (Fin (Finsupp.single (0 : ℤ) d s) → ℂ) = 0
            rw [Module.finrank_fin_fun ℂ, h0]
          · change Module.finrank ℂ (Fin (Finsupp.single (0 : ℤ) d s) → ℂ) = 0
            rw [Module.finrank_fin_fun ℂ, h0] },
      fun s => by
        change Module.finrank ℂ (Fin (Finsupp.single (0 : ℤ) d s) → ℂ) = Finsupp.single (0 : ℤ) d s
        exact Module.finrank_fin_fun ℂ,
      fun s => by
        change Module.finrank ℂ (Fin (Finsupp.single (0 : ℤ) d s) → ℂ) = Finsupp.single (0 : ℤ) d s
        exact Module.finrank_fin_fun ℂ⟩
  jia26_thm_1_3 := fun _ => rfl

noncomputable def modelHbIn : HandlebodyBaseInput modelCtx modelKnotIn where
  PartialOpenBook := fun _ => Unit
  numBoundaryComponents := fun _ => 1
  pos_boundary := fun _ => le_rfl
  eo08_compatible_pob := fun _ _ _ _ => ⟨()⟩
  eo08_positive_stabilization := fun _ h => by omega
  SeifertSurface := fun _ => Unit
  seifertGenus := fun _ => 0
  seifertComplement := fun {K} _ => (K, 1)
  ContactOneHandleRel := fun M M' => M.1 = M'.1
  bs16b_juh06_one_handle_inv := fun {M M'} h => by
    rw [modelCtx_iDim M, modelCtx_iDim M', modelCtx_hDim M, modelCtx_hDim M']
    exact ⟨h, h⟩
  jz20_connected_binding_transfer := fun {H} _ _ => by
    refine ⟨H.1, (), 1, ![H, (H.1, 1)], rfl, rfl, fun i => ?_⟩
    fin_cases i
    rfl
  ly24_blsy26_shi_surface_decomp := fun K _ => by
    let d : ℕ := K
    change modelCtx.iDim (d, 1) = (Finsupp.single (0 : ℤ) d) 0
    rw [modelCtx_iDim (d, 1), Finsupp.single_eq_same]
  juh08_sfh_surface_decomp := fun K _ => by
    let d : ℕ := K
    change modelCtx.hDim (d, 1) = (Finsupp.single (0 : ℤ) d) 0
    rw [modelCtx_hDim (d, 1), Finsupp.single_eq_same]

theorem modelConnIn : ConnectedReductionInput modelCtx :=
  ⟨fun M _ _ h2 => by
    change 2 ≤ M.2 at h2
    refine ⟨(M.1, M.2 - 1), by change 1 ≤ M.2 - 1; omega, trivial, ?_, ?_, ?_, ?_, ?_⟩
    · change (M.2 - 1) + 1 = M.2; omega
    · change ((M.2 - 1 : ℕ) : ℤ) = (M.2 : ℤ) - 1; omega
    · change ((M.2 - 1 : ℕ) : ℤ) = (M.2 : ℤ) - 1; omega
    · exact (Module.finrank_fin_fun ℂ).trans (Module.finrank_fin_fun ℂ).symm
    · exact (Module.finrank_fin_fun ℂ).trans (Module.finrank_fin_fun ℂ).symm⟩

noncomputable def subsingletonLinearEquiv (A B : Type)
    [AddCommGroup A] [Module ℚ A] [Subsingleton A]
    [AddCommGroup B] [Module ℚ B] [Subsingleton B] :
    A ≃ₗ[ℚ] B where
  toFun := fun _ => 0
  invFun := fun _ => 0
  left_inv := fun _ => Subsingleton.elim _ _
  right_inv := fun _ => Subsingleton.elim _ _
  map_add' := fun _ _ => Subsingleton.elim _ _
  map_smul' := fun _ _ => Subsingleton.elim _ _

noncomputable def modelDrill : VerticalDrillingInput modelCtx where
  numBoundaryComps := fun _ => 1
  pos_boundary_comps := fun _ _ _ => le_rfl
  H2Int := fun _ => PUnit.{1}
  h2zero_iff_subsingleton := fun _ => ⟨fun _ => inferInstance, fun _ => trivial⟩
  boundary_les_surj_data := fun _ _ _ => by
    refine ⟨
      { toFun := fun z _ => z
        map_zero' := rfl
        map_add' := fun _ _ => rfl },
      0,
      fun y _ => ⟨y 0, funext fun i => by fin_cases i; rfl⟩⟩
  VerticalTangle := fun _ _ => Unit
  tangle_rev := fun _ => ()
  handle_decomp_vertical_tangle := fun _ _ _ _ => ⟨0, ⟨()⟩⟩
  partialExterior := fun {M _} _ _ => M
  partialExterior_empty := fun _ => rfl
  full_exterior_handlebody := fun _ => trivial
  H3Rel := fun _ _ _ => PUnit.{1}
  excision_h3_zero := fun _ _ _ _ => inferInstance
  pair_les_h2_exact := fun _ _ _ _ =>
    ⟨AddMonoidHom.id PUnit.{1}, AddMonoidHom.id PUnit.{1}, fun x _ => ⟨x, rfl⟩⟩
  H1RelQ := fun _ _ => PUnit.{1}
  arcClassQ := fun _ _ _ _ => ()
  poincare_lefschetz_uct_q := fun _ _ => by
    have : Subsingleton (TensorProduct ℤ ℚ PUnit.{1}) := by
      refine ⟨fun x y => ?_⟩
      have hx : ∀ z : TensorProduct ℤ ℚ PUnit.{1}, z = 0 := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul q u =>
          have hu : u = (0 : PUnit.{1}) := Subsingleton.elim u 0
          rw [hu, TensorProduct.tmul_zero]
        | add a b ha hb => rw [ha, hb, add_zero]
      rw [hx x, hx y]
    have : Subsingleton (Module.Dual ℚ (TensorProduct ℤ ℚ PUnit.{1})) := by
      refine ⟨fun f g => ?_⟩
      ext x
      rw [Subsingleton.elim x 0, map_zero, map_zero]
    exact ⟨subsingletonLinearEquiv PUnit.{1} (Module.Dual ℚ (TensorProduct ℤ ℚ PUnit.{1}))⟩

def modelShiIn : InstantonSlopeInput modelCtx modelDrill where
  twistedManifold := fun {M _} _ _ _ _ n => (n * M.1, 1)
  twisted_nonempty := fun _ _ _ _ _ => le_rfl
  twisted_connected := fun _ _ _ _ _ => rfl
  twisted_underlying_h2 := fun _ _ _ _ _ => ⟨AddEquiv.refl PUnit.{1}⟩
  twisted_remaining_tangle := fun _ _ _ _ _ => ⟨(), rfl⟩
  ly24_exact_triangle := fun {M _} _ _ _ _ _ =>
    ⟨0, fun n => splitExactTriangle n M.1, fun _ _ => rfl⟩

/-- Concrete `WindingGroupData (Fin d) (ℤ × ℤ)` with `μ = (1, 0)`, `lam = (0, 1)`, `ε = 1`,
and `diff x y = (0, x - y)` so every generator lies in its own old class. -/
def modelWinding (d : ℕ) : WindingGroupData (Fin d) (ℤ × ℤ) where
  μ := (1, 0)
  lam := (0, 1)
  ε := 1
  hε := Or.inl rfl
  hμ_inf := fun a ha => by
    have h1 := congrArg Prod.fst ha
    simpa using h1
  hlam_mod_μ_inf := fun b ⟨a, hab⟩ => by
    have h2 := congrArg Prod.snd hab
    simpa using h2
  diff := fun x y => (0, (x.1 : ℤ) - (y.1 : ℤ))
  diff_self := fun x => by simp
  diff_add := fun x y z => by
    apply Prod.ext
    · rfl
    · dsimp; ring

lemma modelWinding_same_iff (d : ℕ) (x y : Fin d) :
    id x = id y ↔ ∃ t : ℤ, (modelWinding d).diff x y = t • (modelWinding d).μ := by
  constructor
  · intro h
    subst h
    exact ⟨0, by simp [modelWinding]⟩
  · rintro ⟨t, ht⟩
    have h2 := congrArg Prod.snd ht
    simp only [modelWinding, Prod.smul_snd, smul_eq_mul, mul_zero] at h2
    change x = y
    exact Fin.ext (by omega)

/-- In `modelWinding d`, `liftSpinC n` into `(ℤ × ℤ) ⧸ zmultiples (n, 1)` matches `WindingRelGroup`. -/
def modelLiftSpinC (d n : ℕ) (p : Fin d × ℕ) :
    (ℤ × ℤ) ⧸ AddSubgroup.zmultiples ((n : ℤ), (1 : ℤ)) :=
  QuotientAddGroup.mk ((p.2 : ℤ), (p.1.1 : ℤ))

lemma modelLiftSpinC_eq_iff (d n : ℕ) (a b : Fin d × ℕ) :
    modelLiftSpinC d n a = modelLiftSpinC d n b ↔ WindingRelGroup (modelWinding d) n a b := by
  unfold modelLiftSpinC WindingRelGroup
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    have h1 := congrArg Prod.fst hq
    have h2 := congrArg Prod.snd hq
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
      smul_eq_mul] at h1 h2
    apply Prod.ext <;> simp only [modelWinding, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, zero_add, add_zero, one_mul] <;> linarith
  · rintro ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    have h1 := congrArg Prod.fst hq
    have h2 := congrArg Prod.snd hq
    simp only [modelWinding, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, mul_one, mul_zero, zero_add, add_zero, one_mul] at h1 h2
    apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Prod.fst_neg, Prod.snd_neg, smul_eq_mul] <;> linarith

/-- Index bijection `(Fin d × Fin n) ⊕ PEmpty ≃ Fin (n * d)`. -/
def newGenIndexEquiv (d n : ℕ) : ((Fin d × Fin n) ⊕ PEmpty.{1}) ≃ Fin (n * d) :=
  (Equiv.sumEmpty (Fin d × Fin n) PEmpty.{1}).trans
    ((Equiv.prodComm (Fin d) (Fin n)).trans finProdFinEquiv)

/-- Helper building the `DirectedAreaFilteredChainMap` for `modelSfhIn` at plain `d : ℕ`. -/
noncomputable def modelDirectedAreaMap (d n k : ℕ) (s : Fin d) (hn : 2 ≤ n)
    (hk : k ∈ cleanCopyFinset (modelWinding d) id
      (canonShift (modelWinding d) id (modelWinding_same_iff d))
      (modelLiftSpinC d n) (PEmpty.elim : PEmpty.{1} → _) 0 s n) :
    DirectedAreaFilteredChainMap
      (oldBlockComplex id (0 : Matrix (Fin d) (Fin d) ℂ) (by simp)
        (fun _ _ h => absurd rfl h) s)
      (newCopyBlockComplex (modelWinding d) id
        (canonShift (modelWinding d) id (modelWinding_same_iff d))
        (modelLiftSpinC d n) (PEmpty.elim : PEmpty.{1} → _) 0 n hn
        (fun a b _ _ => modelLiftSpinC_eq_iff d n a b)
        (0 : Matrix ((Fin d × Fin n) ⊕ PEmpty.{1}) ((Fin d × Fin n) ⊕ PEmpty.{1}) ℂ)
        (by simp) (fun _ _ h => absurd rfl h) s k hk)
      {x : Fin d // id x = s}
      (LinearEquiv.refl ℂ _)
      (copyBasisEquiv (modelWinding d) id
        (canonShift (modelWinding d) id (modelWinding_same_iff d))
        (modelLiftSpinC d n) (PEmpty.elim : PEmpty.{1} → _) 0 n s k hk) := by
  let bD := copyBasisEquiv (modelWinding d) id
    (canonShift (modelWinding d) id (modelWinding_same_iff d))
    (modelLiftSpinC d n) (PEmpty.elim : PEmpty.{1} → _) 0 n s k hk
  refine DirectedAreaFilteredChainMap.oldToNew
    (zeroComplex 1) (fun _ => (1 : ℂ)) 0 Fin.elim0 Fin.elim0 Fin.elim0
    (by simp only [Finset.univ_eq_empty, Finset.sum_empty]; rfl)
    LinearMap.id (equivBilinear bD.symm) ?_ (idAreaFiltered {x : Fin d // id x = s}) ?_
  · intro x y
    let x' : {x : Fin d // id x = s} → ℂ := x
    let y' : Fin 1 → ℂ := y
    change Matrix.toLin' (restrictMatrix 0 _) (equivBilinear bD.symm x' y') =
      equivBilinear bD.symm (Matrix.toLin' (restrictMatrix 0 _) x') y' +
      equivBilinear bD.symm x' 0
    rw [restrictMatrix_zero, restrictMatrix_zero, map_zero, map_zero]
    change 0 = equivBilinear bD.symm 0 y' + equivBilinear bD.symm x' 0
    rw [map_zero, LinearMap.zero_apply, map_zero, add_zero]
  · apply LinearMap.ext; intro x; ext i
    let x' : {x : Fin d // id x = s} → ℂ := x
    change bD ((1 : ℂ) • bD.symm x') i =
      (complexLinearOfIntMatrixOn (1 : Matrix _ _ ℤ)) x' i
    rw [one_smul, bD.apply_symm_apply, complexLinearOfIntMatrixOn_one]
    rfl

noncomputable def modelSfhIn : SignedSFHSlopeInput modelCtx modelDrill modelShiIn where
  sfh_slope_data := fun {M _} _ _ _ _ =>
    { dualManifold := M
      dual_hDim := rfl
      OldGen := Fin M.1
      OldClass := Fin M.1
      oldClass := id
      oldClass_surj := Function.surjective_id
      F := ℤ × ℤ
      W := modelWinding M.1
      same_class_iff := modelWinding_same_iff M.1
      oldDiff := 0
      oldDiff_sq := by simp
      oldDiff_homog := fun _ _ h => absurd rfl h
      old_sfh_equiv := ⟨zeroMatrixHomologyEquiv (Fin M.1) (by simp)⟩
      NewSpinC := fun n => (ℤ × ℤ) ⧸ AddSubgroup.zmultiples ((n : ℤ), (1 : ℤ))
      liftSpinC := fun n => modelLiftSpinC M.1 n
      liftSpinC_eq_iff := fun n a b _ _ _ => modelLiftSpinC_eq_iff M.1 n a b
      OutsidePool := PEmpty.{1}
      OutsideGen := fun _ => PEmpty.{1}
      outsideEmbed := fun _ => id
      outsideEmbed_inj := fun _ => Function.injective_id
      outsideSpinC := fun _ => PEmpty.elim
      endBuf := 0
      newDiff := fun _ => 0
      newDiff_sq := fun _ => by simp
      newDiff_homog := fun _ _ _ h => absurd rfl h
      new_sfh_equiv := fun n _ =>
        ⟨(LinearEquiv.funCongrLeft ℂ ℂ (newGenIndexEquiv M.1 n)).trans
          (zeroMatrixHomologyEquiv ((Fin M.1 × Fin n) ⊕ PEmpty.{1}) (by simp))⟩
      directedAreaMap := fun s n k hn hk => modelDirectedAreaMap M.1 n k s hn hk }

theorem modelJiaIn : JiaSpectralSequenceInput modelCtx :=
  ⟨fun M _ _ =>
    ⟨constSpectralSeq M.1,
      ⟨LinearEquiv.refl ℂ (Fin M.1 → ℂ)⟩,
      ⟨LinearEquiv.refl ℂ (Fin M.1 → ℂ)⟩⟩⟩

def punitHomEquiv : PUnit.{1} ≃+ (PUnit.{1} →+ ℤ) where
  toFun := fun _ => 0
  invFun := fun _ => ()
  left_inv := fun _ => rfl
  right_inv := fun f => by
    ext x
    have hx : x = (0 : PUnit.{1}) := rfl
    change 0 = f x
    rw [hx, map_zero]
  map_add' := fun _ _ => by ext; rfl

def modelQhs : QHS3AndKnotInput modelCtx modelDrill where
  QHS3 := Unit
  H1Y := fun _ => PUnit.{1}
  Y1 := fun _ => (1, 1)
  Y1_nonempty := fun _ => le_rfl
  Y1_h2_iso := fun _ => ⟨punitHomEquiv⟩
  Isharp := fun _ => Fin 1 → ℂ
  HFhat := fun _ => Fin 1 → ℂ
  isharp_iso_shi := fun _ => ⟨LinearEquiv.refl ℂ (Fin 1 → ℂ)⟩
  hfhat_iso_sfh := fun _ => ⟨LinearEquiv.refl ℂ (Fin 1 → ℂ)⟩
  KnotIn := fun _ => Unit
  H1RelYK := fun _ _ => PUnit.{1}
  H0RedK := fun _ _ => PUnit.{1}
  h0_red_zero := fun _ _ => inferInstance
  h1_pair_les_exact := fun _ _ =>
    ⟨AddMonoidHom.id PUnit.{1}, AddMonoidHom.id PUnit.{1}, fun y _ => ⟨y, rfl⟩⟩
  YK := fun _ _ => (1, 1)
  YK_nonempty := fun _ _ => le_rfl
  YK_h2_iso := fun _ _ => ⟨punitHomEquiv⟩
  KHI := fun _ _ => Fin 1 → ℂ
  HFKhat := fun _ _ => Fin 1 → ℂ
  khi_iso_shi := fun _ _ => ⟨LinearEquiv.refl ℂ (Fin 1 → ℂ)⟩
  hfk_iso_sfh := fun _ _ => ⟨LinearEquiv.refl ℂ (Fin 1 → ℂ)⟩

end NonVacuityModel

open NonVacuityModel in
/-- Proof of `nonvacuity_interface_models`. -/
theorem nonvacuity_interface_models_proof :
    ∃ (ctx : SuturedFloerContext)
      (knotIn : KnotS3AlexanderInput)
      (_hbIn : HandlebodyBaseInput ctx knotIn)
      (_connIn : ConnectedReductionInput ctx)
      (drill : VerticalDrillingInput ctx)
      (shiIn : InstantonSlopeInput ctx drill)
      (_sfhIn : SignedSFHSlopeInput ctx drill shiIn)
      (_jiaIn : JiaSpectralSequenceInput ctx)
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
              DirectedAreaFilteredChainMap C C (Fin 1) b b))) := by
  refine ⟨modelCtx, modelKnotIn, modelHbIn, modelConnIn, modelDrill, modelShiIn, modelSfhIn,
    modelJiaIn, modelQhs, (), (), (1, 2), (1, 1), le_rfl, rfl, trivial, (), ?_⟩
  refine ⟨le_rfl, trivial, le_rfl, trivial, ?_, ?_, by change 1 ≤ 2; omega, trivial, rfl, ?_, ?_, ?_⟩
  · exact Module.finrank_fin_fun ℂ
  · exact Module.finrank_fin_fun ℂ
  · exact modelCtx_iDim (1, 1)
  · intro n
    have h1 : modelCtx.iDim (n * 1, 1) = n * 1 := Module.finrank_fin_fun ℂ
    change modelCtx.iDim (n * 1, 1) = n
    rw [h1]
    omega
  · refine ⟨zeroComplex 1, LinearEquiv.refl ℂ (Fin 1 → ℂ), ?_, ?_⟩
    · refine ⟨zeroComplex 1, (fun _ => (1 : ℂ)), 0, Fin.elim0, Fin.elim0, Fin.elim0,
        by simp only [Finset.univ_eq_empty, Finset.sum_empty]; rfl,
        LinearMap.id, equivBilinear (LinearEquiv.refl ℂ (Fin 1 → ℂ)),
        fun x y => by
          let x' : Fin 1 → ℂ := x
          let y' : Fin 1 → ℂ := y
          change (0 : Fin 1 → ℂ) =
            equivBilinear (LinearEquiv.refl ℂ (Fin 1 → ℂ)) 0 y' +
            equivBilinear (LinearEquiv.refl ℂ (Fin 1 → ℂ)) x' 0
          rw [map_zero, LinearMap.zero_apply, map_zero, add_zero],
        idAreaFiltered (Fin 1), ?_, rfl⟩
      apply LinearMap.ext; intro x; ext i
      change equivBilinear (LinearEquiv.refl ℂ (Fin 1 → ℂ)) x (fun _ => (1 : ℂ)) i =
        (complexLinearOfIntMatrixOn (1 : Matrix (Fin 1) (Fin 1) ℤ)) x i
      rw [complexLinearOfIntMatrixOn_one]
      show (1 : ℂ) * x i = x i
      exact one_mul _
    · refine ⟨zeroComplex 1, (fun _ => (1 : ℂ)), 0, Fin.elim0, Fin.elim0, Fin.elim0,
        by simp only [Finset.univ_eq_empty, Finset.sum_empty]; rfl,
        LinearMap.id, equivBilinear (LinearEquiv.refl ℂ (Fin 1 → ℂ)),
        fun x y => by
          let x' : Fin 1 → ℂ := x
          let y' : Fin 1 → ℂ := y
          change (0 : Fin 1 → ℂ) =
            equivBilinear (LinearEquiv.refl ℂ (Fin 1 → ℂ)) 0 y' +
            equivBilinear (LinearEquiv.refl ℂ (Fin 1 → ℂ)) x' 0
          rw [map_zero, LinearMap.zero_apply, map_zero, add_zero],
        idAreaFiltered (Fin 1), ?_, rfl⟩
      apply LinearMap.ext; intro x; ext i
      change equivBilinear (LinearEquiv.refl ℂ (Fin 1 → ℂ)) x (fun _ => (1 : ℂ)) i =
        (complexLinearOfIntMatrixOn (1 : Matrix (Fin 1) (Fin 1) ℤ)) x i
      rw [complexLinearOfIntMatrixOn_one]
      show (1 : ℂ) * x i = x i
      exact one_mul _

end KronheimerMrowkaFloerComparison
