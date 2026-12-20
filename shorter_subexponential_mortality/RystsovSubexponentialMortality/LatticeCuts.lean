module

public import RystsovSubexponentialMortality.Defs
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

set_option autoImplicit false

/-!
# Canonical Lattice Cuts and Covolume Foundations

This module formalizes **Lemma 4 (`lem:cut`)** and the reusable Euclidean lattice covolume,
projection, dual lattice, submodularity, and exterior-power singular value lemmas needed across
`RystsovSubexponentialMortality`.

## Main Exports (Frozen Public Signatures)
- `lemma_cut_minimizer`
- `lemma_cut_proj_stable`
- `lemma_cut_dual_stable`
- `lemma_cut_singular_values`

## Reusable Foundations
- `discrete_exists_zBasis`, `latticeDet_eq_of_basis`, `latticeDet_bot`, `latticeDet_pos`,
  `latticeDet_scaleLattice`, `latticeDet_map_isometry`, `latticeDet_le_of_le_same_span`
- `projLattice_discrete_of_rational`, `dualLattice_discrete`, `dualLattice_dualLattice`,
  `latticeDet_dualLattice`, `latticeDet_eq_mul_proj`, `dualLattice_projLattice_eq`
- `latticeDet_sup_mul_inf_le`, `norm_exteriorPower_map_le_prod_singularValues`,
  `exteriorPower_opNorm_eq_prod_singularValues`
-/

set_option autoImplicit false

namespace RystsovSubexponentialMortality

open scoped InnerProductSpace RealInnerProductSpace Matrix

section DiscreteAndBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Any sublattice of a discrete `ℤ`-submodule is discrete. -/
lemma discreteTopology_of_le {Γ L : Submodule ℤ E} [hL : DiscreteTopology L] (hΓ : Γ ≤ L) :
    DiscreteTopology Γ := by
  let f : Γ → L := fun x => ⟨x.1, hΓ x.2⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk continuous_subtypeVal _
  have hf_inj : Function.Injective f := fun x y hxy =>
    Subtype.ext (congrArg (fun u : L => (u : E)) hxy)
  exact DiscreteTopology.of_continuous_injective hf_cont hf_inj

/-- Pullback of a discrete `ℤ`-submodule `L` into its real span `latticeSpan L`. -/
noncomputable def spanComap (L : Submodule ℤ E) : Submodule ℤ (latticeSpan L) :=
  L.comap ((latticeSpan L).subtype.restrictScalars ℤ)

lemma spanComap_discrete (L : Submodule ℤ E) [DiscreteTopology L] :
    DiscreteTopology (spanComap L) := by
  refine DiscreteTopology.preimage_of_continuous_injective (L : Set E) ?_
    (Submodule.subtype_injective _)
  exact LinearMap.continuous_of_finiteDimensional (latticeSpan L).subtype

noncomputable def spanComapEquiv (L : Submodule ℤ E) :
    spanComap L ≃ₗ[ℤ] L where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, Submodule.subset_span x.2⟩, by simp [spanComap]⟩
  left_inv x := by ext; rfl
  right_inv x := by ext; rfl
  map_add' x y := by ext; rfl
  map_smul' c x := by ext; rfl

lemma spanComap_isZLattice (L : Submodule ℤ E) [DiscreteTopology L] :
    @IsZLattice ℝ _ (latticeSpan L) _ _ (spanComap L) (spanComap_discrete L) := by
  have : DiscreteTopology (spanComap L) := spanComap_discrete L
  refine ⟨?_⟩
  apply LinearMap.map_injective (Submodule.ker_subtype (latticeSpan L))
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
  have himg : (latticeSpan L).subtype '' (spanComap L : Set (spanComap L |> fun _ => latticeSpan L)) = (L : Set E) := by
    ext x
    simp only [Set.mem_image, SetLike.mem_coe, spanComap, Submodule.mem_comap,
      LinearMap.coe_restrictScalars, Submodule.coe_subtype, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨Submodule.subset_span hx, hx⟩⟩
  rw [himg]
  rfl

/-- Every discrete `ℤ`-submodule `L` has a `ℤ`-basis indexed by `Fin (latticeRank L)`. -/
theorem discrete_exists_zBasis (L : Submodule ℤ E) [DiscreteTopology L] :
    Nonempty (Module.Basis (Fin (latticeRank L)) ℤ L) := by
  classical
  have : DiscreteTopology (spanComap L) := spanComap_discrete L
  have : IsZLattice ℝ (spanComap L) := spanComap_isZLattice L
  have : Module.Free ℤ (spanComap L) := ZLattice.module_free ℝ (spanComap L)
  have : Module.Finite ℤ (spanComap L) := ZLattice.module_finite ℝ (spanComap L)
  have hrank : Module.finrank ℤ (spanComap L) = latticeRank L := by
    simpa [latticeRank] using ZLattice.rank ℝ (spanComap L)
  let b₀ := Module.Free.chooseBasis ℤ (spanComap L)
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (spanComap L)) = latticeRank L := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hrank]
  let b₁ : Module.Basis (Fin (latticeRank L)) ℤ (spanComap L) :=
    b₀.reindex (Fintype.equivFinOfCardEq hcard)
  exact ⟨b₁.map (spanComapEquiv L)⟩

/-- Convert a `ℤ`-basis `b : Module.Basis (Fin k) ℤ L` into an `ℝ`-basis of `latticeSpan L`. -/
noncomputable def zBasisToRealBasis {L : Submodule ℤ E} [DiscreteTopology L] {k : ℕ}
    (b : Module.Basis (Fin k) ℤ L) : Module.Basis (Fin k) ℝ (latticeSpan L) :=
  letI : DiscreteTopology (spanComap L) := spanComap_discrete L
  letI : IsZLattice ℝ (spanComap L) := spanComap_isZLattice L
  (b.map (spanComapEquiv L).symm).ofZLatticeBasis ℝ (spanComap L)

@[simp]
lemma zBasisToRealBasis_coe {L : Submodule ℤ E} [DiscreteTopology L] {k : ℕ}
    (b : Module.Basis (Fin k) ℤ L) (i : Fin k) :
    ((zBasisToRealBasis b i : latticeSpan L) : E) = (b i : E) := by
  simp [zBasisToRealBasis, spanComapEquiv]

lemma linearIndependent_of_zBasis {L : Submodule ℤ E} [DiscreteTopology L] {k : ℕ}
    (b : Module.Basis (Fin k) ℤ L) :
    LinearIndependent ℝ (fun i : Fin k => (b i : E)) := by
  have hli := (zBasisToRealBasis b).linearIndependent
  have hli' := hli.map' (latticeSpan L).subtype (Submodule.ker_subtype _)
  simpa [Function.comp_def, zBasisToRealBasis_coe] using hli'

lemma latticeRank_eq_of_zBasis {L : Submodule ℤ E} [DiscreteTopology L] {k : ℕ}
    (b : Module.Basis (Fin k) ℤ L) :
    latticeRank L = k := by
  simpa [latticeRank] using Module.finrank_eq_card_basis (zBasisToRealBasis b)

lemma latticeDet_eq_of_basis_card {L : Submodule ℤ E} [DiscreteTopology L] {k : ℕ}
    (b : Module.Basis (Fin k) ℤ L) :
    latticeDet L = Real.sqrt (Matrix.gram ℝ (fun i => (b i : E))).det := by
  classical
  have hk : k = latticeRank L := (latticeRank_eq_of_zBasis b).symm
  let b' : Module.Basis (Fin (latticeRank L)) ℤ L := b.reindex (Fin.castOrderIso hk).toEquiv
  have hex : ∃ _ : Module.Basis (Fin (latticeRank L)) ℤ L, True := ⟨b', trivial⟩
  rw [latticeDet, dite_eq_left hex]
  set b₀ := hex.choose
  let M : Matrix (Fin (latticeRank L)) (Fin (latticeRank L)) ℤ := b₀.toMatrix b'
  let M' : Matrix (Fin (latticeRank L)) (Fin (latticeRank L)) ℤ := b'.toMatrix b₀
  have hMM' : M * M' = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b₀ b'
  have hdet_mul : M.det * M'.det = 1 := by
    rw [← Matrix.det_mul, hMM', Matrix.det_one]
  have hdet_unit : IsUnit M.det := isUnit_iff_exists_inv.mpr ⟨M'.det, hdet_mul⟩
  have hdet_sq : ((M.det : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hdet_unit with h | h <;> simp [h]
  let MR : Matrix (Fin (latticeRank L)) (Fin (latticeRank L)) ℝ := M.map Int.cast
  have hMR_det : MR.det = (M.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det M).symm
  have hv_eq : ∀ j : Fin (latticeRank L),
      (b' j : E) = ∑ i : Fin (latticeRank L), MR i j • (b₀ i : E) := by
    intro j
    have hb : b' j = ∑ i : Fin (latticeRank L), M i j • b₀ i := by
      simp [M, Module.Basis.toMatrix_apply]
    have hcoe := congrArg (fun x : L => (x : E)) hb
    simp only [Submodule.coe_sum, SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ] at hcoe
    simpa [MR] using hcoe
  have hgram : Matrix.gram ℝ (fun i => (b' i : E)) =
      MRᵀ * Matrix.gram ℝ (fun i => (b₀ i : E)) * MR := by
    ext i j
    simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hv_eq i, hv_eq j, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hdet_eq : (Matrix.gram ℝ (fun i => (b' i : E))).det =
      (Matrix.gram ℝ (fun i => (b₀ i : E))).det := by
    rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hMR_det]
    calc ((M.det : ℝ) * (Matrix.gram ℝ (fun i => (b₀ i : E))).det * (M.det : ℝ))
        = (M.det : ℝ) ^ 2 * (Matrix.gram ℝ (fun i => (b₀ i : E))).det := by ring
      _ = (Matrix.gram ℝ (fun i => (b₀ i : E))).det := by rw [hdet_sq, one_mul]
  let eCast : Fin (latticeRank L) ≃ Fin k := (Fin.castOrderIso hk).toEquiv.symm
  have hsub : Matrix.gram ℝ (fun i => (b' i : E)) =
      (Matrix.gram ℝ (fun i => (b i : E))).submatrix eCast eCast := by
    ext i j
    simp [b', eCast, Matrix.gram_apply]
  have hdet_cast : (Matrix.gram ℝ (fun i => (b' i : E))).det =
      (Matrix.gram ℝ (fun i => (b i : E))).det := by
    rw [hsub, Matrix.det_submatrix_equiv_self]
  rw [← hdet_cast, hdet_eq]

/-- `latticeDet L` equals `√(det (gram ℝ b))` for **any** `ℤ`-basis `b` of `L`. -/
theorem latticeDet_eq_of_basis {L : Submodule ℤ E} [DiscreteTopology L]
    (b : Module.Basis (Fin (latticeRank L)) ℤ L) :
    latticeDet L = Real.sqrt (Matrix.gram ℝ (fun i => (b i : E))).det :=
  latticeDet_eq_of_basis_card b

lemma latticeDet_nonneg (L : Submodule ℤ E) : 0 ≤ latticeDet L := by
  classical
  unfold latticeDet
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

theorem latticeDet_pos (L : Submodule ℤ E) [DiscreteTopology L] : 0 < latticeDet L := by
  obtain ⟨b⟩ := discrete_exists_zBasis L
  rw [latticeDet_eq_of_basis b, Real.sqrt_pos]
  have hli := linearIndependent_of_zBasis b
  have hpd := Matrix.posDef_gram_of_linearIndependent hli
  exact hpd.det_pos

omit [FiniteDimensional ℝ E] in
lemma latticeSpan_bot : latticeSpan (⊥ : Submodule ℤ E) = ⊥ := by
  simp [latticeSpan]

lemma latticeRank_bot : latticeRank (⊥ : Submodule ℤ E) = 0 := by
  simp [latticeRank, latticeSpan_bot]

theorem latticeDet_bot : latticeDet (⊥ : Submodule ℤ E) = 1 := by
  have : IsEmpty (Fin (latticeRank (⊥ : Submodule ℤ E))) := by
    rw [latticeRank_bot]; infer_instance
  let b : Module.Basis (Fin (latticeRank (⊥ : Submodule ℤ E))) ℤ (⊥ : Submodule ℤ E) :=
    Module.Basis.empty _
  rw [latticeDet_eq_of_basis b]
  simp

omit [FiniteDimensional ℝ E] in
lemma latticeSpan_scaleLattice {c : ℝ} (hc : c ≠ 0) (L : Submodule ℤ E) :
    latticeSpan (scaleLattice c L) = latticeSpan L := by
  unfold latticeSpan scaleLattice
  rw [Submodule.map_coe, LinearMap.coe_restrictScalars, ← Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    intro x hx
    simp only [Submodule.mem_comap, LinearMap.smul_apply, LinearMap.id_apply]
    exact Submodule.smul_mem _ c hx
  · intro x hx
    refine ⟨c⁻¹ • x, Submodule.smul_mem _ c⁻¹ hx, ?_⟩
    simp [hc]

lemma latticeRank_scaleLattice {c : ℝ} (hc : c ≠ 0) (L : Submodule ℤ E) :
    latticeRank (scaleLattice c L) = latticeRank L := by
  rw [latticeRank, latticeSpan_scaleLattice hc, latticeRank]

omit [FiniteDimensional ℝ E] in
/-- Rescaling by `c ≠ 0` preserves discreteness. -/
lemma scaleLattice_discrete {c : ℝ} (hc : c ≠ 0) (L : Submodule ℤ E) [DiscreteTopology L] :
    DiscreteTopology (scaleLattice c L) := by
  let f : scaleLattice c L → L := fun x => ⟨c⁻¹ • x.1, by
    rcases x.2 with ⟨y, hy, hyx⟩
    rw [← hyx]
    simp only [LinearMap.coe_restrictScalars, LinearMap.smul_apply, LinearMap.id_apply,
      inv_smul_smul₀ hc]
    exact hy⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk (continuous_const.smul continuous_subtypeVal) _
  have hf_inj : Function.Injective f := fun x y hxy => by
    apply Subtype.ext
    have h := congrArg (fun u : L => (u : E)) hxy
    dsimp [f] at h
    exact smul_right_injective E (inv_ne_zero hc) h
  exact DiscreteTopology.of_continuous_injective hf_cont hf_inj

/-- Linear `ℤ`-equivalence `L ≃ₗ[ℤ] scaleLattice c L` for `c ≠ 0`. -/
private noncomputable def scaleEquiv {c : ℝ} (hc : c ≠ 0) (L : Submodule ℤ E) :
    L ≃ₗ[ℤ] scaleLattice c L where
  toFun x := ⟨c • x.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨c⁻¹ • y.1, by
    rcases y.2 with ⟨x, hx, hxy⟩
    rw [← hxy]
    simp only [LinearMap.coe_restrictScalars, LinearMap.smul_apply, LinearMap.id_apply,
      inv_smul_smul₀ hc]
    exact hx⟩
  left_inv x := by ext; simp [hc]
  right_inv y := by ext; simp [hc]
  map_add' x y := by ext; simp [smul_add]
  map_smul' r x := by
    ext
    simp only [RingHom.id_apply, SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ]
    rw [smul_comm]

theorem latticeDet_scaleLattice {c : ℝ} (hc : 0 < c) (L : Submodule ℤ E) [DiscreteTopology L] :
    latticeDet (scaleLattice c L) = c ^ (latticeRank L) * latticeDet L := by
  have : DiscreteTopology (scaleLattice c L) := scaleLattice_discrete hc.ne' L
  obtain ⟨b⟩ := discrete_exists_zBasis L
  let b' : Module.Basis (Fin (latticeRank L)) ℤ (scaleLattice c L) := b.map (scaleEquiv hc.ne' L)
  rw [latticeDet_eq_of_basis_card b', latticeDet_eq_of_basis b]
  have hgram : Matrix.gram ℝ (fun i => (b' i : E)) =
      (c ^ 2) • Matrix.gram ℝ (fun i => (b i : E)) := by
    ext i j
    simp [b', scaleEquiv, Matrix.gram_apply, inner_smul_left, inner_smul_right]
    ring
  rw [hgram, Matrix.det_smul, Fintype.card_fin]
  have hpow : (c ^ 2) ^ latticeRank L = (c ^ latticeRank L) ^ 2 := by ring
  rw [hpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hc.le _)]

omit [FiniteDimensional ℝ E] in
lemma scaleLattice_scaleLattice {a b : ℝ} (L : Submodule ℤ E) :
    scaleLattice a (scaleLattice b L) = scaleLattice (a * b) L := by
  ext x
  simp only [scaleLattice, Submodule.mem_map, LinearMap.coe_restrictScalars,
    LinearMap.smul_apply, LinearMap.id_apply, exists_exists_and_eq_and]
  constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, by rw [mul_smul]⟩

omit [FiniteDimensional ℝ E] in
lemma scaleLattice_one (L : Submodule ℤ E) : scaleLattice 1 L = L := by
  ext x
  simp [scaleLattice]

omit [FiniteDimensional ℝ E] in
lemma scaleLattice_mono {c : ℝ} {Γ L : Submodule ℤ E} (h : Γ ≤ L) :
    scaleLattice c Γ ≤ scaleLattice c L :=
  Submodule.map_mono h

omit [FiniteDimensional ℝ E] in
lemma scaleLattice_ne_bot {c : ℝ} (hc : c ≠ 0) {L : Submodule ℤ E} (hL : L ≠ ⊥) :
    scaleLattice c L ≠ ⊥ := by
  intro h
  apply hL
  rw [← scaleLattice_one L, ← inv_mul_cancel₀ hc, ← scaleLattice_scaleLattice, h]
  simp [scaleLattice]

omit [FiniteDimensional ℝ E] in
lemma latticeSpan_map_isometry (Q : E ≃ₗᵢ[ℝ] E) (L : Submodule ℤ E) :
    latticeSpan (L.map (Q.toLinearMap.restrictScalars ℤ)) =
      Submodule.map Q.toLinearMap (latticeSpan L) := by
  unfold latticeSpan
  rw [Submodule.map_coe, LinearMap.coe_restrictScalars, ← Submodule.map_span]

lemma latticeRank_map_isometry (Q : E ≃ₗᵢ[ℝ] E) (L : Submodule ℤ E) :
    latticeRank (L.map (Q.toLinearMap.restrictScalars ℤ)) = latticeRank L := by
  rw [latticeRank, latticeSpan_map_isometry]
  exact LinearEquiv.finrank_map_eq Q.toLinearEquiv (latticeSpan L)

omit [FiniteDimensional ℝ E] in
lemma map_isometry_discrete (Q : E ≃ₗᵢ[ℝ] E) (L : Submodule ℤ E) [DiscreteTopology L] :
    DiscreteTopology (L.map (Q.toLinearMap.restrictScalars ℤ)) := by
  let L' := L.map (Q.toLinearMap.restrictScalars ℤ)
  let f : L' → L := fun x => ⟨Q.symm x.1, by
    rcases x.2 with ⟨y, hy, hyx⟩
    rw [← hyx]
    simpa using hy⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk (Q.symm.continuous.comp continuous_subtypeVal) _
  have hf_inj : Function.Injective f := fun x y hxy =>
    Subtype.ext (Q.symm.injective (congrArg (fun u : L => (u : E)) hxy))
  exact DiscreteTopology.of_continuous_injective hf_cont hf_inj

private noncomputable def isometryMapEquiv (Q : E ≃ₗᵢ[ℝ] E) (L : Submodule ℤ E) :
    L ≃ₗ[ℤ] L.map (Q.toLinearMap.restrictScalars ℤ) where
  toFun x := ⟨Q x.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨Q.symm y.1, by
    rcases y.2 with ⟨x, hx, hxy⟩
    rw [← hxy]
    simpa using hx⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_add' x y := by ext; simp
  map_smul' r x := by
    ext
    simp only [RingHom.id_apply, SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ, map_smul]

theorem latticeDet_map_isometry (Q : E ≃ₗᵢ[ℝ] E) (L : Submodule ℤ E) [DiscreteTopology L] :
    latticeDet (L.map (Q.toLinearMap.restrictScalars ℤ)) = latticeDet L := by
  have : DiscreteTopology (L.map (Q.toLinearMap.restrictScalars ℤ)) := map_isometry_discrete Q L
  obtain ⟨b⟩ := discrete_exists_zBasis L
  let b' : Module.Basis (Fin (latticeRank L)) ℤ (L.map (Q.toLinearMap.restrictScalars ℤ)) :=
    b.map (isometryMapEquiv Q L)
  rw [latticeDet_eq_of_basis_card b', latticeDet_eq_of_basis b]
  congr 2
  ext i j
  simp [b', isometryMapEquiv, Matrix.gram_apply, Q.inner_map_map]

/-- Saturation / finite-index sublattice monotonicity: if `Γ ≤ L` and `latticeSpan Γ = latticeSpan L`,
then `latticeDet Γ = n * latticeDet L` for some positive integer `n`, so `latticeDet L ≤ latticeDet Γ`. -/
theorem latticeDet_le_of_le_same_span {Γ L : Submodule ℤ E} [DiscreteTopology L]
    (hΓ : Γ ≤ L) (hspan : latticeSpan Γ = latticeSpan L) :
    latticeDet L ≤ latticeDet Γ := by
  have : DiscreteTopology Γ := discreteTopology_of_le hΓ
  obtain ⟨bL⟩ := discrete_exists_zBasis L
  have hrank : latticeRank Γ = latticeRank L := by
    rw [latticeRank, hspan, latticeRank]
  obtain ⟨bΓ⟩ := discrete_exists_zBasis Γ
  let bΓ' : Module.Basis (Fin (latticeRank L)) ℤ Γ :=
    bΓ.reindex (Fin.castOrderIso hrank).toEquiv
  let incl : Γ →ₗ[ℤ] L := Submodule.inclusion hΓ
  let M : Matrix (Fin (latticeRank L)) (Fin (latticeRank L)) ℤ :=
    fun i j => bL.repr (incl (bΓ' j)) i
  let MR : Matrix (Fin (latticeRank L)) (Fin (latticeRank L)) ℝ := M.map Int.cast
  have hv_eq : ∀ j : Fin (latticeRank L),
      (bΓ' j : E) = ∑ i : Fin (latticeRank L), MR i j • (bL i : E) := by
    intro j
    have hb : incl (bΓ' j) = ∑ i : Fin (latticeRank L), M i j • bL i := by
      simp [M]
    have hcoe := congrArg (fun x : L => (x : E)) hb
    simp only [incl, Submodule.coe_inclusion, Submodule.coe_sum, SetLike.val_smul,
      ← Int.cast_smul_eq_zsmul ℝ] at hcoe
    simpa [MR] using hcoe
  have hgram : Matrix.gram ℝ (fun i => (bΓ' i : E)) =
      MRᵀ * Matrix.gram ℝ (fun i => (bL i : E)) * MR := by
    ext i j
    simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hv_eq i, hv_eq j, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hMR_det : MR.det = (M.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det M).symm
  have hdet_eq : (Matrix.gram ℝ (fun i => (bΓ' i : E))).det =
      (M.det : ℝ) ^ 2 * (Matrix.gram ℝ (fun i => (bL i : E))).det := by
    rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hMR_det]
    ring
  have hpos_Γ : 0 < (Matrix.gram ℝ (fun i => (bΓ' i : E))).det :=
    (Matrix.posDef_gram_of_linearIndependent (linearIndependent_of_zBasis bΓ')).det_pos
  have hM_ne : M.det ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, zero_pow two_ne_zero, zero_mul] at hdet_eq
    linarith
  have hM_sq : (1 : ℝ) ≤ (M.det : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ M.det ^ 2 := by
      rw [← sq_abs]
      exact one_le_pow₀ (Int.one_le_abs hM_ne)
    exact_mod_cast h1
  rw [latticeDet_eq_of_basis_card bΓ', latticeDet_eq_of_basis bL, hdet_eq]
  have hnonneg_L : 0 ≤ (Matrix.gram ℝ (fun i => (bL i : E))).det :=
    (Matrix.posSemidef_gram ℝ _).det_nonneg
  exact Real.sqrt_le_sqrt (le_mul_of_one_le_left hnonneg_L hM_sq)

end DiscreteAndBasis

section RationalProjDual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma IsRationalSubspace.le_latticeSpan {L : Submodule ℤ E} {U : Submodule ℝ E}
    (hU : IsRationalSubspace L U) : U ≤ latticeSpan L := by
  rw [← hU]
  exact Submodule.span_mono (by simp)

omit [FiniteDimensional ℝ E] in
lemma IsRationalSubspace.bot (L : Submodule ℤ E) : IsRationalSubspace L ⊥ := by
  simp [IsRationalSubspace]

omit [FiniteDimensional ℝ E] in
lemma IsRationalSubspace.latticeSpan (L : Submodule ℤ E) :
    IsRationalSubspace L (latticeSpan L) := by
  unfold IsRationalSubspace _root_.RystsovSubexponentialMortality.latticeSpan
  have hle : L ≤ (Submodule.span ℝ (L : Set E)).restrictScalars ℤ := by
    intro x hx
    exact Submodule.subset_span hx
  rw [inf_of_le_left hle]

omit [FiniteDimensional ℝ E] in
lemma IsRationalSubspace.map_isometry {L : Submodule ℤ E} {U : Submodule ℝ E}
    (hU : IsRationalSubspace L U) (Q : E ≃ₗᵢ[ℝ] E)
    (hQ : L.map (Q.toLinearMap.restrictScalars ℤ) = L) :
    IsRationalSubspace L (U.map Q.toLinearMap) := by
  unfold IsRationalSubspace
  have hinf : L ⊓ (U.map Q.toLinearMap).restrictScalars ℤ =
      (L ⊓ U.restrictScalars ℤ).map (Q.toLinearMap.restrictScalars ℤ) := by
    ext x
    simp only [Submodule.mem_inf, Submodule.restrictScalars_mem, Submodule.mem_map,
      LinearMap.coe_restrictScalars]
    constructor
    · rintro ⟨hxL, y, hyU, rfl⟩
      refine ⟨y, ⟨?_, hyU⟩, rfl⟩
      rw [← hQ] at hxL
      rcases hxL with ⟨z, hzL, hz⟩
      have : y = z := Q.injective hz.symm
      rwa [this]
    · rintro ⟨y, ⟨hyL, hyU⟩, rfl⟩
      refine ⟨?_, y, hyU, rfl⟩
      rw [← hQ]
      exact ⟨y, hyL, rfl⟩
  rw [hinf, Submodule.map_coe, LinearMap.coe_restrictScalars, ← Submodule.map_span, hU]

lemma latticeSpan_projLattice {L : Submodule ℤ E} {U : Submodule ℝ E}
    (hU : U ≤ latticeSpan L) :
    latticeSpan (projLattice L U) = latticeSpan L ⊓ Uᗮ := by
  unfold latticeSpan projLattice
  rw [Submodule.map_coe, LinearMap.coe_restrictScalars, ← Submodule.map_span]
  change Submodule.map Uᗮ.starProjection.toLinearMap (latticeSpan L) = latticeSpan L ⊓ Uᗮ
  apply le_antisymm
  · rintro _ ⟨x, hxL, rfl⟩
    refine ⟨?_, Submodule.starProjection_apply_mem Uᗮ x⟩
    have hdecomp : x = U.starProjection x + Uᗮ.starProjection x :=
      (U.starProjection_add_starProjection_orthogonal x).symm
    have h1 : U.starProjection x ∈ latticeSpan L :=
      hU (Submodule.starProjection_apply_mem U x)
    have h2 : (Uᗮ.starProjection x : E) = x - U.starProjection x :=
      eq_sub_of_add_eq' hdecomp.symm
    change (Uᗮ.starProjection x : E) ∈ latticeSpan L
    rw [h2]
    exact (latticeSpan L).sub_mem hxL h1
  · rintro x ⟨hxL, hxU⟩
    refine ⟨x, hxL, ?_⟩
    exact Submodule.starProjection_eq_self_iff.mpr hxU

/-- Orthogonal projection of a discrete lattice onto `Uᗮ` is discrete whenever `U` is rational. -/
theorem projLattice_discrete_of_rational {L : Submodule ℤ E} [DiscreteTopology L]
    {U : Submodule ℝ E} (hU : IsRationalSubspace L U) :
    DiscreteTopology (projLattice L U) := by
  classical
  let LU : Submodule ℤ E := L ⊓ U.restrictScalars ℤ
  have : DiscreteTopology LU := discreteTopology_of_le inf_le_left
  obtain ⟨bU⟩ := discrete_exists_zBasis LU
  let bU_real : Module.Basis (Fin (latticeRank LU)) ℝ U :=
    (zBasisToRealBasis bU).map (LinearEquiv.ofEq _ _ hU)
  have hbU_real_coe : ∀ i : Fin (latticeRank LU), (bU_real i : E) = (bU i : E) := fun i =>
    zBasisToRealBasis_coe bU i
  let R : ℝ := ∑ i, ‖(bU i : E)‖
  let Sfin : Set E := Metric.closedBall 0 (R + 1) ∩ (L : Set E)
  have hSfin_finite : Sfin.Finite := by
    have hL_closed : IsClosed (L : Set E) := by
      change IsClosed (L.toAddSubgroup : Set E)
      exact AddSubgroup.isClosed_of_discreteTopology
    have hL_disc : IsDiscrete (L : Set E) := DiscreteTopology.isDiscrete
    exact Metric.finite_isBounded_inter_isClosed hL_disc Metric.isBounded_closedBall hL_closed
  have himg_finite : (Uᗮ.starProjection '' Sfin).Finite := hSfin_finite.image _
  have hball_finite : ((projLattice L U : Set E) ∩ Metric.closedBall 0 1).Finite := by
    refine himg_finite.subset ?_
    rintro y ⟨hy_proj, hy_ball⟩
    rcases hy_proj with ⟨x, hxL, rfl⟩
    let xU : U := U.orthogonalProjectionOnto x
    let z : E := ∑ i, (⌊bU_real.repr xU i⌋ : ℤ) • (bU i : E)
    have hz_LU : z ∈ LU :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bU i).2
    have hx_sub : x - z ∈ L := L.sub_mem hxL hz_LU.1
    have hproj_z : Uᗮ.starProjection z = 0 := by
      have hzU : z ∈ U := by
        rw [← hU]
        exact Submodule.sum_mem _ fun i _ => by
          rw [← Int.cast_smul_eq_zsmul ℝ]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (bU i).2)
      exact Submodule.starProjection_orthogonal_apply_eq_zero hzU
    have hproj_sub : Uᗮ.starProjection (x - z) = Uᗮ.starProjection x := by
      simp [map_sub, hproj_z]
    refine ⟨x - z, ⟨?_, hx_sub⟩, hproj_sub⟩
    rw [mem_closedBall_zero_iff]
    have hx_decomp : x = (xU : E) + Uᗮ.starProjection x := by
      have h := (U.starProjection_add_starProjection_orthogonal x).symm
      rwa [Submodule.starProjection_apply] at h
    have hxz_decomp : x - z = ((xU : E) - z) + Uᗮ.starProjection x := by
      conv_lhs => rw [hx_decomp]
      abel
    have hdiff_le : ‖(xU : E) - z‖ ≤ R := by
      have hxU_sum : (xU : E) = ∑ i, bU_real.repr xU i • (bU i : E) := by
        have h := congrArg (fun u : U => (u : E)) (bU_real.sum_repr xU).symm
        simp only [Submodule.coe_sum, SetLike.val_smul, hbU_real_coe] at h
        exact h
      have hdiff_sum : (xU : E) - z =
          ∑ i, Int.fract (bU_real.repr xU i) • (bU i : E) := by
        rw [hxU_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Int.cast_smul_eq_zsmul ℝ, ← sub_smul, Int.fract]
      rw [hdiff_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le
    calc ‖x - z‖
        = ‖((xU : E) - z) + Uᗮ.starProjection x‖ := by rw [hxz_decomp]
      _ ≤ ‖(xU : E) - z‖ + ‖Uᗮ.starProjection x‖ := norm_add_le _ _
      _ ≤ R + 1 := add_le_add hdiff_le (mem_closedBall_zero_iff.mp hy_ball)
  let P_nz : Set E := ((projLattice L U : Set E) ∩ Metric.closedBall 0 1) \ {0}
  have hP_nz_fin : P_nz.Finite := hball_finite.sdiff
  let δ : ℝ := if h : P_nz.Nonempty then
      min 1 (Finset.inf' (hP_nz_fin.toFinset) (by simpa [P_nz] using h) norm)
    else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    split_ifs with h
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      intro w hw
      rw [Set.Finite.mem_toFinset] at hw
      exact norm_pos_iff.mpr hw.2
    · exact zero_lt_one
  refine discreteTopology_iff_isOpen_singleton_zero.mpr ⟨Metric.ball 0 δ, Metric.isOpen_ball, ?_⟩
  ext ⟨y, hy⟩
  simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff,
    Subtype.ext_iff, ZeroMemClass.coe_zero]
  constructor
  · intro hy_lt
    by_contra hy_ne
    have hy_ball1 : y ∈ (projLattice L U : Set E) ∩ Metric.closedBall 0 1 := by
      refine ⟨hy, mem_closedBall_zero_iff.mpr ?_⟩
      have hδ1 : δ ≤ 1 := by
        dsimp [δ]
        split_ifs
        · exact min_le_left _ _
        · exact le_rfl
      exact hy_lt.le.trans hδ1
    have hy_nz : y ∈ P_nz := ⟨hy_ball1, hy_ne⟩
    have hne : P_nz.Nonempty := ⟨y, hy_nz⟩
    have hle : δ ≤ ‖y‖ := by
      dsimp [δ]
      rw [dite_eq_left hne]
      exact (min_le_right _ _).trans (Finset.inf'_le norm (hP_nz_fin.mem_toFinset.mpr hy_nz))
    linarith
  · rintro rfl
    simpa using hδ_pos

/-- Determinant factorization: `det L = det (L ∩ U) * det (projLattice L U)` for rational `U`. -/
theorem latticeDet_eq_mul_proj {L : Submodule ℤ E} [DiscreteTopology L]
    {U : Submodule ℝ E} (hU : IsRationalSubspace L U) :
    latticeDet L = latticeDet (L ⊓ U.restrictScalars ℤ) * latticeDet (projLattice L U) := by
  let LU : Submodule ℤ E := L ⊓ U.restrictScalars ℤ
  let LP : Submodule ℤ E := projLattice L U
  have : DiscreteTopology LU := discreteTopology_of_le inf_le_left
  have : DiscreteTopology LP := projLattice_discrete_of_rational hU
  obtain ⟨bU⟩ := discrete_exists_zBasis LU
  obtain ⟨bP⟩ := discrete_exists_zBasis LP
  let m := latticeRank LU
  let n := latticeRank LP
  have h_lift : ∀ j : Fin n, ∃ w : L, Uᗮ.starProjection (w : E) = (bP j : E) := by
    intro j
    rcases (bP j).2 with ⟨x, hxL, hx⟩
    exact ⟨⟨x, hxL⟩, hx⟩
  let w : Fin n → L := fun j => (h_lift j).choose
  have hw_proj : ∀ j : Fin n, Uᗮ.starProjection ((w j : L) : E) = (bP j : E) :=
    fun j => (h_lift j).choose_spec
  let incLU : LU →ₗ[ℤ] L := Submodule.inclusion inf_le_left
  let fam : Fin m ⊕ Fin n → L := Sum.elim (incLU ∘ bU) w
  let π : L →ₗ[ℤ] LP :=
    { toFun := fun x => ⟨Uᗮ.starProjection x.1, ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y => by ext; exact map_add Uᗮ.starProjection x.1 y.1
      map_smul' := fun r x => by
        ext
        simp only [RingHom.id_apply, SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ, map_smul] }
  have hπ_fam_L : ∀ i : Fin m, π (incLU (bU i)) = 0 := by
    intro i
    ext
    have hiU : (bU i : E) ∈ U := (bU i).2.2
    exact Submodule.starProjection_orthogonal_apply_eq_zero hiU
  have hπ_fam_R : ∀ j : Fin n, π (w j) = bP j := by
    intro j
    ext
    exact hw_proj j
  have hli : LinearIndependent ℤ fam := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hπc := congrArg π hc
    rw [map_sum, map_zero, Fintype.sum_sum_type] at hπc
    simp only [map_smul, fam, Sum.elim_inl, Function.comp_apply, Sum.elim_inr, hπ_fam_L,
      smul_zero, Finset.sum_const_zero, zero_add, hπ_fam_R] at hπc
    have hcR : ∀ j : Fin n, c (Sum.inr j) = 0 :=
      (Fintype.linearIndependent_iff.mp bP.linearIndependent) _ hπc
    rw [Fintype.sum_sum_type] at hc
    simp only [fam, Sum.elim_inl, Function.comp_apply, Sum.elim_inr, hcR, zero_smul,
      Finset.sum_const_zero, add_zero] at hc
    have hker : Function.Injective incLU := Submodule.inclusion_injective inf_le_left
    have hsumLU : ∑ i : Fin m, c (Sum.inl i) • bU i = 0 := by
      apply hker
      simpa [map_sum, map_smul] using hc
    have hcL : ∀ i : Fin m, c (Sum.inl i) = 0 :=
      (Fintype.linearIndependent_iff.mp bU.linearIndependent) _ hsumLU
    rintro (i | j)
    · exact hcL i
    · exact hcR j
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range fam) := by
    intro x _
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (bP.span_eq ▸ Submodule.mem_top : π x ∈ Submodule.span ℤ (Set.range bP))
    have hc_sum : ∑ j : Fin n, c j • bP j = π x := by
      rw [← Finsupp.sum_fintype c (fun i a => a • bP i) (fun _ => zero_smul _ _)]
      exact hc
    let y : L := x - ∑ j : Fin n, c j • w j
    have hπy : π y = 0 := by
      simp only [y, map_sub, map_sum, map_smul, hπ_fam_R, hc_sum, sub_self]
    have hyU : (y : E) ∈ U := by
      have h0 : Uᗮ.starProjection (y : E) = 0 := congrArg (fun u : LP => (u : E)) hπy
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal] at h0
      exact h0
    let yLU : LU := ⟨y.1, y.2, hyU⟩
    obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (bU.span_eq ▸ Submodule.mem_top : yLU ∈ Submodule.span ℤ (Set.range bU))
    have hd_sum : ∑ i : Fin m, d i • bU i = yLU := by
      rw [← Finsupp.sum_fintype d (fun i a => a • bU i) (fun _ => zero_smul _ _)]
      exact hd
    have hy_eq : y = ∑ i : Fin m, d i • incLU (bU i) := by
      have := congrArg incLU hd_sum
      rw [map_sum] at this
      simp_rw [map_smul] at this
      exact this.symm
    have hx_eq : x = ∑ i : Fin m, d i • fam (Sum.inl i) + ∑ j : Fin n, c j • fam (Sum.inr j) := by
      have : x = y + ∑ j : Fin n, c j • w j := by simp [y]
      rw [this, hy_eq]
      rfl
    rw [hx_eq]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩))
  let bL_sum : Module.Basis (Fin m ⊕ Fin n) ℤ L := Module.Basis.mk hli hsp
  let bL : Module.Basis (Fin (m + n)) ℤ L := bL_sum.reindex finSumFinEquiv
  rw [latticeDet_eq_of_basis_card bL, latticeDet_eq_of_basis bU, latticeDet_eq_of_basis bP]
  have hdet_sub : (Matrix.gram ℝ (fun k => (bL k : E))).det =
      (Matrix.gram ℝ (fun x => (fam x : E))).det := by
    have hb : ∀ k, (bL k : E) = (fam (finSumFinEquiv.symm k) : E) := by
      intro k
      simp [bL, bL_sum]
    have hgr : Matrix.gram ℝ (fun x => (fam x : E)) =
        (Matrix.gram ℝ (fun k => (bL k : E))).submatrix finSumFinEquiv finSumFinEquiv := by
      ext a b
      simp [Matrix.gram_apply, hb]
    rw [hgr, Matrix.det_submatrix_equiv_self]
  let orth : Fin m ⊕ Fin n → E := Sum.elim (fun i => (bU i : E)) (fun j => (bP j : E))
  let bU_real : Module.Basis (Fin m) ℝ U :=
    (zBasisToRealBasis bU).map (LinearEquiv.ofEq _ _ hU)
  have hbU_real_coe : ∀ i : Fin m, (bU_real i : E) = (bU i : E) := fun i =>
    zBasisToRealBasis_coe bU i
  let A : Matrix (Fin m) (Fin n) ℝ :=
    fun i j => bU_real.repr (U.orthogonalProjectionOnto ((w j : L) : E)) i
  let T : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Matrix.fromBlocks 1 A 0 1
  have hfam_orth : ∀ y : Fin m ⊕ Fin n,
      (fam y : E) = ∑ x : Fin m ⊕ Fin n, T x y • orth x := by
    rintro (i | j)
    · simp only [fam, Sum.elim_inl, Function.comp_apply, incLU, Submodule.coe_inclusion,
        Fintype.sum_sum_type, T, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
        Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Matrix.zero_apply, Finset.sum_const_zero, add_zero, orth]
    · have hdecomp : ((w j : L) : E) = (U.orthogonalProjectionOnto ((w j : L) : E) : E) + (bP j : E) := by
        rw [← hw_proj j, ← Submodule.starProjection_apply]
        exact (U.starProjection_add_starProjection_orthogonal ((w j : L) : E)).symm
      have hU_sum : (U.orthogonalProjectionOnto ((w j : L) : E) : E) = ∑ i : Fin m, A i j • (bU i : E) := by
        have h := congrArg (fun u : U => (u : E))
          (bU_real.sum_repr (U.orthogonalProjectionOnto ((w j : L) : E))).symm
        simp only [Submodule.coe_sum, SetLike.val_smul, hbU_real_coe] at h
        exact h
      simp only [fam, Sum.elim_inr, Fintype.sum_sum_type, T, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, orth, Sum.elim_inl, Sum.elim_inr]
      rw [hdecomp, hU_sum]
  have hgram_T : Matrix.gram ℝ (fun y => (fam y : E)) = Tᵀ * Matrix.gram ℝ orth * T := by
    ext x y
    simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hfam_orth x, hfam_orth y, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hT_det : T.det = 1 := by
    simp [T]
  have hgram_orth : Matrix.gram ℝ orth =
      Matrix.fromBlocks (Matrix.gram ℝ (fun i => (bU i : E))) 0 0 (Matrix.gram ℝ (fun j => (bP j : E))) := by
    ext (i | i) (j | j)
    · simp [orth, Matrix.gram_apply]
    · simp only [orth, Matrix.gram_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      have hiU : (bU i : E) ∈ U := (bU i).2.2
      have hjP : (bP j : E) ∈ Uᗮ := by
        have hmem : (bP j : E) ∈ latticeSpan LP := Submodule.subset_span (bP j).2
        rw [latticeSpan_projLattice hU.le_latticeSpan] at hmem
        exact hmem.2
      exact hjP (bU i : E) hiU
    · simp only [orth, Matrix.gram_apply, Sum.elim_inr, Sum.elim_inl,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hjU : (bU j : E) ∈ U := (bU j).2.2
      have hiP : (bP i : E) ∈ Uᗮ := by
        have hmem : (bP i : E) ∈ latticeSpan LP := Submodule.subset_span (bP i).2
        rw [latticeSpan_projLattice hU.le_latticeSpan] at hmem
        exact hmem.2
      rw [real_inner_comm]
      exact hiP (bU j : E) hjU
    · simp [orth, Matrix.gram_apply]
  have hdet_final : (Matrix.gram ℝ (fun k => (bL k : E))).det =
      (Matrix.gram ℝ (fun i => (bU i : E))).det * (Matrix.gram ℝ (fun j => (bP j : E))).det := by
    rw [hdet_sub, hgram_T, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hT_det,
      one_mul, mul_one, hgram_orth, Matrix.det_fromBlocks_zero₂₁]
  rw [hdet_final, Real.sqrt_mul (Matrix.posSemidef_gram ℝ _).det_nonneg]

/-- Construct the dual basis inside `latticeSpan L` from a `ℤ`-basis `b` of `L`. -/
private noncomputable def dualBasisVecs {L : Submodule ℤ E} [DiscreteTopology L]
    (b : Module.Basis (Fin (latticeRank L)) ℤ L) (j : Fin (latticeRank L)) : E :=
  let G := Matrix.gram ℝ (fun i => (b i : E))
  ∑ i : Fin (latticeRank L), (G⁻¹ i j) • (b i : E)

private lemma dualBasisVecs_mem_span {L : Submodule ℤ E} [DiscreteTopology L]
    (b : Module.Basis (Fin (latticeRank L)) ℤ L) (j : Fin (latticeRank L)) :
    dualBasisVecs b j ∈ latticeSpan L :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (b i).2)

private lemma dualBasisVecs_inner {L : Submodule ℤ E} [DiscreteTopology L]
    (b : Module.Basis (Fin (latticeRank L)) ℤ L) (a j : Fin (latticeRank L)) :
    inner ℝ (b a : E) (dualBasisVecs b j) = if a = j then 1 else 0 := by
  let G := Matrix.gram ℝ (fun i => (b i : E))
  have hG_pos : G.PosDef := Matrix.posDef_gram_of_linearIndependent (linearIndependent_of_zBasis b)
  have hG_unit : IsUnit G.det := hG_pos.det_pos.ne'.isUnit
  have hGG : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hG_unit
  calc inner ℝ (b a : E) (dualBasisVecs b j)
      = ∑ i : Fin (latticeRank L), G⁻¹ i j * inner ℝ (b a : E) (b i : E) := by
        simp [dualBasisVecs, inner_sum, inner_smul_right, G]
    _ = ∑ i : Fin (latticeRank L), G a i * G⁻¹ i j := by
        refine Finset.sum_congr rfl fun i _ => by dsimp [G]; simp [mul_comm]
    _ = (G * G⁻¹) a j := rfl
    _ = if a = j then 1 else 0 := by rw [hGG, Matrix.one_apply]

private lemma dualLattice_eq_span_dualBasis {L : Submodule ℤ E} [DiscreteTopology L]
    (b : Module.Basis (Fin (latticeRank L)) ℤ L) :
    dualLattice L = Submodule.span ℤ (Set.range (dualBasisVecs b)) := by
  have hb_in_dual : ∀ j, dualBasisVecs b j ∈ dualLattice L := by
    intro j
    refine ⟨dualBasisVecs_mem_span b j, fun x hx => ?_⟩
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (b.span_eq ▸ Submodule.mem_top : (⟨x, hx⟩ : L) ∈ Submodule.span ℤ (Set.range b))
    have hc_sum : ∑ a : Fin (latticeRank L), c a • b a = ⟨x, hx⟩ := by
      rw [← Finsupp.sum_fintype c (fun i r => r • b i) (fun _ => zero_smul _ _)]
      exact hc
    have hx_eq : x = ∑ a : Fin (latticeRank L), (c a : ℤ) • (b a : E) := by
      have := congrArg (fun u : L => (u : E)) hc_sum
      simp only [Submodule.coe_sum, SetLike.val_smul] at this
      exact this.symm
    refine ⟨c j, ?_⟩
    rw [hx_eq, sum_inner]
    simp_rw [← Int.cast_smul_eq_zsmul ℝ, inner_smul_left, RCLike.conj_to_real, dualBasisVecs_inner]
    simp
  apply le_antisymm
  · intro y hy
    rcases hy with ⟨hy_span, hy_int⟩
    let bR := zBasisToRealBasis b
    have hy_rep : y = ∑ j : Fin (latticeRank L), inner ℝ (b j : E) y • dualBasisVecs b j := by
      let z := y - ∑ j : Fin (latticeRank L), inner ℝ (b j : E) y • dualBasisVecs b j
      have hz_span : z ∈ latticeSpan L :=
        (latticeSpan L).sub_mem hy_span
          (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (dualBasisVecs_mem_span b j))
      have hz_ortho : ∀ a : Fin (latticeRank L), inner ℝ (b a : E) z = 0 := by
        intro a
        simp [z, inner_sub_right, inner_sum, inner_smul_right, dualBasisVecs_inner]
      have hz_all : ∀ w ∈ latticeSpan L, inner ℝ w z = 0 := by
        intro w hw
        have hw_span : w ∈ Submodule.span ℝ (Set.range (fun a : Fin (latticeRank L) => (b a : E))) := by
          have : Submodule.span ℝ (Set.range (fun a : Fin (latticeRank L) => (b a : E))) = latticeSpan L := by
            apply le_antisymm
            · rw [Submodule.span_le]
              rintro _ ⟨a, rfl⟩
              exact Submodule.subset_span (b a).2
            · intro u hu
              let uS : latticeSpan L := ⟨u, hu⟩
              have hu_eq : u = ∑ a, bR.repr uS a • (b a : E) := by
                have h := congrArg (fun v : latticeSpan L => (v : E)) (bR.sum_repr uS).symm
                simp only [Submodule.coe_sum, SetLike.val_smul] at h
                simpa only [bR, zBasisToRealBasis_coe] using h
              rw [hu_eq]
              exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
          rwa [this]
        refine Submodule.span_induction (p := fun u _ => inner ℝ u z = 0)
          (by rintro _ ⟨a, rfl⟩; exact hz_ortho a) (by simp)
          (fun u v _ _ hu hv => by simp [inner_add_left, hu, hv])
          (fun c u _ hu => by simp [inner_smul_left, hu]) hw_span
      have hz0 : z = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℝ)]
        exact hz_all z hz_span
      exact sub_eq_zero.mp hz0
    rw [hy_rep]
    refine Submodule.sum_mem _ fun j _ => ?_
    obtain ⟨zj, hzj⟩ := hy_int (b j : E) (b j).2
    rw [hzj, Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ zj (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hb_in_dual j

lemma dualLattice_span (L : Submodule ℤ E) [DiscreteTopology L] :
    latticeSpan (dualLattice L) = latticeSpan L := by
  obtain ⟨b⟩ := discrete_exists_zBasis L
  rw [dualLattice_eq_span_dualBasis b]
  apply le_antisymm
  · rw [latticeSpan, Submodule.span_le]
    intro y hy
    have hy' : y ∈ Submodule.span ℝ (Set.range (dualBasisVecs b)) :=
      Submodule.span_subset_span ℤ ℝ _ hy
    refine Submodule.span_le.mpr ?_ hy'
    rintro _ ⟨j, rfl⟩
    exact dualBasisVecs_mem_span b j
  · intro y hy
    let bR := zBasisToRealBasis b
    have hy_rep : y = ∑ j : Fin (latticeRank L), inner ℝ (b j : E) y • dualBasisVecs b j := by
      let z := y - ∑ j : Fin (latticeRank L), inner ℝ (b j : E) y • dualBasisVecs b j
      have hz_span : z ∈ latticeSpan L :=
        (latticeSpan L).sub_mem hy
          (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (dualBasisVecs_mem_span b j))
      have hz_ortho : ∀ a : Fin (latticeRank L), inner ℝ (b a : E) z = 0 := by
        intro a
        simp [z, inner_sub_right, inner_sum, inner_smul_right, dualBasisVecs_inner]
      have hz_all : ∀ w ∈ latticeSpan L, inner ℝ w z = 0 := by
        intro w hw
        have hw_span : w ∈ Submodule.span ℝ (Set.range (fun a : Fin (latticeRank L) => (b a : E))) := by
          have : Submodule.span ℝ (Set.range (fun a : Fin (latticeRank L) => (b a : E))) = latticeSpan L := by
            apply le_antisymm
            · rw [Submodule.span_le]
              rintro _ ⟨a, rfl⟩
              exact Submodule.subset_span (b a).2
            · intro u hu
              let uS : latticeSpan L := ⟨u, hu⟩
              have hu_eq : u = ∑ a, bR.repr uS a • (b a : E) := by
                have h := congrArg (fun v : latticeSpan L => (v : E)) (bR.sum_repr uS).symm
                simp only [Submodule.coe_sum, SetLike.val_smul] at h
                simpa only [bR, zBasisToRealBasis_coe] using h
              rw [hu_eq]
              exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
          rwa [this]
        refine Submodule.span_induction (p := fun u _ => inner ℝ u z = 0)
          (by rintro _ ⟨a, rfl⟩; exact hz_ortho a) (by simp)
          (fun u v _ _ hu hv => by simp [inner_add_left, hu, hv])
          (fun c u _ hu => by simp [inner_smul_left, hu]) hw_span
      have hz0 : z = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℝ)]
        exact hz_all z hz_span
      exact sub_eq_zero.mp hz0
    rw [hy_rep, latticeSpan]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (Submodule.subset_span ⟨j, rfl⟩)

theorem dualLattice_discrete (L : Submodule ℤ E) [DiscreteTopology L] :
    DiscreteTopology (dualLattice L) := by
  obtain ⟨b⟩ := discrete_exists_zBasis L
  rw [dualLattice_eq_span_dualBasis b]
  have hli : LinearIndependent ℝ (dualBasisVecs b) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrArg (fun x => inner ℝ (b j : E) x) hc
    simp [inner_sum, inner_smul_right, dualBasisVecs_inner] at h
    exact h
  let S := Submodule.span ℝ (Set.range (dualBasisVecs b))
  let bS : Module.Basis (Fin (latticeRank L)) ℝ S :=
    Module.Basis.span hli
  have : DiscreteTopology (Submodule.span ℤ (Set.range bS)) := inferInstance
  let g : Submodule.span ℤ (Set.range (dualBasisVecs b)) → Submodule.span ℤ (Set.range bS) :=
    fun x => ⟨⟨x.1, Submodule.span_subset_span ℤ ℝ _ x.2⟩, by
      have hmap : Submodule.map (S.subtype.restrictScalars ℤ) (Submodule.span ℤ (Set.range bS)) =
          Submodule.span ℤ (Set.range (dualBasisVecs b)) := by
        rw [Submodule.map_span, ← Set.range_comp]
        congr 1
        ext j
        constructor
        · rintro ⟨y, rfl⟩
          exact ⟨y, congrArg Subtype.val (Module.Basis.span_apply hli y).symm⟩
        · rintro ⟨y, rfl⟩
          exact ⟨y, congrArg Subtype.val (Module.Basis.span_apply hli y)⟩
      have hx : x.1 ∈ Submodule.map (S.subtype.restrictScalars ℤ) (Submodule.span ℤ (Set.range bS)) := by
        rw [hmap]; exact x.2
      rcases hx with ⟨y, hy, hyx⟩
      have : (⟨x.1, Submodule.span_subset_span ℤ ℝ _ x.2⟩ : S) = y := by
        ext; exact hyx.symm
      rwa [this]⟩
  have hg_cont : Continuous g :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtypeVal _) _
  have hg_inj : Function.Injective g := fun x y hxy =>
    Subtype.ext (congrArg (fun z => (z.1 : E)) hxy)
  exact DiscreteTopology.of_continuous_injective hg_cont hg_inj

theorem dualLattice_dualLattice (L : Submodule ℤ E) [DiscreteTopology L] :
    dualLattice (dualLattice L) = L := by
  have : DiscreteTopology (dualLattice L) := dualLattice_discrete L
  obtain ⟨b⟩ := discrete_exists_zBasis L
  have hdual_eq : dualLattice L = Submodule.span ℤ (Set.range (dualBasisVecs b)) :=
    dualLattice_eq_span_dualBasis b
  apply le_antisymm
  · intro x hx
    rcases hx with ⟨hx_span, hx_int⟩
    rw [dualLattice_span] at hx_span
    let bR := zBasisToRealBasis b
    let xS : latticeSpan L := ⟨x, hx_span⟩
    have hx_eq : x = ∑ i : Fin (latticeRank L), bR.repr xS i • (b i : E) := by
      have h := congrArg (fun u : latticeSpan L => (u : E)) (bR.sum_repr xS).symm
      simp only [Submodule.coe_sum, SetLike.val_smul] at h
      simpa only [bR, zBasisToRealBasis_coe] using h
    have hx_coord : ∀ j : Fin (latticeRank L), bR.repr xS j = inner ℝ (dualBasisVecs b j) x := by
      intro j
      conv_rhs => rw [hx_eq]
      rw [inner_sum]
      have hsum : ∑ i : Fin (latticeRank L), inner ℝ (dualBasisVecs b j) (bR.repr xS i • (b i : E)) =
          ∑ i : Fin (latticeRank L), bR.repr xS i * (if i = j then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_smul_right, real_inner_comm, dualBasisVecs_inner]
      rw [hsum]
      simp
    have hx_in_L : x = ∑ j : Fin (latticeRank L), (inner ℝ (dualBasisVecs b j) x) • (b j : E) := by
      conv_lhs => rw [hx_eq]
      refine Finset.sum_congr rfl fun j _ => by rw [hx_coord j]
    rw [hx_in_L]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hmem_dual : dualBasisVecs b j ∈ dualLattice L := by
      rw [hdual_eq]
      exact Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨zj, hzj⟩ := hx_int (dualBasisVecs b j) hmem_dual
    rw [hzj, Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ zj (b j).2
  · intro x hx
    refine ⟨?_, fun y hy => ?_⟩
    · rw [dualLattice_span]; exact Submodule.subset_span hx
    · obtain ⟨z, hz⟩ := hy.2 x hx
      exact ⟨z, by rw [real_inner_comm, hz]⟩

theorem latticeDet_dualLattice (L : Submodule ℤ E) [DiscreteTopology L] :
    latticeDet (dualLattice L) = (latticeDet L)⁻¹ := by
  have : DiscreteTopology (dualLattice L) := dualLattice_discrete L
  obtain ⟨b⟩ := discrete_exists_zBasis L
  have hdual_eq : dualLattice L = Submodule.span ℤ (Set.range (dualBasisVecs b)) :=
    dualLattice_eq_span_dualBasis b
  have hli_dual : LinearIndependent ℤ (dualBasisVecs b) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrArg (fun x => inner ℝ (b j : E) x) hc
    simp [inner_sum, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, dualBasisVecs_inner] at h
    exact h
  let b_dual_pts : Fin (latticeRank L) → dualLattice L := fun j =>
    ⟨dualBasisVecs b j, by rw [hdual_eq]; exact Submodule.subset_span ⟨j, rfl⟩⟩
  have hli_pts : LinearIndependent ℤ b_dual_pts := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ j, c j • dualBasisVecs b j = 0 := by
      have := congrArg (fun u : dualLattice L => (u : E)) hc
      simpa [b_dual_pts] using this
    exact Fintype.linearIndependent_iff.mp hli_dual c hc'
  have hsp_pts : ⊤ ≤ Submodule.span ℤ (Set.range b_dual_pts) := by
    intro y _
    have hy : (y : E) ∈ Submodule.span ℤ (Set.range (dualBasisVecs b)) := by
      rw [← hdual_eq]; exact y.2
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
    have hy_eq : y = ∑ j, c j • b_dual_pts j := by
      ext
      simpa [Finsupp.sum_fintype, b_dual_pts] using hc.symm
    rw [hy_eq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let b_dual : Module.Basis (Fin (latticeRank L)) ℤ (dualLattice L) :=
    Module.Basis.mk hli_pts hsp_pts
  rw [latticeDet_eq_of_basis_card b_dual, latticeDet_eq_of_basis b]
  let G := Matrix.gram ℝ (fun i => (b i : E))
  have hG_pos : G.PosDef := Matrix.posDef_gram_of_linearIndependent (linearIndependent_of_zBasis b)
  have hG_unit : IsUnit G.det := hG_pos.det_pos.ne'.isUnit
  have hG_symm : Gᵀ = G := (Matrix.isHermitian_gram ℝ _).eq
  have hGinv_symm : (G⁻¹)ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, hG_symm]
  have hgram_dual : Matrix.gram ℝ (fun i => (b_dual i : E)) = G⁻¹ := by
    ext i j
    simp only [b_dual, Module.Basis.coe_mk, b_dual_pts, Matrix.gram_apply]
    rw [show dualBasisVecs b i = ∑ a : Fin (latticeRank L), G⁻¹ a i • (b a : E) from rfl,
      sum_inner]
    simp only [real_inner_smul_left, dualBasisVecs_inner, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)]
    have hsym := congrFun (congrFun hGinv_symm j) i
    exact hsym.symm
  rw [hgram_dual, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.sqrt_inv]

theorem dualLattice_projLattice_eq {L : Submodule ℤ E} [DiscreteTopology L]
    {U : Submodule ℝ E} (hU : IsRationalSubspace L U) :
    dualLattice (projLattice L U) = dualLattice L ⊓ Uᗮ.restrictScalars ℤ := by
  ext y
  simp only [dualLattice, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, Submodule.mem_inf, Submodule.restrictScalars_mem]
  rw [latticeSpan_projLattice hU.le_latticeSpan]
  constructor
  · rintro ⟨⟨hy_span, hy_Uperp⟩, hy_int⟩
    refine ⟨⟨hy_span, fun x hxL => ?_⟩, hy_Uperp⟩
    have hx_decomp : x = U.starProjection x + Uᗮ.starProjection x :=
      (U.starProjection_add_starProjection_orthogonal x).symm
    have h1 : inner ℝ (U.starProjection x : E) y = 0 :=
      hy_Uperp (U.starProjection x) (Submodule.starProjection_apply_mem U x)
    have hproj_mem : Uᗮ.starProjection x ∈ projLattice L U := ⟨x, hxL, rfl⟩
    obtain ⟨z, hz⟩ := hy_int (Uᗮ.starProjection x) hproj_mem
    refine ⟨z, ?_⟩
    conv_lhs => rw [hx_decomp]
    rw [inner_add_left, h1, zero_add, hz]
  · rintro ⟨⟨hy_span, hy_int⟩, hy_Uperp⟩
    refine ⟨⟨hy_span, hy_Uperp⟩, ?_⟩
    rintro _ ⟨x, hxL, rfl⟩
    simp only [LinearMap.coe_restrictScalars, ContinuousLinearMap.coe_coe]
    have hx_decomp : x = U.starProjection x + Uᗮ.starProjection x :=
      (U.starProjection_add_starProjection_orthogonal x).symm
    have h1 : inner ℝ (U.starProjection x : E) y = 0 :=
      hy_Uperp (U.starProjection x) (Submodule.starProjection_apply_mem U x)
    obtain ⟨z, hz⟩ := hy_int x hxL
    refine ⟨z, ?_⟩
    have h2 : inner ℝ (Uᗮ.starProjection x : E) y = inner ℝ x y := by
      conv_rhs => rw [hx_decomp]
      rw [inner_add_left, h1, zero_add]
    rw [h2, hz]

omit [FiniteDimensional ℝ E] in
lemma IsRationalSubspace.sup {L : Submodule ℤ E} {U V : Submodule ℝ E}
    (hU : IsRationalSubspace L U) (hV : IsRationalSubspace L V) :
    IsRationalSubspace L (U ⊔ V) := by
  unfold IsRationalSubspace
  apply le_antisymm
  · exact Submodule.span_le.mpr (fun x hx => hx.2)
  · rw [sup_le_iff]
    constructor
    · refine hU.symm.trans_le (Submodule.span_mono fun x hx => ?_)
      exact ⟨hx.1, Submodule.mem_sup_left hx.2⟩
    · refine hV.symm.trans_le (Submodule.span_mono fun x hx => ?_)
      exact ⟨hx.1, Submodule.mem_sup_right hx.2⟩

omit [FiniteDimensional ℝ E] in
private lemma qsmul_eq_real_smul [Module ℚ E] [IsScalarTower ℚ ℝ E] (q : ℚ) (x : E) :
    q • x = (q : ℝ) • x := by
  rw [← algebraMap_smul ℝ q x]
  rfl

/-- Helper: any `ℚ`-linearly independent family inside the `ℚ`-span of a `ℤ`-basis of `L`
is `ℝ`-linearly independent in `E`. -/
private lemma rat_linearIndependent_to_real {L : Submodule ℤ E} [DiscreteTopology L]
    [Module ℚ E] [IsScalarTower ℚ ℝ E]
    (b : Module.Basis (Fin (latticeRank L)) ℤ L)
    {ι : Type*} [Fintype ι] {f : ι → E}
    (hf_mem : ∀ i, f i ∈ Submodule.span ℚ (Set.range (fun a : Fin (latticeRank L) => (b a : E))))
    (hf_li : LinearIndependent ℚ f) :
    LinearIndependent ℝ f := by
  let k := latticeRank L
  let VQ : Submodule ℚ E := Submodule.span ℚ (Set.range (fun a : Fin k => (b a : E)))
  have hb_liQ : LinearIndependent ℚ (fun a : Fin k => (b a : E)) := by
    have hliR := linearIndependent_of_zBasis b
    rw [Fintype.linearIndependent_iff] at hliR ⊢
    intro c hc a
    have hc' : ∑ i : Fin k, (c i : ℝ) • (b i : E) = 0 := by
      simpa only [qsmul_eq_real_smul] using hc
    exact_mod_cast hliR (fun i => (c i : ℝ)) hc' a
  let bQ : Module.Basis (Fin k) ℚ VQ := Module.Basis.span hb_liQ
  have hbQ_coe : ∀ a : Fin k, (bQ a : E) = (b a : E) := fun a =>
    congrArg Subtype.val (Module.Basis.span_apply hb_liQ a)
  let fQ : ι → VQ := fun i => ⟨f i, hf_mem i⟩
  have hfQ_li : LinearIndependent ℚ fQ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply Fintype.linearIndependent_iff.mp hf_li c
    have hcoe := congrArg (fun u : VQ => (u : E)) hc
    simpa [fQ] using hcoe
  let W : Submodule ℚ VQ := Submodule.span ℚ (Set.range fQ)
  obtain ⟨C, hWC⟩ := W.exists_isCompl
  have : Module.Finite ℚ VQ := Module.Finite.of_basis bQ
  let bC := Module.Free.chooseBasis ℚ C
  let fam : ι ⊕ Module.Free.ChooseBasisIndex ℚ C → VQ :=
    Sum.elim fQ (fun j => (bC j : VQ))
  have hfam_li : LinearIndependent ℚ fam := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type] at hc
    simp only [fam, Sum.elim_inl, Sum.elim_inr] at hc
    have h1 : ∑ i : ι, c (Sum.inl i) • fQ i ∈ W :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have h2 : ∑ j, c (Sum.inr j) • (bC j : VQ) ∈ C :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (bC j).2
    have h12 : ∑ i : ι, c (Sum.inl i) • fQ i = -(∑ j, c (Sum.inr j) • (bC j : VQ)) :=
      eq_neg_of_add_eq_zero_left hc
    have h1_in_C : ∑ i : ι, c (Sum.inl i) • fQ i ∈ C := by
      rw [h12]; exact C.neg_mem h2
    have h_bot : ∑ i : ι, c (Sum.inl i) • fQ i = 0 :=
      Submodule.disjoint_def.mp hWC.disjoint _ h1 h1_in_C
    have h_bot2 : ∑ j, c (Sum.inr j) • (bC j : VQ) = 0 := by
      rw [h_bot, zero_add] at hc; exact hc
    have hcL : ∀ i, c (Sum.inl i) = 0 := Fintype.linearIndependent_iff.mp hfQ_li _ h_bot
    have hcR : ∀ j, c (Sum.inr j) = 0 := by
      have : ∑ j, c (Sum.inr j) • bC j = 0 := by
        apply Subtype.ext
        simpa [map_sum, map_smul] using h_bot2
      exact Fintype.linearIndependent_iff.mp bC.linearIndependent _ this
    rintro (i | j)
    · exact hcL i
    · exact hcR j
  have hfam_sp : ⊤ ≤ Submodule.span ℚ (Set.range fam) := by
    intro x _
    have hx : x ∈ W ⊔ C := by rw [hWC.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨w, hw, c, hc, rfl⟩
    have hw_sp : w ∈ Submodule.span ℚ (Set.range (fam ∘ Sum.inl)) := by
      simpa [fam, W] using hw
    have hc_sp : c ∈ Submodule.span ℚ (Set.range (fam ∘ Sum.inr)) := by
      have hc' : (⟨c, hc⟩ : C) ∈ Submodule.span ℚ (Set.range bC) := bC.span_eq ▸ Submodule.mem_top
      obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hc'
      have hc_sum : ∑ j, d j • bC j = ⟨c, hc⟩ := by
        rw [← Finsupp.sum_fintype d (fun j r => r • bC j) (fun _ => zero_smul _ _)]
        exact hd
      have hc_eq : c = ∑ j, d j • (bC j : VQ) := by
        have := congrArg (fun u : C => (u : VQ)) hc_sum
        simp only [Submodule.coe_sum, SetLike.val_smul] at this
        exact this.symm
      rw [hc_eq]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    exact Submodule.add_mem _ (Submodule.span_mono (Set.range_comp_subset_range _ _) hw_sp)
      (Submodule.span_mono (Set.range_comp_subset_range _ _) hc_sp)
  let B := Module.Basis.mk hfam_li hfam_sp
  let e := B.indexEquiv bQ
  let B' : Module.Basis (Fin k) ℚ VQ := B.reindex e
  let M : Matrix (Fin k) (Fin k) ℚ := bQ.toMatrix B'
  let M' : Matrix (Fin k) (Fin k) ℚ := B'.toMatrix bQ
  let MR : Matrix (Fin k) (Fin k) ℝ := M.map (Rat.castHom ℝ)
  let MR' : Matrix (Fin k) (Fin k) ℝ := M'.map (Rat.castHom ℝ)
  have hB'_eq : ∀ j : Fin k, (B' j : E) = ∑ a : Fin k, MR a j • (b a : E) := by
    intro j
    have h1 : B' j = ∑ a : Fin k, M a j • bQ a := by
      simp [M]
    have h2 := congrArg (fun u : VQ => (u : E)) h1
    simp only [Submodule.coe_sum, SetLike.val_smul, hbQ_coe, qsmul_eq_real_smul] at h2
    exact h2
  have hB'_liR : LinearIndependent ℝ (fun j : Fin k => (B' j : E)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hsum : ∑ a : Fin k, (∑ j' : Fin k, MR a j' * c j') • (b a : E) = 0 := by
      have : ∑ a : Fin k, (∑ j' : Fin k, MR a j' * c j') • (b a : E) =
          ∑ j' : Fin k, c j' • (B' j' : E) := by
        simp_rw [hB'_eq, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_smul]
        congr 1
        refine Finset.sum_congr rfl fun j' _ => mul_comm _ _
      rw [this, hc]
    have hlin : ∀ a : Fin k, ∑ j' : Fin k, MR a j' * c j' = 0 :=
      fun a => Fintype.linearIndependent_iff.mp (linearIndependent_of_zBasis b) _ hsum a
    have hvec : MR *ᵥ c = 0 := funext hlin
    have hM'M : MR' * MR = 1 := by
      have hMM'_Q : M' * M = 1 := Module.Basis.toMatrix_mul_toMatrix_flip B' bQ
      have h : (M' * M).map (Rat.castHom ℝ) = MR' * MR := Matrix.map_mul
      rw [hMM'_Q, Matrix.map_one (Rat.castHom ℝ) (map_zero _) (map_one _)] at h
      exact h.symm
    have hvec2 : (MR' * MR) *ᵥ c = 0 := by rw [← Matrix.mulVec_mulVec, hvec, Matrix.mulVec_zero]
    rw [hM'M, Matrix.one_mulVec] at hvec2
    exact congrFun hvec2 j
  have hf_comp : f = (fun j : Fin k => (B' j : E)) ∘ (e ∘ Sum.inl) := by
    ext i
    simp [B', B, fam, fQ]
  rw [hf_comp]
  exact hB'_liR.comp _ (e.injective.comp Sum.inl_injective)

lemma IsRationalSubspace.inf {L : Submodule ℤ E} [DiscreteTopology L]
    {U V : Submodule ℝ E} (hU : IsRationalSubspace L U) (hV : IsRationalSubspace L V) :
    IsRationalSubspace L (U ⊓ V) := by
  let : Module ℚ E := Module.compHom E (algebraMap ℚ ℝ)
  have : IsScalarTower ℚ ℝ E :=
    ⟨fun q r x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  unfold IsRationalSubspace
  apply le_antisymm
  · exact Submodule.span_le.mpr (fun x hx => hx.2)
  obtain ⟨b⟩ := discrete_exists_zBasis L
  let k := latticeRank L
  let VQ : Submodule ℚ E := Submodule.span ℚ (Set.range (fun a : Fin k => (b a : E)))
  let UQ : Submodule ℚ E := Submodule.span ℚ ((L ⊓ U.restrictScalars ℤ : Submodule ℤ E) : Set E)
  let V'Q : Submodule ℚ E := Submodule.span ℚ ((L ⊓ V.restrictScalars ℤ : Submodule ℤ E) : Set E)
  have hUQ_le : UQ ≤ VQ := by
    rw [Submodule.span_le]
    intro x hx
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (b.span_eq ▸ Submodule.mem_top : (⟨x, hx.1⟩ : L) ∈ Submodule.span ℤ (Set.range b))
    have hc_sum : ∑ a : Fin k, c a • b a = ⟨x, hx.1⟩ := by
      rw [← Finsupp.sum_fintype c (fun i r => r • b i) (fun _ => zero_smul _ _)]
      exact hc
    have hx_eq : x = ∑ a : Fin k, ((c a : ℤ) : ℚ) • (b a : E) := by
      have := congrArg (fun u : L => (u : E)) hc_sum
      simp only [Submodule.coe_sum, SetLike.val_smul, qsmul_eq_real_smul, Rat.cast_intCast,
        ← Int.cast_smul_eq_zsmul ℝ] at this ⊢
      exact this.symm
    rw [hx_eq]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hV'Q_le : V'Q ≤ VQ := by
    rw [Submodule.span_le]
    intro x hx
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (b.span_eq ▸ Submodule.mem_top : (⟨x, hx.1⟩ : L) ∈ Submodule.span ℤ (Set.range b))
    have hc_sum : ∑ a : Fin k, c a • b a = ⟨x, hx.1⟩ := by
      rw [← Finsupp.sum_fintype c (fun i r => r • b i) (fun _ => zero_smul _ _)]
      exact hc
    have hx_eq : x = ∑ a : Fin k, ((c a : ℤ) : ℚ) • (b a : E) := by
      have := congrArg (fun u : L => (u : E)) hc_sum
      simp only [Submodule.coe_sum, SetLike.val_smul, qsmul_eq_real_smul, Rat.cast_intCast,
        ← Int.cast_smul_eq_zsmul ℝ] at this ⊢
      exact this.symm
    rw [hx_eq]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  let WQ : Submodule ℚ E := UQ ⊓ V'Q
  have hUQ_spanR : Submodule.span ℝ (UQ : Set E) = U := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      refine Submodule.span_induction (s := ((L ⊓ U.restrictScalars ℤ : Submodule ℤ E) : Set E)) (p := fun y _ => y ∈ U)
        (fun y hy => hy.2) U.zero_mem (fun _ _ _ _ => U.add_mem)
        (fun q y _ hy => by rw [qsmul_eq_real_smul]; exact U.smul_mem (q : ℝ) hy) hx
    · rw [← hU]
      exact Submodule.span_mono fun x hx => Submodule.subset_span hx
  have hV'Q_spanR : Submodule.span ℝ (V'Q : Set E) = V := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      refine Submodule.span_induction (s := ((L ⊓ V.restrictScalars ℤ : Submodule ℤ E) : Set E)) (p := fun y _ => y ∈ V)
        (fun y hy => hy.2) V.zero_mem (fun _ _ _ _ => V.add_mem)
        (fun q y _ hy => by rw [qsmul_eq_real_smul]; exact V.smul_mem (q : ℝ) hy) hx
    · rw [← hV]
      exact Submodule.span_mono fun x hx => Submodule.subset_span hx
  have hWQ_spanR : U ⊓ V ≤ Submodule.span ℝ (WQ : Set E) := by
    have : Module.Finite ℚ VQ := by
      have hb_liQ : LinearIndependent ℚ (fun a : Fin k => (b a : E)) := by
        have hliR := linearIndependent_of_zBasis b
        rw [Fintype.linearIndependent_iff] at hliR ⊢
        intro c hc a
        have hc' : ∑ i : Fin k, (c i : ℝ) • (b i : E) = 0 := by
          simpa only [qsmul_eq_real_smul] using hc
        exact_mod_cast hliR (fun i => (c i : ℝ)) hc' a
      exact Module.Finite.of_basis (Module.Basis.span hb_liQ)
    let UQ_sub : Submodule ℚ VQ := UQ.comap VQ.subtype
    let V'Q_sub : Submodule ℚ VQ := V'Q.comap VQ.subtype
    let WQ_sub : Submodule ℚ VQ := UQ_sub ⊓ V'Q_sub
    have : Module.Finite ℚ UQ_sub := inferInstance
    have : Module.Finite ℚ V'Q_sub := inferInstance
    obtain ⟨AQ0, hAQ0⟩ := (WQ_sub.comap UQ_sub.subtype).exists_isCompl
    obtain ⟨BQ0, hBQ0⟩ := (WQ_sub.comap V'Q_sub.subtype).exists_isCompl
    let AQ : Submodule ℚ VQ := AQ0.map UQ_sub.subtype
    let BQ : Submodule ℚ VQ := BQ0.map V'Q_sub.subtype
    have hAQ_sup : WQ_sub ⊔ AQ = UQ_sub := by
      apply le_antisymm
      · refine sup_le inf_le_left ?_
        rintro _ ⟨x, _, rfl⟩; exact x.2
      · intro x hx
        have hdec : (⟨x, hx⟩ : UQ_sub) ∈ WQ_sub.comap UQ_sub.subtype ⊔ AQ0 := by
          rw [hAQ0.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hdec with ⟨u1, hu1, u2, hu2, hu12⟩
        have hsum : x = u1.1 + u2.1 := (congrArg Subtype.val hu12).symm
        rw [hsum]
        exact Submodule.mem_sup.mpr ⟨u1.1, hu1, u2.1, ⟨u2, hu2, rfl⟩, rfl⟩
    have hAQ_disj : Disjoint WQ_sub AQ := by
      rw [Submodule.disjoint_def]
      rintro x hxW ⟨y, hyA, rfl⟩
      have h1 : y ∈ WQ_sub.comap UQ_sub.subtype := hxW
      have hbot : y = 0 := Submodule.disjoint_def.mp hAQ0.disjoint y h1 hyA
      simp [hbot]
    have hBQ_sup : WQ_sub ⊔ BQ = V'Q_sub := by
      apply le_antisymm
      · refine sup_le inf_le_right ?_
        rintro _ ⟨x, _, rfl⟩; exact x.2
      · intro x hx
        have hdec : (⟨x, hx⟩ : V'Q_sub) ∈ WQ_sub.comap V'Q_sub.subtype ⊔ BQ0 := by
          rw [hBQ0.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hdec with ⟨u1, hu1, u2, hu2, hu12⟩
        have hsum : x = u1.1 + u2.1 := (congrArg Subtype.val hu12).symm
        rw [hsum]
        exact Submodule.mem_sup.mpr ⟨u1.1, hu1, u2.1, ⟨u2, hu2, rfl⟩, rfl⟩
    have hBQ_disj : Disjoint WQ_sub BQ := by
      rw [Submodule.disjoint_def]
      rintro x hxW ⟨y, hyB, rfl⟩
      have h1 : y ∈ WQ_sub.comap V'Q_sub.subtype := hxW
      have hbot : y = 0 := Submodule.disjoint_def.mp hBQ0.disjoint y h1 hyB
      simp [hbot]
    have : Module.Free ℚ WQ_sub := inferInstance
    have : Module.Free ℚ AQ := inferInstance
    have : Module.Free ℚ BQ := inferInstance
    let bW := Module.Free.chooseBasis ℚ WQ_sub
    let bA := Module.Free.chooseBasis ℚ AQ
    let bB := Module.Free.chooseBasis ℚ BQ
    let fam : Module.Free.ChooseBasisIndex ℚ WQ_sub ⊕
        Module.Free.ChooseBasisIndex ℚ AQ ⊕
        Module.Free.ChooseBasisIndex ℚ BQ → E :=
      fun s => match s with
      | Sum.inl i => ((bW i : WQ_sub) : VQ)
      | Sum.inr (Sum.inl j) => ((bA j : AQ) : VQ)
      | Sum.inr (Sum.inr l) => ((bB l : BQ) : VQ)
    have hfam_mem : ∀ s, fam s ∈ Submodule.span ℚ (Set.range (fun a : Fin k => (b a : E))) := by
      rintro (i | j | l) <;> exact Submodule.coe_mem _
    have hfam_liQ : LinearIndependent ℚ fam := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let w : VQ := ∑ i, c (Sum.inl i) • (bW i : VQ)
      let a : VQ := ∑ j, c (Sum.inr (Sum.inl j)) • (bA j : VQ)
      let b' : VQ := ∑ l, c (Sum.inr (Sum.inr l)) • (bB l : VQ)
      have hw_mem : w ∈ WQ_sub := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bW i).2
      have ha_mem : a ∈ AQ := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (bA j).2
      have hb'_mem : b' ∈ BQ := Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (bB l).2
      have ha_UQ : a ∈ UQ_sub := by
        have := hAQ_sup ▸ Submodule.mem_sup_right ha_mem; exact this
      have hb'_V'Q : b' ∈ V'Q_sub := by
        have := hBQ_sup ▸ Submodule.mem_sup_right hb'_mem; exact this
      have hsum : (w : E) + (a : E) + (b' : E) = 0 := by
        simpa [w, a, b', fam, Fintype.sum_sum_type, add_assoc] using hc
      have hsumVQ : w + a + b' = 0 := by
        apply Subtype.ext; simpa using hsum
      have hb'_eq : b' = -(w + a) := eq_neg_of_add_eq_zero_right hsumVQ
      have hb'_in_UQ : b' ∈ UQ_sub := by
        rw [hb'_eq]; exact UQ_sub.neg_mem (UQ_sub.add_mem hw_mem.1 ha_UQ)
      have hb'_in_WQ : b' ∈ WQ_sub := ⟨hb'_in_UQ, hb'_V'Q⟩
      have hb'_0 : b' = 0 := Submodule.disjoint_def.mp hBQ_disj b' hb'_in_WQ hb'_mem
      have hwa_0 : w + a = 0 := by
        rw [hb'_0, add_zero] at hsumVQ; exact hsumVQ
      have ha_in_WQ : a ∈ WQ_sub := by
        rw [eq_neg_of_add_eq_zero_right hwa_0]; exact WQ_sub.neg_mem hw_mem
      have ha_0 : a = 0 := Submodule.disjoint_def.mp hAQ_disj a ha_in_WQ ha_mem
      have hw_0 : w = 0 := by
        rw [ha_0, add_zero] at hwa_0; exact hwa_0
      have hcW : ∀ i, c (Sum.inl i) = 0 := by
        have hw' : ∑ i, c (Sum.inl i) • bW i = 0 := by
          apply Subtype.ext; apply Subtype.ext
          have := congrArg Subtype.val hw_0
          simpa [w] using this
        exact Fintype.linearIndependent_iff.mp bW.linearIndependent _ hw'
      have hcA : ∀ j, c (Sum.inr (Sum.inl j)) = 0 := by
        have ha' : ∑ j, c (Sum.inr (Sum.inl j)) • bA j = 0 := by
          apply Subtype.ext; apply Subtype.ext
          have := congrArg Subtype.val ha_0
          simpa [a] using this
        exact Fintype.linearIndependent_iff.mp bA.linearIndependent _ ha'
      have hcB : ∀ l, c (Sum.inr (Sum.inr l)) = 0 := by
        have hb'' : ∑ l, c (Sum.inr (Sum.inr l)) • bB l = 0 := by
          apply Subtype.ext; apply Subtype.ext
          have := congrArg Subtype.val hb'_0
          simpa [b'] using this
        exact Fintype.linearIndependent_iff.mp bB.linearIndependent _ hb''
      rintro (i | j | l)
      · exact hcW i
      · exact hcA j
      · exact hcB l
    have hfam_liR : LinearIndependent ℝ fam := rat_linearIndependent_to_real b hfam_mem hfam_liQ
    intro x ⟨hxU, hxV⟩
    let famU : Module.Free.ChooseBasisIndex ℚ WQ_sub ⊕ Module.Free.ChooseBasisIndex ℚ AQ → E :=
      Sum.elim (fun i => fam (Sum.inl i)) (fun j => fam (Sum.inr (Sum.inl j)))
    let famV : Module.Free.ChooseBasisIndex ℚ WQ_sub ⊕ Module.Free.ChooseBasisIndex ℚ BQ → E :=
      Sum.elim (fun i => fam (Sum.inl i)) (fun l => fam (Sum.inr (Sum.inr l)))
    have hxU' : x ∈ Submodule.span ℝ (Set.range famU) := by
      rw [← hUQ_spanR] at hxU
      refine Submodule.span_le.mpr (fun y hy => ?_) hxU
      have hy_sub : (⟨y, hUQ_le hy⟩ : VQ) ∈ WQ_sub ⊔ AQ := by
        rw [hAQ_sup]; exact hy
      rcases Submodule.mem_sup.mp hy_sub with ⟨u1, hu1, u2, hu2, hu12⟩
      obtain ⟨c1, hc1⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
        (bW.span_eq ▸ Submodule.mem_top : (⟨u1, hu1⟩ : WQ_sub) ∈ Submodule.span ℚ (Set.range bW))
      obtain ⟨c2, hc2⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
        (bA.span_eq ▸ Submodule.mem_top : (⟨u2, hu2⟩ : AQ) ∈ Submodule.span ℚ (Set.range bA))
      have hc1_sum : ∑ i, c1 i • bW i = ⟨u1, hu1⟩ := by
        rw [← Finsupp.sum_fintype c1 (fun i r => r • bW i) (fun _ => zero_smul _ _)]; exact hc1
      have hc2_sum : ∑ j, c2 j • bA j = ⟨u2, hu2⟩ := by
        rw [← Finsupp.sum_fintype c2 (fun j r => r • bA j) (fun _ => zero_smul _ _)]; exact hc2
      have h1 : (u1 : E) = ∑ i, (c1 i : ℝ) • famU (Sum.inl i) := by
        have := congrArg (fun z : WQ_sub => ((z.1 : VQ) : E)) hc1_sum
        simp only [Submodule.coe_sum, SetLike.val_smul, qsmul_eq_real_smul] at this
        exact this.symm
      have h2 : (u2 : E) = ∑ j, (c2 j : ℝ) • famU (Sum.inr j) := by
        have := congrArg (fun z : AQ => ((z.1 : VQ) : E)) hc2_sum
        simp only [Submodule.coe_sum, SetLike.val_smul, qsmul_eq_real_smul] at this
        exact this.symm
      have h12 : y = (u1 : E) + (u2 : E) := (congrArg (fun z : VQ => (z : E)) hu12).symm
      rw [h12, h1, h2]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inl i, rfl⟩)))
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inr j, rfl⟩)))
    have hxV' : x ∈ Submodule.span ℝ (Set.range famV) := by
      rw [← hV'Q_spanR] at hxV
      refine Submodule.span_le.mpr (fun y hy => ?_) hxV
      have hy_sub : (⟨y, hV'Q_le hy⟩ : VQ) ∈ WQ_sub ⊔ BQ := by
        rw [hBQ_sup]; exact hy
      rcases Submodule.mem_sup.mp hy_sub with ⟨u1, hu1, u2, hu2, hu12⟩
      obtain ⟨c1, hc1⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
        (bW.span_eq ▸ Submodule.mem_top : (⟨u1, hu1⟩ : WQ_sub) ∈ Submodule.span ℚ (Set.range bW))
      obtain ⟨c2, hc2⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
        (bB.span_eq ▸ Submodule.mem_top : (⟨u2, hu2⟩ : BQ) ∈ Submodule.span ℚ (Set.range bB))
      have hc1_sum : ∑ i, c1 i • bW i = ⟨u1, hu1⟩ := by
        rw [← Finsupp.sum_fintype c1 (fun i r => r • bW i) (fun _ => zero_smul _ _)]; exact hc1
      have hc2_sum : ∑ l, c2 l • bB l = ⟨u2, hu2⟩ := by
        rw [← Finsupp.sum_fintype c2 (fun l r => r • bB l) (fun _ => zero_smul _ _)]; exact hc2
      have h1 : (u1 : E) = ∑ i, (c1 i : ℝ) • famV (Sum.inl i) := by
        have := congrArg (fun z : WQ_sub => ((z.1 : VQ) : E)) hc1_sum
        simp only [Submodule.coe_sum, SetLike.val_smul, qsmul_eq_real_smul] at this
        exact this.symm
      have h2 : (u2 : E) = ∑ l, (c2 l : ℝ) • famV (Sum.inr l) := by
        have := congrArg (fun z : BQ => ((z.1 : VQ) : E)) hc2_sum
        simp only [Submodule.coe_sum, SetLike.val_smul, qsmul_eq_real_smul] at this
        exact this.symm
      have h12 : y = (u1 : E) + (u2 : E) := (congrArg (fun z : VQ => (z : E)) hu12).symm
      rw [h12, h1, h2]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inl i, rfl⟩)))
        (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_range.mpr ⟨Sum.inr l, rfl⟩)))
    obtain ⟨c1, hc1⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxU'
    obtain ⟨c2, hc2⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxV'
    have hc1_sum : ∑ s, c1 s • famU s = x := by
      rw [← Finsupp.sum_fintype c1 (fun s r => r • famU s) (fun _ => zero_smul _ _)]; exact hc1
    have hc2_sum : ∑ s, c2 s • famV s = x := by
      rw [← Finsupp.sum_fintype c2 (fun s r => r • famV s) (fun _ => zero_smul _ _)]; exact hc2
    have hU_eq : x = ∑ i, c1 (Sum.inl i) • fam (Sum.inl i) + ∑ j, c1 (Sum.inr j) • fam (Sum.inr (Sum.inl j)) := by
      simpa [famU, Fintype.sum_sum_type] using hc1_sum.symm
    have hV_eq : x = ∑ i, c2 (Sum.inl i) • fam (Sum.inl i) + ∑ l, c2 (Sum.inr l) • fam (Sum.inr (Sum.inr l)) := by
      simpa [famV, Fintype.sum_sum_type] using hc2_sum.symm
    have hdiff : (∑ i, (c1 (Sum.inl i) - c2 (Sum.inl i)) • fam (Sum.inl i)) +
        (∑ j, c1 (Sum.inr j) • fam (Sum.inr (Sum.inl j))) +
        (∑ l, (-c2 (Sum.inr l)) • fam (Sum.inr (Sum.inr l))) = 0 := by
      calc _ = (∑ i, c1 (Sum.inl i) • fam (Sum.inl i) + ∑ j, c1 (Sum.inr j) • fam (Sum.inr (Sum.inl j))) -
          (∑ i, c2 (Sum.inl i) • fam (Sum.inl i) + ∑ l, c2 (Sum.inr l) • fam (Sum.inr (Sum.inr l))) := by
            simp_rw [sub_smul, neg_smul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
            abel
        _ = x - x := by rw [← hU_eq, ← hV_eq]
        _ = 0 := sub_self x
    let d : _ → ℝ := fun s => match s with
      | Sum.inl i => c1 (Sum.inl i) - c2 (Sum.inl i)
      | Sum.inr (Sum.inl j) => c1 (Sum.inr j)
      | Sum.inr (Sum.inr l) => -c2 (Sum.inr l)
    have hsum_d : ∑ s, d s • fam s = 0 := by
      simpa [d, Fintype.sum_sum_type, add_assoc] using hdiff
    have hd0 := Fintype.linearIndependent_iff.mp hfam_liR d hsum_d
    have hc1R : ∀ j, c1 (Sum.inr j) = 0 := fun j => hd0 (Sum.inr (Sum.inl j))
    have hx_eq : x = ∑ i, c1 (Sum.inl i) • fam (Sum.inl i) := by
      rw [hU_eq]; simp [hc1R]
    rw [hx_eq]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hi : ((bW i : WQ_sub) : VQ) ∈ WQ_sub := (bW i).2
    exact ⟨hi.1, hi.2⟩
  refine hWQ_spanR.trans (Submodule.span_le.mpr fun x hx => ?_)
  have hx_VQ : x ∈ VQ := hUQ_le hx.1
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx_VQ
  let N : ℕ := ∏ a ∈ c.support, (c a).den
  have hN_pos : 0 < N := Finset.prod_pos fun a _ => (c a).pos
  have hNx_L : (N : ℤ) • x ∈ L := by
    have hx_eq : x = ∑ a ∈ c.support, (c a : ℝ) • (b a : E) := by
      simpa [Finsupp.sum, ← Rat.cast_smul_eq_qsmul ℝ] using hc.symm
    rw [hx_eq, ← Int.cast_smul_eq_zsmul ℝ, Finset.smul_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [smul_smul]
    have hdiv : (c a).den ∣ N := Finset.dvd_prod_of_mem _ ha
    rcases hdiv with ⟨m, hm⟩
    have hmul : ((N : ℤ) : ℝ) * (c a : ℝ) = ((c a).num * (m : ℤ) : ℤ) := by
      have hq : (c a : ℝ) = ((c a).num : ℝ) / ((c a).den : ℝ) := by
        exact_mod_cast (c a).num_div_den.symm
      have hden_ne : ((c a).den : ℝ) ≠ 0 := by exact_mod_cast (c a).den_nz
      rw [hq, hm]
      push_cast
      field_simp [hden_ne]
    rw [hmul, Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ _ (b a).2
  have hx_U : x ∈ U := by
    rw [← hUQ_spanR]
    exact Submodule.subset_span hx.1
  have hx_V : x ∈ V := by
    rw [← hV'Q_spanR]
    exact Submodule.subset_span hx.2
  have hNx_UV : (N : ℤ) • x ∈ U ⊓ V := by
    rw [← Int.cast_smul_eq_zsmul ℝ]
    exact ⟨U.smul_mem _ hx_U, V.smul_mem _ hx_V⟩
  have hNx_mem : (N : ℤ) • x ∈ (L ⊓ (U ⊓ V).restrictScalars ℤ : Submodule ℤ E) :=
    ⟨hNx_L, hNx_UV⟩
  have hx_eq : x = ((N : ℝ)⁻¹) • (((N : ℤ) • x : E)) := by
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul]
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    simp [hN_ne]
  rw [hx_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hNx_mem)

end RationalProjDual

section ExteriorAndSubmodularity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- If `S : E →ₗ[ℝ] F` satisfies `‖S x‖ ≤ ‖x‖` for all `x`, then `S.singularValues i ≤ 1` for all `i`. -/
lemma singularValues_le_one_of_norm_le (S : E →ₗ[ℝ] F) (hS : ∀ x : E, ‖S x‖ ≤ ‖x‖) (i : ℕ) :
    S.singularValues i ≤ 1 := by
  by_cases hi : i < Module.finrank ℝ E
  · have heig := S.hasEigenvalue_adjoint_comp_self_sq_singularValues hi
    obtain ⟨v, hv_mem, hv_ne⟩ := heig.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    have hnorm_sq : ‖S v‖ ^ 2 = S.singularValues i ^ 2 * ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right S v (S v)]
      change inner ℝ v ((S.adjoint ∘ₗ S) v) = _
      rw [hv_mem, inner_smul_right, real_inner_self_eq_norm_sq]
      rfl
    have hle_sq : S.singularValues i ^ 2 * ‖v‖ ^ 2 ≤ 1 * ‖v‖ ^ 2 := by
      rw [one_mul, ← hnorm_sq]
      exact sq_le_sq' (by linarith [norm_nonneg (S v), norm_nonneg v]) (hS v)
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    have hsq : S.singularValues i ^ 2 ≤ 1 ^ 2 := by
      simpa using le_of_mul_le_mul_right hle_sq hv_pos
    nlinarith [S.singularValues_nonneg i]
  · rw [S.singularValues_of_finrank_le (not_lt.mp hi)]
    exact zero_le_one

private lemma orderEmbedding_fin_le {j n : ℕ} (e : Fin j ↪o Fin n) (a : Fin j) :
    (a : ℕ) ≤ (e a : ℕ) := by
  rcases a with ⟨a, ha⟩
  induction a with
  | zero => exact Nat.zero_le _
  | succ a ih =>
    have ha' : a < j := Nat.lt_of_succ_lt ha
    have h1 : a ≤ (e ⟨a, ha'⟩ : ℕ) := ih ha'
    have h2 : e ⟨a, ha'⟩ < e ⟨a + 1, ha⟩ := e.strictMono (by simp [Fin.lt_def])
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt h1 h2)

/-- Exterior power contraction bound: `‖(⋀^j S) ω‖ ≤ (∏ i < j, σ_i(S)) * ‖ω‖`. -/
theorem norm_exteriorPower_map_le_prod_singularValues (S : E →ₗ[ℝ] F) (j : ℕ)
    (ω : ⋀[ℝ]^j E) :
    ‖exteriorPower.map j S ω‖ ≤ (∏ i ∈ Finset.range j, S.singularValues i) * ‖ω‖ := by
  let n := Module.finrank ℝ E
  let hS_symm := S.isSymmetric_adjoint_comp_self
  let b : OrthonormalBasis (Fin n) ℝ E := hS_symm.eigenvectorBasis rfl
  let B : OrthonormalBasis (Set.powersetCard (Fin n) j) ℝ (⋀[ℝ]^j E) := b.exteriorPower j
  let u : Set.powersetCard (Fin n) j → ⋀[ℝ]^j F := fun s => exteriorPower.map j S (B s)
  have hu_inner : ∀ s t : Set.powersetCard (Fin n) j,
      inner ℝ (u s) (u t) = if s = t then (∏ i ∈ s.1, S.singularValues i) ^ 2 else 0 := by
    intro s t
    have hBs : B s = exteriorPower.ιMulti_family ℝ j b s := by
      dsimp [B]
      rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
        exteriorPower.coe_basis]
      rfl
    have hBt : B t = exteriorPower.ιMulti_family ℝ j b t := by
      dsimp [B]
      rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
        exteriorPower.coe_basis]
      rfl
    let sEmb := Set.powersetCard.ofFinEmbEquiv.symm s
    let tEmb := Set.powersetCard.ofFinEmbEquiv.symm t
    have hus : u s = exteriorPower.ιMulti ℝ j (fun a => S (b (sEmb a))) := by
      simp only [u, hBs, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti]
      rfl
    have hut : u t = exteriorPower.ιMulti ℝ j (fun c => S (b (tEmb c))) := by
      simp only [u, hBt, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti]
      rfl
    rw [hus, hut, exteriorPower.inner_ιMulti_ιMulti]
    have hS_inn : ∀ p q : Fin n,
        inner ℝ (S (b p)) (S (b q)) = if p = q then S.singularValues q ^ 2 else 0 := by
      intro p q
      rw [← LinearMap.adjoint_inner_right S (b p) (S (b q))]
      change inner ℝ (b p) ((S.adjoint ∘ₗ S) (b q)) = _
      rw [hS_symm.apply_eigenvectorBasis rfl q, ← S.sq_singularValues_fin rfl q,
        inner_smul_right, orthonormal_iff_ite.mp b.orthonormal p q]
      split_ifs <;> simp
    split_ifs with hst
    · subst hst
      have hdiag : (Matrix.of fun a c : Fin j => inner ℝ (S (b (sEmb c))) (S (b (sEmb a)))) =
          Matrix.diagonal (fun a : Fin j => S.singularValues (sEmb a) ^ 2) := by
        ext a c
        simp only [Matrix.of_apply, hS_inn, Matrix.diagonal_apply]
        split_ifs with h1 h2 h2
        · rw [h2]
        · exact absurd (sEmb.injective h1).symm h2
        · exact absurd (congrArg sEmb h2).symm h1
        · rfl
      rw [hdiag, Matrix.det_diagonal, Finset.prod_pow]
      have hprod : ∏ a : Fin j, S.singularValues (sEmb a) = ∏ i ∈ s.1, S.singularValues i := by
        exact Finset.prod_bij (fun a _ => sEmb a)
          (fun a _ => (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s (sEmb a)).mp
            (Set.mem_range_self a))
          (fun a₁ _ a₂ _ h => sEmb.injective h)
          (fun x hx => by
            obtain ⟨a, ha⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s x).mpr hx
            exact ⟨a, Finset.mem_univ a, ha⟩)
          (fun _ _ => rfl)
      rw [hprod]
    · obtain ⟨x, hxt, hxs⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne t s).mp (Ne.symm hst)
      obtain ⟨a, ha⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t x).mpr hxt
      apply Matrix.det_eq_zero_of_row_eq_zero a
      intro c
      simp only [Matrix.of_apply, hS_inn]
      have hne : sEmb c ≠ tEmb a := by
        intro h_eq
        apply hxs
        rw [← ha, ← h_eq]
        exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s (sEmb c)).mp
          (Set.mem_range_self c)
      simp [hne]
  have hω_exp : ω = ∑ s : Set.powersetCard (Fin n) j, B.repr ω s • B s :=
    (B.sum_repr ω).symm
  have hmap_exp : exteriorPower.map j S ω =
      ∑ s : Set.powersetCard (Fin n) j, B.repr ω s • u s := by
    conv_lhs => rw [hω_exp]
    simp [map_sum, map_smul, u]
  have hnorm_sq : ‖exteriorPower.map j S ω‖ ^ 2 =
      ∑ s : Set.powersetCard (Fin n) j, (B.repr ω s) ^ 2 * (∏ i ∈ s.1, S.singularValues i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hmap_exp, sum_inner]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [inner_sum]
    simp_rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hu_inner]
    rw [Finset.sum_eq_single s]
    · simp; ring
    · intro t _ hts
      simp [Ne.symm hts]
    · intro hs
      exact absurd (Finset.mem_univ s) hs
  have hterm_le : ∀ s : Set.powersetCard (Fin n) j,
      (∏ i ∈ s.1, S.singularValues i) ≤ ∏ i ∈ Finset.range j, S.singularValues i := by
    intro s
    let sEmb := Set.powersetCard.ofFinEmbEquiv.symm s
    have hprod_s : ∏ i ∈ s.1, S.singularValues i = ∏ a : Fin j, S.singularValues (sEmb a) := by
      symm
      exact Finset.prod_bij (fun a _ => sEmb a)
        (fun a _ => (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s (sEmb a)).mp
          (Set.mem_range_self a))
        (fun a₁ _ a₂ _ h => sEmb.injective h)
        (fun x hx => by
          obtain ⟨a, ha⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s x).mpr hx
          exact ⟨a, Finset.mem_univ a, ha⟩)
        (fun _ _ => rfl)
    have hprod_r : ∏ i ∈ Finset.range j, S.singularValues i = ∏ a : Fin j, S.singularValues a := by
      rw [← Fin.prod_univ_eq_prod_range]
    rw [hprod_s, hprod_r]
    refine Finset.prod_le_prod₀ (fun a _ => S.singularValues_nonneg _) fun a _ => ?_
    exact S.singularValues_antitone (orderEmbedding_fin_le sEmb a)
  have hnorm_ω : ‖ω‖ ^ 2 = ∑ s : Set.powersetCard (Fin n) j, (B.repr ω s) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [hω_exp]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [inner_sum]
    simp_rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, orthonormal_iff_ite.mp B.orthonormal]
    rw [Finset.sum_eq_single s]
    · simp; ring
    · intro t _ hts
      simp [Ne.symm hts]
    · intro hs
      exact absurd (Finset.mem_univ s) hs
  have hsq_le : ‖exteriorPower.map j S ω‖ ^ 2 ≤
      ((∏ i ∈ Finset.range j, S.singularValues i) * ‖ω‖) ^ 2 := by
    rw [mul_pow, hnorm_sq, hnorm_ω, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [mul_comm ((∏ i ∈ Finset.range j, S.singularValues i) ^ 2) _]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => S.singularValues_nonneg _) (hterm_le s) 2
  exact le_of_sq_le_sq hsq_le (mul_nonneg (Finset.prod_nonneg fun _ _ => S.singularValues_nonneg _) (norm_nonneg _))

theorem exteriorPower_opNorm_eq_prod_singularValues (S : E →ₗ[ℝ] F) (j : ℕ) :
    ‖(exteriorPower.map j S).toContinuousLinearMap‖ = ∏ i ∈ Finset.range j, S.singularValues i := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.prod_nonneg fun _ _ => S.singularValues_nonneg _) fun ω => ?_
    exact norm_exteriorPower_map_le_prod_singularValues S j ω
  · by_cases hj : j ≤ Module.finrank ℝ E
    · let n := Module.finrank ℝ E
      let b : OrthonormalBasis (Fin n) ℝ E := S.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
      let B : OrthonormalBasis (Set.powersetCard (Fin n) j) ℝ (⋀[ℝ]^j E) := b.exteriorPower j
      let s0_set : Finset (Fin n) := Finset.image (Fin.castLE hj) Finset.univ
      have hs0_card : s0_set.card = j := by
        rw [Finset.card_image_of_injective _ (Fin.castLE_injective hj), Finset.card_fin]
      let s0 : Set.powersetCard (Fin n) j := ⟨s0_set, hs0_card⟩
      have hB_norm : ‖B s0‖ = 1 := B.orthonormal.norm_eq_one s0
      have hmap_norm : ‖exteriorPower.map j S (B s0)‖ =
          ∏ i ∈ Finset.range j, S.singularValues i := by
        have hBs0 : B s0 = exteriorPower.ιMulti_family ℝ j b s0 := by
          dsimp [B]
          rw [← OrthonormalBasis.coe_toBasis, OrthonormalBasis.toBasis_exteriorPower,
            exteriorPower.coe_basis]
          rfl
        let sEmb := Set.powersetCard.ofFinEmbEquiv.symm s0
        have hus0 : exteriorPower.map j S (B s0) =
            exteriorPower.ιMulti ℝ j (fun a => S (b (sEmb a))) := by
          simp only [hBs0, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti]
          rfl
        have hS_inn : ∀ p q : Fin n,
            inner ℝ (S (b p)) (S (b q)) = if p = q then S.singularValues q ^ 2 else 0 := by
          intro p q
          rw [← LinearMap.adjoint_inner_right S (b p) (S (b q))]
          change inner ℝ (b p) ((S.adjoint ∘ₗ S) (b q)) = _
          rw [S.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl q,
            ← S.sq_singularValues_fin rfl q, inner_smul_right,
            orthonormal_iff_ite.mp b.orthonormal p q]
          split_ifs <;> simp
        have hnorm_sq : ‖exteriorPower.map j S (B s0)‖ ^ 2 =
            (∏ i ∈ Finset.range j, S.singularValues i) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, hus0, exteriorPower.inner_ιMulti_ιMulti]
          have hdiag : (Matrix.of fun a c : Fin j => inner ℝ (S (b (sEmb c))) (S (b (sEmb a)))) =
              Matrix.diagonal (fun a : Fin j => S.singularValues (sEmb a) ^ 2) := by
            ext a c
            simp only [Matrix.of_apply, hS_inn, Matrix.diagonal_apply]
            split_ifs with h1 h2 h2
            · rw [h2]
            · exact absurd (sEmb.injective h1).symm h2
            · exact absurd (congrArg sEmb h2).symm h1
            · rfl
          rw [hdiag, Matrix.det_diagonal, Finset.prod_pow]
          congr 1
          have hbij : ∏ a : Fin j, S.singularValues (sEmb a) = ∏ i ∈ s0_set, S.singularValues i := by
            exact Finset.prod_bij (fun a _ => sEmb a)
              (fun a _ => (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s0 (sEmb a)).mp
                (Set.mem_range_self a))
              (fun a₁ _ a₂ _ h => sEmb.injective h)
              (fun x hx => by
                obtain ⟨a, ha⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s0 x).mpr hx
                exact ⟨a, Finset.mem_univ a, ha⟩)
              (fun _ _ => rfl)
          rw [hbij]
          have hbij2 : ∏ i ∈ s0_set, S.singularValues i = ∏ a : Fin j, S.singularValues (Fin.castLE hj a) := by
            simpa [s0_set] using Finset.prod_image (f := fun i : Fin n => S.singularValues i)
              (g := Fin.castLE hj) (s := Finset.univ)
              (fun x _ y _ h => Fin.castLE_injective hj h)
          rw [hbij2, ← Fin.prod_univ_eq_prod_range]
          rfl
        have hnonneg : 0 ≤ ∏ i ∈ Finset.range j, S.singularValues i :=
          Finset.prod_nonneg fun _ _ => S.singularValues_nonneg _
        calc ‖exteriorPower.map j S (B s0)‖
            = Real.sqrt (‖exteriorPower.map j S (B s0)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ = Real.sqrt ((∏ i ∈ Finset.range j, S.singularValues i) ^ 2) := by rw [hnorm_sq]
          _ = ∏ i ∈ Finset.range j, S.singularValues i := Real.sqrt_sq hnonneg
      calc ∏ i ∈ Finset.range j, S.singularValues i
          = ‖(exteriorPower.map j S).toContinuousLinearMap (B s0)‖ := hmap_norm.symm
        _ ≤ ‖(exteriorPower.map j S).toContinuousLinearMap‖ * ‖B s0‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖(exteriorPower.map j S).toContinuousLinearMap‖ := by rw [hB_norm, mul_one]
    · have hlt : Module.finrank ℝ E < j := not_le.mp hj
      have hzero : S.singularValues (Module.finrank ℝ E) = 0 :=
        S.singularValues_of_finrank_le le_rfl
      have hprod0 : ∏ i ∈ Finset.range j, S.singularValues i = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hlt) hzero
      rw [hprod0]
      exact norm_nonneg ((exteriorPower.map j S).toContinuousLinearMap)

/-- Orthogonal projection does not increase Gram determinant. -/
lemma gram_det_proj_le {m : ℕ} (v : Fin m → E) (W : Submodule ℝ E) :
    Real.sqrt (Matrix.gram ℝ (fun i => W.starProjection (v i))).det ≤
      Real.sqrt (Matrix.gram ℝ v).det := by
  let g : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] E :=
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.constr ℝ v
  let P : E →ₗ[ℝ] E := W.starProjection.toLinearMap
  let bu := EuclideanSpace.basisFun (Fin m) ℝ
  have hgv : ∀ i, g (bu i) = v i := fun i => by
    simp [g, bu]
  have hg_normDet : g.normDet ^ 2 = (Matrix.gram ℝ v).det := by
    simpa [Matrix.gram_apply, hgv] using LinearMap.normDet_sq_eq_det_gram g bu
  have hPg_normDet : (P ∘ₗ g).normDet ^ 2 =
      (Matrix.gram ℝ (fun i => W.starProjection (v i))).det := by
    simpa [Matrix.gram_apply, P, hgv] using LinearMap.normDet_sq_eq_det_gram (P ∘ₗ g) bu
  have hcomp : (P ∘ₗ g).normDet = (P.domRestrict g.range).normDet * g.normDet :=
    LinearMap.normDet_comp g P
  have hP_le : (P.domRestrict g.range).normDet ≤ 1 := by
    rw [LinearMap.normDet_eq_prod_singularValues]
    refine Finset.prod_le_one₀ (fun i _ => LinearMap.singularValues_nonneg _ i) fun i _ => ?_
    refine singularValues_le_one_of_norm_le (P.domRestrict g.range) (fun x => ?_) i
    exact Submodule.norm_starProjection_apply_le W x.1
  have hnormDet_le : (P ∘ₗ g).normDet ≤ g.normDet := by
    rw [hcomp]
    exact mul_le_of_le_one_left g.normDet_nonneg hP_le
  rw [← Real.sqrt_sq (LinearMap.normDet_nonneg (P ∘ₗ g)), hPg_normDet,
    ← Real.sqrt_sq (LinearMap.normDet_nonneg g), hg_normDet] at hnormDet_le
  exact hnormDet_le

/-- Submodularity of covolume on rational subspaces of a discrete lattice `L`. -/
theorem latticeDet_sup_mul_inf_le {L : Submodule ℤ E} [DiscreteTopology L]
    {U V : Submodule ℝ E} (hU : IsRationalSubspace L U) (hV : IsRationalSubspace L V) :
    latticeDet (L ⊓ (U ⊔ V).restrictScalars ℤ) * latticeDet (L ⊓ (U ⊓ V).restrictScalars ℤ) ≤
      latticeDet (L ⊓ U.restrictScalars ℤ) * latticeDet (L ⊓ V.restrictScalars ℤ) := by
  let W : Submodule ℝ E := U ⊓ V
  have hW : IsRationalSubspace L W := hU.inf hV
  have hUV : IsRationalSubspace L (U ⊔ V) := hU.sup hV
  let ΓU : Submodule ℤ E := L ⊓ U.restrictScalars ℤ
  let ΓV : Submodule ℤ E := L ⊓ V.restrictScalars ℤ
  let ΓW : Submodule ℤ E := L ⊓ W.restrictScalars ℤ
  let ΓS : Submodule ℤ E := L ⊓ (U ⊔ V).restrictScalars ℤ
  have : DiscreteTopology ΓU := discreteTopology_of_le inf_le_left
  have : DiscreteTopology ΓV := discreteTopology_of_le inf_le_left
  have : DiscreteTopology ΓW := discreteTopology_of_le inf_le_left
  have : DiscreteTopology ΓS := discreteTopology_of_le inf_le_left
  have hW_in_ΓU : IsRationalSubspace ΓU W := by
    unfold IsRationalSubspace
    have : ΓU ⊓ W.restrictScalars ℤ = ΓW := by
      ext x; simp only [ΓU, ΓW, W, Submodule.mem_inf, Submodule.restrictScalars_mem]; tauto
    rw [this]; exact hW
  have hW_in_ΓV : IsRationalSubspace ΓV W := by
    unfold IsRationalSubspace
    have : ΓV ⊓ W.restrictScalars ℤ = ΓW := by
      ext x; simp only [ΓV, ΓW, W, Submodule.mem_inf, Submodule.restrictScalars_mem]; tauto
    rw [this]; exact hW
  have hW_in_ΓS : IsRationalSubspace ΓS W := by
    unfold IsRationalSubspace
    have : ΓS ⊓ W.restrictScalars ℤ = ΓW := by
      ext x
      simp only [ΓS, ΓW, W, Submodule.mem_inf, Submodule.restrictScalars_mem]
      constructor
      · rintro ⟨⟨hxL, _⟩, hxU, hxV⟩; exact ⟨hxL, hxU, hxV⟩
      · rintro ⟨hxL, hxU, hxV⟩; exact ⟨⟨hxL, Submodule.mem_sup_left hxU⟩, hxU, hxV⟩
    rw [this]; exact hW
  have hΓU_inf_W : ΓU ⊓ W.restrictScalars ℤ = ΓW := by
    ext x; simp only [ΓU, ΓW, W, Submodule.mem_inf, Submodule.restrictScalars_mem]; tauto
  have hΓV_inf_W : ΓV ⊓ W.restrictScalars ℤ = ΓW := by
    ext x; simp only [ΓV, ΓW, W, Submodule.mem_inf, Submodule.restrictScalars_mem]; tauto
  have hΓS_inf_W : ΓS ⊓ W.restrictScalars ℤ = ΓW := by
    ext x
    simp only [ΓS, ΓW, W, Submodule.mem_inf, Submodule.restrictScalars_mem]
    exact ⟨fun ⟨⟨hxL, _⟩, hxU, hxV⟩ => ⟨hxL, hxU, hxV⟩,
      fun ⟨hxL, hxU, hxV⟩ => ⟨⟨hxL, Submodule.mem_sup_left hxU⟩, hxU, hxV⟩⟩
  have hfacU := latticeDet_eq_mul_proj hW_in_ΓU
  have hfacV := latticeDet_eq_mul_proj hW_in_ΓV
  have hfacS := latticeDet_eq_mul_proj hW_in_ΓS
  rw [hΓU_inf_W] at hfacU
  rw [hΓV_inf_W] at hfacV
  rw [hΓS_inf_W] at hfacS
  let P₁ := projLattice ΓU W
  let P₂ := projLattice ΓV W
  let PS := projLattice ΓS W
  have : DiscreteTopology P₁ := projLattice_discrete_of_rational hW_in_ΓU
  have : DiscreteTopology P₂ := projLattice_discrete_of_rational hW_in_ΓV
  have : DiscreteTopology PS := projLattice_discrete_of_rational hW_in_ΓS
  have hP₁_le : P₁ ≤ PS := Submodule.map_mono fun x hx => ⟨hx.1, Submodule.mem_sup_left hx.2⟩
  have hP₂_le : P₂ ≤ PS := Submodule.map_mono fun x hx => ⟨hx.1, Submodule.mem_sup_right hx.2⟩
  have hsup_le : P₁ ⊔ P₂ ≤ PS := sup_le hP₁_le hP₂_le
  have hspan_P₁ : latticeSpan P₁ = U ⊓ Wᗮ := by
    rw [latticeSpan_projLattice hW_in_ΓU.le_latticeSpan]
    have : latticeSpan ΓU = U := hU
    rw [this]
  have hspan_P₂ : latticeSpan P₂ = V ⊓ Wᗮ := by
    rw [latticeSpan_projLattice hW_in_ΓV.le_latticeSpan]
    have : latticeSpan ΓV = V := hV
    rw [this]
  have hspan_PS : latticeSpan PS = (U ⊔ V) ⊓ Wᗮ := by
    rw [latticeSpan_projLattice hW_in_ΓS.le_latticeSpan]
    have : latticeSpan ΓS = U ⊔ V := hUV
    rw [this]
  have hspan_sup : latticeSpan (P₁ ⊔ P₂) = latticeSpan PS := by
    rw [hspan_PS]
    apply le_antisymm
    · rw [latticeSpan, Submodule.span_le]
      rintro x hx
      have hx' : x ∈ latticeSpan P₁ ⊔ latticeSpan P₂ := by
        rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
        exact Submodule.mem_sup.mpr ⟨a, Submodule.subset_span ha, b, Submodule.subset_span hb, rfl⟩
      rcases Submodule.mem_sup.mp hx' with ⟨a, ha, b, hb, rfl⟩
      rw [hspan_P₁] at ha
      rw [hspan_P₂] at hb
      exact ⟨Submodule.add_mem _ (Submodule.mem_sup_left ha.1) (Submodule.mem_sup_right hb.1),
        Wᗮ.add_mem ha.2 hb.2⟩
    · rintro x ⟨hx_sup, hx_Wperp⟩
      rcases Submodule.mem_sup.mp hx_sup with ⟨u, hu, v, hv, rfl⟩
      have hproj_u : Wᗮ.starProjection u ∈ U ⊓ Wᗮ := by
        refine ⟨?_, Submodule.starProjection_apply_mem Wᗮ u⟩
        have hdecomp : u = W.starProjection u + Wᗮ.starProjection u :=
          (W.starProjection_add_starProjection_orthogonal u).symm
        have hWu : (W.starProjection u : E) ∈ U := (Submodule.starProjection_apply_mem W u).1
        have heq : (Wᗮ.starProjection u : E) = u - W.starProjection u :=
          eq_sub_of_add_eq' hdecomp.symm
        rw [heq]
        exact U.sub_mem hu hWu
      have hproj_v : Wᗮ.starProjection v ∈ V ⊓ Wᗮ := by
        refine ⟨?_, Submodule.starProjection_apply_mem Wᗮ v⟩
        have hdecomp : v = W.starProjection v + Wᗮ.starProjection v :=
          (W.starProjection_add_starProjection_orthogonal v).symm
        have hWv : (W.starProjection v : E) ∈ V := (Submodule.starProjection_apply_mem W v).2
        have heq : (Wᗮ.starProjection v : E) = v - W.starProjection v :=
          eq_sub_of_add_eq' hdecomp.symm
        rw [heq]
        exact V.sub_mem hv hWv
      have hx_eq : u + v = (Wᗮ.starProjection u : E) + (Wᗮ.starProjection v : E) := by
        rw [← map_add]
        exact (Submodule.starProjection_eq_self_iff.mpr hx_Wperp).symm
      rw [hx_eq]
      have h1 : (Wᗮ.starProjection u : E) ∈ latticeSpan (P₁ ⊔ P₂) := by
        rw [← hspan_P₁] at hproj_u
        exact Submodule.span_mono (fun y hy => Submodule.mem_sup_left hy) hproj_u
      have h2 : (Wᗮ.starProjection v : E) ∈ latticeSpan (P₁ ⊔ P₂) := by
        rw [← hspan_P₂] at hproj_v
        exact Submodule.span_mono (fun y hy => Submodule.mem_sup_right hy) hproj_v
      exact (latticeSpan (P₁ ⊔ P₂)).add_mem h1 h2
  have hPS_le_sup : latticeDet PS ≤ latticeDet (P₁ ⊔ P₂) :=
    latticeDet_le_of_le_same_span hsup_le hspan_sup
  -- Now bound latticeDet (P₁ ⊔ P₂) ≤ latticeDet P₁ * latticeDet P₂
  have hdisj : (U ⊓ Wᗮ) ⊓ (V ⊓ Wᗮ) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨hxU, hxWp⟩, ⟨hxV, _⟩⟩
    have hxW : x ∈ W := ⟨hxU, hxV⟩
    exact Submodule.disjoint_def.mp W.orthogonal_disjoint x hxW hxWp
  have : DiscreteTopology (P₁ ⊔ P₂ : Submodule ℤ E) := discreteTopology_of_le hsup_le
  obtain ⟨b₁⟩ := discrete_exists_zBasis P₁
  obtain ⟨b₂⟩ := discrete_exists_zBasis P₂
  let m₁ := latticeRank P₁
  let m₂ := latticeRank P₂
  let inc₁ : P₁ →ₗ[ℤ] (P₁ ⊔ P₂ : Submodule ℤ E) := Submodule.inclusion le_sup_left
  let inc₂ : P₂ →ₗ[ℤ] (P₁ ⊔ P₂ : Submodule ℤ E) := Submodule.inclusion le_sup_right
  let fam : Fin m₁ ⊕ Fin m₂ → (P₁ ⊔ P₂ : Submodule ℤ E) := Sum.elim (inc₁ ∘ b₁) (inc₂ ∘ b₂)
  have hfam_li : LinearIndependent ℤ fam := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type] at hc
    let s1 : E := ∑ i, c (Sum.inl i) • (b₁ i : E)
    let s2 : E := ∑ j, c (Sum.inr j) • (b₂ j : E)
    have hs1_P1 : s1 ∈ latticeSpan P₁ :=
      Submodule.sum_mem _ fun i _ => by
        rw [← Int.cast_smul_eq_zsmul ℝ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (b₁ i).2)
    have hs2_P2 : s2 ∈ latticeSpan P₂ :=
      Submodule.sum_mem _ fun j _ => by
        rw [← Int.cast_smul_eq_zsmul ℝ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (b₂ j).2)
    have hs_eq : s1 + s2 = 0 := by
      have := congrArg (fun u : (P₁ ⊔ P₂ : Submodule ℤ E) => (u : E)) hc
      simpa [s1, s2, fam, inc₁, inc₂] using this
    have hs1_in_P2 : s1 ∈ latticeSpan P₂ := by
      rw [eq_neg_of_add_eq_zero_left hs_eq]
      exact (latticeSpan P₂).neg_mem hs2_P2
    have hs1_0 : s1 = 0 := by
      rw [hspan_P₁] at hs1_P1
      rw [hspan_P₂] at hs1_in_P2
      have hbot : s1 ∈ (⊥ : Submodule ℝ E) := hdisj ▸ ⟨hs1_P1, hs1_in_P2⟩
      exact (Submodule.mem_bot ℝ).mp hbot
    have hs2_0 : s2 = 0 := by
      rw [hs1_0, zero_add] at hs_eq; exact hs_eq
    have hc1 : ∀ i, c (Sum.inl i) = 0 := by
      have : ∑ i, c (Sum.inl i) • b₁ i = 0 := by
        ext; simpa [s1] using hs1_0
      exact Fintype.linearIndependent_iff.mp b₁.linearIndependent _ this
    have hc2 : ∀ j, c (Sum.inr j) = 0 := by
      have : ∑ j, c (Sum.inr j) • b₂ j = 0 := by
        ext; simpa [s2] using hs2_0
      exact Fintype.linearIndependent_iff.mp b₂.linearIndependent _ this
    rintro (i | j)
    · exact hc1 i
    · exact hc2 j
  have hfam_sp : ⊤ ≤ Submodule.span ℤ (Set.range fam) := by
    intro x _
    rcases Submodule.mem_sup.mp x.2 with ⟨a, ha, b, hb, hab⟩
    obtain ⟨c1, hc1⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (b₁.span_eq ▸ Submodule.mem_top : (⟨a, ha⟩ : P₁) ∈ Submodule.span ℤ (Set.range b₁))
    obtain ⟨c2, hc2⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (b₂.span_eq ▸ Submodule.mem_top : (⟨b, hb⟩ : P₂) ∈ Submodule.span ℤ (Set.range b₂))
    have hx_eq : x = ∑ i, c1 i • fam (Sum.inl i) + ∑ j, c2 j • fam (Sum.inr j) := by
      ext
      have h1 : a = ∑ i, c1 i • (b₁ i : E) := by
        have := congrArg (fun u : P₁ => (u : E)) hc1
        simpa [Finsupp.sum_fintype] using this.symm
      have h2 : b = ∑ j, c2 j • (b₂ j : E) := by
        have := congrArg (fun u : P₂ => (u : E)) hc2
        simpa [Finsupp.sum_fintype] using this.symm
      simpa [fam, inc₁, inc₂, hab] using congrArg₂ (· + ·) h1 h2
    rw [hx_eq]
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩))
  let b_sup_sum := Module.Basis.mk hfam_li hfam_sp
  let b_sup : Module.Basis (Fin (m₁ + m₂)) ℤ (P₁ ⊔ P₂ : Submodule ℤ E) :=
    b_sup_sum.reindex finSumFinEquiv
  have hdet_sup : latticeDet (P₁ ⊔ P₂) ≤ latticeDet P₁ * latticeDet P₂ := by
    rw [latticeDet_eq_of_basis_card b_sup, latticeDet_eq_of_basis b₁, latticeDet_eq_of_basis b₂]
    have hdet_sub : (Matrix.gram ℝ (fun k => (b_sup k : E))).det =
        (Matrix.gram ℝ (fun y => (fam y : E))).det := by
      have hgr : Matrix.gram ℝ (fun y => (fam y : E)) =
          (Matrix.gram ℝ (fun k => (b_sup k : E))).submatrix finSumFinEquiv finSumFinEquiv := by
        ext a b
        simp [b_sup, b_sup_sum, Matrix.gram_apply]
      rw [hgr, Matrix.det_submatrix_equiv_self]
    let S₁ := latticeSpan P₁
    let b₁_real := zBasisToRealBasis b₁
    let b₂' : Fin m₂ → E := fun j => S₁ᗮ.starProjection (b₂ j : E)
    let orth : Fin m₁ ⊕ Fin m₂ → E := Sum.elim (fun i => (b₁ i : E)) b₂'
    let A : Matrix (Fin m₁) (Fin m₂) ℝ := fun i j => b₁_real.repr (S₁.orthogonalProjectionOnto (b₂ j : E)) i
    let T : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ := Matrix.fromBlocks 1 A 0 1
    have hfam_orth : ∀ y : Fin m₁ ⊕ Fin m₂,
        (fam y : E) = ∑ x : Fin m₁ ⊕ Fin m₂, T x y • orth x := by
      rintro (i | j)
      · simp [fam, inc₁, T, orth, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
          Matrix.one_apply]
      · have hdecomp : (b₂ j : E) = (S₁.orthogonalProjectionOnto (b₂ j : E) : E) + b₂' j := by
          have h := (S₁.starProjection_add_starProjection_orthogonal (b₂ j : E)).symm
          rwa [Submodule.starProjection_apply] at h
        have hS₁_sum : (S₁.orthogonalProjectionOnto (b₂ j : E) : E) = ∑ i : Fin m₁, A i j • (b₁ i : E) := by
          have h := congrArg (fun u : S₁ => (u : E)) (b₁_real.sum_repr (S₁.orthogonalProjectionOnto (b₂ j : E))).symm
          simp only [Submodule.coe_sum, SetLike.val_smul] at h
          simpa only [A, b₁_real, zBasisToRealBasis_coe] using h
        simp only [fam, Sum.elim_inr, Function.comp_apply, inc₂, Submodule.coe_inclusion,
          Fintype.sum_sum_type, T, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
          Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, orth]
        rw [hdecomp, hS₁_sum]
        rfl
    have hgram_T : Matrix.gram ℝ (fun y => (fam y : E)) = Tᵀ * Matrix.gram ℝ orth * T := by
      ext x y
      simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [hfam_orth x, hfam_orth y, sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have hT_det : T.det = 1 := by simp [T]
    have hgram_orth : Matrix.gram ℝ orth =
        Matrix.fromBlocks (Matrix.gram ℝ (fun i => (b₁ i : E))) 0 0 (Matrix.gram ℝ b₂') := by
      ext (i | i) (j | j)
      · simp [orth, Matrix.gram_apply]
      · simp only [orth, Matrix.gram_apply, Sum.elim_inl, Sum.elim_inr,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have hiS : (b₁ i : E) ∈ S₁ := Submodule.subset_span (b₁ i).2
        have hjSp : b₂' j ∈ S₁ᗮ := Submodule.starProjection_apply_mem S₁ᗮ _
        exact hjSp (b₁ i : E) hiS
      · simp only [orth, Matrix.gram_apply, Sum.elim_inr, Sum.elim_inl,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have hjS : (b₁ j : E) ∈ S₁ := Submodule.subset_span (b₁ j).2
        have hiSp : b₂' i ∈ S₁ᗮ := Submodule.starProjection_apply_mem S₁ᗮ _
        rw [real_inner_comm]
        exact hiSp (b₁ j : E) hjS
      · simp [orth, Matrix.gram_apply]
    have hdet_final : (Matrix.gram ℝ (fun k => (b_sup k : E))).det =
        (Matrix.gram ℝ (fun i => (b₁ i : E))).det * (Matrix.gram ℝ b₂').det := by
      rw [hdet_sub, hgram_T, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hT_det,
        one_mul, mul_one, hgram_orth, Matrix.det_fromBlocks_zero₂₁]
    rw [hdet_final, Real.sqrt_mul (Matrix.posSemidef_gram ℝ (fun i => (b₁ i : E))).det_nonneg]
    exact mul_le_mul_of_nonneg_left (gram_det_proj_le (fun j => (b₂ j : E)) S₁ᗮ)
      (Real.sqrt_nonneg _)
  -- Note: cancel latticeDet ΓW using positivity (Wait: actually we can multiply by latticeDet ΓW?
  -- Wait: hfacS gave ΓS = ΓW * PS, and we want ΓS * ΓW ≤ ΓU * ΓV!)
  calc latticeDet ΓS * latticeDet ΓW
      = (latticeDet ΓW * latticeDet PS) * latticeDet ΓW := by rw [hfacS]
    _ = latticeDet ΓW * latticeDet ΓW * latticeDet PS := by ring
    _ ≤ latticeDet ΓW * latticeDet ΓW * latticeDet (P₁ ⊔ P₂) :=
        mul_le_mul_of_nonneg_left hPS_le_sup (mul_nonneg (latticeDet_nonneg _) (latticeDet_nonneg _))
    _ ≤ latticeDet ΓW * latticeDet ΓW * (latticeDet P₁ * latticeDet P₂) :=
        mul_le_mul_of_nonneg_left hdet_sup (mul_nonneg (latticeDet_nonneg _) (latticeDet_nonneg _))
    _ = (latticeDet ΓW * latticeDet P₁) * (latticeDet ΓW * latticeDet P₂) := by ring
    _ = latticeDet ΓU * latticeDet ΓV := by rw [← hfacU, ← hfacV]

end ExteriorAndSubmodularity

private lemma exterior_finite_of_basis_bound {V ι : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Fintype ι] [DecidableEq ι]
    (m : ℕ) (B : Module.Basis (Set.powersetCard ι m) ℝ (⋀[ℝ]^m V))
    (B0 : OrthonormalBasis (Set.powersetCard ι m) ℝ (⋀[ℝ]^m V))
    (r0 : ℝ) (hr0 : 0 ≤ r0) :
    ∃ S : Set (⋀[ℝ]^m V), S.Finite ∧ ∀ ω : ⋀[ℝ]^m V,
      (∀ s, ∃ z : ℤ, B.repr ω s = (z : ℝ)) → ‖ω‖ ≤ r0 → ω ∈ S := by
  let κ := Set.powersetCard ι m
  obtain ⟨N, hN⟩ := exists_nat_ge (∑ s : κ, ∑ t : κ, r0 * |B.repr (B0 t) s|)
  let M : ℤ := (N : ℤ)
  let F_coeffs : Finset (κ → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-M) M)
  let g : (κ → ℤ) → ⋀[ℝ]^m V := fun z => ∑ s : κ, (z s : ℝ) • B s
  refine ⟨g '' (F_coeffs : Set (κ → ℤ)), (Finset.finite_toSet F_coeffs).image g, fun ω hω_int hω_le => ?_⟩
  let z : κ → ℤ := fun s => (hω_int s).choose
  have hz : ∀ s : κ, B.repr ω s = (z s : ℝ) := fun s => (hω_int s).choose_spec
  have hω_eq : g z = ω := by
    dsimp only [g]
    conv_rhs => rw [← B.sum_repr ω]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hz s]
  have hz_mem : z ∈ F_coeffs := by
    rw [Fintype.mem_piFinset]
    intro s
    rw [Finset.mem_Icc]
    have hω_B0 : ω = ∑ t : κ, B0.repr ω t • B0 t := (B0.sum_repr ω).symm
    have hB_exp : B.repr ω s = ∑ t : κ, B0.repr ω t * B.repr (B0 t) s := by
      conv_lhs => rw [hω_B0, map_sum]
      simp [map_smul, smul_eq_mul]
    have hB0_bd : ∀ t : κ, |B0.repr ω t| ≤ r0 := by
      intro t
      rw [B0.repr_apply_apply]
      calc |⟪B0 t, ω⟫_ℝ| ≤ ‖B0 t‖ * ‖ω‖ := abs_real_inner_le_norm (B0 t) ω
        _ = ‖ω‖ := by rw [B0.norm_eq_one t, one_mul]
        _ ≤ r0 := hω_le
    have h_abs : |(z s : ℝ)| ≤ (M : ℝ) := by
      rw [← hz s, hB_exp]
      have h1 : |∑ t : κ, B0.repr ω t * B.repr (B0 t) s| ≤
          ∑ t : κ, |B0.repr ω t * B.repr (B0 t) s| := Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ t : κ, |B0.repr ω t * B.repr (B0 t) s| =
          ∑ t : κ, |B0.repr ω t| * |B.repr (B0 t) s| :=
        Finset.sum_congr rfl fun t _ => abs_mul _ _
      have h3 : ∑ t : κ, |B0.repr ω t| * |B.repr (B0 t) s| ≤
          ∑ t : κ, r0 * |B.repr (B0 t) s| :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hB0_bd t) (abs_nonneg _)
      have h4 : ∑ t : κ, r0 * |B.repr (B0 t) s| ≤
          ∑ s' : κ, ∑ t : κ, r0 * |B.repr (B0 t) s'| :=
        Finset.single_le_sum (f := fun s' => ∑ t : κ, r0 * |B.repr (B0 t) s'|)
          (fun s' _ => Finset.sum_nonneg fun t _ => mul_nonneg hr0 (abs_nonneg _))
          (Finset.mem_univ s)
      have h5 : (∑ s' : κ, ∑ t : κ, r0 * |B.repr (B0 t) s'|) ≤ (M : ℝ) := by
        simpa [M] using hN
      exact h1.trans (h2.symm ▸ h3.trans (h4.trans h5))
    have h_le2 := abs_le.mp h_abs
    have hlo : ((-M : ℤ) : ℝ) ≤ (z s : ℝ) := by rw [Int.cast_neg]; exact h_le2.1
    exact ⟨Int.cast_le.mp hlo, Int.cast_le.mp h_le2.2⟩
  exact ⟨z, hz_mem, hω_eq⟩

section CanonicalCuts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma cutObjective_pos {L : Submodule ℤ E} [DiscreteTopology L] {g : ℝ} (hg : 0 < g)
    (U : Submodule ℝ E) : 0 < cutObjective L g U := by
  unfold cutObjective
  have : DiscreteTopology (L ⊓ U.restrictScalars ℤ : Submodule ℤ E) :=
    discreteTopology_of_le inf_le_left
  exact mul_pos (latticeDet_pos _) (Real.rpow_pos_of_pos hg _)

private lemma rational_subspace_to_exterior (L : Submodule ℤ E) [DiscreteTopology L]
    (bL : Module.Basis (Fin (latticeRank L)) ℤ L)
    (m : ℕ) (U : Submodule ℝ E) (hU_rat : IsRationalSubspace L U) (hU_dim : Module.finrank ℝ U = m) :
    ∃ ω : ⋀[ℝ]^m (latticeSpan L),
      ω ∈ Submodule.span ℤ (Set.range ((zBasisToRealBasis bL).exteriorPower m)) ∧
      ω ≠ 0 ∧ ‖ω‖ = latticeDet (L ⊓ U.restrictScalars ℤ) := by
  let bR := zBasisToRealBasis bL
  let B_ext := bR.exteriorPower m
  let Λ_ext : Submodule ℤ (⋀[ℝ]^m (latticeSpan L)) := Submodule.span ℤ (Set.range B_ext)
  let LU : Submodule ℤ E := L ⊓ U.restrictScalars ℤ
  have : DiscreteTopology LU := discreteTopology_of_le inf_le_left
  have hrank_LU : latticeRank LU = m := by
    rw [latticeRank, show latticeSpan LU = U from hU_rat]
    exact hU_dim
  obtain ⟨bU⟩ := discrete_exists_zBasis LU
  let bU' : Module.Basis (Fin m) ℤ LU :=
    bU.reindex (Fin.castOrderIso hrank_LU).toEquiv
  let vU : Fin m → latticeSpan L := fun i => ⟨(bU' i : E), Submodule.subset_span (bU' i).2.1⟩
  let ω : ⋀[ℝ]^m (latticeSpan L) := exteriorPower.ιMulti ℝ m vU
  refine ⟨ω, ?_, ?_, ?_⟩
  · have hω_coord : ∀ s : Set.powersetCard (Fin (latticeRank L)) m, ∃ z : ℤ, B_ext.repr ω s = (z : ℝ) := by
      intro s
      rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
      have hentry : ∀ i j : Fin m, ∃ c : ℤ,
          bR.coord (Set.powersetCard.ofFinEmbEquiv.symm s j) (vU i) = (c : ℝ) := by
        intro i j
        let a := Set.powersetCard.ofFinEmbEquiv.symm s j
        let x : L := ⟨(bU' i : E), (bU' i).2.1⟩
        obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
          (bL.span_eq ▸ Submodule.mem_top : x ∈ Submodule.span ℤ (Set.range bL))
        rw [Finsupp.sum_fintype c (fun t r => r • bL t) (fun _ => zero_smul _ _)] at hc
        have hvi_eq : vU i = ∑ t : Fin (latticeRank L), (c t : ℝ) • bR t := by
          apply Subtype.ext
          have hcoe := congrArg (fun u : L => (u : E)) hc
          simp only [Submodule.coe_sum, SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ] at hcoe
          have hcoe2 : (vU i : E) = ∑ t : Fin (latticeRank L), (c t : ℝ) • ((bR t : latticeSpan L) : E) := by
            simpa only [zBasisToRealBasis_coe, bR] using hcoe.symm
          simpa only [Submodule.coe_sum, SetLike.val_smul] using hcoe2
        refine ⟨c a, ?_⟩
        rw [Module.Basis.coord_apply, hvi_eq, map_sum]
        simp only [map_smul, Module.Basis.repr_self, FunLike.coe_sum, Finset.sum_apply,
          smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
      let M : Matrix (Fin m) (Fin m) ℤ := fun i j => (hentry i j).choose
      refine ⟨M.det, ?_⟩
      have hmat : (Matrix.of fun i j => bR.coord (Set.powersetCard.ofFinEmbEquiv.symm s j) (vU i)) =
          M.map (Int.castRingHom ℝ) := by
        ext i j
        exact (hentry i j).choose_spec
      rw [hmat]
      exact ((Int.castRingHom ℝ).map_det M).symm
    rw [← B_ext.sum_repr ω]
    refine Submodule.sum_mem _ fun s _ => ?_
    obtain ⟨z, hz⟩ := hω_coord s
    rw [hz, Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ z (Submodule.subset_span ⟨s, rfl⟩)
  · intro h0
    have hnorm0 : ‖ω‖ = 0 := by simp [h0]
    have hgram_eq : Matrix.gram ℝ vU = Matrix.gram ℝ (fun i => (bU' i : E)) := by
      ext a c; rfl
    have hsq : ‖ω‖ ^ 2 = (Matrix.gram ℝ (fun i => (bU' i : E))).det := by
      rw [← real_inner_self_eq_norm_sq ω, exteriorPower.inner_ιMulti_self, hgram_eq]
    have hpos : 0 < (Matrix.gram ℝ (fun i => (bU' i : E))).det :=
      (Matrix.posDef_gram_of_linearIndependent (linearIndependent_of_zBasis bU')).det_pos
    linarith [show ‖ω‖ ^ 2 = 0 by simp [hnorm0]]
  · rw [latticeDet_eq_of_basis_card bU']
    have hgram_eq : Matrix.gram ℝ vU = Matrix.gram ℝ (fun i => (bU' i : E)) := by
      ext a c; rfl
    have hsq : ‖ω‖ ^ 2 = (Matrix.gram ℝ (fun i => (bU' i : E))).det := by
      rw [← real_inner_self_eq_norm_sq ω, exteriorPower.inner_ιMulti_self, hgram_eq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Existence of a covolume minimizer among rational subspaces of a fixed dimension `m`. -/
private lemma exists_min_latticeDet_of_finrank (L : Submodule ℤ E) [DiscreteTopology L]
    (m : ℕ) (hne : ∃ U : Submodule ℝ E, IsRationalSubspace L U ∧ Module.finrank ℝ U = m) :
    ∃ U₀ : Submodule ℝ E, IsRationalSubspace L U₀ ∧ Module.finrank ℝ U₀ = m ∧
      ∀ U : Submodule ℝ E, IsRationalSubspace L U → Module.finrank ℝ U = m →
        latticeDet (L ⊓ U₀.restrictScalars ℤ) ≤ latticeDet (L ⊓ U.restrictScalars ℤ) := by
  obtain ⟨U_init, hU_init_rat, hU_init_dim⟩ := hne
  let r0 : ℝ := latticeDet (L ⊓ U_init.restrictScalars ℤ)
  obtain ⟨bL⟩ := discrete_exists_zBasis L
  let B_ext := (zBasisToRealBasis bL).exteriorPower m
  have hcard : Fintype.card (Fin (latticeRank L)) = Module.finrank ℝ (latticeSpan L) := by
    rw [latticeRank, Fintype.card_fin]
  let e0 : OrthonormalBasis (Fin (latticeRank L)) ℝ (latticeSpan L) :=
    (stdOrthonormalBasis ℝ (latticeSpan L)).reindex (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨S_ext, hS_fin, hS_mem⟩ :=
    exterior_finite_of_basis_bound m B_ext (e0.exteriorPower m) r0 (latticeDet_nonneg _)
  let R_norms : Set ℝ :=
    {x : ℝ | ∃ U : Submodule ℝ E, IsRationalSubspace L U ∧ Module.finrank ℝ U = m ∧
      latticeDet (L ⊓ U.restrictScalars ℤ) = x ∧ x ≤ r0}
  have hR_sub : R_norms ⊆ norm '' S_ext := by
    rintro x ⟨U, hU_rat, hU_dim, rfl, hle⟩
    obtain ⟨ω, h1, _, h3⟩ := rational_subspace_to_exterior L bL m U hU_rat hU_dim
    have hω_coord : ∀ s, ∃ z : ℤ, B_ext.repr ω s = (z : ℝ) := by
      intro s
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1
      rw [Finsupp.sum_fintype c (fun t r => r • B_ext t) (fun _ => zero_smul _ _)] at hc
      refine ⟨c s, ?_⟩
      rw [← hc]
      simp_rw [← Int.cast_smul_eq_zsmul ℝ]
      rw [map_sum]
      simp only [map_smul, Module.Basis.repr_self, FunLike.coe_sum, Finset.sum_apply,
        smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    exact ⟨ω, hS_mem ω hω_coord (h3.symm ▸ hle), h3⟩
  have hR_fin : R_norms.Finite := (hS_fin.image norm).subset hR_sub
  have hR_fin_ne : hR_fin.toFinset.Nonempty :=
    ⟨r0, hR_fin.mem_toFinset.mpr ⟨U_init, hU_init_rat, hU_init_dim, rfl, le_rfl⟩⟩
  let min_val := hR_fin.toFinset.min' hR_fin_ne
  have hmin_mem : min_val ∈ R_norms := hR_fin.mem_toFinset.mp (Finset.min'_mem _ _)
  rcases hmin_mem with ⟨U₀, hU₀_rat, hU₀_dim, hU₀_det, hU₀_le⟩
  refine ⟨U₀, hU₀_rat, hU₀_dim, fun U hU_rat hU_dim => ?_⟩
  by_cases hle : latticeDet (L ⊓ U.restrictScalars ℤ) ≤ r0
  · rw [hU₀_det]
    exact Finset.min'_le _ _ (hR_fin.mem_toFinset.mpr ⟨U, hU_rat, hU_dim, rfl, hle⟩)
  · exact hU₀_det.symm ▸ hU₀_le.trans (not_le.mp hle).le

private lemma exists_cutSubspace (L : Submodule ℤ E) [DiscreteTopology L]
    {g : ℝ} (hg : 0 < g) :
    ∃ U : Submodule ℝ E, IsRationalSubspace L U ∧
      cutObjective L g U = cutMinObj L g ∧ Module.finrank ℝ U = cutMaxDim L g := by
  classical
  let N := latticeRank L
  let P (m : ℕ) : Prop := ∃ U : Submodule ℝ E, IsRationalSubspace L U ∧ Module.finrank ℝ U = m
  have hP0 : P 0 := ⟨⊥, IsRationalSubspace.bot L, finrank_bot ℝ E⟩
  let validDims : Finset ℕ := (Finset.range (N + 1)).filter P
  have h0_mem : 0 ∈ validDims := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), hP0⟩
  have h_dim_le : ∀ U : Submodule ℝ E, IsRationalSubspace L U → Module.finrank ℝ U ≤ N := by
    intro U hU
    exact Submodule.finrank_mono hU.le_latticeSpan
  let minU (m : ℕ) (hm : P m) : Submodule ℝ E :=
    (exists_min_latticeDet_of_finrank L m hm).choose
  have hminU_spec : ∀ (m : ℕ) (hm : P m),
      IsRationalSubspace L (minU m hm) ∧ Module.finrank ℝ (minU m hm) = m ∧
      ∀ U : Submodule ℝ E, IsRationalSubspace L U → Module.finrank ℝ U = m →
        cutObjective L g (minU m hm) ≤ cutObjective L g U := by
    intro m hm
    have h := (exists_min_latticeDet_of_finrank L m hm).choose_spec
    refine ⟨h.1, h.2.1, fun U hU_rat hU_dim => ?_⟩
    unfold cutObjective
    rw [h.2.1, hU_dim]
    exact mul_le_mul_of_nonneg_right (h.2.2 U hU_rat hU_dim) (Real.rpow_nonneg hg.le _)
  let objFinset : Finset ℝ := validDims.attach.image fun x =>
    cutObjective L g (minU x.1 (Finset.mem_filter.mp x.2).2)
  have hobj_ne : objFinset.Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨0, h0_mem⟩)⟩
  let objMin := objFinset.min' hobj_ne
  have hcutMinObj_eq : cutMinObj L g = objMin := by
    apply le_antisymm
    · obtain ⟨⟨m, hm⟩, _, hm_eq⟩ := Finset.mem_image.mp (Finset.min'_mem objFinset hobj_ne)
      dsimp only [objMin]
      rw [← hm_eq]
      refine csInf_le ?_ ⟨minU m (Finset.mem_filter.mp hm).2,
        (hminU_spec m (Finset.mem_filter.mp hm).2).1, rfl⟩
      exact ⟨0, fun x ⟨U, _, hx⟩ => hx ▸ (cutObjective_pos hg U).le⟩
    · refine le_csInf ⟨cutObjective L g ⊥, ⊥, IsRationalSubspace.bot L, rfl⟩ ?_
      rintro x ⟨U, hU_rat, rfl⟩
      let m := Module.finrank ℝ U
      have hm_valid : m ∈ validDims := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (h_dim_le U hU_rat)), ⟨U, hU_rat, rfl⟩⟩
      have hle_m := (hminU_spec m ⟨U, hU_rat, rfl⟩).2.2 U hU_rat rfl
      have hmin_le : objMin ≤ cutObjective L g (minU m ⟨U, hU_rat, rfl⟩) :=
        Finset.min'_le objFinset _ (Finset.mem_image_of_mem _ (Finset.mem_attach validDims ⟨m, hm_valid⟩))
      exact hmin_le.trans hle_m
  let dimSet : Set ℕ := {k : ℕ | ∃ U : Submodule ℝ E, IsRationalSubspace L U ∧
    cutObjective L g U = cutMinObj L g ∧ Module.finrank ℝ U = k}
  have hdim_ne : dimSet.Nonempty := by
    obtain ⟨x, _, hx_eq⟩ := Finset.mem_image.mp (Finset.min'_mem objFinset hobj_ne)
    refine ⟨x.1, minU x.1 (Finset.mem_filter.mp x.2).2,
      (hminU_spec x.1 (Finset.mem_filter.mp x.2).2).1,
      hx_eq.trans hcutMinObj_eq.symm,
      (hminU_spec x.1 (Finset.mem_filter.mp x.2).2).2.1⟩
  have hdim_bdd : BddAbove dimSet := ⟨N, fun k ⟨U, hU_rat, _, hk⟩ => hk ▸ h_dim_le U hU_rat⟩
  have hmax_mem : cutMaxDim L g ∈ dimSet := Nat.sSup_mem hdim_ne hdim_bdd
  exact hmax_mem

private lemma cutSubspace_spec (L : Submodule ℤ E) [DiscreteTopology L] {g : ℝ} (hg : 0 < g) :
    IsRationalSubspace L (cutSubspace L g) ∧
      cutObjective L g (cutSubspace L g) = cutMinObj L g ∧
      Module.finrank ℝ (cutSubspace L g) = cutMaxDim L g := by
  classical
  have h := exists_cutSubspace L hg
  unfold cutSubspace
  rw [dite_eq_left h]
  exact h.choose_spec

/-- **Canonical lattice cut (`lem:cut`, part 1)**: Existence, uniqueness, and isometry
invariance of `cutSubspace L g`. -/
theorem lemma_cut_minimizer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    {g : ℝ} (hg : 0 < g) :
    IsRationalSubspace L (cutSubspace L g) ∧
    (∀ U : Submodule ℝ E, IsRationalSubspace L U →
      cutObjective L g (cutSubspace L g) ≤ cutObjective L g U ∧
      (cutObjective L g U = cutObjective L g (cutSubspace L g) →
        Module.finrank ℝ U ≤ Module.finrank ℝ (cutSubspace L g) ∧
        (Module.finrank ℝ U = Module.finrank ℝ (cutSubspace L g) → U = cutSubspace L g))) ∧
    (∀ (Q : E ≃ₗᵢ[ℝ] E), L.map (Q.toLinearMap.restrictScalars ℤ) = L →
      Submodule.map Q.toLinearMap (cutSubspace L g) = cutSubspace L g) := by
  obtain ⟨hV_rat, hV_obj, hV_dim⟩ := cutSubspace_spec L hg
  have hV_min : ∀ U : Submodule ℝ E, IsRationalSubspace L U →
      cutObjective L g (cutSubspace L g) ≤ cutObjective L g U := by
    intro U hU_rat
    rw [hV_obj]
    refine csInf_le ⟨0, fun x ⟨U', _, hx⟩ => hx ▸ (cutObjective_pos hg U').le⟩ ⟨U, hU_rat, rfl⟩
  have h_opt : ∀ U : Submodule ℝ E, IsRationalSubspace L U →
      cutObjective L g (cutSubspace L g) ≤ cutObjective L g U ∧
      (cutObjective L g U = cutObjective L g (cutSubspace L g) →
        Module.finrank ℝ U ≤ Module.finrank ℝ (cutSubspace L g) ∧
        (Module.finrank ℝ U = Module.finrank ℝ (cutSubspace L g) → U = cutSubspace L g)) := by
    intro U hU_rat
    refine ⟨hV_min U hU_rat, fun hU_eq => ?_⟩
    have hU_dim_le : Module.finrank ℝ U ≤ Module.finrank ℝ (cutSubspace L g) := by
      rw [hV_dim]
      refine le_csSup ⟨latticeRank L, fun k ⟨U', hU'_rat, _, hk⟩ =>
        hk ▸ Submodule.finrank_mono hU'_rat.le_latticeSpan⟩ ?_
      exact ⟨U, hU_rat, hU_eq.trans hV_obj, rfl⟩
    refine ⟨hU_dim_le, fun hU_dim_eq => ?_⟩
    let V : Submodule ℝ E := cutSubspace L g
    have hUV_rat : IsRationalSubspace L (U ⊔ V) := hU_rat.sup hV_rat
    have hUV_inf_rat : IsRationalSubspace L (U ⊓ V) := hU_rat.inf hV_rat
    have hsub := latticeDet_sup_mul_inf_le hU_rat hV_rat
    have hdim_id : (Module.finrank ℝ ↥(U ⊔ V) : ℝ) + (Module.finrank ℝ ↥(U ⊓ V) : ℝ) =
        (Module.finrank ℝ U : ℝ) + (Module.finrank ℝ V : ℝ) := by
      exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U V
    have hrpow_id : g ^ (-(Module.finrank ℝ ↥(U ⊔ V) : ℝ)) * g ^ (-(Module.finrank ℝ ↥(U ⊓ V) : ℝ)) =
        g ^ (-(Module.finrank ℝ U : ℝ)) * g ^ (-(Module.finrank ℝ V : ℝ)) := by
      rw [← Real.rpow_add hg, ← Real.rpow_add hg]
      congr 1
      linarith
    have hobj_mul : cutObjective L g (U ⊔ V) * cutObjective L g (U ⊓ V) ≤
        cutObjective L g U * cutObjective L g V := by
      unfold cutObjective
      calc (latticeDet (L ⊓ (U ⊔ V).restrictScalars ℤ) * g ^ (-(Module.finrank ℝ ↥(U ⊔ V) : ℝ))) *
            (latticeDet (L ⊓ (U ⊓ V).restrictScalars ℤ) * g ^ (-(Module.finrank ℝ ↥(U ⊓ V) : ℝ)))
          = (latticeDet (L ⊓ (U ⊔ V).restrictScalars ℤ) * latticeDet (L ⊓ (U ⊓ V).restrictScalars ℤ)) *
            (g ^ (-(Module.finrank ℝ ↥(U ⊔ V) : ℝ)) * g ^ (-(Module.finrank ℝ ↥(U ⊓ V) : ℝ))) := by ring
        _ ≤ (latticeDet (L ⊓ U.restrictScalars ℤ) * latticeDet (L ⊓ V.restrictScalars ℤ)) *
            (g ^ (-(Module.finrank ℝ U : ℝ)) * g ^ (-(Module.finrank ℝ V : ℝ))) := by
            rw [hrpow_id]
            exact mul_le_mul_of_nonneg_right hsub
              (mul_nonneg (Real.rpow_nonneg hg.le _) (Real.rpow_nonneg hg.le _))
        _ = (latticeDet (L ⊓ U.restrictScalars ℤ) * g ^ (-(Module.finrank ℝ U : ℝ))) *
            (latticeDet (L ⊓ V.restrictScalars ℤ) * g ^ (-(Module.finrank ℝ V : ℝ))) := by ring
    have hsup_ge : cutObjective L g V ≤ cutObjective L g (U ⊔ V) := hV_min (U ⊔ V) hUV_rat
    have hinf_ge : cutObjective L g V ≤ cutObjective L g (U ⊓ V) := hV_min (U ⊓ V) hUV_inf_rat
    have hV_pos : 0 < cutObjective L g V := cutObjective_pos hg V
    have hsup_eq : cutObjective L g (U ⊔ V) = cutObjective L g V := by
      have h1 : cutObjective L g (U ⊔ V) * cutObjective L g V ≤ cutObjective L g (U ⊔ V) * cutObjective L g (U ⊓ V) :=
        mul_le_mul_of_nonneg_left hinf_ge (cutObjective_pos hg _).le
      have h2 : cutObjective L g (U ⊔ V) * cutObjective L g V ≤ cutObjective L g V * cutObjective L g V := by
        calc _ ≤ cutObjective L g (U ⊔ V) * cutObjective L g (U ⊓ V) := h1
          _ ≤ cutObjective L g U * cutObjective L g V := hobj_mul
          _ = cutObjective L g V * cutObjective L g V := by rw [hU_eq]
      exact le_antisymm (le_of_mul_le_mul_right h2 hV_pos) hsup_ge
    have hsup_dim_le : Module.finrank ℝ ↥(U ⊔ V) ≤ Module.finrank ℝ V := by
      rw [hV_dim]
      refine le_csSup ⟨latticeRank L, fun k ⟨U', hU'_rat, _, hk⟩ =>
        hk ▸ Submodule.finrank_mono hU'_rat.le_latticeSpan⟩ ?_
      exact ⟨U ⊔ V, hUV_rat, hsup_eq.trans hV_obj, rfl⟩
    have hV_eq_sup : V = U ⊔ V := Submodule.eq_of_le_of_finrank_le le_sup_right hsup_dim_le
    have hU_eq_sup : U = U ⊔ V :=
      Submodule.eq_of_le_of_finrank_le le_sup_left (hU_dim_eq ▸ hsup_dim_le)
    exact hU_eq_sup.trans hV_eq_sup.symm
  refine ⟨hV_rat, h_opt, fun Q hQ => ?_⟩
  let U := Submodule.map Q.toLinearMap (cutSubspace L g)
  have hU_rat : IsRationalSubspace L U := hV_rat.map_isometry Q hQ
  have hU_dim : Module.finrank ℝ U = Module.finrank ℝ (cutSubspace L g) :=
    LinearEquiv.finrank_map_eq Q.toLinearEquiv (cutSubspace L g)
  have hinf_eq : L ⊓ U.restrictScalars ℤ =
      (L ⊓ (cutSubspace L g).restrictScalars ℤ).map (Q.toLinearMap.restrictScalars ℤ) := by
    ext x
    simp only [U, Submodule.mem_inf, Submodule.restrictScalars_mem, Submodule.mem_map,
      LinearMap.coe_restrictScalars]
    change (x ∈ L ∧ ∃ a ∈ cutSubspace L g, Q a = x) ↔
      ∃ a ∈ L ⊓ (cutSubspace L g).restrictScalars ℤ, Q a = x
    constructor
    · rintro ⟨hxL, y, hyV, rfl⟩
      refine ⟨y, ⟨?_, hyV⟩, rfl⟩
      rw [← hQ] at hxL
      rcases hxL with ⟨z, hzL, hz⟩
      have hzy : z = y := Q.injective hz
      rwa [← hzy]
    · rintro ⟨y, ⟨hyL, hyV⟩, rfl⟩
      refine ⟨?_, y, hyV, rfl⟩
      rw [← hQ]
      exact ⟨y, hyL, rfl⟩
  have : DiscreteTopology (L ⊓ (cutSubspace L g).restrictScalars ℤ : Submodule ℤ E) :=
    discreteTopology_of_le inf_le_left
  have hU_obj : cutObjective L g U = cutObjective L g (cutSubspace L g) := by
    unfold cutObjective
    rw [hinf_eq, latticeDet_map_isometry, hU_dim]
  exact ((h_opt U hU_rat).2 hU_obj).2 hU_dim

/-- **Canonical lattice cut (`lem:cut`, part 2)**: `g⁻¹ • π_{U_g^⊥} L` is weakly stable. -/
theorem lemma_cut_proj_stable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    {g : ℝ} (hg : 0 < g) :
    IsWeaklyStable (scaleLattice g⁻¹ (projLattice L (cutSubspace L g))) := by
  let V : Submodule ℝ E := cutSubspace L g
  obtain ⟨hV_rat, h_opt, _⟩ := lemma_cut_minimizer L hg
  have hV_eq : latticeSpan (L ⊓ V.restrictScalars ℤ) = V := hV_rat
  have : DiscreteTopology (projLattice L V) := projLattice_discrete_of_rational hV_rat
  have : DiscreteTopology (scaleLattice g⁻¹ (projLattice L V)) :=
    scaleLattice_discrete (inv_ne_zero hg.ne') _
  intro Γ hΓ_le hΓ_ne
  let Γ₀ := scaleLattice g Γ
  have hΓ_eq : Γ = scaleLattice g⁻¹ Γ₀ := by
    rw [show scaleLattice g⁻¹ Γ₀ = scaleLattice g⁻¹ (scaleLattice g Γ) from rfl,
      scaleLattice_scaleLattice, inv_mul_cancel₀ hg.ne', scaleLattice_one]
  have hΓ₀_le : Γ₀ ≤ projLattice L V := by
    calc Γ₀ = scaleLattice g Γ := rfl
      _ ≤ scaleLattice g (scaleLattice g⁻¹ (projLattice L V)) := scaleLattice_mono hΓ_le
      _ = projLattice L V := by
        rw [scaleLattice_scaleLattice, mul_inv_cancel₀ hg.ne', scaleLattice_one]
  have hΓ₀_ne : Γ₀ ≠ ⊥ := scaleLattice_ne_bot hg.ne' hΓ_ne
  have : DiscreteTopology Γ₀ := discreteTopology_of_le hΓ₀_le
  let W := latticeSpan Γ₀
  have hW_le_proj : W ≤ latticeSpan (projLattice L V) := Submodule.span_mono hΓ₀_le
  have hW_le_Vperp : W ≤ Vᗮ := by
    rw [latticeSpan_projLattice hV_rat.le_latticeSpan] at hW_le_proj
    exact hW_le_proj.trans inf_le_right
  let U := V ⊔ W
  -- Show U is rational for L
  have hU_rat : IsRationalSubspace L U := by
    unfold IsRationalSubspace
    apply le_antisymm
    · exact Submodule.span_le.mpr fun x hx => hx.2
    · rw [sup_le_iff]
      constructor
      · rw [← hV_eq]
        exact Submodule.span_mono fun x hx => ⟨hx.1, Submodule.mem_sup_left hx.2⟩
      · suffices hΓ₀_sub : (Γ₀ : Set E) ⊆ Submodule.span ℝ ((L ⊓ U.restrictScalars ℤ : Submodule ℤ E) : Set E) by
          exact Submodule.span_le.mpr hΓ₀_sub
        intro y hy
        rcases hΓ₀_le hy with ⟨x, hxL, rfl⟩
        have hx_decomp : x = V.starProjection x + Vᗮ.starProjection x :=
          (V.starProjection_add_starProjection_orthogonal x).symm
        have hx_in_U : x ∈ U := by
          rw [hx_decomp]
          exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.starProjection_apply_mem V x))
            (Submodule.mem_sup_right (Submodule.subset_span hy))
        have hx_mem : x ∈ (L ⊓ U.restrictScalars ℤ : Submodule ℤ E) := ⟨hxL, hx_in_U⟩
        have hVx_mem : (V.starProjection x : E) ∈ Submodule.span ℝ ((L ⊓ U.restrictScalars ℤ : Submodule ℤ E) : Set E) := by
          let pv : E := V.starProjection x
          have hpv : pv ∈ V := Submodule.starProjection_apply_mem V x
          rw [← hV_eq] at hpv
          have hsub : ((L ⊓ V.restrictScalars ℤ : Submodule ℤ E) : Set E) ⊆
              ((L ⊓ U.restrictScalars ℤ : Submodule ℤ E) : Set E) := by
            intro z hz
            exact ⟨hz.1, Submodule.mem_sup_left hz.2⟩
          exact Submodule.span_mono hsub hpv
        have hy_eq : (Vᗮ.starProjection x : E) = x - V.starProjection x :=
          eq_sub_of_add_eq' hx_decomp.symm
        change (Vᗮ.starProjection x : E) ∈ Submodule.span ℝ ((L ⊓ U.restrictScalars ℤ : Submodule ℤ E) : Set E)
        rw [hy_eq]
        exact Submodule.sub_mem _ (Submodule.subset_span hx_mem) hVx_mem
  let LU := L ⊓ U.restrictScalars ℤ
  let LV := L ⊓ V.restrictScalars ℤ
  have : DiscreteTopology LU := discreteTopology_of_le inf_le_left
  have : DiscreteTopology LV := discreteTopology_of_le inf_le_left
  have hmin := (h_opt U hU_rat).1
  have hdisj_VW : V ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxV, hxW⟩
    exact Submodule.disjoint_def.mp V.orthogonal_disjoint x hxV (hW_le_Vperp hxW)
  have hdim_U : Module.finrank ℝ U = Module.finrank ℝ V + Module.finrank ℝ W := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hdisj_VW, finrank_bot, add_zero] at h
    exact h
  have hV_in_LU : IsRationalSubspace LU V := by
    unfold IsRationalSubspace
    have : LU ⊓ V.restrictScalars ℤ = LV := by
      ext x
      simp only [LU, LV, U, Submodule.mem_inf, Submodule.restrictScalars_mem]
      exact ⟨fun ⟨⟨hxL, _⟩, hxV⟩ => ⟨hxL, hxV⟩,
        fun ⟨hxL, hxV⟩ => ⟨⟨hxL, Submodule.mem_sup_left hxV⟩, hxV⟩⟩
    rw [this]; exact hV_rat
  have hLU_inf_V : LU ⊓ V.restrictScalars ℤ = LV := by
    ext x
    simp only [LU, LV, U, Submodule.mem_inf, Submodule.restrictScalars_mem]
    exact ⟨fun ⟨⟨hxL, _⟩, hxV⟩ => ⟨hxL, hxV⟩, fun ⟨hxL, hxV⟩ => ⟨⟨hxL, Submodule.mem_sup_left hxV⟩, hxV⟩⟩
  have hfac := latticeDet_eq_mul_proj hV_in_LU
  rw [hLU_inf_V] at hfac
  have hdet_proj_ge : g ^ (Module.finrank ℝ W : ℝ) ≤ latticeDet (projLattice LU V) := by
    unfold cutObjective at hmin
    rw [hfac, hdim_U, Nat.cast_add] at hmin
    have hdetLV_pos : 0 < latticeDet LV := latticeDet_pos LV
    have h1 : latticeDet LV * g ^ (-(Module.finrank ℝ V : ℝ)) * g ^ ((Module.finrank ℝ V : ℝ) + (Module.finrank ℝ W : ℝ)) ≤
        latticeDet LV * latticeDet (projLattice LU V) := by
      have hmul := mul_le_mul_of_nonneg_right hmin (Real.rpow_pos_of_pos hg ((Module.finrank ℝ V : ℝ) + (Module.finrank ℝ W : ℝ))).le
      have hrpow_cancel : g ^ (-((Module.finrank ℝ V : ℝ) + (Module.finrank ℝ W : ℝ))) *
          g ^ ((Module.finrank ℝ V : ℝ) + (Module.finrank ℝ W : ℝ)) = 1 := by
        rw [← Real.rpow_add hg]; simp
      calc _ = latticeDet LV * g ^ (-(Module.finrank ℝ V : ℝ)) *
            g ^ ((Module.finrank ℝ V : ℝ) + (Module.finrank ℝ W : ℝ)) := rfl
        _ ≤ latticeDet LV * latticeDet (projLattice LU V) *
            (g ^ (-((Module.finrank ℝ V : ℝ) + (Module.finrank ℝ W : ℝ))) *
              g ^ ((Module.finrank ℝ V : ℝ) + (Module.finrank ℝ W : ℝ))) := by
            simpa [mul_assoc] using hmul
        _ = _ := by rw [hrpow_cancel, mul_one]
    have hrpow_diff : g ^ (-(Module.finrank ℝ V : ℝ)) * g ^ ((Module.finrank ℝ V : ℝ) + (Module.finrank ℝ W : ℝ)) =
        g ^ (Module.finrank ℝ W : ℝ) := by
      rw [← Real.rpow_add hg]; congr 1; ring
    rw [mul_assoc, hrpow_diff] at h1
    exact le_of_mul_le_mul_left h1 hdetLV_pos
  have hΓ₀_le_projLU : Γ₀ ≤ projLattice LU V := by
    intro y hy
    rcases hΓ₀_le hy with ⟨x, hxL, rfl⟩
    have hx_decomp : x = V.starProjection x + Vᗮ.starProjection x :=
      (V.starProjection_add_starProjection_orthogonal x).symm
    have hx_in_U : x ∈ U := by
      rw [hx_decomp]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.starProjection_apply_mem V x))
        (Submodule.mem_sup_right (Submodule.subset_span hy))
    exact ⟨x, ⟨hxL, hx_in_U⟩, rfl⟩
  have hspan_projLU : latticeSpan Γ₀ = latticeSpan (projLattice LU V) := by
    rw [latticeSpan_projLattice hV_in_LU.le_latticeSpan]
    have hspan_LU : latticeSpan LU = U := hU_rat
    rw [hspan_LU]
    apply le_antisymm
    · exact le_inf le_sup_right hW_le_Vperp
    · intro x ⟨hxU, hxVp⟩
      rcases Submodule.mem_sup.mp hxU with ⟨v, hv, w, hw, rfl⟩
      have hv_eq : v = 0 := by
        have hv_in_Vp : v ∈ Vᗮ := by
          have : v = (v + w) - w := by abel
          rw [this]
          exact Vᗮ.sub_mem hxVp (hW_le_Vperp hw)
        exact Submodule.disjoint_def.mp V.orthogonal_disjoint v hv hv_in_Vp
      simpa [hv_eq] using hw
  have : DiscreteTopology (projLattice LU V) := projLattice_discrete_of_rational hV_in_LU
  have hdet_Γ₀_ge : g ^ (Module.finrank ℝ W : ℝ) ≤ latticeDet Γ₀ :=
    hdet_proj_ge.trans (latticeDet_le_of_le_same_span hΓ₀_le_projLU hspan_projLU)
  rw [hΓ_eq, latticeDet_scaleLattice (inv_pos.mpr hg) Γ₀]
  have hrk : latticeRank Γ₀ = Module.finrank ℝ W := rfl
  rw [hrk]
  calc (1 : ℝ) = (g⁻¹) ^ (Module.finrank ℝ W) * g ^ (Module.finrank ℝ W) := by
        rw [← mul_pow, inv_mul_cancel₀ hg.ne', one_pow]
    _ = (g⁻¹) ^ (Module.finrank ℝ W) * g ^ (Module.finrank ℝ W : ℝ) := by
        rw [Real.rpow_natCast]
    _ ≤ (g⁻¹) ^ (Module.finrank ℝ W) * latticeDet Γ₀ :=
        mul_le_mul_of_nonneg_left hdet_Γ₀_ge (pow_nonneg (inv_pos.mpr hg).le _)

/-- **Canonical lattice cut (`lem:cut`, part 3)**: `g • (L ∩ U_g)^*` is weakly stable. -/
theorem lemma_cut_dual_stable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    {g : ℝ} (hg : 0 < g) :
    IsWeaklyStable (scaleLattice g (dualLattice (L ⊓ (cutSubspace L g).restrictScalars ℤ))) := by
  let V : Submodule ℝ E := cutSubspace L g
  let LV : Submodule ℤ E := L ⊓ V.restrictScalars ℤ
  obtain ⟨hV_rat, h_opt, _⟩ := lemma_cut_minimizer L hg
  have : DiscreteTopology LV := discreteTopology_of_le inf_le_left
  have : DiscreteTopology (dualLattice LV) := dualLattice_discrete LV
  have : DiscreteTopology (scaleLattice g (dualLattice LV)) := scaleLattice_discrete hg.ne' _
  intro Γ hΓ_le hΓ_ne
  let Γ₀ := scaleLattice g⁻¹ Γ
  have hΓ_eq : Γ = scaleLattice g Γ₀ := by
    rw [show scaleLattice g Γ₀ = scaleLattice g (scaleLattice g⁻¹ Γ) from rfl,
      scaleLattice_scaleLattice, mul_inv_cancel₀ hg.ne', scaleLattice_one]
  have hΓ₀_le : Γ₀ ≤ dualLattice LV := by
    calc Γ₀ = scaleLattice g⁻¹ Γ := rfl
      _ ≤ scaleLattice g⁻¹ (scaleLattice g (dualLattice LV)) := scaleLattice_mono hΓ_le
      _ = dualLattice LV := by
        rw [scaleLattice_scaleLattice, inv_mul_cancel₀ hg.ne', scaleLattice_one]
  have hΓ₀_ne : Γ₀ ≠ ⊥ := scaleLattice_ne_bot (inv_ne_zero hg.ne') hΓ_ne
  have : DiscreteTopology Γ₀ := discreteTopology_of_le hΓ₀_le
  let W := latticeSpan Γ₀
  have hspan_LV : latticeSpan LV = V := hV_rat
  have hW_le_V : W ≤ V := by
    have h1 : W ≤ latticeSpan (dualLattice LV) := Submodule.span_mono hΓ₀_le
    rwa [dualLattice_span, hspan_LV] at h1
  let U := V ⊓ Wᗮ
  have hW_rat_dual : IsRationalSubspace (dualLattice LV) W := by
    unfold IsRationalSubspace
    apply le_antisymm
    · exact Submodule.span_le.mpr fun x hx => hx.2
    · exact Submodule.span_mono fun x hx => ⟨hΓ₀_le hx, Submodule.subset_span hx⟩
  have hdual_proj_W : dualLattice (projLattice (dualLattice LV) W) = LV ⊓ Wᗮ.restrictScalars ℤ := by
    rw [dualLattice_projLattice_eq hW_rat_dual, dualLattice_dualLattice]
  have hU_rat_LV : IsRationalSubspace LV U := by
    unfold IsRationalSubspace
    have hinf : LV ⊓ U.restrictScalars ℤ = LV ⊓ Wᗮ.restrictScalars ℤ := by
      ext x
      simp only [U, Submodule.mem_inf, Submodule.restrictScalars_mem]
      exact ⟨fun ⟨hxLV, _, hxWp⟩ => ⟨hxLV, hxWp⟩, fun ⟨hxLV, hxWp⟩ => ⟨hxLV, hxLV.2, hxWp⟩⟩
    rw [hinf, ← hdual_proj_W]
    have : DiscreteTopology (projLattice (dualLattice LV) W) :=
      projLattice_discrete_of_rational hW_rat_dual
    rw [show Submodule.span ℝ ((dualLattice (projLattice (dualLattice LV) W) : Submodule ℤ E) : Set E) =
        latticeSpan (dualLattice (projLattice (dualLattice LV) W)) from rfl,
      dualLattice_span, latticeSpan_projLattice hW_rat_dual.le_latticeSpan,
      dualLattice_span, hspan_LV]
  have hU_rat : IsRationalSubspace L U := by
    unfold IsRationalSubspace
    have hinf : L ⊓ U.restrictScalars ℤ = LV ⊓ U.restrictScalars ℤ := by
      ext x
      simp only [LV, U, Submodule.mem_inf, Submodule.restrictScalars_mem]
      exact ⟨fun ⟨hxL, hxV, hxWp⟩ => ⟨⟨hxL, hxV⟩, hxV, hxWp⟩,
        fun ⟨⟨hxL, hxV⟩, _, hxWp⟩ => ⟨hxL, hxV, hxWp⟩⟩
    rw [hinf]
    exact hU_rat_LV
  have hmin := (h_opt U hU_rat).1
  have hV_decomp : Module.finrank ℝ V = Module.finrank ℝ W + Module.finrank ℝ U := by
    have hsup : W ⊔ U = V := by
      apply le_antisymm
      · exact sup_le hW_le_V inf_le_left
      · intro x hxV
        have hx_decomp : x = W.starProjection x + Wᗮ.starProjection x :=
          (W.starProjection_add_starProjection_orthogonal x).symm
        have hWx : (W.starProjection x : E) ∈ W := Submodule.starProjection_apply_mem W x
        have hWpx_in_V : (Wᗮ.starProjection x : E) ∈ V := by
          have : (Wᗮ.starProjection x : E) = x - W.starProjection x := eq_sub_of_add_eq' hx_decomp.symm
          rw [this]
          exact V.sub_mem hxV (hW_le_V hWx)
        have hWpx_in_U : (Wᗮ.starProjection x : E) ∈ U :=
          ⟨hWpx_in_V, Submodule.starProjection_apply_mem Wᗮ x⟩
        rw [hx_decomp]
        exact Submodule.mem_sup.mpr ⟨W.starProjection x, hWx, Wᗮ.starProjection x, hWpx_in_U, rfl⟩
    have hinf : W ⊓ U = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hxW, _, hxWp⟩
      exact Submodule.disjoint_def.mp W.orthogonal_disjoint x hxW hxWp
    have h := Submodule.finrank_sup_add_finrank_inf_eq W U
    rw [hsup, hinf, finrank_bot, add_zero] at h
    exact h
  let LU := L ⊓ U.restrictScalars ℤ
  have hLU_eq : LV ⊓ U.restrictScalars ℤ = LU := by
    ext x
    simp only [LV, LU, U, Submodule.mem_inf, Submodule.restrictScalars_mem]
    exact ⟨fun ⟨⟨hxL, hxV⟩, _, hxWp⟩ => ⟨hxL, hxV, hxWp⟩,
      fun ⟨hxL, hxV, hxWp⟩ => ⟨⟨hxL, hxV⟩, hxV, hxWp⟩⟩
  have hfac := latticeDet_eq_mul_proj hU_rat_LV
  rw [hLU_eq] at hfac
  have : DiscreteTopology LU := discreteTopology_of_le inf_le_left
  have : DiscreteTopology (projLattice LV U) := projLattice_discrete_of_rational hU_rat_LV
  have hproj_le : latticeDet (projLattice LV U) ≤ g ^ (Module.finrank ℝ W : ℝ) := by
    unfold cutObjective at hmin
    rw [hfac, hV_decomp, Nat.cast_add] at hmin
    have hdetLU_pos : 0 < latticeDet LU := latticeDet_pos LU
    have hmul := mul_le_mul_of_nonneg_right hmin
      (Real.rpow_pos_of_pos hg ((Module.finrank ℝ W : ℝ) + (Module.finrank ℝ U : ℝ))).le
    have hrpow_cancel : g ^ (-((Module.finrank ℝ W : ℝ) + (Module.finrank ℝ U : ℝ))) *
        g ^ ((Module.finrank ℝ W : ℝ) + (Module.finrank ℝ U : ℝ)) = 1 := by
      rw [← Real.rpow_add hg]; simp
    have hrpow_diff : g ^ (-(Module.finrank ℝ U : ℝ)) *
        g ^ ((Module.finrank ℝ W : ℝ) + (Module.finrank ℝ U : ℝ)) = g ^ (Module.finrank ℝ W : ℝ) := by
      rw [← Real.rpow_add hg]; congr 1; ring
    have h1 : latticeDet LU * latticeDet (projLattice LV U) ≤
        latticeDet LU * g ^ (Module.finrank ℝ W : ℝ) := by
      calc latticeDet LU * latticeDet (projLattice LV U)
          = (latticeDet LU * latticeDet (projLattice LV U)) *
            (g ^ (-((Module.finrank ℝ W : ℝ) + (Module.finrank ℝ U : ℝ))) *
              g ^ ((Module.finrank ℝ W : ℝ) + (Module.finrank ℝ U : ℝ))) := by rw [hrpow_cancel, mul_one]
        _ ≤ (latticeDet LU * g ^ (-(Module.finrank ℝ U : ℝ))) *
            g ^ ((Module.finrank ℝ W : ℝ) + (Module.finrank ℝ U : ℝ)) := by
            simpa [mul_assoc] using hmul
        _ = latticeDet LU * g ^ (Module.finrank ℝ W : ℝ) := by
            rw [mul_assoc, hrpow_diff]
    exact le_of_mul_le_mul_left h1 hdetLU_pos
  have hdual_proj_U : dualLattice (projLattice LV U) = dualLattice LV ⊓ W.restrictScalars ℤ := by
    rw [dualLattice_projLattice_eq hU_rat_LV]
    ext y
    simp only [Submodule.mem_inf, Submodule.restrictScalars_mem]
    constructor
    · rintro ⟨hy_dual, hy_Up⟩
      refine ⟨hy_dual, ?_⟩
      have hy_V : y ∈ V := by
        have := hy_dual.1
        rwa [hspan_LV] at this
      have hy_decomp : y = W.starProjection y + Wᗮ.starProjection y :=
        (W.starProjection_add_starProjection_orthogonal y).symm
      have hWp_in_U : (Wᗮ.starProjection y : E) ∈ U := by
        refine ⟨?_, Submodule.starProjection_apply_mem Wᗮ y⟩
        have : (Wᗮ.starProjection y : E) = y - W.starProjection y := eq_sub_of_add_eq' hy_decomp.symm
        rw [this]
        exact V.sub_mem hy_V (hW_le_V (Submodule.starProjection_apply_mem W y))
      have hinner0 : inner ℝ (Wᗮ.starProjection y : E) y = 0 :=
        hy_Up _ hWp_in_U
      have hWpx_zero : (Wᗮ.starProjection y : E) = 0 := by
        have : inner ℝ (Wᗮ.starProjection y : E) (Wᗮ.starProjection y : E) = 0 := by
          have h_ort : inner ℝ (Wᗮ.starProjection y : E) (W.starProjection y : E) = 0 := by
            rw [real_inner_comm]
            exact Submodule.starProjection_apply_mem Wᗮ y _ (Submodule.starProjection_apply_mem W y)
          conv_lhs at hinner0 => arg 3; rw [hy_decomp]
          rw [inner_add_right, h_ort, zero_add] at hinner0
          exact hinner0
        exact inner_self_eq_zero.mp this
      rw [hy_decomp, hWpx_zero, add_zero]
      exact Submodule.starProjection_apply_mem W y
    · rintro ⟨hy_dual, hy_W⟩
      refine ⟨hy_dual, fun u hu => ?_⟩
      rw [real_inner_comm]
      exact hu.2 _ hy_W
  have hdet_sat : g ^ (-(Module.finrank ℝ W : ℝ)) ≤ latticeDet (dualLattice LV ⊓ W.restrictScalars ℤ) := by
    rw [← hdual_proj_U, latticeDet_dualLattice]
    have hpos_p : 0 < latticeDet (projLattice LV U) := latticeDet_pos _
    rw [Real.rpow_neg hg.le]
    exact inv_anti₀ hpos_p hproj_le
  have hΓ₀_le_sat : Γ₀ ≤ dualLattice LV ⊓ W.restrictScalars ℤ :=
    le_inf hΓ₀_le (fun x hx => Submodule.subset_span hx)
  have hspan_sat : latticeSpan Γ₀ = latticeSpan (dualLattice LV ⊓ W.restrictScalars ℤ) :=
    hW_rat_dual.symm
  have : DiscreteTopology (dualLattice LV ⊓ W.restrictScalars ℤ : Submodule ℤ E) :=
    discreteTopology_of_le inf_le_left
  have hdet_Γ₀_ge : g ^ (-(Module.finrank ℝ W : ℝ)) ≤ latticeDet Γ₀ :=
    hdet_sat.trans (latticeDet_le_of_le_same_span hΓ₀_le_sat hspan_sat)
  rw [hΓ_eq, latticeDet_scaleLattice hg Γ₀]
  have hrk : latticeRank Γ₀ = Module.finrank ℝ W := rfl
  rw [hrk]
  calc (1 : ℝ) = g ^ (Module.finrank ℝ W) * g ^ (-(Module.finrank ℝ W : ℝ)) := by
        rw [← Real.rpow_natCast g (Module.finrank ℝ W), ← Real.rpow_add hg]
        simp
    _ ≤ g ^ (Module.finrank ℝ W) * latticeDet Γ₀ :=
        mul_le_mul_of_nonneg_left hdet_Γ₀_ge (pow_nonneg hg.le _)

/-- **Canonical lattice cut (`lem:cut`, part 4)**: Singular value product bound
across two cuts `U_g, U_f`. -/
theorem lemma_cut_singular_values {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    (hfull : latticeSpan L = ⊤) {f g : ℝ} (hf : 0 < f) (hg : 0 < g)
    (T : E →ₗ[ℝ] E) (hT : ∀ x ∈ L, T x ∈ L)
    {j : ℕ} (hj : 0 < j)
    (hjk : Module.finrank ℝ (LinearMap.range
      ((cutSubspace L f)ᗮ.starProjection.toLinearMap ∘ₗ T ∘ₗ (cutSubspace L g).subtype)) = j) :
    (f / g) ^ j ≤ ∏ i ∈ Finset.range j, T.singularValues i := by
  let Ug := cutSubspace L g
  let Uf := cutSubspace L f
  let Pf : E →ₗ[ℝ] E := Ufᗮ.starProjection.toLinearMap
  let S : Ug →ₗ[ℝ] E := Pf ∘ₗ T ∘ₗ Ug.subtype
  obtain ⟨hUg_rat, h_opt_g, _⟩ := lemma_cut_minimizer L hg
  obtain ⟨hUf_rat, _, _⟩ := lemma_cut_minimizer L hf
  let K : Submodule ℝ Ug := LinearMap.ker S
  let KE : Submodule ℝ E := K.map Ug.subtype
  have hKE_le_Ug : KE ≤ Ug := by
    rintro x ⟨y, _, rfl⟩; exact y.2
  -- Step 1: KE is rational for L
  have hKE_rat : IsRationalSubspace L KE := by
    let : Module ℚ E := Module.compHom E (algebraMap ℚ ℝ)
    let : IsScalarTower ℚ ℝ E :=
      ⟨fun q r x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
    unfold IsRationalSubspace
    apply le_antisymm
    · exact Submodule.span_le.mpr fun x hx => hx.2
    obtain ⟨bL⟩ := discrete_exists_zBasis L
    let d := latticeRank L
    let VQ : Submodule ℚ E := Submodule.span ℚ (Set.range (fun a : Fin d => (bL a : E)))
    have hVQ_spanR : Submodule.span ℝ (VQ : Set E) = ⊤ := by
      rw [← hfull]
      apply le_antisymm
      · exact Submodule.span_le.mpr fun x hx =>
          Submodule.span_induction (p := fun y _ => y ∈ latticeSpan L)
            (by rintro _ ⟨a, rfl⟩; exact Submodule.subset_span (bL a).2)
            (latticeSpan L).zero_mem (fun _ _ _ _ => (latticeSpan L).add_mem)
            (fun q y _ hy => by rw [qsmul_eq_real_smul]; exact (latticeSpan L).smul_mem (q : ℝ) hy) hx
      · exact Submodule.span_mono fun x hx => by
          obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
            (bL.span_eq ▸ Submodule.mem_top : (⟨x, hx⟩ : L) ∈ Submodule.span ℤ (Set.range bL))
          rw [Finsupp.sum_fintype c (fun i a => a • bL i) (fun _ => zero_smul _ _)] at hc
          have hx_eq : x = ∑ a, ((c a : ℤ) : ℚ) • (bL a : E) := by
            have hcoe := congrArg (fun u : L => (u : E)) hc
            simp only [Submodule.coe_sum, SetLike.val_smul, qsmul_eq_real_smul, Rat.cast_intCast,
              ← Int.cast_smul_eq_zsmul ℝ] at hcoe ⊢
            exact hcoe.symm
          rw [hx_eq]
          exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    let UgQ : Submodule ℚ E := Submodule.span ℚ ((L ⊓ Ug.restrictScalars ℤ : Submodule ℤ E) : Set E)
    let UfQ : Submodule ℚ E := Submodule.span ℚ ((L ⊓ Uf.restrictScalars ℤ : Submodule ℤ E) : Set E)
    have hL_sub_VQ : (L : Set E) ⊆ VQ := by
      intro x hx
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
        (bL.span_eq ▸ Submodule.mem_top : (⟨x, hx⟩ : L) ∈ Submodule.span ℤ (Set.range bL))
      rw [Finsupp.sum_fintype c (fun i a => a • bL i) (fun _ => zero_smul _ _)] at hc
      have hx_eq : x = ∑ a, ((c a : ℤ) : ℚ) • (bL a : E) := by
        have hcoe := congrArg (fun u : L => (u : E)) hc
        simp only [Submodule.coe_sum, SetLike.val_smul, qsmul_eq_real_smul, Rat.cast_intCast,
          ← Int.cast_smul_eq_zsmul ℝ] at hcoe ⊢
        exact hcoe.symm
      rw [hx_eq]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    have hUgQ_le : UgQ ≤ VQ := Submodule.span_le.mpr fun x hx => hL_sub_VQ hx.1
    have hUfQ_le : UfQ ≤ VQ := Submodule.span_le.mpr fun x hx => hL_sub_VQ hx.1
    have hT_VQ : ∀ x ∈ VQ, T x ∈ VQ := by
      intro x hx
      refine Submodule.span_induction (p := fun y _ => T y ∈ VQ)
        (by rintro _ ⟨a, rfl⟩; exact hL_sub_VQ (hT _ (bL a).2))
        (by simp) (fun _ _ _ _ ha hb => by rw [map_add]; exact VQ.add_mem ha hb)
        (fun q y _ hy => by rw [qsmul_eq_real_smul, map_smul, ← qsmul_eq_real_smul]; exact VQ.smul_mem q hy) hx
    let KQ : Submodule ℚ E := UgQ ⊓ UfQ.comap (T.restrictScalars ℚ)
    have hKQ_le_KE : (KQ : Set E) ⊆ KE := by
      intro x ⟨hxUgQ, hxUfQ⟩
      have hxUg : x ∈ Ug := by
        have h1 : UgQ ≤ Ug.restrictScalars ℚ := Submodule.span_le.mpr fun y hy => hy.2
        exact h1 hxUgQ
      have hTxUf : T x ∈ Uf := by
        have h2 : UfQ ≤ Uf.restrictScalars ℚ := Submodule.span_le.mpr fun y hy => hy.2
        exact h2 hxUfQ
      refine ⟨⟨x, hxUg⟩, ?_, rfl⟩
      change (⟨x, hxUg⟩ : Ug) ∈ LinearMap.ker S
      rw [LinearMap.mem_ker]
      change Pf (T x) = 0
      exact Submodule.starProjection_orthogonal_apply_eq_zero hTxUf
    -- Show finrank ℚ KQ = finrank ℝ KE, hence span ℝ KQ = KE
    have hVQ_fin : Module.Finite ℚ VQ := by
      have hb_liQ : LinearIndependent ℚ (fun a : Fin d => (bL a : E)) := by
        have hliR := linearIndependent_of_zBasis bL
        rw [Fintype.linearIndependent_iff] at hliR ⊢
        intro c hc a
        have hc' : ∑ i : Fin d, (c i : ℝ) • (bL i : E) = 0 := by
          simpa only [qsmul_eq_real_smul] using hc
        exact_mod_cast hliR (fun i => (c i : ℝ)) hc' a
      exact Module.Finite.of_basis (Module.Basis.span hb_liQ)
    let KQ_sub : Submodule ℚ VQ := KQ.comap VQ.subtype
    let UgQ_sub : Submodule ℚ VQ := UgQ.comap VQ.subtype
    let UfQ_sub : Submodule ℚ VQ := UfQ.comap VQ.subtype
    have hKQ_le_UgQ : KQ_sub ≤ UgQ_sub := fun x hx => hx.1
    have : Module.Finite ℚ UgQ_sub := inferInstance
    have : Module.Finite ℚ UfQ_sub := inferInstance
    have : Module.Finite ℚ KQ_sub := inferInstance
    obtain ⟨YQ0, hYQ0⟩ := (KQ_sub.comap UgQ_sub.subtype).exists_isCompl
    let YQ : Submodule ℚ VQ := YQ0.map UgQ_sub.subtype
    have hYQ_le : YQ ≤ UgQ_sub := by rintro _ ⟨z, _, rfl⟩; exact z.2
    have : Module.Finite ℚ YQ := inferInstance
    let bK := Module.Free.chooseBasis ℚ KQ_sub
    let bY := Module.Free.chooseBasis ℚ YQ
    let bUf := Module.Free.chooseBasis ℚ UfQ_sub
    -- {bUf} ∪ {T (bY)} is ℚ-linearly independent in VQ
    let img_fam : Module.Free.ChooseBasisIndex ℚ UfQ_sub ⊕ Module.Free.ChooseBasisIndex ℚ YQ → E :=
      Sum.elim (fun i => ((bUf i : UfQ_sub) : VQ)) (fun l => T ((bY l : YQ) : VQ))
    have himg_mem : ∀ s, img_fam s ∈ Submodule.span ℚ (Set.range (fun a : Fin d => (bL a : E))) := by
      rintro (i | l)
      · exact (bUf i).1.2
      · exact hT_VQ _ (bY l).1.2
    have himg_liQ : LinearIndependent ℚ img_fam := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fintype.sum_sum_type] at hc
      let u_f : E := ∑ i, c (Sum.inl i) • ((bUf i : UfQ_sub) : VQ)
      let y_g_VQ : VQ := ∑ l, c (Sum.inr l) • ((bY l : YQ) : VQ)
      let y_g : E := y_g_VQ
      have huf_mem : u_f ∈ UfQ :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bUf i).2
      have hyg_VQ_YQ : y_g_VQ ∈ YQ :=
        Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (bY l).2
      have hyg_mem : y_g ∈ UgQ := hYQ_le hyg_VQ_YQ
      have hTyg : T y_g = ∑ l, c (Sum.inr l) • T ((bY l : YQ) : VQ) := by
        simp [y_g, y_g_VQ, map_sum, qsmul_eq_real_smul, map_smul]
      have hsum0 : u_f + T y_g = 0 := by simpa [img_fam, u_f, hTyg] using hc
      have hTyg_Uf : T y_g ∈ UfQ := by
        rw [eq_neg_of_add_eq_zero_right hsum0]
        exact UfQ.neg_mem huf_mem
      have hyg_KQ : y_g ∈ KQ := ⟨hyg_mem, hTyg_Uf⟩
      obtain ⟨z, hzYQ0, hz_eq⟩ := hyg_VQ_YQ
      have hz_KQ : z ∈ KQ_sub.comap UgQ_sub.subtype := by
        change UgQ_sub.subtype z ∈ KQ_sub
        rw [hz_eq]
        exact hyg_KQ
      have hz0 : z = 0 := Submodule.disjoint_def.mp hYQ0.disjoint z hz_KQ hzYQ0
      have hyVQ_0 : y_g_VQ = 0 := by rw [← hz_eq, hz0]; rfl
      have hcR : ∀ l, c (Sum.inr l) = 0 := by
        have : ∑ l, c (Sum.inr l) • bY l = 0 := by
          apply Subtype.ext
          simpa [y_g_VQ] using hyVQ_0
        exact Fintype.linearIndependent_iff.mp bY.linearIndependent _ this
      have huf_0 : u_f = 0 := by
        have : T y_g = 0 := by
          have hy0 : y_g = 0 := congrArg (fun u : VQ => (u : E)) hyVQ_0
          rw [hy0, map_zero]
        rw [this, add_zero] at hsum0; exact hsum0
      have hcL : ∀ i, c (Sum.inl i) = 0 := by
        have : ∑ i, c (Sum.inl i) • bUf i = 0 := by
          apply Subtype.ext; apply Subtype.ext
          simpa [u_f] using huf_0
        exact Fintype.linearIndependent_iff.mp bUf.linearIndependent _ this
      rintro (i | l)
      · exact hcL i
      · exact hcR l
    have himg_liR : LinearIndependent ℝ img_fam := rat_linearIndependent_to_real bL himg_mem himg_liQ
    -- Hence (Pf ∘ T) restricted to span ℝ bY is injective, so j = rank(S) ≥ card bY
    have hPf_T_li : LinearIndependent ℝ (fun l => Pf (img_fam (Sum.inr l))) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc l
      have hsum_in_Uf : ∑ l', c l' • T ((bY l' : YQ) : VQ) ∈ Uf := by
        have hPf0 : Pf (∑ l', c l' • T ((bY l' : YQ) : VQ)) = 0 := by
          simpa [Pf, map_sum, map_smul, img_fam] using hc
        simpa using (Submodule.starProjection_apply_eq_zero_iff Ufᗮ).mp hPf0
      have hUfQ_spanR : Submodule.span ℝ (UfQ : Set E) = Uf := by
        apply le_antisymm
        · exact Submodule.span_le.mpr fun x hx =>
            Submodule.span_induction (s := ((L ⊓ Uf.restrictScalars ℤ : Submodule ℤ E) : Set E)) (p := fun y _ => y ∈ Uf) (fun y hy => hy.2) Uf.zero_mem
              (fun _ _ _ _ => Uf.add_mem)
              (fun q y _ hy => by rw [qsmul_eq_real_smul]; exact Uf.smul_mem (q : ℝ) hy) hx
        · calc Uf = latticeSpan (L ⊓ Uf.restrictScalars ℤ) := hUf_rat.symm
            _ ≤ Submodule.span ℝ (UfQ : Set E) := Submodule.span_mono fun x hx => Submodule.subset_span hx
      have hsum_in_bUf : ∑ l', c l' • T ((bY l' : YQ) : VQ) ∈
          Submodule.span ℝ (Set.range (fun i => img_fam (Sum.inl i))) := by
        rw [← hUfQ_spanR] at hsum_in_Uf
        refine Submodule.span_le.mpr (fun y hy => ?_) hsum_in_Uf
        obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
          (bUf.span_eq ▸ Submodule.mem_top : (⟨⟨y, hUfQ_le hy⟩, hy⟩ : UfQ_sub) ∈ Submodule.span ℚ (Set.range bUf))
        rw [Finsupp.sum_fintype d (fun i r => r • bUf i) (fun _ => zero_smul _ _)] at hd
        have hy_eq : y = ∑ i, (d i : ℝ) • img_fam (Sum.inl i) := by
          have hcoe := congrArg (fun z : UfQ_sub => (z.1 : E)) hd
          simp only [Submodule.coe_sum, SetLike.val_smul, qsmul_eq_real_smul] at hcoe
          exact hcoe.symm
        rw [hy_eq]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨i, rfl⟩))
      obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hsum_in_bUf
      rw [Finsupp.sum_fintype d (fun i r => r • img_fam (Sum.inl i)) (fun _ => zero_smul _ _)] at hd
      let coeff : _ → ℝ := Sum.elim (fun i => -d i) c
      have h0 : ∑ s, coeff s • img_fam s = 0 := by
        rw [Fintype.sum_sum_type]
        simp only [coeff, Sum.elim_inl, Sum.elim_inr]
        have h1 : ∑ i, (-d i) • img_fam (Sum.inl i) = -(∑ i, d i • img_fam (Sum.inl i)) := by
          simp [neg_smul, Finset.sum_neg_distrib]
        rw [h1, hd]
        simp [img_fam]
      exact Fintype.linearIndependent_iff.mp himg_liR coeff h0 (Sum.inr l)
    have hY_le_j : Fintype.card (Module.Free.ChooseBasisIndex ℚ YQ) ≤ j := by
      rw [← hjk]
      have hsub : Submodule.span ℝ (Set.range (fun l => Pf (img_fam (Sum.inr l)))) ≤ LinearMap.range S := by
        rw [Submodule.span_le]
        rintro _ ⟨l, rfl⟩
        have hl_Ug : ((bY l : YQ) : E) ∈ Ug :=
          (Submodule.span_le.mpr (fun y hy => hy.2) : UgQ ≤ Ug.restrictScalars ℚ) (hYQ_le (bY l).2)
        exact ⟨⟨((bY l : YQ) : E), hl_Ug⟩, rfl⟩
      calc Fintype.card (Module.Free.ChooseBasisIndex ℚ YQ)
          = Module.finrank ℝ (Submodule.span ℝ (Set.range (fun l => Pf (img_fam (Sum.inr l))))) :=
            (finrank_span_eq_card hPf_T_li).symm
        _ ≤ Module.finrank ℝ (LinearMap.range S) := Submodule.finrank_mono hsub
    -- Now compare finrank ℝ (span ℝ KQ) with finrank ℝ KE
    have hbK_liQ : LinearIndependent ℚ (fun i => ((bK i : KQ_sub) : E)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have : ∑ i, c i • bK i = 0 := by
        apply Subtype.ext; apply Subtype.ext
        simpa using hc
      exact Fintype.linearIndependent_iff.mp bK.linearIndependent _ this
    have hbK_liR : LinearIndependent ℝ (fun i => ((bK i : KQ_sub) : E)) :=
      rat_linearIndependent_to_real bL (fun i => (bK i).1.2) hbK_liQ
    have hKQ_dim : Fintype.card (Module.Free.ChooseBasisIndex ℚ KQ_sub) ≤
        Module.finrank ℝ (Submodule.span ℝ (KQ : Set E)) := by
      have hsub : Submodule.span ℝ (Set.range (fun i => ((bK i : KQ_sub) : E))) ≤
          Submodule.span ℝ (KQ : Set E) :=
        Submodule.span_mono (fun x ⟨i, hi⟩ => hi ▸ (bK i).2)
      calc Fintype.card (Module.Free.ChooseBasisIndex ℚ KQ_sub)
          = Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i => ((bK i : KQ_sub) : E)))) :=
            (finrank_span_eq_card hbK_liR).symm
        _ ≤ Module.finrank ℝ (Submodule.span ℝ (KQ : Set E)) := Submodule.finrank_mono hsub
    have hUgQ_dim : Module.finrank ℚ UgQ_sub = Module.finrank ℝ Ug := by
      let bUgQ := Module.Free.chooseBasis ℚ UgQ_sub
      have hbUgQ_liQ : LinearIndependent ℚ (fun i => ((bUgQ i : UgQ_sub) : E)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have : ∑ i, c i • bUgQ i = 0 := by
          apply Subtype.ext; apply Subtype.ext; simpa using hc
        exact Fintype.linearIndependent_iff.mp bUgQ.linearIndependent _ this
      have hbUgQ_liR : LinearIndependent ℝ (fun i => ((bUgQ i : UgQ_sub) : E)) :=
        rat_linearIndependent_to_real bL (fun i => (bUgQ i).1.2) hbUgQ_liQ
      have hUgQ_spanR : Submodule.span ℝ (Set.range (fun i => ((bUgQ i : UgQ_sub) : E))) = Ug := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact (Submodule.span_le.mpr (fun y hy => hy.2) : UgQ ≤ Ug.restrictScalars ℚ) (bUgQ i).2
        · calc Ug = latticeSpan (L ⊓ Ug.restrictScalars ℤ) := hUg_rat.symm
            _ ≤ Submodule.span ℝ (Set.range (fun i => ((bUgQ i : UgQ_sub) : E))) := by
              dsimp only [latticeSpan]
              rw [Submodule.span_le]
              intro y hy
              have hyQ : y ∈ UgQ := Submodule.subset_span hy
              obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
                (bUgQ.span_eq ▸ Submodule.mem_top :
                  (⟨⟨y, hUgQ_le hyQ⟩, hyQ⟩ : UgQ_sub) ∈ Submodule.span ℚ (Set.range bUgQ))
              rw [Finsupp.sum_fintype c (fun i r => r • bUgQ i) (fun _ => zero_smul _ _)] at hc
              have hy_eq : y = ∑ i, (c i : ℝ) • ((bUgQ i : UgQ_sub) : E) := by
                have hcoe := congrArg (fun z : UgQ_sub => (z.1 : E)) hc
                simp only [Submodule.coe_sum, SetLike.val_smul, qsmul_eq_real_smul] at hcoe
                exact hcoe.symm
              rw [hy_eq]
              exact Submodule.sum_mem _ fun i _ =>
                Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range.mpr ⟨i, rfl⟩))
      rw [Module.finrank_eq_card_chooseBasisIndex, ← finrank_span_eq_card hbUgQ_liR, hUgQ_spanR]
    have hKE_dim : Module.finrank ℝ KE + j = Module.finrank ℝ Ug := by
      have hK_dim : Module.finrank ℝ KE = Module.finrank ℝ K :=
        Submodule.finrank_map_subtype_eq Ug K
      have hrk := LinearMap.finrank_range_add_finrank_ker S
      rw [hjk] at hrk
      linarith
    have hKQ_add_Y : Fintype.card (Module.Free.ChooseBasisIndex ℚ KQ_sub) +
        Fintype.card (Module.Free.ChooseBasisIndex ℚ YQ) = Module.finrank ℚ UgQ_sub := by
      have hsub_dim : Module.finrank ℚ (KQ_sub.comap UgQ_sub.subtype) =
          Fintype.card (Module.Free.ChooseBasisIndex ℚ KQ_sub) := by
        have heq : (KQ_sub.comap UgQ_sub.subtype).map UgQ_sub.subtype = KQ_sub := by
          rw [Submodule.map_comap_eq_self]
          exact fun x hx => LinearMap.mem_range.mpr ⟨⟨x, hKQ_le_UgQ hx⟩, rfl⟩
        rw [← Module.finrank_eq_card_chooseBasisIndex,
          ← Submodule.finrank_map_subtype_eq UgQ_sub (KQ_sub.comap UgQ_sub.subtype), heq]
      have hY_dim : Module.finrank ℚ YQ0 = Fintype.card (Module.Free.ChooseBasisIndex ℚ YQ) := by
        rw [← Module.finrank_eq_card_chooseBasisIndex, show YQ = YQ0.map UgQ_sub.subtype from rfl,
          Submodule.finrank_map_subtype_eq]
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (KQ_sub.comap UgQ_sub.subtype) YQ0
      rw [hYQ0.sup_eq_top, hYQ0.disjoint.eq_bot, finrank_top, finrank_bot, add_zero] at hsum
      rw [← hsub_dim, ← hY_dim, hsum]
    have hdim_le : Module.finrank ℝ KE ≤ Module.finrank ℝ (Submodule.span ℝ (KQ : Set E)) := by
      omega
    have hspan_KQ_eq : Submodule.span ℝ (KQ : Set E) = KE :=
      Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr hKQ_le_KE) hdim_le
    rw [← hspan_KQ_eq, Submodule.span_le]
    intro x hx
    have hx_VQ : x ∈ VQ := hUgQ_le hx.1
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx_VQ
    let N : ℕ := ∏ a ∈ c.support, (c a).den
    have hN_pos : 0 < N := Finset.prod_pos fun a _ => Nat.pos_of_ne_zero (c a).den_ne_zero
    have hNx_L : (N : ℤ) • x ∈ L := by
      have hx_eq : x = ∑ a ∈ c.support, (c a : ℝ) • (bL a : E) := by
        simpa [Finsupp.sum, qsmul_eq_real_smul] using hc.symm
      rw [hx_eq, ← Int.cast_smul_eq_zsmul ℝ, Finset.smul_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      rw [smul_smul]
      have hdiv : (c a).den ∣ N := Finset.dvd_prod_of_mem _ ha
      rcases hdiv with ⟨m, hm⟩
      have hmul : ((N : ℤ) : ℝ) * (c a : ℝ) = ((c a).num * (m : ℤ) : ℤ) := by
        have hq : (c a : ℝ) = ((c a).num : ℝ) / ((c a).den : ℝ) := by
          exact_mod_cast (c a).num_div_den.symm
        have hden_ne : ((c a).den : ℝ) ≠ 0 := by exact_mod_cast (c a).den_ne_zero
        rw [hq, hm]
        push_cast
        field_simp [hden_ne]
      rw [hmul, Int.cast_smul_eq_zsmul ℝ]
      exact Submodule.smul_mem _ _ (bL a).2
    have hNx_KE : (N : ℤ) • x ∈ KE := by
      rw [← Int.cast_smul_eq_zsmul ℝ]
      exact KE.smul_mem _ (hKQ_le_KE hx)
    have hNx_spanKQ : (N : ℤ) • x ∈ Submodule.span ℝ (KQ : Set E) :=
      hspan_KQ_eq.symm ▸ hNx_KE
    have hx_eq : x = ((N : ℝ)⁻¹) • ((N : ℤ) • x : E) := by
      rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul]
      have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast hN_pos.ne'
      simp [hN_ne]
    rw [hx_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨hNx_L, hNx_spanKQ⟩)
  -- Step 2: Domain quotient lattice and codomain image lattice
  let Lg : Submodule ℤ E := L ⊓ Ug.restrictScalars ℤ
  have : DiscreteTopology Lg := discreteTopology_of_le inf_le_left
  have hKE_rat_Lg : IsRationalSubspace Lg KE := by
    unfold IsRationalSubspace
    have hinf : Lg ⊓ KE.restrictScalars ℤ = L ⊓ KE.restrictScalars ℤ := by
      ext x
      simp only [Lg, Submodule.mem_inf, Submodule.restrictScalars_mem]
      exact ⟨fun ⟨⟨hxL, _⟩, hxK⟩ => ⟨hxL, hxK⟩,
        fun ⟨hxL, hxK⟩ => ⟨⟨hxL, hKE_le_Ug hxK⟩, hxK⟩⟩
    rw [hinf]
    exact hKE_rat
  let Ldom : Submodule ℤ E := projLattice Lg KE
  have : DiscreteTopology Ldom := projLattice_discrete_of_rational hKE_rat_Lg
  have hspan_Lg : latticeSpan Lg = Ug := hUg_rat
  let W : Submodule ℝ E := Ug ⊓ KEᗮ
  have hspan_Ldom : latticeSpan Ldom = W := by
    rw [latticeSpan_projLattice hKE_rat_Lg.le_latticeSpan, hspan_Lg]
  have hdim_W : Module.finrank ℝ W = j := by
    have hsup : KE ⊔ W = Ug := by
      apply le_antisymm
      · exact sup_le hKE_le_Ug inf_le_left
      · intro x hxUg
        have hx_decomp : x = KE.starProjection x + KEᗮ.starProjection x :=
          (KE.starProjection_add_starProjection_orthogonal x).symm
        have hKEx : (KE.starProjection x : E) ∈ KE := Submodule.starProjection_apply_mem KE x
        have hKEpx_Ug : (KEᗮ.starProjection x : E) ∈ Ug := by
          have : (KEᗮ.starProjection x : E) = x - KE.starProjection x := eq_sub_of_add_eq' hx_decomp.symm
          rw [this]
          exact Ug.sub_mem hxUg (hKE_le_Ug hKEx)
        rw [hx_decomp]
        exact Submodule.mem_sup.mpr ⟨KE.starProjection x, hKEx, KEᗮ.starProjection x,
          ⟨hKEpx_Ug, Submodule.starProjection_apply_mem KEᗮ x⟩, rfl⟩
    have hinf : KE ⊓ W = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hxKE, _, hxKEp⟩
      exact Submodule.disjoint_def.mp KE.orthogonal_disjoint x hxKE hxKEp
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq KE W
    rw [hsup, hinf, finrank_bot, add_zero] at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker S
    rw [hjk, show LinearMap.ker S = K from rfl] at h2
    have hK_dim : Module.finrank ℝ KE = Module.finrank ℝ K := Submodule.finrank_map_subtype_eq Ug K
    rw [hK_dim] at h1
    omega
  have hrk_Ldom : latticeRank Ldom = j := by
    rw [latticeRank, hspan_Ldom, hdim_W]
  have hLdom_le_gj : latticeDet Ldom ≤ g ^ j := by
    have hmin := (h_opt_g KE hKE_rat).1
    have hfac := latticeDet_eq_mul_proj hKE_rat_Lg
    have hLg_inf : Lg ⊓ KE.restrictScalars ℤ = L ⊓ KE.restrictScalars ℤ := by
      ext x
      simp only [Lg, Submodule.mem_inf, Submodule.restrictScalars_mem]
      exact ⟨fun ⟨⟨hxL, _⟩, hxK⟩ => ⟨hxL, hxK⟩,
        fun ⟨hxL, hxK⟩ => ⟨⟨hxL, hKE_le_Ug hxK⟩, hxK⟩⟩
    rw [hLg_inf] at hfac
    have hdim_Ug : Module.finrank ℝ Ug = Module.finrank ℝ KE + j := by
      have h2 := LinearMap.finrank_range_add_finrank_ker S
      rw [hjk, ← Submodule.finrank_map_subtype_eq Ug K] at h2
      linarith
    unfold cutObjective at hmin
    rw [hfac, hdim_Ug, Nat.cast_add] at hmin
    let LKE := L ⊓ KE.restrictScalars ℤ
    have : DiscreteTopology LKE := discreteTopology_of_le inf_le_left
    have hdetLKE_pos : 0 < latticeDet LKE := latticeDet_pos LKE
    have hmul := mul_le_mul_of_nonneg_right hmin
      (Real.rpow_pos_of_pos hg ((Module.finrank ℝ KE : ℝ) + (j : ℝ))).le
    have hrpow_cancel : g ^ (-((Module.finrank ℝ KE : ℝ) + (j : ℝ))) *
        g ^ ((Module.finrank ℝ KE : ℝ) + (j : ℝ)) = 1 := by
      rw [← Real.rpow_add hg]; simp
    have hrpow_diff : g ^ (-(Module.finrank ℝ KE : ℝ)) *
        g ^ ((Module.finrank ℝ KE : ℝ) + (j : ℝ)) = g ^ (j : ℝ) := by
      rw [← Real.rpow_add hg]; congr 1; ring
    have h1 : latticeDet LKE * latticeDet Ldom ≤ latticeDet LKE * g ^ (j : ℝ) := by
      calc latticeDet LKE * latticeDet Ldom
          = (latticeDet LKE * latticeDet Ldom) *
            (g ^ (-((Module.finrank ℝ KE : ℝ) + (j : ℝ))) *
              g ^ ((Module.finrank ℝ KE : ℝ) + (j : ℝ))) := by rw [hrpow_cancel, mul_one]
        _ ≤ (latticeDet LKE * g ^ (-(Module.finrank ℝ KE : ℝ))) *
            g ^ ((Module.finrank ℝ KE : ℝ) + (j : ℝ)) := by
            simpa [mul_assoc] using hmul
        _ = latticeDet LKE * g ^ (j : ℝ) := by rw [mul_assoc, hrpow_diff]
    have h2 := le_of_mul_le_mul_left h1 hdetLKE_pos
    simpa [Real.rpow_natCast] using h2
  -- Image lattice Γimg := (Pf ∘ₗ T) '' Ldom
  let PfT : E →ₗ[ℝ] E := Pf ∘ₗ T
  let Γimg : Submodule ℤ E := Ldom.map (PfT.restrictScalars ℤ)
  have hΓimg_le : Γimg ≤ projLattice L Uf := by
    rintro _ ⟨w, ⟨x, ⟨hxL, hxUg⟩, hwx⟩, rfl⟩
    have hx_sub : x - w ∈ KE := by
      have hdecomp : x = KE.starProjection x + KEᗮ.starProjection x :=
        (KE.starProjection_add_starProjection_orthogonal x).symm
      have hwx_eq : w = KEᗮ.starProjection x := hwx.symm
      rw [hwx_eq]
      have hKE_proj : x - KEᗮ.starProjection x = KE.starProjection x :=
        (eq_sub_of_add_eq hdecomp.symm).symm
      rw [hKE_proj]
      exact Submodule.starProjection_apply_mem KE x
    rcases hx_sub with ⟨⟨y, hyUg⟩, hyK, hyx⟩
    have hy_ker : Pf (T y) = 0 := by
      change (⟨y, hyUg⟩ : Ug) ∈ LinearMap.ker S at hyK
      rw [LinearMap.mem_ker] at hyK
      exact hyK
    have hPfT_eq : PfT w = PfT x := by
      have h1 : PfT (x - w) = 0 := by
        change Pf (T (x - w)) = 0
        rw [← hyx]
        exact hy_ker
      rw [map_sub, sub_eq_zero] at h1
      exact h1.symm
    change PfT w ∈ projLattice L Uf
    rw [hPfT_eq]
    exact ⟨T x, hT x hxL, rfl⟩
  have : DiscreteTopology (projLattice L Uf) := projLattice_discrete_of_rational hUf_rat
  have : DiscreteTopology Γimg := discreteTopology_of_le hΓimg_le
  -- Q : W →ₗ[ℝ] E is injective
  let Q : W →ₗ[ℝ] E := PfT ∘ₗ W.subtype
  have hQ_inj : Function.Injective Q := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨w, hwUg, hwKEp⟩ hw0
    have hw_ker : (⟨w, hwUg⟩ : Ug) ∈ K := by
      rw [LinearMap.mem_ker]
      exact hw0
    have hw_KE : w ∈ KE := ⟨⟨w, hwUg⟩, hw_ker, rfl⟩
    exact Subtype.ext (Submodule.disjoint_def.mp KE.orthogonal_disjoint w hw_KE hwKEp)
  -- Build a ℤ-basis of Ldom and its image ℤ-basis of Γimg
  obtain ⟨b_dom0⟩ := discrete_exists_zBasis Ldom
  let b_dom : Module.Basis (Fin j) ℤ Ldom :=
    b_dom0.reindex (Fin.castOrderIso hrk_Ldom).toEquiv
  let b_img_pts : Fin j → Γimg := fun i => ⟨PfT (b_dom i : E), ⟨(b_dom i : E), (b_dom i).2, rfl⟩⟩
  have h_img_li : LinearIndependent ℤ b_img_pts := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_E : ∑ i : Fin j, (c i : ℝ) • PfT (b_dom i : E) = 0 := by
      have hcoe := congrArg (fun u : Γimg => (u : E)) hc
      simp only [Submodule.coe_sum, SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ] at hcoe
      exact hcoe
    have hW_mem : ∑ i : Fin j, (c i : ℝ) • (b_dom i : E) ∈ W :=
      Submodule.sum_mem _ fun i _ => by
        rw [← hspan_Ldom]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (b_dom i).2)
    have hQ0 : Q ⟨∑ i : Fin j, (c i : ℝ) • (b_dom i : E), hW_mem⟩ = 0 := by
      simpa [Q, map_sum, map_smul] using hc_E
    have hsum0 : ∑ i : Fin j, (c i : ℝ) • (b_dom i : E) = 0 :=
      congrArg Subtype.val (hQ_inj (hQ0.trans (map_zero Q).symm))
    have hdom0 : ∑ i : Fin j, c i • b_dom i = 0 := by
      ext; simpa [← Int.cast_smul_eq_zsmul ℝ] using hsum0
    exact Fintype.linearIndependent_iff.mp b_dom.linearIndependent c hdom0
  have h_img_sp : ⊤ ≤ Submodule.span ℤ (Set.range b_img_pts) := by
    rintro ⟨_, ⟨x, hx_dom, rfl⟩⟩ _
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (b_dom.span_eq ▸ Submodule.mem_top : (⟨x, hx_dom⟩ : Ldom) ∈ Submodule.span ℤ (Set.range b_dom))
    rw [Finsupp.sum_fintype c (fun i r => r • b_dom i) (fun _ => zero_smul _ _)] at hc
    have hx_eq : x = ∑ i : Fin j, c i • (b_dom i : E) := by
      have hcoe := congrArg (fun u : Ldom => (u : E)) hc
      simp only [Submodule.coe_sum, SetLike.val_smul] at hcoe
      exact hcoe.symm
    have hPx_eq : (⟨PfT x, ⟨x, hx_dom, rfl⟩⟩ : Γimg) = ∑ i : Fin j, c i • b_img_pts i := by
      apply Subtype.ext
      change PfT x = (∑ i : Fin j, c i • b_img_pts i : Γimg)
      rw [hx_eq]
      simp [b_img_pts, map_sum, ← Int.cast_smul_eq_zsmul ℝ, map_smul]
    change (⟨PfT x, ⟨x, hx_dom, rfl⟩⟩ : Γimg) ∈ Submodule.span ℤ (Set.range b_img_pts)
    rw [hPx_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b_img : Module.Basis (Fin j) ℤ Γimg := Module.Basis.mk h_img_li h_img_sp
  have hrk_img : latticeRank Γimg = j := latticeRank_eq_of_zBasis b_img
  have hΓimg_ne : Γimg ≠ ⊥ := by
    intro h0
    rw [h0, latticeRank_bot] at hrk_img
    omega
  have hstab := lemma_cut_proj_stable L hf
  have hscale_le : scaleLattice f⁻¹ Γimg ≤ scaleLattice f⁻¹ (projLattice L Uf) :=
    scaleLattice_mono hΓimg_le
  have hscale_ne : scaleLattice f⁻¹ Γimg ≠ ⊥ := scaleLattice_ne_bot (inv_ne_zero hf.ne') hΓimg_ne
  have h1_le := hstab (scaleLattice f⁻¹ Γimg) hscale_le hscale_ne
  rw [latticeDet_scaleLattice (inv_pos.mpr hf) Γimg, hrk_img] at h1_le
  have hfj_le_img : f ^ j ≤ latticeDet Γimg := by
    calc f ^ j = 1 * f ^ j := (one_mul _).symm
      _ ≤ ((f⁻¹) ^ j * latticeDet Γimg) * f ^ j :=
          mul_le_mul_of_nonneg_right h1_le (pow_nonneg hf.le j)
      _ = (f⁻¹ ^ j * f ^ j) * latticeDet Γimg := by ring
      _ = ((f⁻¹ * f) ^ j) * latticeDet Γimg := by rw [← mul_pow]
      _ = latticeDet Γimg := by rw [inv_mul_cancel₀ hf.ne', one_pow, one_mul]
  -- Step 3: Relate latticeDet Γimg = Q.normDet * latticeDet Ldom
  let bW_dom : Fin j → W := fun i => ⟨(b_dom i : E), by
    rw [← hspan_Ldom]
    exact Submodule.subset_span (b_dom i).2⟩
  let e_euclid := EuclideanSpace.basisFun (Fin j) ℝ
  let A : EuclideanSpace ℝ (Fin j) →ₗ[ℝ] W := e_euclid.toBasis.constr ℝ bW_dom
  have hA_apply : ∀ i : Fin j, A (e_euclid i) = bW_dom i := fun i => by
    simp [A]
  have hA_normDet : A.normDet = latticeDet Ldom := by
    have hgramW : Matrix.gram ℝ bW_dom = Matrix.gram ℝ (fun i => (b_dom i : E)) := by
      ext a c; rfl
    have hsq : A.normDet ^ 2 = (Matrix.gram ℝ (fun i => (b_dom i : E))).det := by
      rw [← hgramW]
      simpa [hA_apply] using LinearMap.normDet_sq_eq_det_gram A e_euclid
    rw [latticeDet_eq_of_basis_card b_dom, ← Real.sqrt_sq (LinearMap.normDet_nonneg A), hsq]
  have hQA_normDet : (Q ∘ₗ A).normDet = latticeDet Γimg := by
    have hsq : (Q ∘ₗ A).normDet ^ 2 = (Matrix.gram ℝ (fun i => (b_img i : E))).det := by
      simpa [Matrix.gram_apply, hA_apply, Q, bW_dom, b_img, b_img_pts] using
        LinearMap.normDet_sq_eq_det_gram (Q ∘ₗ A) e_euclid
    rw [latticeDet_eq_of_basis_card b_img, ← Real.sqrt_sq (LinearMap.normDet_nonneg (Q ∘ₗ A)), hsq]
  have hfin_eq : Module.finrank ℝ (EuclideanSpace ℝ (Fin j)) = Module.finrank ℝ W := by
    rw [finrank_euclideanSpace_fin, hdim_W]
  have hdet_mul : latticeDet Γimg = Q.normDet * latticeDet Ldom := by
    rw [← hQA_normDet, ← hA_normDet]
    exact LinearMap.normDet_comp_of_finrank_eq A Q hfin_eq
  have hfg_le_Q : (f / g) ^ j ≤ Q.normDet := by
    rw [div_pow]
    rw [div_le_iff₀ (pow_pos hg j)]
    calc f ^ j ≤ latticeDet Γimg := hfj_le_img
      _ = Q.normDet * latticeDet Ldom := hdet_mul
      _ ≤ Q.normDet * g ^ j := mul_le_mul_of_nonneg_left hLdom_le_gj Q.normDet_nonneg
  -- Step 4: Bound Q.normDet ≤ ∏ i ∈ range j, T.singularValues i via exteriorPower.map
  let bu : OrthonormalBasis (Fin j) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (Fintype.equivFinOfCardEq (by simp [hdim_W]))
  let ω : ⋀[ℝ]^j E := exteriorPower.ιMulti ℝ j (fun i => (bu i : E))
  have hω_norm : ‖ω‖ = 1 := by
    have hsq : ‖ω‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq ω, exteriorPower.inner_ιMulti_self]
      have hgram1 : Matrix.gram ℝ (fun i => (bu i : E)) = 1 := by
        ext a c
        simp only [Matrix.gram_apply, Matrix.one_apply]
        exact orthonormal_iff_ite.mp bu.orthonormal a c
      rw [hgram1, Matrix.det_one]
    have h1 : ‖ω‖ = Real.sqrt (‖ω‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    rw [h1, hsq, Real.sqrt_one]
  have hmap_ω : ‖exteriorPower.map j PfT ω‖ = Q.normDet := by
    have hsq : ‖exteriorPower.map j PfT ω‖ ^ 2 = Q.normDet ^ 2 := by
      have hnd := LinearMap.normDet_sq_eq_det_gram Q bu
      simp only [RCLike.ofReal_real_eq_id, id_eq] at hnd
      rw [← real_inner_self_eq_norm_sq (exteriorPower.map j PfT ω), exteriorPower.map_apply_ιMulti,
        exteriorPower.inner_ιMulti_self, hnd]
      rfl
    have h1 : ‖exteriorPower.map j PfT ω‖ = Real.sqrt (‖exteriorPower.map j PfT ω‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    rw [h1, hsq, Real.sqrt_sq Q.normDet_nonneg]
  have hPf_bd : ∏ i ∈ Finset.range j, Pf.singularValues i ≤ 1 := by
    refine Finset.prod_le_one₀ (fun i _ => Pf.singularValues_nonneg i) fun i _ => ?_
    refine singularValues_le_one_of_norm_le Pf (fun x => ?_) i
    exact Submodule.norm_starProjection_apply_le Ufᗮ x
  have hQ_le_T : Q.normDet ≤ ∏ i ∈ Finset.range j, T.singularValues i := by
    calc Q.normDet
        = ‖exteriorPower.map j PfT ω‖ := hmap_ω.symm
      _ = ‖exteriorPower.map j Pf (exteriorPower.map j T ω)‖ := by
          simp [PfT, exteriorPower.map_comp]
      _ ≤ (∏ i ∈ Finset.range j, Pf.singularValues i) * ‖exteriorPower.map j T ω‖ :=
          norm_exteriorPower_map_le_prod_singularValues Pf j _
      _ ≤ 1 * ‖exteriorPower.map j T ω‖ :=
          mul_le_mul_of_nonneg_right hPf_bd (norm_nonneg _)
      _ = ‖exteriorPower.map j T ω‖ := one_mul _
      _ ≤ (∏ i ∈ Finset.range j, T.singularValues i) * ‖ω‖ :=
          norm_exteriorPower_map_le_prod_singularValues T j ω
      _ = ∏ i ∈ Finset.range j, T.singularValues i := by rw [hω_norm, mul_one]
  exact hfg_le_Q.trans hQ_le_T

end CanonicalCuts

end RystsovSubexponentialMortality
