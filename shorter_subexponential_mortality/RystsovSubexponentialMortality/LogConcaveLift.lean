module

public import RystsovSubexponentialMortality.Defs
public import RystsovSubexponentialMortality.GaussianPoisson
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import RystsovSubexponentialMortality.LatticeCuts
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

/-!
# Log-Concave Lattice Lift (LRR Theorem 1.1)

This module formalizes **LRR Theorem 1.1 (`exists_logConcave_lift`)** from
Letwin–Reis–Rothvoss (`arXiv:2610.29238v2`, Section 3).
-/

set_option autoImplicit false

namespace RystsovSubexponentialMortality

open scoped Real Topology InnerProductSpace RealInnerProductSpace BigOperators

/-! ## Section 1: Symmetric Positive-Definite & Semidefinite Operator Helpers -/

section OperatorHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Symmetric positive definite linear endomorphism on `E`. -/
def IsSPD (A : E →ₗ[ℝ] E) : Prop :=
  A.IsSymmetric ∧ ∀ v : E, v ≠ 0 → 0 < inner ℝ v (A v)

/-- Symmetric positive semidefinite linear endomorphism on `E`. -/
def IsSPSD (A : E →ₗ[ℝ] E) : Prop :=
  A.IsSymmetric ∧ ∀ v : E, 0 ≤ inner ℝ v (A v)

omit [FiniteDimensional ℝ E] in
lemma IsSPD.isSPSD {A : E →ₗ[ℝ] E} (hA : IsSPD A) : IsSPSD A :=
  ⟨hA.1, fun v => by
    by_cases hv : v = 0
    · simp [hv]
    · exact (hA.2 v hv).le⟩

omit [FiniteDimensional ℝ E] in
lemma IsSPD.smul {A : E →ₗ[ℝ] E} (hA : IsSPD A) {c : ℝ} (hc : 0 < c) : IsSPD (c • A) := by
  refine ⟨fun u v => ?_, fun v hv => ?_⟩
  · simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, hA.1 u v]
  · simp only [LinearMap.smul_apply, real_inner_smul_right]
    exact mul_pos hc (hA.2 v hv)

omit [FiniteDimensional ℝ E] in
lemma isSPD_smul_id {c : ℝ} (hc : 0 < c) : IsSPD (c • (LinearMap.id : E →ₗ[ℝ] E)) := by
  refine ⟨fun u v => ?_, fun v hv => ?_⟩
  · simp [real_inner_smul_right, real_inner_comm]
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    exact mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hv))

omit [FiniteDimensional ℝ E] in
lemma isSPSD_id : IsSPSD (LinearMap.id : E →ₗ[ℝ] E) :=
  ⟨fun _ _ => rfl, fun v => by simp⟩

/-- Construct the explicit inverse of an SPD operator via its orthonormal eigenbasis. -/
noncomputable def spdInv {A : E →ₗ[ℝ] E} (hA : IsSPD A) : E →ₗ[ℝ] E :=
  let e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := hA.1.eigenvectorBasis rfl
  let lam : Fin (Module.finrank ℝ E) → ℝ := hA.1.eigenvalues rfl
  let diagInv : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    { toFun := fun v => WithLp.toLp 2 (fun i => (lam i)⁻¹ * v i)
      map_add' := fun u v => by ext i; simp [mul_add]
      map_smul' := fun r v => by ext i; simp [mul_left_comm] }
  e.repr.symm.toLinearMap ∘ₗ diagInv ∘ₗ e.repr.toLinearMap

private lemma spd_eigenvalues_pos {A : E →ₗ[ℝ] E} (hA : IsSPD A) (i : Fin (Module.finrank ℝ E)) :
    0 < hA.1.eigenvalues rfl i := by
  let e := hA.1.eigenvectorBasis rfl
  have h1 := hA.2 (e i) (e.orthonormal.ne_zero i)
  have heig := hA.1.apply_eigenvectorBasis rfl i
  rw [heig, real_inner_smul_right, orthonormal_iff_ite.mp e.orthonormal i i, ite_eq_left rfl,
    mul_one] at h1
  exact h1

private lemma isSPSD_eigenvalues_nonneg {A : E →ₗ[ℝ] E} (hA : IsSPSD A)
    (i : Fin (Module.finrank ℝ E)) :
    0 ≤ hA.1.eigenvalues rfl i := by
  let e := hA.1.eigenvectorBasis rfl
  have h1 := hA.2 (e i)
  have heig := hA.1.apply_eigenvectorBasis rfl i
  rw [heig, real_inner_smul_right, orthonormal_iff_ite.mp e.orthonormal i i, ite_eq_left rfl,
    mul_one] at h1
  exact h1

private lemma spd_comp_spdInv {A : E →ₗ[ℝ] E} (hA : IsSPD A) :
    A ∘ₗ spdInv hA = LinearMap.id := by
  ext v
  set e := hA.1.eigenvectorBasis rfl
  set lam := hA.1.eigenvalues rfl
  have hlam : ∀ i, 0 < lam i := spd_eigenvalues_pos hA
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearMap.id_apply, spdInv]
  apply e.repr.injective
  ext i
  rw [hA.1.eigenvectorBasis_apply_self_apply rfl]
  simp only [LinearIsometryEquiv.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, RCLike.ofReal_real_eq_id, id_eq]
  change lam i * ((lam i)⁻¹ * (e.repr v).ofLp i) = (e.repr v).ofLp i
  rw [← mul_assoc, mul_inv_cancel₀ (hlam i).ne', one_mul]

private lemma spdInv_comp_spd {A : E →ₗ[ℝ] E} (hA : IsSPD A) :
    spdInv hA ∘ₗ A = LinearMap.id := by
  ext v
  set e := hA.1.eigenvectorBasis rfl
  set lam := hA.1.eigenvalues rfl
  have hlam : ∀ i, 0 < lam i := spd_eigenvalues_pos hA
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearMap.id_apply, spdInv]
  apply e.repr.injective
  ext i
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hrepr : (e.repr (e.repr.symm (WithLp.toLp 2 (fun i => (lam i)⁻¹ * (e.repr (A v)).ofLp i)))).ofLp i =
      (lam i)⁻¹ * (e.repr (A v)).ofLp i := by
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [hrepr, hA.1.eigenvectorBasis_apply_self_apply rfl]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  change (lam i)⁻¹ * (lam i * (e.repr v).ofLp i) = (e.repr v).ofLp i
  rw [← mul_assoc, inv_mul_cancel₀ (hlam i).ne', one_mul]

lemma IsSPD.isUnit {A : E →ₗ[ℝ] E} (hA : IsSPD A) : IsUnit A :=
  ⟨⟨A, spdInv hA, spd_comp_spdInv hA, spdInv_comp_spd hA⟩, rfl⟩

lemma IsSPD.ring_inverse_eq {A : E →ₗ[ℝ] E} (hA : IsSPD A) :
    Ring.inverse A = spdInv hA := by
  let u : (E →ₗ[ℝ] E)ˣ := ⟨A, spdInv hA, spd_comp_spdInv hA, spdInv_comp_spd hA⟩
  change Ring.inverse (u : E →ₗ[ℝ] E) = (u⁻¹ : (E →ₗ[ℝ] E)ˣ)
  exact Ring.inverse_unit u

lemma IsSPD.comp_inv {A : E →ₗ[ℝ] E} (hA : IsSPD A) :
    A ∘ₗ Ring.inverse A = LinearMap.id := by
  rw [hA.ring_inverse_eq]
  exact spd_comp_spdInv hA

lemma IsSPD.inv_comp {A : E →ₗ[ℝ] E} (hA : IsSPD A) :
    Ring.inverse A ∘ₗ A = LinearMap.id := by
  rw [hA.ring_inverse_eq]
  exact spdInv_comp_spd hA

@[simp]
lemma IsSPD.apply_inv_self {A : E →ₗ[ℝ] E} (hA : IsSPD A) (x : E) :
    A (Ring.inverse A x) = x :=
  LinearMap.congr_fun hA.comp_inv x

@[simp]
lemma IsSPD.inv_apply_self {A : E →ₗ[ℝ] E} (hA : IsSPD A) (x : E) :
    Ring.inverse A (A x) = x :=
  LinearMap.congr_fun hA.inv_comp x

lemma IsSPD.inv_isSPD {A : E →ₗ[ℝ] E} (hA : IsSPD A) : IsSPD (Ring.inverse A) := by
  refine ⟨fun u v => ?_, fun v hv => ?_⟩
  · have hu : u = A (Ring.inverse A u) := (hA.apply_inv_self u).symm
    have hv' : v = A (Ring.inverse A v) := (hA.apply_inv_self v).symm
    calc inner ℝ (Ring.inverse A u) v
        = inner ℝ (Ring.inverse A u) (A (Ring.inverse A v)) := by nth_rw 1 [hv']
      _ = inner ℝ (A (Ring.inverse A u)) (Ring.inverse A v) := (hA.1 _ _).symm
      _ = inner ℝ u (Ring.inverse A v) := by rw [← hu]
  · have hv' : Ring.inverse A v ≠ 0 := by
      intro h0
      have := congrArg A h0
      rw [hA.apply_inv_self, map_zero] at this
      exact hv this
    have hpos := hA.2 (Ring.inverse A v) hv'
    rwa [hA.apply_inv_self, real_inner_comm] at hpos

lemma IsSPD.injective {A : E →ₗ[ℝ] E} (hA : IsSPD A) : Function.Injective A :=
  Function.LeftInverse.injective hA.inv_apply_self

lemma IsSPD.exists_quad_bounds {A : E →ₗ[ℝ] E} (hA : IsSPD A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ v : E, c * ‖v‖ ^ 2 ≤ inner ℝ v (A v) ∧ inner ℝ v (A v) ≤ C * ‖v‖ ^ 2 := by
  set e := hA.1.eigenvectorBasis rfl
  set lam := hA.1.eigenvalues rfl
  have hlam : ∀ i, 0 < lam i := spd_eigenvalues_pos hA
  let C : ℝ := 1 + ∑ i : Fin (Module.finrank ℝ E), lam i
  have hC : 0 < C := by
    have : 0 ≤ ∑ i : Fin (Module.finrank ℝ E), lam i :=
      Finset.sum_nonneg fun i _ => (hlam i).le
    linarith
  let c : ℝ := (1 + ∑ i : Fin (Module.finrank ℝ E), (lam i)⁻¹)⁻¹
  have hc_sum : 0 < 1 + ∑ i : Fin (Module.finrank ℝ E), (lam i)⁻¹ := by
    have : 0 ≤ ∑ i : Fin (Module.finrank ℝ E), (lam i)⁻¹ :=
      Finset.sum_nonneg fun i _ => (inv_pos.mpr (hlam i)).le
    linarith
  have hc : 0 < c := inv_pos.mpr hc_sum
  refine ⟨c, C, hc, hC, fun v => ?_⟩
  have hinner : inner ℝ v (A v) = ∑ i : Fin (Module.finrank ℝ E), lam i * (e.repr v i) ^ 2 := by
    rw [← e.repr.inner_map_map v (A v), EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA.1.eigenvectorBasis_apply_self_apply rfl]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    ring
  have hnorm : ‖v‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ E), (e.repr v i) ^ 2 := by
    rw [← e.repr.norm_map v, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  rw [hinner, hnorm]
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hinv_le : (lam i)⁻¹ ≤ 1 + ∑ j : Fin (Module.finrank ℝ E), (lam j)⁻¹ := by
      have h1 : (lam i)⁻¹ ≤ ∑ j : Fin (Module.finrank ℝ E), (lam j)⁻¹ :=
        Finset.single_le_sum (fun j _ => (inv_pos.mpr (hlam j)).le) (Finset.mem_univ i)
      linarith
    calc c = (1 + ∑ j : Fin (Module.finrank ℝ E), (lam j)⁻¹)⁻¹ := rfl
      _ ≤ ((lam i)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr (hlam i)) hinv_le
      _ = lam i := inv_inv (lam i)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h1 : lam i ≤ ∑ j : Fin (Module.finrank ℝ E), lam j :=
      Finset.single_le_sum (fun j _ => (hlam j).le) (Finset.mem_univ i)
    linarith

lemma IsSPSD.trace_bound {A : E →ₗ[ℝ] E} (hA : IsSPSD A) {u : ℝ}
    (hu_pos : 0 < u) (hu : LinearMap.trace ℝ E A ≤ u) :
    (∀ v : E, inner ℝ v (A v) ≤ u * ‖v‖ ^ 2) ∧ (∀ v : E, ‖A v‖ ≤ u * ‖v‖) := by
  set e := hA.1.eigenvectorBasis rfl
  set lam := hA.1.eigenvalues rfl
  have hlam : ∀ i, 0 ≤ lam i := isSPSD_eigenvalues_nonneg hA
  have htr : LinearMap.trace ℝ E A = ∑ i : Fin (Module.finrank ℝ E), lam i :=
    hA.1.trace_eq_sum_eigenvalues rfl
  have hlam_le : ∀ i, lam i ≤ u := fun i => by
    have h1 : lam i ≤ ∑ j : Fin (Module.finrank ℝ E), lam j :=
      Finset.single_le_sum (fun j _ => hlam j) (Finset.mem_univ i)
    linarith
  have hnorm : ∀ v : E, ‖v‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ E), (e.repr v i) ^ 2 := fun v => by
    rw [← e.repr.norm_map v, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  constructor
  · intro v
    have hinner : inner ℝ v (A v) = ∑ i : Fin (Module.finrank ℝ E), lam i * (e.repr v i) ^ 2 := by
      rw [← e.repr.inner_map_map v (A v), EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hA.1.eigenvectorBasis_apply_self_apply rfl]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      ring
    rw [hinner, hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlam_le i) (sq_nonneg _)
  · intro v
    have hAv_norm : ‖A v‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ E), (lam i) ^ 2 * (e.repr v i) ^ 2 := by
      rw [← e.repr.norm_map (A v), EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hA.1.eigenvectorBasis_apply_self_apply rfl]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      ring
    have hsq : ‖A v‖ ^ 2 ≤ (u * ‖v‖) ^ 2 := by
      rw [hAv_norm, mul_pow, hnorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact sq_le_sq' (by linarith [hlam i, hu_pos]) (hlam_le i)
    nlinarith [norm_nonneg (A v), mul_nonneg hu_pos.le (norm_nonneg v)]

omit [FiniteDimensional ℝ E] in
lemma IsSPSD.ker_eq_orthogonal_range {A : E →ₗ[ℝ] E} (hA : IsSPSD A) :
    LinearMap.ker A = (LinearMap.range A)ᗮ := by
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_orthogonal, LinearMap.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro hv u
    rw [hA.1 u v, hv, inner_zero_right]
  · intro hv
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    have h := hv (A v)
    rwa [hA.1] at h

lemma IsSPSD.apply_eq_zero_of_inner_self_eq_zero {A : E →ₗ[ℝ] E} (hA : IsSPSD A)
    {v : E} (hv : inner ℝ v (A v) = 0) : A v = 0 := by
  set e := hA.1.eigenvectorBasis rfl
  set lam := hA.1.eigenvalues rfl
  have hlam : ∀ i, 0 ≤ lam i := isSPSD_eigenvalues_nonneg hA
  have hinner : inner ℝ v (A v) = ∑ i : Fin (Module.finrank ℝ E), lam i * (e.repr v i) ^ 2 := by
    rw [← e.repr.inner_map_map v (A v), EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA.1.eigenvectorBasis_apply_self_apply rfl]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    ring
  rw [hinner] at hv
  have hterm : ∀ i ∈ Finset.univ, lam i * (e.repr v i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hlam i) (sq_nonneg _)).mp hv
  apply e.repr.injective
  ext i
  rw [hA.1.eigenvectorBasis_apply_self_apply rfl, map_zero, PiLp.zero_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rcases mul_eq_zero.mp (hterm i (Finset.mem_univ i)) with hi | hi
  · change lam i * (e.repr v).ofLp i = 0; rw [hi, zero_mul]
  · change lam i * (e.repr v).ofLp i = 0; rw [sq_eq_zero_iff.mp hi, mul_zero]

/-- Restrict a symmetric PSD operator `A` to `U = LinearMap.range A`. -/
noncomputable def restrictToRange {A : E →ₗ[ℝ] E} (_hA : IsSPSD A) :
    (LinearMap.range A) →ₗ[ℝ] (LinearMap.range A) where
  toFun u := ⟨A u.1, LinearMap.mem_range_self A u.1⟩
  map_add' u v := by ext; exact map_add A u.1 v.1
  map_smul' r u := by ext; exact map_smul A r u.1

lemma restrictToRange_isSPD {A : E →ₗ[ℝ] E} (hA : IsSPSD A) :
    IsSPD (restrictToRange hA) := by
  refine ⟨fun u v => ?_, fun u hu => ?_⟩
  · change inner ℝ (A u.1) v.1 = inner ℝ u.1 (A v.1)
    exact hA.1 u.1 v.1
  · have hnn : 0 ≤ inner ℝ u.1 (A u.1) := hA.2 u.1
    refine lt_of_le_of_ne hnn ?_
    intro heq
    have hAu : A u.1 = 0 := hA.apply_eq_zero_of_inner_self_eq_zero heq.symm
    have hu_ker : u.1 ∈ LinearMap.ker A := hAu
    rw [hA.ker_eq_orthogonal_range] at hu_ker
    have hu0 : u.1 = 0 := Submodule.disjoint_def.mp (LinearMap.range A).orthogonal_disjoint
      u.1 u.2 hu_ker
    exact hu (Subtype.ext hu0)

end OperatorHelpers

/-! ## Section 2: LRR Lemma 3.1 (`rho_parallelogram_le`) -/

section Parallelogram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma sqrt_exp_eq (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  calc Real.sqrt (Real.exp x)
      = Real.sqrt (Real.exp (x / 2) * Real.exp (x / 2)) := by rw [← Real.exp_add, add_halves]
    _ = Real.exp (x / 2) := Real.sqrt_mul_self (Real.exp_pos _).le

omit [FiniteDimensional ℝ E] in
lemma gaussWeight_parallelogram {A : E →ₗ[ℝ] E} (_hA : IsSPD A) (u v : E) :
    gaussWeight A u * gaussWeight A v =
      Real.sqrt (gaussWeight A (u + v)) * Real.sqrt (gaussWeight A (u - v)) := by
  set Ainv := Ring.inverse A
  have hquad : 2 * inner ℝ u (Ainv u) + 2 * inner ℝ v (Ainv v) =
      inner ℝ (u + v) (Ainv (u + v)) + inner ℝ (u - v) (Ainv (u - v)) := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    ring
  rw [← Real.sqrt_mul (gaussWeight_nonneg _ _), gaussWeight, gaussWeight, gaussWeight, gaussWeight,
    ← Real.exp_add, ← Real.exp_add, sqrt_exp_eq]
  congr 1
  calc -Real.pi * inner ℝ u (Ainv u) + -Real.pi * inner ℝ v (Ainv v)
      = -(Real.pi / 2) * (2 * inner ℝ u (Ainv u) + 2 * inner ℝ v (Ainv v)) := by ring
    _ = -(Real.pi / 2) * (inner ℝ (u + v) (Ainv (u + v)) + inner ℝ (u - v) (Ainv (u - v))) := by
        rw [hquad]
    _ = (-Real.pi * inner ℝ (u + v) (Ainv (u + v)) +
          -Real.pi * inner ℝ (u - v) (Ainv (u - v))) / 2 := by ring

omit [FiniteDimensional ℝ E] in
lemma gaussWeight_sqrt_parallelogram {A : E →ₗ[ℝ] E} (hA : IsSPD A) (u v : E) :
    Real.sqrt (gaussWeight A u) * Real.sqrt (gaussWeight A v) =
      gaussWeight A ((1 / 2 : ℝ) • (u + v)) * gaussWeight A ((1 / 2 : ℝ) • (u - v)) := by
  have h1 := gaussWeight_parallelogram hA ((1 / 2 : ℝ) • (u + v)) ((1 / 2 : ℝ) • (u - v))
  have hsum : (1 / 2 : ℝ) • (u + v) + (1 / 2 : ℝ) • (u - v) = u := by
    rw [← smul_add]
    have : (u + v) + (u - v) = (2 : ℝ) • u := by rw [two_smul]; abel
    rw [this, smul_smul]
    norm_num
  have hdiff : (1 / 2 : ℝ) • (u + v) - (1 / 2 : ℝ) • (u - v) = v := by
    rw [← smul_sub]
    have : (u + v) - (u - v) = (2 : ℝ) • v := by rw [two_smul]; abel
    rw [this, smul_smul]
    norm_num
  rw [hsum, hdiff] at h1
  exact h1.symm

lemma sqrt_gaussWeight_eq {A : E →ₗ[ℝ] E} (hA : IsSPD A) (x : E) :
    Real.sqrt (gaussWeight A x) = gaussWeight ((2 : ℝ) • A) x := by
  have hcomp : ((2 : ℝ) • A) ∘ₗ ((2 : ℝ)⁻¹ • Ring.inverse A) = LinearMap.id := by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_smul, smul_smul]
    rw [hA.apply_inv_self]
    norm_num
  have hcomp' : ((2 : ℝ)⁻¹ • Ring.inverse A) ∘ₗ ((2 : ℝ) • A) = LinearMap.id := by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_smul, smul_smul]
    rw [hA.inv_apply_self]
    norm_num
  let u : (E →ₗ[ℝ] E)ˣ := ⟨(2 : ℝ) • A, (2 : ℝ)⁻¹ • Ring.inverse A, hcomp, hcomp'⟩
  have hinv : Ring.inverse ((2 : ℝ) • A) = (2 : ℝ)⁻¹ • Ring.inverse A := by
    change Ring.inverse (u : E →ₗ[ℝ] E) = (u⁻¹ : (E →ₗ[ℝ] E)ˣ)
    exact Ring.inverse_unit u
  rw [gaussWeight, gaussWeight, sqrt_exp_eq, hinv, LinearMap.smul_apply, real_inner_smul_right]
  congr 1
  ring

lemma summable_sqrt_gaussWeight_lattice (L : Submodule ℤ E) [DiscreteTopology L]
    {A : E →ₗ[ℝ] E} (hA : IsSPD A) (x : E) :
    Summable (fun y : L => Real.sqrt (gaussWeight A (x + (y : E)))) := by
  simp_rw [sqrt_gaussWeight_eq hA]
  have h2A : IsSPD ((2 : ℝ) • A) := hA.smul zero_lt_two
  exact summable_gaussWeight_lattice L h2A.1 h2A.2 x

/-- Explicit parity bijection `(Fin m → ℤ) × (Fin m → ℤ) ≃ (Fin m → Fin 2) × (Fin m → ℤ) × (Fin m → ℤ)`
sending `(r, q₁, q₂) ↦ (r + q₁ + q₂, q₁ - q₂)`, so `(z₁ + z₂, z₁ - z₂) = (r + 2 q₁, r + 2 q₂)`. -/
private def paritySplitEquiv (m : ℕ) :
    (Fin m → ℤ) × (Fin m → ℤ) ≃ (Fin m → Fin 2) × (Fin m → ℤ) × (Fin m → ℤ) where
  toFun p :=
    (fun i => ⟨((p.1 i + p.2 i) % 2).toNat, by omega⟩,
     fun i => (p.1 i + p.2 i) / 2,
     fun i => (p.1 i - p.2 i) / 2)
  invFun t :=
    (fun i => (t.1 i : ℤ) + t.2.1 i + t.2.2 i,
     fun i => t.2.1 i - t.2.2 i)
  left_inv p := by
    ext i
    · dsimp only
      have hfin : (⟨((p.1 i + p.2 i) % 2).toNat, by omega⟩ : Fin 2).val =
          ((p.1 i + p.2 i) % 2).toNat := rfl
      omega
    · dsimp only
      omega
  right_inv t := by
    ext i
    · dsimp only
      have h1 : (t.1 i : ℤ) + t.2.1 i + t.2.2 i + (t.2.1 i - t.2.2 i) =
          (t.1 i : ℤ) + 2 * t.2.1 i := by ring
      have h2 : (t.1 i : ℤ) = 0 ∨ (t.1 i : ℤ) = 1 := by omega
      omega
    · dsimp only
      omega
    · dsimp only
      have h2 : (t.1 i : ℤ) = 0 ∨ (t.1 i : ℤ) = 1 := by omega
      omega

private lemma tsum_parity_split {m : ℕ} (F : (Fin m → ℤ) × (Fin m → ℤ) → ℝ)
    (hF : Summable F)
    (hslice : ∀ r : Fin m → Fin 2,
      Summable (fun q : (Fin m → ℤ) × (Fin m → ℤ) => F ((paritySplitEquiv m).symm (r, q)))) :
    ∑' p : (Fin m → ℤ) × (Fin m → ℤ), F p =
      ∑ r : Fin m → Fin 2,
        ∑' q : (Fin m → ℤ) × (Fin m → ℤ), F ((paritySplitEquiv m).symm (r, q)) := by
  rw [← (paritySplitEquiv m).symm.tsum_eq]
  have hF' : Summable (fun t : (Fin m → Fin 2) × (Fin m → ℤ) × (Fin m → ℤ) =>
      F ((paritySplitEquiv m).symm t)) :=
    (paritySplitEquiv m).symm.summable_iff.mpr hF
  rw [Summable.tsum_prod' hF' hslice, tsum_fintype]

private lemma paritySplit_sum_eq (m : ℕ) (r : Fin m → Fin 2) (q₁ q₂ : Fin m → ℤ) :
    ((paritySplitEquiv m).symm (r, q₁, q₂)).1 + ((paritySplitEquiv m).symm (r, q₁, q₂)).2 =
      (fun i => (r i : ℤ) + 2 * q₁ i) := by
  ext i; dsimp [paritySplitEquiv]; ring

private lemma paritySplit_diff_eq (m : ℕ) (r : Fin m → Fin 2) (q₁ q₂ : Fin m → ℤ) :
    ((paritySplitEquiv m).symm (r, q₁, q₂)).1 - ((paritySplitEquiv m).symm (r, q₁, q₂)).2 =
      (fun i => (r i : ℤ) + 2 * q₂ i) := by
  ext i; dsimp [paritySplitEquiv]; ring

private lemma summable_sqrt_gaussWeight_coset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (toE : (Fin m → ℤ) →+ E) {A : E →ₗ[ℝ] E}
    (hsum_sqrt : ∀ v : E, Summable (fun z : Fin m → ℤ => Real.sqrt (gaussWeight A (v + toE z))))
    (v : E) (r : Fin m → Fin 2) :
    Summable (fun q : Fin m → ℤ =>
      Real.sqrt (gaussWeight A (v + toE (fun i => (r i : ℤ) + 2 * q i)))) :=
  (hsum_sqrt v).comp_injective fun _ _ hq => by
    ext i
    exact Int.eq_of_mul_eq_mul_left (by decide) (add_left_cancel (congrFun hq i))

private lemma rho_parallelogram_coset_prod {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (toE : (Fin m → ℤ) →+ E) {A : E →ₗ[ℝ] E}
    (hsum_sqrt : ∀ v : E, Summable (fun z : Fin m → ℤ => Real.sqrt (gaussWeight A (v + toE z))))
    (x y : E) (r : Fin m → Fin 2) :
    (∑' q : Fin m → ℤ,
      Real.sqrt (gaussWeight A (x + y + toE (fun i => (r i : ℤ) + 2 * q i)))) *
    (∑' q : Fin m → ℤ,
      Real.sqrt (gaussWeight A (x - y + toE (fun i => (r i : ℤ) + 2 * q i)))) =
      ∑' q : (Fin m → ℤ) × (Fin m → ℤ),
        Real.sqrt (gaussWeight A (x + y + toE (((paritySplitEquiv m).symm (r, q)).1 +
          ((paritySplitEquiv m).symm (r, q)).2))) *
        Real.sqrt (gaussWeight A (x - y + toE (((paritySplitEquiv m).symm (r, q)).1 -
          ((paritySplitEquiv m).symm (r, q)).2))) := by
  have hs1 := summable_sqrt_gaussWeight_coset toE hsum_sqrt (x + y) r
  have hs2 := summable_sqrt_gaussWeight_coset toE hsum_sqrt (x - y) r
  have hs0 := hs1.mul_of_nonneg hs2 (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
  rw [hs1.tsum_mul_tsum hs2 hs0]
  refine tsum_congr fun q => ?_
  rw [paritySplit_sum_eq, paritySplit_diff_eq]

private lemma rho_parallelogram_prod_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (toE : (Fin m → ℤ) →+ E) {A : E →ₗ[ℝ] E} (hA : IsSPD A)
    (hsum : ∀ v : E, Summable (fun z : Fin m → ℤ => gaussWeight A (v + toE z)))
    (hsum_sqrt : ∀ v : E, Summable (fun z : Fin m → ℤ => Real.sqrt (gaussWeight A (v + toE z))))
    (x y : E) :
    (∑' z, gaussWeight A (x + toE z)) * (∑' z, gaussWeight A (y + toE z)) =
      ∑ r : Fin m → Fin 2,
        (∑' q : Fin m → ℤ,
          Real.sqrt (gaussWeight A (x + y + toE (fun i => (r i : ℤ) + 2 * q i)))) *
        (∑' q : Fin m → ℤ,
          Real.sqrt (gaussWeight A (x - y + toE (fun i => (r i : ℤ) + 2 * q i)))) := by
  have hxy_prod : Summable (fun p : (Fin m → ℤ) × (Fin m → ℤ) =>
      gaussWeight A (x + toE p.1) * gaussWeight A (y + toE p.2)) :=
    (hsum x).mul_of_nonneg (hsum y) (fun _ => gaussWeight_nonneg _ _)
      (fun _ => gaussWeight_nonneg _ _)
  rw [(hsum x).tsum_mul_tsum (hsum y) hxy_prod]
  have hF_eq : ∀ p : (Fin m → ℤ) × (Fin m → ℤ),
      gaussWeight A (x + toE p.1) * gaussWeight A (y + toE p.2) =
        Real.sqrt (gaussWeight A (x + y + toE (p.1 + p.2))) *
          Real.sqrt (gaussWeight A (x - y + toE (p.1 - p.2))) := fun p => by
    rw [gaussWeight_parallelogram hA, map_add, map_sub, add_add_add_comm, add_sub_add_comm]
  have hF : Summable (fun p : (Fin m → ℤ) × (Fin m → ℤ) =>
      Real.sqrt (gaussWeight A (x + y + toE (p.1 + p.2))) *
        Real.sqrt (gaussWeight A (x - y + toE (p.1 - p.2)))) :=
    hxy_prod.congr hF_eq
  have hslice : ∀ r : Fin m → Fin 2,
      Summable (fun q : (Fin m → ℤ) × (Fin m → ℤ) =>
        Real.sqrt (gaussWeight A (x + y + toE (((paritySplitEquiv m).symm (r, q)).1 +
          ((paritySplitEquiv m).symm (r, q)).2))) *
        Real.sqrt (gaussWeight A (x - y + toE (((paritySplitEquiv m).symm (r, q)).1 -
          ((paritySplitEquiv m).symm (r, q)).2)))) := by
    intro r
    have hs0 := (summable_sqrt_gaussWeight_coset toE hsum_sqrt (x + y) r).mul_of_nonneg
      (summable_sqrt_gaussWeight_coset toE hsum_sqrt (x - y) r)
      (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    refine hs0.congr fun q => ?_
    rw [paritySplit_sum_eq, paritySplit_diff_eq]
  rw [tsum_congr hF_eq,
    tsum_parity_split (fun p : (Fin m → ℤ) × (Fin m → ℤ) =>
      Real.sqrt (gaussWeight A (x + y + toE (p.1 + p.2))) *
        Real.sqrt (gaussWeight A (x - y + toE (p.1 - p.2)))) hF hslice]
  exact Fintype.sum_congr _ _ fun r => (rho_parallelogram_coset_prod toE hsum_sqrt x y r).symm

private lemma rho_parallelogram_sq_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (toE : (Fin m → ℤ) →+ E) {A : E →ₗ[ℝ] E} (hA : IsSPD A)
    (hsum : ∀ v : E, Summable (fun z : Fin m → ℤ => gaussWeight A (v + toE z)))
    (hsum_sqrt : ∀ v : E, Summable (fun z : Fin m → ℤ => Real.sqrt (gaussWeight A (v + toE z))))
    (v : E) :
    (∑ r : Fin m → Fin 2,
      (∑' q : Fin m → ℤ,
        Real.sqrt (gaussWeight A (v + toE (fun i => (r i : ℤ) + 2 * q i)))) ^ 2) =
      (∑' z, gaussWeight A (v + toE z)) * (∑' z, gaussWeight A (toE z)) := by
  have hsum_0 : Summable (fun z : Fin m → ℤ => gaussWeight A (toE z)) :=
    (hsum 0).congr fun z => by simp
  have hsum_sqrt_sub : ∀ r : Fin m → Fin 2,
      Summable (fun q : Fin m → ℤ =>
        Real.sqrt (gaussWeight A (v + toE (fun i => (r i : ℤ) + 2 * q i)))) := fun r =>
    (hsum_sqrt v).comp_injective fun q₁ q₂ hq => by
      ext i
      have hi := congrFun hq i
      exact Int.eq_of_mul_eq_mul_left (by decide) (add_left_cancel hi)
  let G : (Fin m → ℤ) × (Fin m → ℤ) → ℝ := fun p =>
    gaussWeight A (v + toE p.1) * gaussWeight A (toE p.2)
  have hG : Summable G :=
    (hsum v).mul_of_nonneg hsum_0 (fun _ => gaussWeight_nonneg _ _)
      (fun _ => gaussWeight_nonneg _ _)
  have hG_eq : ∀ (r : Fin m → Fin 2) (q : (Fin m → ℤ) × (Fin m → ℤ)),
      G ((paritySplitEquiv m).symm (r, q)) =
        Real.sqrt (gaussWeight A (v + toE (fun i => (r i : ℤ) + 2 * q.1 i))) *
          Real.sqrt (gaussWeight A (v + toE (fun i => (r i : ℤ) + 2 * q.2 i))) := by
    intro r q
    dsimp [G, paritySplitEquiv]
    rw [gaussWeight_sqrt_parallelogram hA]
    have hadd : toE (fun i => (r i : ℤ) + 2 * q.1 i) +
        toE (fun i => (r i : ℤ) + 2 * q.2 i) =
        (2 : ℝ) • toE (fun i => (r i : ℤ) + q.1 i + q.2 i) := by
      rw [← map_add]
      have heq : (fun i => (r i : ℤ) + 2 * q.1 i) + (fun i => (r i : ℤ) + 2 * q.2 i) =
          (fun i => (r i : ℤ) + q.1 i + q.2 i) + (fun i => (r i : ℤ) + q.1 i + q.2 i) := by
        ext i; simp only [Pi.add_apply]; ring
      rw [heq, map_add, ← two_smul ℝ]
    have hu1 : (1 / 2 : ℝ) • ((v + toE (fun i => (r i : ℤ) + 2 * q.1 i)) +
        (v + toE (fun i => (r i : ℤ) + 2 * q.2 i))) =
        v + toE (fun i => (r i : ℤ) + q.1 i + q.2 i) := by
      have h2v : (v + toE (fun i => (r i : ℤ) + 2 * q.1 i)) +
          (v + toE (fun i => (r i : ℤ) + 2 * q.2 i)) =
          (2 : ℝ) • (v + toE (fun i => (r i : ℤ) + q.1 i + q.2 i)) := by
        rw [smul_add, ← hadd, two_smul]; abel
      rw [h2v, smul_smul]; norm_num
    have hsub : toE (fun i => (r i : ℤ) + 2 * q.1 i) -
        toE (fun i => (r i : ℤ) + 2 * q.2 i) =
        (2 : ℝ) • toE (fun i => q.1 i - q.2 i) := by
      rw [← map_sub]
      have heq : (fun i => (r i : ℤ) + 2 * q.1 i) - (fun i => (r i : ℤ) + 2 * q.2 i) =
          (fun i => q.1 i - q.2 i) + (fun i => q.1 i - q.2 i) := by
        ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
      rw [heq, map_add, ← two_smul ℝ]
    have hu2 : (1 / 2 : ℝ) • ((v + toE (fun i => (r i : ℤ) + 2 * q.1 i)) -
        (v + toE (fun i => (r i : ℤ) + 2 * q.2 i))) =
        toE (fun i => q.1 i - q.2 i) := by
      have h1 : (v + toE (fun i => (r i : ℤ) + 2 * q.1 i)) -
          (v + toE (fun i => (r i : ℤ) + 2 * q.2 i)) =
          toE (fun i => (r i : ℤ) + 2 * q.1 i) - toE (fun i => (r i : ℤ) + 2 * q.2 i) := by
        abel
      rw [h1, hsub, smul_smul]; norm_num
    rw [hu1, hu2]
  have hsG : ∀ r : Fin m → Fin 2, Summable (fun q : (Fin m → ℤ) × (Fin m → ℤ) =>
      Real.sqrt (gaussWeight A (v + toE (fun i => (r i : ℤ) + 2 * q.1 i))) *
        Real.sqrt (gaussWeight A (v + toE (fun i => (r i : ℤ) + 2 * q.2 i)))) :=
    fun r => (hsum_sqrt_sub r).mul_of_nonneg (hsum_sqrt_sub r) (fun _ => Real.sqrt_nonneg _)
      (fun _ => Real.sqrt_nonneg _)
  have hsliceG : ∀ r : Fin m → Fin 2,
      Summable (fun q : (Fin m → ℤ) × (Fin m → ℤ) => G ((paritySplitEquiv m).symm (r, q))) :=
    fun r => (hsG r).congr (fun q => (hG_eq r q).symm)
  have hsum_prod : ∀ r : Fin m → Fin 2,
      (∑' q : Fin m → ℤ,
        Real.sqrt (gaussWeight A (v + toE (fun i => (r i : ℤ) + 2 * q i)))) ^ 2 =
        ∑' q : (Fin m → ℤ) × (Fin m → ℤ), G ((paritySplitEquiv m).symm (r, q)) := by
    intro r
    rw [sq, (hsum_sqrt_sub r).tsum_mul_tsum (hsum_sqrt_sub r) (hsG r)]
    congr 1 with q
    exact (hG_eq r q).symm
  simp_rw [hsum_prod]
  rw [← tsum_parity_split G hG hsliceG, (hsum v).tsum_mul_tsum hsum_0 hG]

private lemma rho_parallelogram_le_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (toE : (Fin m → ℤ) →+ E) {A : E →ₗ[ℝ] E} (hA : IsSPD A)
    (hsum : ∀ v : E, Summable (fun z : Fin m → ℤ => gaussWeight A (v + toE z)))
    (hsum_sqrt : ∀ v : E, Summable (fun z : Fin m → ℤ => Real.sqrt (gaussWeight A (v + toE z))))
    (x y : E) :
    (∑' z, gaussWeight A (x + toE z)) ^ 2 * (∑' z, gaussWeight A (y + toE z)) ^ 2 ≤
      (∑' z, gaussWeight A (toE z)) ^ 2 *
        (∑' z, gaussWeight A (x + y + toE z)) * (∑' z, gaussWeight A (x - y + toE z)) := by
  let S₁ : (Fin m → Fin 2) → ℝ := fun r =>
    ∑' q : Fin m → ℤ, Real.sqrt (gaussWeight A (x + y + toE (fun i => (r i : ℤ) + 2 * q i)))
  let S₂ : (Fin m → Fin 2) → ℝ := fun r =>
    ∑' q : Fin m → ℤ, Real.sqrt (gaussWeight A (x - y + toE (fun i => (r i : ℤ) + 2 * q i)))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m → Fin 2)) S₁ S₂
  rw [← rho_parallelogram_prod_eq toE hA hsum hsum_sqrt x y] at hcs
  rw [rho_parallelogram_sq_sum toE hA hsum hsum_sqrt (x + y),
    rho_parallelogram_sq_sum toE hA hsum hsum_sqrt (x - y)] at hcs
  calc (∑' z, gaussWeight A (x + toE z)) ^ 2 * (∑' z, gaussWeight A (y + toE z)) ^ 2
      = ((∑' z, gaussWeight A (x + toE z)) * (∑' z, gaussWeight A (y + toE z))) ^ 2 := by ring
    _ ≤ ((∑' z, gaussWeight A (x + y + toE z)) * (∑' z, gaussWeight A (toE z))) *
          ((∑' z, gaussWeight A (x - y + toE z)) * (∑' z, gaussWeight A (toE z))) := hcs
    _ = (∑' z, gaussWeight A (toE z)) ^ 2 *
          (∑' z, gaussWeight A (x + y + toE z)) * (∑' z, gaussWeight A (x - y + toE z)) := by
        ring

/-- **LRR Lemma 3.1**: Lattice Gaussian parallelogram inequality
`ρ_A(x + L)^2 * ρ_A(y + L)^2 ≤ ρ_A(L)^2 * ρ_A(x + y + L) * ρ_A(x - y + L)`. -/
theorem rho_parallelogram_le (L : Submodule ℤ E) [DiscreteTopology L]
    {A : E →ₗ[ℝ] E} (hA : IsSPD A) (x y : E) :
    gaussSumLattice A L x ^ 2 * gaussSumLattice A L y ^ 2 ≤
      gaussSumLattice A L 0 ^ 2 * gaussSumLattice A L (x + y) * gaussSumLattice A L (x - y) := by
  obtain ⟨b⟩ := discrete_exists_zBasis L
  let equivL : (Fin (latticeRank L) → ℤ) ≃ L :=
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin (latticeRank L))).symm.toEquiv.trans b.repr.symm.toEquiv
  let toE : (Fin (latticeRank L) → ℤ) →+ E :=
    { toFun := fun z => (equivL z : E)
      map_zero' := by
        change ((equivL 0 : L) : E) = 0
        have h0 : equivL 0 = 0 := by simp [equivL]
        rw [h0]; rfl
      map_add' := fun z₁ z₂ => by
        change ((equivL (z₁ + z₂) : L) : E) = ((equivL z₁ : L) : E) + ((equivL z₂ : L) : E)
        rw [← Submodule.coe_add]
        congr 1
        simp [equivL, map_add] }
  have hsum : ∀ v : E, Summable (fun z : Fin (latticeRank L) → ℤ => gaussWeight A (v + toE z)) :=
    fun v => (equivL.summable_iff (f := fun l : L => gaussWeight A (v + (l : E)))).mpr
      (summable_gaussWeight_lattice L hA.1 hA.2 v)
  have hsum_sqrt : ∀ v : E,
      Summable (fun z : Fin (latticeRank L) → ℤ => Real.sqrt (gaussWeight A (v + toE z))) :=
    fun v => (equivL.summable_iff (f := fun l : L => Real.sqrt (gaussWeight A (v + (l : E))))).mpr
      (summable_sqrt_gaussWeight_lattice L hA v)
  have htsum : ∀ v : E, gaussSumLattice A L v = ∑' z, gaussWeight A (v + toE z) := fun v => by
    unfold gaussSumLattice
    exact (equivL.tsum_eq (fun l : L => gaussWeight A (v + (l : E)))).symm
  have htsum0 : gaussSumLattice A L 0 = ∑' z, gaussWeight A (toE z) := by
    rw [htsum 0]
    congr 1 with z; simp
  rw [htsum x, htsum y, htsum0, htsum (x + y), htsum (x - y)]
  exact rho_parallelogram_le_aux toE hA hsum hsum_sqrt x y

end Parallelogram

/-! ## Section 3: 1D Directional Second Derivative & Log-Concavity (LRR Lemmas 3.2 & 3.3) -/

section DirectionalLogConcave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma gaussSumLattice_pos (L : Submodule ℤ E) [DiscreteTopology L]
    {A : E →ₗ[ℝ] E} (hA : IsSPD A) (x : E) :
    0 < gaussSumLattice A L x := by
  have hsum := summable_gaussWeight_lattice L hA.1 hA.2 x
  have h0 : gaussWeight A (x + ((0 : L) : E)) ≤ gaussSumLattice A L x :=
    hsum.le_tsum (0 : L) (fun _ _ => gaussWeight_nonneg _ _)
  exact lt_of_lt_of_le (gaussWeight_pos A _) h0

omit [FiniteDimensional ℝ E] in
lemma gaussSumLattice_neg (L : Submodule ℤ E) (A : E →ₗ[ℝ] E) (x : E) :
    gaussSumLattice A L (-x) = gaussSumLattice A L x := by
  unfold gaussSumLattice
  let negEquiv : L ≃ L := Equiv.neg L
  rw [← negEquiv.tsum_eq]
  congr 1 with y
  change gaussWeight A (-x + ((-y : L) : E)) = gaussWeight A (x + (y : E))
  have hxy : -x + ((-y : L) : E) = -(x + (y : E)) := by
    rw [Submodule.coe_neg]; abel
  rw [hxy]
  simp only [gaussWeight, map_neg, inner_neg_neg]

omit [FiniteDimensional ℝ E] in
lemma gaussSumLattice_add_mem (L : Submodule ℤ E) (A : E →ₗ[ℝ] E) (x : E) (l : L) :
    gaussSumLattice A L (x + (l : E)) = gaussSumLattice A L x := by
  unfold gaussSumLattice
  let addEquiv : L ≃ L := Equiv.addLeft l
  conv_rhs => rw [← addEquiv.tsum_eq]
  congr 1 with y
  change gaussWeight A (x + (l : E) + (y : E)) = gaussWeight A (x + ((l + y : L) : E))
  rw [Submodule.coe_add, add_assoc]

private lemma gaussWeight_le_exp_of_bounds {A : E →ₗ[ℝ] E} (hA : IsSPD A) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : E, gaussWeight A z ≤ Real.exp (-c * ‖z‖ ^ 2) := by
  obtain ⟨c, _, hc, _, hbd⟩ := hA.inv_isSPD.exists_quad_bounds
  refine ⟨Real.pi * c, mul_pos Real.pi_pos hc, fun z => ?_⟩
  unfold gaussWeight
  rw [Real.exp_le_exp]
  have h1 := mul_le_mul_of_nonneg_left (hbd z).1 Real.pi_pos.le
  linarith

omit [FiniteDimensional ℝ E] in
private lemma norm_shift_sq_ge (x v : E) {R t : ℝ} (ht : |t| ≤ R) :
    (1 / 2 : ℝ) * ‖x‖ ^ 2 - R ^ 2 * ‖v‖ ^ 2 ≤ ‖x + t • v‖ ^ 2 := by
  have h1 : ‖x‖ ≤ ‖x + t • v‖ + ‖t • v‖ := by
    calc ‖x‖ = ‖(x + t • v) - t • v‖ := by congr 1; abel
      _ ≤ ‖x + t • v‖ + ‖t • v‖ := norm_sub_le (x + t • v) (t • v)
  have h2 : ‖x‖ ^ 2 ≤ 2 * ‖x + t • v‖ ^ 2 + 2 * ‖t • v‖ ^ 2 := by
    have ha : (‖x + t • v‖ - ‖t • v‖) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [norm_nonneg x, norm_nonneg (x + t • v), norm_nonneg (t • v)]
  have htv : ‖t • v‖ ^ 2 ≤ R ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs]
    have hpow : |t| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  linarith

lemma gaussSumLattice_continuous (L : Submodule ℤ E) [DiscreteTopology L]
    {A : E →ₗ[ℝ] E} (hA : IsSPD A) :
    Continuous (gaussSumLattice A L) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨c, hc, hbd⟩ := gaussWeight_le_exp_of_bounds hA
  let C₀ : ℝ := Real.exp (c * 1 ^ 2)
  let u : L → ℝ := fun y => C₀ * Real.exp (-(c / 2) * ‖x₀ + (y : E)‖ ^ 2)
  have hu : Summable u :=
    (summable_poly_mul_exp_neg_sq_lattice L (half_pos hc) x₀ 0).mul_left C₀ |>.congr fun y => by
      simp [u]
  have hcont : ContinuousOn (gaussSumLattice A L) (Metric.ball x₀ 1) := by
    refine continuousOn_tsum (fun y => ?_) hu (fun y x hx => ?_)
    · have hlin : Continuous (fun z : E => inner ℝ (z + (y : E)) (Ring.inverse A (z + (y : E)))) :=
        ((continuous_id.add continuous_const).inner
          ((LinearMap.continuous_of_finiteDimensional (Ring.inverse A)).comp
            (continuous_id.add continuous_const)))
      exact (Real.continuous_exp.comp (continuous_const.mul hlin)).continuousOn
    · rw [Real.norm_of_nonneg (gaussWeight_nonneg _ _)]
      have hx1 : ‖x - x₀‖ ≤ 1 := by
        simpa [dist_eq_norm] using (Metric.mem_ball.mp hx).le
      have hsq : (1 / 2 : ℝ) * ‖x₀ + (y : E)‖ ^ 2 - 1 ^ 2 ≤ ‖x + (y : E)‖ ^ 2 := by
        have htri : ‖x₀ + (y : E)‖ ≤ ‖x + (y : E)‖ + ‖x - x₀‖ := by
          have : x₀ + (y : E) = (x + (y : E)) - (x - x₀) := by abel
          rw [this]
          exact norm_sub_le _ _
        have hsq2 : ‖x₀ + (y : E)‖ ^ 2 ≤ 2 * ‖x + (y : E)‖ ^ 2 + 2 * ‖x - x₀‖ ^ 2 := by
          have : (‖x + (y : E)‖ - ‖x - x₀‖) ^ 2 ≥ 0 := sq_nonneg _
          nlinarith [norm_nonneg (x₀ + (y : E)), norm_nonneg (x + (y : E)), norm_nonneg (x - x₀)]
        have hxx0 : ‖x - x₀‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg (x - x₀)]
        linarith
      calc gaussWeight A (x + (y : E))
          ≤ Real.exp (-c * ‖x + (y : E)‖ ^ 2) := hbd _
        _ ≤ Real.exp (-c * ((1 / 2 : ℝ) * ‖x₀ + (y : E)‖ ^ 2 - 1 ^ 2)) := by
            rw [Real.exp_le_exp]
            exact mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr hc.le)
        _ = u y := by
            dsimp [u, C₀]
            rw [← Real.exp_add]
            congr 1
            ring
  exact hcont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))

/-- First and second derivatives of `t ↦ gaussSumLattice A L (x + t • v)`. -/
private lemma gaussSumLattice_line_hasDeriv2 (L : Submodule ℤ E) [DiscreteTopology L]
    {A : E →ₗ[ℝ] E} (hA : IsSPD A) (x v : E) :
    let Ainv := Ring.inverse A
    let α : ℝ → L → ℝ := fun t l => inner ℝ (Ainv v) (x + t • v + (l : E))
    let φ : ℝ → ℝ := fun t => gaussSumLattice A L (x + t • v)
    let φ' : ℝ → ℝ := fun t => ∑' l : L, -2 * Real.pi * α t l * gaussWeight A (x + t • v + (l : E))
    let φ'' : ℝ → ℝ := fun t =>
      ∑' l : L, (-2 * Real.pi * inner ℝ v (Ainv v) + 4 * Real.pi ^ 2 * α t l ^ 2) *
        gaussWeight A (x + t • v + (l : E))
    (∀ t, HasDerivAt φ (φ' t) t) ∧ (∀ t, HasDerivAt φ' (φ'' t) t) ∧
      (∀ t, Summable (fun l : L => α t l * gaussWeight A (x + t • v + (l : E)))) ∧
      (∀ t, Summable (fun l : L => α t l ^ 2 * gaussWeight A (x + t • v + (l : E)))) := by
  intro Ainv α φ φ' φ''
  obtain ⟨c, hc, hbd⟩ := gaussWeight_le_exp_of_bounds hA
  have hAinv_sym : Ainv.IsSymmetric := hA.inv_isSPD.1
  have hquad_deriv : ∀ (l : L) (t : ℝ),
      HasDerivAt (fun s : ℝ => inner ℝ (x + s • v + (l : E)) (Ainv (x + s • v + (l : E))))
        (2 * α t l) t := by
    intro l t
    have hpoly : (fun s : ℝ => inner ℝ (x + s • v + (l : E)) (Ainv (x + s • v + (l : E)))) =
        fun s : ℝ => inner ℝ (x + (l : E)) (Ainv (x + (l : E))) +
          (2 * inner ℝ (Ainv v) (x + (l : E))) * s + inner ℝ v (Ainv v) * s ^ 2 := by
      ext s
      have heq : x + s • v + (l : E) = (x + (l : E)) + s • v := by abel
      rw [heq, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
      have hsym : inner ℝ (x + (l : E)) (Ainv v) = inner ℝ (Ainv v) (x + (l : E)) :=
        real_inner_comm _ _
      have hsym2 : inner ℝ v (Ainv (x + (l : E))) = inner ℝ (Ainv v) (x + (l : E)) :=
        (hAinv_sym v (x + (l : E))).symm
      rw [hsym, hsym2]
      ring
    rw [hpoly]
    refine (((hasDerivAt_const t (inner ℝ (x + (l : E)) (Ainv (x + (l : E))))).add
      ((hasDerivAt_id t).const_mul (2 * inner ℝ (Ainv v) (x + (l : E))))).add
      ((hasDerivAt_pow 2 t).const_mul (inner ℝ v (Ainv v)))).congr_deriv ?_
    dsimp [α]
    simp only [inner_add_right, real_inner_smul_right, real_inner_comm (Ainv v) v]
    ring
  have hw_deriv : ∀ (l : L) (t : ℝ),
      HasDerivAt (fun s : ℝ => gaussWeight A (x + s • v + (l : E)))
        (-2 * Real.pi * α t l * gaussWeight A (x + t • v + (l : E))) t := by
    intro l t
    refine (((hquad_deriv l t).const_mul (-Real.pi)).exp).congr_deriv ?_
    change gaussWeight A (x + t • v + (l : E)) * (-Real.pi * (2 * α t l)) =
      -2 * Real.pi * α t l * gaussWeight A (x + t • v + (l : E))
    ring
  have hα_deriv : ∀ (l : L) (t : ℝ),
      HasDerivAt (fun s : ℝ => α s l) (inner ℝ v (Ainv v)) t := by
    intro l t
    have hpoly : (fun s : ℝ => α s l) =
        fun s : ℝ => inner ℝ (Ainv v) (x + (l : E)) + inner ℝ v (Ainv v) * s := by
      ext s
      dsimp [α]
      have h1 : x + s • v + (l : E) = (x + (l : E)) + s • v := by abel
      rw [h1, inner_add_right, real_inner_smul_right, real_inner_comm (Ainv v) v]
      ring
    rw [hpoly]
    refine ((hasDerivAt_const t (inner ℝ (Ainv v) (x + (l : E)))).add
      ((hasDerivAt_id t).const_mul (inner ℝ v (Ainv v)))).congr_deriv ?_
    ring
  have hw_deriv2 : ∀ (l : L) (t : ℝ),
      HasDerivAt (fun s : ℝ => -2 * Real.pi * α s l * gaussWeight A (x + s • v + (l : E)))
        ((-2 * Real.pi * inner ℝ v (Ainv v) + 4 * Real.pi ^ 2 * α t l ^ 2) *
          gaussWeight A (x + t • v + (l : E))) t := by
    intro l t
    refine (((hα_deriv l t).const_mul (-2 * Real.pi)).mul (hw_deriv l t)).congr_deriv ?_
    dsimp [α]
    ring
  have hbound_on_ball : ∀ R : ℝ, 0 < R →
      ∃ u₁ u₂ : L → ℝ, Summable u₁ ∧ Summable u₂ ∧
        (∀ l : L, ∀ s ∈ Set.Ioo (-R) R,
          ‖-2 * Real.pi * α s l * gaussWeight A (x + s • v + (l : E))‖ ≤ u₁ l) ∧
        (∀ l : L, ∀ s ∈ Set.Ioo (-R) R,
          ‖(-2 * Real.pi * inner ℝ v (Ainv v) + 4 * Real.pi ^ 2 * α s l ^ 2) *
            gaussWeight A (x + s • v + (l : E))‖ ≤ u₂ l) := by
    intro R _
    let Cexp : ℝ := Real.exp (c * R ^ 2 * ‖v‖ ^ 2)
    have hα_bd : ∀ (l : L) (s : ℝ), s ∈ Set.Ioo (-R) R →
        |α s l| ≤ ‖Ainv v‖ * ‖x + (l : E)‖ + ‖Ainv v‖ * (R * ‖v‖) := by
      intro l s hs
      have hsabs : |s| ≤ R := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
      dsimp [α]
      calc |inner ℝ (Ainv v) (x + s • v + (l : E))|
          ≤ ‖Ainv v‖ * ‖x + s • v + (l : E)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖Ainv v‖ * (‖x + (l : E)‖ + R * ‖v‖) := by
            gcongr
            have h1 : x + s • v + (l : E) = (x + (l : E)) + s • v := by abel
            rw [h1]
            have hsv : ‖s • v‖ ≤ R * ‖v‖ := by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)
            linarith [norm_add_le (x + (l : E)) (s • v)]
        _ = _ := by ring
    have hw_bd : ∀ (l : L) (s : ℝ), s ∈ Set.Ioo (-R) R →
        gaussWeight A (x + s • v + (l : E)) ≤
          Cexp * Real.exp (-(c / 2) * ‖x + (l : E)‖ ^ 2) := by
      intro l s hs
      have hsabs : |s| ≤ R := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
      have h1 : x + s • v + (l : E) = (x + (l : E)) + s • v := by abel
      have hsq := norm_shift_sq_ge (x + (l : E)) v hsabs
      calc gaussWeight A (x + s • v + (l : E))
          ≤ Real.exp (-c * ‖x + s • v + (l : E)‖ ^ 2) := hbd _
        _ ≤ Real.exp (-c * ((1 / 2 : ℝ) * ‖x + (l : E)‖ ^ 2 - R ^ 2 * ‖v‖ ^ 2)) := by
            rw [Real.exp_le_exp, h1]
            exact mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr hc.le)
        _ = Cexp * Real.exp (-(c / 2) * ‖x + (l : E)‖ ^ 2) := by
            dsimp [Cexp]; rw [← Real.exp_add]; congr 1; ring
    have hsum0 := summable_poly_mul_exp_neg_sq_lattice L (half_pos hc) x 0
    have hsum1 := summable_poly_mul_exp_neg_sq_lattice L (half_pos hc) x 1
    have hsum2 := summable_poly_mul_exp_neg_sq_lattice L (half_pos hc) x 2
    let A₁ : ℝ := 2 * Real.pi * ‖Ainv v‖ * Cexp
    let B₁ : ℝ := 2 * Real.pi * ‖Ainv v‖ * (R * ‖v‖) * Cexp
    let u₁ : L → ℝ := fun l =>
      A₁ * (‖x + (l : E)‖ ^ 1 * Real.exp (-(c / 2) * ‖x + (l : E)‖ ^ 2)) +
      B₁ * (‖x + (l : E)‖ ^ 0 * Real.exp (-(c / 2) * ‖x + (l : E)‖ ^ 2))
    let A₂ : ℝ :=
      (2 * Real.pi * |inner ℝ v (Ainv v)| + 8 * Real.pi ^ 2 * (‖Ainv v‖ * (R * ‖v‖)) ^ 2) * Cexp
    let B₂ : ℝ := 8 * Real.pi ^ 2 * ‖Ainv v‖ ^ 2 * Cexp
    let u₂ : L → ℝ := fun l =>
      B₂ * (‖x + (l : E)‖ ^ 2 * Real.exp (-(c / 2) * ‖x + (l : E)‖ ^ 2)) +
      A₂ * (‖x + (l : E)‖ ^ 0 * Real.exp (-(c / 2) * ‖x + (l : E)‖ ^ 2))
    refine ⟨u₁, u₂, (hsum1.mul_left A₁).add (hsum0.mul_left B₁),
      (hsum2.mul_left B₂).add (hsum0.mul_left A₂), fun l s hs => ?_, fun l s hs => ?_⟩
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gaussWeight_nonneg _ _),
        abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
      have hαs := hα_bd l s hs
      have hws := hw_bd l s hs
      calc 2 * Real.pi * |α s l| * gaussWeight A (x + s • v + (l : E))
          ≤ 2 * Real.pi * (‖Ainv v‖ * ‖x + (l : E)‖ + ‖Ainv v‖ * (R * ‖v‖)) *
              (Cexp * Real.exp (-(c / 2) * ‖x + (l : E)‖ ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hαs (by positivity)) hws
              (gaussWeight_nonneg _ _) (by positivity)
        _ = u₁ l := by dsimp [u₁, A₁, B₁]; rw [pow_one, pow_zero, one_mul]; ring
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussWeight_nonneg _ _)]
      have hαs := hα_bd l s hs
      have hws := hw_bd l s hs
      have hαsq : α s l ^ 2 ≤
          2 * (‖Ainv v‖ * ‖x + (l : E)‖) ^ 2 + 2 * (‖Ainv v‖ * (R * ‖v‖)) ^ 2 := by
        have : α s l ^ 2 = |α s l| ^ 2 := (sq_abs _).symm
        rw [this]
        have hsq : |α s l| ^ 2 ≤ (‖Ainv v‖ * ‖x + (l : E)‖ + ‖Ainv v‖ * (R * ‖v‖)) ^ 2 := by
          nlinarith [abs_nonneg (α s l), hαs]
        have h2ab : (‖Ainv v‖ * ‖x + (l : E)‖ - ‖Ainv v‖ * (R * ‖v‖)) ^ 2 ≥ 0 := sq_nonneg _
        linarith
      have hcoeff : |-2 * Real.pi * inner ℝ v (Ainv v) + 4 * Real.pi ^ 2 * α s l ^ 2| ≤
          2 * Real.pi * |inner ℝ v (Ainv v)| +
            8 * Real.pi ^ 2 * (‖Ainv v‖ * (R * ‖v‖)) ^ 2 +
            8 * Real.pi ^ 2 * ‖Ainv v‖ ^ 2 * ‖x + (l : E)‖ ^ 2 := by
        have htri := abs_add_le (-2 * Real.pi * inner ℝ v (Ainv v)) (4 * Real.pi ^ 2 * α s l ^ 2)
        have h1 : |-2 * Real.pi * inner ℝ v (Ainv v)| = 2 * Real.pi * |inner ℝ v (Ainv v)| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
        have h2 : |4 * Real.pi ^ 2 * α s l ^ 2| = 4 * Real.pi ^ 2 * α s l ^ 2 :=
          abs_of_nonneg (by positivity)
        rw [h1, h2] at htri
        nlinarith [sq_nonneg Real.pi]
      calc |-2 * Real.pi * inner ℝ v (Ainv v) + 4 * Real.pi ^ 2 * α s l ^ 2| *
              gaussWeight A (x + s • v + (l : E))
          ≤ (2 * Real.pi * |inner ℝ v (Ainv v)| +
                8 * Real.pi ^ 2 * (‖Ainv v‖ * (R * ‖v‖)) ^ 2 +
                8 * Real.pi ^ 2 * ‖Ainv v‖ ^ 2 * ‖x + (l : E)‖ ^ 2) *
              (Cexp * Real.exp (-(c / 2) * ‖x + (l : E)‖ ^ 2)) :=
            mul_le_mul hcoeff hws (gaussWeight_nonneg _ _) (by positivity)
        _ = u₂ l := by dsimp [u₂, A₂, B₂]; rw [pow_zero, one_mul]; ring
  have hsummable_α : ∀ t, Summable (fun l : L => α t l * gaussWeight A (x + t • v + (l : E))) := by
    intro t
    obtain ⟨u₁, _, hu₁, _, hbd₁, _⟩ := hbound_on_ball (|t| + 1) (by positivity)
    refine Summable.of_norm_bounded hu₁ fun l => ?_
    have ht_mem : t ∈ Set.Ioo (-(|t| + 1)) (|t| + 1) := by
      constructor <;> linarith [neg_abs_le t, le_abs_self t]
    have hle : ‖α t l * gaussWeight A (x + t • v + (l : E))‖ ≤
        ‖-2 * Real.pi * α t l * gaussWeight A (x + t • v + (l : E))‖ := by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_mul]
      have h2pi : |-2 * Real.pi| = 2 * Real.pi := by
        rw [abs_of_neg (by linarith [Real.pi_pos] : -2 * Real.pi < 0)]
        ring
      rw [h2pi]
      have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      calc |α t l| * |gaussWeight A (x + t • v + (l : E))|
          = 1 * (|α t l| * |gaussWeight A (x + t • v + (l : E))|) := (one_mul _).symm
        _ ≤ (2 * Real.pi) * (|α t l| * |gaussWeight A (x + t • v + (l : E))|) :=
            mul_le_mul_of_nonneg_right hpi (by positivity)
        _ = 2 * Real.pi * |α t l| * |gaussWeight A (x + t • v + (l : E))| := by ring
    exact hle.trans (hbd₁ l t ht_mem)
  have hsummable_α2 : ∀ t, Summable (fun l : L => α t l ^ 2 * gaussWeight A (x + t • v + (l : E))) := by
    intro t
    obtain ⟨_, u₂, _, hu₂, _, hbd₂⟩ := hbound_on_ball (|t| + 1) (by positivity)
    have ht_mem : t ∈ Set.Ioo (-(|t| + 1)) (|t| + 1) := by
      constructor <;> linarith [neg_abs_le t, le_abs_self t]
    have hsum_w : Summable (fun l : L => gaussWeight A (x + t • v + (l : E))) :=
      summable_gaussWeight_lattice L hA.1 hA.2 (x + t • v)
    have hle : ∀ l : L, α t l ^ 2 * gaussWeight A (x + t • v + (l : E)) ≤
        (1 / (4 * Real.pi ^ 2)) * (u₂ l + (2 * Real.pi * |inner ℝ v (Ainv v)|) *
          gaussWeight A (x + t • v + (l : E))) := by
      intro l
      have h := hbd₂ l t ht_mem
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussWeight_nonneg _ _)] at h
      have h1 : 4 * Real.pi ^ 2 * α t l ^ 2 ≤
          |-2 * Real.pi * inner ℝ v (Ainv v) + 4 * Real.pi ^ 2 * α t l ^ 2| +
            2 * Real.pi * |inner ℝ v (Ainv v)| := by
        have htri := abs_add_le (-2 * Real.pi * inner ℝ v (Ainv v) + 4 * Real.pi ^ 2 * α t l ^ 2)
          (2 * Real.pi * inner ℝ v (Ainv v))
        have heq : (-2 * Real.pi * inner ℝ v (Ainv v) + 4 * Real.pi ^ 2 * α t l ^ 2) +
            2 * Real.pi * inner ℝ v (Ainv v) = 4 * Real.pi ^ 2 * α t l ^ 2 := by ring
        rw [heq, abs_of_nonneg (by positivity)] at htri
        have h2pi : |2 * Real.pi * inner ℝ v (Ainv v)| = 2 * Real.pi * |inner ℝ v (Ainv v)| := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
        linarith [htri, h2pi]
      have h2 := mul_le_mul_of_nonneg_right h1 (gaussWeight_nonneg A (x + t • v + (l : E)))
      have hpi : 0 < 4 * Real.pi ^ 2 := by positivity
      rw [one_div, le_inv_mul_iff₀ hpi]
      linarith
    exact Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (gaussWeight_nonneg _ _))
      hle ((hu₂.add (hsum_w.mul_left _)).mul_left _)
  refine ⟨fun t => ?_, fun t => ?_, hsummable_α, hsummable_α2⟩
  · let R : ℝ := |t| + 1
    obtain ⟨u₁, _, hu₁, _, hbd₁, _⟩ := hbound_on_ball R (by positivity)
    have ht_mem : t ∈ Set.Ioo (-R) R := by constructor <;> linarith [neg_abs_le t, le_abs_self t]
    exact hasDerivAt_tsum_of_isPreconnected hu₁ isOpen_Ioo isPreconnected_Ioo
      (fun l s _ => hw_deriv l s) hbd₁ ht_mem
      (summable_gaussWeight_lattice L hA.1 hA.2 (x + t • v)) ht_mem
  · let R : ℝ := |t| + 1
    obtain ⟨_, u₂, _, hu₂, _, hbd₂⟩ := hbound_on_ball R (by positivity)
    have ht_mem : t ∈ Set.Ioo (-R) R := by constructor <;> linarith [neg_abs_le t, le_abs_self t]
    have h0 : Summable (fun l : L => -2 * Real.pi * α t l * gaussWeight A (x + t • v + (l : E))) :=
      (hsummable_α t).mul_left (-2 * Real.pi) |>.congr fun l => by ring
    exact hasDerivAt_tsum_of_isPreconnected hu₂ isOpen_Ioo isPreconnected_Ioo
      (fun l s _ => hw_deriv2 l s) hbd₂ ht_mem h0 ht_mem

/-- Second derivative of `t ↦ Real.log (gaussSumLattice A L (x + t • v))` at `t`. -/
private lemma log_gaussSumLattice_line_hasDeriv2 (L : Submodule ℤ E) [DiscreteTopology L]
    {A : E →ₗ[ℝ] E} (hA : IsSPD A) (x v : E) :
    let Ainv := Ring.inverse A
    let α : ℝ → L → ℝ := fun t l => inner ℝ (Ainv v) (x + t • v + (l : E))
    let φ : ℝ → ℝ := fun t => gaussSumLattice A L (x + t • v)
    let ψ : ℝ → ℝ := fun t =>
      -2 * Real.pi * (∑' l : L, α t l * gaussWeight A (x + t • v + (l : E))) / φ t
    let Var : ℝ → ℝ := fun t =>
      (∑' l : L, α t l ^ 2 * gaussWeight A (x + t • v + (l : E))) / φ t -
        ((∑' l : L, α t l * gaussWeight A (x + t • v + (l : E))) / φ t) ^ 2
    (∀ t, HasDerivAt (fun s => Real.log (φ s)) (ψ t) t) ∧
      (∀ t, HasDerivAt ψ (-2 * Real.pi * inner ℝ v (Ainv v) + 4 * Real.pi ^ 2 * Var t) t) := by
  intro Ainv α φ ψ Var
  obtain ⟨hφ, hφ', _, hα2⟩ := gaussSumLattice_line_hasDeriv2 L hA x v
  have hφ_pos : ∀ t, φ t ≠ 0 := fun t => (gaussSumLattice_pos L hA _).ne'
  have hφ'_eq : ∀ t,
      (∑' l : L, -2 * Real.pi * α t l * gaussWeight A (x + t • v + (l : E))) =
        -2 * Real.pi * (∑' l : L, α t l * gaussWeight A (x + t • v + (l : E))) := fun t => by
    rw [← tsum_mul_left]
    congr 1 with l
    ring
  have hφ''_eq : ∀ t,
      (∑' l : L, (-2 * Real.pi * inner ℝ v (Ainv v) + 4 * Real.pi ^ 2 * α t l ^ 2) *
          gaussWeight A (x + t • v + (l : E))) =
        (-2 * Real.pi * inner ℝ v (Ainv v)) * φ t +
          4 * Real.pi ^ 2 * (∑' l : L, α t l ^ 2 * gaussWeight A (x + t • v + (l : E))) := fun t => by
    have hsum_w : Summable (fun l : L => gaussWeight A (x + t • v + (l : E))) :=
      summable_gaussWeight_lattice L hA.1 hA.2 (x + t • v)
    have h1 := (hsum_w.mul_left (-2 * Real.pi * inner ℝ v (Ainv v))).tsum_add
      ((hα2 t).mul_left (4 * Real.pi ^ 2))
    rw [tsum_mul_left, tsum_mul_left] at h1
    change ∑' l : L, (-2 * Real.pi * inner ℝ v (Ainv v) + 4 * Real.pi ^ 2 * α t l ^ 2) *
        gaussWeight A (x + t • v + (l : E)) =
      (-2 * Real.pi * inner ℝ v (Ainv v)) * ∑' l : L, gaussWeight A (x + t • v + (l : E)) +
        4 * Real.pi ^ 2 * ∑' l : L, α t l ^ 2 * gaussWeight A (x + t • v + (l : E))
    rw [← h1]
    congr 1 with l
    ring
  constructor
  · intro t
    refine ((hφ t).log (hφ_pos t)).congr_deriv ?_
    dsimp [ψ]
    rw [hφ'_eq t]
  · intro t
    have hnum_d : HasDerivAt
        (fun s => -2 * Real.pi * (∑' l : L, α s l * gaussWeight A (x + s • v + (l : E))))
        ((-2 * Real.pi * inner ℝ v (Ainv v)) * φ t +
          4 * Real.pi ^ 2 * (∑' l : L, α t l ^ 2 * gaussWeight A (x + t • v + (l : E)))) t := by
      have heq : (fun s => -2 * Real.pi * (∑' l : L, α s l * gaussWeight A (x + s • v + (l : E)))) =
          fun s => ∑' l : L, -2 * Real.pi * α s l * gaussWeight A (x + s • v + (l : E)) := by
        ext s; exact (hφ'_eq s).symm
      rw [heq, ← hφ''_eq t]
      exact hφ' t
    refine (hnum_d.div (hφ t) (hφ_pos t)).congr_deriv ?_
    have hne : φ t ≠ 0 := hφ_pos t
    dsimp only [Var, φ] at hne ⊢
    rw [hφ'_eq t]
    field_simp [hne]
    ring

/-- If `g : ℝ → ℝ` has `g 0 ≤ g t` for all `t`, `HasDerivAt g (g' t) t` everywhere, and
`HasDerivAt g' d 0`, then `0 ≤ d`. -/
private lemma hasDeriv2_nonneg_of_global_min {g g' : ℝ → ℝ} {d : ℝ}
    (hmin : ∀ t : ℝ, g 0 ≤ g t)
    (hg : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hg' : HasDerivAt g' d 0) :
    0 ≤ d := by
  have hg'0 : g' 0 = 0 := IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall hmin) (hg 0)
  by_contra hd
  push Not at hd
  have htend : Filter.Tendsto (fun t : ℝ => (g' t - g' 0) / (t - 0)) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 d) := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp hg').mono_left
      (nhdsWithin_mono 0 (fun t ht => ne_of_gt (Set.mem_Ioi.mp ht)))
    refine hs.congr' (Filter.Eventually.of_forall fun t => ?_)
    simp [slope_def_field]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend (-d / 2) (by linarith)
  have hneg : ∀ t ∈ Set.Ioo 0 δ, g' t < 0 := by
    intro t ⟨ht0, htδ⟩
    have hdist : dist t 0 < δ := by simpa [Real.dist_eq, abs_of_pos ht0] using htδ
    have hlt := hδ ht0 hdist
    rw [Real.dist_eq, abs_lt] at hlt
    have hquo : (g' t - g' 0) / (t - 0) < 0 := by linarith
    rw [hg'0, sub_zero, sub_zero, div_lt_iff₀ ht0, zero_mul] at hquo
    exact hquo
  have hδ2 : 0 < δ / 2 := half_pos hδ_pos
  have hmvt : ∃ c ∈ Set.Ioo 0 (δ / 2), g' c = (g (δ / 2) - g 0) / (δ / 2 - 0) :=
    exists_hasDerivAt_eq_slope g g' hδ2
      (fun t _ => (hg t).continuousAt.continuousWithinAt)
      (fun t _ => hg t)
  obtain ⟨c, ⟨hc0, hcδ⟩, hslope⟩ := hmvt
  have hgc : g' c < 0 := hneg c ⟨hc0, by linarith⟩
  have hg_diff : 0 ≤ (g (δ / 2) - g 0) / (δ / 2 - 0) :=
    div_nonneg (sub_nonneg.mpr (hmin (δ / 2))) (by linarith)
  linarith

/-- **LRR Lemma 3.2 (1D variance monotonicity)**:
For any `x, v : E` and SPD `A`, `Var_{L, A}(⟨A⁻¹ v, Y⟩) ≤ Var_{x + L, A}(⟨A⁻¹ v, Y⟩)`. -/
theorem var_zero_le_var_shift (L : Submodule ℤ E) [DiscreteTopology L]
    {A : E →ₗ[ℝ] E} (hA : IsSPD A) (x v : E) :
    (∑' l : L, (inner ℝ (Ring.inverse A v) (l : E)) ^ 2 * gaussWeight A (l : E)) /
        gaussSumLattice A L 0 ≤
      (∑' l : L, (inner ℝ (Ring.inverse A v) (x + (l : E))) ^ 2 * gaussWeight A (x + (l : E))) /
          gaussSumLattice A L x -
        ((∑' l : L, inner ℝ (Ring.inverse A v) (x + (l : E)) * gaussWeight A (x + (l : E))) /
          gaussSumLattice A L x) ^ 2 := by
  let Ainv := Ring.inverse A
  obtain ⟨hφ, hφ'⟩ := log_gaussSumLattice_line_hasDeriv2 L hA x v
  obtain ⟨hψ, hψ'⟩ := log_gaussSumLattice_line_hasDeriv2 L hA 0 v
  let αx : ℝ → L → ℝ := fun t l => inner ℝ (Ainv v) (x + t • v + (l : E))
  let α0 : ℝ → L → ℝ := fun t l => inner ℝ (Ainv v) (0 + t • v + (l : E))
  let φ : ℝ → ℝ := fun t => gaussSumLattice A L (x + t • v)
  let ψ : ℝ → ℝ := fun t => gaussSumLattice A L (0 + t • v)
  let dφ : ℝ → ℝ := fun t => -2 * Real.pi * (∑' l : L, αx t l * gaussWeight A (x + t • v + (l : E))) / φ t
  let dψ : ℝ → ℝ := fun t => -2 * Real.pi * (∑' l : L, α0 t l * gaussWeight A (0 + t • v + (l : E))) / ψ t
  let g : ℝ → ℝ := fun t =>
    Real.log (φ t) + Real.log (φ (-t)) - 2 * Real.log (φ 0) - 2 * Real.log (ψ t) + 2 * Real.log (ψ 0)
  let g' : ℝ → ℝ := fun t => dφ t - dφ (-t) - 2 * dψ t
  have hmin : ∀ t : ℝ, g 0 ≤ g t := by
    intro t
    have hg0 : g 0 = 0 := by dsimp [g]; simp only [neg_zero]; ring
    rw [hg0]
    have hpara := rho_parallelogram_le L hA x (t • v)
    have h1 : 0 < gaussSumLattice A L x := gaussSumLattice_pos L hA x
    have h2 : 0 < gaussSumLattice A L (t • v) := gaussSumLattice_pos L hA (t • v)
    have h3 : 0 < gaussSumLattice A L 0 := gaussSumLattice_pos L hA 0
    have h4 : 0 < gaussSumLattice A L (x + t • v) := gaussSumLattice_pos L hA (x + t • v)
    have h5 : 0 < gaussSumLattice A L (x - t • v) := gaussSumLattice_pos L hA (x - t • v)
    have hlog := Real.log_le_log (by positivity) hpara
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    norm_num at hlog
    dsimp [g, φ, ψ]
    simp only [zero_smul, add_zero, zero_add, neg_smul, ← sub_eq_add_neg] at hlog ⊢
    linarith
  have hg : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have hd1 : HasDerivAt (fun s => Real.log (φ s)) (dφ t) t := hφ t
    have hd2 : HasDerivAt (fun s => Real.log (φ (-s))) (dφ (-t) * (-1)) t :=
      (hφ (-t)).comp t (hasDerivAt_neg t)
    have hd3 : HasDerivAt (fun s => 2 * Real.log (ψ s)) (2 * dψ t) t :=
      (hψ t).const_mul 2
    refine ((((hd1.add hd2).sub (hasDerivAt_const t (2 * Real.log (φ 0)))).sub hd3).add
      (hasDerivAt_const t (2 * Real.log (ψ 0)))).congr_deriv ?_
    dsimp [g']; ring
  let VarX : ℝ :=
    (∑' l : L, (inner ℝ (Ainv v) (x + (l : E))) ^ 2 * gaussWeight A (x + (l : E))) /
        gaussSumLattice A L x -
      ((∑' l : L, inner ℝ (Ainv v) (x + (l : E)) * gaussWeight A (x + (l : E))) /
        gaussSumLattice A L x) ^ 2
  let Var0 : ℝ :=
    (∑' l : L, (inner ℝ (Ainv v) (l : E)) ^ 2 * gaussWeight A (l : E)) /
        gaussSumLattice A L 0 -
      ((∑' l : L, inner ℝ (Ainv v) (l : E) * gaussWeight A (l : E)) /
        gaussSumLattice A L 0) ^ 2
  have hg' : HasDerivAt g'
      (2 * (-2 * Real.pi * inner ℝ v (Ainv v) + 4 * Real.pi ^ 2 * VarX) -
        2 * (-2 * Real.pi * inner ℝ v (Ainv v) + 4 * Real.pi ^ 2 * Var0)) 0 := by
    have hd1 : HasDerivAt dφ (-2 * Real.pi * inner ℝ v (Ainv v) + 4 * Real.pi ^ 2 * VarX) 0 := by
      simpa [VarX, αx, φ, dφ] using hφ' 0
    have hd1' : HasDerivAt dφ (-2 * Real.pi * inner ℝ v (Ainv v) + 4 * Real.pi ^ 2 * VarX) (-0) := by
      simpa using hd1
    have hd2 : HasDerivAt (fun t => dφ (-t))
        ((-2 * Real.pi * inner ℝ v (Ainv v) + 4 * Real.pi ^ 2 * VarX) * (-1)) 0 :=
      hd1'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have hd3 : HasDerivAt (fun t => 2 * dψ t)
        (2 * (-2 * Real.pi * inner ℝ v (Ainv v) + 4 * Real.pi ^ 2 * Var0)) 0 := by
      simpa [Var0, α0, ψ, dψ] using (hψ' 0).const_mul 2
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    ring
  have hd_nonneg := hasDeriv2_nonneg_of_global_min hmin hg hg'
  have hmean0 : (∑' l : L, inner ℝ (Ainv v) (l : E) * gaussWeight A (l : E)) = 0 := by
    let negEquiv : L ≃ L := Equiv.neg L
    have hneg : (∑' l : L, inner ℝ (Ainv v) (l : E) * gaussWeight A (l : E)) =
        -(∑' l : L, inner ℝ (Ainv v) (l : E) * gaussWeight A (l : E)) := by
      conv_lhs => rw [← negEquiv.tsum_eq]
      rw [← tsum_neg]
      congr 1 with l
      change inner ℝ (Ainv v) ((-l : L) : E) * gaussWeight A ((-l : L) : E) =
        -(inner ℝ (Ainv v) (l : E) * gaussWeight A (l : E))
      rw [Submodule.coe_neg, inner_neg_right]
      simp only [gaussWeight, map_neg, inner_neg_neg, neg_mul]
    linarith
  have hVar0 : Var0 = (∑' l : L, (inner ℝ (Ainv v) (l : E)) ^ 2 * gaussWeight A (l : E)) /
      gaussSumLattice A L 0 := by
    simp [Var0, hmean0]
  rw [← hVar0]
  have hpi : 0 < 8 * Real.pi ^ 2 := by positivity
  have hdiff_nn : 0 ≤ 8 * Real.pi ^ 2 * (VarX - Var0) := by linarith
  nlinarith

/-- **LRR Lemma 3.3 + line convexity**:
If `Var_{L, A}(⟨A⁻¹ v, Y⟩) ≥ (α₀ / (4 * π^2)) * ‖v‖^2` for all `v : E`,
then `x ↦ -Real.log (c * gaussWeight A x / gaussSumLattice A L x) - (α₀ / 2) * ‖x‖^2`
is convex on `Set.univ`. -/
theorem convexOn_neg_log_density (L : Submodule ℤ E) [DiscreteTopology L]
    {A : E →ₗ[ℝ] E} (hA : IsSPD A) {c α₀ : ℝ} (hc : 0 < c)
    (hvar : ∀ v : E, (α₀ / (4 * Real.pi ^ 2)) * ‖v‖ ^ 2 ≤
      (∑' l : L, (inner ℝ (Ring.inverse A v) (l : E)) ^ 2 * gaussWeight A (l : E)) /
        gaussSumLattice A L 0) :
    ConvexOn ℝ Set.univ
      (fun x : E => -Real.log (c * gaussWeight A x / gaussSumLattice A L x) - (α₀ / 2) * ‖x‖ ^ 2) := by
  let F : E → ℝ := fun x =>
    -Real.log (c * gaussWeight A x / gaussSumLattice A L x) - (α₀ / 2) * ‖x‖ ^ 2
  have hline : ∀ x v : E, ConvexOn ℝ Set.univ (fun t : ℝ => F (x + t • v)) := by
    intro x v
    let Ainv := Ring.inverse A
    obtain ⟨hφ, hφ'⟩ := log_gaussSumLattice_line_hasDeriv2 L hA x v
    let αx : ℝ → L → ℝ := fun t l => inner ℝ (Ainv v) (x + t • v + (l : E))
    let φ : ℝ → ℝ := fun t => gaussSumLattice A L (x + t • v)
    let dlogφ : ℝ → ℝ := fun t =>
      -2 * Real.pi * (∑' l : L, αx t l * gaussWeight A (x + t • v + (l : E))) / φ t
    let Var : ℝ → ℝ := fun t =>
      (∑' l : L, αx t l ^ 2 * gaussWeight A (x + t • v + (l : E))) / φ t -
        ((∑' l : L, αx t l * gaussWeight A (x + t • v + (l : E))) / φ t) ^ 2
    have hF_eq : (fun t : ℝ => F (x + t • v)) = fun t : ℝ =>
        -Real.log c + Real.pi * inner ℝ (x + t • v) (Ainv (x + t • v)) +
          Real.log (φ t) - (α₀ / 2) * ‖x + t • v‖ ^ 2 := by
      ext t
      have hpos1 : 0 < c * gaussWeight A (x + t • v) := mul_pos hc (gaussWeight_pos _ _)
      have hpos2 : 0 < φ t := gaussSumLattice_pos L hA _
      dsimp [F, φ]
      rw [Real.log_div hpos1.ne' hpos2.ne', Real.log_mul hc.ne' (gaussWeight_pos _ _).ne']
      unfold gaussWeight
      rw [Real.log_exp]
      dsimp [Ainv]
      ring
    have hquadA_d : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ => inner ℝ (x + s • v) (Ainv (x + s • v)))
          (2 * inner ℝ (Ainv v) (x + t • v)) t := by
      intro t
      have hpoly : (fun s : ℝ => inner ℝ (x + s • v) (Ainv (x + s • v))) =
          fun s : ℝ => inner ℝ x (Ainv x) + (2 * inner ℝ (Ainv v) x) * s +
            inner ℝ v (Ainv v) * s ^ 2 := by
        ext s
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right]
        have h1 : inner ℝ x (Ainv v) = inner ℝ (Ainv v) x := real_inner_comm _ _
        have h2 : inner ℝ v (Ainv x) = inner ℝ (Ainv v) x := (hA.inv_isSPD.1 v x).symm
        rw [h1, h2]
        ring
      rw [hpoly]
      refine (((hasDerivAt_const t (inner ℝ x (Ainv x))).add
        ((hasDerivAt_id t).const_mul (2 * inner ℝ (Ainv v) x))).add
        ((hasDerivAt_pow 2 t).const_mul (inner ℝ v (Ainv v)))).congr_deriv ?_
      rw [inner_add_right, real_inner_smul_right, real_inner_comm (Ainv v) v]
      ring
    have hnorm_d : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ => ‖x + s • v‖ ^ 2) (2 * inner ℝ v (x + t • v)) t := by
      intro t
      have hpoly : (fun s : ℝ => ‖x + s • v‖ ^ 2) =
          fun s : ℝ => ‖x‖ ^ 2 + (2 * inner ℝ v x) * s + ‖v‖ ^ 2 * s ^ 2 := by
        ext s
        simp_rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_comm x v]
        ring
      rw [hpoly]
      refine (((hasDerivAt_const t (‖x‖ ^ 2)).add
        ((hasDerivAt_id t).const_mul (2 * inner ℝ v x))).add
        ((hasDerivAt_pow 2 t).const_mul (‖v‖ ^ 2))).congr_deriv ?_
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    let F' : ℝ → ℝ := fun t =>
      2 * Real.pi * inner ℝ (Ainv v) (x + t • v) + dlogφ t - α₀ * inner ℝ v (x + t • v)
    let F'' : ℝ → ℝ := fun t => 4 * Real.pi ^ 2 * Var t - α₀ * ‖v‖ ^ 2
    have hF_d : ∀ t : ℝ, HasDerivAt (fun s => F (x + s • v)) (F' t) t := by
      intro t
      rw [hF_eq]
      refine ((((hasDerivAt_const t (-Real.log c)).add ((hquadA_d t).const_mul Real.pi)).add
        (hφ t)).sub ((hnorm_d t).const_mul (α₀ / 2))).congr_deriv ?_
      dsimp [F', dlogφ, αx, φ]
      ring
    have hF'_d : ∀ t : ℝ, HasDerivAt F' (F'' t) t := by
      intro t
      have hlin1 : HasDerivAt (fun s : ℝ => 2 * Real.pi * inner ℝ (Ainv v) (x + s • v))
          (2 * Real.pi * inner ℝ v (Ainv v)) t := by
        have hpoly : (fun s : ℝ => 2 * Real.pi * inner ℝ (Ainv v) (x + s • v)) =
            fun s : ℝ => 2 * Real.pi * inner ℝ (Ainv v) x +
              (2 * Real.pi * inner ℝ v (Ainv v)) * s := by
          ext s
          rw [inner_add_right, real_inner_smul_right, real_inner_comm (Ainv v) v]
          ring
        rw [hpoly]
        refine ((hasDerivAt_const t (2 * Real.pi * inner ℝ (Ainv v) x)).add
          ((hasDerivAt_id t).const_mul (2 * Real.pi * inner ℝ v (Ainv v)))).congr_deriv ?_
        ring
      have hlin2 : HasDerivAt (fun s : ℝ => α₀ * inner ℝ v (x + s • v)) (α₀ * ‖v‖ ^ 2) t := by
        have hpoly : (fun s : ℝ => α₀ * inner ℝ v (x + s • v)) =
            fun s : ℝ => α₀ * inner ℝ v x + (α₀ * ‖v‖ ^ 2) * s := by
          ext s
          rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
          ring
        rw [hpoly]
        refine ((hasDerivAt_const t (α₀ * inner ℝ v x)).add
          ((hasDerivAt_id t).const_mul (α₀ * ‖v‖ ^ 2))).congr_deriv ?_
        ring
      refine ((hlin1.add (hφ' t)).sub hlin2).congr_deriv ?_
      dsimp [F'', Var, αx, φ]
      ring
    have hF''_nonneg : ∀ t : ℝ, 0 ≤ F'' t := by
      intro t
      have h1 := var_zero_le_var_shift L hA (x + t • v) v
      have h2 := hvar v
      have hle : α₀ / (4 * Real.pi ^ 2) * ‖v‖ ^ 2 ≤ Var t := by
        refine h2.trans ?_
        simpa [Var, αx, φ, add_assoc] using h1
      dsimp [F'']
      have hpi : 0 < 4 * Real.pi ^ 2 := by positivity
      calc 0 = 4 * Real.pi ^ 2 * (α₀ / (4 * Real.pi ^ 2) * ‖v‖ ^ 2) - α₀ * ‖v‖ ^ 2 := by
            field_simp [hpi.ne']; ring
        _ ≤ 4 * Real.pi ^ 2 * Var t - α₀ * ‖v‖ ^ 2 := by gcongr
    have hderiv_eq : deriv (fun s => F (x + s • v)) = F' := by
      ext t; exact (hF_d t).deriv
    refine convexOn_univ_of_deriv2_nonneg (fun t => (hF_d t).differentiableAt) ?_ ?_
    · rw [hderiv_eq]
      exact fun t => (hF'_d t).differentiableAt
    · intro t
      change 0 ≤ deriv (deriv (fun s => F (x + s • v))) t
      rw [hderiv_eq, (hF'_d t).deriv]
      exact hF''_nonneg t
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hpt := (hline x (y - x)).2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) ha hb hab
  have ha1 : a = 1 - b := by linarith
  have harg1 : a • (0 : ℝ) + b • (1 : ℝ) = b := by simp
  have harg2 : x + b • (y - x) = a • x + b • y := by
    rw [ha1, sub_smul, one_smul, smul_sub]
    abel
  have harg0 : x + (0 : ℝ) • (y - x) = x := by simp
  have harg3 : x + (1 : ℝ) • (y - x) = y := by simp
  dsimp only at hpt
  rw [harg1, harg2, harg0, harg3] at hpt
  exact hpt

end DirectionalLogConcave

/-! ## Section 4: Optimal SPSD Operator & Rational Range Subspace (LRR Lemma 3.4) -/

section OptimalSPSD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Extended Gaussian weight `ρ_A(x)` for arbitrary (possibly singular) `A : E →ₗ[ℝ] E`,
defined as `inf_z exp(-π (2 ⟨x, z⟩ - ⟨z, A z⟩))`. -/
noncomputable def extGaussWeight (A : E →ₗ[ℝ] E) (x : E) : ℝ :=
  ⨅ z : E, Real.exp (-Real.pi * (2 * inner ℝ x z - inner ℝ z (A z)))

omit [FiniteDimensional ℝ E] in
private lemma extGaussWeight_bddBelow (A : E →ₗ[ℝ] E) (x : E) :
    BddBelow (Set.range fun z : E => Real.exp (-Real.pi * (2 * inner ℝ x z - inner ℝ z (A z)))) :=
  ⟨0, fun _ ⟨_, hz⟩ => hz ▸ (Real.exp_pos _).le⟩

omit [FiniteDimensional ℝ E] in
lemma extGaussWeight_nonneg (A : E →ₗ[ℝ] E) (x : E) : 0 ≤ extGaussWeight A x :=
  le_ciInf fun _ => (Real.exp_pos _).le

omit [FiniteDimensional ℝ E] in
lemma extGaussWeight_le_one (A : E →ₗ[ℝ] E) (x : E) : extGaussWeight A x ≤ 1 := by
  have h := ciInf_le (extGaussWeight_bddBelow A x) 0
  unfold extGaussWeight
  simpa using h

omit [FiniteDimensional ℝ E] in
lemma extGaussWeight_zero {A : E →ₗ[ℝ] E} (hA : IsSPSD A) : extGaussWeight A 0 = 1 := by
  apply le_antisymm (extGaussWeight_le_one A 0)
  refine le_ciInf fun z => ?_
  rw [inner_zero_left, mul_zero, zero_sub, neg_mul_neg, Real.one_le_exp_iff]
  exact mul_nonneg Real.pi_pos.le (hA.2 z)

omit [FiniteDimensional ℝ E] in
lemma extGaussWeight_le_of_le {A : E →ₗ[ℝ] E} {u : ℝ} (hu : 0 < u)
    (hAu : ∀ z : E, inner ℝ z (A z) ≤ u * ‖z‖ ^ 2) (x : E) :
    extGaussWeight A x ≤ Real.exp (-Real.pi * ‖x‖ ^ 2 / u) := by
  have h := ciInf_le (extGaussWeight_bddBelow A x) (u⁻¹ • x)
  refine h.trans ?_
  rw [Real.exp_le_exp]
  have h1 : inner ℝ x (u⁻¹ • x) = u⁻¹ * ‖x‖ ^ 2 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h2 : inner ℝ (u⁻¹ • x) (A (u⁻¹ • x)) ≤ u⁻¹ * ‖x‖ ^ 2 := by
    calc inner ℝ (u⁻¹ • x) (A (u⁻¹ • x))
        ≤ u * ‖u⁻¹ • x‖ ^ 2 := hAu (u⁻¹ • x)
      _ = u * (|u⁻¹| * ‖x‖) ^ 2 := by rw [norm_smul, Real.norm_eq_abs]
      _ = u * (u⁻¹ ^ 2 * ‖x‖ ^ 2) := by rw [mul_pow, sq_abs]
      _ = u⁻¹ * ‖x‖ ^ 2 := by field_simp [hu.ne']
  have h3 : u⁻¹ * ‖x‖ ^ 2 ≤ 2 * inner ℝ x (u⁻¹ • x) - inner ℝ (u⁻¹ • x) (A (u⁻¹ • x)) := by
    linarith
  have h4 : -Real.pi * (2 * inner ℝ x (u⁻¹ • x) - inner ℝ (u⁻¹ • x) (A (u⁻¹ • x))) ≤
      -Real.pi * (u⁻¹ * ‖x‖ ^ 2) :=
    mul_le_mul_of_nonpos_left h3 (neg_nonpos.mpr Real.pi_pos.le)
  have h5 : -Real.pi * (u⁻¹ * ‖x‖ ^ 2) = -Real.pi * ‖x‖ ^ 2 / u := by
    field_simp [hu.ne']
  linarith

lemma extGaussWeight_eq_of_mem_range {A : E →ₗ[ℝ] E} (hA : IsSPSD A)
    {x : E} (hx : x ∈ LinearMap.range A) :
    extGaussWeight A x = gaussWeight (restrictToRange hA) ⟨x, hx⟩ := by
  let U := LinearMap.range A
  let A_U := restrictToRange hA
  have hA_U : IsSPD A_U := restrictToRange_isSPD hA
  let wU : U := Ring.inverse A_U ⟨x, hx⟩
  let w : E := wU.1
  have hAw : A w = x := by
    have h1 := hA_U.apply_inv_self ⟨x, hx⟩
    exact congrArg Subtype.val h1
  have hquad_eq : inner ℝ (⟨x, hx⟩ : U) (Ring.inverse A_U ⟨x, hx⟩) = inner ℝ w (A w) := by
    change inner ℝ x w = inner ℝ w (A w)
    rw [← hAw, real_inner_comm]
  apply le_antisymm
  · refine (ciInf_le (extGaussWeight_bddBelow A x) w).trans ?_
    unfold gaussWeight
    rw [hquad_eq, Real.exp_le_exp]
    have h2 : 2 * inner ℝ x w - inner ℝ w (A w) = inner ℝ w (A w) := by
      rw [← hAw, real_inner_comm]; ring
    rw [h2]
  · refine le_ciInf fun z => ?_
    unfold gaussWeight
    rw [hquad_eq, Real.exp_le_exp]
    have hdiff : 2 * inner ℝ x z - inner ℝ z (A z) =
        inner ℝ w (A w) - inner ℝ (z - w) (A (z - w)) := by
      have hzw : inner ℝ z (A w) = inner ℝ w (A z) := by rw [real_inner_comm, hA.1 w z]
      rw [← hAw, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hA.1 w z, hzw]
      ring
    rw [hdiff]
    have hnn : 0 ≤ inner ℝ (z - w) (A (z - w)) := hA.2 (z - w)
    nlinarith [Real.pi_pos]

lemma extGaussWeight_eq_zero_of_not_mem_range {A : E →ₗ[ℝ] E} (hA : IsSPSD A)
    {x : E} (hx : x ∉ LinearMap.range A) :
    extGaussWeight A x = 0 := by
  let U := LinearMap.range A
  let xp : E := x - U.starProjection x
  have hxp_orth : xp ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [real_inner_comm]
    exact U.starProjection_inner_eq_zero x u hu
  have hxp_ker : A xp = 0 := by
    change xp ∈ LinearMap.ker A
    rwa [hA.ker_eq_orthogonal_range]
  have hxp_ne : xp ≠ 0 := by
    intro h0
    have hmem : x ∈ U := by
      have hx_eq : x = U.starProjection x := sub_eq_zero.mp h0
      rw [hx_eq]
      exact U.starProjection_apply_mem x
    exact hx hmem
  have hxp_norm_pos : 0 < ‖xp‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxp_ne)
  have hinner_xp : inner ℝ x xp = ‖xp‖ ^ 2 := by
    have hx_decomp : x = U.starProjection x + xp := by simp [xp]
    have h0 : inner ℝ (U.starProjection x) xp = 0 :=
      (Submodule.mem_orthogonal U xp).mp hxp_orth (U.starProjection x) (U.starProjection_apply_mem x)
    nth_rw 1 [hx_decomp]
    rw [inner_add_left, h0, zero_add, real_inner_self_eq_norm_sq]
  apply le_antisymm _ (extGaussWeight_nonneg A x)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨t, _, ht_exp⟩ : ∃ t : ℝ, 0 < t ∧ Real.exp (-2 * Real.pi * t * ‖xp‖ ^ 2) ≤ ε := by
    let c := 2 * Real.pi * ‖xp‖ ^ 2
    have hc : 0 < c := by positivity
    refine ⟨max 1 (-Real.log ε / c), by positivity, ?_⟩
    rw [show -2 * Real.pi * max 1 (-Real.log ε / c) * ‖xp‖ ^ 2 = -(c * max 1 (-Real.log ε / c)) by
      dsimp [c]; ring]
    calc Real.exp (-(c * max 1 (-Real.log ε / c)))
        ≤ Real.exp (-(c * (-Real.log ε / c))) := by
          rw [Real.exp_le_exp]
          exact neg_le_neg (mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le)
      _ = ε := by
          rw [mul_div_cancel₀ _ hc.ne', neg_neg, Real.exp_log hε]
  refine (ciInf_le (extGaussWeight_bddBelow A x) (t • xp)).trans ?_
  have hval : 2 * inner ℝ x (t • xp) - inner ℝ (t • xp) (A (t • xp)) = 2 * t * ‖xp‖ ^ 2 := by
    rw [real_inner_smul_right, hinner_xp, map_smul, hxp_ker, smul_zero, inner_zero_right, sub_zero]
    ring
  rw [hval]
  calc Real.exp (-Real.pi * (2 * t * ‖xp‖ ^ 2))
      = Real.exp (-2 * Real.pi * t * ‖xp‖ ^ 2) := by congr 1; ring
    _ ≤ ε := ht_exp

omit [FiniteDimensional ℝ E] in
lemma extGaussWeight_upperSemicontinuous (x : E) :
    UpperSemicontinuous (fun A : E →L[ℝ] E => extGaussWeight A.toLinearMap x) := by
  refine upperSemicontinuous_ciInf (fun A => extGaussWeight_bddBelow A.toLinearMap x) fun z => ?_
  have hcont : Continuous (fun A : E →L[ℝ] E =>
      Real.exp (-Real.pi * (2 * inner ℝ x z - inner ℝ z (A z)))) := by
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub ?_))
    exact continuous_const.inner (ContinuousLinearMap.apply ℝ E z).continuous
  exact hcont.upperSemicontinuous

/-- Extended lattice Gaussian sum `ρ_A(L) = ∑' l : L, ρ_A(l)` for possibly singular `A`. -/
noncomputable def extGaussSum (A : E →ₗ[ℝ] E) (L : Submodule ℤ E) : ℝ :=
  ∑' l : L, extGaussWeight A (l : E)

lemma summable_extGaussWeight_of_le (L : Submodule ℤ E) [DiscreteTopology L]
    {A : E →ₗ[ℝ] E} {u : ℝ} (hu : 0 < u) (hAu : ∀ z : E, inner ℝ z (A z) ≤ u * ‖z‖ ^ 2) :
    Summable (fun l : L => extGaussWeight A (l : E)) := by
  have hdom : Summable (fun l : L => Real.exp (-Real.pi * ‖(l : E)‖ ^ 2 / u)) := by
    have h0 := summable_poly_mul_exp_neg_sq_lattice L (div_pos Real.pi_pos hu) 0 0
    refine h0.congr fun l => ?_
    simp only [zero_add, pow_zero, one_mul]
    congr 1; ring
  exact Summable.of_nonneg_of_le (fun l => extGaussWeight_nonneg A (l : E))
    (fun l => extGaussWeight_le_of_le hu hAu (l : E)) hdom

lemma extGaussSum_ge_one (L : Submodule ℤ E) [DiscreteTopology L]
    {A : E →ₗ[ℝ] E} (hA : IsSPSD A) {u : ℝ} (hu : 0 < u)
    (hAu : ∀ z : E, inner ℝ z (A z) ≤ u * ‖z‖ ^ 2) :
    1 ≤ extGaussSum A L := by
  have hsum := summable_extGaussWeight_of_le L hu hAu
  have h0 : extGaussWeight A ((0 : L) : E) ≤ extGaussSum A L :=
    hsum.le_tsum 0 fun l _ => extGaussWeight_nonneg A (l : E)
  simpa [extGaussWeight_zero hA] using h0

/-- On `L`, `extGaussSum A L` equals the SPD Gaussian sum of `restrictToRange hA`
over the pulled-back sublattice `L.comap ((LinearMap.range A).subtype.restrictScalars ℤ)`. -/
lemma extGaussSum_eq_gaussSumLattice_range (L : Submodule ℤ E) [DiscreteTopology L]
    {A : E →ₗ[ℝ] E} (hA : IsSPSD A) :
    let U := LinearMap.range A
    let L_U : Submodule ℤ U := L.comap (U.subtype.restrictScalars ℤ)
    extGaussSum A L = gaussSumLattice (restrictToRange hA) L_U 0 := by
  intro U L_U
  let i : L_U → L := fun y => ⟨(y.1 : E), y.2⟩
  have hi_inj : Function.Injective i := fun y₁ y₂ h => by
    ext1; exact Subtype.ext (congrArg (fun l : L => (l : E)) h)
  have hi_range : Set.range i = {l : L | (l : E) ∈ U} := by
    ext l
    simp only [Set.mem_range, Set.mem_ofPred_eq, i]
    constructor
    · rintro ⟨⟨⟨v, hvU⟩, hvL⟩, rfl⟩; exact hvU
    · intro hlU; exact ⟨⟨⟨(l : E), hlU⟩, l.2⟩, rfl⟩
  have hzero : Function.support (fun l : L => extGaussWeight A (l : E)) ⊆ Set.range i := by
    intro l hl
    rw [Function.mem_support] at hl
    rw [hi_range, Set.mem_ofPred_eq]
    by_contra hni
    exact hl (extGaussWeight_eq_zero_of_not_mem_range hA hni)
  have htsum_range := Function.Injective.tsum_eq hi_inj hzero
  rw [extGaussSum, ← htsum_range]
  unfold gaussSumLattice
  congr 1 with y
  have hy_mem : (y.1 : E) ∈ U := y.1.2
  have h_eq := extGaussWeight_eq_of_mem_range hA hy_mem
  have hy_sub : (⟨(y.1 : E), hy_mem⟩ : U) = y.1 := Subtype.ext rfl
  rw [h_eq, hy_sub, zero_add]

private lemma summable_tsum_split_finset {α : Type*} [DecidableEq α] (g : α → ℝ) (hg : Summable g)
    (F : Finset α) :
    ∑' a : α, g a = (∑ a ∈ F, g a) + ∑' a : α, (if a ∈ F then 0 else g a) := by
  let g₁ : α → ℝ := fun a => if a ∈ F then g a else 0
  let g₂ : α → ℝ := fun a => if a ∈ F then 0 else g a
  have hg₁ : Summable g₁ := summable_of_ne_finset_zero (s := F) fun a ha => by simp [g₁, ha]
  have hg₂ : Summable g₂ := by
    have : g₂ = fun a => g a - g₁ a := by
      ext a; by_cases ha : a ∈ F <;> simp [g₁, g₂, ha]
    rw [this]; exact hg.sub hg₁
  have hsum_eq : (∑' a, g a) = (∑' a, g₁ a) + ∑' a, g₂ a := by
    rw [← hg₁.tsum_add hg₂]
    congr 1 with a
    by_cases ha : a ∈ F <;> simp [g₁, g₂, ha]
  rw [hsum_eq]
  have hf : (∑' a, g₁ a) = ∑ a ∈ F, g a := by
    rw [tsum_eq_sum (s := F) (fun a ha => by simp [g₁, ha])]
    exact Finset.sum_congr rfl fun a ha => by simp [g₁, ha]
  rw [hf]

lemma extGaussSum_upperSemicontinuousOn (L : Submodule ℤ E) [DiscreteTopology L]
    {u : ℝ} (hu : 0 < u) :
    UpperSemicontinuousOn
      (fun A : E →L[ℝ] E => extGaussSum A.toLinearMap L)
      {A : E →L[ℝ] E | IsSPSD A.toLinearMap ∧ LinearMap.trace ℝ E A.toLinearMap ≤ u} := by
  classical
  let S : Set (E →L[ℝ] E) :=
    {A : E →L[ℝ] E | IsSPSD A.toLinearMap ∧ LinearMap.trace ℝ E A.toLinearMap ≤ u}
  let dom : L → ℝ := fun l => Real.exp (-Real.pi * ‖(l : E)‖ ^ 2 / u)
  have hdom : Summable dom := by
    have h0 := summable_poly_mul_exp_neg_sq_lattice L (div_pos Real.pi_pos hu) 0 0
    refine h0.congr fun l => ?_
    simp only [zero_add, pow_zero, one_mul, dom]
    congr 1; ring
  let approx : Finset L → (E →L[ℝ] E) → ℝ := fun F A =>
    (∑ l ∈ F, extGaussWeight A.toLinearMap (l : E)) +
      ∑' l : L, (if l ∈ F then 0 else dom l)
  have happrox_usc : ∀ F : Finset L, UpperSemicontinuous (approx F) := by
    intro F
    refine UpperSemicontinuous.add ?_ upperSemicontinuous_const
    induction F using Finset.induction with
    | empty => simpa using upperSemicontinuous_const
    | @insert a F ha ih =>
      have heq : (fun A : E →L[ℝ] E => ∑ l ∈ insert a F, extGaussWeight A.toLinearMap (l : E)) =
          fun A => extGaussWeight A.toLinearMap (a : E) +
            ∑ l ∈ F, extGaussWeight A.toLinearMap (l : E) := by
        ext A; rw [Finset.sum_insert ha]
      rw [heq]
      exact (extGaussWeight_upperSemicontinuous (a : E)).add ih
  have hbdd : ∀ A : E →L[ℝ] E, BddBelow (Set.range fun F : Finset L => approx F A) := by
    intro A
    refine ⟨0, ?_⟩
    rintro _ ⟨F, rfl⟩
    refine add_nonneg (Finset.sum_nonneg fun l _ => extGaussWeight_nonneg _ _) ?_
    exact tsum_nonneg fun l => by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]
  have hinf_usc : UpperSemicontinuous (fun A : E →L[ℝ] E => ⨅ F : Finset L, approx F A) :=
    upperSemicontinuous_ciInf hbdd happrox_usc
  have h_eq : Set.EqOn (fun A : E →L[ℝ] E => extGaussSum A.toLinearMap L)
      (fun A : E →L[ℝ] E => ⨅ F : Finset L, approx F A) S := by
    intro A hA
    have hAu : ∀ z : E, inner ℝ z (A z) ≤ u * ‖z‖ ^ 2 :=
      (IsSPSD.trace_bound hA.1 hu hA.2).1
    have hsumA := summable_extGaussWeight_of_le L hu hAu
    apply le_antisymm
    · refine le_ciInf fun F => ?_
      dsimp only [extGaussSum, approx]
      rw [summable_tsum_split_finset (fun l : L => extGaussWeight A.toLinearMap (l : E)) hsumA F]
      have hs1 : Summable (fun l : L => if l ∈ F then (0 : ℝ) else extGaussWeight A.toLinearMap (l : E)) := by
        have : (fun l : L => if l ∈ F then (0 : ℝ) else extGaussWeight A.toLinearMap (l : E)) =
            fun l : L => extGaussWeight A.toLinearMap (l : E) -
              (if l ∈ F then extGaussWeight A.toLinearMap (l : E) else 0) := by
          ext l; by_cases hl : l ∈ F <;> simp [hl]
        rw [this]
        have hf : Summable (fun l : L => if l ∈ F then extGaussWeight A.toLinearMap (l : E) else 0) :=
          summable_of_ne_finset_zero (s := F) fun l hl => by simp [hl]
        exact hsumA.sub hf
      have hs2 : Summable (fun l : L => if l ∈ F then (0 : ℝ) else dom l) := by
        have : (fun l : L => if l ∈ F then (0 : ℝ) else dom l) =
            fun l : L => dom l - (if l ∈ F then dom l else 0) := by
          ext l; by_cases hl : l ∈ F <;> simp [hl]
        rw [this]
        have hf : Summable (fun l : L => if l ∈ F then dom l else 0) :=
          summable_of_ne_finset_zero (s := F) fun l hl => by simp [hl]
        exact hdom.sub hf
      refine add_le_add le_rfl (Summable.tsum_le_tsum (fun l => ?_) hs1 hs2)
      split_ifs
      · exact le_rfl
      · exact extGaussWeight_le_of_le hu hAu (l : E)
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hhas : Filter.Tendsto (fun s : Finset L => ∑ b ∈ s, dom b)
          Filter.atTop (𝓝 (∑' b : L, dom b)) := hdom.hasSum
      rw [Metric.tendsto_atTop] at hhas
      obtain ⟨F, hF⟩ := hhas ε hε
      have htail : ∑' l : L, (if l ∈ F then (0 : ℝ) else dom l) ≤ ε := by
        have hF_le : (∑' l : L, dom l) - ∑ l ∈ F, dom l ≤ ε := by
          have := hF F le_rfl
          rw [Real.dist_eq, abs_sub_comm] at this
          exact (le_abs_self _).trans this.le
        have hsplit := summable_tsum_split_finset dom hdom F
        linarith
      have hle_approx : approx F A ≤ extGaussSum A.toLinearMap L + ε := by
        have hsum_F : ∑ l ∈ F, extGaussWeight A.toLinearMap (l : E) ≤ extGaussSum A.toLinearMap L :=
          hsumA.sum_le_tsum F fun l _ => extGaussWeight_nonneg _ _
        dsimp [approx]
        linarith
      exact (ciInf_le (hbdd A) F).trans hle_approx
  intro A hA y hy
  rw [h_eq hA] at hy
  filter_upwards [nhdsWithin_le_nhds (hinf_usc A _ hy), eventually_mem_nhdsWithin] with B hB hBS
  change extGaussSum B.toLinearMap L < y
  have hBeq := h_eq hBS
  dsimp only at hBeq
  rw [hBeq]
  exact hB

/-- Optimization potential `Φ_L(A) = log(ρ_A(L)) / tr(A)`. -/
noncomputable def phiPotential (L : Submodule ℤ E) (A : E →L[ℝ] E) : ℝ :=
  Real.log (extGaussSum A.toLinearMap L) / LinearMap.trace ℝ E A.toLinearMap

private lemma continuous_traceCLM :
    Continuous (fun A : E →L[ℝ] E => LinearMap.trace ℝ E A.toLinearMap) := by
  let trLin : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
    { toFun := fun A => LinearMap.trace ℝ E A.toLinearMap
      map_add' := fun A B => map_add (LinearMap.trace ℝ E) A.toLinearMap B.toLinearMap
      map_smul' := fun r A => map_smul (LinearMap.trace ℝ E) r A.toLinearMap }
  exact trLin.continuous_of_finiteDimensional

lemma phiPotential_upperSemicontinuousOn (L : Submodule ℤ E) [DiscreteTopology L]
    {ℓ u : ℝ} (hℓ : 0 < ℓ) (hu : 0 < u) :
    UpperSemicontinuousOn (phiPotential L)
      {A : E →L[ℝ] E | IsSPSD A.toLinearMap ∧
        ℓ ≤ LinearMap.trace ℝ E A.toLinearMap ∧ LinearMap.trace ℝ E A.toLinearMap ≤ u} := by
  let K : Set (E →L[ℝ] E) :=
    {A : E →L[ℝ] E | IsSPSD A.toLinearMap ∧
      ℓ ≤ LinearMap.trace ℝ E A.toLinearMap ∧ LinearMap.trace ℝ E A.toLinearMap ≤ u}
  let S : Set (E →L[ℝ] E) :=
    {A : E →L[ℝ] E | IsSPSD A.toLinearMap ∧ LinearMap.trace ℝ E A.toLinearMap ≤ u}
  have hKS : K ⊆ S := fun A hA => ⟨hA.1, hA.2.2⟩
  have husc : UpperSemicontinuousOn (fun A : E →L[ℝ] E => extGaussSum A.toLinearMap L) K :=
    (extGaussSum_upperSemicontinuousOn L hu).mono hKS
  intro A hA y hy
  have htr_pos : 0 < LinearMap.trace ℝ E A.toLinearMap := lt_of_lt_of_le hℓ hA.2.1
  have hsum_ge : 1 ≤ extGaussSum A.toLinearMap L :=
    extGaussSum_ge_one L hA.1 hu (IsSPSD.trace_bound hA.1 hu hA.2.2).1
  have hsum_pos : 0 < extGaussSum A.toLinearMap L := lt_of_lt_of_le one_pos hsum_ge
  unfold phiPotential at hy
  rw [gt_iff_lt, div_lt_iff₀ htr_pos] at hy
  set δ := (y * LinearMap.trace ℝ E A.toLinearMap - Real.log (extGaussSum A.toLinearMap L)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlog_lt : extGaussSum A.toLinearMap L < Real.exp (Real.log (extGaussSum A.toLinearMap L) + δ) := by
    rw [Real.exp_add, Real.exp_log hsum_pos]
    exact lt_mul_of_one_lt_right hsum_pos (Real.one_lt_exp_iff.mpr hδ)
  have h1 : ∀ᶠ B in 𝓝[K] A,
      extGaussSum B.toLinearMap L < Real.exp (Real.log (extGaussSum A.toLinearMap L) + δ) :=
    husc A hA _ hlog_lt
  have h2 : ∀ᶠ B in 𝓝[K] A,
      y * LinearMap.trace ℝ E A.toLinearMap - δ < y * LinearMap.trace ℝ E B.toLinearMap := by
    have hcont : ContinuousWithinAt (fun B : E →L[ℝ] E => y * LinearMap.trace ℝ E B.toLinearMap) K A :=
      (continuous_const.mul continuous_traceCLM).continuousWithinAt
    exact hcont.eventually (Ioi_mem_nhds (by linarith))
  have h3 : ∀ᶠ B in 𝓝[K] A, B ∈ K := eventually_mem_nhdsWithin
  filter_upwards [h1, h2, h3] with B hB1 hB2 hBK
  have hBtr_pos : 0 < LinearMap.trace ℝ E B.toLinearMap := lt_of_lt_of_le hℓ hBK.2.1
  have hBsum_ge : 1 ≤ extGaussSum B.toLinearMap L :=
    extGaussSum_ge_one L hBK.1 hu (IsSPSD.trace_bound hBK.1 hu hBK.2.2).1
  have hBsum_pos : 0 < extGaussSum B.toLinearMap L := lt_of_lt_of_le one_pos hBsum_ge
  have hBlog_lt : Real.log (extGaussSum B.toLinearMap L) < Real.log (extGaussSum A.toLinearMap L) + δ := by
    rw [← Real.log_exp (Real.log (extGaussSum A.toLinearMap L) + δ)]
    exact Real.log_lt_log hBsum_pos hB1
  unfold phiPotential
  rw [gt_iff_lt, div_lt_iff₀ hBtr_pos]
  linarith [show Real.log (extGaussSum A.toLinearMap L) + δ = y * LinearMap.trace ℝ E A.toLinearMap - δ by
    dsimp [δ]; ring]

private lemma phiPotential_exp_one_gt (hn : 1 ≤ Module.finrank ℝ E)
    (L : Submodule ℤ E) [DiscreteTopology L] (hfull : latticeSpan L = ⊤) (hdet : latticeDet L ≤ 1) :
    1 / (2 * Real.exp 1) < phiPotential L (Real.exp 1 • ContinuousLinearMap.id ℝ E) := by
  let A₀ : E →L[ℝ] E := Real.exp 1 • ContinuousLinearMap.id ℝ E
  let s := Real.sqrt (Real.exp 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.exp_pos 1)
  have hs_sq : s ^ 2 = Real.exp 1 := Real.sq_sqrt (Real.exp_pos 1).le
  have hA₀_eq : A₀.toLinearMap = (s ^ 2) • (LinearMap.id : E →ₗ[ℝ] E) := by
    ext x; simp [A₀, hs_sq]
  have hA₀_spd : IsSPD A₀.toLinearMap := by
    rw [hA₀_eq]
    exact isSPD_smul_id (pow_pos hs_pos 2)
  have hsum_eq : extGaussSum A₀.toLinearMap L = gaussSumScaleLattice s L 0 := by
    unfold extGaussSum gaussSumScaleLattice
    have h1 : ∀ l : L, extGaussWeight A₀.toLinearMap (l : E) = gaussWeight A₀.toLinearMap (l : E) := by
      intro l
      have hmem : (l : E) ∈ LinearMap.range A₀.toLinearMap := by
        rw [hA₀_eq]
        exact ⟨(s ^ 2)⁻¹ • (l : E), by simp [smul_smul, hs_pos.ne']⟩
      rw [extGaussWeight_eq_of_mem_range hA₀_spd.isSPSD hmem]
      unfold gaussWeight
      congr 2
      have hinj : Function.Injective (LinearMap.range A₀.toLinearMap).subtype := Subtype.val_injective
      change inner ℝ (l : E) ((Ring.inverse (restrictToRange hA₀_spd.isSPSD) ⟨(l : E), hmem⟩).1) =
        inner ℝ (l : E) (Ring.inverse A₀.toLinearMap (l : E))
      congr 1
      have h1 := hA₀_spd.apply_inv_self (l : E)
      have h2 : A₀.toLinearMap ((Ring.inverse (restrictToRange hA₀_spd.isSPSD) ⟨(l : E), hmem⟩).1) = (l : E) :=
        congrArg Subtype.val ((restrictToRange_isSPD hA₀_spd.isSPSD).apply_inv_self ⟨(l : E), hmem⟩)
      exact hA₀_spd.injective (h2.trans h1.symm)
    simp_rw [h1, hA₀_eq]
    congr 1 with l
    rw [gaussWeight_smul_id hs_pos.ne', zero_add]
  have hgt := rho_pos_gt_det_inv_lattice L hfull hn hs_pos
  rw [← hsum_eq] at hgt
  have hdet_pos : 0 < latticeDet L := latticeDet_pos L
  have hs_pow_gt : s ^ Module.finrank ℝ E < extGaussSum A₀.toLinearMap L := by
    calc s ^ Module.finrank ℝ E
        = s ^ Module.finrank ℝ E / 1 := (div_one _).symm
      _ ≤ s ^ Module.finrank ℝ E / latticeDet L :=
          div_le_div_of_nonneg_left (pow_pos hs_pos _).le hdet_pos hdet
      _ < extGaussSum A₀.toLinearMap L := hgt
  have hlog_gt : (Module.finrank ℝ E : ℝ) / 2 < Real.log (extGaussSum A₀.toLinearMap L) := by
    have hlog := Real.log_lt_log (pow_pos hs_pos _) hs_pow_gt
    rw [Real.log_pow, show Real.log s = 1 / 2 by
      dsimp [s]; rw [Real.log_sqrt (Real.exp_pos 1).le, Real.log_exp]] at hlog
    linarith
  have htr : LinearMap.trace ℝ E A₀.toLinearMap = Real.exp 1 * Module.finrank ℝ E := by
    change LinearMap.trace ℝ E (Real.exp 1 • (LinearMap.id : E →ₗ[ℝ] E)) = _
    rw [map_smul, LinearMap.trace_id, smul_eq_mul]
  have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hn
  have htr_pos : 0 < LinearMap.trace ℝ E A₀.toLinearMap := by rw [htr]; positivity
  unfold phiPotential
  rw [htr, lt_div_iff₀ (by positivity)]
  calc 1 / (2 * Real.exp 1) * (Real.exp 1 * ↑(Module.finrank ℝ E))
      = ↑(Module.finrank ℝ E) / 2 := by field_simp [(Real.exp_pos 1).ne']
    _ < Real.log (extGaussSum A₀.toLinearMap L) := hlog_gt

private lemma phiPotential_lt_of_trace_le (L : Submodule ℤ E) [DiscreteTopology L]
    {Φ₀ : ℝ} (hΦ₀ : 0 < Φ₀) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ≤ 1 / 2 ∧
      ∀ A : E →L[ℝ] E, IsSPSD A.toLinearMap →
        0 < LinearMap.trace ℝ E A.toLinearMap → LinearMap.trace ℝ E A.toLinearMap ≤ ℓ →
        phiPotential L A < Φ₀ := by
  classical
  have hopen : IsOpen ({0} : Set L) := isOpen_discrete _
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hopen 0 (Set.mem_singleton 0)
  have hδ_le : ∀ l : L, l ≠ 0 → δ ≤ ‖(l : E)‖ := by
    intro l hl
    by_contra hlt
    push Not at hlt
    have hl_ball : l ∈ Metric.ball (0 : L) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hlt
    exact hl (Set.mem_singleton_iff.mp (hδ_ball hl_ball))
  have hC_sum : Summable (fun l : L => Real.exp (-Real.pi / 2 * ‖(l : E)‖ ^ 2)) := by
    have h0 := summable_poly_mul_exp_neg_sq_lattice L (half_pos Real.pi_pos) 0 0
    refine h0.congr fun l => ?_
    simp only [zero_add, pow_zero, one_mul]
    congr 1; ring
  let C : ℝ := ∑' l : L, Real.exp (-Real.pi / 2 * ‖(l : E)‖ ^ 2)
  have hC_nn : 0 ≤ C := tsum_nonneg fun _ => (Real.exp_pos _).le
  let Kconst : ℝ := 16 * C / (Real.pi ^ 2 * δ ^ 4) + 1
  have hK_pos : 0 < Kconst := by positivity
  let ℓ : ℝ := min (1 / 2) (Φ₀ / (2 * Kconst))
  refine ⟨ℓ, by positivity, min_le_left _ _, fun A hA htr_pos htr_le => ?_⟩
  set t := LinearMap.trace ℝ E A.toLinearMap
  have ht_le_one : t ≤ 1 := htr_le.trans (min_le_left _ _ |>.trans (by norm_num))
  have hAu : ∀ z : E, inner ℝ z (A z) ≤ t * ‖z‖ ^ 2 :=
    (IsSPSD.trace_bound hA htr_pos rfl.le).1
  have hsumA := summable_extGaussWeight_of_le L htr_pos hAu
  have hsplit := summable_tsum_split_finset (fun l : L => extGaussWeight A.toLinearMap (l : E)) hsumA {0}
  have hsum_le : extGaussSum A.toLinearMap L - 1 ≤ C * Real.exp (-Real.pi * δ ^ 2 / (2 * t)) := by
    have h0 : ∑ l ∈ ({0} : Finset L), extGaussWeight A.toLinearMap (l : E) = 1 := by
      simp [extGaussWeight_zero hA]
    unfold extGaussSum
    rw [hsplit, h0, add_sub_cancel_left]
    have htail_eq : ∑' l : L, (if l ∈ ({0} : Finset L) then 0 else extGaussWeight A.toLinearMap (l : E)) ≤
        ∑' l : L, Real.exp (-Real.pi * δ ^ 2 / (2 * t)) * Real.exp (-Real.pi / 2 * ‖(l : E)‖ ^ 2) := by
      refine Summable.tsum_le_tsum (fun l => ?_) ?_ (hC_sum.mul_left _)
      · by_cases hl : l = 0
        · simp only [hl, Finset.mem_singleton, ↓reduceIte]
          positivity
        · simp only [hl, Finset.mem_singleton, ↓reduceIte]
          have h1 := extGaussWeight_le_of_le htr_pos hAu (l : E)
          have hnorm := hδ_le l hl
          have hnorm2 : δ ^ 2 ≤ ‖(l : E)‖ ^ 2 := by nlinarith
          have hexp_le : -Real.pi * ‖(l : E)‖ ^ 2 / t ≤
              -Real.pi * δ ^ 2 / (2 * t) + (-Real.pi / 2 * ‖(l : E)‖ ^ 2) := by
            have hinv : (1 : ℝ) ≤ 1 / t := one_le_one_div htr_pos ht_le_one
            have hhalf1 : -Real.pi * ‖(l : E)‖ ^ 2 / t =
                -Real.pi * ‖(l : E)‖ ^ 2 / (2 * t) - Real.pi * ‖(l : E)‖ ^ 2 / (2 * t) := by
              field_simp [htr_pos.ne']; ring
            have h2a : Real.pi * δ ^ 2 / (2 * t) ≤ Real.pi * ‖(l : E)‖ ^ 2 / (2 * t) := by
              gcongr
            have h2b : Real.pi / 2 * ‖(l : E)‖ ^ 2 ≤ Real.pi * ‖(l : E)‖ ^ 2 / (2 * t) := by
              calc Real.pi / 2 * ‖(l : E)‖ ^ 2
                  = (Real.pi / 2 * ‖(l : E)‖ ^ 2) * 1 := (mul_one _).symm
                _ ≤ (Real.pi / 2 * ‖(l : E)‖ ^ 2) * (1 / t) :=
                    mul_le_mul_of_nonneg_left hinv (by positivity)
                _ = Real.pi * ‖(l : E)‖ ^ 2 / (2 * t) := by ring
            have hsum_bd : Real.pi * δ ^ 2 / (2 * t) + Real.pi / 2 * ‖(l : E)‖ ^ 2 ≤
                Real.pi * ‖(l : E)‖ ^ 2 / (2 * t) + Real.pi * ‖(l : E)‖ ^ 2 / (2 * t) := by
              linarith
            have heq1 : -Real.pi * ‖(l : E)‖ ^ 2 / t =
                -(Real.pi * ‖(l : E)‖ ^ 2 / (2 * t) + Real.pi * ‖(l : E)‖ ^ 2 / (2 * t)) := by
              field_simp [htr_pos.ne']; ring
            have heq2 : -Real.pi * δ ^ 2 / (2 * t) + (-Real.pi / 2 * ‖(l : E)‖ ^ 2) =
                -(Real.pi * δ ^ 2 / (2 * t) + Real.pi / 2 * ‖(l : E)‖ ^ 2) := by ring
            rw [heq1, heq2]
            linarith
          calc extGaussWeight A.toLinearMap (l : E)
              ≤ Real.exp (-Real.pi * ‖(l : E)‖ ^ 2 / t) := h1
            _ ≤ Real.exp (-Real.pi * δ ^ 2 / (2 * t) + (-Real.pi / 2 * ‖(l : E)‖ ^ 2)) :=
                Real.exp_le_exp.mpr hexp_le
            _ = Real.exp (-Real.pi * δ ^ 2 / (2 * t)) * Real.exp (-Real.pi / 2 * ‖(l : E)‖ ^ 2) :=
                Real.exp_add _ _
      · have hite : (fun l : L => if l ∈ ({0} : Finset L) then (0 : ℝ) else
            extGaussWeight A.toLinearMap (l : E)) =
            fun l : L => extGaussWeight A.toLinearMap (l : E) -
              (if l ∈ ({0} : Finset L) then extGaussWeight A.toLinearMap (l : E) else 0) := by
          ext l; by_cases hl : l ∈ ({0} : Finset L) <;> simp [hl]
        rw [hite]
        have hf : Summable (fun l : L => if l ∈ ({0} : Finset L) then
            extGaussWeight A.toLinearMap (l : E) else 0) :=
          summable_of_ne_finset_zero (s := ({0} : Finset L)) fun l hl => by simp [hl]
        exact hsumA.sub hf
    rw [tsum_mul_left, mul_comm] at htail_eq
    exact htail_eq
  have hsum_pos : 0 < extGaussSum A.toLinearMap L :=
    lt_of_lt_of_le one_pos (extGaussSum_ge_one L hA htr_pos hAu)
  have hlog_le : Real.log (extGaussSum A.toLinearMap L) ≤ C * Real.exp (-Real.pi * δ ^ 2 / (2 * t)) :=
    (Real.log_le_sub_one_of_pos hsum_pos).trans hsum_le
  have hexp_bound : Real.exp (-Real.pi * δ ^ 2 / (2 * t)) ≤ 16 * t ^ 2 / (Real.pi ^ 2 * δ ^ 4) := by
    let s := Real.pi * δ ^ 2 / (2 * t)
    have hs_pos : 0 < s := by positivity
    have h1 : s / 2 + 1 ≤ Real.exp (s / 2) := Real.add_one_le_exp (s / 2)
    have h2 : s / 2 ≤ Real.exp (s / 2) := by linarith
    have h3 : (s / 2) ^ 2 ≤ Real.exp s := by
      have hsq : (s / 2) ^ 2 ≤ (Real.exp (s / 2)) ^ 2 := by nlinarith
      rwa [← Real.exp_natCast_mul, show (2 : ℕ) * (s / 2) = s by push_cast; ring] at hsq
    have h4 : Real.exp (-s) ≤ 4 / s ^ 2 := by
      rw [Real.exp_neg]
      have hdiv : (Real.exp s)⁻¹ ≤ ((s / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) h3
      calc (Real.exp s)⁻¹ ≤ ((s / 2) ^ 2)⁻¹ := hdiv
        _ = 4 / s ^ 2 := by field_simp [hs_pos.ne']; ring
    rw [show -Real.pi * δ ^ 2 / (2 * t) = -s by dsimp [s]; ring]
    calc Real.exp (-s) ≤ 4 / s ^ 2 := h4
      _ = 16 * t ^ 2 / (Real.pi ^ 2 * δ ^ 4) := by dsimp [s]; field_simp [htr_pos.ne', hδ_pos.ne']; ring
  unfold phiPotential
  have hdiv : Real.log (extGaussSum A.toLinearMap L) / t ≤ Kconst * t := by
    rw [div_le_iff₀ htr_pos]
    calc Real.log (extGaussSum A.toLinearMap L)
        ≤ C * Real.exp (-Real.pi * δ ^ 2 / (2 * t)) := hlog_le
      _ ≤ C * (16 * t ^ 2 / (Real.pi ^ 2 * δ ^ 4)) := mul_le_mul_of_nonneg_left hexp_bound hC_nn
      _ = (16 * C / (Real.pi ^ 2 * δ ^ 4)) * t * t := by ring
      _ ≤ Kconst * t * t := by
          gcongr
          dsimp [Kconst]; linarith
  calc Real.log (extGaussSum A.toLinearMap L) / t
      ≤ Kconst * t := hdiv
    _ ≤ Kconst * ℓ := mul_le_mul_of_nonneg_left htr_le hK_pos.le
    _ ≤ Kconst * (Φ₀ / (2 * Kconst)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le
    _ = Φ₀ / 2 := by field_simp [hK_pos.ne']
    _ < Φ₀ := half_lt_self hΦ₀

private lemma phiPotential_lt_of_trace_ge (hn : 1 ≤ Module.finrank ℝ E)
    (L : Submodule ℤ E) [DiscreteTopology L] (hfull : latticeSpan L = ⊤)
    {Φ₀ : ℝ} (hΦ₀ : 0 < Φ₀) :
    ∃ u : ℝ, Real.exp 1 * Module.finrank ℝ E ≤ u ∧
      ∀ A : E →L[ℝ] E, IsSPSD A.toLinearMap →
        u ≤ LinearMap.trace ℝ E A.toLinearMap →
        phiPotential L A < Φ₀ := by
  let m : ℝ := Module.finrank ℝ E
  let ρ₁ : ℝ := gaussSumScaleLattice 1 L 0
  have hρ₁_pos : 0 < ρ₁ := by
    have h0 := rho_pos_gt_det_inv_lattice L hfull hn one_pos
    have hdet : 0 < (1 : ℝ) ^ Module.finrank ℝ E / latticeDet L :=
      div_pos (pow_pos zero_lt_one _) (latticeDet_pos L)
    exact hdet.trans h0
  let B : ℝ := m + |Real.log ρ₁| + 1
  have hB_pos : 0 < B := by positivity
  let u : ℝ := max (Real.exp 1 * m) (max 1 ((B / Φ₀) ^ 2 + 1))
  have hu_ge_exp : Real.exp 1 * m ≤ u := le_max_left _ _
  refine ⟨u, hu_ge_exp, fun A hA htr_ge => ?_⟩
  set t := LinearMap.trace ℝ E A.toLinearMap
  have ht_ge_1 : 1 ≤ t := (le_trans (le_max_left _ _) (le_max_right _ _)).trans htr_ge
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht_ge_1
  have hAu : ∀ z : E, inner ℝ z (A z) ≤ t * ‖z‖ ^ 2 :=
    (IsSPSD.trace_bound hA ht_pos rfl.le).1
  have hsumA := summable_extGaussWeight_of_le L ht_pos hAu
  have hsum_scale : Summable (fun l : L => gaussWeightScale (Real.sqrt t) (0 + (l : E))) := by
    have h0 := summable_poly_mul_exp_neg_sq_lattice L (div_pos Real.pi_pos ht_pos) 0 0
    refine h0.congr fun l => ?_
    simp only [zero_add, pow_zero, one_mul, gaussWeightScale, Real.sq_sqrt ht_pos.le]
    congr 1; ring
  have hsum_le : extGaussSum A.toLinearMap L ≤ gaussSumScaleLattice (Real.sqrt t) L 0 := by
    unfold extGaussSum gaussSumScaleLattice
    refine Summable.tsum_le_tsum (fun l => ?_) hsumA hsum_scale
    rw [zero_add, gaussWeightScale, Real.sq_sqrt ht_pos.le]
    exact extGaussWeight_le_of_le ht_pos hAu (l : E)
  have hscale_le := rho_scale_le_max_lattice L hfull (Real.sqrt_pos.mpr ht_pos)
  have hsqrt_ge_1 : 1 ≤ Real.sqrt t := by
    simpa using Real.sqrt_le_sqrt ht_ge_1
  have hmax_eq : max 1 (Real.sqrt t ^ Module.finrank ℝ E) = Real.sqrt t ^ Module.finrank ℝ E :=
    max_eq_right (one_le_pow₀ hsqrt_ge_1)
  rw [hmax_eq] at hscale_le
  have hsum_pos : 0 < extGaussSum A.toLinearMap L :=
    lt_of_lt_of_le one_pos (extGaussSum_ge_one L hA ht_pos hAu)
  have hlog_le : Real.log (extGaussSum A.toLinearMap L) ≤
      m * Real.log (Real.sqrt t) + Real.log ρ₁ := by
    calc Real.log (extGaussSum A.toLinearMap L)
        ≤ Real.log (Real.sqrt t ^ Module.finrank ℝ E * ρ₁) :=
          Real.log_le_log hsum_pos (hsum_le.trans hscale_le)
      _ = Real.log (Real.sqrt t ^ Module.finrank ℝ E) + Real.log ρ₁ :=
          Real.log_mul (pow_pos (Real.sqrt_pos.mpr ht_pos) _).ne' hρ₁_pos.ne'
      _ = m * Real.log (Real.sqrt t) + Real.log ρ₁ := by
          rw [Real.log_pow]
  have hlog_sqrt_le : Real.log (Real.sqrt t) ≤ Real.sqrt t := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht_pos)
    linarith
  have hlog_bd : Real.log (extGaussSum A.toLinearMap L) ≤ (m + |Real.log ρ₁|) * Real.sqrt t := by
    have h1 : Real.log ρ₁ ≤ |Real.log ρ₁| * Real.sqrt t := by
      calc Real.log ρ₁ ≤ |Real.log ρ₁| := le_abs_self _
        _ ≤ |Real.log ρ₁| * Real.sqrt t := le_mul_of_one_le_right (abs_nonneg _) hsqrt_ge_1
    have h2 : m * Real.log (Real.sqrt t) ≤ m * Real.sqrt t :=
      mul_le_mul_of_nonneg_left hlog_sqrt_le (Nat.cast_nonneg _)
    linarith
  have hsqrt_t_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hsqrt_gt : B / Φ₀ < Real.sqrt t := by
    have h1 : (B / Φ₀) ^ 2 < t := by
      calc (B / Φ₀) ^ 2 < (B / Φ₀) ^ 2 + 1 := lt_add_one _
        _ ≤ max 1 ((B / Φ₀) ^ 2 + 1) := le_max_right _ _
        _ ≤ u := le_max_right _ _
        _ ≤ t := htr_ge
    calc B / Φ₀ = Real.sqrt ((B / Φ₀) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ < Real.sqrt t := Real.sqrt_lt_sqrt (sq_nonneg _) h1
  unfold phiPotential
  have hdiv_eq : ((m + |Real.log ρ₁|) * Real.sqrt t) / t = (m + |Real.log ρ₁|) / Real.sqrt t := by
    have ht_eq : t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht_pos.le).symm
    nth_rw 2 [ht_eq]
    field_simp [hsqrt_t_pos.ne']
  calc Real.log (extGaussSum A.toLinearMap L) / t
      ≤ ((m + |Real.log ρ₁|) * Real.sqrt t) / t :=
        div_le_div_of_nonneg_right hlog_bd ht_pos.le
    _ = (m + |Real.log ρ₁|) / Real.sqrt t := hdiv_eq
    _ ≤ B / Real.sqrt t := div_le_div_of_nonneg_right (by dsimp [B]; linarith) hsqrt_t_pos.le
    _ < B / (B / Φ₀) := div_lt_div_of_pos_left hB_pos (div_pos hB_pos hΦ₀) hsqrt_gt
    _ = Φ₀ := by field_simp [hΦ₀.ne', hB_pos.ne']

lemma exists_global_max_spsd (hn : 1 ≤ Module.finrank ℝ E)
    (L : Submodule ℤ E) [DiscreteTopology L] (hfull : latticeSpan L = ⊤)
    (hdet : latticeDet L ≤ 1) :
    ∃ A : E →L[ℝ] E,
      IsSPSD A.toLinearMap ∧
      0 < LinearMap.trace ℝ E A.toLinearMap ∧
      1 / (2 * Real.exp 1) < phiPotential L A ∧
      ∀ B : E →L[ℝ] E, IsSPSD B.toLinearMap →
        0 < LinearMap.trace ℝ E B.toLinearMap →
        phiPotential L B ≤ phiPotential L A := by
  let Φ₀ : ℝ := 1 / (2 * Real.exp 1)
  have hΦ₀ : 0 < Φ₀ := by positivity
  obtain ⟨ℓ, hℓ_pos, hℓ_half, hsmall⟩ := phiPotential_lt_of_trace_le L hΦ₀
  obtain ⟨u, hu_ge, hlarge⟩ := phiPotential_lt_of_trace_ge hn L hfull hΦ₀
  let A₀ : E →L[ℝ] E := Real.exp 1 • ContinuousLinearMap.id ℝ E
  have hA₀_gt : Φ₀ < phiPotential L A₀ := phiPotential_exp_one_gt hn L hfull hdet
  have hA₀_spsd : IsSPSD A₀.toLinearMap := by
    have h1 : A₀.toLinearMap = Real.exp 1 • (LinearMap.id : E →ₗ[ℝ] E) := by ext x; simp [A₀]
    rw [h1]
    exact (isSPD_smul_id (Real.exp_pos 1)).isSPSD
  have hA₀_tr : LinearMap.trace ℝ E A₀.toLinearMap = Real.exp 1 * Module.finrank ℝ E := by
    change LinearMap.trace ℝ E (Real.exp 1 • (LinearMap.id : E →ₗ[ℝ] E)) = _
    rw [map_smul, LinearMap.trace_id, smul_eq_mul]
  have hℓ_le_tr0 : ℓ ≤ LinearMap.trace ℝ E A₀.toLinearMap := by
    have hn_ge1 : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
    have hexp_ge1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    nlinarith
  have hu_pos : 0 < u := lt_of_lt_of_le (by
    have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hn
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    positivity) hu_ge
  let K : Set (E →L[ℝ] E) :=
    {A : E →L[ℝ] E | IsSPSD A.toLinearMap ∧
      ℓ ≤ LinearMap.trace ℝ E A.toLinearMap ∧ LinearMap.trace ℝ E A.toLinearMap ≤ u}
  have hK_ne : K.Nonempty := ⟨A₀, hA₀_spsd, hℓ_le_tr0, hA₀_tr ▸ hu_ge⟩
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {A : E →L[ℝ] E | A.toLinearMap.IsSymmetric} := by
      have : {A : E →L[ℝ] E | A.toLinearMap.IsSymmetric} =
          ⋂ (x : E) (y : E), {A : E →L[ℝ] E | inner ℝ (A x) y = inner ℝ x (A y)} := by
        ext A; simp [LinearMap.IsSymmetric]
      rw [this]
      refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
      exact isClosed_eq ((ContinuousLinearMap.apply ℝ E x).continuous.inner continuous_const)
        (continuous_const.inner (ContinuousLinearMap.apply ℝ E y).continuous)
    have h2 : IsClosed {A : E →L[ℝ] E | ∀ v : E, 0 ≤ inner ℝ v (A v)} := by
      have : {A : E →L[ℝ] E | ∀ v : E, 0 ≤ inner ℝ v (A v)} =
          ⋂ v : E, {A : E →L[ℝ] E | 0 ≤ inner ℝ v (A v)} := by
        ext A; simp
      rw [this]
      refine isClosed_iInter fun v => ?_
      exact isClosed_le continuous_const
        (continuous_const.inner (ContinuousLinearMap.apply ℝ E v).continuous)
    have h3 : IsClosed {A : E →L[ℝ] E | ℓ ≤ LinearMap.trace ℝ E A.toLinearMap} :=
      isClosed_le continuous_const continuous_traceCLM
    have h4 : IsClosed {A : E →L[ℝ] E | LinearMap.trace ℝ E A.toLinearMap ≤ u} :=
      isClosed_le continuous_traceCLM continuous_const
    have hK_eq : K = {A : E →L[ℝ] E | A.toLinearMap.IsSymmetric} ∩
        {A : E →L[ℝ] E | ∀ v : E, 0 ≤ inner ℝ v (A v)} ∩
        {A : E →L[ℝ] E | ℓ ≤ LinearMap.trace ℝ E A.toLinearMap} ∩
        {A : E →L[ℝ] E | LinearMap.trace ℝ E A.toLinearMap ≤ u} := by
      ext A; simp [K, IsSPSD, and_assoc]
    rw [hK_eq]
    exact ((h1.inter h2).inter h3).inter h4
  have hK_sub : K ⊆ Metric.closedBall (0 : E →L[ℝ] E) u := by
    intro A hA
    rw [Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound A hu_pos.le fun v => ?_
    exact (IsSPSD.trace_bound hA.1 hu_pos hA.2.2).2 v
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : E →L[ℝ] E) u).of_isClosed_subset hK_closed hK_sub
  have husc : UpperSemicontinuousOn (phiPotential L) K :=
    phiPotential_upperSemicontinuousOn L hℓ_pos hu_pos
  obtain ⟨A, hAK, hAmax⟩ := husc.exists_isMaxOn hK_ne hK_compact
  have hA_gt : Φ₀ < phiPotential L A := lt_of_lt_of_le hA₀_gt (hAmax ⟨hA₀_spsd, hℓ_le_tr0, hA₀_tr ▸ hu_ge⟩)
  refine ⟨A, hAK.1, lt_of_lt_of_le hℓ_pos hAK.2.1, hA_gt, fun B hB hBtr => ?_⟩
  by_cases hBK : B ∈ K
  · exact hAmax hBK
  · simp only [K, Set.mem_ofPred_eq, hB, true_and, not_and, not_le] at hBK
    by_cases h1 : LinearMap.trace ℝ E B.toLinearMap < ℓ
    · exact ((hsmall B hB hBtr h1.le).trans hA_gt).le
    · push Not at h1
      exact ((hlarge B hB (hBK h1).le).trans hA_gt).le

private noncomputable def rankOneCLM (w : E) : E →L[ℝ] E where
  toFun x := inner ℝ w x • w
  map_add' x y := by rw [inner_add_right, add_smul]
  map_smul' r x := by rw [real_inner_smul_right, smul_smul]; rfl
  cont := (continuous_const.inner continuous_id).smul continuous_const

omit [FiniteDimensional ℝ E] in
@[simp]
private lemma rankOneCLM_apply (w x : E) : rankOneCLM w x = inner ℝ w x • w := rfl

omit [FiniteDimensional ℝ E] in
private lemma rankOneCLM_isSymmetric (w : E) : (rankOneCLM w).toLinearMap.IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, rankOneCLM_apply, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm x w]
  ring

private lemma rankOneCLM_trace (w : E) :
    LinearMap.trace ℝ E (rankOneCLM w).toLinearMap = ‖w‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  have h1 : ∀ i, inner ℝ (b i) ((rankOneCLM w).toLinearMap (b i)) =
      inner ℝ w (b i) * inner ℝ (b i) w := fun i => by
    change inner ℝ (b i) (inner ℝ w (b i) • w) = _
    rw [real_inner_smul_right]
  simp_rw [h1]
  rw [b.sum_inner_mul_inner w w, real_inner_self_eq_norm_sq]

omit [FiniteDimensional ℝ E] in
lemma discreteTopology_comap_subtype (L : Submodule ℤ E) [DiscreteTopology L]
    (U : Submodule ℝ E) :
    DiscreteTopology (L.comap (U.subtype.restrictScalars ℤ)) := by
  let L_U := L.comap (U.subtype.restrictScalars ℤ)
  let f : L_U → L := fun y => ⟨(y.1 : E), y.2⟩
  have hf : Isometry f := by
    intro y₁ y₂
    rfl
  exact hf.isEmbedding.discreteTopology

private lemma spd_quad_inv_le {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] {B : U →ₗ[ℝ] U} (hB : IsSPD B) {Cub : ℝ} (_hCub : 0 < Cub)
    (hB_ub : ∀ u : U, inner ℝ u (B u) ≤ Cub * ‖u‖ ^ 2) (y : U) :
    ‖y‖ ^ 2 ≤ Cub * inner ℝ y (Ring.inverse B y) := by
  by_cases hy : y = 0
  · simp [hy]
  · have hpos : 0 < inner ℝ y (Ring.inverse B y) := hB.inv_isSPD.2 y hy
    let r : ℝ := ‖y‖ ^ 2 / inner ℝ y (Ring.inverse B y)
    have hnn : 0 ≤ inner ℝ (y - r • Ring.inverse B y) (B (y - r • Ring.inverse B y)) :=
      hB.isSPSD.2 _
    have hexp : inner ℝ (y - r • Ring.inverse B y) (B (y - r • Ring.inverse B y)) =
        inner ℝ y (B y) - 2 * r * ‖y‖ ^ 2 + r ^ 2 * inner ℝ y (Ring.inverse B y) := by
      have hsym_inv : inner ℝ (Ring.inverse B y) (B y) = inner ℝ y y := by
        rw [← hB.1 (Ring.inverse B y) y, hB.apply_inv_self]
      rw [map_sub, map_smul, hB.apply_inv_self, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        hsym_inv, real_inner_self_eq_norm_sq, real_inner_comm (Ring.inverse B y) y]
      ring
    have hr_val : 2 * r * ‖y‖ ^ 2 - r ^ 2 * inner ℝ y (Ring.inverse B y) =
        ‖y‖ ^ 4 / inner ℝ y (Ring.inverse B y) := by
      dsimp [r]; field_simp [hpos.ne']; ring
    have h4 : ‖y‖ ^ 4 / inner ℝ y (Ring.inverse B y) ≤ Cub * ‖y‖ ^ 2 := by
      have h1 : ‖y‖ ^ 4 / inner ℝ y (Ring.inverse B y) ≤ inner ℝ y (B y) := by linarith
      exact h1.trans (hB_ub y)
    have hy2 : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
    rw [div_le_iff₀ hpos] at h4
    nlinarith

private lemma spd_inv_norm_le {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] {B : U →ₗ[ℝ] U} (hB : IsSPD B) {c : ℝ} (hc : 0 < c)
    (hB_lb : ∀ u : U, c * ‖u‖ ^ 2 ≤ inner ℝ u (B u)) (u : U) :
    ‖Ring.inverse B u‖ ≤ c⁻¹ * ‖u‖ := by
  by_cases h0 : Ring.inverse B u = 0
  · rw [h0, norm_zero]; positivity
  · have h1 := hB_lb (Ring.inverse B u)
    rw [hB.apply_inv_self] at h1
    have h2 : inner ℝ (Ring.inverse B u) u ≤ ‖Ring.inverse B u‖ * ‖u‖ :=
      real_inner_le_norm _ _
    have hnorm : 0 < ‖Ring.inverse B u‖ := norm_pos_iff.mpr h0
    have h3 : c * ‖Ring.inverse B u‖ ≤ ‖u‖ := by
      nlinarith
    calc ‖Ring.inverse B u‖ = c⁻¹ * (c * ‖Ring.inverse B u‖) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * ‖u‖ := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hc.le)

private lemma spd_inv_perturb_hasDerivAt {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] {A₀ : U →ₗ[ℝ] U} {v : U} {δ c : ℝ} (_hδ : 0 < δ) (hc : 0 < c)
    (hAt : ∀ s ∈ Set.Ioo (-δ) δ, IsSPD (A₀ + s • (rankOneCLM v).toLinearMap))
    (hAt_lb : ∀ s ∈ Set.Ioo (-δ) δ, ∀ u : U,
      c * ‖u‖ ^ 2 ≤ inner ℝ u ((A₀ + s • (rankOneCLM v).toLinearMap) u))
    (y : U) {t : ℝ} (ht : t ∈ Set.Ioo (-δ) δ) :
    HasDerivAt (fun s : ℝ => Ring.inverse (A₀ + s • (rankOneCLM v).toLinearMap) y)
      (-Ring.inverse (A₀ + t • (rankOneCLM v).toLinearMap)
        ((rankOneCLM v).toLinearMap (Ring.inverse (A₀ + t • (rankOneCLM v).toLinearMap) y))) t := by
  let B : ℝ → U →ₗ[ℝ] U := fun s => Ring.inverse (A₀ + s • (rankOneCLM v).toLinearMap)
  change HasDerivAt (fun s => B s y) (-B t ((rankOneCLM v).toLinearMap (B t y))) t
  let H_U : U →ₗ[ℝ] U := (rankOneCLM v).toLinearMap
  have hH_norm : ∀ u : U, ‖H_U u‖ ≤ ‖v‖ ^ 2 * ‖u‖ := fun u => by
    change ‖inner ℝ v u • v‖ ≤ ‖v‖ ^ 2 * ‖u‖
    rw [norm_smul, Real.norm_eq_abs]
    calc |inner ℝ v u| * ‖v‖ ≤ (‖v‖ * ‖u‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v u) (norm_nonneg _)
      _ = ‖v‖ ^ 2 * ‖u‖ := by ring
  have hdiff_id : ∀ s₁ ∈ Set.Ioo (-δ) δ, ∀ s₂ ∈ Set.Ioo (-δ) δ, ∀ z : U,
      B s₁ z - B s₂ z = -((s₁ - s₂) • B s₁ (H_U (B s₂ z))) := by
    intro s₁ hs₁ s₂ hs₂ z
    have h1 := (hAt s₁ hs₁).apply_inv_self z
    have h2 := (hAt s₂ hs₂).apply_inv_self z
    have harg : (A₀ + s₂ • H_U) (B s₂ z) - (A₀ + s₁ • H_U) (B s₂ z) =
        -((s₁ - s₂) • H_U (B s₂ z)) := by
      simp only [LinearMap.add_apply, LinearMap.smul_apply]
      rw [add_sub_add_left_eq_sub, ← sub_smul, ← neg_smul, neg_sub]
    calc B s₁ z - B s₂ z
        = B s₁ ((A₀ + s₂ • H_U) (B s₂ z)) - B s₁ ((A₀ + s₁ • H_U) (B s₂ z)) := by
            rw [h2, (hAt s₁ hs₁).inv_apply_self]
      _ = B s₁ ((A₀ + s₂ • H_U) (B s₂ z) - (A₀ + s₁ • H_U) (B s₂ z)) := (map_sub _ _ _).symm
      _ = B s₁ (-((s₁ - s₂) • H_U (B s₂ z))) := by rw [harg]
      _ = -((s₁ - s₂) • B s₁ (H_U (B s₂ z))) := by rw [map_neg, map_smul]
  rw [hasDerivAt_iff_tendsto]
  let Kbd : ℝ := c⁻¹ ^ 3 * ‖v‖ ^ 4 * ‖y‖
  have hbd_ev : ∀ᶠ s in 𝓝 t,
      ‖s - t‖⁻¹ * ‖B s y - B t y - (s - t) • (-B t (H_U (B t y)))‖ ≤ Kbd * ‖s - t‖ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have h1 := hdiff_id s hs t ht y
    have h2 := hdiff_id s hs t ht (H_U (B t y))
    have hrem : B s y - B t y - (s - t) • (-B t (H_U (B t y))) =
        -((s - t) • (B s (H_U (B t y)) - B t (H_U (B t y)))) := by
      rw [h1, smul_sub, smul_neg]
      abel
    rw [hrem, h2, norm_neg, norm_smul, Real.norm_eq_abs, norm_neg, norm_smul, Real.norm_eq_abs]
    have hB1 := spd_inv_norm_le (hAt s hs) hc (hAt_lb s hs) (H_U (B t (H_U (B t y))))
    have hB2 := spd_inv_norm_le (hAt t ht) hc (hAt_lb t ht) (H_U (B t y))
    have hB3 := spd_inv_norm_le (hAt t ht) hc (hAt_lb t ht) y
    have hHH : ‖H_U (B t (H_U (B t y)))‖ ≤ ‖v‖ ^ 4 * (c⁻¹ ^ 2 * ‖y‖) := by
      calc ‖H_U (B t (H_U (B t y)))‖
          ≤ ‖v‖ ^ 2 * ‖B t (H_U (B t y))‖ := hH_norm _
        _ ≤ ‖v‖ ^ 2 * (c⁻¹ * ‖H_U (B t y)‖) :=
            mul_le_mul_of_nonneg_left hB2 (sq_nonneg _)
        _ ≤ ‖v‖ ^ 2 * (c⁻¹ * (‖v‖ ^ 2 * ‖B t y‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hH_norm _) (inv_nonneg.mpr hc.le))
              (sq_nonneg _)
        _ ≤ ‖v‖ ^ 2 * (c⁻¹ * (‖v‖ ^ 2 * (c⁻¹ * ‖y‖))) := by
            gcongr
        _ = ‖v‖ ^ 4 * (c⁻¹ ^ 2 * ‖y‖) := by ring
    by_cases hst : s = t
    · subst hst; simp [Kbd]
    · have hst_pos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
      calc |s - t|⁻¹ * (|s - t| * (|s - t| * ‖B s (H_U (B t (H_U (B t y))))‖))
          = |s - t| * ‖B s (H_U (B t (H_U (B t y))))‖ := by field_simp [hst_pos.ne']
        _ ≤ |s - t| * (c⁻¹ * (‖v‖ ^ 4 * (c⁻¹ ^ 2 * ‖y‖))) := by
            gcongr; exact hB1.trans (mul_le_mul_of_nonneg_left hHH (inv_nonneg.mpr hc.le))
        _ = Kbd * |s - t| := by dsimp [Kbd]; ring
  have h0_ev : ∀ᶠ s in 𝓝 t, (0 : ℝ) ≤
      ‖s - t‖⁻¹ * ‖B s y - B t y - (s - t) • (-B t (H_U (B t y)))‖ :=
    Filter.Eventually.of_forall fun _ => by positivity
  have htend_rhs : Filter.Tendsto (fun s : ℝ => Kbd * ‖s - t‖) (𝓝 t) (𝓝 0) := by
    have hsub : Filter.Tendsto (fun s : ℝ => ‖s - t‖) (𝓝 t) (𝓝 0) := by
      simpa using (continuous_id.sub (continuous_const (y := t))).norm.tendsto t
    simpa using hsub.const_mul Kbd
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs h0_ev hbd_ev

private lemma gaussSum_perturb_hasDerivAt {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    (L_U : Submodule ℤ U) [DiscreteTopology L_U]
    {A₀ : U →ₗ[ℝ] U} (hA₀ : IsSPD A₀) (v : U) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ s ∈ Set.Ioo (-δ) δ, IsSPD (A₀ + s • (rankOneCLM v).toLinearMap)) ∧
      HasDerivAt
        (fun s : ℝ => gaussSumLattice (A₀ + s • (rankOneCLM v).toLinearMap) L_U 0)
        (Real.pi * ∑' y : L_U,
          (inner ℝ (Ring.inverse A₀ v) (y : U)) ^ 2 * gaussWeight A₀ (y : U)) (0 : ℝ) := by
  let H_U : U →ₗ[ℝ] U := (rankOneCLM v).toLinearMap
  obtain ⟨c, C, hc, hC, hquad⟩ := hA₀.exists_quad_bounds
  let δ : ℝ := c / (2 * (‖v‖ ^ 2 + 1))
  have hδ : 0 < δ := by positivity
  have hAt_lb : ∀ s ∈ Set.Ioo (-δ) δ, ∀ u : U,
      (c / 2) * ‖u‖ ^ 2 ≤ inner ℝ u ((A₀ + s • H_U) u) := by
    intro s hs u
    have hs_abs : |s| ≤ δ := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
    have hHu : |inner ℝ u (H_U u)| ≤ ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
      change |inner ℝ u (inner ℝ v u • v)| ≤ ‖v‖ ^ 2 * ‖u‖ ^ 2
      rw [real_inner_smul_right, abs_mul]
      calc |inner ℝ v u| * |inner ℝ u v|
          ≤ (‖v‖ * ‖u‖) * (‖u‖ * ‖v‖) :=
            mul_le_mul (abs_real_inner_le_norm v u) (abs_real_inner_le_norm u v)
              (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖v‖ ^ 2 * ‖u‖ ^ 2 := by ring
    have hsub : s * inner ℝ u (H_U u) ≥ -δ * (‖v‖ ^ 2 * ‖u‖ ^ 2) := by
      have h1 : |s * inner ℝ u (H_U u)| ≤ δ * (‖v‖ ^ 2 * ‖u‖ ^ 2) := by
        rw [abs_mul]
        exact mul_le_mul hs_abs hHu (abs_nonneg _) hδ.le
      linarith [neg_abs_le (s * inner ℝ u (H_U u))]
    have hδ_mul : δ * ‖v‖ ^ 2 ≤ c / 2 := by
      dsimp [δ]
      have hden : 0 < 2 * (‖v‖ ^ 2 + 1) := by positivity
      calc c / (2 * (‖v‖ ^ 2 + 1)) * ‖v‖ ^ 2
          = (c / 2) * (‖v‖ ^ 2 / (‖v‖ ^ 2 + 1)) := by field_simp
        _ ≤ (c / 2) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr (by linarith)) (half_pos hc).le
        _ = c / 2 := mul_one _
    rw [LinearMap.add_apply, LinearMap.smul_apply, inner_add_right, real_inner_smul_right]
    nlinarith [(hquad u).1, sq_nonneg ‖u‖]
  have hAt : ∀ s ∈ Set.Ioo (-δ) δ, IsSPD (A₀ + s • H_U) := by
    intro s hs
    refine ⟨hA₀.1.add (fun x y => ?_), fun u hu => ?_⟩
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
        rankOneCLM_isSymmetric v x y]
    · have hpos : 0 < (c / 2) * ‖u‖ ^ 2 := mul_pos (half_pos hc) (sq_pos_of_pos (norm_pos_iff.mpr hu))
      exact lt_of_lt_of_le hpos (hAt_lb s hs u)
  let Cub : ℝ := C + δ * ‖v‖ ^ 2
  have hCub : 0 < Cub := by positivity
  have hAt_ub : ∀ s ∈ Set.Ioo (-δ) δ, ∀ u : U,
      inner ℝ u ((A₀ + s • H_U) u) ≤ Cub * ‖u‖ ^ 2 := by
    intro s hs u
    have hs_abs : |s| ≤ δ := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
    have hHu : inner ℝ u (H_U u) = (inner ℝ v u) ^ 2 := by
      change inner ℝ u (inner ℝ v u • v) = _
      rw [real_inner_smul_right, real_inner_comm u v, sq]
    have hHu_le : (inner ℝ v u) ^ 2 ≤ ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v u) 2).trans_eq (by ring)
    have hsmul_le : s * (inner ℝ v u) ^ 2 ≤ δ * (‖v‖ ^ 2 * ‖u‖ ^ 2) := by
      calc s * (inner ℝ v u) ^ 2 ≤ |s| * (inner ℝ v u) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self s) (sq_nonneg _)
        _ ≤ δ * (‖v‖ ^ 2 * ‖u‖ ^ 2) := mul_le_mul hs_abs hHu_le (sq_nonneg _) hδ.le
    rw [LinearMap.add_apply, LinearMap.smul_apply, inner_add_right, real_inner_smul_right, hHu]
    dsimp [Cub]
    linarith [(hquad u).2]
  let B : ℝ → U →ₗ[ℝ] U := fun s => Ring.inverse (A₀ + s • H_U)
  have hw_deriv : ∀ (y : L_U), ∀ s ∈ Set.Ioo (-δ) δ,
      HasDerivAt (fun t => gaussWeight (A₀ + t • H_U) (0 + (y : U)))
        (Real.pi * (inner ℝ v (B s (y : U))) ^ 2 *
          gaussWeight (A₀ + s • H_U) (0 + (y : U))) s := by
    intro y s hs
    have hB_deriv := spd_inv_perturb_hasDerivAt hδ (half_pos hc) hAt hAt_lb (y : U) hs
    have hinner_deriv : HasDerivAt (fun t => inner ℝ (y : U) (B t (y : U)))
        (inner ℝ (y : U) (-B s (H_U (B s (y : U))))) s := by
      have h := HasDerivAt.inner ℝ (hasDerivAt_const s (y : U)) hB_deriv
      exact h.congr_deriv (by simp only [inner_zero_left, add_zero]; rfl)
    have hexp := (hinner_deriv.const_mul (-Real.pi)).exp
    have hsym_s : (B s).IsSymmetric := (hAt s hs).inv_isSPD.1
    have hval : -Real.pi * inner ℝ (y : U) (-B s (H_U (B s (y : U)))) =
        Real.pi * (inner ℝ v (B s (y : U))) ^ 2 := by
      rw [inner_neg_right, ← hsym_s (y : U) (H_U (B s (y : U)))]
      change -Real.pi * -(inner ℝ (B s (y : U)) (inner ℝ v (B s (y : U)) • v)) = _
      rw [real_inner_smul_right, real_inner_comm (B s (y : U)) v]
      ring
    change HasDerivAt (fun t => Real.exp (-Real.pi * inner ℝ (0 + (y : U)) (B t (0 + (y : U))))) _ s
    simp only [zero_add]
    refine hexp.congr_deriv ?_
    change Real.exp (-Real.pi * inner ℝ (y : U) (B s (y : U))) *
        (-Real.pi * inner ℝ (y : U) (-B s (H_U (B s (y : U))))) = _
    rw [hval]
    simp only [gaussWeight]
    ring
  have hsum_dom : Summable (fun y : L_U =>
      Real.pi * (2 / c) ^ 2 * ‖v‖ ^ 2 *
        (‖(0 : U) + (y : U)‖ ^ 2 * Real.exp (-(Real.pi / Cub) * ‖(0 : U) + (y : U)‖ ^ 2))) :=
    (summable_poly_mul_exp_neg_sq_lattice L_U (div_pos Real.pi_pos hCub) 0 2).mul_left _
  have hbd : ∀ (y : L_U), ∀ s ∈ Set.Ioo (-δ) δ,
      ‖Real.pi * (inner ℝ v (B s (y : U))) ^ 2 *
          gaussWeight (A₀ + s • H_U) (0 + (y : U))‖ ≤
        Real.pi * (2 / c) ^ 2 * ‖v‖ ^ 2 *
          (‖(0 : U) + (y : U)‖ ^ 2 * Real.exp (-(Real.pi / Cub) * ‖(0 : U) + (y : U)‖ ^ 2)) := by
    intro y s hs
    have hBy_norm : ‖B s (y : U)‖ ≤ (2 / c) * ‖(y : U)‖ := by
      have h := spd_inv_norm_le (hAt s hs) (half_pos hc) (hAt_lb s hs) (y : U)
      rwa [show (c / 2)⁻¹ = 2 / c by field_simp [hc.ne']] at h
    have hinner_bd : (inner ℝ v (B s (y : U))) ^ 2 ≤ (2 / c) ^ 2 * ‖v‖ ^ 2 * ‖(y : U)‖ ^ 2 := by
      have h1 : |inner ℝ v (B s (y : U))| ≤ ‖v‖ * ((2 / c) * ‖(y : U)‖) :=
        (abs_real_inner_le_norm v _).trans (mul_le_mul_of_nonneg_left hBy_norm (norm_nonneg _))
      have h2 : (inner ℝ v (B s (y : U))) ^ 2 ≤ (‖v‖ * ((2 / c) * ‖(y : U)‖)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      calc (inner ℝ v (B s (y : U))) ^ 2
          ≤ (‖v‖ * ((2 / c) * ‖(y : U)‖)) ^ 2 := h2
        _ = (2 / c) ^ 2 * ‖v‖ ^ 2 * ‖(y : U)‖ ^ 2 := by ring
    have hw_bd : gaussWeight (A₀ + s • H_U) (0 + (y : U)) ≤
        Real.exp (-(Real.pi / Cub) * ‖(0 : U) + (y : U)‖ ^ 2) := by
      rw [zero_add]
      unfold gaussWeight
      rw [Real.exp_le_exp]
      have hq := spd_quad_inv_le (hAt s hs) hCub (hAt_ub s hs) (y : U)
      have hdiv : ‖(y : U)‖ ^ 2 / Cub ≤ inner ℝ (y : U) (B s (y : U)) := by
        rwa [div_le_iff₀ hCub, mul_comm]
      have hmul := mul_le_mul_of_nonpos_left hdiv (neg_nonpos.mpr Real.pi_pos.le)
      linarith [show -Real.pi * (‖(y : U)‖ ^ 2 / Cub) = -(Real.pi / Cub) * ‖(y : U)‖ ^ 2 by ring]
    rw [zero_add] at hw_bd
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg _))
      (gaussWeight_nonneg _ _))]
    have h0y : ‖(0 : U) + (y : U)‖ = ‖(y : U)‖ := by simp
    rw [h0y, zero_add]
    calc Real.pi * (inner ℝ v (B s (y : U))) ^ 2 * gaussWeight (A₀ + s • H_U) (y : U)
        ≤ Real.pi * ((2 / c) ^ 2 * ‖v‖ ^ 2 * ‖(y : U)‖ ^ 2) *
            Real.exp (-(Real.pi / Cub) * ‖(y : U)‖ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinner_bd Real.pi_pos.le) hw_bd
            (gaussWeight_nonneg _ _) (by positivity)
      _ = _ := by ring
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hsum_0 : Summable (fun y : L_U => gaussWeight (A₀ + (0 : ℝ) • H_U) (0 + (y : U))) := by
    have hA_eq : A₀ + (0 : ℝ) • H_U = A₀ := by simp
    rw [hA_eq]
    exact summable_gaussWeight_lattice L_U hA₀.1 hA₀.2 0
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hsum_dom isOpen_Ioo isPreconnected_Ioo
    hw_deriv hbd h0_mem hsum_0 h0_mem
  have hB0 : B 0 = Ring.inverse A₀ := by simp [B]
  have htsum_eq : (∑' y : L_U, Real.pi * (inner ℝ v (B 0 (y : U))) ^ 2 *
        gaussWeight (A₀ + (0 : ℝ) • H_U) (0 + (y : U))) =
      Real.pi * ∑' y : L_U, (inner ℝ (Ring.inverse A₀ v) (y : U)) ^ 2 * gaussWeight A₀ (y : U) := by
    rw [← tsum_mul_left]
    congr 1 with y
    rw [hB0, hA₀.inv_isSPD.1 v (y : U)]
    simp only [zero_smul, add_zero, zero_add]
    ring
  rw [htsum_eq] at htsum_deriv
  have htsum_deriv' : HasDerivAt
      (fun s : ℝ => gaussSumLattice (A₀ + s • (rankOneCLM v).toLinearMap) L_U 0)
      (Real.pi * ∑' y : L_U, (inner ℝ (Ring.inverse A₀ v) (y : U)) ^ 2 * gaussWeight A₀ (y : U)) (0 : ℝ) := by
    simpa [gaussSumLattice, H_U] using htsum_deriv
  exact ⟨δ, hδ, hAt, htsum_deriv'⟩

/-- **LRR Lemma 3.4**: Given a discrete full-rank lattice `L ⊆ E` (`1 ≤ finrank ℝ E`) with
`latticeDet L ≤ 1`, there exists a nonzero rational subspace `U` of `L` and an SPD operator
`A_U : U →ₗ[ℝ] U` such that `L_U := L.comap (U.subtype.restrictScalars ℤ)` satisfies the
variance lower bound with curvature `2 * π / e`. -/
theorem exists_optimal_spsd_operator (hn : 1 ≤ Module.finrank ℝ E)
    (L : Submodule ℤ E) [DiscreteTopology L]
    (hfull : latticeSpan L = ⊤) (hdet : latticeDet L ≤ 1) :
    ∃ (U : Submodule ℝ E) (A_U : U →ₗ[ℝ] U),
      1 ≤ Module.finrank ℝ U ∧
      IsRationalSubspace L U ∧
      IsSPD A_U ∧
      ∀ v : U,
        (1 / (2 * Real.pi * Real.exp 1)) * ‖v‖ ^ 2 ≤
          (∑' l : L.comap (U.subtype.restrictScalars ℤ),
            (inner ℝ (Ring.inverse A_U v) (l : U)) ^ 2 * gaussWeight A_U (l : U)) /
          gaussSumLattice A_U (L.comap (U.subtype.restrictScalars ℤ)) 0 := by
  obtain ⟨A, hA_spsd, hAtr, hA_gt, hAmax⟩ := exists_global_max_spsd hn L hfull hdet
  let U := LinearMap.range A.toLinearMap
  let A_U := restrictToRange hA_spsd
  have hA_U : IsSPD A_U := restrictToRange_isSPD hA_spsd
  let L_U : Submodule ℤ U := L.comap (U.subtype.restrictScalars ℤ)
  have : DiscreteTopology L_U := discreteTopology_comap_subtype L U
  have hU_ne : U ≠ ⊥ := by
    intro hbot
    have hA0 : A.toLinearMap = 0 := LinearMap.range_eq_bot.mp hbot
    rw [hA0, map_zero] at hAtr
    exact lt_irrefl 0 hAtr
  have hU_dim : 1 ≤ Module.finrank ℝ U := by
    have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU_ne
    exact Module.finrank_pos
  have hvar : ∀ v : U,
      (1 / (2 * Real.pi * Real.exp 1)) * ‖v‖ ^ 2 ≤
        (∑' l : L_U, (inner ℝ (Ring.inverse A_U v) (l : U)) ^ 2 * gaussWeight A_U (l : U)) /
          gaussSumLattice A_U L_U 0 := by
    intro v
    obtain ⟨δ₁, hδ₁, hAt_spd, hsum_deriv⟩ := gaussSum_perturb_hasDerivAt L_U hA_U v
    let H : E →L[ℝ] E := rankOneCLM (v : E)
    let δ : ℝ := min δ₁ (LinearMap.trace ℝ E A.toLinearMap / (2 * (‖v‖ ^ 2 + 1)))
    have hδ : 0 < δ := by positivity
    have hAt_range_spsd : ∀ s ∈ Set.Ioo (-δ) δ,
        IsSPSD (A + s • H).toLinearMap ∧
        0 < LinearMap.trace ℝ E (A + s • H).toLinearMap ∧
        LinearMap.range (A + s • H).toLinearMap = U := by
      intro s hs
      have hs1 : s ∈ Set.Ioo (-δ₁) δ₁ :=
        ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1,
         lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
      have hAs_spd := hAt_spd s hs1
      have hH_sym : H.toLinearMap.IsSymmetric := rankOneCLM_isSymmetric (v : E)
      have hAs_sym : (A + s • H).toLinearMap.IsSymmetric := by
        refine hA_spsd.1.add fun x y => ?_
        change inner ℝ (s • H.toLinearMap x) y = inner ℝ x (s • H.toLinearMap y)
        simp only [real_inner_smul_left, real_inner_smul_right, hH_sym x y]
      have hH_U : ∀ u : U, (H (u : E)) = ((rankOneCLM v u : U) : E) := fun u => by
        change inner ℝ (v : E) (u : E) • (v : E) = (inner ℝ v u • v : U).1
        rfl
      have hAs_nn : ∀ x : E, 0 ≤ inner ℝ x ((A + s • H) x) := by
        intro x
        let xU : U := ⟨U.starProjection x, U.starProjection_apply_mem x⟩
        let xp : E := x - U.starProjection x
        have hxp_orth : xp ∈ Uᗮ := by
          rw [Submodule.mem_orthogonal]
          intro u hu
          rw [real_inner_comm]
          exact U.starProjection_inner_eq_zero x u hu
        have hxp_ker : A xp = 0 := by
          change xp ∈ LinearMap.ker A.toLinearMap
          rwa [hA_spsd.ker_eq_orthogonal_range]
        have hH_xp : H xp = 0 := by
          change inner ℝ (v : E) xp • (v : E) = 0
          have h0 : inner ℝ (v : E) xp = 0 :=
            (Submodule.mem_orthogonal U xp).mp hxp_orth (v : E) v.2
          rw [h0, zero_smul]
        have hx_eq : x = (xU : E) + xp := by simp [xU, xp]
        have hAx_mem : (A + s • H) x = (((A_U + s • (rankOneCLM v).toLinearMap) xU : U) : E) := by
          have h1 : (A + s • H) x = A (xU : E) + s • H (xU : E) := by
            nth_rw 1 [hx_eq]
            simp only [add_apply, smul_apply, map_add, hxp_ker, hH_xp, smul_zero, add_zero]
          rw [h1, hH_U xU]
          rfl
        have hinner_eq : inner ℝ x ((A + s • H) x) =
            inner ℝ xU ((A_U + s • (rankOneCLM v).toLinearMap) xU) := by
          rw [hAx_mem]
          nth_rw 1 [hx_eq]
          rw [inner_add_left]
          have h0 : inner ℝ xp ((((A_U + s • (rankOneCLM v).toLinearMap) xU : U) : E)) = 0 := by
            rw [real_inner_comm]
            exact (Submodule.mem_orthogonal U xp).mp hxp_orth _
              ((A_U + s • (rankOneCLM v).toLinearMap) xU).2
          rw [h0, add_zero]
          rfl
        rw [hinner_eq]
        exact hAs_spd.isSPSD.2 xU
      have hAs_tr : 0 < LinearMap.trace ℝ E (A + s • H).toLinearMap := by
        have htr_eq : LinearMap.trace ℝ E (A + s • H).toLinearMap =
            LinearMap.trace ℝ E A.toLinearMap + s * ‖v‖ ^ 2 := by
          change LinearMap.trace ℝ E (A.toLinearMap + s • H.toLinearMap) = _
          rw [map_add, map_smul, smul_eq_mul, rankOneCLM_trace (v : E)]
          rfl
        have hs_abs : |s| < LinearMap.trace ℝ E A.toLinearMap / (2 * (‖v‖ ^ 2 + 1)) := by
          exact abs_lt.mpr ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1,
            lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
        have hmul_lt : |s| * ‖v‖ ^ 2 < LinearMap.trace ℝ E A.toLinearMap / 2 := by
          have h1 : |s| * ‖v‖ ^ 2 ≤ |s| * (‖v‖ ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          have h2 : |s| * (‖v‖ ^ 2 + 1) < LinearMap.trace ℝ E A.toLinearMap / 2 := by
            rw [lt_div_iff₀ (by positivity)] at hs_abs
            linarith
          exact lt_of_le_of_lt h1 h2
        have habs_s : |s * ‖v‖ ^ 2| = |s| * ‖v‖ ^ 2 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
        rw [htr_eq]
        linarith [neg_abs_le (s * ‖v‖ ^ 2), habs_s]
      have hAs_range : LinearMap.range (A + s • H).toLinearMap = U := by
        apply le_antisymm
        · rintro y ⟨x, rfl⟩
          change A x + s • (inner ℝ (v : E) x • (v : E)) ∈ U
          exact U.add_mem (LinearMap.mem_range_self A.toLinearMap x) (U.smul_mem _ (U.smul_mem _ v.2))
        · intro y hy
          let yU : U := ⟨y, hy⟩
          let wU : U := Ring.inverse (A_U + s • (rankOneCLM v).toLinearMap) yU
          refine ⟨(wU : E), ?_⟩
          have h1 : (A + s • H).toLinearMap (wU : E) =
              (((A_U + s • (rankOneCLM v).toLinearMap) wU : U) : E) := by
            change A (wU : E) + s • H (wU : E) = (A_U wU : E) + s • ((rankOneCLM v wU : U) : E)
            rw [hH_U wU]; rfl
          rw [h1, hAs_spd.apply_inv_self yU]
      exact ⟨⟨hAs_sym, hAs_nn⟩, hAs_tr, hAs_range⟩
    have hsum_eq : ∀ s ∈ Set.Ioo (-δ) δ,
        extGaussSum (A + s • H).toLinearMap L =
          gaussSumLattice (A_U + s • (rankOneCLM v).toLinearMap) L_U 0 := by
      intro s hs
      have hAt_props := hAt_range_spsd s hs
      have hs1 : s ∈ Set.Ioo (-δ₁) δ₁ :=
        ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1,
         lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
      have hAs_spd := hAt_spd s hs1
      rw [extGaussSum_eq_gaussSumLattice_range L hAt_props.1]
      let eR : LinearMap.range (A + s • H).toLinearMap ≃ₗ[ℝ] U :=
        LinearEquiv.ofEq _ _ hAt_props.2.2
      let eL : L.comap ((LinearMap.range (A + s • H).toLinearMap).subtype.restrictScalars ℤ) ≃ L_U :=
        { toFun := fun y => ⟨eR y.1, y.2⟩
          invFun := fun y => ⟨eR.symm y.1, y.2⟩
          left_inv := fun y => Subtype.ext (eR.symm_apply_apply y.1)
          right_inv := fun y => Subtype.ext (eR.apply_symm_apply y.1) }
      unfold gaussSumLattice
      rw [← eL.tsum_eq]
      congr 1 with y
      unfold gaussWeight
      congr 2
      have hinj : Function.Injective (A_U + s • (rankOneCLM v).toLinearMap) := hAs_spd.injective
      have h1 : (A_U + s • (rankOneCLM v).toLinearMap)
          (eR (Ring.inverse (restrictToRange hAt_props.1) ⟨y.1.1, y.1.2⟩)) = eR y.1 := by
        have hR : (restrictToRange hAt_props.1)
            (Ring.inverse (restrictToRange hAt_props.1) ⟨y.1.1, y.1.2⟩) = ⟨y.1.1, y.1.2⟩ :=
          (restrictToRange_isSPD hAt_props.1).apply_inv_self _
        apply Subtype.ext
        have hR_val := congrArg Subtype.val hR
        change A _ + s • H _ = (y.1 : E) at hR_val
        have h_app : ∀ u : LinearMap.range (A + s • H).toLinearMap,
            ((A_U + s • (rankOneCLM v).toLinearMap) (eR u) : E) = A (u : E) + s • H (u : E) := by
          intro u
          change A (u : E) + s • (inner ℝ (v : E) (u : E) • (v : E)) = A (u : E) + s • H (u : E)
          rfl
        rw [h_app]
        exact hR_val
      have h2 := hAs_spd.apply_inv_self (eR y.1)
      have hinv_eq : eR (Ring.inverse (restrictToRange hAt_props.1) ⟨y.1.1, y.1.2⟩) =
          Ring.inverse (A_U + s • (rankOneCLM v).toLinearMap) (eR y.1) :=
        hinj (h1.trans h2.symm)
      rw [zero_add, zero_add]
      change inner ℝ (y.1 : E) ((Ring.inverse (restrictToRange hAt_props.1) y.1 : _).1) =
        inner ℝ ((eR y.1 : U) : E)
          ((Ring.inverse (A_U + s • (rankOneCLM v).toLinearMap) (eR y.1) : U) : E)
      rw [← hinv_eq]
      rfl
    have hlocal_max : IsLocalMax (fun s : ℝ => phiPotential L (A + s • H)) 0 := by
      rw [IsLocalMax, IsMaxFilter]
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, hδ⟩ : (0 : ℝ) ∈ Set.Ioo (-δ) δ)] with s hs
      have hprops := hAt_range_spsd s hs
      simpa using hAmax (A + s • H) hprops.1 hprops.2.1
    have h_rho_deriv : HasDerivAt (fun s : ℝ => extGaussSum (A + s • H).toLinearMap L)
        (Real.pi * ∑' l : L_U, (inner ℝ (Ring.inverse A_U v) (l : U)) ^ 2 * gaussWeight A_U (l : U)) 0 := by
      refine hsum_deriv.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, hδ⟩ : (0 : ℝ) ∈ Set.Ioo (-δ) δ)] with s hs
      exact hsum_eq s hs
    have h_tr_deriv : HasDerivAt (fun s : ℝ => LinearMap.trace ℝ E (A + s • H).toLinearMap)
        (‖v‖ ^ 2) 0 := by
      have hpoly : (fun s : ℝ => LinearMap.trace ℝ E (A + s • H).toLinearMap) =
          fun s : ℝ => LinearMap.trace ℝ E A.toLinearMap + ‖v‖ ^ 2 * s := by
        ext s
        change LinearMap.trace ℝ E (A.toLinearMap + s • H.toLinearMap) = _
        rw [map_add, map_smul, smul_eq_mul, rankOneCLM_trace (v : E), mul_comm]
        rfl
      rw [hpoly]
      refine ((hasDerivAt_const (0 : ℝ) _).add ((hasDerivAt_id (0 : ℝ)).const_mul (‖v‖ ^ 2))).congr_deriv ?_
      ring
    have h_sum0_eq : extGaussSum A.toLinearMap L = gaussSumLattice A_U L_U 0 := by
      simpa using hsum_eq 0 ⟨by linarith, hδ⟩
    have h_sum0_pos : 0 < extGaussSum A.toLinearMap L := by
      rw [h_sum0_eq]
      exact gaussSumLattice_pos L_U hA_U 0
    have h_rho0_ne : extGaussSum (A + (0 : ℝ) • H).toLinearMap L ≠ 0 := by
      simpa using h_sum0_pos.ne'
    have h_tr0_ne : LinearMap.trace ℝ E (A + (0 : ℝ) • H).toLinearMap ≠ 0 := by
      simpa using hAtr.ne'
    have h_log_deriv : HasDerivAt (fun s : ℝ => Real.log (extGaussSum (A + s • H).toLinearMap L))
        ((Real.pi * ∑' l : L_U, (inner ℝ (Ring.inverse A_U v) (l : U)) ^ 2 * gaussWeight A_U (l : U)) /
          gaussSumLattice A_U L_U 0) 0 := by
      have h := h_rho_deriv.log h_rho0_ne
      simpa [h_sum0_eq] using h
    have h_phi_deriv : HasDerivAt (fun s : ℝ => phiPotential L (A + s • H))
        (((Real.pi * ∑' l : L_U, (inner ℝ (Ring.inverse A_U v) (l : U)) ^ 2 * gaussWeight A_U (l : U)) /
            gaussSumLattice A_U L_U 0 * LinearMap.trace ℝ E A.toLinearMap -
          Real.log (extGaussSum A.toLinearMap L) * ‖v‖ ^ 2) /
          (LinearMap.trace ℝ E A.toLinearMap) ^ 2) 0 := by
      unfold phiPotential
      exact ((h_log_deriv.div h_tr_deriv h_tr0_ne).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
        (by simp only [zero_smul, add_zero])
    have hderiv_zero := hlocal_max.hasDerivAt_eq_zero h_phi_deriv
    have htr_sq_ne : (LinearMap.trace ℝ E A.toLinearMap) ^ 2 ≠ 0 := pow_ne_zero 2 hAtr.ne'
    have hnum_zero := (div_eq_zero_iff.mp hderiv_zero).resolve_right htr_sq_ne
    have h_opt_eq : Real.pi * (∑' l : L_U, (inner ℝ (Ring.inverse A_U v) (l : U)) ^ 2 *
          gaussWeight A_U (l : U)) / gaussSumLattice A_U L_U 0 =
        phiPotential L A * ‖v‖ ^ 2 := by
      unfold phiPotential
      have h1 : (Real.pi * ∑' l : L_U, (inner ℝ (Ring.inverse A_U v) (l : U)) ^ 2 * gaussWeight A_U (l : U)) /
            gaussSumLattice A_U L_U 0 * LinearMap.trace ℝ E A.toLinearMap =
          Real.log (extGaussSum A.toLinearMap L) * ‖v‖ ^ 2 := by linarith
      calc Real.pi * (∑' l : L_U, (inner ℝ (Ring.inverse A_U v) (l : U)) ^ 2 *
              gaussWeight A_U (l : U)) / gaussSumLattice A_U L_U 0
          = ((Real.pi * ∑' l : L_U, (inner ℝ (Ring.inverse A_U v) (l : U)) ^ 2 * gaussWeight A_U (l : U)) /
              gaussSumLattice A_U L_U 0 * LinearMap.trace ℝ E A.toLinearMap) /
              LinearMap.trace ℝ E A.toLinearMap := by field_simp [hAtr.ne']
        _ = (Real.log (extGaussSum A.toLinearMap L) * ‖v‖ ^ 2) /
              LinearMap.trace ℝ E A.toLinearMap := by rw [h1]
        _ = (Real.log (extGaussSum A.toLinearMap L) / LinearMap.trace ℝ E A.toLinearMap) * ‖v‖ ^ 2 := by
            ring
    have h_lb1 : (1 / (2 * Real.exp 1)) * ‖v‖ ^ 2 ≤
        Real.pi * ((∑' l : L_U, (inner ℝ (Ring.inverse A_U v) (l : U)) ^ 2 *
          gaussWeight A_U (l : U)) / gaussSumLattice A_U L_U 0) := by
      rw [← mul_div_assoc, h_opt_eq]
      exact mul_le_mul_of_nonneg_right hA_gt.le (sq_nonneg _)
    calc (1 / (2 * Real.pi * Real.exp 1)) * ‖v‖ ^ 2
        = ((1 / (2 * Real.exp 1)) * ‖v‖ ^ 2) / Real.pi := by ring
      _ ≤ (Real.pi * ((∑' l : L_U, (inner ℝ (Ring.inverse A_U v) (l : U)) ^ 2 *
            gaussWeight A_U (l : U)) / gaussSumLattice A_U L_U 0)) / Real.pi :=
          div_le_div_of_nonneg_right h_lb1 Real.pi_pos.le
      _ = (∑' l : L_U, (inner ℝ (Ring.inverse A_U v) (l : U)) ^ 2 *
            gaussWeight A_U (l : U)) / gaussSumLattice A_U L_U 0 := by
          field_simp [Real.pi_pos.ne']
  have hU_rat : IsRationalSubspace L U := by
    unfold IsRationalSubspace
    let S : Submodule ℝ E := Submodule.span ℝ ((L ⊓ U.restrictScalars ℤ : Submodule ℤ E) : Set E)
    have hSU : S ≤ U := Submodule.span_le.mpr fun x hx => hx.2
    apply le_antisymm hSU
    intro x hxU
    let wE : E := x - S.starProjection x
    have hwE_U : wE ∈ U := U.sub_mem hxU (hSU (S.starProjection_apply_mem x))
    let w : U := ⟨wE, hwE_U⟩
    let v : U := A_U w
    have hvar_v := hvar v
    have hinv_v : Ring.inverse A_U v = w := hA_U.inv_apply_self w
    have hinner_zero : ∀ l : L_U, inner ℝ (Ring.inverse A_U v) (l : U) = 0 := by
      intro l
      rw [hinv_v]
      have hl_mem : (l.1 : E) ∈ S := Submodule.subset_span ⟨l.2, l.1.2⟩
      change inner ℝ (x - S.starProjection x) (l.1 : E) = 0
      exact S.starProjection_inner_eq_zero x (l.1 : E) hl_mem
    simp only [hinner_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      tsum_zero, zero_div] at hvar_v
    have hv_norm0 : ‖v‖ ^ 2 ≤ 0 := by
      have hcoef : 0 < 1 / (2 * Real.pi * Real.exp 1) := by positivity
      nlinarith
    have hv0 : v = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg v])
    have hw0 : w = 0 := by
      have := congrArg (fun u => Ring.inverse A_U u) hv0
      rwa [hinv_v, map_zero] at this
    have hx_eq : x = S.starProjection x := sub_eq_zero.mp (congrArg Subtype.val hw0)
    rw [hx_eq]
    exact S.starProjection_apply_mem x
  exact ⟨U, A_U, hU_dim, hU_rat, hA_U, hvar⟩

end OptimalSPSD

/-! ## Section 5: Induction on Dimension and Proof of Theorem 1.1 -/

section InductionAndLift

private lemma latticeDet_comap_subtype_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] (U : Submodule ℝ E) :
    latticeDet (L.comap (U.subtype.restrictScalars ℤ)) =
      latticeDet (L ⊓ U.restrictScalars ℤ) := by
  let LU_sub : Submodule ℤ U := L.comap (U.subtype.restrictScalars ℤ)
  let LU_amb : Submodule ℤ E := L ⊓ U.restrictScalars ℤ
  have : DiscreteTopology LU_sub := discreteTopology_comap_subtype L U
  have : DiscreteTopology LU_amb := discreteTopology_of_le inf_le_left
  obtain ⟨b⟩ := discrete_exists_zBasis LU_sub
  let e : LU_sub ≃ₗ[ℤ] LU_amb :=
    { toFun := fun x => ⟨(x.1 : E), x.2, x.1.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨⟨y.1, y.2.2⟩, y.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let b' : Module.Basis (Fin (latticeRank LU_sub)) ℤ LU_amb := b.map e
  rw [latticeDet_eq_of_basis b, latticeDet_eq_of_basis_card b']
  congr 2

private lemma discreteTopology_map_subtype {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Submodule ℝ E) (Γ : Submodule ℤ U) [DiscreteTopology Γ] :
    DiscreteTopology (Γ.map (U.subtype.restrictScalars ℤ)) := by
  let φ : Γ.map (U.subtype.restrictScalars ℤ) → Γ := fun x =>
    ⟨⟨x.1, by
      rcases x.2 with ⟨y, _, hyx⟩
      exact hyx ▸ y.2⟩, by
      rcases x.2 with ⟨y, hy, hyx⟩
      have : (⟨x.1, by rcases x.2 with ⟨z, _, hzx⟩; exact hzx ▸ z.2⟩ : U) = y :=
        Subtype.ext hyx.symm
      rwa [this]⟩
  have hcont : Continuous φ :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtypeVal _) _
  have hinj : Function.Injective φ := fun x y hxy =>
    Subtype.ext (congrArg (fun z : Γ => ((z.1 : U) : E)) hxy)
  exact DiscreteTopology.of_continuous_injective hcont hinj

private lemma latticeDet_map_subtype_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Submodule ℝ E) (Γ : Submodule ℤ U) [DiscreteTopology Γ] :
    latticeDet (Γ.map (U.subtype.restrictScalars ℤ)) = latticeDet Γ := by
  let Γ_E : Submodule ℤ E := Γ.map (U.subtype.restrictScalars ℤ)
  have : DiscreteTopology Γ_E := discreteTopology_map_subtype U Γ
  obtain ⟨b⟩ := discrete_exists_zBasis Γ
  let e : Γ ≃ₗ[ℤ] Γ_E :=
    { toFun := fun x => ⟨(x.1 : E), ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y =>
        ⟨⟨y.1, by rcases y.2 with ⟨z, _, hzy⟩; exact hzy ▸ z.2⟩, by
          rcases y.2 with ⟨z, hz, hzy⟩
          have : (⟨y.1, by rcases y.2 with ⟨w, _, hwy⟩; exact hwy ▸ w.2⟩ : U) = z :=
            Subtype.ext hzy.symm
          rwa [this]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let b' : Module.Basis (Fin (latticeRank Γ)) ℤ Γ_E := b.map e
  rw [latticeDet_eq_of_basis b, latticeDet_eq_of_basis_card b']
  congr 2

private lemma latticeSpan_comap_subtype_eq_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : Submodule ℤ E) (U : Submodule ℝ E)
    (hspan : Submodule.span ℝ ((L ⊓ U.restrictScalars ℤ : Submodule ℤ E) : Set E) = U) :
    latticeSpan (L.comap (U.subtype.restrictScalars ℤ)) = ⊤ := by
  rw [eq_top_iff]
  intro u _
  have hu : (u : E) ∈ Submodule.span ℝ ((L ⊓ U.restrictScalars ℤ : Submodule ℤ E) : Set E) := by
    rw [hspan]; exact u.2
  have himg : Submodule.map U.subtype (latticeSpan (L.comap (U.subtype.restrictScalars ℤ))) =
      Submodule.span ℝ ((L ⊓ U.restrictScalars ℤ : Submodule ℤ E) : Set E) := by
    rw [latticeSpan, Submodule.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_comap, LinearMap.coe_restrictScalars,
      Submodule.coe_subtype, Submodule.mem_inf, Submodule.restrictScalars_mem]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.2⟩
    · rintro ⟨hxL, hxU⟩; exact ⟨⟨x, hxU⟩, hxL, rfl⟩
  rw [← himg] at hu
  rcases hu with ⟨v, hv, hvu⟩
  have : u = v := Subtype.ext hvu.symm
  rwa [this]

private lemma projLattice_comap_weaklyStable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] (hfull : latticeSpan L = ⊤)
    (hws : IsWeaklyStable (dualLattice L))
    (U : Submodule ℝ E) (hU : IsRationalSubspace L U) :
    IsWeaklyStable (dualLattice ((projLattice L U).comap (Uᗮ.subtype.restrictScalars ℤ))) := by
  let LP := projLattice L U
  let L_P : Submodule ℤ Uᗮ := LP.comap (Uᗮ.subtype.restrictScalars ℤ)
  have : DiscreteTopology LP := projLattice_discrete_of_rational hU
  have : DiscreteTopology L_P := discreteTopology_comap_subtype LP Uᗮ
  have : DiscreteTopology (dualLattice L_P) := dualLattice_discrete L_P
  have hLP_span : latticeSpan LP = Uᗮ := by
    rw [latticeSpan_projLattice hU.le_latticeSpan, hfull, top_inf_eq]
  intro Γ hΓ_le hΓ_ne
  have : DiscreteTopology Γ := discreteTopology_of_le hΓ_le
  let Γ_E : Submodule ℤ E := Γ.map (Uᗮ.subtype.restrictScalars ℤ)
  have hΓE_ne : Γ_E ≠ ⊥ := by
    intro hbot
    apply hΓ_ne
    rw [eq_bot_iff]
    intro g hg
    have hgE : (g : E) ∈ Γ_E := ⟨g, hg, rfl⟩
    rw [hbot, Submodule.mem_bot] at hgE
    exact Subtype.ext hgE
  have hΓE_le : Γ_E ≤ dualLattice L := by
    intro y hy
    rcases hy with ⟨g, hg, rfl⟩
    have hg_dual : g ∈ dualLattice L_P := hΓ_le hg
    have hg_proj : (g : E) ∈ dualLattice LP := by
      refine ⟨?_, fun w hw => ?_⟩
      · rw [hLP_span]; exact g.2
      · have hwU : w ∈ Uᗮ := by
          rcases hw with ⟨x, _, rfl⟩
          exact Submodule.starProjection_apply_mem Uᗮ x
        have hwLP : (⟨w, hwU⟩ : Uᗮ) ∈ L_P := hw
        obtain ⟨z, hz⟩ := hg_dual.2 ⟨w, hwU⟩ hwLP
        exact ⟨z, hz⟩
    rw [dualLattice_projLattice_eq hU] at hg_proj
    exact hg_proj.1
  rw [← latticeDet_map_subtype_eq Uᗮ Γ]
  exact hws Γ_E hΓE_le hΓE_ne

private lemma latticeDet_le_one_of_weaklyStable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hn : 1 ≤ Module.finrank ℝ E)
    (L : Submodule ℤ E) [DiscreteTopology L] (hfull : latticeSpan L = ⊤)
    (hws : IsWeaklyStable (dualLattice L)) :
    latticeDet L ≤ 1 := by
  have : DiscreteTopology (dualLattice L) := dualLattice_discrete L
  have hD_ne : dualLattice L ≠ ⊥ := by
    intro hbot
    have hL_bot : L = ⊥ := by
      rw [← dualLattice_dualLattice L, hbot]
      ext x
      simp [dualLattice, latticeSpan]
      exact fun _ => ⟨0, by simp⟩
    have hspan_bot : latticeSpan L = ⊥ := by
      rw [hL_bot]; simp [latticeSpan]
    rw [hfull] at hspan_bot
    have hfin0 : Module.finrank ℝ E = 0 := by
      rw [← finrank_top ℝ E, hspan_bot, finrank_bot]
    omega
  have h1 : 1 ≤ latticeDet (dualLattice L) := hws (dualLattice L) le_rfl hD_ne
  rw [latticeDet_dualLattice L] at h1
  exact (one_le_inv₀ (latticeDet_pos L)).mp h1

private lemma gaussWeight_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →ₗ[ℝ] E) (x : E) :
    gaussWeight A (-x) = gaussWeight A x := by
  simp [gaussWeight]

private lemma gaussWeight_continuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) :
    Continuous (gaussWeight A) := by
  unfold gaussWeight
  refine Real.continuous_exp.comp (continuous_const.mul ?_)
  exact Continuous.inner continuous_id (LinearMap.continuous_of_finiteDimensional (Ring.inverse A))

private lemma combine_orthogonal_lift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L]
    (U : Submodule ℝ E) (hU_rat : IsRationalSubspace L U)
    (f_U : U → ℝ) (hfU_cont : Continuous f_U) (hfU_pos : ∀ u, 0 < f_U u)
    (hfU_even : ∀ u, f_U (-u) = f_U u)
    (hfU_conv : ConvexOn ℝ Set.univ
      (fun u => -Real.log (f_U u) - (Real.pi / Real.exp 1) * ‖u‖ ^ 2))
    (hfU_summ : ∀ u, Summable (fun l : L.comap (U.subtype.restrictScalars ℤ) => f_U (u + (l : U))))
    (hfU_sum : ∀ u, ∑' l : L.comap (U.subtype.restrictScalars ℤ), f_U (u + (l : U)) =
      (latticeDet (L.comap (U.subtype.restrictScalars ℤ)))⁻¹)
    (f_P : Uᗮ → ℝ) (hfP_cont : Continuous f_P) (hfP_pos : ∀ p, 0 < f_P p)
    (hfP_even : ∀ p, f_P (-p) = f_P p)
    (hfP_conv : ConvexOn ℝ Set.univ
      (fun p => -Real.log (f_P p) - (Real.pi / Real.exp 1) * ‖p‖ ^ 2))
    (hfP_summ : ∀ p, Summable
      (fun l : (projLattice L U).comap (Uᗮ.subtype.restrictScalars ℤ) => f_P (p + (l : Uᗮ))))
    (hfP_sum : ∀ p, ∑' l : (projLattice L U).comap (Uᗮ.subtype.restrictScalars ℤ),
      f_P (p + (l : Uᗮ)) =
        (latticeDet ((projLattice L U).comap (Uᗮ.subtype.restrictScalars ℤ)))⁻¹) :
    ∃ f : E → ℝ,
      Continuous f ∧
      (∀ x, 0 < f x) ∧
      (∀ x, f (-x) = f x) ∧
      ConvexOn ℝ Set.univ (fun x => -Real.log (f x) - (Real.pi / Real.exp 1) * ‖x‖ ^ 2) ∧
      (∀ x, Summable (fun l : L => f (x + (l : E)))) ∧
      (∀ x, ∑' l : L, f (x + (l : E)) = (latticeDet L)⁻¹) := by
  let LP := projLattice L U
  let L_U : Submodule ℤ U := L.comap (U.subtype.restrictScalars ℤ)
  let L_P : Submodule ℤ Uᗮ := LP.comap (Uᗮ.subtype.restrictScalars ℤ)
  have : DiscreteTopology LP := projLattice_discrete_of_rational hU_rat
  have : DiscreteTopology L_U := discreteTopology_comap_subtype L U
  have : DiscreteTopology L_P := discreteTopology_comap_subtype LP Uᗮ
  let πU : E →L[ℝ] U := U.orthogonalProjectionOnto
  let πP : E →L[ℝ] Uᗮ := Uᗮ.orthogonalProjectionOnto
  let f : E → ℝ := fun x => f_U (πU x) * f_P (πP x)
  have hf_cont : Continuous f := (hfU_cont.comp πU.continuous).mul (hfP_cont.comp πP.continuous)
  have hf_pos : ∀ x, 0 < f x := fun x => mul_pos (hfU_pos _) (hfP_pos _)
  have hf_even : ∀ x, f (-x) = f x := fun x => by simp only [f, map_neg, hfU_even, hfP_even]
  have hf_conv : ConvexOn ℝ Set.univ
      (fun x => -Real.log (f x) - (Real.pi / Real.exp 1) * ‖x‖ ^ 2) := by
    have heq : (fun x : E => -Real.log (f x) - (Real.pi / Real.exp 1) * ‖x‖ ^ 2) =
        (fun x : E => -Real.log (f_U (πU x)) - (Real.pi / Real.exp 1) * ‖πU x‖ ^ 2) +
        (fun x : E => -Real.log (f_P (πP x)) - (Real.pi / Real.exp 1) * ‖πP x‖ ^ 2) := by
      ext x
      have hdecomp : x = (πU x : E) + (πP x : E) :=
        (U.starProjection_add_starProjection_orthogonal x).symm
      have hinner : inner ℝ (πU x : E) (πP x : E) = 0 :=
        Submodule.inner_right_of_mem_orthogonal (πU x).2 (πP x).2
      have hnorm : ‖x‖ ^ 2 = ‖πU x‖ ^ 2 + ‖πP x‖ ^ 2 := by
        conv_lhs => rw [hdecomp]
        simp only [sq]
        exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner
      have hlog : Real.log (f x) = Real.log (f_U (πU x)) + Real.log (f_P (πP x)) :=
        Real.log_mul (hfU_pos _).ne' (hfP_pos _).ne'
      simp only [Pi.add_apply, hnorm, hlog]
      ring
    rw [heq]
    exact (hfU_conv.comp_linearMap πU.toLinearMap).add (hfP_conv.comp_linearMap πP.toLinearMap)
  have hs_lift : ∀ l₁ : L_P, ∃ y : L, πP (y : E) = l₁.1 := by
    intro l₁
    rcases l₁.2 with ⟨x, hxL, hx⟩
    exact ⟨⟨x, hxL⟩, Subtype.ext hx⟩
  let s : L_P → L := fun l₁ => (hs_lift l₁).choose
  have hs_spec : ∀ l₁ : L_P, πP (s l₁ : E) = l₁.1 := fun l₁ => (hs_lift l₁).choose_spec
  let eL_fun : L_P × L_U → L := fun p => s p.1 + ⟨(p.2.1 : E), p.2.2⟩
  have heL_inj : Function.Injective eL_fun := by
    rintro ⟨l₁, l₂⟩ ⟨l₁', l₂'⟩ heq
    have heqE : (s l₁ : E) + (l₂.1 : E) = (s l₁' : E) + (l₂'.1 : E) :=
      congrArg (fun z : L => (z : E)) heq
    have hP := congrArg πP heqE
    rw [map_add, map_add,
      Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero l₂.1.2,
      Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero l₂'.1.2,
      add_zero, add_zero, hs_spec, hs_spec] at hP
    have hl₁ : l₁ = l₁' := Subtype.ext hP
    subst hl₁
    exact Prod.ext rfl (Subtype.ext (Subtype.ext (add_left_cancel heqE)))
  have heL_surj : Function.Surjective eL_fun := by
    intro l
    let l₁ : L_P := ⟨πP (l : E), ⟨l.1, l.2, rfl⟩⟩
    let d : L := l - s l₁
    have hd_proj : πP (d : E) = 0 := by
      change πP ((l : E) - (s l₁ : E)) = 0
      rw [map_sub, hs_spec l₁]
      simp [l₁]
    have hd_U : (d : E) ∈ U := by
      have hdecomp : (d : E) = (πU (d : E) : E) + (πP (d : E) : E) :=
        (U.starProjection_add_starProjection_orthogonal (d : E)).symm
      rw [hd_proj, ZeroMemClass.coe_zero, add_zero] at hdecomp
      rw [hdecomp]
      exact (πU (d : E)).2
    let l₂ : L_U := ⟨⟨(d : E), hd_U⟩, d.2⟩
    refine ⟨(l₁, l₂), Subtype.ext ?_⟩
    change (s l₁ : E) + (l - s l₁ : L) = (l : E)
    simp
  let eL : L_P × L_U ≃ L := Equiv.ofBijective eL_fun ⟨heL_inj, heL_surj⟩
  have hfactor : ∀ (x : E) (p : L_P × L_U), f (x + (eL p : E)) =
      f_P (πP x + p.1.1) * f_U ((πU x + πU (s p.1 : E)) + p.2.1) := by
    rintro x ⟨l₁, l₂⟩
    have hl₂U : πU (l₂.1 : E) = l₂.1 :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self l₂.1
    have hl₂P : πP (l₂.1 : E) = 0 :=
      Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero l₂.1.2
    have hU_eq : πU (x + (eL (l₁, l₂) : E)) = (πU x + πU (s l₁ : E)) + l₂.1 := by
      change πU (x + ((s l₁ : E) + (l₂.1 : E))) = _
      rw [map_add, map_add, hl₂U, add_assoc]
    have hP_eq : πP (x + (eL (l₁, l₂) : E)) = πP x + l₁.1 := by
      change πP (x + ((s l₁ : E) + (l₂.1 : E))) = _
      rw [map_add, map_add, hl₂P, add_zero, hs_spec l₁]
    simp only [f, hU_eq, hP_eq]
    ring
  have h_row : ∀ (x : E) (l₁ : L_P), Summable (fun l₂ : L_U => f (x + (eL (l₁, l₂) : E))) := by
    intro x l₁
    have heq : (fun l₂ : L_U => f (x + (eL (l₁, l₂) : E))) =
        fun l₂ : L_U => f_P (πP x + l₁.1) * f_U ((πU x + πU (s l₁ : E)) + l₂.1) :=
      funext fun l₂ => hfactor x (l₁, l₂)
    rw [heq]
    exact (hfU_summ _).mul_left _
  have h_row_tsum : ∀ (x : E) (l₁ : L_P),
      ∑' l₂ : L_U, f (x + (eL (l₁, l₂) : E)) = f_P (πP x + l₁.1) * (latticeDet L_U)⁻¹ := by
    intro x l₁
    have heq : (fun l₂ : L_U => f (x + (eL (l₁, l₂) : E))) =
        fun l₂ : L_U => f_P (πP x + l₁.1) * f_U ((πU x + πU (s l₁ : E)) + l₂.1) :=
      funext fun l₂ => hfactor x (l₁, l₂)
    rw [heq, tsum_mul_left, hfU_sum]
  have h_prod : ∀ x : E, Summable (fun p : L_P × L_U => f (x + (eL p : E))) := by
    intro x
    have hnonneg : (0 : L_P × L_U → ℝ) ≤ fun p => f (x + (eL p : E)) :=
      fun p => (hf_pos _).le
    have h_outer : Summable (fun l₁ : L_P => ∑' l₂ : L_U, f (x + (eL (l₁, l₂) : E))) := by
      simp_rw [h_row_tsum x]
      exact (hfP_summ _).mul_right _
    exact (summable_prod_of_nonneg hnonneg).mpr ⟨h_row x, h_outer⟩
  refine ⟨f, hf_cont, hf_pos, hf_even, hf_conv,
    fun x => (eL.summable_iff (f := fun l : L => f (x + (l : E)))).mp (h_prod x), ?_⟩
  intro x
  rw [← eL.tsum_eq (fun l : L => f (x + (l : E))), (h_prod x).tsum_prod' (h_row x)]
  simp_rw [h_row_tsum x]
  rw [tsum_mul_right]
  have htsum_P : ∑' l₁ : L_P, f_P (πP x + l₁.1) = (latticeDet L_P)⁻¹ := hfP_sum (πP x)
  rw [htsum_P]
  have hLP_inf : LP ⊓ Uᗮ.restrictScalars ℤ = LP := by
    rw [inf_eq_left]
    rintro _ ⟨y, _, rfl⟩
    exact Submodule.starProjection_apply_mem Uᗮ y
  have hdet_mul : latticeDet L = latticeDet L_U * latticeDet L_P := by
    rw [latticeDet_comap_subtype_eq L U, latticeDet_comap_subtype_eq LP Uᗮ, hLP_inf]
    exact latticeDet_eq_mul_proj hU_rat
  rw [hdet_mul, mul_inv, mul_comm]

/-- Induction step on `Module.finrank ℝ E` establishing the periodic log-concave density
on any finite-dimensional real inner product space `E` of dimension `k ≥ 1`. -/
private lemma exists_logConcave_lift_aux.{u} :
    ∀ (k : ℕ), 1 ≤ k →
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    Module.finrank ℝ E = k →
    ∀ (L : Submodule ℤ E) [DiscreteTopology L],
    latticeSpan L = ⊤ →
    IsWeaklyStable (dualLattice L) →
    ∃ f : E → ℝ,
      Continuous f ∧
      (∀ x, 0 < f x) ∧
      (∀ x, f (-x) = f x) ∧
      ConvexOn ℝ Set.univ (fun x => -Real.log (f x) - (Real.pi / Real.exp 1) * ‖x‖ ^ 2) ∧
      (∀ x, Summable (fun l : L => f (x + (l : E)))) ∧
      (∀ x, ∑' l : L, f (x + (l : E)) = (latticeDet L)⁻¹) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk E _ _ _ hdim L _ hfull hws
    have hdet_le : latticeDet L ≤ 1 :=
      latticeDet_le_one_of_weaklyStable (hdim ▸ hk) L hfull hws
    obtain ⟨U, A_U, hU_dim, hU_rat, hA_U, hvar⟩ :=
      exists_optimal_spsd_operator (hdim ▸ hk) L hfull hdet_le
    let L_U : Submodule ℤ U := L.comap (U.subtype.restrictScalars ℤ)
    have : DiscreteTopology L_U := discreteTopology_comap_subtype L U
    have hLU_det_pos : 0 < latticeDet L_U := latticeDet_pos L_U
    let f_U : U → ℝ := fun u =>
      (latticeDet L_U)⁻¹ * gaussWeight A_U u / gaussSumLattice A_U L_U u
    have hfU_cont : Continuous f_U := by
      exact (continuous_const.mul (gaussWeight_continuous A_U)).div
        (gaussSumLattice_continuous L_U hA_U) (fun u => (gaussSumLattice_pos L_U hA_U u).ne')
    have hfU_pos : ∀ u, 0 < f_U u := fun u =>
      div_pos (mul_pos (inv_pos.mpr hLU_det_pos) (gaussWeight_pos A_U u))
        (gaussSumLattice_pos L_U hA_U u)
    have hfU_even : ∀ u, f_U (-u) = f_U u := fun u => by
      simp only [f_U, gaussWeight_neg, gaussSumLattice_neg L_U A_U u]
    have hfU_conv : ConvexOn ℝ Set.univ
        (fun u => -Real.log (f_U u) - (Real.pi / Real.exp 1) * ‖u‖ ^ 2) := by
      have hα : (2 * Real.pi / Real.exp 1) / 2 = Real.pi / Real.exp 1 := by ring
      have hc_pos : (0 : ℝ) < (latticeDet L_U)⁻¹ := inv_pos.mpr hLU_det_pos
      have hvar' : ∀ v : U, ((2 * Real.pi / Real.exp 1) / (4 * Real.pi ^ 2)) * ‖v‖ ^ 2 ≤
          (∑' l : L_U, (inner ℝ (Ring.inverse A_U v) (l : U)) ^ 2 * gaussWeight A_U (l : U)) /
            gaussSumLattice A_U L_U 0 := by
        intro v
        have hcoeff : (2 * Real.pi / Real.exp 1) / (4 * Real.pi ^ 2) =
            1 / (2 * Real.pi * Real.exp 1) := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp
          ring
        rw [hcoeff]
        exact hvar v
      have hraw := convexOn_neg_log_density L_U hA_U hc_pos hvar'
      simpa only [hα] using hraw
    have hfU_summ : ∀ u : U, Summable (fun l : L_U => f_U (u + (l : U))) := by
      intro u
      have hg : Summable (fun l : L_U => gaussWeight A_U (u + (l : U))) :=
        summable_gaussWeight_lattice L_U hA_U.1 hA_U.2 u
      have heq : (fun l : L_U => f_U (u + (l : U))) =
          fun l : L_U => ((latticeDet L_U)⁻¹ / gaussSumLattice A_U L_U u) *
            gaussWeight A_U (u + (l : U)) := by
        ext l
        simp only [f_U, gaussSumLattice_add_mem L_U A_U u l]
        ring
      rw [heq]
      exact hg.mul_left _
    have hfU_sum : ∀ u : U, ∑' l : L_U, f_U (u + (l : U)) = (latticeDet L_U)⁻¹ := by
      intro u
      have heq : (fun l : L_U => f_U (u + (l : U))) =
          fun l : L_U => ((latticeDet L_U)⁻¹ / gaussSumLattice A_U L_U u) *
            gaussWeight A_U (u + (l : U)) := by
        ext l
        simp only [f_U, gaussSumLattice_add_mem L_U A_U u l]
        ring
      rw [heq, tsum_mul_left]
      have hgs : ∑' l : L_U, gaussWeight A_U (u + (l : U)) = gaussSumLattice A_U L_U u := rfl
      rw [hgs]
      have hne : gaussSumLattice A_U L_U u ≠ 0 := (gaussSumLattice_pos L_U hA_U u).ne'
      field_simp
    by_cases hU_top : U = ⊤
    · let e : E ≃ₗᵢ[ℝ] U :=
        { toLinearEquiv := (LinearEquiv.ofTop U hU_top).symm
          norm_map' := fun _ => rfl }
      have he_coe : ∀ x : E, (e x : E) = x := fun _ => rfl
      let eL : L ≃ L_U :=
        { toFun := fun l => ⟨e (l : E), by
            change ((e (l : E) : U) : E) ∈ L
            rw [he_coe]
            exact l.2⟩
          invFun := fun l => ⟨(l.1 : E), l.2⟩
          left_inv := fun l => Subtype.ext (he_coe l.1)
          right_inv := fun l => Subtype.ext (Subtype.ext (he_coe (l.1 : E))) }
      have hLU_det : latticeDet L_U = latticeDet L := by
        rw [latticeDet_comap_subtype_eq]
        have hinf : L ⊓ U.restrictScalars ℤ = L := by
          rw [hU_top]; exact inf_top_eq L
        rw [hinf]
      refine ⟨fun x => f_U (e x), hfU_cont.comp e.continuous, fun x => hfU_pos (e x),
        fun x => by simp [map_neg, hfU_even], ?_, ?_, ?_⟩
      · have heq : (fun x : E => -Real.log (f_U (e x)) - (Real.pi / Real.exp 1) * ‖x‖ ^ 2) =
            (fun u : U => -Real.log (f_U u) - (Real.pi / Real.exp 1) * ‖u‖ ^ 2) ∘
              e.toLinearMap := by
          ext x
          change -Real.log (f_U (e x)) - (Real.pi / Real.exp 1) * ‖x‖ ^ 2 =
            -Real.log (f_U (e x)) - (Real.pi / Real.exp 1) * ‖(e x : E)‖ ^ 2
          rw [he_coe]
        rw [heq]
        simpa using hfU_conv.comp_linearMap e.toLinearMap
      · intro x
        have heq : (fun l : L => f_U (e (x + (l : E)))) =
            fun l : L => f_U (e x + (eL l : U)) := by
          ext l; simp [map_add, eL]
        rw [heq]
        exact eL.summable_iff.mpr (hfU_summ (e x))
      · intro x
        have heq : (fun l : L => f_U (e (x + (l : E)))) =
            fun l : L => f_U (e x + (eL l : U)) := by
          ext l; simp [map_add, eL]
        rw [heq, eL.tsum_eq (fun l' : L_U => f_U (e x + (l' : U))), hfU_sum (e x), hLU_det]
    · have hdim_sum : Module.finrank ℝ U + Module.finrank ℝ Uᗮ = k := by
        rw [← hdim]
        exact U.finrank_add_finrank_orthogonal
      have hP_pos : 1 ≤ Module.finrank ℝ Uᗮ := by
        by_contra h0
        have h0' : Module.finrank ℝ Uᗮ = 0 := by omega
        have hP_bot : Uᗮ = ⊥ := Submodule.finrank_eq_zero.mp h0'
        apply hU_top
        rw [eq_top_iff]
        intro x _
        have hpx : Uᗮ.starProjection x = 0 := by
          have hmem : Uᗮ.starProjection x ∈ (⊥ : Submodule ℝ E) :=
            hP_bot ▸ Submodule.starProjection_apply_mem Uᗮ x
          exact (Submodule.mem_bot ℝ).mp hmem
        have hdecomp : x = U.starProjection x + Uᗮ.starProjection x :=
          (U.starProjection_add_starProjection_orthogonal x).symm
        rw [hpx, add_zero] at hdecomp
        rw [hdecomp]
        exact Submodule.starProjection_apply_mem U x
      have hP_lt : Module.finrank ℝ Uᗮ < k := by omega
      let LP := projLattice L U
      let L_P : Submodule ℤ Uᗮ := LP.comap (Uᗮ.subtype.restrictScalars ℤ)
      have : DiscreteTopology LP := projLattice_discrete_of_rational hU_rat
      have : DiscreteTopology L_P := discreteTopology_comap_subtype LP Uᗮ
      have hLP_span_amb : latticeSpan LP = Uᗮ := by
        rw [latticeSpan_projLattice hU_rat.le_latticeSpan, hfull, top_inf_eq]
      have hLP_inf : LP ⊓ Uᗮ.restrictScalars ℤ = LP := by
        rw [inf_eq_left]
        rintro _ ⟨x, _, rfl⟩
        exact Submodule.starProjection_apply_mem Uᗮ x
      have hLP_span : latticeSpan L_P = ⊤ :=
        latticeSpan_comap_subtype_eq_top LP Uᗮ (by
          change Submodule.span ℝ ((LP ⊓ Uᗮ.restrictScalars ℤ : Submodule ℤ E) : Set E) = Uᗮ
          rw [hLP_inf]
          exact hLP_span_amb)
      have hLP_ws : IsWeaklyStable (dualLattice L_P) :=
        projLattice_comap_weaklyStable L hfull hws U hU_rat
      obtain ⟨f_P, hfP_cont, hfP_pos, hfP_even, hfP_conv, hfP_summ, hfP_sum⟩ :=
        ih (Module.finrank ℝ Uᗮ) hP_lt hP_pos rfl L_P hLP_span hLP_ws
      exact combine_orthogonal_lift L U hU_rat
        f_U hfU_cont hfU_pos hfU_even hfU_conv hfU_summ hfU_sum
        f_P hfP_cont hfP_pos hfP_even hfP_conv hfP_summ hfP_sum

/-- Any continuous nonnegative density `f` on `EuclideanSpace ℝ (Fin n)` whose lattice
translates sum everywhere to `(latticeDet L)⁻¹` integrates to `1` over `ℝ^n`. -/
private lemma integral_eq_one_of_lattice_sum {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    (hfull : latticeSpan L = ⊤)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf_cont : Continuous f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_summ : ∀ x, Summable (fun l : L => f (x + (l : EuclideanSpace ℝ (Fin n)))))
    (hf_sum : ∀ x, ∑' l : L, f (x + (l : EuclideanSpace ℝ (Fin n))) = (latticeDet L)⁻¹) :
    ∫ x, f x = 1 := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨bL⟩ := discrete_exists_zBasis L
  have hrk : latticeRank L = n := by
    rw [latticeRank, hfull, finrank_top, finrank_euclideanSpace_fin]
  let bL' : Module.Basis (Fin n) ℤ L := bL.reindex (Fin.castOrderIso hrk).toEquiv
  let bR : Module.Basis (Fin n) ℝ E :=
    ((zBasisToRealBasis bL).map (LinearEquiv.ofTop (latticeSpan L) hfull)).reindex
      (Fin.castOrderIso hrk).toEquiv
  have hbR_coe : ∀ i : Fin n, (bR i : E) = (bL' i : E) := fun i => by
    simp [bR, bL', zBasisToRealBasis_coe]
  let Γ : Submodule ℤ E := Submodule.span ℤ (Set.range ⇑bR)
  have hΓ_eq : Γ = L := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      rw [hbR_coe]
      exact (bL' i).2
    · intro x hx
      let lx : L := ⟨x, hx⟩
      have hx_rep : lx = ∑ i : Fin n, bL'.repr lx i • bL' i := (bL'.sum_repr lx).symm
      have hxE : x = ∑ i : Fin n, bL'.repr lx i • (bR i : E) := by
        have h := congrArg (fun z : L => (z : E)) hx_rep
        simp only [Submodule.coe_sum, SetLike.val_smul] at h
        simpa only [hbR_coe] using h
      rw [hxE]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let eΓL : Γ ≃ L := Equiv.subtypeEquivRight (fun x => by rw [hΓ_eq])
  let F := ZSpan.fundamentalDomain bR
  have hfd : MeasureTheory.IsAddFundamentalDomain Γ F MeasureTheory.volume :=
    ZSpan.isAddFundamentalDomain bR MeasureTheory.volume
  have : MeasureTheory.VAddInvariantMeasure (↥Γ) E MeasureTheory.volume :=
    ⟨fun c _ hs => (MeasureTheory.measurePreserving_add_left MeasureTheory.volume (c : E)).measure_preimage
      hs.nullMeasurableSet⟩
  have h_lint : ∫⁻ x : E, ENNReal.ofReal (f x) =
      ∑' g : Γ, ∫⁻ x in F, ENNReal.ofReal (f (x + (g : E))) := by
    have h1 := hfd.lintegral_eq_tsum'' (fun x : E => ENNReal.ofReal (f x))
    refine h1.trans (tsum_congr fun g => MeasureTheory.setLIntegral_congr_fun
      (ZSpan.fundamentalDomain_measurableSet bR) (fun x _ => ?_))
    change ENNReal.ofReal (f ((g : E) + x)) = ENNReal.ofReal (f (x + (g : E)))
    rw [add_comm]
  have h_meas : ∀ g : Γ, AEMeasurable (fun x : E => ENNReal.ofReal (f (x + (g : E))))
      (MeasureTheory.volume.restrict F) := fun g =>
    (ENNReal.continuous_ofReal.comp (hf_cont.comp (continuous_id.add continuous_const))).aemeasurable
  have h_tsum_lint : ∫⁻ x : E, ENNReal.ofReal (f x) =
      ∫⁻ x in F, ENNReal.ofReal ((latticeDet L)⁻¹) := by
    rw [h_lint, ← MeasureTheory.lintegral_tsum h_meas]
    refine MeasureTheory.setLIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet bR)
      (fun x _ => ?_)
    have hsummΓ : Summable (fun g : Γ => f (x + (g : E))) :=
      eΓL.summable_iff.mpr (hf_summ x)
    have htsum_eq : ∑' g : Γ, f (x + (g : E)) = ∑' l : L, f (x + (l : E)) :=
      eΓL.tsum_eq (fun l : L => f (x + (l : E)))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun g => hf_nonneg _) hsummΓ, htsum_eq, hf_sum x]
  have hvol_F : MeasureTheory.volume F = ENNReal.ofReal (latticeDet L) := by
    let eE : E ≃ₗ[ℝ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
    let b₀ : Module.Basis (Fin n) ℝ (Fin n → ℝ) := bR.map eE
    have hpre : (WithLp.toLp 2) ⁻¹' F = ZSpan.fundamentalDomain b₀ := by
      ext y
      simp only [Set.mem_preimage, F, ZSpan.mem_fundamentalDomain, b₀, Module.Basis.map_repr,
        LinearEquiv.trans_apply]
      rfl
    have hpres := (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
      (ZSpan.fundamentalDomain_measurableSet bR).nullMeasurableSet
    rw [hpre, ZSpan.volume_fundamentalDomain b₀] at hpres
    rw [← hpres]
    congr 1
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of ⇑b₀
    have hgram : Matrix.gram ℝ (fun i => (bL' i : E)) = M * M.transpose := by
      ext i j
      simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply,
        ← hbR_coe]
      change inner ℝ (bR i) (bR j) = ∑ k : Fin n, (eE (bR i) k) * (eE (bR j) k)
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (bR j).ofLp k * (bR i).ofLp k = (bR i).ofLp k * (bR j).ofLp k
      exact mul_comm _ _
    have hdet_gram : (Matrix.gram ℝ (fun i => (bL' i : E))).det = M.det ^ 2 := by
      rw [hgram, Matrix.det_mul, Matrix.det_transpose, sq]
    symm
    rw [latticeDet_eq_of_basis_card bL', hdet_gram, Real.sqrt_sq_eq_abs]
  have h_lint_one : ∫⁻ x : E, ENNReal.ofReal (f x) = 1 := by
    rw [h_tsum_lint, MeasureTheory.setLIntegral_const, hvol_F,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (latticeDet_pos L).le),
      inv_mul_cancel₀ (latticeDet_pos L).ne', ENNReal.ofReal_one]
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nonneg)
    hf_cont.aestronglyMeasurable, h_lint_one, ENNReal.toReal_one]

end InductionAndLift

/-- **LRR Theorem 1.1 (Existence of the log-concave lattice lift)** on `EuclideanSpace ℝ (Fin n)`:
If `L` is a full-rank discrete lattice in `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`) whose dual
`dualLattice L` is weakly stable, then there exists a continuous, strictly positive, even
density `f : EuclideanSpace ℝ (Fin n) → ℝ` that is `(2 * Real.pi / Real.exp 1)`-strongly
log-concave (i.e., `x ↦ -Real.log (f x) - (Real.pi / Real.exp 1) * ‖x‖ ^ 2` is convex on `Set.univ`),
integrates to `1`, and is uniform modulo `L`:
`∀ x, ∑' l : L, f (x + l) = (latticeDet L)⁻¹` (and `Summable (fun l : L => f (x + l))`). -/
theorem exists_logConcave_lift {n : ℕ} (hn : 1 ≤ n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    (hfull : latticeSpan L = ⊤) (hws : IsWeaklyStable (dualLattice L)) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous f ∧
      (∀ x, 0 < f x) ∧
      (∀ x, f (-x) = f x) ∧
      ConvexOn ℝ Set.univ (fun x => -Real.log (f x) - (Real.pi / Real.exp 1) * ‖x‖ ^ 2) ∧
      (∀ x, Summable (fun l : L => f (x + (l : EuclideanSpace ℝ (Fin n))))) ∧
      (∀ x, ∑' l : L, f (x + (l : EuclideanSpace ℝ (Fin n))) = (latticeDet L)⁻¹) ∧
      (∫ x, f x = 1) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  obtain ⟨f, hf_cont, hf_pos, hf_even, hf_conv, hf_summ, hf_sum⟩ :=
    exists_logConcave_lift_aux n hn hdim L hfull hws
  refine ⟨f, hf_cont, hf_pos, hf_even, hf_conv, hf_summ, hf_sum, ?_⟩
  exact integral_eq_one_of_lattice_sum L hfull f hf_cont (fun x => (hf_pos x).le) hf_summ hf_sum

end RystsovSubexponentialMortality
