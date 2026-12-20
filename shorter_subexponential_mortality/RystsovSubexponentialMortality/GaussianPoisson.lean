module

public import RystsovSubexponentialMortality.Defs
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.PSeries
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

set_option autoImplicit false

/-!
# Multidimensional Shifted Gaussian Poisson Summation and LRR Lemma 2.5

This file formalizes:
1. Gaussian weight and lattice sum definitions (`gaussWeight`, `gaussWeightMatrix`,
   `gaussWeightScale`, `latGaussSum`, `latGaussSumC`, `latDualGaussSumC`, `gaussSumLattice`,
   `gaussSumScaleLattice`).
2. Shifted 1D Gaussian Poisson summation (`poisson_gaussian_1d_phase`, `poisson_gaussian_1d`,
   `poisson_gaussian_1d_zero`, `poisson_gaussian_1d_le`).
3. Summability of multidimensional Gaussian lattice sums (including polynomial-weighted variants).
4. Shifted `n`-dimensional Gaussian Poisson summation (`poisson_gaussian_matrix`,
   `poisson_gaussian_matrix_zero`, `latGaussSum_le_zero`) by induction on `n` via Gram–Schmidt
   orthogonal row reduction (`InnerProductSpace.gramSchmidtOrthonormalBasis`).
5. LRR Lemma 2.5 (`lem:RhoBoundInTermsOfDet`): `rho_pos_gt_det_inv` and `rho_scale_le_max`.
6. Abstract finite-dimensional `[InnerProductSpace ℝ E]` lattice bridge (`poisson_gaussian_lattice`,
   `poisson_gaussian_lattice_real_zero`, `gaussSumScaleLattice_le_zero`,
   `rho_pos_gt_det_inv_lattice`, `rho_scale_le_max_lattice`, `summable_poly_mul_exp_neg_sq_lattice`,
   `summable_gaussWeight_lattice`).
-/

set_option autoImplicit false

namespace RystsovSubexponentialMortality

open scoped Real Topology FourierTransform RealInnerProductSpace BigOperators Matrix

/-! ## Section 1: Gaussian Weight and Lattice Sum Definitions -/

/-- Unnormalized Gaussian weight `ρ_A(x) = exp(-π ⟨x, A⁻¹ x⟩)` for an endomorphism
`A : E →ₗ[ℝ] E` (using `Ring.inverse A`). -/
noncomputable def gaussWeight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →ₗ[ℝ] E) (x : E) : ℝ :=
  Real.exp (-Real.pi * inner ℝ x (Ring.inverse A x))

/-- Unnormalized matrix Gaussian weight `ρ_A(x) = exp(-π ⟨x, A⁻¹ x⟩)` on `Fin n → ℝ`. -/
noncomputable def gaussWeightMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  Real.exp (-Real.pi * dotProduct x (A⁻¹.mulVec x))

/-- Scalar-width Gaussian weight `ρ_s(x) = exp(-π ‖x‖² / s²)`. -/
noncomputable def gaussWeightScale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : ℝ) (x : E) : ℝ :=
  Real.exp (-Real.pi * ‖x‖ ^ 2 / s ^ 2)

/-- Shifted lattice Gaussian sum `∑_{z ∈ ℤ^n} exp(-π ‖B(z + ξ)‖₂²)` in `ℝ`. -/
noncomputable def latGaussSum {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) : ℝ :=
  ∑' z : Fin n → ℤ,
    Real.exp (-Real.pi * ∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ) + ξ j) i) ^ 2)

/-- Shifted lattice Gaussian sum `∑_{z ∈ ℤ^n} exp(-π ‖B(z + ξ)‖₂²)` in `ℂ`. -/
noncomputable def latGaussSumC {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) : ℂ :=
  ∑' z : Fin n → ℤ,
    (Real.exp (-Real.pi * ∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ) + ξ j) i) ^ 2) : ℂ)

/-- Dual-lattice Fourier Gaussian sum
`∑_{w ∈ ℤ^n} exp(-π ‖B⁻ᵀ w‖₂²) * exp(2π i ⟨w, ξ⟩)` in `ℂ`. -/
noncomputable def latDualGaussSumC {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) : ℂ :=
  ∑' w : Fin n → ℤ,
    (Real.exp (-Real.pi * ∑ i : Fin n, (B⁻¹ᵀ.mulVec (fun j => (w j : ℝ)) i) ^ 2) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin n, (w j : ℝ) * ξ j)

/-- Shifted Gaussian sum `ρ_A(x + L)` over a `ℤ`-submodule `L ⊆ E`. -/
noncomputable def gaussSumLattice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →ₗ[ℝ] E) (L : Submodule ℤ E) (x : E) : ℝ :=
  ∑' y : L, gaussWeight A (x + (y : E))

/-- Shifted scalar-width Gaussian sum `ρ_s(x + L)` over `L ⊆ E`. -/
noncomputable def gaussSumScaleLattice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : ℝ) (L : Submodule ℤ E) (x : E) : ℝ :=
  ∑' y : L, gaussWeightScale s (x + (y : E))

lemma gaussWeight_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →ₗ[ℝ] E) (x : E) : 0 ≤ gaussWeight A x :=
  (Real.exp_pos _).le

lemma gaussWeight_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →ₗ[ℝ] E) (x : E) : 0 < gaussWeight A x :=
  Real.exp_pos _

lemma gaussWeightScale_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : ℝ) (x : E) : 0 ≤ gaussWeightScale s x :=
  (Real.exp_pos _).le

lemma gaussWeightScale_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : ℝ) (x : E) : 0 < gaussWeightScale s x :=
  Real.exp_pos _

lemma gaussWeight_smul_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : ℝ} (hs : s ≠ 0) (x : E) :
    gaussWeight ((s ^ 2) • (LinearMap.id : E →ₗ[ℝ] E)) x = gaussWeightScale s x := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  let u : (E →ₗ[ℝ] E)ˣ :=
    { val := (s ^ 2) • (LinearMap.id : E →ₗ[ℝ] E)
      inv := (s ^ 2)⁻¹ • (LinearMap.id : E →ₗ[ℝ] E)
      val_inv := by ext v; simp [smul_smul, hs2]
      inv_val := by ext v; simp [smul_smul, hs2] }
  have hinv : Ring.inverse ((s ^ 2) • (LinearMap.id : E →ₗ[ℝ] E)) =
      (s ^ 2)⁻¹ • (LinearMap.id : E →ₗ[ℝ] E) := by
    change Ring.inverse (u : E →ₗ[ℝ] E) = (u⁻¹ : (E →ₗ[ℝ] E)ˣ)
    exact Ring.inverse_unit u
  simp only [gaussWeight, gaussWeightScale, hinv, LinearMap.smul_apply, LinearMap.id_apply,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  congr 1
  ring

/-! ## Section 2: Shifted 1D Gaussian Poisson Summation -/

private lemma summable_exp_neg_quadratic_int {c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    Summable (fun z : ℤ => Real.exp (-c * ((z : ℝ) + ξ) ^ 2)) := by
  have hcomp : (fun x : ℝ => Real.exp (-c * (x + ξ) ^ 2)) =
      (fun x : ℝ => Real.exp (-c * x ^ 2 + (-2 * c * ξ) * x + (-c * ξ ^ 2))) := by
    ext x
    ring_nf
  have ho : (fun x : ℝ => Real.exp (-c * (x + ξ) ^ 2)) =O[Filter.cocompact ℝ]
      (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
    rw [hcomp]
    have h1 := cexp_neg_quadratic_isLittleO_abs_rpow_cocompact
      (a := (-c : ℂ)) (by simp [hc]) ((-2 * c * ξ : ℝ) : ℂ) (-2)
    have h2 := h1.isBigO.const_mul_left (Complex.exp ((-c * ξ ^ 2 : ℝ) : ℂ))
    rw [Asymptotics.isBigO_iff] at h2 ⊢
    rcases h2 with ⟨C, hC⟩
    refine ⟨C, hC.mono fun x hx => ?_⟩
    have hnorm : ‖Real.exp (-c * x ^ 2 + -2 * c * ξ * x + -c * ξ ^ 2)‖ =
        ‖Complex.exp ((-c * ξ ^ 2 : ℝ) : ℂ) *
          Complex.exp ((-c : ℂ) * (x : ℂ) ^ 2 + ((-2 * c * ξ : ℝ) : ℂ) * (x : ℂ))‖ := by
      rw [← Complex.exp_add]
      have harg : ((-c * ξ ^ 2 : ℝ) : ℂ) +
          ((-c : ℂ) * (x : ℂ) ^ 2 + ((-2 * c * ξ : ℝ) : ℂ) * (x : ℂ)) =
          ((-c * x ^ 2 + -2 * c * ξ * x + -c * ξ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg, Complex.norm_exp, Complex.ofReal_re, Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa only [hnorm] using hx
  exact summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    (ho.comp_tendsto Int.tendsto_coe_cofinite)

private lemma pow_mul_exp_neg_sq_le {c : ℝ} (hc : 0 < c) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ k * Real.exp (-c * t ^ 2) ≤ 1 + (k.factorial : ℝ) / c ^ k := by
  have h1 : (c * t ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * t ^ 2) :=
    Real.pow_div_factorial_le_exp _ (by positivity) k
  have hpow : t ^ (2 * k) * c ^ k / (k.factorial : ℝ) = (c * t ^ 2) ^ k / (k.factorial : ℝ) := by
    rw [mul_pow, pow_mul]; ring
  rw [← hpow] at h1
  have h2 : t ^ (2 * k) ≤ ((k.factorial : ℝ) / c ^ k) * Real.exp (c * t ^ 2) := by
    have hck : 0 < c ^ k := pow_pos hc k
    have hfac : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    calc t ^ (2 * k)
        = (k.factorial : ℝ) / c ^ k * (t ^ (2 * k) * c ^ k / (k.factorial : ℝ)) := by
          field_simp
      _ ≤ (k.factorial : ℝ) / c ^ k * Real.exp (c * t ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hbd : t ^ k ≤ 1 + t ^ (2 * k) := by
    rcases le_total t 1 with h | h
    · exact (pow_le_one₀ ht h).trans (le_add_of_nonneg_right (pow_nonneg ht _))
    · have hk : k ≤ 2 * k := by omega
      exact (pow_le_pow_right₀ h hk).trans (le_add_of_nonneg_left zero_le_one)
  have hexp : Real.exp (c * t ^ 2) * Real.exp (-c * t ^ 2) = 1 := by
    rw [← Real.exp_add]
    simp
  have hbd' : t ^ k ≤ 1 + (k.factorial : ℝ) / c ^ k * Real.exp (c * t ^ 2) := by
    linarith [hbd, h2]
  calc t ^ k * Real.exp (-c * t ^ 2)
      ≤ (1 + (k.factorial : ℝ) / c ^ k * Real.exp (c * t ^ 2)) * Real.exp (-c * t ^ 2) :=
        mul_le_mul_of_nonneg_right hbd' (Real.exp_pos _).le
    _ = Real.exp (-c * t ^ 2) + (k.factorial : ℝ) / c ^ k := by
        rw [add_mul, one_mul, mul_assoc, hexp, mul_one]
    _ ≤ 1 + (k.factorial : ℝ) / c ^ k := by
        gcongr
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])

private lemma norm_cexp_two_pi_I_mul_real (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ)).re = 0 := by
    have : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) =
        ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [hre, Real.exp_zero]

/-- Shifted 1D Gaussian Poisson summation with a Fourier-side phase `α`:
`∑_{z ∈ ℤ} exp(-π (a(z+ξ))²) exp(2π i α (z+ξ)) = (1/a) ∑_{w ∈ ℤ} exp(-π ((w-α)/a)²) exp(2π i w ξ)`. -/
theorem poisson_gaussian_1d_phase {a : ℝ} (ha : 0 < a) (ξ α : ℝ) :
    (∑' z : ℤ,
      (Real.exp (-Real.pi * (a * ((z : ℝ) + ξ)) ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * α * ((z : ℝ) + ξ))) =
    (1 / a : ℂ) * ∑' w : ℤ,
      (Real.exp (-Real.pi * (((w : ℝ) - α) / a) ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (w : ℝ) * ξ) := by
  let b : ℂ := ((a ^ 2 : ℝ) : ℂ)
  let c : ℂ := Complex.I * (α : ℂ)
  have hb : 0 < b.re := by
    change 0 < ((a ^ 2 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]
    exact pow_pos ha 2
  let f : ℝ → ℂ := fun y =>
    Complex.exp (-Real.pi * b * (y : ℂ) ^ 2 + 2 * Real.pi * c * (y : ℂ))
  have hFf : 𝓕 f = fun t : ℝ =>
      1 / b ^ (1 / 2 : ℂ) * Complex.exp (-Real.pi / b * ((t : ℂ) + Complex.I * c) ^ 2) :=
    fourier_gaussian_pi' hb c
  have f_bd : f =O[Filter.cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    refine (cexp_neg_quadratic_isLittleO_abs_rpow_cocompact ?_ (2 * Real.pi * c) (-2)).isBigO
    have hre : (-↑Real.pi * b).re = -(Real.pi * a ^ 2) := by
      have : -↑Real.pi * b = ((-(Real.pi * a ^ 2) : ℝ) : ℂ) := by
        simp only [b]; push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hre]
    linarith [mul_pos Real.pi_pos (pow_pos ha 2)]
  have Ff_bd : (𝓕 f) =O[Filter.cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    rw [hFf]
    have hrew : ∀ t : ℝ, -Real.pi / b * ((t : ℂ) + Complex.I * c) ^ 2 =
        -Real.pi / b * (t : ℂ) ^ 2 + (-2 * Real.pi * Complex.I * c) / b * (t : ℂ) +
          Real.pi * c ^ 2 / b := by
      intro t; ring_nf; rw [Complex.I_sq]; ring
    simp_rw [hrew]
    conv => enter [2, t]; rw [Complex.exp_add, ← mul_assoc _ _ (Complex.exp _), mul_comm]
    have hbdiv : (-Real.pi / b).re < 0 := by
      have : (-↑Real.pi / b) = ((-(Real.pi / a ^ 2) : ℝ) : ℂ) := by
        simp only [b]; push_cast; ring
      rw [this, Complex.ofReal_re]
      linarith [div_pos Real.pi_pos (pow_pos ha 2)]
    exact ((cexp_neg_quadratic_isLittleO_abs_rpow_cocompact hbdiv _ (-2)).isBigO.const_mul_left
      _).const_mul_left _
  have hps := Real.tsum_eq_tsum_fourier_of_rpow_decay (by fun_prop) one_lt_two f_bd Ff_bd ξ
  have hbhalf : b ^ (1 / 2 : ℂ) = (a : ℂ) := by
    have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [this]
    dsimp [b]
    rw [← Complex.ofReal_cpow (sq_nonneg a)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq ha.le]
  have hlhs : (∑' z : ℤ, f (ξ + z)) =
      ∑' z : ℤ, (Real.exp (-Real.pi * (a * ((z : ℝ) + ξ)) ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * α * ((z : ℝ) + ξ)) := by
    congr 1 with z
    dsimp [f]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [b, c]
    push_cast
    ring
  have hrhs : (∑' w : ℤ, 𝓕 f w * AddCircle.fourier w (ξ : UnitAddCircle)) =
      (1 / a : ℂ) * ∑' w : ℤ,
        (Real.exp (-Real.pi * (((w : ℝ) - α) / a) ^ 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (w : ℝ) * ξ) := by
    rw [← tsum_mul_left]
    congr 1 with w
    rw [hFf, hbhalf, AddCircle.fourier_coe_apply]
    simp only [mul_assoc]
    congr 1
    have harg : -↑Real.pi / b * (↑(w : ℝ) + Complex.I * c) ^ 2 =
        ((-Real.pi * (((w : ℝ) - α) / a) ^ 2 : ℝ) : ℂ) := by
      simp only [b, c]
      push_cast
      have hI : Complex.I * (Complex.I * (α : ℂ)) = -(α : ℂ) := by
        calc Complex.I * (Complex.I * (α : ℂ))
            = (Complex.I * Complex.I) * (α : ℂ) := by ring
          _ = -1 * (α : ℂ) := by rw [Complex.I_mul_I]
          _ = -(α : ℂ) := by ring
      rw [hI]
      have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      field_simp [ha']
      ring
    rw [harg, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  rw [← hlhs, ← hrhs]
  exact hps

/-- Shifted 1D Gaussian Poisson summation. -/
theorem poisson_gaussian_1d {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    (∑' z : ℤ, (Real.exp (-Real.pi * (a * ((z : ℝ) + ξ)) ^ 2) : ℂ)) =
      (1 / a : ℂ) * ∑' w : ℤ,
        (Real.exp (-Real.pi * ((w : ℝ) / a) ^ 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (w : ℝ) * ξ) := by
  simpa using poisson_gaussian_1d_phase ha ξ 0

/-- Unshifted 1D Gaussian Poisson summation in `ℝ`. -/
theorem poisson_gaussian_1d_zero {a : ℝ} (ha : 0 < a) :
    (∑' z : ℤ, Real.exp (-Real.pi * (a * (z : ℝ)) ^ 2)) =
      (1 / a) * ∑' w : ℤ, Real.exp (-Real.pi * ((w : ℝ) / a) ^ 2) := by
  have h := poisson_gaussian_1d ha 0
  simp only [add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
  rw [← Complex.ofReal_inj]
  simpa only [Complex.ofReal_tsum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one] using h

/-- Shifted 1D Gaussian lattice sum is maximized at shift `ξ = 0`. -/
theorem poisson_gaussian_1d_le {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    (∑' z : ℤ, Real.exp (-Real.pi * (a * ((z : ℝ) + ξ)) ^ 2)) ≤
      ∑' z : ℤ, Real.exp (-Real.pi * (a * (z : ℝ)) ^ 2) := by
  have hsumR : Summable (fun w : ℤ => Real.exp (-Real.pi * ((w : ℝ) / a) ^ 2)) := by
    have h1 := summable_exp_neg_quadratic_int (c := Real.pi / a ^ 2) (by positivity) 0
    convert h1 using 1
    ext w; congr 1; ring
  have hsum : Summable (fun w : ℤ =>
      (Real.exp (-Real.pi * ((w : ℝ) / a) ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (w : ℝ) * ξ)) := by
    refine Summable.of_norm_bounded hsumR fun w => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hunit : ‖Complex.exp (2 * Real.pi * Complex.I * (w : ℝ) * ξ)‖ = 1 := by
      simpa [mul_assoc] using norm_cexp_two_pi_I_mul_real ((w : ℝ) * ξ)
    rw [hunit, mul_one]
  have hsum_norm :
      (∑' w : ℤ, ‖(Real.exp (-Real.pi * ((w : ℝ) / a) ^ 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (w : ℝ) * ξ)‖) =
        ∑' w : ℤ, Real.exp (-Real.pi * ((w : ℝ) / a) ^ 2) := by
    refine tsum_congr fun w => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hunit : ‖Complex.exp (2 * Real.pi * Complex.I * (w : ℝ) * ξ)‖ = 1 := by
      simpa [mul_assoc] using norm_cexp_two_pi_I_mul_real ((w : ℝ) * ξ)
    rw [hunit, mul_one]
  have hps := poisson_gaussian_1d ha ξ
  have hnonneg : 0 ≤ ∑' z : ℤ, Real.exp (-Real.pi * (a * ((z : ℝ) + ξ)) ^ 2) :=
    tsum_nonneg fun _ => (Real.exp_pos _).le
  have hnorm : ‖(∑' z : ℤ, (Real.exp (-Real.pi * (a * ((z : ℝ) + ξ)) ^ 2) : ℂ))‖ =
      ∑' z : ℤ, Real.exp (-Real.pi * (a * ((z : ℝ) + ξ)) ^ 2) := by
    rw [← Complex.ofReal_tsum, Complex.norm_real, Real.norm_of_nonneg hnonneg]
  rw [← hnorm, hps, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg ha.le,
    poisson_gaussian_1d_zero ha]
  exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hsum.norm).trans_eq hsum_norm)
    (by positivity)

/-! ## Section 3: Summability of Multidimensional Lattice Gaussian Sums -/

private def finSuccEquivProd (n : ℕ) (α : Type*) : (Fin (n + 1) → α) ≃ (Fin n → α) × α where
  toFun f := (fun i => f (Fin.castSucc i), f (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv f := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv p := by
    ext <;> simp

private lemma summable_pi_prod_of_nonneg {n : ℕ} {f : Fin n → ℤ → ℝ}
    (hf_nn : ∀ i z, 0 ≤ f i z) (hf : ∀ i, Summable (f i)) :
    Summable (fun z : Fin n → ℤ => ∏ i : Fin n, f i (z i)) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    rw [← (finSuccEquivProd n ℤ).symm.summable_iff]
    let e := (finSuccEquivProd n ℤ).symm
    have hsymm : ∀ p : (Fin n → ℤ) × ℤ, e p = Fin.snoc p.1 p.2 := fun _ => rfl
    have hfun : ((fun z : Fin (n + 1) → ℤ => ∏ i : Fin (n + 1), f i (z i)) ∘ ⇑e) =
        (fun p : (Fin n → ℤ) × ℤ =>
          (∏ i : Fin n, f (Fin.castSucc i) (p.1 i)) * f (Fin.last n) p.2) := by
      ext p
      rw [Function.comp_apply, hsymm, Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    change Summable ((fun z : Fin (n + 1) → ℤ => ∏ i : Fin (n + 1), f i (z i)) ∘ ⇑e)
    rw [hfun]
    have h1 : Summable (fun z' : Fin n → ℤ => ∏ i : Fin n, f (Fin.castSucc i) (z' i)) :=
      ih (fun i z => hf_nn _ z) (fun i => hf _)
    have h2 : Summable (f (Fin.last n)) := hf (Fin.last n)
    have h1n : Summable (fun z' : Fin n → ℤ => ‖∏ i : Fin n, f (Fin.castSucc i) (z' i)‖) := by
      refine h1.congr fun z' => ?_
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => hf_nn _ _)]
    have h2n : Summable (fun zn : ℤ => ‖f (Fin.last n) zn‖) := by
      refine h2.congr fun zn => ?_
      rw [Real.norm_of_nonneg (hf_nn _ _)]
    exact summable_mul_of_summable_norm
      (f := fun z' : Fin n → ℤ => ∏ i : Fin n, f (Fin.castSucc i) (z' i))
      (g := f (Fin.last n)) h1n h2n

private lemma exists_pos_mul_sum_sq_le_sum_sq_mulVec {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin n → ℝ,
      c * ∑ j : Fin n, (v j) ^ 2 ≤ ∑ i : Fin n, (B.mulVec v i) ^ 2 := by
  obtain ⟨Binv, hBinv⟩ : ∃ Binv : Matrix (Fin n) (Fin n) ℝ, Binv * B = 1 :=
    ⟨B⁻¹, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)⟩
  let S : ℝ := ∑ j : Fin n, ∑ i : Fin n, (Binv j i) ^ 2
  let M : ℝ := 1 + S
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one hS
  refine ⟨M⁻¹, inv_pos.mpr hM, fun v => ?_⟩
  let w : Fin n → ℝ := B.mulVec v
  have hinv : Binv.mulVec w = v := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, hBinv, Matrix.one_mulVec]
  have hsum : ∑ j : Fin n, (v j) ^ 2 ≤ S * ∑ i : Fin n, (w i) ^ 2 := by
    dsimp [S]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj : v j = ∑ i : Fin n, Binv j i * w i := by
      have h1 := congrFun hinv j
      exact h1.symm
    rw [hj]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Binv j i) (fun i => w i)
  have hsumM : ∑ j : Fin n, (v j) ^ 2 ≤ M * ∑ i : Fin n, (w i) ^ 2 := by
    have hmul : S * ∑ i : Fin n, (w i) ^ 2 ≤ M * ∑ i : Fin n, (w i) ^ 2 := by
      apply mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact hsum.trans hmul
  calc M⁻¹ * ∑ j : Fin n, (v j) ^ 2
      ≤ M⁻¹ * (M * ∑ i : Fin n, (w i) ^ 2) :=
        mul_le_mul_of_nonneg_left hsumM (inv_pos.mpr hM).le
    _ = ∑ i : Fin n, (B.mulVec v i) ^ 2 := by
        rw [← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]

/-- Summability of the shifted multidimensional Gaussian lattice sum in `ℝ`. -/
theorem summable_gaussian_lattice {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0)
    (ξ : Fin n → ℝ) :
    Summable (fun z : Fin n → ℤ =>
      Real.exp (-Real.pi * ∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ) + ξ j) i) ^ 2)) := by
  obtain ⟨c, hc, hcoerc⟩ := exists_pos_mul_sum_sq_le_sum_sq_mulVec B hB
  have hdom : Summable (fun z : Fin n → ℤ =>
      ∏ j : Fin n, Real.exp (-(Real.pi * c) * ((z j : ℝ) + ξ j) ^ 2)) :=
    summable_pi_prod_of_nonneg
      (f := fun j (z : ℤ) => Real.exp (-(Real.pi * c) * ((z : ℝ) + ξ j) ^ 2))
      (fun _ _ => (Real.exp_pos _).le)
      (fun j => summable_exp_neg_quadratic_int (mul_pos Real.pi_pos hc) (ξ j))
  have hle : ∀ z : Fin n → ℤ,
      Real.exp (-Real.pi * ∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ) + ξ j) i) ^ 2) ≤
        ∏ j : Fin n, Real.exp (-(Real.pi * c) * ((z j : ℝ) + ξ j) ^ 2) := by
    intro z
    rw [← Real.exp_sum, Real.exp_le_exp]
    have hsum_eq : (∑ j : Fin n, -(Real.pi * c) * ((z j : ℝ) + ξ j) ^ 2) =
        -Real.pi * (c * ∑ j : Fin n, ((z j : ℝ) + ξ j) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsum_eq]
    exact mul_le_mul_of_nonpos_left (hcoerc (fun j => (z j : ℝ) + ξ j))
      (neg_nonpos.mpr Real.pi_pos.le)
  exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle hdom

/-- Summability of the shifted multidimensional Gaussian lattice sum in `ℂ`. -/
theorem summable_gaussian_lattice_complex {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.det ≠ 0) (ξ : Fin n → ℝ) :
    Summable (fun z : Fin n → ℤ =>
      (Real.exp (-Real.pi * ∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ) + ξ j) i) ^ 2) : ℂ)) :=
  Complex.summable_ofReal.mpr (summable_gaussian_lattice B hB ξ)

/-- Summability of the dual Fourier-side Gaussian lattice sum in `ℂ`. -/
theorem summable_dual_gaussian_lattice_complex {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.det ≠ 0) (ξ : Fin n → ℝ) :
    Summable (fun w : Fin n → ℤ =>
      (Real.exp (-Real.pi * ∑ i : Fin n, (B⁻¹ᵀ.mulVec (fun j => (w j : ℝ)) i) ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin n, (w j : ℝ) * ξ j)) := by
  have hB' : B⁻¹ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hB
  have hdom : Summable (fun w : Fin n → ℤ =>
      Real.exp (-Real.pi * ∑ i : Fin n, (B⁻¹ᵀ.mulVec (fun j => (w j : ℝ)) i) ^ 2)) := by
    simpa using summable_gaussian_lattice B⁻¹ᵀ hB' 0
  refine Summable.of_norm_bounded hdom fun w => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hunit : ‖Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin n, (w j : ℝ) * ξ j : ℝ) : ℂ))‖ =
      1 :=
    norm_cexp_two_pi_I_mul_real (∑ j : Fin n, (w j : ℝ) * ξ j)
  rw [hunit, mul_one]

/-- Polynomial-weighted summability of multidimensional Gaussian lattice sums (useful for
termwise differentiation in `LogConcaveLift`). -/
theorem summable_sum_abs_pow_mul_gaussian_lattice {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.det ≠ 0) (ξ : Fin n → ℝ) (k : ℕ) :
    Summable (fun z : Fin n → ℤ =>
      (∑ j : Fin n, |(z j : ℝ) + ξ j| ^ k) *
        Real.exp (-Real.pi * ∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ) + ξ j) i) ^ 2)) := by
  obtain ⟨c, hc, hcoerc⟩ := exists_pos_mul_sum_sq_le_sum_sq_mulVec B hB
  let K : ℝ := 1 + (k.factorial : ℝ) / (Real.pi * c / 2) ^ k
  have hc2 : 0 < Real.pi * c / 2 := by positivity
  have hle : ∀ z : Fin n → ℤ,
      (∑ j : Fin n, |(z j : ℝ) + ξ j| ^ k) *
        Real.exp (-Real.pi * ∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ) + ξ j) i) ^ 2) ≤
      ∑ j₀ : Fin n, K *
        (Real.exp (-(Real.pi * c / 2) * ((z j₀ : ℝ) + ξ j₀) ^ 2) *
          ∏ j ∈ Finset.univ.erase j₀, Real.exp (-(Real.pi * c) * ((z j : ℝ) + ξ j) ^ 2)) := by
    intro z
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j₀ _ => ?_
    have hexp_le : Real.exp (-Real.pi * ∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ) + ξ j) i) ^ 2) ≤
        Real.exp (-(Real.pi * c) * ∑ j : Fin n, ((z j : ℝ) + ξ j) ^ 2) := by
      rw [Real.exp_le_exp]
      simp_rw [neg_mul]
      rw [neg_le_neg_iff, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hcoerc (fun j => (z j : ℝ) + ξ j)) Real.pi_pos.le
    have hsplit : Real.exp (-(Real.pi * c) * ∑ j : Fin n, ((z j : ℝ) + ξ j) ^ 2) =
        Real.exp (-(Real.pi * c) * ((z j₀ : ℝ) + ξ j₀) ^ 2) *
          ∏ j ∈ Finset.univ.erase j₀, Real.exp (-(Real.pi * c) * ((z j : ℝ) + ξ j) ^ 2) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), mul_add, Real.exp_add,
        ← Real.exp_sum, Finset.mul_sum]
    have h1d : |(z j₀ : ℝ) + ξ j₀| ^ k * Real.exp (-(Real.pi * c) * ((z j₀ : ℝ) + ξ j₀) ^ 2) =
        (|(z j₀ : ℝ) + ξ j₀| ^ k * Real.exp (-(Real.pi * c / 2) * ((z j₀ : ℝ) + ξ j₀) ^ 2)) *
          Real.exp (-(Real.pi * c / 2) * ((z j₀ : ℝ) + ξ j₀) ^ 2) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have hbound := pow_mul_exp_neg_sq_le hc2 k (abs_nonneg ((z j₀ : ℝ) + ξ j₀))
    rw [sq_abs] at hbound
    calc |(z j₀ : ℝ) + ξ j₀| ^ k *
          Real.exp (-Real.pi * ∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ) + ξ j) i) ^ 2)
        ≤ |(z j₀ : ℝ) + ξ j₀| ^ k *
            Real.exp (-(Real.pi * c) * ∑ j : Fin n, ((z j : ℝ) + ξ j) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (|(z j₀ : ℝ) + ξ j₀| ^ k * Real.exp (-(Real.pi * c / 2) * ((z j₀ : ℝ) + ξ j₀) ^ 2)) *
            Real.exp (-(Real.pi * c / 2) * ((z j₀ : ℝ) + ξ j₀) ^ 2) *
            ∏ j ∈ Finset.univ.erase j₀, Real.exp (-(Real.pi * c) * ((z j : ℝ) + ξ j) ^ 2) := by
          rw [hsplit, ← mul_assoc, h1d]
      _ ≤ K * Real.exp (-(Real.pi * c / 2) * ((z j₀ : ℝ) + ξ j₀) ^ 2) *
            ∏ j ∈ Finset.univ.erase j₀, Real.exp (-(Real.pi * c) * ((z j : ℝ) + ξ j) ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le)
            (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      _ = K * (Real.exp (-(Real.pi * c / 2) * ((z j₀ : ℝ) + ξ j₀) ^ 2) *
            ∏ j ∈ Finset.univ.erase j₀, Real.exp (-(Real.pi * c) * ((z j : ℝ) + ξ j) ^ 2)) := by
          ring
  refine Summable.of_nonneg_of_le (fun _ => by positivity) hle ?_
  refine summable_sum fun j₀ _ => Summable.mul_left K ?_
  let g : Fin n → ℤ → ℝ := fun j x =>
    if j = j₀ then Real.exp (-(Real.pi * c / 2) * ((x : ℝ) + ξ j) ^ 2)
    else Real.exp (-(Real.pi * c) * ((x : ℝ) + ξ j) ^ 2)
  have hg_nn : ∀ j x, 0 ≤ g j x := fun j x => by
    dsimp [g]; split_ifs <;> exact (Real.exp_pos _).le
  have hg_sum : ∀ j, Summable (g j) := fun j => by
    dsimp [g]; split_ifs
    · exact summable_exp_neg_quadratic_int hc2 (ξ j)
    · exact summable_exp_neg_quadratic_int (mul_pos Real.pi_pos hc) (ξ j)
  have hprod := summable_pi_prod_of_nonneg hg_nn hg_sum
  refine hprod.congr fun z => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  congr 1
  · simp [g]
  · refine Finset.prod_congr rfl fun j hj => ?_
    simp [g, (Finset.mem_erase.mp hj).1]

/-! ## Section 4: Shifted `n`-Dimensional Gaussian Poisson Summation -/

private lemma poisson_gaussian_matrix_orthogonal_left {n : ℕ}
    (Q B : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) (_hB : B.det ≠ 0) (ξ : Fin n → ℝ) :
    latGaussSumC (Q * B) ξ = latGaussSumC B ξ ∧
      (1 / |(Q * B).det| : ℂ) * latDualGaussSumC (Q * B) ξ =
        (1 / |B.det| : ℂ) * latDualGaussSumC B ξ := by
  have hQinv : Q⁻¹ = Qᵀ := Matrix.inv_eq_left_inv hQ
  have hQdet : |Q.det| = 1 := by
    have h1 : Q.det ^ 2 = 1 := by
      have := congrArg Matrix.det hQ
      simpa [Matrix.det_mul, Matrix.det_transpose, sq] using this
    rcases sq_eq_one_iff.mp h1 with h | h <;> simp [h]
  have hnorm_Q : ∀ v : Fin n → ℝ, ∑ i : Fin n, (Q.mulVec v i) ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
    intro v
    have h1 : Q.mulVec v = v ᵥ* Qᵀ := by
      rw [← Matrix.vecMul_transpose]
    have hdot : dotProduct (Q.mulVec v) (Q.mulVec v) = dotProduct v v := by
      rw [Matrix.dotProduct_mulVec, h1, Matrix.vecMul_vecMul, hQ, Matrix.vecMul_one]
    simpa [dotProduct, sq] using hdot
  constructor
  · simp only [latGaussSumC]
    congr 1 with z
    simp_rw [← Matrix.mulVec_mulVec, hnorm_Q]
  · have hdetQB : |(Q * B).det| = |B.det| := by
      rw [Matrix.det_mul, abs_mul, hQdet, one_mul]
    have hinvQB : (Q * B)⁻¹ᵀ = Q * B⁻¹ᵀ := by
      rw [Matrix.mul_inv_rev, hQinv, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hdetQB]
    congr 1
    simp only [latDualGaussSumC, hinvQB]
    congr 1 with w
    simp_rw [← Matrix.mulVec_mulVec, hnorm_Q]

private lemma poisson_gaussian_matrix_step {n : ℕ}
    (ih : ∀ (B' : Matrix (Fin n) (Fin n) ℝ), B'.det ≠ 0 → ∀ (ξ' : Fin n → ℝ),
      latGaussSumC B' ξ' = (1 / |B'.det| : ℂ) * latDualGaussSumC B' ξ')
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hU : U.det ≠ 0)
    (hrow : ∀ j : Fin n, U (Fin.last n) (Fin.castSucc j) = 0)
    (ξ : Fin (n + 1) → ℝ) :
    latGaussSumC U ξ = (1 / |U.det| : ℂ) * latDualGaussSumC U ξ := by
  let B' : Matrix (Fin n) (Fin n) ℝ := U.submatrix Fin.castSucc Fin.castSucc
  let c : Fin n → ℝ := fun i => U (Fin.castSucc i) (Fin.last n)
  let a : ℝ := U (Fin.last n) (Fin.last n)
  have hdetU : U.det = B'.det * a := by
    rw [Matrix.det_succ_row U (Fin.last n), Fin.sum_univ_castSucc]
    have hzero : ∑ j : Fin n,
        (-1 : ℝ) ^ ((Fin.last n : ℕ) + (Fin.castSucc j : ℕ)) * U (Fin.last n) (Fin.castSucc j) *
          (U.submatrix (Fin.last n).succAbove (Fin.castSucc j).succAbove).det = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [hrow j]
    rw [hzero, zero_add]
    have hpow : (-1 : ℝ) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    have hsub : U.submatrix (Fin.last n).succAbove (Fin.last n).succAbove = B' := by
      ext i j
      simp [B', Fin.succAbove_last]
    rw [hpow, one_mul, hsub]
    ring
  have hB' : B'.det ≠ 0 := fun h => hU (by rw [hdetU, h, zero_mul])
  have ha : a ≠ 0 := fun h => hU (by rw [hdetU, h, mul_zero])
  let B'invC : Fin n → ℝ := B'⁻¹.mulVec c
  have hB'invC : B'.mulVec B'invC = c := by
    dsimp [B'invC]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B' (isUnit_iff_ne_zero.mpr hB'),
      Matrix.one_mulVec]
  let ξ' : Fin n → ℝ := fun j => ξ (Fin.castSucc j)
  let ξn : ℝ := ξ (Fin.last n)
  let eℤ := finSuccEquivProd n ℤ
  have hsplit_lhs : ∀ (z' : Fin n → ℤ) (zn : ℤ),
      ∑ i : Fin (n + 1), (U.mulVec (fun j => ((Fin.snoc (α := fun _ => ℤ) z' zn j : ℤ) : ℝ) + ξ j) i) ^ 2 =
        (|a| * ((zn : ℝ) + ξn)) ^ 2 +
          ∑ i : Fin n, (B'.mulVec (fun j => (z' j : ℝ) +
            (ξ' j + ((zn : ℝ) + ξn) * B'invC j)) i) ^ 2 := by
    intro z' zn
    rw [Fin.sum_univ_castSucc]
    have hlast : (U.mulVec (fun j => ((Fin.snoc (α := fun _ => ℤ) z' zn j : ℤ) : ℝ) + ξ j) (Fin.last n)) ^ 2 =
        (|a| * ((zn : ℝ) + ξn)) ^ 2 := by
      have hval : U.mulVec (fun j => ((Fin.snoc (α := fun _ => ℤ) z' zn j : ℤ) : ℝ) + ξ j) (Fin.last n) =
          a * ((zn : ℝ) + ξn) := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
        have hz : ∑ j : Fin n, U (Fin.last n) (Fin.castSucc j) *
            (((Fin.snoc (α := fun _ => ℤ) z' zn (Fin.castSucc j) : ℤ) : ℝ) + ξ (Fin.castSucc j)) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [hrow j]
        rw [hz, zero_add]
        simp [a, ξn]
      rw [hval, mul_pow, ← sq_abs a, ← mul_pow]
    have hinit : ∑ i : Fin n,
        (U.mulVec (fun j => ((Fin.snoc (α := fun _ => ℤ) z' zn j : ℤ) : ℝ) + ξ j) (Fin.castSucc i)) ^ 2 =
        ∑ i : Fin n, (B'.mulVec (fun j => (z' j : ℝ) +
          (ξ' j + ((zn : ℝ) + ξn) * B'invC j)) i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have h1 : B'.mulVec (fun j => (z' j : ℝ) + (ξ' j + ((zn : ℝ) + ξn) * B'invC j)) i =
          (∑ j : Fin n, B' i j * ((z' j : ℝ) + ξ' j)) +
            ((zn : ℝ) + ξn) * B'.mulVec B'invC i := by
        simp only [Matrix.mulVec, dotProduct]
        calc (∑ j : Fin n, B' i j * ((z' j : ℝ) + (ξ' j + ((zn : ℝ) + ξn) * B'invC j)))
            = ∑ j : Fin n, (B' i j * ((z' j : ℝ) + ξ' j) +
                ((zn : ℝ) + ξn) * (B' i j * B'invC j)) := by
              refine Finset.sum_congr rfl fun j _ => by ring
          _ = (∑ j : Fin n, B' i j * ((z' j : ℝ) + ξ' j)) +
                ((zn : ℝ) + ξn) * ∑ j : Fin n, B' i j * B'invC j := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h1, hB'invC]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last]
      simp only [B', Matrix.submatrix_apply, c, ξ', ξn]
      rw [mul_comm (U (Fin.castSucc i) (Fin.last n))]
    rw [hlast, hinit, add_comm]
  have hlhs1 : latGaussSumC U ξ =
      ∑' zn : ℤ,
        (Real.exp (-Real.pi * (|a| * ((zn : ℝ) + ξn)) ^ 2) : ℂ) *
          latGaussSumC B' (fun j => ξ' j + ((zn : ℝ) + ξn) * B'invC j) := by
    unfold latGaussSumC
    rw [← eℤ.symm.tsum_eq]
    have heℤ : ∀ p : (Fin n → ℤ) × ℤ, eℤ.symm p = Fin.snoc (α := fun _ => ℤ) p.1 p.2 :=
      fun _ => rfl
    simp_rw [heℤ]
    have hsumU : Summable (fun p : (Fin n → ℤ) × ℤ =>
        (Real.exp (-Real.pi * ∑ i : Fin (n + 1),
          (U.mulVec (fun j => ((Fin.snoc (α := fun _ => ℤ) p.1 p.2 j : ℤ) : ℝ) + ξ j) i) ^ 2) : ℂ)) := by
      have h0 := summable_gaussian_lattice_complex U hU ξ
      rw [← eℤ.symm.summable_iff] at h0
      exact h0.congr fun _ => rfl
    rw [Summable.tsum_prod' hsumU (fun z' => hsumU.comp_injective (Prod.mk_right_injective z'))]
    dsimp only
    have hsumU_swap : Summable (Function.uncurry fun (zn : ℤ) (z' : Fin n → ℤ) =>
        (Real.exp (-Real.pi * ∑ i : Fin (n + 1),
          (U.mulVec (fun j => ((Fin.snoc (α := fun _ => ℤ) z' zn j : ℤ) : ℝ) + ξ j) i) ^ 2) : ℂ)) :=
      (Equiv.prodComm ℤ (Fin n → ℤ)).summable_iff.mpr hsumU
    rw [Summable.tsum_comm hsumU_swap]
    congr 1 with zn
    have hterm : ∀ z' : Fin n → ℤ,
        (Real.exp (-Real.pi * ∑ i : Fin (n + 1),
          (U.mulVec (fun j => ((Fin.snoc (α := fun _ => ℤ) z' zn j : ℤ) : ℝ) + ξ j) i) ^ 2) : ℂ) =
        (Real.exp (-Real.pi * (|a| * ((zn : ℝ) + ξn)) ^ 2) : ℂ) *
          (Real.exp (-Real.pi * ∑ i : Fin n,
            (B'.mulVec (fun j => (z' j : ℝ) +
              (ξ' j + ((zn : ℝ) + ξn) * B'invC j)) i) ^ 2) : ℂ) := by
      intro z'
      rw [hsplit_lhs z' zn, mul_add, Real.exp_add, Complex.ofReal_mul]
    simp_rw [hterm, tsum_mul_left]
  have hlhs2 : latGaussSumC U ξ =
      (1 / |B'.det| : ℂ) *
        ∑' zn : ℤ,
          (Real.exp (-Real.pi * (|a| * ((zn : ℝ) + ξn)) ^ 2) : ℂ) *
            latDualGaussSumC B' (fun j => ξ' j + ((zn : ℝ) + ξn) * B'invC j) := by
    rw [hlhs1, ← tsum_mul_left]
    congr 1 with zn
    rw [ih B' hB' (fun j => ξ' j + ((zn : ℝ) + ξn) * B'invC j)]
    ring
  let α : (Fin n → ℤ) → ℝ := fun w' => ∑ j : Fin n, (w' j : ℝ) * B'invC j
  let F : ℤ × (Fin n → ℤ) → ℂ := fun p =>
    (Real.exp (-Real.pi * (|a| * ((p.1 : ℝ) + ξn)) ^ 2) : ℂ) *
      ((Real.exp (-Real.pi * ∑ i : Fin n, (B'⁻¹ᵀ.mulVec (fun j => (p.2 j : ℝ)) i) ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ j : Fin n, (p.2 j : ℝ) * (ξ' j + ((p.1 : ℝ) + ξn) * B'invC j)))
  have hF_sum : Summable F := by
    have h1 : Summable (fun zn : ℤ => Real.exp (-Real.pi * (|a| * ((zn : ℝ) + ξn)) ^ 2)) := by
      have h1' := summable_exp_neg_quadratic_int (c := Real.pi * |a| ^ 2)
        (mul_pos Real.pi_pos (sq_pos_of_pos (abs_pos.mpr ha))) ξn
      convert h1' using 1
      ext zn; congr 1; ring
    have hB'invT : B'⁻¹ᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact inv_ne_zero hB'
    have h2 : Summable (fun w' : Fin n → ℤ =>
        Real.exp (-Real.pi * ∑ i : Fin n, (B'⁻¹ᵀ.mulVec (fun j => (w' j : ℝ)) i) ^ 2)) :=
      summable_gaussian_lattice B'⁻¹ᵀ hB'invT 0 |> fun h => by simpa using h
    have h1n : Summable (fun zn : ℤ => ‖Real.exp (-Real.pi * (|a| * ((zn : ℝ) + ξn)) ^ 2)‖) :=
      h1.congr fun zn => (Real.norm_of_nonneg (Real.exp_pos _).le).symm
    have h2n : Summable (fun w' : Fin n → ℤ =>
        ‖Real.exp (-Real.pi * ∑ i : Fin n, (B'⁻¹ᵀ.mulVec (fun j => (w' j : ℝ)) i) ^ 2)‖) :=
      h2.congr fun w' => (Real.norm_of_nonneg (Real.exp_pos _).le).symm
    have hprod := summable_mul_of_summable_norm h1n h2n
    refine Summable.of_norm_bounded hprod fun p => ?_
    dsimp [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hunit : ‖Complex.exp (2 * Real.pi * Complex.I *
        ((∑ j : Fin n, (p.2 j : ℝ) * (ξ' j + ((p.1 : ℝ) + ξn) * B'invC j) : ℝ) : ℂ))‖ = 1 :=
      norm_cexp_two_pi_I_mul_real _
    rw [hunit, mul_one]
  have hlhs3 : latGaussSumC U ξ =
      (1 / |B'.det| : ℂ) * ∑' w' : Fin n → ℤ,
        (Real.exp (-Real.pi * ∑ i : Fin n, (B'⁻¹ᵀ.mulVec (fun j => (w' j : ℝ)) i) ^ 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin n, (w' j : ℝ) * ξ' j) *
          ∑' zn : ℤ, (Real.exp (-Real.pi * (|a| * ((zn : ℝ) + ξn)) ^ 2) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * α w' * ((zn : ℝ) + ξn)) := by
    rw [hlhs2]
    congr 1
    have hinner : (∑' zn : ℤ,
        (Real.exp (-Real.pi * (|a| * ((zn : ℝ) + ξn)) ^ 2) : ℂ) *
          latDualGaussSumC B' (fun j => ξ' j + ((zn : ℝ) + ξn) * B'invC j)) =
        ∑' zn : ℤ, ∑' w' : Fin n → ℤ, F (zn, w') := by
      congr 1 with zn
      unfold latDualGaussSumC
      rw [← tsum_mul_left]
    have hF_swap : Summable (Function.uncurry fun w' zn => F (zn, w')) :=
      (Equiv.prodComm (Fin n → ℤ) ℤ).summable_iff.mpr hF_sum
    rw [hinner, Summable.tsum_comm (f := fun w' zn => F (zn, w')) hF_swap]
    congr 1 with w'
    rw [← tsum_mul_left]
    congr 1 with zn
    dsimp [F, α]
    have hsum_r : (∑ j : Fin n, (w' j : ℝ) * (ξ' j + ((zn : ℝ) + ξn) * B'invC j)) =
        (∑ j : Fin n, (w' j : ℝ) * ξ' j) +
          (∑ j : Fin n, (w' j : ℝ) * B'invC j) * ((zn : ℝ) + ξn) := by
      calc (∑ j : Fin n, (w' j : ℝ) * (ξ' j + ((zn : ℝ) + ξn) * B'invC j))
          = ∑ j : Fin n, ((w' j : ℝ) * ξ' j + ((w' j : ℝ) * B'invC j) * ((zn : ℝ) + ξn)) := by
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ j : Fin n, (w' j : ℝ) * ξ' j) +
              ∑ j : Fin n, ((w' j : ℝ) * B'invC j) * ((zn : ℝ) + ξn) := Finset.sum_add_distrib
        _ = _ := by rw [← Finset.sum_mul]
    have hexp : Complex.exp (2 * Real.pi * Complex.I *
        ((∑ j : Fin n, (w' j : ℝ) * (ξ' j + ((zn : ℝ) + ξn) * B'invC j) : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin n, (w' j : ℝ) * ξ' j) *
          Complex.exp (2 * Real.pi * Complex.I * (∑ j : Fin n, (w' j : ℝ) * B'invC j) *
            ((zn : ℝ) + ξn)) := by
      rw [hsum_r]
      push_cast
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hexp]
    push_cast
    ring
  have hlhs4 : latGaussSumC U ξ =
      (1 / |U.det| : ℂ) * ∑' w' : Fin n → ℤ, ∑' wn : ℤ,
        (Real.exp (-Real.pi * (∑ i : Fin n, (B'⁻¹ᵀ.mulVec (fun j => (w' j : ℝ)) i) ^ 2 +
          (((wn : ℝ) - α w') / a) ^ 2)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((∑ j : Fin n, (w' j : ℝ) * ξ' j) + (wn : ℝ) * ξn)) := by
    have hdet_eq : (1 / |B'.det| : ℂ) * (1 / |a| : ℂ) = (1 / |U.det| : ℂ) := by
      rw [hdetU, abs_mul]
      push_cast
      ring
    have hterm_w : ∀ w' : Fin n → ℤ,
        (Real.exp (-Real.pi * ∑ i : Fin n, (B'⁻¹ᵀ.mulVec (fun j => (w' j : ℝ)) i) ^ 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin n, (w' j : ℝ) * ξ' j) *
          ∑' zn : ℤ, (Real.exp (-Real.pi * (|a| * ((zn : ℝ) + ξn)) ^ 2) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * α w' * ((zn : ℝ) + ξn)) =
        (1 / |a| : ℂ) * ∑' wn : ℤ,
          (Real.exp (-Real.pi * (∑ i : Fin n, (B'⁻¹ᵀ.mulVec (fun j => (w' j : ℝ)) i) ^ 2 +
            (((wn : ℝ) - α w') / a) ^ 2)) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((∑ j : Fin n, (w' j : ℝ) * ξ' j) + (wn : ℝ) * ξn)) := by
      intro w'
      rw [poisson_gaussian_1d_phase (abs_pos.mpr ha) ξn (α w')]
      have hpull : (Real.exp (-Real.pi * ∑ i : Fin n, (B'⁻¹ᵀ.mulVec (fun j => (w' j : ℝ)) i) ^ 2) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin n, (w' j : ℝ) * ξ' j) *
            ((1 / |a| : ℂ) * ∑' wn : ℤ,
              (Real.exp (-Real.pi * (((wn : ℝ) - α w') / |a|) ^ 2) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (wn : ℝ) * ξn)) =
          (1 / |a| : ℂ) * ∑' wn : ℤ,
            ((Real.exp (-Real.pi * ∑ i : Fin n, (B'⁻¹ᵀ.mulVec (fun j => (w' j : ℝ)) i) ^ 2) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin n, (w' j : ℝ) * ξ' j)) *
              ((Real.exp (-Real.pi * (((wn : ℝ) - α w') / |a|) ^ 2) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (wn : ℝ) * ξn)) := by
        rw [tsum_mul_left]
        ring
      rw [hpull]
      congr 1
      congr 1 with wn
      have hsqa : (((wn : ℝ) - α w') / |a|) ^ 2 = (((wn : ℝ) - α w') / a) ^ 2 := by
        rw [div_pow, sq_abs, ← div_pow]
      rw [hsqa]
      have hexpR : (Real.exp (-Real.pi * ∑ i : Fin n, (B'⁻¹ᵀ.mulVec (fun j => (w' j : ℝ)) i) ^ 2) : ℂ) *
            (Real.exp (-Real.pi * (((wn : ℝ) - α w') / a) ^ 2) : ℂ) =
          (Real.exp (-Real.pi * (∑ i : Fin n, (B'⁻¹ᵀ.mulVec (fun j => (w' j : ℝ)) i) ^ 2 +
            (((wn : ℝ) - α w') / a) ^ 2)) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]
        congr 2
        ring
      have hexpC : Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin n, (w' j : ℝ) * ξ' j) *
            Complex.exp (2 * Real.pi * Complex.I * (wn : ℝ) * ξn) =
          Complex.exp (2 * Real.pi * Complex.I *
            ((∑ j : Fin n, ((w' j : ℝ) : ℂ) * (ξ' j : ℂ)) + ((wn : ℝ) : ℂ) * (ξn : ℂ))) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc ((Real.exp (-Real.pi * ∑ i : Fin n, (B'⁻¹ᵀ.mulVec (fun j => (w' j : ℝ)) i) ^ 2) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin n, (w' j : ℝ) * ξ' j)) *
            ((Real.exp (-Real.pi * (((wn : ℝ) - α w') / a) ^ 2) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (wn : ℝ) * ξn))
          = ((Real.exp (-Real.pi * ∑ i : Fin n, (B'⁻¹ᵀ.mulVec (fun j => (w' j : ℝ)) i) ^ 2) : ℂ) *
              (Real.exp (-Real.pi * (((wn : ℝ) - α w') / a) ^ 2) : ℂ)) *
              (Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin n, (w' j : ℝ) * ξ' j) *
                Complex.exp (2 * Real.pi * Complex.I * (wn : ℝ) * ξn)) := by ring
        _ = _ := by rw [hexpR, hexpC]; push_cast; rfl
    have hsum_w :
        (∑' w' : Fin n → ℤ,
          (Real.exp (-Real.pi * ∑ i : Fin n, (B'⁻¹ᵀ.mulVec (fun j => (w' j : ℝ)) i) ^ 2) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin n, (w' j : ℝ) * ξ' j) *
            ∑' zn : ℤ, (Real.exp (-Real.pi * (|a| * ((zn : ℝ) + ξn)) ^ 2) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * α w' * ((zn : ℝ) + ξn))) =
          (1 / |a| : ℂ) * ∑' w' : Fin n → ℤ, ∑' wn : ℤ,
            (Real.exp (-Real.pi * (∑ i : Fin n, (B'⁻¹ᵀ.mulVec (fun j => (w' j : ℝ)) i) ^ 2 +
              (((wn : ℝ) - α w') / a) ^ 2)) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I *
                ((∑ j : Fin n, (w' j : ℝ) * ξ' j) + (wn : ℝ) * ξn)) := by
      rw [tsum_congr hterm_w, tsum_mul_left]
    rw [hlhs3, hsum_w, ← mul_assoc, hdet_eq]
  have hinv_U : ∀ (w' : Fin n → ℤ) (wn : ℤ),
      U⁻¹ᵀ.mulVec (fun j => ((Fin.snoc (α := fun _ => ℤ) w' wn j : ℤ) : ℝ)) =
        Fin.snoc (B'⁻¹ᵀ.mulVec (fun j => (w' j : ℝ))) (((wn : ℝ) - α w') / a) := by
    intro w' wn
    let y : Fin (n + 1) → ℝ :=
      Fin.snoc (B'⁻¹ᵀ.mulVec (fun j => (w' j : ℝ))) (((wn : ℝ) - α w') / a)
    have hUT : Uᵀ.mulVec y = fun j => ((Fin.snoc (α := fun _ => ℤ) w' wn j : ℤ) : ℝ) := by
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_castSucc]
        have hc_sum : ∑ i : Fin n, U (Fin.castSucc i) (Fin.last n) *
            y (Fin.castSucc i) = α w' := by
          have hy' : ∀ i, y (Fin.castSucc i) = B'⁻¹ᵀ.mulVec (fun k => (w' k : ℝ)) i := by
            intro i; simp [y]
          simp_rw [hy']
          have hdot : dotProduct c (B'⁻¹ᵀ.mulVec (fun k => (w' k : ℝ))) =
              dotProduct (B'⁻¹.mulVec c) (fun k => (w' k : ℝ)) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          simpa [c, α, dotProduct, dotProduct_comm, mul_comm] using hdot
        have hlast_y : U (Fin.last n) (Fin.last n) * y (Fin.last n) = (wn : ℝ) - α w' := by
          have : y (Fin.last n) = ((wn : ℝ) - α w') / a := by simp [y]
          rw [this]
          change a * (((wn : ℝ) - α w') / a) = (wn : ℝ) - α w'
          field_simp [ha]
        rw [hc_sum, hlast_y]
        simp
      · intro j'
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_castSucc]
        have hrow0 : U (Fin.last n) (Fin.castSucc j') * y (Fin.last n) = 0 := by
          rw [hrow j', zero_mul]
        rw [hrow0, add_zero]
        have hB'T : B'ᵀ.mulVec (B'⁻¹ᵀ.mulVec (fun k => (w' k : ℝ))) j' = (w' j' : ℝ) := by
          have hB'T_inv : B'ᵀ * B'⁻¹ᵀ = 1 := by
            rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul B' (isUnit_iff_ne_zero.mpr hB'),
              Matrix.transpose_one]
          rw [Matrix.mulVec_mulVec, hB'T_inv, Matrix.one_mulVec]
        simpa [y, B', Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hB'T
    have hUTdet : Uᵀ.det ≠ 0 := by simpa [Matrix.det_transpose] using hU
    calc U⁻¹ᵀ.mulVec (fun j => ((Fin.snoc (α := fun _ => ℤ) w' wn j : ℤ) : ℝ))
        = U⁻¹ᵀ.mulVec (Uᵀ.mulVec y) := by rw [hUT]
      _ = (Uᵀ⁻¹ * Uᵀ).mulVec y := by
          rw [Matrix.mulVec_mulVec, Matrix.transpose_nonsing_inv]
      _ = y := by
          rw [Matrix.nonsing_inv_mul Uᵀ (isUnit_iff_ne_zero.mpr hUTdet), Matrix.one_mulVec]
  rw [hlhs4]
  congr 1
  unfold latDualGaussSumC
  rw [← eℤ.symm.tsum_eq]
  have heℤ : ∀ p : (Fin n → ℤ) × ℤ, eℤ.symm p = Fin.snoc (α := fun _ => ℤ) p.1 p.2 :=
    fun _ => rfl
  simp_rw [heℤ]
  have hsumDual : Summable (fun p : (Fin n → ℤ) × ℤ =>
      (Real.exp (-Real.pi * ∑ i : Fin (n + 1),
        (U⁻¹ᵀ.mulVec (fun j => ((Fin.snoc (α := fun _ => ℤ) p.1 p.2 j : ℤ) : ℝ)) i) ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ j : Fin (n + 1), ((Fin.snoc (α := fun _ => ℤ) p.1 p.2 j : ℤ) : ℝ) * ξ j)) := by
    have h0 := summable_dual_gaussian_lattice_complex U hU ξ
    rw [← eℤ.symm.summable_iff] at h0
    exact h0.congr fun _ => rfl
  rw [Summable.tsum_prod' hsumDual (fun w' => hsumDual.comp_injective (Prod.mk_right_injective w'))]
  congr 1 with w'
  congr 1 with wn
  rw [hinv_U w' wn]
  have hsum_sq : (∑ i : Fin (n + 1),
      (Fin.snoc (B'⁻¹ᵀ.mulVec (fun j => (w' j : ℝ))) (((wn : ℝ) - α w') / a) i) ^ 2) =
      (∑ i : Fin n, (B'⁻¹ᵀ.mulVec (fun j => (w' j : ℝ)) i) ^ 2) +
        (((wn : ℝ) - α w') / a) ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    simp
  have hsum_xi : (∑ j : Fin (n + 1), ((Fin.snoc (α := fun _ => ℤ) w' wn j : ℤ) : ℝ) * ξ j) =
      (∑ j : Fin n, (w' j : ℝ) * ξ' j) + (wn : ℝ) * ξn := by
    rw [Fin.sum_univ_castSucc]
    simp [ξ', ξn]
  rw [hsum_sq, hsum_xi]
  push_cast
  rfl

private lemma exists_orthogonal_last_row_zero {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hB : B.det ≠ 0) :
    ∃ Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      Qᵀ * Q = 1 ∧ ∀ j : Fin n, (Q * B) (Fin.last n) (Fin.castSucc j) = 0 := by
  let cols : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun j => WithLp.toLp 2 (fun i => B i j)
  have hli : LinearIndependent ℝ cols := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hg0 : B.mulVec g = 0 := by
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v i) hg
      have hmul : B.mulVec g i = ∑ k, g k * B i k := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      simpa [cols, hmul] using hi
    have hg' : g = 0 := by
      calc g = (B⁻¹ * B).mulVec g := by
            rw [Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB), Matrix.one_mulVec]
        _ = B⁻¹.mulVec (B.mulVec g) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hg0, Matrix.mulVec_zero]
    simp [hg']
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = Fintype.card (Fin (n + 1)) :=
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1)).trans (Fintype.card_fin (n + 1)).symm
  let e : OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    InnerProductSpace.gramSchmidtOrthonormalBasis hdim cols
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i k => e i k
  refine ⟨Q, ?_, ?_⟩
  · have hQQT : Q * Qᵀ = 1 := by
      ext i j
      have h1 : (Q * Qᵀ) i j = inner ℝ (e j) (e i) := by
        rw [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct]
        simp_rw [Matrix.transpose_apply]
        simp only [star_trivial, dotProduct, Q]
      rw [h1, orthonormal_iff_ite.mp e.orthonormal j i]
      simp [Matrix.one_apply, eq_comm]
    exact mul_eq_one_comm.mp hQQT
  · intro j
    have h0 := InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hdim cols
      (i := Fin.castSucc j) (j := Fin.last n) (Fin.castSucc_lt_last j)
    have hQB : (Q * B) (Fin.last n) (Fin.castSucc j) =
        inner ℝ (e (Fin.last n)) (cols (Fin.castSucc j)) := by
      rw [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Q, cols]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hQB]
    exact h0

/-- **Shifted `n`-dimensional Gaussian Poisson summation**.
For any invertible `B : Matrix (Fin n) (Fin n) ℝ` and shift `ξ : Fin n → ℝ`:
`∑_{z ∈ ℤ^n} exp(-π ‖B(z + ξ)‖₂²) = |det B|⁻¹ ∑_{w ∈ ℤ^n} exp(-π ‖B⁻ᵀ w‖₂²) exp(2π i ⟨w, ξ⟩)`. -/
theorem poisson_gaussian_matrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0)
    (ξ : Fin n → ℝ) :
    (∑' z : Fin n → ℤ,
      (Real.exp (-Real.pi * ∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ) + ξ j) i) ^ 2) : ℂ)) =
    (1 / |B.det| : ℂ) *
      ∑' w : Fin n → ℤ,
        (Real.exp (-Real.pi * ∑ i : Fin n, (B⁻¹ᵀ.mulVec (fun j => (w j : ℝ)) i) ^ 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (∑ j : Fin n, (w j : ℝ) * ξ j)) := by
  change latGaussSumC B ξ = (1 / |B.det| : ℂ) * latDualGaussSumC B ξ
  induction n with
  | zero =>
    simp [latGaussSumC, latDualGaussSumC, Matrix.det_isEmpty]
  | succ n ih =>
    obtain ⟨Q, hQ, hrow⟩ := exists_orthogonal_last_row_zero B hB
    have hQdet : Q.det ≠ 0 := by
      intro h0
      have h1 : (Qᵀ * Q).det = 0 := by simp [h0]
      rw [hQ, Matrix.det_one] at h1
      exact one_ne_zero h1
    have hQB : (Q * B).det ≠ 0 := by
      rw [Matrix.det_mul]
      exact mul_ne_zero hQdet hB
    obtain ⟨hl, hr⟩ := poisson_gaussian_matrix_orthogonal_left Q B hQ hB ξ
    rw [← hl, ← hr]
    exact poisson_gaussian_matrix_step ih (Q * B) hQB hrow ξ

/-- Unshifted `n`-dimensional Gaussian Poisson summation in `ℝ`. -/
theorem poisson_gaussian_matrix_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0) :
    latGaussSum B 0 = (1 / |B.det|) * latGaussSum B⁻¹ᵀ 0 := by
  have h := poisson_gaussian_matrix B hB 0
  simp only [Pi.zero_apply, add_zero, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero,
    Complex.exp_zero, mul_one] at h
  have h' : (latGaussSum B 0 : ℂ) = (((1 / |B.det|) * latGaussSum B⁻¹ᵀ 0 : ℝ) : ℂ) := by
    simpa only [latGaussSum, Pi.zero_apply, add_zero, Complex.ofReal_tsum, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_one] using h
  exact Complex.ofReal_inj.mp h'

/-- Shifted `n`-dimensional Gaussian lattice sum is maximized at `ξ = 0`. -/
theorem latGaussSum_le_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0)
    (ξ : Fin n → ℝ) :
    latGaussSum B ξ ≤ latGaussSum B 0 := by
  have hps := poisson_gaussian_matrix B hB ξ
  have hsum := summable_dual_gaussian_lattice_complex B hB ξ
  have hnonneg : 0 ≤ latGaussSum B ξ := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hnorm : ‖(latGaussSum B ξ : ℂ)‖ = latGaussSum B ξ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
  have hdet_pos : 0 < |B.det| := abs_pos.mpr hB
  rw [← hnorm]
  have hC : (latGaussSum B ξ : ℂ) =
      (1 / |B.det| : ℂ) * latDualGaussSumC B ξ := by
    unfold latDualGaussSumC
    simpa only [latGaussSum, Complex.ofReal_tsum] using hps
  have hsum_norm :
      (∑' w : Fin n → ℤ,
        ‖(Real.exp (-Real.pi * ∑ i : Fin n, (B⁻¹ᵀ.mulVec (fun j => (w j : ℝ)) i) ^ 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin n, (w j : ℝ) * ξ j)‖) =
        latGaussSum B⁻¹ᵀ 0 := by
    unfold latGaussSum
    refine tsum_congr fun w => ?_
    simp only [Pi.zero_apply, add_zero, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hunit : ‖Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin n, (w j : ℝ) * ξ j)‖ = 1 := by
      simpa [mul_assoc] using norm_cexp_two_pi_I_mul_real (∑ j : Fin n, (w j : ℝ) * ξ j)
    rw [hunit, mul_one]
  rw [hC, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hdet_pos.le,
    poisson_gaussian_matrix_zero B hB]
  gcongr
  exact (norm_tsum_le_tsum_norm hsum.norm).trans_eq hsum_norm

/-! ## Section 5: LRR Lemma 2.5 (`lem:RhoBoundInTermsOfDet`) -/

private lemma latGaussSum_inv_smul {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) {s : ℝ} (_hs : s ≠ 0) :
    latGaussSum (s⁻¹ • B) 0 =
      ∑' z : Fin n → ℤ,
        Real.exp (-Real.pi * (∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) / s ^ 2) := by
  unfold latGaussSum
  congr 1 with z
  congr 1
  simp only [Pi.zero_apply, add_zero, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow,
    ← Finset.mul_sum]
  ring

/-- **LRR Lemma 2.5 (`lem:RhoBoundInTermsOfDet`), lower bound**:
For `n ≥ 1`, `B.det ≠ 0`, and `s > 0`, `s^n / |det B| < ρ_s(B ℤ^n)`. -/
theorem rho_pos_gt_det_inv {n : ℕ} (hn : 1 ≤ n) (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    s ^ n / |B.det| <
      ∑' z : Fin n → ℤ,
        Real.exp (-Real.pi * (∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) / s ^ 2) := by
  rw [← latGaussSum_inv_smul B hs.ne']
  have hBs : (s⁻¹ • B).det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero n (inv_ne_zero hs.ne')) hB
  have hps := poisson_gaussian_matrix_zero (s⁻¹ • B) hBs
  have hdet_eq : 1 / |(s⁻¹ • B).det| = s ^ n / |B.det| := by
    rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hs), inv_pow]
    field_simp [hs.ne', abs_pos.mpr hB]
  rw [hps, hdet_eq]
  have hBsT : (s⁻¹ • B)⁻¹ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hBs
  have hsum : Summable (fun w : Fin n → ℤ =>
      Real.exp (-Real.pi * ∑ i : Fin n, ((s⁻¹ • B)⁻¹ᵀ.mulVec (fun j => (w j : ℝ)) i) ^ 2)) :=
    summable_gaussian_lattice (s⁻¹ • B)⁻¹ᵀ hBsT 0 |> fun h => by simpa using h
  let w₁ : Fin n → ℤ := Pi.single ⟨0, hn⟩ 1
  have hw₁ : w₁ ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, hn⟩
    simp [w₁] at this
  let S : Finset (Fin n → ℤ) := {0, w₁}
  have hsumS : 1 < ∑ w ∈ S,
      Real.exp (-Real.pi * ∑ i : Fin n, ((s⁻¹ • B)⁻¹ᵀ.mulVec (fun j => (w j : ℝ)) i) ^ 2) := by
    rw [Finset.sum_pair hw₁.symm]
    have h0val : Real.exp
        (-Real.pi * ∑ i : Fin n, ((s⁻¹ • B)⁻¹ᵀ.mulVec (fun j => ((0 : Fin n → ℤ) j : ℝ)) i) ^ 2) =
        1 := by
      have hz : (fun j : Fin n => ((0 : Fin n → ℤ) j : ℝ)) = 0 := by ext; simp
      rw [hz, Matrix.mulVec_zero]
      simp
    rw [h0val]
    linarith [Real.exp_pos
      (-Real.pi * ∑ i : Fin n, ((s⁻¹ • B)⁻¹ᵀ.mulVec (fun j => (w₁ j : ℝ)) i) ^ 2)]
  have hle : ∑ w ∈ S,
        Real.exp (-Real.pi * ∑ i : Fin n, ((s⁻¹ • B)⁻¹ᵀ.mulVec (fun j => (w j : ℝ)) i) ^ 2) ≤
      latGaussSum (s⁻¹ • B)⁻¹ᵀ 0 := by
    unfold latGaussSum
    simpa using hsum.sum_le_tsum S (fun _ _ => (Real.exp_pos _).le)
  have hgt : 1 < latGaussSum (s⁻¹ • B)⁻¹ᵀ 0 := hsumS.trans_le hle
  have hpos : 0 < s ^ n / |B.det| := div_pos (pow_pos hs n) (abs_pos.mpr hB)
  simpa using mul_lt_mul_of_pos_left hgt hpos

/-- **LRR Lemma 2.5 (`lem:RhoBoundInTermsOfDet`), upper bound**:
For `B.det ≠ 0` and `s > 0`, `ρ_s(B ℤ^n) ≤ max 1 (s^n) * ρ_1(B ℤ^n)`. -/
theorem rho_scale_le_max {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    (∑' z : Fin n → ℤ,
      Real.exp (-Real.pi * (∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) / s ^ 2)) ≤
      max 1 (s ^ n) *
        ∑' z : Fin n → ℤ,
          Real.exp (-Real.pi * ∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) := by
  have hsum1 : Summable (fun z : Fin n → ℤ =>
      Real.exp (-Real.pi * ∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2)) := by
    simpa using summable_gaussian_lattice B hB 0
  have hBs : (s⁻¹ • B).det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero n (inv_ne_zero hs.ne')) hB
  have hsums : Summable (fun z : Fin n → ℤ =>
      Real.exp (-Real.pi * (∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) / s ^ 2)) := by
    have := summable_gaussian_lattice (s⁻¹ • B) hBs 0
    convert this using 1
    ext z; congr 1
    simp only [Pi.zero_apply, add_zero, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum]
    ring
  rcases le_or_gt s 1 with hs1 | hs1
  · have hterm : ∀ z : Fin n → ℤ,
        Real.exp (-Real.pi * (∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) / s ^ 2) ≤
          Real.exp (-Real.pi * ∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) := by
      intro z
      rw [Real.exp_le_exp]
      have hs2 : s ^ 2 ≤ 1 := by nlinarith
      have hsq : 0 ≤ ∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 : Real.pi * ∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2 ≤
          (Real.pi * ∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) / s ^ 2 := by
        rw [le_div_iff₀ (pow_pos hs 2)]
        have hnn : 0 ≤ Real.pi * ∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2 :=
          mul_nonneg Real.pi_pos.le hsq
        simpa using mul_le_mul_of_nonneg_left hs2 hnn
      rw [neg_mul, neg_div, neg_le_neg_iff]
      exact h1
    have hle1 : (∑' z : Fin n → ℤ,
        Real.exp (-Real.pi * (∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) / s ^ 2)) ≤
        ∑' z : Fin n → ℤ,
          Real.exp (-Real.pi * ∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) :=
      hsums.tsum_le_tsum hterm hsum1
    have hrhs_nn : 0 ≤ ∑' z : Fin n → ℤ,
        Real.exp (-Real.pi * ∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) :=
      tsum_nonneg fun _ => (Real.exp_pos _).le
    calc (∑' z : Fin n → ℤ,
            Real.exp (-Real.pi * (∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) / s ^ 2))
        ≤ 1 * ∑' z : Fin n → ℤ,
            Real.exp (-Real.pi * ∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) := by
          simpa using hle1
      _ ≤ max 1 (s ^ n) * ∑' z : Fin n → ℤ,
            Real.exp (-Real.pi * ∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hrhs_nn
  · rw [← latGaussSum_inv_smul B hs.ne']
    have hps_s := poisson_gaussian_matrix_zero (s⁻¹ • B) hBs
    have hps_1 := poisson_gaussian_matrix_zero B hB
    have hdet_eq : 1 / |(s⁻¹ • B).det| = s ^ n / |B.det| := by
      rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hs), inv_pow]
      field_simp [hs.ne', abs_pos.mpr hB]
    have hinv_eq : (s⁻¹ • B)⁻¹ᵀ = s • B⁻¹ᵀ := by
      have hinv_s : (s⁻¹ • B)⁻¹ = s • B⁻¹ := by
        refine Matrix.inv_eq_left_inv ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul,
          Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)]
      rw [hinv_s, Matrix.transpose_smul]
    have hBT : B⁻¹ᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact inv_ne_zero hB
    have hsumBT : Summable (fun w : Fin n → ℤ =>
        Real.exp (-Real.pi * ∑ i : Fin n, (B⁻¹ᵀ.mulVec (fun j => (w j : ℝ)) i) ^ 2)) := by
      simpa using summable_gaussian_lattice B⁻¹ᵀ hBT 0
    have hBsT : (s • B⁻¹ᵀ).det ≠ 0 := by
      rw [Matrix.det_smul, Fintype.card_fin]
      exact mul_ne_zero (pow_ne_zero n hs.ne') hBT
    have hsumsBT : Summable (fun w : Fin n → ℤ =>
        Real.exp (-Real.pi * ∑ i : Fin n, ((s • B⁻¹ᵀ).mulVec (fun j => (w j : ℝ)) i) ^ 2)) := by
      simpa using summable_gaussian_lattice (s • B⁻¹ᵀ) hBsT 0
    have hterm_dual : ∀ w : Fin n → ℤ,
        Real.exp (-Real.pi * ∑ i : Fin n, ((s • B⁻¹ᵀ).mulVec (fun j => (w j : ℝ)) i) ^ 2) ≤
          Real.exp (-Real.pi * ∑ i : Fin n, (B⁻¹ᵀ.mulVec (fun j => (w j : ℝ)) i) ^ 2) := by
      intro w
      rw [Real.exp_le_exp]
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      have hs2 : 1 ≤ s ^ 2 := by nlinarith
      have hsq : 0 ≤ ∑ i : Fin n, (B⁻¹ᵀ.mulVec (fun j => (w j : ℝ)) i) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hle_sq : ∑ i : Fin n, (B⁻¹ᵀ.mulVec (fun j => (w j : ℝ)) i) ^ 2 ≤
          s ^ 2 * ∑ i : Fin n, (B⁻¹ᵀ.mulVec (fun j => (w j : ℝ)) i) ^ 2 :=
        le_mul_of_one_le_left hsq hs2
      have hle_pi : Real.pi * ∑ i : Fin n, (B⁻¹ᵀ.mulVec (fun j => (w j : ℝ)) i) ^ 2 ≤
          Real.pi * (s ^ 2 * ∑ i : Fin n, (B⁻¹ᵀ.mulVec (fun j => (w j : ℝ)) i) ^ 2) :=
        mul_le_mul_of_nonneg_left hle_sq Real.pi_pos.le
      linarith
    have hle_dual : latGaussSum (s⁻¹ • B)⁻¹ᵀ 0 ≤ latGaussSum B⁻¹ᵀ 0 := by
      rw [hinv_eq]
      simp only [latGaussSum, Pi.zero_apply, add_zero]
      exact hsumsBT.tsum_le_tsum hterm_dual hsumBT
    have hdet_nn : 0 ≤ 1 / |B.det| := by positivity
    have hsn_nn : 0 ≤ s ^ n := (pow_pos hs n).le
    have hlhs : latGaussSum (s⁻¹ • B) 0 ≤ s ^ n * latGaussSum B 0 := by
      rw [hps_s, hdet_eq]
      calc (s ^ n / |B.det|) * latGaussSum (s⁻¹ • B)⁻¹ᵀ 0
          = s ^ n * ((1 / |B.det|) * latGaussSum (s⁻¹ • B)⁻¹ᵀ 0) := by ring
        _ ≤ s ^ n * ((1 / |B.det|) * latGaussSum B⁻¹ᵀ 0) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_dual hdet_nn) hsn_nn
        _ = s ^ n * latGaussSum B 0 := by rw [← hps_1]
    have hrhs_nn : 0 ≤ latGaussSum B 0 := tsum_nonneg fun _ => (Real.exp_pos _).le
    calc latGaussSum (s⁻¹ • B) 0
        ≤ s ^ n * latGaussSum B 0 := hlhs
      _ ≤ max 1 (s ^ n) * latGaussSum B 0 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hrhs_nn
      _ = max 1 (s ^ n) *
            ∑' z : Fin n → ℤ,
              Real.exp (-Real.pi * ∑ i : Fin n, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) := by
          simp [latGaussSum]

/-! ## Section 6: Abstract `[InnerProductSpace ℝ E]` Lattice Bridge -/

section AbstractLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def spanComap (L : Submodule ℤ E) : Submodule ℤ (latticeSpan L) :=
  L.comap ((latticeSpan L).subtype.restrictScalars ℤ)

private noncomputable def spanComapEquiv (L : Submodule ℤ E) : spanComap L ≃ₗ[ℤ] L where
  toFun x := ⟨(x : latticeSpan L).1, x.2⟩
  invFun y := ⟨⟨y.1, Submodule.subset_span y.2⟩, by simp [spanComap]⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private lemma spanComap_discrete (L : Submodule ℤ E) [DiscreteTopology L] :
    DiscreteTopology (spanComap L) := by
  refine DiscreteTopology.preimage_of_continuous_injective (L : Set E) ?_
    (Submodule.subtype_injective _)
  exact LinearMap.continuous_of_finiteDimensional (latticeSpan L).subtype

private lemma spanComap_isZLattice (L : Submodule ℤ E) [DiscreteTopology L] :
    @IsZLattice ℝ _ (latticeSpan L) _ _ (spanComap L) (spanComap_discrete L) := by
  have : DiscreteTopology (spanComap L) := spanComap_discrete L
  refine ⟨?_⟩
  apply LinearMap.map_injective (Submodule.ker_subtype (latticeSpan L))
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
  have himg : (latticeSpan L).subtype ''
      (spanComap L : Set (latticeSpan L)) = (L : Set E) := by
    ext x
    simp only [Set.mem_image, SetLike.mem_coe, spanComap, Submodule.mem_comap,
      LinearMap.coe_restrictScalars, Submodule.coe_subtype, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨Submodule.subset_span hx, hx⟩⟩
  rw [himg]
  rfl

private lemma exists_zBasis_of_discrete (L : Submodule ℤ E) [DiscreteTopology L] :
    Nonempty (Module.Basis (Fin (latticeRank L)) ℤ L) := by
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

private noncomputable def zBasisToRealBasis {L : Submodule ℤ E} [DiscreteTopology L] {k : ℕ}
    (b : Module.Basis (Fin k) ℤ L) : Module.Basis (Fin k) ℝ (latticeSpan L) :=
  letI : DiscreteTopology (spanComap L) := spanComap_discrete L
  letI : IsZLattice ℝ (spanComap L) := spanComap_isZLattice L
  (b.map (spanComapEquiv L).symm).ofZLatticeBasis ℝ (spanComap L)

private lemma zBasisToRealBasis_coe {L : Submodule ℤ E} [DiscreteTopology L] {k : ℕ}
    (b : Module.Basis (Fin k) ℤ L) (i : Fin k) :
    ((zBasisToRealBasis b i : latticeSpan L) : E) = (b i : E) := by
  simp [zBasisToRealBasis, spanComapEquiv]

private lemma piLp_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

private lemma basis_matrix_det_ne_zero {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (e : OrthonormalBasis (Fin n) ℝ V) (b : Module.Basis (Fin n) ℝ V) :
    (Matrix.of (fun i j => e.repr (b j) i)).det ≠ 0 := by
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => e.repr (b j) i)
  intro h0
  rw [← Matrix.exists_mulVec_eq_zero_iff] at h0
  rcases h0 with ⟨v, hv0, hmul⟩
  have hli := Fintype.linearIndependent_iff.mp b.linearIndependent
  have hv : ∀ j, v j = 0 := hli v (by
    apply e.repr.injective
    rw [map_zero, map_sum]
    ext i
    simp only [map_smul, PiLp.zero_apply, piLp_sum_apply, PiLp.smul_apply, smul_eq_mul]
    have hmi := congrFun hmul i
    simpa [B, Matrix.of_apply, Matrix.mulVec, dotProduct, mul_comm] using hmi)
  exact hv0 (funext hv)

omit [FiniteDimensional ℝ E] in
private lemma gram_eq_transpose_mul {n k : ℕ} (e : OrthonormalBasis (Fin n) ℝ E)
    (v : Fin k → E) :
    let B : Matrix (Fin n) (Fin k) ℝ := Matrix.of (fun i j => e.repr (v j) i)
    Matrix.gram ℝ v = Bᵀ * B := by
  intro B
  ext i j
  simp only [Matrix.gram_apply]
  rw [← e.repr.inner_map_map (v i) (v j), EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
  dsimp only [B]
  simp only [star_trivial, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

private lemma latticeDet_eq_abs_det_of_basis {L : Submodule ℤ E} [DiscreteTopology L]
    (hfull : latticeSpan L = ⊤) (e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L) :
    latticeDet L = |(Matrix.of (fun i j => e.repr (b j : E) i)).det| := by
  let n := Module.finrank ℝ E
  have hrank : latticeRank L = n := by rw [latticeRank, hfull, finrank_top]
  let σ : Fin n ≃ Fin (latticeRank L) := (Fin.castOrderIso hrank.symm).toEquiv
  let b0 : Module.Basis (Fin (latticeRank L)) ℤ L := b.reindex σ
  have hex : ∃ _ : Module.Basis (Fin (latticeRank L)) ℤ L, True := ⟨b0, trivial⟩
  rw [latticeDet, dite_eq_left hex]
  let b' := hex.choose
  let b'' : Module.Basis (Fin n) ℤ L := b'.reindex σ.symm
  have hgram_eq : (Matrix.gram ℝ (fun j => (b' j : E))).det =
      (Matrix.gram ℝ (fun j => (b'' j : E))).det := by
    have hsub : Matrix.gram ℝ (fun j => (b'' j : E)) =
        (Matrix.gram ℝ (fun j => (b' j : E))).submatrix (⇑σ) (⇑σ) := by
      ext i j
      simp [b'', Matrix.gram_apply]
    rw [hsub, Matrix.det_submatrix_equiv_self]
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => e.repr (b j : E) i)
  let B'' : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => e.repr (b'' j : E) i)
  have hgram'' : Matrix.gram ℝ (fun j => (b'' j : E)) = B''ᵀ * B'' :=
    gram_eq_transpose_mul e (fun j => (b'' j : E))
  let P : Matrix (Fin n) (Fin n) ℤ := b.toMatrix b''
  let Q : Matrix (Fin n) (Fin n) ℤ := b''.toMatrix b
  have hPQ : P * Q = 1 := by
    dsimp [P, Q]
    exact Module.Basis.toMatrix_mul_toMatrix_flip b b''
  have hPdet : (P.det : ℝ) ^ 2 = 1 := by
    have hdet : P.det * Q.det = 1 := by
      simpa [Matrix.det_mul] using congrArg Matrix.det hPQ
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [h1]
  have hB''_eq : ∀ j : Fin n, (b'' j : E) = ∑ k : Fin n, (P k j : ℝ) • (b k : E) := by
    intro j
    have hlin := b.sum_repr (b'' j)
    have hcoe : ((b'' j : L) : E) = ((∑ k : Fin n, b.repr (b'' j) k • b k : L) : E) :=
      congrArg Subtype.val hlin.symm
    rw [hcoe, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [P, Module.Basis.toMatrix_apply, ← Int.cast_smul_eq_zsmul ℝ]
  have hB''B : B'' = B * P.map Int.cast := by
    ext i j
    dsimp [B'']
    rw [hB''_eq j, map_sum, piLp_sum_apply, Matrix.mul_apply]
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul, B, Matrix.of_apply, Matrix.map_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hdet'' : B''.det ^ 2 = B.det ^ 2 := by
    rw [hB''B, Matrix.det_mul, mul_pow]
    have hPmap : (P.map (Int.cast : ℤ → ℝ)).det = (P.det : ℝ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) P).symm
    rw [hPmap, hPdet, mul_one]
  rw [hgram_eq, hgram'', Matrix.det_mul, Matrix.det_transpose, ← sq, hdet'', Real.sqrt_sq_eq_abs]

/-- Polynomial-weighted summability of `‖x + y‖^k * exp(-c ‖x + y‖²)` over any discrete
`ℤ`-submodule `L ⊆ E` and `c > 0`. -/
theorem summable_poly_mul_exp_neg_sq_lattice (L : Submodule ℤ E) [DiscreteTopology L]
    {c : ℝ} (hc : 0 < c) (x : E) (k : ℕ) :
    Summable (fun y : L => ‖x + (y : E)‖ ^ k * Real.exp (-c * ‖x + (y : E)‖ ^ 2)) := by
  let K : ℝ := 1 + (k.factorial : ℝ) / (c / 2) ^ k
  have hc2 : 0 < c / 2 := half_pos hc
  have hle_pt : ∀ y : L,
      ‖x + (y : E)‖ ^ k * Real.exp (-c * ‖x + (y : E)‖ ^ 2) ≤
        K * Real.exp (-(c / 2) * ‖x + (y : E)‖ ^ 2) := by
    intro y
    have hexp : Real.exp (-c * ‖x + (y : E)‖ ^ 2) =
        Real.exp (-(c / 2) * ‖x + (y : E)‖ ^ 2) * Real.exp (-(c / 2) * ‖x + (y : E)‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hbd := pow_mul_exp_neg_sq_le hc2 k (norm_nonneg (x + (y : E)))
    rw [hexp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le
  refine Summable.of_nonneg_of_le (fun _ => by positivity) hle_pt (Summable.mul_left K ?_)
  obtain ⟨b⟩ := exists_zBasis_of_discrete L
  let m := latticeRank L
  let e : OrthonormalBasis (Fin m) ℝ (latticeSpan L) :=
    stdOrthonormalBasis ℝ (latticeSpan L)
  let bR := zBasisToRealBasis b
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of (fun i j => e.repr (bR j) i)
  have hB : B.det ≠ 0 := basis_matrix_det_ne_zero e bR
  obtain ⟨xS_coe, hxS, xP, hxP, hsum_x⟩ := (latticeSpan L).exists_add_mem_mem_orthogonal x
  let xS : latticeSpan L := ⟨xS_coe, hxS⟩
  have hx_eq : x = xP + (xS : E) := by simpa [xS, add_comm] using hsum_x
  let ξ : Fin m → ℝ := B⁻¹.mulVec (fun i => e.repr xS i)
  have hBξ : B.mulVec ξ = fun i => e.repr xS i := by
    dsimp [ξ]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB),
      Matrix.one_mulVec]
  let equivL : (Fin m → ℤ) ≃ L :=
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin m)).symm.toEquiv.trans b.repr.symm.toEquiv
  rw [← equivL.summable_iff]
  let B' : Matrix (Fin m) (Fin m) ℝ := Real.sqrt (c / 2 / Real.pi) • B
  have hB' : B'.det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero m (Real.sqrt_ne_zero'.mpr (div_pos hc2 Real.pi_pos))) hB
  have hnorm_sq : ∀ z : Fin m → ℤ,
      ‖x + (equivL z : E)‖ ^ 2 =
        ‖xP‖ ^ 2 + ∑ i : Fin m, (B.mulVec (fun j => (z j : ℝ) + ξ j) i) ^ 2 := by
    intro z
    have hyS : (equivL z : E) ∈ latticeSpan L := Submodule.subset_span (equivL z).2
    have hadd : x + (equivL z : E) = xP + ((xS : E) + (equivL z : E)) := by
      rw [hx_eq, add_assoc]
    have horth : inner ℝ xP ((xS : E) + (equivL z : E)) = 0 :=
      inner_eq_zero_symm.mp (hxP _ ((latticeSpan L).add_mem xS.2 hyS))
    rw [hadd, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq]
    congr 1
    let yS : latticeSpan L := ⟨(xS : E) + (equivL z : E), (latticeSpan L).add_mem xS.2 hyS⟩
    have hyS_norm : ‖(xS : E) + (equivL z : E)‖ ^ 2 = ∑ i : Fin m, (e.repr yS i) ^ 2 := by
      change ‖(yS : E)‖ ^ 2 = _
      rw [Submodule.norm_coe yS, ← e.repr.norm_map yS, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hyS_norm]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hrep : (equivL z : L) = ∑ j : Fin m, z j • b j := by
      simp [equivL, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_fintype]
      rfl
    have hrepS : yS = xS + ∑ j : Fin m, (z j : ℝ) • bR j := by
      ext
      change (xS : E) + ((equivL z : L) : E) =
        (xS : E) + ((∑ j : Fin m, (z j : ℝ) • bR j : latticeSpan L) : E)
      congr 1
      rw [AddSubmonoidClass.coe_finsetSum, hrep, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [bR]
      rw [SetLike.val_smul, SetLike.val_smul, zBasisToRealBasis_coe, Int.cast_smul_eq_zsmul ℝ]
    rw [hrepS, map_add, map_sum, PiLp.add_apply, piLp_sum_apply]
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
    rw [← congrFun hBξ i]
    simp only [B, Matrix.of_apply, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hexp_eq : ∀ z : Fin m → ℤ,
      Real.exp (-(c / 2) * ‖x + (equivL z : E)‖ ^ 2) =
        Real.exp (-(c / 2) * ‖xP‖ ^ 2) *
          Real.exp (-Real.pi * ∑ i : Fin m, (B'.mulVec (fun j => (z j : ℝ) + ξ j) i) ^ 2) := by
    intro z
    rw [hnorm_sq z, mul_add, Real.exp_add]
    congr 2
    simp only [B', Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
      Real.sq_sqrt (div_pos hc2 Real.pi_pos).le]
    field_simp [Real.pi_pos.ne']
  dsimp only [Function.comp_def]
  simp_rw [hexp_eq]
  exact (summable_gaussian_lattice B' hB' ξ).mul_left _

/-- Summability of `gaussWeight A (x + y)` over any discrete `ℤ`-submodule `L ⊆ E`
for any symmetric positive definite `A : E →ₗ[ℝ] E`. -/
theorem summable_gaussWeight_lattice (L : Submodule ℤ E) [DiscreteTopology L]
    {A : E →ₗ[ℝ] E} (hAsym : A.IsSymmetric) (hApos : ∀ v : E, v ≠ 0 → 0 < inner ℝ v (A v))
    (x : E) :
    Summable (fun y : L => gaussWeight A (x + (y : E))) := by
  let n := Module.finrank ℝ E
  let e : OrthonormalBasis (Fin n) ℝ E := hAsym.eigenvectorBasis rfl
  let lam : Fin n → ℝ := hAsym.eigenvalues rfl
  have hlam : ∀ i, 0 < lam i := fun i => by
    have h1 := hApos (e i) (e.orthonormal.ne_zero i)
    have heig : A (e i) = lam i • e i := hAsym.apply_eigenvectorBasis rfl i
    simpa [heig, real_inner_smul_right, orthonormal_iff_ite.mp e.orthonormal i i] using h1
  let diagInv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun v => WithLp.toLp 2 (fun i => (lam i)⁻¹ * v i)
      map_add' := fun u v => by ext i; simp [mul_add]
      map_smul' := fun r v => by ext i; simp [mul_left_comm] }
  let Ainv : E →ₗ[ℝ] E :=
    e.repr.symm.toLinearMap ∘ₗ diagInv ∘ₗ e.repr.toLinearMap
  have hA_Ainv : A ∘ₗ Ainv = LinearMap.id := by
    ext v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearMap.id_apply, Ainv]
    apply e.repr.injective
    ext i
    rw [hAsym.eigenvectorBasis_apply_self_apply rfl]
    simp [diagInv, e, lam, (hlam i).ne']
  have hAinv_A : Ainv ∘ₗ A = LinearMap.id := by
    ext v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearMap.id_apply, Ainv]
    apply e.repr.injective
    ext i
    simp only [LinearIsometryEquiv.apply_symm_apply, diagInv, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.toLp_apply]
    rw [hAsym.eigenvectorBasis_apply_self_apply rfl]
    simp [e, lam, (hlam i).ne']
  let u : (E →ₗ[ℝ] E)ˣ := ⟨A, Ainv, hA_Ainv, hAinv_A⟩
  have hring : Ring.inverse A = Ainv := by
    change Ring.inverse (u : E →ₗ[ℝ] E) = (u⁻¹ : (E →ₗ[ℝ] E)ˣ)
    exact Ring.inverse_unit u
  let M : ℝ := 1 + ∑ i : Fin n, lam i
  have hM : 0 < M := by
    have : 0 ≤ ∑ i : Fin n, lam i := Finset.sum_nonneg fun i _ => (hlam i).le
    linarith
  have hle_inner : ∀ v : E, M⁻¹ * ‖v‖ ^ 2 ≤ inner ℝ v (Ring.inverse A v) := by
    intro v
    rw [hring]
    have hinner : inner ℝ v (Ainv v) = ∑ i : Fin n, (lam i)⁻¹ * (e.repr v i) ^ 2 := by
      rw [← e.repr.inner_map_map v (Ainv v), EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Ainv, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.apply_symm_apply, diagInv,
        LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hnorm : ‖v‖ ^ 2 = ∑ i : Fin n, (e.repr v i) ^ 2 := by
      rw [← e.repr.norm_map v, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hinner, hnorm]
    have hbound : ∀ i : Fin n, M⁻¹ * (e.repr v i) ^ 2 ≤ (lam i)⁻¹ * (e.repr v i) ^ 2 := by
      intro i
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [inv_le_inv₀ hM (hlam i)]
      have hle_sum : lam i ≤ ∑ j : Fin n, lam j :=
        Finset.single_le_sum (fun j _ => (hlam j).le) (Finset.mem_univ i)
      linarith
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hbound i
  have hdom : Summable (fun y : L => Real.exp (-(Real.pi * M⁻¹) * ‖x + (y : E)‖ ^ 2)) := by
    simpa using summable_poly_mul_exp_neg_sq_lattice L (mul_pos Real.pi_pos (inv_pos.mpr hM)) x 0
  refine Summable.of_nonneg_of_le (fun _ => gaussWeight_nonneg _ _) (fun y => ?_) hdom
  unfold gaussWeight
  rw [Real.exp_le_exp]
  have h1 := mul_le_mul_of_nonneg_left (hle_inner (x + (y : E))) Real.pi_pos.le
  linarith

/-- Shifted Poisson summation for a full-rank discrete lattice `L ⊆ E` at scalar width `s > 0`. -/
theorem poisson_gaussian_lattice (L : Submodule ℤ E) [DiscreteTopology L]
    (hfull : latticeSpan L = ⊤) (x : E) {s : ℝ} (hs : 0 < s) :
    (∑' y : L, (Real.exp (-Real.pi * ‖x + (y : E)‖ ^ 2 / s ^ 2) : ℂ)) =
      (s ^ Module.finrank ℝ E / latticeDet L : ℂ) *
        ∑' y' : dualLattice L,
          (Real.exp (-Real.pi * s ^ 2 * ‖(y' : E)‖ ^ 2) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * inner ℝ (y' : E) x) := by
  let n := Module.finrank ℝ E
  obtain ⟨b0⟩ := exists_zBasis_of_discrete L
  have hrank : latticeRank L = n := by rw [latticeRank, hfull, finrank_top]
  let b : Module.Basis (Fin n) ℤ L := b0.reindex (Fin.castOrderIso hrank).toEquiv
  let e : OrthonormalBasis (Fin n) ℝ E := stdOrthonormalBasis ℝ E
  let bR : Module.Basis (Fin n) ℝ E := (zBasisToRealBasis b).map (LinearEquiv.ofTop (latticeSpan L) hfull)
  have hbR_apply : ∀ j : Fin n, bR j = (b j : E) := fun j => by
    simp [bR, zBasisToRealBasis_coe]
  let B0 : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => e.repr (b j : E) i)
  have hB0 : B0.det ≠ 0 := by
    have := basis_matrix_det_ne_zero e bR
    simpa [B0, Matrix.of_apply, hbR_apply] using this
  have hdetL : latticeDet L = |B0.det| := latticeDet_eq_abs_det_of_basis hfull e b
  let B : Matrix (Fin n) (Fin n) ℝ := s⁻¹ • B0
  have hB : B.det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero n (inv_ne_zero hs.ne')) hB0
  have hdetB : 1 / |B.det| = s ^ n / latticeDet L := by
    rw [hdetL, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hs),
      inv_pow]
    field_simp [hs.ne', abs_pos.mpr hB0]
  let ξ : Fin n → ℝ := B0⁻¹.mulVec (fun i => e.repr x i)
  have hB0ξ : B0.mulVec ξ = fun i => e.repr x i := by
    dsimp [ξ]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B0 (isUnit_iff_ne_zero.mpr hB0),
      Matrix.one_mulVec]
  let equivL : (Fin n → ℤ) ≃ L :=
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).symm.toEquiv.trans b.repr.symm.toEquiv
  have hlhs_eq : (∑' y : L, (Real.exp (-Real.pi * ‖x + (y : E)‖ ^ 2 / s ^ 2) : ℂ)) =
      latGaussSumC B ξ := by
    rw [← equivL.tsum_eq]
    unfold latGaussSumC
    congr 1 with z
    congr 1
    have hrep : (equivL z : L) = ∑ j : Fin n, z j • b j := by
      simp [equivL, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply]
    have hnorm : ‖x + (equivL z : E)‖ ^ 2 =
        ∑ i : Fin n, (B0.mulVec (fun j => (z j : ℝ) + ξ j) i) ^ 2 := by
      rw [← e.repr.norm_map (x + (equivL z : E)), EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [map_add, PiLp.add_apply]
      have hy_coe : ((equivL z : L) : E) = ∑ j : Fin n, (z j : ℝ) • (b j : E) := by
        rw [hrep, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Int.cast_smul_eq_zsmul ℝ]
      rw [hy_coe, map_sum, piLp_sum_apply]
      simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
      rw [← congrFun hB0ξ i]
      simp only [B0, Matrix.of_apply, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hnorm]
    simp only [B, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    congr 1
    ring
  have hB0T_inv : B0⁻¹ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hB0
  have hB0T_mul : B0ᵀ * B0⁻¹ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul B0 (isUnit_iff_ne_zero.mpr hB0),
      Matrix.transpose_one]
  have hdual_mem : ∀ w : Fin n → ℤ,
      e.repr.symm (WithLp.toLp 2 (B0⁻¹ᵀ.mulVec (fun j => (w j : ℝ)))) ∈ dualLattice L := by
    intro w
    refine ⟨by rw [hfull]; trivial, fun u hu => ?_⟩
    let y : E := e.repr.symm (WithLp.toLp 2 (B0⁻¹ᵀ.mulVec (fun j => (w j : ℝ))))
    have hinner_b : ∀ j : Fin n, inner ℝ (b j : E) y = (w j : ℝ) := by
      intro j
      rw [← e.repr.inner_map_map (b j : E) y, EuclideanSpace.inner_eq_star_dotProduct]
      have hmul : (B0ᵀ.mulVec (B0⁻¹ᵀ.mulVec (fun k => (w k : ℝ)))) j = (w j : ℝ) := by
        rw [Matrix.mulVec_mulVec, hB0T_mul, Matrix.one_mulVec]
      rw [← hmul]
      simp only [y, LinearIsometryEquiv.apply_symm_apply, PiLp.toLp_apply, star_trivial, dotProduct,
        Matrix.mulVec, Matrix.transpose_apply, B0, Matrix.of_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hrep_u : (⟨u, hu⟩ : L) = ∑ j : Fin n, b.repr ⟨u, hu⟩ j • b j :=
      (b.sum_repr ⟨u, hu⟩).symm
    have hu_coe : u = ∑ j : Fin n, (b.repr ⟨u, hu⟩ j : ℝ) • (b j : E) := by
      have hsub := congrArg Subtype.val hrep_u
      rw [AddSubmonoidClass.coe_finsetSum] at hsub
      refine hsub.trans (Finset.sum_congr rfl fun j _ => ?_)
      simp [Int.cast_smul_eq_zsmul ℝ]
    refine ⟨∑ j : Fin n, b.repr ⟨u, hu⟩ j * w j, ?_⟩
    calc inner ℝ u y
        = inner ℝ (∑ j : Fin n, (b.repr ⟨u, hu⟩ j : ℝ) • (b j : E)) y := by
          conv_lhs => rw [hu_coe]
      _ = ∑ j : Fin n, (b.repr ⟨u, hu⟩ j : ℝ) * inner ℝ (b j : E) y := by
          simp only [sum_inner, real_inner_smul_left]
      _ = ∑ j : Fin n, (b.repr ⟨u, hu⟩ j : ℝ) * (w j : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => by rw [hinner_b j]
      _ = ((∑ j : Fin n, b.repr ⟨u, hu⟩ j * w j : ℤ) : ℝ) := by
          push_cast; rfl
  let toDual : (Fin n → ℤ) → dualLattice L := fun w =>
    ⟨e.repr.symm (WithLp.toLp 2 (B0⁻¹ᵀ.mulVec (fun j => (w j : ℝ)))), hdual_mem w⟩
  let fromDual : dualLattice L → (Fin n → ℤ) := fun y' j =>
    (y'.2.2 (b j : E) (b j).2).choose
  have hleft : Function.LeftInverse fromDual toDual := by
    intro w
    ext j
    dsimp [fromDual, toDual]
    have hspec := (hdual_mem w).2 (b j : E) (b j).2
    have hinner_b : inner ℝ (b j : E)
        (e.repr.symm (WithLp.toLp 2 (B0⁻¹ᵀ.mulVec (fun k => (w k : ℝ))))) = (w j : ℝ) := by
      rw [← e.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
      have hmul : (B0ᵀ.mulVec (B0⁻¹ᵀ.mulVec (fun k => (w k : ℝ)))) j = (w j : ℝ) := by
        rw [Matrix.mulVec_mulVec, hB0T_mul, Matrix.one_mulVec]
      rw [← hmul]
      simp only [LinearIsometryEquiv.apply_symm_apply, PiLp.toLp_apply, star_trivial, dotProduct,
        Matrix.mulVec, Matrix.transpose_apply, B0, Matrix.of_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    exact Int.cast_injective (hspec.choose_spec.symm.trans hinner_b)
  have hright : Function.RightInverse fromDual toDual := by
    intro y'
    ext1
    apply e.repr.injective
    ext i
    dsimp [toDual, fromDual]
    simp only [LinearIsometryEquiv.apply_symm_apply, PiLp.toLp_apply]
    have hBT : B0ᵀ.mulVec (fun k => e.repr (y' : E) k) =
        fun j => ((y'.2.2 (b j : E) (b j).2).choose : ℝ) := by
      ext j
      have hspec : inner ℝ (b j : E) (y' : E) = ((y'.2.2 (b j : E) (b j).2).choose : ℝ) :=
        (y'.2.2 (b j : E) (b j).2).choose_spec
      rw [← hspec, ← e.repr.inner_map_map (b j : E) (y' : E),
        EuclideanSpace.inner_eq_star_dotProduct]
      simp only [B0, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, star_trivial]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hB0Tdet : B0ᵀ.det ≠ 0 := by simpa [Matrix.det_transpose] using hB0
    have hvec : (fun j => ((y'.2.2 (b j : E) (b j).2).choose : ℝ)) =
        B0ᵀ.mulVec (fun k => e.repr (y' : E) k) := hBT.symm
    calc (B0⁻¹ᵀ.mulVec (fun j => ((y'.2.2 (b j : E) (b j).2).choose : ℝ))) i
        = (B0⁻¹ᵀ.mulVec (B0ᵀ.mulVec (fun k => e.repr (y' : E) k))) i := by
          rw [hvec]
      _ = ((B0ᵀ⁻¹ * B0ᵀ).mulVec (fun k => e.repr (y' : E) k)) i := by
          rw [Matrix.mulVec_mulVec, Matrix.transpose_nonsing_inv]
      _ = e.repr (y' : E) i := by
          rw [Matrix.nonsing_inv_mul B0ᵀ (isUnit_iff_ne_zero.mpr hB0Tdet), Matrix.one_mulVec]
  let equivDual : (Fin n → ℤ) ≃ dualLattice L := ⟨toDual, fromDual, hleft, hright⟩
  have hrhs_eq : latDualGaussSumC B ξ =
      ∑' y' : dualLattice L,
        (Real.exp (-Real.pi * s ^ 2 * ‖(y' : E)‖ ^ 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * inner ℝ (y' : E) x) := by
    rw [← equivDual.tsum_eq]
    unfold latDualGaussSumC
    congr 1 with w
    have hinvB : B⁻¹ᵀ = s • B0⁻¹ᵀ := by
      have hinv_s : B⁻¹ = s • B0⁻¹ := by
        refine Matrix.inv_eq_left_inv ?_
        dsimp [B]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul,
          Matrix.nonsing_inv_mul B0 (isUnit_iff_ne_zero.mpr hB0)]
      rw [hinv_s, Matrix.transpose_smul]
    have hnorm_y' : ‖(equivDual w : E)‖ ^ 2 =
        ∑ i : Fin n, (B0⁻¹ᵀ.mulVec (fun j => (w j : ℝ)) i) ^ 2 := by
      dsimp [equivDual, toDual]
      rw [← e.repr.norm_map, LinearIsometryEquiv.apply_symm_apply, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    have hinner_y' : inner ℝ (equivDual w : E) x = ∑ j : Fin n, (w j : ℝ) * ξ j := by
      dsimp [equivDual, toDual]
      rw [← e.repr.inner_map_map, LinearIsometryEquiv.apply_symm_apply,
        EuclideanSpace.inner_eq_star_dotProduct]
      have hdot : dotProduct (B0⁻¹ᵀ.mulVec (fun j => (w j : ℝ))) (fun i => e.repr x i) =
          dotProduct (fun j => (w j : ℝ)) (B0⁻¹.mulVec (fun i => e.repr x i)) := by
        rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
      rw [dotProduct_comm] at hdot
      simpa [ξ, dotProduct, star_trivial] using hdot
    rw [hinvB, hnorm_y', hinner_y']
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    congr 2
    ring_nf
  have hdetB_C : (1 / |B.det| : ℂ) = (s ^ Module.finrank ℝ E / latticeDet L : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, hdetB]
    push_cast
    rfl
  rw [hlhs_eq, ← hrhs_eq, ← hdetB_C]
  exact poisson_gaussian_matrix B hB ξ

/-- Unshifted Poisson summation for a full-rank discrete lattice `L ⊆ E` in `ℝ`. -/
theorem poisson_gaussian_lattice_real_zero (L : Submodule ℤ E) [DiscreteTopology L]
    (hfull : latticeSpan L = ⊤) {s : ℝ} (hs : 0 < s) :
    gaussSumScaleLattice s L 0 =
      (s ^ Module.finrank ℝ E / latticeDet L) *
        ∑' y' : dualLattice L, Real.exp (-Real.pi * s ^ 2 * ‖(y' : E)‖ ^ 2) := by
  have h := poisson_gaussian_lattice L hfull 0 hs
  simp only [zero_add, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one] at h
  have h' : (gaussSumScaleLattice s L 0 : ℂ) =
      (((s ^ Module.finrank ℝ E / latticeDet L) *
        ∑' y' : dualLattice L, Real.exp (-Real.pi * s ^ 2 * ‖(y' : E)‖ ^ 2) : ℝ) : ℂ) := by
    simpa only [gaussSumScaleLattice, gaussWeightScale, zero_add, Complex.ofReal_tsum,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow] using h
  exact Complex.ofReal_inj.mp h'

/-- Shifted scalar-width Gaussian sum over a full-rank discrete lattice is maximized at `x = 0`. -/
theorem gaussSumScaleLattice_le_zero (L : Submodule ℤ E) [DiscreteTopology L]
    (hfull : latticeSpan L = ⊤) (x : E) {s : ℝ} (hs : 0 < s) :
    gaussSumScaleLattice s L x ≤ gaussSumScaleLattice s L 0 := by
  let n := Module.finrank ℝ E
  obtain ⟨b0⟩ := exists_zBasis_of_discrete L
  have hrank : latticeRank L = n := by rw [latticeRank, hfull, finrank_top]
  let b : Module.Basis (Fin n) ℤ L := b0.reindex (Fin.castOrderIso hrank).toEquiv
  let e : OrthonormalBasis (Fin n) ℝ E := stdOrthonormalBasis ℝ E
  let bR : Module.Basis (Fin n) ℝ E := (zBasisToRealBasis b).map (LinearEquiv.ofTop (latticeSpan L) hfull)
  have hbR_apply : ∀ j : Fin n, bR j = (b j : E) := fun j => by
    simp [bR, zBasisToRealBasis_coe]
  let B0 : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => e.repr (b j : E) i)
  have hB0 : B0.det ≠ 0 := by
    have := basis_matrix_det_ne_zero e bR
    simpa [B0, Matrix.of_apply, hbR_apply] using this
  let B : Matrix (Fin n) (Fin n) ℝ := s⁻¹ • B0
  have hB : B.det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero n (inv_ne_zero hs.ne')) hB0
  let ξ : Fin n → ℝ := B0⁻¹.mulVec (fun i => e.repr x i)
  have hB0ξ : B0.mulVec ξ = fun i => e.repr x i := by
    dsimp [ξ]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B0 (isUnit_iff_ne_zero.mpr hB0),
      Matrix.one_mulVec]
  let equivL : (Fin n → ℤ) ≃ L :=
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).symm.toEquiv.trans b.repr.symm.toEquiv
  have hsum_eq : ∀ (x0 : E) (u : Fin n → ℝ),
      (∀ i, B0.mulVec u i = e.repr x0 i) →
      gaussSumScaleLattice s L x0 = latGaussSum B u := by
    intro x0 u hu
    unfold gaussSumScaleLattice gaussWeightScale latGaussSum
    rw [← equivL.tsum_eq]
    congr 1 with z
    congr 1
    have hrep : (equivL z : L) = ∑ j : Fin n, z j • b j := by
      simp [equivL, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply]
    have hy_coe : ((equivL z : L) : E) = ∑ j : Fin n, (z j : ℝ) • (b j : E) := by
      rw [hrep, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Int.cast_smul_eq_zsmul ℝ]
    have hnorm : ‖x0 + (equivL z : E)‖ ^ 2 =
        ∑ i : Fin n, (B0.mulVec (fun j => (z j : ℝ) + u j) i) ^ 2 := by
      rw [← e.repr.norm_map, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [map_add, PiLp.add_apply, hy_coe, map_sum, piLp_sum_apply]
      simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
      rw [← hu i]
      simp only [B0, Matrix.of_apply, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hnorm]
    simp only [B, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    ring
  rw [hsum_eq x ξ (fun i => congrFun hB0ξ i)]
  rw [hsum_eq 0 0 (fun i => by simp)]
  exact latGaussSum_le_zero B hB ξ

/-- **LRR Lemma 2.5 (`lem:RhoBoundInTermsOfDet`)** on an abstract finite-dimensional
inner product space, lower bound. -/
theorem rho_pos_gt_det_inv_lattice (L : Submodule ℤ E) [DiscreteTopology L]
    (hfull : latticeSpan L = ⊤) (hn : 1 ≤ Module.finrank ℝ E) {s : ℝ} (hs : 0 < s) :
    s ^ Module.finrank ℝ E / latticeDet L < gaussSumScaleLattice s L 0 := by
  let n := Module.finrank ℝ E
  obtain ⟨b0⟩ := exists_zBasis_of_discrete L
  have hrank : latticeRank L = n := by rw [latticeRank, hfull, finrank_top]
  let b : Module.Basis (Fin n) ℤ L := b0.reindex (Fin.castOrderIso hrank).toEquiv
  let e : OrthonormalBasis (Fin n) ℝ E := stdOrthonormalBasis ℝ E
  let bR : Module.Basis (Fin n) ℝ E := (zBasisToRealBasis b).map (LinearEquiv.ofTop (latticeSpan L) hfull)
  have hbR_apply : ∀ j : Fin n, bR j = (b j : E) := fun j => by
    simp [bR, zBasisToRealBasis_coe]
  let B0 : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => e.repr (b j : E) i)
  have hB0 : B0.det ≠ 0 := by
    have := basis_matrix_det_ne_zero e bR
    simpa [B0, Matrix.of_apply, hbR_apply] using this
  have hdetL : latticeDet L = |B0.det| := latticeDet_eq_abs_det_of_basis hfull e b
  let equivL : (Fin n → ℤ) ≃ L :=
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).symm.toEquiv.trans b.repr.symm.toEquiv
  have hsum_eq : gaussSumScaleLattice s L 0 =
      ∑' z : Fin n → ℤ,
        Real.exp (-Real.pi * (∑ i : Fin n, (B0.mulVec (fun j => (z j : ℝ)) i) ^ 2) / s ^ 2) := by
    unfold gaussSumScaleLattice gaussWeightScale
    rw [← equivL.tsum_eq]
    congr 1 with z
    congr 2
    have hrep : (equivL z : L) = ∑ j : Fin n, z j • b j := by
      simp [equivL, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply]
    have hy_coe : ((equivL z : L) : E) = ∑ j : Fin n, (z j : ℝ) • (b j : E) := by
      rw [hrep, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Int.cast_smul_eq_zsmul ℝ]
    rw [zero_add, ← e.repr.norm_map, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [hy_coe, map_sum, piLp_sum_apply]
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul, B0, Matrix.of_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hdetL, hsum_eq]
  exact rho_pos_gt_det_inv hn B0 hB0 hs

/-- **LRR Lemma 2.5 (`lem:RhoBoundInTermsOfDet`)** on an abstract finite-dimensional
inner product space, upper bound. -/
theorem rho_scale_le_max_lattice (L : Submodule ℤ E) [DiscreteTopology L]
    (hfull : latticeSpan L = ⊤) {s : ℝ} (hs : 0 < s) :
    gaussSumScaleLattice s L 0 ≤
      max 1 (s ^ Module.finrank ℝ E) * gaussSumScaleLattice 1 L 0 := by
  let n := Module.finrank ℝ E
  obtain ⟨b0⟩ := exists_zBasis_of_discrete L
  have hrank : latticeRank L = n := by rw [latticeRank, hfull, finrank_top]
  let b : Module.Basis (Fin n) ℤ L := b0.reindex (Fin.castOrderIso hrank).toEquiv
  let e : OrthonormalBasis (Fin n) ℝ E := stdOrthonormalBasis ℝ E
  let bR : Module.Basis (Fin n) ℝ E := (zBasisToRealBasis b).map (LinearEquiv.ofTop (latticeSpan L) hfull)
  have hbR_apply : ∀ j : Fin n, bR j = (b j : E) := fun j => by
    simp [bR, zBasisToRealBasis_coe]
  let B0 : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => e.repr (b j : E) i)
  have hB0 : B0.det ≠ 0 := by
    have := basis_matrix_det_ne_zero e bR
    simpa [B0, Matrix.of_apply, hbR_apply] using this
  let equivL : (Fin n → ℤ) ≃ L :=
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).symm.toEquiv.trans b.repr.symm.toEquiv
  have hsum_eq : ∀ t : ℝ, gaussSumScaleLattice t L 0 =
      ∑' z : Fin n → ℤ,
        Real.exp (-Real.pi * (∑ i : Fin n, (B0.mulVec (fun j => (z j : ℝ)) i) ^ 2) / t ^ 2) := by
    intro t
    unfold gaussSumScaleLattice gaussWeightScale
    rw [← equivL.tsum_eq]
    congr 1 with z
    congr 2
    have hrep : (equivL z : L) = ∑ j : Fin n, z j • b j := by
      simp [equivL, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply]
    have hy_coe : ((equivL z : L) : E) = ∑ j : Fin n, (z j : ℝ) • (b j : E) := by
      rw [hrep, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Int.cast_smul_eq_zsmul ℝ]
    rw [zero_add, ← e.repr.norm_map, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [hy_coe, map_sum, piLp_sum_apply]
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul, B0, Matrix.of_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hsum_eq s, hsum_eq 1]
  simpa using rho_scale_le_max B0 hB0 hs

end AbstractLattice

end RystsovSubexponentialMortality
