module

public import ShorterSubexpMortality.Defs
public import ShorterSubexpMortality.DifferenceBound
public import ShorterSubexpMortality.ModTwoDescent
public import ShorterSubexpMortality.IntegralReturnModel
public import ShorterSubexpMortality.FirstCutRankLoss
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

/-!
# Tame Rational Matrix Actions (§6, Corollary 4)

Formalizes Corollary 4 (`cor:tame`) of *Shorter subexponential zero words for finite
rational matrix monoids*:

For every *tame* rational matrix action `M : A → M_d(ℚ)` (`d ≥ 1`) — meaning every complex
eigenvalue of every word product `matrixWord M w` is either `0` or a root of unity (the
word monoid may be infinite) — the same `ordinaryExp` bound (Theorem 3, both `γ = 1` and
`γ = 2` Annals variants) and `shorterExp` / `annalsExp` mortality bounds (Theorem 1) hold.

Proof structure (following §6 of the manuscript):
1. Take a common `ℚ`-invariant flag `F` with irreducible quotients `V_i` (`exists_invariantSimpleFlag`).
2. On each irreducible quotient `M_i`, every word trace is a rational sum of `0` and roots of
   unity, hence an integer in `[-m_i, m_i]`.
3. Every matrix in the radical `R` of the trace pairing on `𝒜_i = span_ℚ {matrixWord M_i w}`
   has vanishing power traces `tr(X^t) = 0` (`t ≥ 1`), hence is nilpotent (by Vandermonde on
   distinct nonzero eigenvalues). By irreducibility of `V_i`, a nonzero nilpotent left ideal
   cannot exist (`R = 0`), so the trace pairing is nondegenerate and the quotient word monoid
   is finite.
4. Block-triangular flag additivity gives `minRank M = ∑ s_i` and `shortestMinRankLen M ≤ ∑ ℓ_i`.
   Applying `theorem_ordinary_minRank` to each finite quotient yields Corollary 4.
-/

set_option autoImplicit false

namespace ShorterSubexpMortality

open scoped BigOperators Matrix
open RystsovSubexponentialMortality

/-! ## Section 1: Nilpotency from Vanishing Power Traces and Integral Traces of Tame Matrices -/

section TraceTools

/-- If `A : Matrix (Fin m) (Fin m) ℂ` satisfies `∀ t ≥ 1, (A ^ t).trace = 0`, then every
eigenvalue of `A` is `0`, hence `A ^ m = 0`. -/
private lemma pow_eq_zero_of_trace_pow_eq_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (htr : ∀ t : ℕ, 1 ≤ t → (A ^ t).trace = 0) :
    A ^ m = 0 := by
  classical
  obtain ⟨U, T, hU, hU', hT_eq, hT_tri⟩ := exists_unitary_upperTriangular A
  have hT_pow : ∀ t : ℕ, T ^ t = Uᴴ * A ^ t * U := by
    intro t; induction t with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hU]
    | succ t ih =>
      rw [pow_succ, pow_succ, ih, hT_eq]
      calc (Uᴴ * A ^ t * U) * (Uᴴ * A * U)
        _ = Uᴴ * A ^ t * (U * Uᴴ) * A * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (A ^ t * A) * U := by rw [hU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hT_pow_tri : ∀ t : ℕ, (T ^ t).BlockTriangular id := by
    intro t; induction t with
    | zero => intro r c hcr; rw [pow_zero, Matrix.one_apply, ite_eq_right (ne_of_gt (show c < r from hcr))]
    | succ t ih => rw [pow_succ]; exact ih.mul hT_tri
  have hT_pow_diag : ∀ (t : ℕ) (i : Fin m), (T ^ t) i i = (T i i) ^ t := by
    intro t
    induction t with
    | zero => intro i; simp
    | succ t ih =>
      intro i
      rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [ih i, pow_succ]
      · intro j _ hji
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · rw [hT_pow_tri t hlt, zero_mul]
        · rw [hT_tri hgt, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum_pow : ∀ t : ℕ, 1 ≤ t → ∑ i : Fin m, (T i i) ^ t = 0 := by
    intro t ht
    have h1 : (T ^ t).trace = (A ^ t).trace := by
      rw [hT_pow t, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
    rw [htr t ht] at h1
    rw [Matrix.trace] at h1
    simpa only [Matrix.diag, hT_pow_diag t] using h1
  -- All diagonal entries of `T` are `0` (group by distinct nonzero values and apply Vandermonde!).
  have hdiag_zero : ∀ i : Fin m, T i i = 0 := by
    let vals : Finset ℂ := (Finset.univ.image fun i : Fin m => T i i).filter (· ≠ 0)
    by_cases hne : vals.Nonempty
    · exfalso
      let r := vals.card
      have hr_pos : 0 < r := Finset.card_pos.mpr hne
      let eV : Fin r ≃ vals := (Fintype.equivFinOfCardEq (Fintype.card_coe vals)).symm
      let lam : Fin r → ℂ := fun j => (eV j).1
      have hlam_inj : Function.Injective lam := fun a b hab => eV.injective (Subtype.ext hab)
      have hlam_ne0 : ∀ j : Fin r, lam j ≠ 0 := fun j => (Finset.mem_filter.mp (eV j).2).2
      let mult : Fin r → ℕ := fun j => (Finset.univ.filter fun i : Fin m => T i i = lam j).card
      have hmult_pos : ∀ j : Fin r, 0 < mult j := by
        intro j
        have hmem := (Finset.mem_filter.mp (eV j).2).1
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      -- For every `t` (`0 ≤ t < r`), `∑ j : Fin r, (mult j : ℂ) * lam j * (lam j) ^ t = 0`!
      have hlin : ∀ t : Fin r, ∑ j : Fin r, ((mult j : ℂ) * lam j) * (lam j) ^ t.1 = 0 := by
        intro t
        have h1 := hsum_pow (t.1 + 1) (Nat.succ_pos t.1)
        -- Group `∑ i, (T i i)^(t+1)` by value in `vals` (zero values contribute `0`).
        have hsplit : ∑ i : Fin m, (T i i) ^ (t.1 + 1) =
            ∑ v ∈ vals, ∑ i ∈ Finset.univ.filter (fun i : Fin m => T i i = v), (T i i) ^ (t.1 + 1) := by
          rw [← Finset.sum_biUnion]
          · symm
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
            by_cases h0 : T i i = 0
            · rw [h0, zero_pow (Nat.succ_ne_zero _)]
            · exfalso; apply hi
              rw [Finset.mem_biUnion]
              exact ⟨T i i, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, h0⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
          · intro v₁ _ v₂ _ hne_v
            rw [Function.onFun, Finset.disjoint_left]
            intro i hi₁ hi₂
            exact hne_v ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2)
        rw [hsplit] at h1
        have h2 : ∑ v ∈ vals, ∑ i ∈ Finset.univ.filter (fun i : Fin m => T i i = v), (T i i) ^ (t.1 + 1) =
            ∑ j : Fin r, ((mult j : ℂ) * lam j) * (lam j) ^ t.1 := by
          rw [← Finset.sum_coe_sort vals, ← eV.sum_comp]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hconst : ∑ i ∈ Finset.univ.filter (fun i : Fin m => T i i = lam j), (T i i) ^ (t.1 + 1) =
              ∑ _i ∈ Finset.univ.filter (fun i : Fin m => T i i = lam j), (lam j) ^ (t.1 + 1) :=
            Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
          rw [hconst, Finset.sum_const, nsmul_eq_mul, pow_succ']
          dsimp only [mult]; ring
        rw [← h2]; exact h1
      -- Vandermonde matrix `(Matrix.vandermonde lam)ᵀ` kills the nonzero vector `fun j => (mult j : ℂ) * lam j`!
      let V := (Matrix.vandermonde lam)ᵀ
      let c : Fin r → ℂ := fun j => (mult j : ℂ) * lam j
      have hVc : V.mulVec c = 0 := by
        funext t
        simp only [V, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
          Pi.zero_apply, c]
        rw [← hlin t]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hdet_ne : V.det ≠ 0 := by
        rw [Matrix.det_transpose, Matrix.det_vandermonde]
        refine Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun i hi => ?_
        have hlt : j < i := Finset.mem_Ioi.mp hi
        exact sub_ne_zero.mpr fun h => (ne_of_gt hlt) (hlam_inj h)
      have hc0 : c = 0 := by
        have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hdet_ne
        have := congrArg V⁻¹.mulVec hVc
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using this
      let j0 : Fin r := ⟨0, hr_pos⟩
      have hj0 := congrFun hc0 j0
      dsimp only [c, Pi.zero_apply] at hj0
      have hmj : (mult j0 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hmult_pos j0).ne'
      exact mul_ne_zero hmj (hlam_ne0 j0) hj0
    · intro i
      by_contra h0
      exact hne ⟨T i i, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, h0⟩⟩
  -- Strictly upper triangular `m × m` matrix satisfies `T ^ m = 0`!
  have hT_nil : ∀ (t : ℕ) (r c : Fin m), c.1 < r.1 + t → (T ^ t) r c = 0 := by
    intro t
    induction t with
    | zero =>
      intro r c hlt
      rw [pow_zero, Matrix.one_apply, ite_eq_right (by intro h; subst h; omega)]
    | succ t ih =>
      intro r c hlt
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j.1 < r.1 + t
      · rw [ih r j hj, zero_mul]
      · have hcj : c.1 ≤ j.1 := by omega
        by_cases heq : c = j
        · subst heq; rw [hdiag_zero c, mul_zero]
        · have hlt_cj : c < j := Fin.lt_def.mpr (lt_of_le_of_ne hcj (Fin.val_ne_of_ne heq))
          rw [hT_tri hlt_cj, mul_zero]
  have hTm : T ^ m = 0 := by
    ext r c; exact hT_nil m r c (by omega)
  have hAm := hT_pow m
  rw [hTm] at hAm
  calc A ^ m = 1 * A ^ m * 1 := by simp
    _ = (U * Uᴴ) * A ^ m * (U * Uᴴ) := by rw [hU']
    _ = U * (Uᴴ * A ^ m * U) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * 0 * Uᴴ := by rw [← hAm]
    _ = 0 := by simp

/-- If every complex eigenvalue of `X : Matrix (Fin m) (Fin m) ℚ` is `0` or a root of unity,
then `X.trace` is an integer in `[-m, m]`. -/
private lemma trace_int_bounded_of_tame {m : ℕ} (X : Matrix (Fin m) (Fin m) ℚ)
    (htame : ∀ μ : ℂ, Polynomial.IsRoot (X.map (algebraMap ℚ ℂ)).charpoly μ →
      μ = 0 ∨ ∃ n : ℕ, 0 < n ∧ μ ^ n = 1) :
    ∃ z : ℤ, X.trace = (z : ℚ) ∧ -(m : ℤ) ≤ z ∧ z ≤ (m : ℤ) := by
  let Xℂ := X.map (algebraMap ℚ ℂ)
  obtain ⟨U, T, hU, hU', hT_eq, hT_tri⟩ := exists_unitary_upperTriangular Xℂ
  have hT_cp : T.charpoly = Xℂ.charpoly := by
    rw [hT_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  have hT_tr : T.trace = (X.trace : ℂ) := by
    have h1 : T.trace = Xℂ.trace := by
      rw [hT_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Xℂ, Matrix.map_apply, eq_ratCast, Rat.cast_sum]
  have hdiag_tame : ∀ i : Fin m, T i i = 0 ∨ ∃ n : ℕ, 0 < n ∧ (T i i) ^ n = 1 := by
    intro i
    apply htame (T i i)
    rw [← hT_cp, Polynomial.IsRoot.def, Matrix.eval_charpoly]
    let M := Matrix.diagonal (fun _ : Fin m => T i i) - T
    have hM_tri : M.BlockTriangular id := by
      intro r c hcr
      have hne : r ≠ c := ne_of_gt hcr
      have hT0 : T r c = 0 := hT_tri hcr
      simp [M, hne, hT0]
    change M.det = 0
    rw [Matrix.det_of_isUpperTriangular hM_tri]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [M])
  have hdiag_int : ∀ i : Fin m, IsIntegral ℤ (T i i) := by
    intro i
    rcases hdiag_tame i with h0 | ⟨n, hn, hpow⟩
    · rw [h0]; exact isIntegral_zero
    · refine ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', ?_⟩
      simp [hpow]
  have htr_int_C : IsIntegral ℤ ((X.trace : ℚ) : ℂ) := by
    rw [← hT_tr, Matrix.trace]
    exact Finset.sum_induction (fun i => T i i) (IsIntegral ℤ)
      (fun _ _ => IsIntegral.add) isIntegral_zero (fun i _ => hdiag_int i)
  have htr_int_Q : IsIntegral ℤ X.trace := by
    rcases htr_int_C with ⟨p, hp_mon, hp_eval⟩
    refine ⟨p, hp_mon, ?_⟩
    apply Rat.cast_injective (α := ℂ)
    rw [Rat.cast_zero, ← hp_eval]
    have hcomp : Polynomial.eval₂ (algebraMap ℤ ℂ) (X.trace : ℂ) p =
        ((Polynomial.eval₂ (algebraMap ℤ ℚ) X.trace p : ℚ) : ℂ) := by
      have h1 := Polynomial.hom_eval₂ p (algebraMap ℤ ℚ) (algebraMap ℚ ℂ) X.trace
      have h2 : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := by ext; simp
      rw [h2] at h1
      simpa using h1.symm
    simpa [Polynomial.aeval_def] using hcomp.symm
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp htr_int_Q
  have hnorm_le : ‖(X.trace : ℂ)‖ ≤ (m : ℝ) := by
    rw [← hT_tr, Matrix.trace]
    calc ‖∑ i : Fin m, T i i‖ ≤ ∑ i : Fin m, ‖T i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          rcases hdiag_tame i with h0 | ⟨n, hn, hpow⟩
          · rw [h0, norm_zero]; norm_num
          · have h1 : ‖T i i‖ ^ n = 1 := by rw [← norm_pow, hpow, norm_one]
            by_contra hgt; push Not at hgt
            have : 1 < ‖T i i‖ ^ n := one_lt_pow₀ hgt hn.ne'
            linarith
      _ = (m : ℝ) := by simp
  have hz_eq : X.trace = (z : ℚ) := by simpa using hz.symm
  have hz_abs : |(z : ℝ)| ≤ (m : ℝ) := by
    rw [hz_eq] at hnorm_le
    simpa [Complex.norm_intCast] using hnorm_le
  have hz_lo : -(m : ℤ) ≤ z := by
    have : -(m : ℝ) ≤ (z : ℝ) := (abs_le.mp hz_abs).1
    exact_mod_cast this
  have hz_hi : z ≤ (m : ℤ) := by
    have : (z : ℝ) ≤ (m : ℝ) := (abs_le.mp hz_abs).2
    exact_mod_cast this
  exact ⟨z, hz_eq, hz_lo, hz_hi⟩

/-- **Finite quotient monoid for an irreducible tame rational action (§6)**:
If `M : A → M_m(ℚ)` (`m ≥ 1`) is tame and acts irreducibly on `Fin m → ℚ`,
then `Set.range (matrixWord M)` is finite. -/
theorem finite_of_irreducible_tame {A : Type*} {m : ℕ} (_hm : 1 ≤ m)
    (M : A → Matrix (Fin m) (Fin m) ℚ)
    (htame : IsTameRationalAction M)
    (hirr : ∀ U : Submodule ℚ (Fin m → ℚ), (∀ a : A, ∀ x ∈ U, (M a).mulVec x ∈ U) → U = ⊥ ∨ U = ⊤) :
    (Set.range (matrixWord M)).Finite := by
  classical
  -- Word algebra `𝒜 := span_ℚ (Set.range (matrixWord M))`.
  let 𝒜 : Submodule ℚ (Matrix (Fin m) (Fin m) ℚ) := Submodule.span ℚ (Set.range (matrixWord M))
  have h𝒜_mul : ∀ X ∈ 𝒜, ∀ Y ∈ 𝒜, X * Y ∈ 𝒜 := by
    intro X hX Y hY
    induction hX using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨w₁, rfl⟩
      induction hY using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨w₂, rfl⟩
        rw [← matrixWord_append]
        exact Submodule.subset_span ⟨w₁ ++ w₂, rfl⟩
      | zero => rw [Matrix.mul_zero]; exact 𝒜.zero_mem
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [Matrix.mul_add]; exact 𝒜.add_mem ih₁ ih₂
      | smul c y _ ih => rw [Matrix.mul_smul]; exact 𝒜.smul_mem c ih
    | zero => rw [Matrix.zero_mul]; exact 𝒜.zero_mem
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [Matrix.add_mul]; exact 𝒜.add_mem ih₁ ih₂
    | smul c x _ ih => rw [Matrix.smul_mul]; exact 𝒜.smul_mem c ih
  have h𝒜_one : (1 : Matrix (Fin m) (Fin m) ℚ) ∈ 𝒜 :=
    Submodule.subset_span ⟨[], matrixWord_nil M⟩
  -- Trace pairing is nondegenerate on `𝒜`: if `X ∈ 𝒜` and `∀ Y ∈ 𝒜, (X * Y).trace = 0`, then `X = 0`!
  have htr_nondeg : ∀ X ∈ 𝒜, (∀ Y ∈ 𝒜, (X * Y).trace = 0) → X = 0 := by
    intro X hX hX_rad
    -- Define the left ideal `R := {Z ∈ 𝒜 | ∀ Y ∈ 𝒜, (Z * Y).trace = 0}`.
    have hR_nil : ∀ Z ∈ 𝒜, (∀ Y ∈ 𝒜, (Z * Y).trace = 0) → Z ^ m = 0 := by
      intro Z hZ hZ_rad
      have hZ_pow_mem : ∀ k : ℕ, Z ^ k ∈ 𝒜 := by
        intro k; induction k with
        | zero => exact h𝒜_one
        | succ k ih => rw [pow_succ']; exact h𝒜_mul Z hZ _ ih
      have hpow_map : ∀ k : ℕ, (Z.map (algebraMap ℚ ℂ)) ^ k = (Z ^ k).map (algebraMap ℚ ℂ) := by
        intro k; induction k with
        | zero => exact (Matrix.map_one (algebraMap ℚ ℂ) (map_zero _) (map_one _)).symm
        | succ k ih => rw [pow_succ, pow_succ, ih, Matrix.map_mul]
      have htr_pow : ∀ t : ℕ, 1 ≤ t → ((Z.map (algebraMap ℚ ℂ)) ^ t).trace = 0 := by
        intro t ht
        have htr0 : (Z ^ t).trace = 0 := by
          cases t with
          | zero => omega
          | succ t =>
            rw [pow_succ']
            exact hZ_rad (Z ^ t) (hZ_pow_mem t)
        rw [hpow_map t]
        simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, eq_ratCast, ← Rat.cast_sum]
        have : ∑ i : Fin m, (Z ^ t) i i = (Z ^ t).trace := rfl
        rw [this, htr0, Rat.cast_zero]
      have hZm_C : (Z.map (algebraMap ℚ ℂ)) ^ m = 0 :=
        pow_eq_zero_of_trace_pow_eq_zero (Z.map (algebraMap ℚ ℂ)) htr_pow
      rw [hpow_map m] at hZm_C
      ext i j
      exact Rat.cast_injective (α := ℂ) (by simpa using congrFun (congrFun hZm_C i) j)
    by_contra hX_ne
    have hex_v : ∃ v : Fin m → ℚ, X.mulVec v ≠ 0 := by
      by_contra hall; push Not at hall
      apply hX_ne; ext i j
      have := congrFun (hall (Pi.single j 1)) i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
    rcases hex_v with ⟨v, hXv_ne⟩
    -- Orbit `U := {B.mulVec (X.mulVec v) | B ∈ 𝒜}` is a nonzero `M`-invariant subspace, hence `⊤`!
    let U : Submodule ℚ (Fin m → ℚ) :=
      { carrier := {y | ∃ B ∈ 𝒜, B.mulVec (X.mulVec v) = y}
        add_mem' := by rintro _ _ ⟨B₁, hB₁, rfl⟩ ⟨B₂, hB₂, rfl⟩; exact ⟨B₁ + B₂, 𝒜.add_mem hB₁ hB₂, Matrix.add_mulVec ..⟩
        zero_mem' := ⟨0, 𝒜.zero_mem, Matrix.zero_mulVec _⟩
        smul_mem' := by rintro c _ ⟨B, hB, rfl⟩; exact ⟨c • B, 𝒜.smul_mem c hB, Matrix.smul_mulVec ..⟩ }
    have hU_inv : ∀ a : A, ∀ y ∈ U, (M a).mulVec y ∈ U := by
      rintro a _ ⟨B, hB, rfl⟩
      refine ⟨M a * B, h𝒜_mul (M a) (Submodule.subset_span ⟨[a], matrixWord_singleton M a⟩) B hB, ?_⟩
      simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hU_ne_bot : U ≠ ⊥ := by
      intro hbot
      have hmem : X.mulVec v ∈ U := ⟨1, h𝒜_one, Matrix.one_mulVec _⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hXv_ne hmem
    have hU_top : U = ⊤ := (hirr U hU_inv).resolve_left hU_ne_bot
    have hv_mem : v ∈ U := hU_top.symm ▸ Submodule.mem_top
    rcases hv_mem with ⟨B, hB, hBXv⟩
    -- Set `Z := B * X ∈ 𝒜`: `Z` is in the radical (since `(B X Y).trace = (X (Y B)).trace = 0`), so `Z ^ m = 0`,
    -- contradicting `Z ^ m *ᵥ v = v ≠ 0`!
    let Z := B * X
    have hZ_mem : Z ∈ 𝒜 := h𝒜_mul B hB X hX
    have hZ_rad : ∀ Y ∈ 𝒜, (Z * Y).trace = 0 := by
      intro Y hY
      calc (B * X * Y).trace = (B * (X * Y)).trace := by rw [Matrix.mul_assoc]
        _ = ((X * Y) * B).trace := Matrix.trace_mul_comm _ _
        _ = (X * (Y * B)).trace := by rw [Matrix.mul_assoc]
        _ = 0 := hX_rad (Y * B) (h𝒜_mul Y hY B hB)
    have hZm : Z ^ m = 0 := hR_nil Z hZ_mem hZ_rad
    have hZ_fix : ∀ t : ℕ, (Z ^ t).mulVec v = v := by
      intro t; induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
        change (B * X).mulVec v = v
        rw [← Matrix.mulVec_mulVec, hBXv]
    have hv0 : v = 0 := by
      have := hZ_fix m; rw [hZm, Matrix.zero_mulVec] at this; exact this.symm
    exact hXv_ne (by rw [hv0, Matrix.mulVec_zero])
  -- Pick a finite `ℚ`-spanning set of `𝒜` consisting of word matrices `u_1, ..., u_r`!
  obtain ⟨S_bas, hS_sub, hS_span, hS_lin⟩ := exists_linearIndependent ℚ (Set.range (matrixWord M))
  have hS_fin : S_bas.Finite := by
    have : Finite S_bas := Module.Finite.finite_basis (Module.Basis.span hS_lin)
    exact Set.toFinite S_bas
  let F_bas := hS_fin.toFinset
  have hF_words : ∀ B ∈ F_bas, ∃ u : List A, matrixWord M u = B := fun B hB =>
    hS_sub (hS_fin.mem_toFinset.mp hB)
  choose u_bas hu_bas using hF_words
  -- Map `X ∈ Set.range (matrixWord M)` to `fun B : F_bas => ((X * B.1).trace)` in `F_bas → Icc (-m) m`!
  have htr_mem : ∀ X ∈ Set.range (matrixWord M), ∀ B : F_bas,
      ∃ z ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (X * B.1).trace = (z : ℚ) := by
    rintro _ ⟨w, rfl⟩ B
    have hprod : matrixWord M w * B.1 = matrixWord M (w ++ u_bas B.1 B.2) := by
      rw [matrixWord_append, hu_bas B.1 B.2]
    rw [hprod]
    obtain ⟨z, hz_eq, hz_lo, hz_hi⟩ := trace_int_bounded_of_tame (matrixWord M (w ++ u_bas B.1 B.2))
      (htame (w ++ u_bas B.1 B.2))
    exact ⟨z, Finset.mem_Icc.mpr ⟨hz_lo, hz_hi⟩, hz_eq⟩
  let φ : Set.range (matrixWord M) → (F_bas → Finset.Icc (-(m : ℤ)) (m : ℤ)) :=
    fun X B => ⟨(htr_mem X.1 X.2 B).choose, (htr_mem X.1 X.2 B).choose_spec.1⟩
  have hφ_inj : Function.Injective φ := by
    intro X₁ X₂ hEq
    apply Subtype.ext
    have hdiff_mem : X₁.1 - X₂.1 ∈ 𝒜 := 𝒜.sub_mem (Submodule.subset_span X₁.2) (Submodule.subset_span X₂.2)
    have hdiff_rad : ∀ Y ∈ 𝒜, ((X₁.1 - X₂.1) * Y).trace = 0 := by
      intro Y hY
      have hY_span : Y ∈ Submodule.span ℚ S_bas := by rw [hS_span]; exact hY
      refine Submodule.span_induction (p := fun Y _ => ((X₁.1 - X₂.1) * Y).trace = 0) ?_
        (by rw [Matrix.mul_zero, Matrix.trace_zero])
        (fun a b _ _ ha hb => by rw [Matrix.mul_add, Matrix.trace_add, ha, hb, add_zero])
        (fun c a _ ha => by rw [Matrix.mul_smul, Matrix.trace_smul, ha, smul_zero]) hY_span
      intro B hB
      have hBF : B ∈ F_bas := hS_fin.mem_toFinset.mpr hB
      have h1 := (htr_mem X₁.1 X₁.2 ⟨B, hBF⟩).choose_spec.2
      have h2 := (htr_mem X₂.1 X₂.2 ⟨B, hBF⟩).choose_spec.2
      have hval : (φ X₁ ⟨B, hBF⟩).1 = (φ X₂ ⟨B, hBF⟩).1 := congrArg Subtype.val (congrFun hEq ⟨B, hBF⟩)
      rw [Matrix.sub_mul, Matrix.trace_sub, h1, h2]
      change ((φ X₁ ⟨B, hBF⟩).1 : ℚ) - ((φ X₂ ⟨B, hBF⟩).1 : ℚ) = 0
      rw [hval, sub_self]
    exact sub_eq_zero.mp (htr_nondeg _ hdiff_mem hdiff_rad)
  have : Finite (Set.range (matrixWord M)) := Finite.of_injective φ hφ_inj
  exact Set.toFinite _

end TraceTools

/-! ## Section 2: Block-Triangular Flag Rank Additivity and Concatenation -/

section FlagRankBlock

/-- For any endomorphism `g` preserving `L ≤ W`, `rank g ≥ rank (g|_L) + rank (g|_{W/L})`. -/
private lemma rank_ge_restrict_add_quotient {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (g : Module.End K W) (L : Submodule K W)
    (hL : ∀ x ∈ L, g x ∈ L) :
    Module.finrank K (LinearMap.range (LinearMap.restrict g hL)) +
      Module.finrank K (LinearMap.range (Submodule.mapQ L L g (fun x hx => hL x hx))) ≤
      Module.finrank K (LinearMap.range g) := by
  let R := LinearMap.range g
  let φ : R →ₗ[K] (W ⧸ L) := L.mkQ.comp R.subtype
  have hadd : Module.finrank K (LinearMap.range φ) + Module.finrank K (LinearMap.ker φ) =
      Module.finrank K (LinearMap.range g) := LinearMap.finrank_range_add_finrank_ker φ
  have hrng_eq : LinearMap.range φ = LinearMap.range (Submodule.mapQ L L g (fun x hx => hL x hx)) := by
    ext y
    simp only [LinearMap.mem_range, φ, LinearMap.comp_apply, Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩
      exact ⟨L.mkQ x, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨x, rfl⟩ := L.mkQ_surjective q
      exact ⟨⟨g x, ⟨x, rfl⟩⟩, rfl⟩
  have hker_ge : Module.finrank K (LinearMap.range (LinearMap.restrict g hL)) ≤
      Module.finrank K (LinearMap.ker φ) := by
    let ι : LinearMap.range (LinearMap.restrict g hL) →ₗ[K] LinearMap.ker φ :=
      { toFun := fun y => ⟨⟨y.1.1, by
            rcases y.2 with ⟨x, hx⟩
            exact ⟨x.1, congrArg Subtype.val hx⟩⟩,
            by
              change L.mkQ y.1.1 = 0
              rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr y.1.2]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hι_inj : Function.Injective ι := fun a b hab =>
      Subtype.ext (Subtype.ext (congrArg (fun z => z.1.1) hab))
    exact LinearMap.finrank_le_finrank_of_injective hι_inj
  rw [hrng_eq] at hadd
  omega

/-- For two endomorphisms `g₁, g₂` both preserving `L ≤ W`,
`rank (g₁ ∘ g₂) ≤ rank (g₁|_L) + rank (g₂|_{W/L})`. -/
private lemma rank_comp_le_restrict_add_quotient {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (g₁ g₂ : Module.End K W) (L : Submodule K W)
    (h1 : ∀ x ∈ L, g₁ x ∈ L) (h2 : ∀ x ∈ L, g₂ x ∈ L) :
    Module.finrank K (LinearMap.range (g₁ * g₂)) ≤
      Module.finrank K (LinearMap.range (LinearMap.restrict g₁ h1)) +
      Module.finrank K (LinearMap.range (Submodule.mapQ L L g₂ (fun x hx => h2 x hx))) := by
  obtain ⟨M, hLM⟩ := Submodule.exists_isCompl L
  let eW : (L × M) ≃ₗ[K] W := Submodule.prodEquivOfIsCompl L M hLM
  let pL : Module.End K W := L.subtype.comp ((LinearMap.fst K L M).comp eW.symm.toLinearMap)
  let pM : Module.End K W := M.subtype.comp ((LinearMap.snd K L M).comp eW.symm.toLinearMap)
  have hsplit : pL + pM = 1 := by
    apply LinearMap.ext; intro x
    have h1 := eW.apply_symm_apply x
    change ((eW.symm x).1 : W) + ((eW.symm x).2 : W) = x
    exact h1
  have hcomp_split : g₁ * g₂ = (g₁ * pL * g₂) + (g₁ * pM * g₂) := by
    calc g₁ * g₂ = g₁ * 1 * g₂ := by simp
      _ = g₁ * (pL + pM) * g₂ := by rw [← hsplit]
      _ = (g₁ * pL * g₂) + (g₁ * pM * g₂) := by rw [mul_add, add_mul]
  have hrng_sub : LinearMap.range (g₁ * g₂) ≤
      LinearMap.range (g₁ * pL * g₂) ⊔ LinearMap.range (g₁ * pM * g₂) := by
    rw [hcomp_split]
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hle_sum : Module.finrank K (LinearMap.range (g₁ * g₂)) ≤
      Module.finrank K (LinearMap.range (g₁ * pL * g₂)) +
      Module.finrank K (LinearMap.range (g₁ * pM * g₂)) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (g₁ * pL * g₂)) (LinearMap.range (g₁ * pM * g₂))
    have hmono := Submodule.finrank_mono hrng_sub
    omega
  have hterm1 : Module.finrank K (LinearMap.range (g₁ * pL * g₂)) ≤
      Module.finrank K (LinearMap.range (LinearMap.restrict g₁ h1)) := by
    have hsub : LinearMap.range (g₁ * pL * g₂) ≤
        Submodule.map L.subtype (LinearMap.range (LinearMap.restrict g₁ h1)) := by
      rintro _ ⟨x, rfl⟩
      refine ⟨LinearMap.restrict g₁ h1 (eW.symm (g₂ x)).1, ⟨(eW.symm (g₂ x)).1, rfl⟩, rfl⟩
    calc Module.finrank K (LinearMap.range (g₁ * pL * g₂))
      _ ≤ Module.finrank K (Submodule.map L.subtype (LinearMap.range (LinearMap.restrict g₁ h1))) :=
          Submodule.finrank_mono hsub
      _ ≤ Module.finrank K (LinearMap.range (LinearMap.restrict g₁ h1)) :=
          Submodule.finrank_map_le _ _
  have hterm2 : Module.finrank K (LinearMap.range (g₁ * pM * g₂)) ≤
      Module.finrank K (LinearMap.range (Submodule.mapQ L L g₂ (fun x hx => h2 x hx))) := by
    let eQ : M ≃ₗ[K] (W ⧸ L) := (Submodule.quotientEquivOfIsCompl L M hLM).symm
    have hpMg2 : pM * g₂ = M.subtype.comp (eQ.symm.toLinearMap.comp
        ((Submodule.mapQ L L g₂ (fun x hx => h2 x hx)).comp L.mkQ)) := by
      apply LinearMap.ext; intro x
      change ((eW.symm (g₂ x)).2 : W) = (eQ.symm (L.mkQ (g₂ x)) : W)
      congr 1
      apply eQ.injective
      rw [LinearEquiv.apply_symm_apply]
      have hdecomp := eW.apply_symm_apply (g₂ x)
      conv_rhs => rw [← hdecomp]
      change L.mkQ ((eW.symm (g₂ x)).2 : W) =
        L.mkQ (((eW.symm (g₂ x)).1 : W) + ((eW.symm (g₂ x)).2 : W))
      rw [map_add]
      simp only [Submodule.mkQ_apply]
      rw [(Submodule.Quotient.mk_eq_zero L).mpr (eW.symm (g₂ x)).1.2, zero_add]
    calc Module.finrank K (LinearMap.range (g₁ * pM * g₂))
      _ = Module.finrank K (LinearMap.range (g₁.comp (pM * g₂))) := by rw [mul_assoc]; rfl
      _ ≤ Module.finrank K (LinearMap.range (pM * g₂)) := by
            rw [LinearMap.range_comp]; exact Submodule.finrank_map_le _ _
      _ = Module.finrank K (LinearMap.range ((M.subtype.comp eQ.symm.toLinearMap).comp
            ((Submodule.mapQ L L g₂ (fun x hx => h2 x hx)).comp L.mkQ))) := by
            rw [hpMg2]; rfl
      _ ≤ Module.finrank K (LinearMap.range ((Submodule.mapQ L L g₂ (fun x hx => h2 x hx)).comp L.mkQ)) := by
            rw [LinearMap.range_comp]; exact Submodule.finrank_map_le _ _
      _ ≤ Module.finrank K (LinearMap.range (Submodule.mapQ L L g₂ (fun x hx => h2 x hx))) :=
            Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  omega

end FlagRankBlock

/-! ## Section 3: Corollary 4 (`cor:tame`) -/

section TameCorollary

/-- **Corollary 4 (`cor:tame`, `γ = 1`)**:
For every tame rational matrix action `M : A → M_d(ℚ)` (`d ≥ 1`) — whose word monoid may be
infinite — the `ordinaryExp` minimum-rank length bound of Theorem 3 holds with an absolute constant. -/
theorem corollary_tame_ordinary.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (_ : 1 ≤ d) {A : Type u}
      (M : A → Matrix (Fin d) (Fin d) ℚ),
      IsTameRationalAction M →
      Real.log (1 + (shortestMinRankLen M : ℝ)) ≤ C * ordinaryExp d (minRank M) := by
  obtain ⟨C, hC_pos, hord⟩ := theorem_ordinary_minRank.{u}
  refine ⟨C + 4, by linarith, ?_⟩
  intro d hd A M htame
  classical
  let s := minRank M
  let b := d - s
  have hs_le_d : s ≤ d := minRank_le_dim M
  by_cases hsd : s = d
  · have h0 := shortestMinRankLen_eq_zero_of_minRank_eq_dim hsd
    rw [h0]; simp only [Nat.cast_zero, add_zero, Real.log_one]
    have hL : 0 ≤ logDim d := (logDim_pos hd).le
    have : 0 ≤ ordinaryExp d s := le_min (by positivity) (by positivity)
    exact mul_nonneg (by linarith) this
  · have hlt : s < d := lt_of_le_of_ne hs_le_d hsd
    have hb_pos : 1 ≤ b := by omega
    -- Take a common `ℚ`-invariant flag `F` with simple quotients.
    let T_M : A → Module.End ℚ (Fin d → ℚ) := fun a => (M a).mulVecLin
    obtain ⟨F⟩ := exists_invariantSimpleFlag T_M
    have hF_inv_word : ∀ (w : List A) (i : Fin (F.len + 1)) (x : Fin d → ℚ),
        x ∈ F.sub i → (matrixWord M w).mulVecLin x ∈ F.sub i := by
      intro w
      induction w with
      | nil => intro i x hx; simpa [matrixWord_nil] using hx
      | cons a w ih =>
        intro i x hx
        rw [matrixWord_cons, Matrix.mulVecLin_mul, LinearMap.comp_apply]
        exact F.inv i a _ (ih i x hx)
    -- For each quotient `i : Fin F.len`, construct its `m_i × m_i` rational action `M_q i`.
    let Vq (i : Fin F.len) := F.sub i.succ ⧸ (F.sub i.castSucc).comap (F.sub i.succ).subtype
    let mq (i : Fin F.len) : ℕ := Module.finrank ℚ (Vq i)
    let bq (i : Fin F.len) := Module.finBasis ℚ (Vq i)
    let qEnd (i : Fin F.len) (w : List A) : Module.End ℚ (Vq i) :=
      flagQuotEnd (F.mono i).le (matrixWord M w).mulVecLin
        (hF_inv_word w i.castSucc) (hF_inv_word w i.succ)
    let Mq (i : Fin F.len) (a : A) : Matrix (Fin (mq i)) (Fin (mq i)) ℚ :=
      LinearMap.toMatrix (bq i) (bq i) (qEnd i [a])
    have hMq_word : ∀ (i : Fin F.len) (w : List A),
        matrixWord (Mq i) w = LinearMap.toMatrix (bq i) (bq i) (qEnd i w) := by
      intro i w
      induction w with
      | nil =>
        have h1 : qEnd i [] = 1 := by
          apply LinearMap.ext; intro y
          induction y using Submodule.Quotient.induction_on with
          | _ x =>
            change Submodule.Quotient.mk (⟨(1 : Matrix (Fin d) (Fin d) ℚ).mulVec x.1, _⟩ : F.sub i.succ) =
              Submodule.Quotient.mk x
            congr 1; apply Subtype.ext; simp
        rw [matrixWord_nil, h1, LinearMap.toMatrix_one]
      | cons a w ih =>
        have hmul : qEnd i (a :: w) = qEnd i [a] * qEnd i w := by
          apply LinearMap.ext; intro y
          induction y using Submodule.Quotient.induction_on with
          | _ x =>
            change Submodule.Quotient.mk (⟨(matrixWord M (a :: w)).mulVec x.1, _⟩ : F.sub i.succ) =
              Submodule.Quotient.mk (⟨(matrixWord M [a]).mulVec ((matrixWord M w).mulVec x.1), _⟩ : F.sub i.succ)
            congr 1; apply Subtype.ext
            change (matrixWord M (a :: w)) *ᵥ x.1 = matrixWord M [a] *ᵥ (matrixWord M w *ᵥ x.1)
            rw [matrixWord_cons, matrixWord_singleton, Matrix.mulVec_mulVec]
        rw [matrixWord_cons, ih, hmul, LinearMap.toMatrix_mul]
    have hMq_rank : ∀ (i : Fin F.len) (w : List A),
        (matrixWord (Mq i) w).rank = Module.finrank ℚ (LinearMap.range (qEnd i w)) := by
      intro i w
      rw [hMq_word i w]
      have hconj : (LinearMap.toMatrix (bq i) (bq i) (qEnd i w)).mulVecLin =
          (bq i).equivFun.toLinearMap ∘ₗ qEnd i w ∘ₗ (bq i).equivFun.symm.toLinearMap := by
        apply LinearMap.ext; intro x; funext j
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Matrix.mulVecLin_apply,
          Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply, Module.Basis.equivFun_apply]
        have hx : (bq i).equivFun.symm x = ∑ t, x t • (bq i) t := (bq i).equivFun_symm_apply x
        rw [hx, map_sum, map_sum, FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun t _ => by
          rw [map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [← Matrix.finrank_range_mulVecLin]
      rw [hconj]
      let e : LinearMap.range (qEnd i w) ≃ₗ[ℚ]
          LinearMap.range ((bq i).equivFun.toLinearMap ∘ₗ qEnd i w ∘ₗ (bq i).equivFun.symm.toLinearMap) :=
        { toFun := fun y => ⟨(bq i).equivFun y.1, by
            rcases y.2 with ⟨z, hz⟩; refine ⟨(bq i).equivFun z, ?_⟩
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, hz]⟩
          invFun := fun y => ⟨(bq i).equivFun.symm y.1, by
            rcases y.2 with ⟨z, hz⟩; refine ⟨(bq i).equivFun.symm z, ?_⟩
            have := congrArg (bq i).equivFun.symm hz
            simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] using this⟩
          left_inv := fun y => Subtype.ext (LinearEquiv.symm_apply_apply _ _)
          right_inv := fun y => Subtype.ext (LinearEquiv.apply_symm_apply _ _)
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      exact e.finrank_eq.symm
    have hmq_pos : ∀ i : Fin F.len, 1 ≤ mq i := by
      intro i
      have hlt_i := F.mono i
      have hne : (F.sub i.castSucc).comap (F.sub i.succ).subtype ≠ ⊤ := by
        intro htop
        have hle : F.sub i.succ ≤ F.sub i.castSucc := fun x hx => by
          have : (⟨x, hx⟩ : F.sub i.succ) ∈ (⊤ : Submodule ℚ (F.sub i.succ)) := trivial
          rw [← htop] at this; exact this
        exact (not_le_of_gt hlt_i) hle
      have : Nontrivial (Vq i) := Submodule.Quotient.nontrivial_iff.mpr hne
      exact Module.finrank_pos
    have hsum_mq : ∑ i : Fin F.len, mq i = d := by
      simpa [Module.finrank_fin_fun] using finrank_flag_sum F
    have hF_len_le : F.len ≤ d := by
      calc F.len = ∑ _i : Fin F.len, 1 := by simp
        _ ≤ ∑ i : Fin F.len, mq i := Finset.sum_le_sum fun i _ => hmq_pos i
        _ = d := hsum_mq
    -- Each quotient `Mq i` is tame and irreducible, hence finite!
    have hMq_tame : ∀ i : Fin F.len, IsTameRationalAction (Mq i) := by
      intro i w μ hroot
      apply htame w μ
      have hprod := charpoly_flag_prod F (matrixWord M w).mulVecLin (hF_inv_word w)
      have hcp_M : (matrixWord M w).charpoly = ∏ j : Fin F.len, (matrixWord (Mq j) w).charpoly := by
        rw [← Matrix.charpoly_mulVecLin, hprod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [hMq_word j w, (qEnd j w).charpoly_toMatrix (bq j)]
      have hcp_C : ((matrixWord M w).map (algebraMap ℚ ℂ)).charpoly =
          ∏ j : Fin F.len, ((matrixWord (Mq j) w).map (algebraMap ℚ ℂ)).charpoly := by
        rw [Matrix.charpoly_map, hcp_M, Polynomial.map_prod]
        refine Finset.prod_congr rfl fun j _ => (Matrix.charpoly_map _ _).symm
      rw [Polynomial.IsRoot.def, hcp_C, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Polynomial.IsRoot.def.mp hroot)
    have hMq_irr : ∀ i : Fin F.len, ∀ U : Submodule ℚ (Fin (mq i) → ℚ),
        (∀ a : A, ∀ x ∈ U, (Mq i a).mulVec x ∈ U) → U = ⊥ ∨ U = ⊤ := by
      intro i U hU_inv
      let L_sub : Submodule ℚ (F.sub i.succ) := (F.sub i.castSucc).comap (F.sub i.succ).subtype
      let UQ : Submodule ℚ (Vq i) := Submodule.comap (bq i).equivFun.toLinearMap U
      have hUQ_inv : ∀ a : A, ∀ y ∈ UQ, qEnd i [a] y ∈ UQ := by
        intro a y hy
        change (bq i).equivFun (qEnd i [a] y) ∈ U
        have h1 : (Mq i a).mulVec ((bq i).equivFun y) = (bq i).equivFun (qEnd i [a] y) := by
          funext j
          simp only [Mq, Matrix.mulVec, dotProduct, LinearMap.toMatrix_apply, Module.Basis.equivFun_apply]
          have hy_eq : y = ∑ t, (bq i).repr y t • (bq i) t := ((bq i).sum_repr y).symm
          conv_rhs => rw [hy_eq, map_sum, map_sum, FunLike.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun t _ => by
            rw [map_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
        rw [← h1]
        exact hU_inv a _ hy
      let U_lift : Submodule ℚ (Fin d → ℚ) :=
        Submodule.map (F.sub i.succ).subtype (Submodule.comap L_sub.mkQ UQ)
      have hlo : F.sub i.castSucc ≤ U_lift := fun x hx =>
        ⟨⟨x, (F.mono i).le hx⟩, by
          change L_sub.mkQ ⟨x, (F.mono i).le hx⟩ ∈ UQ
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L_sub).mpr hx]
          exact UQ.zero_mem, rfl⟩
      have hhi : U_lift ≤ F.sub i.succ := by rintro _ ⟨x, _, rfl⟩; exact x.2
      have hinv : ∀ a : A, ∀ x ∈ U_lift, T_M a x ∈ U_lift := by
        rintro a _ ⟨x, hx, rfl⟩
        refine ⟨⟨T_M a x.1, F.inv i.succ a x.1 x.2⟩, ?_, rfl⟩
        have hq_eq : L_sub.mkQ ⟨T_M a x.1, F.inv i.succ a x.1 x.2⟩ = qEnd i [a] (L_sub.mkQ x) := by
          change Submodule.Quotient.mk (⟨(M a).mulVec x.1, _⟩ : F.sub i.succ) =
            Submodule.Quotient.mk (⟨(M a * 1).mulVec x.1, _⟩ : F.sub i.succ)
          congr 1; apply Subtype.ext; change M a *ᵥ x.1 = (M a * 1) *ᵥ x.1; rw [Matrix.mul_one]
        change L_sub.mkQ ⟨T_M a x.1, F.inv i.succ a x.1 x.2⟩ ∈ UQ
        rw [hq_eq]
        exact hUQ_inv a (L_sub.mkQ x) hx
      rcases F.simple i U_lift hlo hhi hinv with hbot | htop
      · left
        rw [eq_bot_iff]; intro v hv
        let y : Vq i := (bq i).equivFun.symm v
        obtain ⟨x, hx_eq⟩ := L_sub.mkQ_surjective y
        have hxU : x.1 ∈ U_lift := ⟨x, by
          change L_sub.mkQ x ∈ UQ
          rw [hx_eq]; change (bq i).equivFun ((bq i).equivFun.symm v) ∈ U
          rw [LinearEquiv.apply_symm_apply]; exact hv, rfl⟩
        rw [hbot] at hxU
        have hy0 : y = 0 := by rw [← hx_eq, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L_sub).mpr hxU]
        have : v = 0 := by
          have h1 := congrArg (bq i).equivFun hy0
          dsimp only [y] at h1
          rwa [LinearEquiv.apply_symm_apply, map_zero] at h1
        rw [this]; exact Submodule.zero_mem _
      · right
        rw [eq_top_iff]; intro v _
        let y : Vq i := (bq i).equivFun.symm v
        obtain ⟨x, hx_eq⟩ := L_sub.mkQ_surjective y
        have hxU : x.1 ∈ U_lift := htop.symm ▸ x.2
        rcases hxU with ⟨x', hx'UQ, hx'eq⟩
        have hx_eq' : x = x' := Subtype.ext hx'eq.symm
        have hyUQ : y ∈ UQ := by rw [← hx_eq, hx_eq']; exact hx'UQ
        change (bq i).equivFun ((bq i).equivFun.symm v) ∈ U at hyUQ
        rwa [LinearEquiv.apply_symm_apply] at hyUQ
    have hMq_fin : ∀ i : Fin F.len, (Set.range (matrixWord (Mq i))).Finite :=
      fun i => finite_of_irreducible_tame (hmq_pos i) (Mq i) (hMq_tame i) (hMq_irr i)
    -- Flag rank lower bound: for EVERY word `w`, `∑ i, (matrixWord (Mq i) w).rank ≤ (matrixWord M w).rank`.
    have hrank_lb : ∀ w : List A, ∑ i : Fin F.len, (matrixWord (Mq i) w).rank ≤ (matrixWord M w).rank := by
      intro w
      have hprefix : ∀ (t : ℕ) (ht : t ≤ F.len),
          ∑ i ∈ (Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < t),
            Module.finrank ℚ (LinearMap.range (qEnd i w)) ≤
          Module.finrank ℚ (LinearMap.range (LinearMap.restrict (matrixWord M w).mulVecLin
            (hF_inv_word w ⟨t, Nat.lt_succ_of_le ht⟩))) := by
        intro t
        induction t with
        | zero =>
          intro ht
          have : (Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < 0) = ∅ := by
            ext i; simp
          rw [this, Finset.sum_empty]; exact Nat.zero_le _
        | succ t ih =>
          intro ht
          let idx : Fin F.len := ⟨t, ht⟩
          have hfilt : (Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < t + 1) =
              insert idx ((Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < t)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idx]; omega
          have hnot : idx ∉ (Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < t) := by simp [idx]
          rw [hfilt, Finset.sum_insert hnot]
          let L : Submodule ℚ (F.sub idx.succ) := (F.sub idx.castSucc).comap (F.sub idx.succ).subtype
          let g₂ := LinearMap.restrict (matrixWord M w).mulVecLin (hF_inv_word w idx.succ)
          have hL_inv : ∀ x ∈ L, g₂ x ∈ L := fun x hx => hF_inv_word w idx.castSucc x.1 hx
          have hstep := rank_ge_restrict_add_quotient g₂ L hL_inv
          let eL : L ≃ₗ[ℚ] F.sub idx.castSucc :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, (F.mono idx).le y.2⟩, y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          have hres_eq : Module.finrank ℚ (LinearMap.range (LinearMap.restrict g₂ hL_inv)) =
              Module.finrank ℚ (LinearMap.range (LinearMap.restrict (matrixWord M w).mulVecLin
                (hF_inv_word w idx.castSucc))) := by
            let eR : LinearMap.range (LinearMap.restrict g₂ hL_inv) ≃ₗ[ℚ]
                LinearMap.range (LinearMap.restrict (matrixWord M w).mulVecLin (hF_inv_word w idx.castSucc)) :=
              { toFun := fun y => ⟨eL y.1, by rcases y.2 with ⟨x, hx⟩; exact ⟨eL x, congrArg eL hx⟩⟩
                invFun := fun y => ⟨eL.symm y.1, by rcases y.2 with ⟨x, hx⟩; exact ⟨eL.symm x, congrArg eL.symm hx⟩⟩
                left_inv := fun y => Subtype.ext rfl
                right_inv := fun y => Subtype.ext rfl
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            exact eR.finrank_eq
          have hq_eq : Module.finrank ℚ (LinearMap.range (L.mapQ L g₂ hL_inv)) =
              Module.finrank ℚ (LinearMap.range (qEnd idx w)) := rfl
          have hg₂_eq : Module.finrank ℚ (LinearMap.range g₂) =
              Module.finrank ℚ (LinearMap.range (LinearMap.restrict (matrixWord M w).mulVecLin
                (hF_inv_word w ⟨t + 1, Nat.lt_succ_of_le ht⟩))) := rfl
          have hih : ∑ i ∈ (Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < t),
                Module.finrank ℚ (LinearMap.range (qEnd i w)) ≤
              Module.finrank ℚ (LinearMap.range (LinearMap.restrict (matrixWord M w).mulVecLin
                (hF_inv_word w idx.castSucc))) := ih (Nat.le_of_lt ht)
          rw [hres_eq, hq_eq, hg₂_eq] at hstep
          omega
      have htop := hprefix F.len le_rfl
      have hall : (Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < F.len) = Finset.univ := by ext i; simp
      rw [hall] at htop
      let eTop : F.sub (Fin.last F.len) ≃ₗ[ℚ] (Fin d → ℚ) := LinearEquiv.ofTop _ F.top_eq
      have htop_eq : Module.finrank ℚ (LinearMap.range (LinearMap.restrict (matrixWord M w).mulVecLin
          (hF_inv_word w (Fin.last F.len)))) = (matrixWord M w).rank := by
        let eR : LinearMap.range (LinearMap.restrict (matrixWord M w).mulVecLin (hF_inv_word w (Fin.last F.len))) ≃ₗ[ℚ]
            LinearMap.range (matrixWord M w).mulVecLin :=
          { toFun := fun y => ⟨y.1.1, by rcases y.2 with ⟨x, hx⟩; exact ⟨x.1, congrArg Subtype.val hx⟩⟩
            invFun := fun y => ⟨⟨y.1, F.top_eq.symm ▸ trivial⟩, by
              rcases y.2 with ⟨x, hx⟩; exact ⟨⟨x, F.top_eq.symm ▸ trivial⟩, Subtype.ext hx⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact eR.finrank_eq.trans (Matrix.finrank_range_mulVecLin _)
      calc ∑ i : Fin F.len, (matrixWord (Mq i) w).rank
        _ = ∑ i : Fin F.len, Module.finrank ℚ (LinearMap.range (qEnd i w)) :=
            Finset.sum_congr rfl fun i _ => hMq_rank i w
        _ ≤ _ := htop
        _ = (matrixWord M w).rank := htop_eq
    -- Pick shortest min-rank witness `w_q i` for each quotient `Mq i`, and concatenate them!
    have hex_wq : ∀ i : Fin F.len, ∃ w : List A,
        w.length = shortestMinRankLen (Mq i) ∧ (matrixWord (Mq i) w).rank = minRank (Mq i) := by
      intro i
      obtain ⟨w₀, hw₀⟩ := minRank_mem (Mq i)
      exact Nat.sInf_mem (s := {k : ℕ | ∃ w : List A, w.length = k ∧ (matrixWord (Mq i) w).rank = minRank (Mq i)})
        ⟨w₀.length, w₀, rfl, hw₀⟩
    choose wq hwq_len hwq_rank using hex_wq
    -- Induction on `t ≤ F.len`: concatenating `wq 0 ++ ... ++ wq (t-1)` has rank `≤ ∑_{i < t} minRank (Mq i)` on `F.sub t`!
    have hconcat : ∀ (t : ℕ) (ht : t ≤ F.len), ∃ w : List A,
        w.length = ∑ i ∈ (Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < t), shortestMinRankLen (Mq i) ∧
        Module.finrank ℚ (LinearMap.range (LinearMap.restrict (matrixWord M w).mulVecLin
          (hF_inv_word w ⟨t, Nat.lt_succ_of_le ht⟩))) ≤
        ∑ i ∈ (Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < t), minRank (Mq i) := by
      intro t
      induction t with
      | zero =>
        intro ht
        refine ⟨[], by simp, ?_⟩
        have h0 : Module.finrank ℚ (F.sub ⟨0, Nat.lt_succ_of_le ht⟩) = 0 := by
          change Module.finrank ℚ (F.sub 0) = 0
          rw [F.bot_eq]; exact finrank_bot ℚ _
        have hle := Submodule.finrank_le (LinearMap.range (LinearMap.restrict (matrixWord M []).mulVecLin
          (hF_inv_word [] ⟨0, Nat.lt_succ_of_le ht⟩)))
        omega
      | succ t ih =>
        intro ht
        obtain ⟨w_prev, hw_prev_len, hw_prev_rank⟩ := ih (Nat.le_of_lt ht)
        let idx : Fin F.len := ⟨t, ht⟩
        refine ⟨w_prev ++ wq idx, ?_, ?_⟩
        · have hfilt : (Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < t + 1) =
              insert idx ((Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < t)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idx]; omega
          have hnot : idx ∉ (Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < t) := by simp [idx]
          rw [hfilt, Finset.sum_insert hnot, List.length_append, hw_prev_len, hwq_len idx, add_comm]
        · have hfilt : (Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < t + 1) =
              insert idx ((Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < t)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idx]; omega
          have hnot : idx ∉ (Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < t) := by simp [idx]
          rw [hfilt, Finset.sum_insert hnot]
          let L : Submodule ℚ (F.sub idx.succ) := (F.sub idx.castSucc).comap (F.sub idx.succ).subtype
          let g₁ := LinearMap.restrict (matrixWord M w_prev).mulVecLin (hF_inv_word w_prev idx.succ)
          let g₂ := LinearMap.restrict (matrixWord M (wq idx)).mulVecLin (hF_inv_word (wq idx) idx.succ)
          have h1 : ∀ x ∈ L, g₁ x ∈ L := fun x hx => hF_inv_word w_prev idx.castSucc x.1 hx
          have h2 : ∀ x ∈ L, g₂ x ∈ L := fun x hx => hF_inv_word (wq idx) idx.castSucc x.1 hx
          have hcomp_eq : LinearMap.restrict (matrixWord M (w_prev ++ wq idx)).mulVecLin
              (hF_inv_word (w_prev ++ wq idx) idx.succ) = g₁ * g₂ := by
            apply LinearMap.ext; intro x; apply Subtype.ext
            simp only [LinearMap.restrict_apply, mul_apply_eq_comp, g₁, g₂,
              matrixWord_append, Matrix.mulVecLin_mul, LinearMap.comp_apply]
          rw [hcomp_eq]
          have hstep := rank_comp_le_restrict_add_quotient g₁ g₂ L h1 h2
          let eL : L ≃ₗ[ℚ] F.sub idx.castSucc :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, (F.mono idx).le y.2⟩, y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          have hres_eq : Module.finrank ℚ (LinearMap.range (LinearMap.restrict g₁ h1)) =
              Module.finrank ℚ (LinearMap.range (LinearMap.restrict (matrixWord M w_prev).mulVecLin
                (hF_inv_word w_prev idx.castSucc))) := by
            let eR : LinearMap.range (LinearMap.restrict g₁ h1) ≃ₗ[ℚ]
                LinearMap.range (LinearMap.restrict (matrixWord M w_prev).mulVecLin (hF_inv_word w_prev idx.castSucc)) :=
              { toFun := fun y => ⟨eL y.1, by rcases y.2 with ⟨x, hx⟩; exact ⟨eL x, congrArg eL hx⟩⟩
                invFun := fun y => ⟨eL.symm y.1, by rcases y.2 with ⟨x, hx⟩; exact ⟨eL.symm x, congrArg eL.symm hx⟩⟩
                left_inv := fun _ => Subtype.ext rfl
                right_inv := fun _ => Subtype.ext rfl
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            exact eR.finrank_eq
          have hq_eq : Module.finrank ℚ (LinearMap.range (Submodule.mapQ L L g₂ (fun x hx => h2 x hx))) =
              minRank (Mq idx) := by
            rw [← hwq_rank idx, hMq_rank idx (wq idx)]; rfl
          have hw_prev_rank' : Module.finrank ℚ (LinearMap.range (LinearMap.restrict (matrixWord M w_prev).mulVecLin
                (hF_inv_word w_prev idx.castSucc))) ≤
              ∑ i ∈ (Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < t), minRank (Mq i) := hw_prev_rank
          exact hstep.trans (by rw [hres_eq, hq_eq]; omega)
    obtain ⟨w_all, hw_all_len, hw_all_rank⟩ := hconcat F.len le_rfl
    have hall : (Finset.univ : Finset (Fin F.len)).filter (fun i => i.1 < F.len) = Finset.univ := by ext i; simp
    rw [hall] at hw_all_len hw_all_rank
    have hwall_rank : (matrixWord M w_all).rank ≤ ∑ i : Fin F.len, minRank (Mq i) := by
      have htop_eq : Module.finrank ℚ (LinearMap.range (LinearMap.restrict (matrixWord M w_all).mulVecLin
          (hF_inv_word w_all (Fin.last F.len)))) = (matrixWord M w_all).rank := by
        let eR : LinearMap.range (LinearMap.restrict (matrixWord M w_all).mulVecLin (hF_inv_word w_all (Fin.last F.len))) ≃ₗ[ℚ]
            LinearMap.range (matrixWord M w_all).mulVecLin :=
          { toFun := fun y => ⟨y.1.1, by rcases y.2 with ⟨x, hx⟩; exact ⟨x.1, congrArg Subtype.val hx⟩⟩
            invFun := fun y => ⟨⟨y.1, F.top_eq.symm ▸ trivial⟩, by
              rcases y.2 with ⟨x, hx⟩; exact ⟨⟨x, F.top_eq.symm ▸ trivial⟩, Subtype.ext hx⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact eR.finrank_eq.trans (Matrix.finrank_range_mulVecLin _)
      rwa [← htop_eq]
    have hs_eq_sum : s = ∑ i : Fin F.len, minRank (Mq i) := by
      apply le_antisymm
      · exact (minRank_le M w_all).trans hwall_rank
      · obtain ⟨w_opt, hw_opt⟩ := minRank_mem M
        calc ∑ i : Fin F.len, minRank (Mq i)
          _ ≤ ∑ i : Fin F.len, (matrixWord (Mq i) w_opt).rank :=
              Finset.sum_le_sum fun i _ => minRank_le (Mq i) w_opt
          _ ≤ (matrixWord M w_opt).rank := hrank_lb w_opt
          _ = s := hw_opt
    have hwall_eq_s : (matrixWord M w_all).rank = s :=
      le_antisymm (hs_eq_sum ▸ hwall_rank) (minRank_le M w_all)
    have hℓ_le_sum : shortestMinRankLen M ≤ ∑ i : Fin F.len, shortestMinRankLen (Mq i) := by
      rw [← hw_all_len]
      exact shortestMinRankLen_le hwall_eq_s
    -- Apply `theorem_ordinary_minRank` to each quotient `Mq i` and combine!
    have hord_le : ∀ i : Fin F.len, ordinaryExp (mq i) (minRank (Mq i)) ≤ ordinaryExp d s := by
      intro i
      have hmi_le_d : mq i ≤ d := by
        rw [← hsum_mq]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hsi_le_s : minRank (Mq i) ≤ s := by
        rw [hs_eq_sum]
        exact Finset.single_le_sum (f := fun j => minRank (Mq j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hbi_le_b : mq i - minRank (Mq i) ≤ b := by
        have hsum_def : ∑ j : Fin F.len, (mq j - minRank (Mq j)) = b := by
          have hle_j : ∀ j : Fin F.len, minRank (Mq j) ≤ mq j := fun j => minRank_le_dim (Mq j)
          have hadd : (∑ j : Fin F.len, (mq j - minRank (Mq j))) + ∑ j : Fin F.len, minRank (Mq j) =
              ∑ j : Fin F.len, mq j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hle_j j)
          rw [hsum_mq, ← hs_eq_sum] at hadd; omega
        rw [← hsum_def]
        exact Finset.single_le_sum (f := fun j => mq j - minRank (Mq j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hL_mono : logDim (mq i) ≤ logDim d := logDim_mono (hmq_pos i) hmi_le_d
      unfold ordinaryExp
      refine le_min ?_ ?_
      · refine (min_le_left _ _).trans ?_
        have : ((mq i - minRank (Mq i) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbi_le_b
        linarith
      · refine (min_le_right _ _).trans ?_
        have hprod : (minRank (Mq i) + 1) * (mq i - minRank (Mq i)) ≤ (s + 1) * b :=
          Nat.mul_le_mul (Nat.add_le_add_right hsi_le_s 1) hbi_le_b
        have hsq : Real.sqrt ((((minRank (Mq i) + 1) * (mq i - minRank (Mq i)) : ℕ) : ℝ)) ≤
            Real.sqrt ((((s + 1) * b : ℕ) : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast hprod)
        have hL2 : (logDim (mq i)) ^ 2 ≤ (logDim d) ^ 2 :=
          pow_le_pow_left₀ (logDim_pos (hmq_pos i)).le hL_mono 2
        exact mul_le_mul hsq hL2 (sq_nonneg _) (Real.sqrt_nonneg _)
    have hq_exp : ∀ i : Fin F.len, 1 + (shortestMinRankLen (Mq i) : ℝ) ≤ Real.exp (C * ordinaryExp d s) := by
      intro i
      have h1 := hord (hmq_pos i) (Mq i) (hMq_fin i)
      have h2 := h1.trans (mul_le_mul_of_nonneg_left (hord_le i) hC_pos.le)
      calc 1 + (shortestMinRankLen (Mq i) : ℝ)
        _ = Real.exp (Real.log (1 + (shortestMinRankLen (Mq i) : ℝ))) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (C * ordinaryExp d s) := Real.exp_le_exp.mpr h2
    have hF_pos : 1 ≤ F.len := by
      by_contra h0; push Not at h0
      have hzero : ∑ i : Fin F.len, mq i = 0 :=
        Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
      omega
    have hsum_le : 1 + (shortestMinRankLen M : ℝ) ≤ (d : ℝ) * Real.exp (C * ordinaryExp d s) := by
      have hlen_r : (shortestMinRankLen M : ℝ) ≤ ∑ i : Fin F.len, (shortestMinRankLen (Mq i) : ℝ) := by
        exact_mod_cast hℓ_le_sum
      have hF1_r : (1 : ℝ) ≤ (F.len : ℝ) := by exact_mod_cast hF_pos
      have hFd_r : (F.len : ℝ) ≤ (d : ℝ) := by exact_mod_cast hF_len_le
      calc 1 + (shortestMinRankLen M : ℝ)
        _ ≤ (F.len : ℝ) + ∑ i : Fin F.len, (shortestMinRankLen (Mq i) : ℝ) := by linarith
        _ = ∑ i : Fin F.len, (1 + (shortestMinRankLen (Mq i) : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
        _ ≤ ∑ _i : Fin F.len, Real.exp (C * ordinaryExp d s) := Finset.sum_le_sum fun i _ => hq_exp i
        _ = (F.len : ℝ) * Real.exp (C * ordinaryExp d s) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ (d : ℝ) * Real.exp (C * ordinaryExp d s) := mul_le_mul_of_nonneg_right hFd_r (Real.exp_pos _).le
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega : d ≠ 0)
    have hlog_d : Real.log (d : ℝ) ≤ logDim d := by
      unfold logDim; exact Real.log_le_log hd_pos (by linarith)
    have hlog_le : Real.log (1 + (shortestMinRankLen M : ℝ)) ≤
        logDim d + C * ordinaryExp d s := by
      calc Real.log (1 + (shortestMinRankLen M : ℝ))
        _ ≤ Real.log ((d : ℝ) * Real.exp (C * ordinaryExp d s)) := Real.log_le_log (by positivity) hsum_le
        _ = Real.log (d : ℝ) + C * ordinaryExp d s := by
            rw [Real.log_mul hd_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ logDim d + C * ordinaryExp d s := by linarith
    have hL_le_ord : logDim d ≤ 4 * ordinaryExp d s := by
      have hL_half : (1 / 2 : ℝ) ≤ logDim d := by
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
            rw [← Real.exp_natCast_mul]; norm_num
            exact Real.exp_one_lt_d9.le.trans (by norm_num)
          exact (Real.le_log_iff_exp_le (by norm_num)).mpr (by nlinarith [Real.exp_pos (1 / 2 : ℝ)])
        exact hlog2.trans (logDim_ge_log_two hd)
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((((s + 1) * b : ℕ) : ℝ)) := by
        rw [Real.one_le_sqrt]; exact_mod_cast Nat.mul_pos (Nat.succ_pos s) hb_pos
      unfold ordinaryExp
      rw [mul_min_of_nonneg _ _ (by norm_num)]
      refine le_min (by linarith [Nat.cast_nonneg (α := ℝ) b, (logDim_pos hd).le]) ?_
      nlinarith
    linarith

/-- **Corollary 4 (`cor:tame`, mortality specialization)**:
If a tame rational matrix action `M : A → M_d(ℚ)` (`d ≥ 1`) contains `0` in its word monoid
(even if the monoid is infinite), `Real.log (1 + shortestZeroLen M) ≤ C * shorterExp d`. -/
theorem corollary_tame_mortal.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (_ : 1 ≤ d) {A : Type u}
      (M : A → Matrix (Fin d) (Fin d) ℚ),
      IsTameRationalAction M → (∃ w : List A, matrixWord M w = 0) →
      Real.log (1 + (shortestZeroLen M : ℝ)) ≤ C * shorterExp d := by
  obtain ⟨C, hC_pos, htame_ord⟩ := corollary_tame_ordinary.{u}
  refine ⟨C, hC_pos, ?_⟩
  intro d hd A M htame hzero
  have hs0 : minRank M = 0 := by
    rcases hzero with ⟨w, hw⟩
    have h := minRank_le M w
    rw [hw, Matrix.rank_zero] at h
    exact Nat.eq_zero_of_le_zero h
  have hlen_eq : shortestZeroLen M = shortestMinRankLen M := by
    unfold shortestZeroLen shortestMinRankLen
    congr 1; ext k
    simp only [Set.mem_ofPred_eq, hs0]
    constructor
    · rintro ⟨w, hwlen, hw0⟩; exact ⟨w, hwlen, by rw [hw0, Matrix.rank_zero]⟩
    · rintro ⟨w, hwlen, hwr0⟩
      refine ⟨w, hwlen, ?_⟩
      have hbot : LinearMap.range (matrixWord M w).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp ((Matrix.finrank_range_mulVecLin _).trans hwr0)
      ext i j
      have hmem : (matrixWord M w).mulVec (Pi.single j 1) ∈ (⊥ : Submodule ℚ (Fin d → ℚ)) :=
        hbot ▸ ⟨Pi.single j 1, rfl⟩
      rw [Submodule.mem_bot] at hmem
      have hi := congrFun hmem i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  rw [hlen_eq]
  have h1 := htame_ord hd M htame
  have hord_le : ordinaryExp d (minRank M) ≤ shorterExp d := by
    rw [hs0]; unfold ordinaryExp shorterExp
    calc min (((d - 0 : ℕ) : ℝ) + logDim d) (Real.sqrt ((((0 + 1) * (d - 0) : ℕ) : ℝ)) * (logDim d) ^ 2)
      _ ≤ Real.sqrt ((((0 + 1) * (d - 0) : ℕ) : ℝ)) * (logDim d) ^ 2 := min_le_right _ _
      _ = Real.sqrt (d : ℝ) * (logDim d) ^ 2 := by simp
  exact h1.trans (mul_le_mul_of_nonneg_left hord_le hC_pos.le)

end TameCorollary

end ShorterSubexpMortality
