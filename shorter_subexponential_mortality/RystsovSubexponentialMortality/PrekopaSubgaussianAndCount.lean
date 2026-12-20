module

public import RystsovSubexponentialMortality.Defs
public import RystsovSubexponentialMortality.LatticeCuts
public import RystsovSubexponentialMortality.LogConcaveLift
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Data.Sym.Card
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

/-!
# Prékopa–Leindler Subgaussianity and Lattice Point Counting (`eq_count_weakly_stable`)

This module formalizes:
1. 1D Brunn–Minkowski and `λ = 1/2` Prékopa–Leindler on `EuclideanSpace ℝ (Fin n)` by slice
   induction (zero Bakry–Émery, zero Milman).
2. Subgaussian MGF and `2p`-th moment bounds (`mgf_le_of_stronglyLogConcave`,
   `even_moment_le_of_stronglyLogConcave`) for even `α`-strongly log-concave densities.
3. Boundary lattice-count helpers (`count_short_vectors_rank_zero`,
   `count_short_vectors_lt_one`, `count_short_vectors_rank_one`).
4. LRR Lemma 4.3 (`eq_count_weakly_stable`) for all `N ≥ 0, R ≥ 0` via character
   orthonormality and finite-dimensional polynomial projection onto `Sym (Fin (N + 1)) d`.
-/

set_option autoImplicit false

namespace RystsovSubexponentialMortality

open scoped Real Topology InnerProductSpace RealInnerProductSpace BigOperators Pointwise

section PrekopaLeindler

open MeasureTheory

/-- **1D Brunn–Minkowski for compact nonempty sets**:
`volume K₁ + volume K₂ ≤ volume (K₁ + K₂)` in `ℝ`. -/
private lemma volume_add_ge_of_isCompact {K₁ K₂ : Set ℝ}
    (hK₁ : IsCompact K₁) (hK₁ne : K₁.Nonempty)
    (hK₂ : IsCompact K₂) (hK₂ne : K₂.Nonempty) :
    volume K₁ + volume K₂ ≤ volume (K₁ + K₂) := by
  let a₁ : ℝ := sSup K₁
  let a₂ : ℝ := sInf K₂
  have ha₁ : a₁ ∈ K₁ := hK₁.sSup_mem hK₁ne
  have ha₂ : a₂ ∈ K₂ := hK₂.sInf_mem hK₂ne
  let K₁' : Set ℝ := (-a₁ + ·) '' K₁
  let K₂' : Set ℝ := (-a₂ + ·) '' K₂
  have hK₂'_meas : MeasurableSet K₂' :=
    (hK₂.image (continuous_const.add continuous_id)).measurableSet
  have h0₁ : (0 : ℝ) ∈ K₁' := ⟨a₁, ha₁, by ring⟩
  have h0₂ : (0 : ℝ) ∈ K₂' := ⟨a₂, ha₂, by ring⟩
  have hle₁ : ∀ x ∈ K₁', x ≤ 0 := by
    rintro _ ⟨x, hx, rfl⟩
    have hx_le : x ≤ a₁ := le_csSup hK₁.bddAbove hx
    linarith
  have hge₂ : ∀ y ∈ K₂', 0 ≤ y := by
    rintro _ ⟨y, hy, rfl⟩
    have hy_ge : a₂ ≤ y := csInf_le hK₂.bddBelow hy
    linarith
  have hvol₁ : volume K₁' = volume K₁ := by
    have hpre : K₁' = (fun x : ℝ => a₁ + x) ⁻¹' K₁ := by
      ext x
      simp only [K₁', Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx]; simpa using hy,
        fun hx => ⟨a₁ + x, hx, by ring⟩⟩
    rw [hpre, MeasureTheory.measure_preimage_add]
  have hvol₂ : volume K₂' = volume K₂ := by
    have hpre : K₂' = (fun x : ℝ => a₂ + x) ⁻¹' K₂ := by
      ext x
      simp only [K₂', Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx]; simpa using hy,
        fun hx => ⟨a₂ + x, hx, by ring⟩⟩
    rw [hpre, MeasureTheory.measure_preimage_add]
  have hsum_eq : K₁' + K₂' = (fun x : ℝ => (a₁ + a₂) + x) ⁻¹' (K₁ + K₂) := by
    ext z
    simp only [Set.mem_add, Set.mem_preimage, K₁', K₂', Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨x, hx, y, hy, ?_⟩
      ring
    · rintro ⟨x, hx, y, hy, hxy⟩
      refine ⟨-a₁ + x, ⟨x, hx, rfl⟩, -a₂ + y, ⟨y, hy, rfl⟩, ?_⟩
      linarith
  have hvol_sum : volume (K₁' + K₂') = volume (K₁ + K₂) := by
    rw [hsum_eq, MeasureTheory.measure_preimage_add]
  have hsub_union : K₁' ∪ K₂' ⊆ K₁' + K₂' := by
    intro z hz
    rcases hz with hz₁ | hz₂
    · exact ⟨z, hz₁, 0, h0₂, add_zero z⟩
    · exact ⟨0, h0₁, z, hz₂, zero_add z⟩
  have hinter_sub : K₁' ∩ K₂' ⊆ ({0} : Set ℝ) := by
    intro z ⟨hz₁, hz₂⟩
    simp only [Set.mem_singleton_iff]
    exact le_antisymm (hle₁ z hz₁) (hge₂ z hz₂)
  have hinter_zero : volume (K₁' ∩ K₂') = 0 :=
    measure_mono_null hinter_sub Real.volume_singleton
  have hunion : volume K₁' + volume K₂' = volume (K₁' ∪ K₂') := by
    have h := measure_union_add_inter (μ := volume) K₁' hK₂'_meas
    rw [hinter_zero, add_zero] at h
    exact h.symm
  rw [← hvol₁, ← hvol₂, hunion, ← hvol_sum]
  exact measure_mono hsub_union

/-- **1D Brunn–Minkowski for nonempty open sets**:
`volume U + volume V ≤ volume (U + V)` in `ℝ`. -/
private lemma volume_add_ge_of_isOpen {U V : Set ℝ}
    (hU : IsOpen U) (hUne : U.Nonempty)
    (hV : IsOpen V) (hVne : V.Nonempty) :
    volume U + volume V ≤ volume (U + V) := by
  have hUpos : volume U ≠ 0 := (hU.measure_pos volume hUne).ne'
  have hVpos : volume V ≠ 0 := (hV.measure_pos volume hVne).ne'
  have hlt : ∀ r₁ < volume U, ∀ r₂ < volume V, r₁ + r₂ ≤ volume (U + V) := by
    intro r₁ hr₁ r₂ hr₂
    obtain ⟨K₁, hK₁sub, hK₁comp, hr₁_lt⟩ := hU.exists_lt_isCompact hr₁
    obtain ⟨K₂, hK₂sub, hK₂comp, hr₂_lt⟩ := hV.exists_lt_isCompact hr₂
    have hK₁ne : K₁.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      simp [h] at hr₁_lt
    have hK₂ne : K₂.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      simp [h] at hr₂_lt
    have hsub : K₁ + K₂ ⊆ U + V := Set.add_subset_add hK₁sub hK₂sub
    exact (add_le_add hr₁_lt.le hr₂_lt.le).trans
      ((volume_add_ge_of_isCompact hK₁comp hK₁ne hK₂comp hK₂ne).trans (measure_mono hsub))
  by_contra hnot
  rw [not_le] at hnot
  obtain ⟨r₁, hr₁, r₂, hr₂, hsum⟩ := ENNReal.exists_lt_add_of_lt_add hnot hUpos hVpos
  exact hsum.not_ge (hlt r₁ hr₁ r₂ hr₂)

/-- Continuous nonnegative function with Gaussian decay on `ℝ`. -/
private structure HasGaussianBound1D (g : ℝ → ℝ) : Prop where
  cont : Continuous g
  nonneg : ∀ x, 0 ≤ g x
  bound : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x, g x ≤ C * Real.exp (-c * x ^ 2)

/-- Continuous nonnegative function with Gaussian decay on `EuclideanSpace ℝ (Fin n)`. -/
private structure HasGaussianBound {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  cont : Continuous g
  nonneg : ∀ x, 0 ≤ g x
  bound : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x, g x ≤ C * Real.exp (-c * ‖x‖ ^ 2)

private lemma HasGaussianBound1D.integrable {g : ℝ → ℝ} (hg : HasGaussianBound1D g) :
    Integrable g := by
  obtain ⟨C, c, _, hc, hbd⟩ := hg.bound
  refine Integrable.mono' ((integrable_exp_neg_mul_sq hc).const_mul C)
    hg.cont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (hg.nonneg x)]
  simpa [neg_mul] using hbd x

private lemma HasGaussianBound1D.bddAbove {g : ℝ → ℝ} (hg : HasGaussianBound1D g) :
    BddAbove (Set.range g) := by
  obtain ⟨C, c, hC, hc, hbd⟩ := hg.bound
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  calc g x ≤ C * Real.exp (-c * x ^ 2) := hbd x
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])) hC.le
    _ = C := mul_one C

private lemma integrable_exp_neg_mul_norm_sq {n : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) => Real.exp (-c * ‖x‖ ^ 2)) := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  have heq : (fun x : Fin n → ℝ => Real.exp (-c * ‖WithLp.toLp 2 x‖ ^ 2)) =
      fun x => ∏ i : Fin n, Real.exp (-c * (x i) ^ 2) := by
    ext x
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  change Integrable (fun x : Fin n → ℝ => Real.exp (-c * ‖WithLp.toLp 2 x‖ ^ 2)) volume
  rw [heq]
  exact Integrable.fintype_prod (ι := Fin n) (fun _ => integrable_exp_neg_mul_sq hc)

private lemma HasGaussianBound.integrable {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasGaussianBound g) : Integrable g := by
  obtain ⟨C, c, _, hc, hbd⟩ := hg.bound
  refine Integrable.mono' ((integrable_exp_neg_mul_norm_sq hc).const_mul C)
    hg.cont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (hg.nonneg x)]
  exact hbd x

private lemma volume_real_half_smul_add (A B : Set ℝ) :
    volume.real ((fun z : ℝ => z / 2) '' (A + B)) = (2 : ℝ)⁻¹ * volume.real (A + B) := by
  have himg : (fun z : ℝ => z / 2) '' (A + B) = (fun z : ℝ => (2 : ℝ) * z) ⁻¹' (A + B) := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rwa [mul_div_cancel₀ _ (by norm_num)]
    · intro hz
      exact ⟨2 * z, hz, by ring⟩
  rw [himg, Measure.real_def, Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  simp [Measure.real_def]

/-- **1D `λ = 1/2` Prékopa–Leindler** for Gaussian-dominated continuous nonnegative functions. -/
private lemma prekopa_leindler_1d {f₁ f₂ m : ℝ → ℝ}
    (hf₁ : HasGaussianBound1D f₁) (hf₂ : HasGaussianBound1D f₂) (hm : HasGaussianBound1D m)
    (hmid : ∀ x y, Real.sqrt (f₁ x * f₂ y) ≤ m ((x + y) / 2)) :
    Real.sqrt ((∫ x, f₁ x) * (∫ y, f₂ y)) ≤ ∫ z, m z := by
  have hint₁ := hf₁.integrable
  have hint₂ := hf₂.integrable
  have hintm := hm.integrable
  have hI₁_nn : 0 ≤ ∫ x, f₁ x := integral_nonneg hf₁.nonneg
  have hI₂_nn : 0 ≤ ∫ y, f₂ y := integral_nonneg hf₂.nonneg
  have hIm_nn : 0 ≤ ∫ z, m z := integral_nonneg hm.nonneg
  by_cases hzero : ∫ x, f₁ x = 0 ∨ ∫ y, f₂ y = 0
  · rcases hzero with h | h <;> simp [h, hIm_nn]
  push Not at hzero
  have hI₁_pos : 0 < ∫ x, f₁ x := lt_of_le_of_ne hI₁_nn (Ne.symm hzero.1)
  have hI₂_pos : 0 < ∫ y, f₂ y := lt_of_le_of_ne hI₂_nn (Ne.symm hzero.2)
  have hex₁ : ∃ x₀, 0 < f₁ x₀ := by
    by_contra h
    push Not at h
    have hf0 : f₁ = 0 := funext fun x => le_antisymm (h x) (hf₁.nonneg x)
    simp [hf0] at hI₁_pos
  have hex₂ : ∃ y₀, 0 < f₂ y₀ := by
    by_contra h
    push Not at h
    have hf0 : f₂ = 0 := funext fun y => le_antisymm (h y) (hf₂.nonneg y)
    simp [hf0] at hI₂_pos
  let M₁ : ℝ := ⨆ x, f₁ x
  let M₂ : ℝ := ⨆ y, f₂ y
  have hM₁_pos : 0 < M₁ := by
    obtain ⟨x₀, hx₀⟩ := hex₁
    exact lt_of_lt_of_le hx₀ (le_ciSup hf₁.bddAbove x₀)
  have hM₂_pos : 0 < M₂ := by
    obtain ⟨y₀, hy₀⟩ := hex₂
    exact lt_of_lt_of_le hy₀ (le_ciSup hf₂.bddAbove y₀)
  let M : ℝ := Real.sqrt (M₁ * M₂)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (mul_pos hM₁_pos hM₂_pos)
  let g₁ : ℝ → ℝ := fun x => f₁ x / M₁
  let g₂ : ℝ → ℝ := fun y => f₂ y / M₂
  let g : ℝ → ℝ := fun z => m z / M
  have hg₁_int : Integrable g₁ := hint₁.div_const M₁
  have hg₂_int : Integrable g₂ := hint₂.div_const M₂
  have hgm_int : Integrable g := hintm.div_const M
  have hg₁_nn : ∀ x, 0 ≤ g₁ x := fun x => div_nonneg (hf₁.nonneg x) hM₁_pos.le
  have hg₂_nn : ∀ y, 0 ≤ g₂ y := fun y => div_nonneg (hf₂.nonneg y) hM₂_pos.le
  have hgm_nn : ∀ z, 0 ≤ g z := fun z => div_nonneg (hm.nonneg z) hM_pos.le
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      (volume.real {x | t < g₁ x} + volume.real {y | t < g₂ y}) / 2 ≤
        volume.real {z | t < g z} := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    by_cases ht1 : t < 1
    · have hA_open : IsOpen {x | t < g₁ x} := isOpen_lt continuous_const (hf₁.cont.div_const M₁)
      have hB_open : IsOpen {y | t < g₂ y} := isOpen_lt continuous_const (hf₂.cont.div_const M₂)
      have hA_ne : {x | t < g₁ x}.Nonempty := by
        have hlt_sup : t * M₁ < M₁ := by nlinarith
        obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup hlt_sup
        exact ⟨x, (lt_div_iff₀ hM₁_pos).mpr hx⟩
      have hB_ne : {y | t < g₂ y}.Nonempty := by
        have hlt_sup : t * M₂ < M₂ := by nlinarith
        obtain ⟨y, hy⟩ := exists_lt_of_lt_ciSup hlt_sup
        exact ⟨y, (lt_div_iff₀ hM₂_pos).mpr hy⟩
      have hsub : (fun z : ℝ => z / 2) '' ({x | t < g₁ x} + {y | t < g₂ y}) ⊆ {z | t < g z} := by
        rintro _ ⟨w, ⟨x, hx, y, hy, rfl⟩, rfl⟩
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        have h1 : t ^ 2 < g₁ x * g₂ y := by
          have : t * t < g₁ x * g₂ y := mul_lt_mul'' hx hy ht.le ht.le
          simpa [sq] using this
        have h2 : t < Real.sqrt (g₁ x * g₂ y) := by
          rw [← Real.sqrt_sq ht.le]
          exact Real.sqrt_lt_sqrt (sq_nonneg t) h1
        have h3 : Real.sqrt (g₁ x * g₂ y) ≤ g ((x + y) / 2) := by
          have hmul : g₁ x * g₂ y = (f₁ x * f₂ y) / (M₁ * M₂) := by
            simp [g₁, g₂]; ring
          rw [hmul, Real.sqrt_div (mul_nonneg (hf₁.nonneg x) (hf₂.nonneg y))]
          exact div_le_div_of_nonneg_right (hmid x y) hM_pos.le
        exact lt_of_lt_of_le h2 h3
      have hC_ne_top : volume {z | t < g z} ≠ ⊤ :=
        (hgm_int.measure_gt_lt_top ht).ne
      have hAB_ne_top : volume ({x | t < g₁ x} + {y | t < g₂ y}) ≠ ⊤ := by
        have himg_lt : volume ((fun z : ℝ => z / 2) '' ({x | t < g₁ x} + {y | t < g₂ y})) < ⊤ :=
          lt_of_le_of_lt (measure_mono hsub) (hgm_int.measure_gt_lt_top ht)
        have hpre : (fun z : ℝ => z / 2) '' ({x | t < g₁ x} + {y | t < g₂ y}) =
            (fun z : ℝ => (2 : ℝ) * z) ⁻¹' ({x | t < g₁ x} + {y | t < g₂ y}) := by
          ext z
          simp only [Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨w, hw, rfl⟩
            rwa [mul_div_cancel₀ _ (by norm_num)]
          · intro hz
            exact ⟨2 * z, hz, by ring⟩
        rw [hpre, Real.volume_preimage_mul_left (by norm_num : (2 : ℝ) ≠ 0)] at himg_lt
        intro htop
        rw [htop, ENNReal.mul_top] at himg_lt
        · exact lt_irrefl ⊤ himg_lt
        · simp
      have hbm := volume_add_ge_of_isOpen hA_open hA_ne hB_open hB_ne
      have hbm_real : volume.real {x | t < g₁ x} + volume.real {y | t < g₂ y} ≤
          volume.real ({x | t < g₁ x} + {y | t < g₂ y}) := by
        simp only [Measure.real_def]
        rw [← ENNReal.toReal_add (hg₁_int.measure_gt_lt_top ht).ne (hg₂_int.measure_gt_lt_top ht).ne]
        exact ENNReal.toReal_mono hAB_ne_top hbm
      have hmono_real : volume.real ((fun z : ℝ => z / 2) '' ({x | t < g₁ x} + {y | t < g₂ y})) ≤
          volume.real {z | t < g z} :=
        ENNReal.toReal_mono hC_ne_top (measure_mono hsub)
      rw [volume_real_half_smul_add] at hmono_real
      linarith
    · push Not at ht1
      have hA_empty : {x | t < g₁ x} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact ((div_le_one hM₁_pos).mpr (le_ciSup hf₁.bddAbove x)).trans ht1
      have hB_empty : {y | t < g₂ y} = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact ((div_le_one hM₂_pos).mpr (le_ciSup hf₂.bddAbove y)).trans ht1
      rw [hA_empty, hB_empty]
      simp [Measure.real_def]
  have hlc₁ := hg₁_int.integral_eq_integral_meas_lt (Filter.Eventually.of_forall hg₁_nn)
  have hlc₂ := hg₂_int.integral_eq_integral_meas_lt (Filter.Eventually.of_forall hg₂_nn)
  have hlcm := hgm_int.integral_eq_integral_meas_lt (Filter.Eventually.of_forall hgm_nn)
  have h_meas_intble : ∀ {h : ℝ → ℝ}, Integrable h → (∀ x, 0 ≤ h x) →
      IntegrableOn (fun t : ℝ => volume.real {a : ℝ | t < h a}) (Set.Ioi 0) volume := by
    intro h hh_int hh_nn
    have hkey := lintegral_eq_lintegral_meas_lt volume (Filter.Eventually.of_forall hh_nn)
      hh_int.aemeasurable
    have hfin : ∫⁻ t in Set.Ioi 0, volume {a : ℝ | t < h a} < ⊤ := by
      rw [← hkey]
      exact Integrable.lintegral_lt_top hh_int
    refine ⟨?_, ?_⟩
    · refine Measurable.aestronglyMeasurable ?_
      exact Measurable.ennreal_toReal
        (Antitone.measurable (fun _ _ hst => measure_mono fun _ ha => lt_of_le_of_lt hst ha))
    · simp only [HasFiniteIntegral]
      calc ∫⁻ t in Set.Ioi 0, ‖volume.real {a : ℝ | t < h a}‖ₑ
          = ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (volume.real {a : ℝ | t < h a}) := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
            simp only [Measure.real_def, Real.eNorm_eq_ofReal_abs,
              abs_of_nonneg ENNReal.toReal_nonneg]
        _ = ∫⁻ t in Set.Ioi 0, volume {a : ℝ | t < h a} := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
            simp only [Measure.real_def]
            exact ENNReal.ofReal_toReal (hh_int.measure_gt_lt_top ht).ne
        _ < ⊤ := hfin
  have hi₁ := h_meas_intble hg₁_int hg₁_nn
  have hi₂ := h_meas_intble hg₂_int hg₂_nn
  have him := h_meas_intble hgm_int hgm_nn
  have havg_int : ∫ t in Set.Ioi (0 : ℝ),
      (volume.real {x | t < g₁ x} + volume.real {y | t < g₂ y}) / 2 =
      ((∫ t in Set.Ioi (0 : ℝ), volume.real {x | t < g₁ x}) +
       (∫ t in Set.Ioi (0 : ℝ), volume.real {y | t < g₂ y})) / 2 := by
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_add hi₁ hi₂]
  have hint_ineq : ((∫ x, g₁ x) + (∫ y, g₂ y)) / 2 ≤ ∫ z, g z := by
    rw [hlc₁, hlc₂, hlcm, ← havg_int]
    refine setIntegral_mono_on ((hi₁.add hi₂).div_const 2) him measurableSet_Ioi hpt
  have hamgm : Real.sqrt ((∫ x, g₁ x) * (∫ y, g₂ y)) ≤ ((∫ x, g₁ x) + (∫ y, g₂ y)) / 2 := by
    have ha : 0 ≤ ∫ x, g₁ x := integral_nonneg hg₁_nn
    have hb : 0 ≤ ∫ y, g₂ y := integral_nonneg hg₂_nn
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg ((∫ x, g₁ x) - (∫ y, g₂ y))]
  have hres : Real.sqrt ((∫ x, g₁ x) * (∫ y, g₂ y)) ≤ ∫ z, g z := hamgm.trans hint_ineq
  have hg₁_val : ∫ x, g₁ x = (∫ x, f₁ x) / M₁ := integral_div M₁ f₁
  have hg₂_val : ∫ y, g₂ y = (∫ y, f₂ y) / M₂ := integral_div M₂ f₂
  have hgm_val : ∫ z, g z = (∫ z, m z) / M := integral_div M m
  rw [hg₁_val, hg₂_val, hgm_val] at hres
  have hmul : ((∫ x, f₁ x) / M₁) * ((∫ y, f₂ y) / M₂) = ((∫ x, f₁ x) * (∫ y, f₂ y)) / (M₁ * M₂) := by
    ring
  rw [hmul, Real.sqrt_div (mul_nonneg hI₁_nn hI₂_nn)] at hres
  exact (div_le_div_iff_of_pos_right hM_pos).mp hres

private noncomputable def splitLastEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin n → ℝ))))

private lemma splitLastEquiv_mp (n : ℕ) :
    MeasurePreserving (splitLastEquiv n) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm volume volume :=
    (PiLp.volume_preserving_toLp (Fin (n + 1))).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin n → ℝ)))
      volume volume :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin n))
  exact h3.comp (h2.comp h1)

private lemma splitLastEquiv_symm_eq (n : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    (splitLastEquiv n).symm p = WithLp.toLp 2 (Fin.insertNth (Fin.last n) p.1 p.2.ofLp) := by
  ext i
  rfl

private lemma splitLastEquiv_symm_last (n : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (splitLastEquiv n).symm (s, x) (Fin.last n) = s := by
  rw [splitLastEquiv_symm_eq]
  simp

private lemma splitLastEquiv_symm_castSucc (n : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin n) :
    (splitLastEquiv n).symm (s, x) (Fin.castSucc j) = x j := by
  rw [splitLastEquiv_symm_eq]
  change (Fin.insertNth (α := fun _ => ℝ) (Fin.last n) s x.ofLp) j.castSucc = x.ofLp j
  rw [← congrFun Fin.succAbove_last j]
  exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (Fin.last n) s x.ofLp j

private lemma splitLastEquiv_symm_continuous (n : ℕ) :
    Continuous (splitLastEquiv n).symm := by
  have hcomp : ((splitLastEquiv n).symm : ℝ × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin (n + 1))) =
      fun p => WithLp.toLp 2 (Fin.insertNth (Fin.last n) p.1 p.2.ofLp) :=
    funext (splitLastEquiv_symm_eq n)
  rw [hcomp]
  refine (PiLp.continuous_toLp 2 _).comp ?_
  rw [continuous_pi_iff]
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simpa using continuous_fst
  · intro j
    have hj : (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
        Fin.insertNth (α := fun _ => ℝ) (Fin.last n) p.1 p.2.ofLp (Fin.castSucc j)) =
        fun p : ℝ × EuclideanSpace ℝ (Fin n) => p.2.ofLp j := funext fun p => by
      rw [← congrFun Fin.succAbove_last j]
      exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (Fin.last n) p.1 p.2.ofLp j
    rw [hj]
    exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp continuous_snd

private lemma splitLastEquiv_symm_add (n : ℕ) (p q : ℝ × EuclideanSpace ℝ (Fin n)) :
    (splitLastEquiv n).symm (p + q) =
      (splitLastEquiv n).symm p + (splitLastEquiv n).symm q := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · change ((splitLastEquiv n).symm (p.1 + q.1, p.2 + q.2)) (Fin.last n) =
      ((splitLastEquiv n).symm (p.1, p.2)) (Fin.last n) +
        ((splitLastEquiv n).symm (q.1, q.2)) (Fin.last n)
    rw [splitLastEquiv_symm_last, splitLastEquiv_symm_last, splitLastEquiv_symm_last]
  · intro j
    change ((splitLastEquiv n).symm (p.1 + q.1, p.2 + q.2)) j.castSucc =
      ((splitLastEquiv n).symm (p.1, p.2)) j.castSucc +
        ((splitLastEquiv n).symm (q.1, q.2)) j.castSucc
    rw [splitLastEquiv_symm_castSucc, splitLastEquiv_symm_castSucc, splitLastEquiv_symm_castSucc]
    rfl

private lemma splitLastEquiv_symm_smul (n : ℕ) (c : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    (splitLastEquiv n).symm (c • p) = c • (splitLastEquiv n).symm p := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · change ((splitLastEquiv n).symm (c * p.1, c • p.2)) (Fin.last n) =
      c * ((splitLastEquiv n).symm (p.1, p.2)) (Fin.last n)
    rw [splitLastEquiv_symm_last, splitLastEquiv_symm_last]
  · intro j
    change ((splitLastEquiv n).symm (c * p.1, c • p.2)) j.castSucc =
      c * ((splitLastEquiv n).symm (p.1, p.2)) j.castSucc
    rw [splitLastEquiv_symm_castSucc, splitLastEquiv_symm_castSucc]
    rfl

private lemma splitLastEquiv_symm_norm_sq (n : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖(splitLastEquiv n).symm (s, x)‖ ^ 2 = s ^ 2 + ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [Real.norm_eq_abs, sq_abs, splitLastEquiv_symm_last, splitLastEquiv_symm_castSucc]
  ring

private lemma integral_splitLast {n : ℕ} {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg : Integrable g) :
    ∫ x : EuclideanSpace ℝ (Fin (n + 1)), g x =
      ∫ s : ℝ, ∫ x' : EuclideanSpace ℝ (Fin n), g ((splitLastEquiv n).symm (s, x')) := by
  have hcomp := (splitLastEquiv_mp n).symm.integral_comp' (g := g)
  rw [← hcomp]
  have hint : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
      g ((splitLastEquiv n).symm p)) :=
    (splitLastEquiv_mp n).symm.integrable_comp_emb (splitLastEquiv n).symm.measurableEmbedding |>.mpr hg
  exact integral_prod (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
    g ((splitLastEquiv n).symm p)) hint

private lemma slice_hasGaussianBound {n : ℕ} {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg : HasGaussianBound g) (s : ℝ) :
    HasGaussianBound (fun x' : EuclideanSpace ℝ (Fin n) => g ((splitLastEquiv n).symm (s, x'))) := by
  obtain ⟨C, c, hC, hc, hbd⟩ := hg.bound
  refine ⟨hg.cont.comp ((splitLastEquiv_symm_continuous n).comp (continuous_const.prodMk continuous_id)),
    fun x' => hg.nonneg _,
    ⟨C * Real.exp (-c * s ^ 2), c, mul_pos hC (Real.exp_pos _), hc, fun x' => ?_⟩⟩
  calc g ((splitLastEquiv n).symm (s, x'))
      ≤ C * Real.exp (-c * ‖(splitLastEquiv n).symm (s, x')‖ ^ 2) := hbd _
    _ = C * Real.exp (-c * (s ^ 2 + ‖x'‖ ^ 2)) := by rw [splitLastEquiv_symm_norm_sq]
    _ = C * (Real.exp (-c * s ^ 2) * Real.exp (-c * ‖x'‖ ^ 2)) := by
        rw [← Real.exp_add]; congr 2; ring
    _ = (C * Real.exp (-c * s ^ 2)) * Real.exp (-c * ‖x'‖ ^ 2) := by ring

private lemma slice_integral_hasGaussianBound1D {n : ℕ} {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg : HasGaussianBound g) :
    HasGaussianBound1D (fun s : ℝ => ∫ x' : EuclideanSpace ℝ (Fin n),
      g ((splitLastEquiv n).symm (s, x'))) := by
  obtain ⟨C, c, hC, hc, hbd⟩ := hg.bound
  have hdom_int : Integrable (fun x' : EuclideanSpace ℝ (Fin n) => C * Real.exp (-c * ‖x'‖ ^ 2)) :=
    (integrable_exp_neg_mul_norm_sq hc).const_mul C
  have hcont : Continuous (fun s : ℝ => ∫ x' : EuclideanSpace ℝ (Fin n),
      g ((splitLastEquiv n).symm (s, x'))) := by
    refine continuous_of_dominated
      (F := fun s x' => g ((splitLastEquiv n).symm (s, x')))
      (bound := fun x' => C * Real.exp (-c * ‖x'‖ ^ 2)) ?_ ?_ hdom_int ?_
    · intro s
      exact (slice_hasGaussianBound hg s).integrable.aestronglyMeasurable
    · intro s
      refine Filter.Eventually.of_forall fun x' => ?_
      rw [Real.norm_of_nonneg (hg.nonneg _)]
      have h := hbd ((splitLastEquiv n).symm (s, x'))
      rw [splitLastEquiv_symm_norm_sq] at h
      have hle : Real.exp (-c * (s ^ 2 + ‖x'‖ ^ 2)) ≤ Real.exp (-c * ‖x'‖ ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg s])
      exact h.trans (mul_le_mul_of_nonneg_left hle hC.le)
    · refine Filter.Eventually.of_forall fun x' => ?_
      exact hg.cont.comp ((splitLastEquiv_symm_continuous n).comp
        (continuous_id.prodMk continuous_const))
  refine ⟨hcont, fun s => integral_nonneg fun x' => hg.nonneg _, ?_⟩
  let M₀ : ℝ := ∫ x' : EuclideanSpace ℝ (Fin n), Real.exp (-c * ‖x'‖ ^ 2)
  have hM₀_nn : 0 ≤ M₀ := integral_nonneg fun x' => (Real.exp_pos _).le
  refine ⟨C * M₀ + 1, c, by linarith [mul_nonneg hC.le hM₀_nn], hc, fun s => ?_⟩
  have hle_slice : ∫ x' : EuclideanSpace ℝ (Fin n), g ((splitLastEquiv n).symm (s, x')) ≤
      ∫ x' : EuclideanSpace ℝ (Fin n), (C * Real.exp (-c * s ^ 2)) * Real.exp (-c * ‖x'‖ ^ 2) := by
    refine integral_mono (slice_hasGaussianBound hg s).integrable
      ((integrable_exp_neg_mul_norm_sq hc).const_mul _) fun x' => ?_
    calc g ((splitLastEquiv n).symm (s, x'))
        ≤ C * Real.exp (-c * ‖(splitLastEquiv n).symm (s, x')‖ ^ 2) := hbd _
      _ = C * Real.exp (-c * (s ^ 2 + ‖x'‖ ^ 2)) := by rw [splitLastEquiv_symm_norm_sq]
      _ = C * (Real.exp (-c * s ^ 2) * Real.exp (-c * ‖x'‖ ^ 2)) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = (C * Real.exp (-c * s ^ 2)) * Real.exp (-c * ‖x'‖ ^ 2) := by ring
  rw [integral_const_mul] at hle_slice
  calc ∫ x' : EuclideanSpace ℝ (Fin n), g ((splitLastEquiv n).symm (s, x'))
      ≤ (C * Real.exp (-c * s ^ 2)) * M₀ := hle_slice
    _ = (C * M₀) * Real.exp (-c * s ^ 2) := by ring
    _ ≤ (C * M₀ + 1) * Real.exp (-c * s ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- **`n`-D `λ = 1/2` Prékopa–Leindler** on `EuclideanSpace ℝ (Fin n)` by slice induction. -/
private lemma prekopa_leindler : ∀ {n : ℕ} {f₁ f₂ m : EuclideanSpace ℝ (Fin n) → ℝ},
    HasGaussianBound f₁ → HasGaussianBound f₂ → HasGaussianBound m →
    (∀ x y, Real.sqrt (f₁ x * f₂ y) ≤ m ((2 : ℝ)⁻¹ • (x + y))) →
    Real.sqrt ((∫ x, f₁ x) * (∫ y, f₂ y)) ≤ ∫ z, m z
  | 0, f₁, f₂, m, _, _, _, hmid => by
    have hv : (volume : Measure (EuclideanSpace ℝ (Fin 0))) = Measure.dirac 0 := by
      rw [← (PiLp.volume_preserving_toLp (Fin 0)).map_eq, Measure.volume_pi_eq_dirac 0]
      change Measure.map (MeasurableEquiv.toLp 2 (Fin 0 → ℝ)) (Measure.dirac 0) = Measure.dirac 0
      rw [Measure.map_dirac' (MeasurableEquiv.toLp 2 (Fin 0 → ℝ)).measurable]
      rfl
    rw [hv, integral_dirac, integral_dirac, integral_dirac]
    simpa using hmid 0 0
  | n + 1, f₁, f₂, m, hf₁, hf₂, hm, hmid => by
    let F₁ : ℝ → ℝ := fun s => ∫ x' : EuclideanSpace ℝ (Fin n),
      f₁ ((splitLastEquiv n).symm (s, x'))
    let F₂ : ℝ → ℝ := fun t => ∫ y' : EuclideanSpace ℝ (Fin n),
      f₂ ((splitLastEquiv n).symm (t, y'))
    let M : ℝ → ℝ := fun u => ∫ z' : EuclideanSpace ℝ (Fin n),
      m ((splitLastEquiv n).symm (u, z'))
    have hF₁ := slice_integral_hasGaussianBound1D hf₁
    have hF₂ := slice_integral_hasGaussianBound1D hf₂
    have hM := slice_integral_hasGaussianBound1D hm
    have hmid_1d : ∀ s t : ℝ, Real.sqrt (F₁ s * F₂ t) ≤ M ((s + t) / 2) := by
      intro s t
      refine prekopa_leindler (slice_hasGaussianBound hf₁ s) (slice_hasGaussianBound hf₂ t)
        (slice_hasGaussianBound hm ((s + t) / 2)) fun x' y' => ?_
      have harg : (splitLastEquiv n).symm ((s + t) / 2, (2 : ℝ)⁻¹ • (x' + y')) =
          (2 : ℝ)⁻¹ • ((splitLastEquiv n).symm (s, x') + (splitLastEquiv n).symm (t, y')) := by
        rw [← splitLastEquiv_symm_add, ← splitLastEquiv_symm_smul]
        congr 1
        ext <;> simp [div_eq_inv_mul]
      rw [harg]
      exact hmid _ _
    have h1d := prekopa_leindler_1d hF₁ hF₂ hM hmid_1d
    rw [integral_splitLast hf₁.integrable, integral_splitLast hf₂.integrable,
      integral_splitLast hm.integrable]
    exact h1d

end PrekopaLeindler

section SubgaussianMoments

open MeasureTheory

/-- Any even `α`-strongly log-concave density satisfies `f x ≤ f 0 * exp (-(α / 2) * ‖x‖ ^ 2)`. -/
private lemma stronglyLogConcave_gaussian_upper_bound {n : ℕ} {α : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_pos : ∀ x, 0 < f x) (hf_even : ∀ x, f (-x) = f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun x => -Real.log (f x) - (α / 2) * ‖x‖ ^ 2))
    (x : EuclideanSpace ℝ (Fin n)) :
    f x ≤ f 0 * Real.exp (-(α / 2) * ‖x‖ ^ 2) := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => -Real.log (f y) - (α / 2) * ‖y‖ ^ 2
  have hmid := hf_conv.2 (Set.mem_univ x) (Set.mem_univ (-x))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hzero : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by
    rw [← smul_add, add_neg_cancel, smul_zero]
  have hφ_even : φ (-x) = φ x := by simp [φ, hf_even]
  have hφ0 : φ 0 ≤ φ x := by
    change φ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x)) ≤ (1 / 2 : ℝ) • φ x + (1 / 2 : ℝ) • φ (-x) at hmid
    rw [hzero, smul_eq_mul, smul_eq_mul, hφ_even] at hmid
    linarith
  have hφ0_val : φ 0 = -Real.log (f 0) := by simp [φ]
  rw [hφ0_val] at hφ0
  have hlog : Real.log (f x) ≤ Real.log (f 0) - (α / 2) * ‖x‖ ^ 2 := by
    dsimp [φ] at hφ0
    linarith
  calc f x = Real.exp (Real.log (f x)) := (Real.exp_log (hf_pos x)).symm
    _ ≤ Real.exp (Real.log (f 0) - (α / 2) * ‖x‖ ^ 2) := Real.exp_le_exp.mpr hlog
    _ = Real.exp (Real.log (f 0)) * Real.exp (-(α / 2) * ‖x‖ ^ 2) := by
        rw [sub_eq_add_neg, Real.exp_add, neg_mul]
    _ = f 0 * Real.exp (-(α / 2) * ‖x‖ ^ 2) := by rw [Real.exp_log (hf_pos 0)]

private lemma exp_inner_mul_stronglyLogConcave_hasGaussianBound {n : ℕ} {α : ℝ} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x) (hf_even : ∀ x, f (-x) = f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun x => -Real.log (f x) - (α / 2) * ‖x‖ ^ 2))
    (u : EuclideanSpace ℝ (Fin n)) :
    HasGaussianBound (fun x => Real.exp (inner ℝ u x) * f x) := by
  refine ⟨(Real.continuous_exp.comp (continuous_const.inner continuous_id)).mul hf_cont,
    fun x => mul_nonneg (Real.exp_pos _).le (hf_pos x).le, ?_⟩
  refine ⟨f 0 * Real.exp (‖u‖ ^ 2 / α), α / 4,
    mul_pos (hf_pos 0) (Real.exp_pos _), by linarith, fun x => ?_⟩
  have hbd := stronglyLogConcave_gaussian_upper_bound hf_pos hf_even hf_conv x
  have hcs : inner ℝ u x ≤ ‖u‖ * ‖x‖ := real_inner_le_norm u x
  have hquad : ‖u‖ * ‖x‖ - (α / 2) * ‖x‖ ^ 2 ≤ ‖u‖ ^ 2 / α - (α / 4) * ‖x‖ ^ 2 := by
    have hsq : 0 ≤ (‖u‖ / Real.sqrt α - (Real.sqrt α / 2) * ‖x‖) ^ 2 := sq_nonneg _
    have hα_sqrt : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
    nlinarith [Real.mul_self_sqrt hα.le, hsq,
      show (‖u‖ / Real.sqrt α - (Real.sqrt α / 2) * ‖x‖) ^ 2 =
        ‖u‖ ^ 2 / α - ‖u‖ * ‖x‖ + (α / 4) * ‖x‖ ^ 2 by
        field_simp; rw [hα_sqrt]; ring]
  calc Real.exp (inner ℝ u x) * f x
      ≤ Real.exp (inner ℝ u x) * (f 0 * Real.exp (-(α / 2) * ‖x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
    _ = f 0 * Real.exp (inner ℝ u x - (α / 2) * ‖x‖ ^ 2) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ f 0 * Real.exp (‖u‖ ^ 2 / α - (α / 4) * ‖x‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hf_pos 0).le
        linarith
    _ = (f 0 * Real.exp (‖u‖ ^ 2 / α)) * Real.exp (-(α / 4) * ‖x‖ ^ 2) := by
        rw [sub_eq_add_neg, Real.exp_add, mul_assoc, neg_mul]

/-- **Subgaussian MGF bound (`lrr:lem:ConcentrationForAlphaLogConcave(iii)`)**:
For any even `α`-strongly log-concave probability density `f` on `EuclideanSpace ℝ (Fin n)`
(`α > 0`), `∫ x, exp ⟨u, x⟩ * f x ≤ exp (‖u‖ ^ 2 / (2 * α))`. -/
theorem mgf_le_of_stronglyLogConcave {n : ℕ} {α : ℝ} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x) (hf_even : ∀ x, f (-x) = f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun x => -Real.log (f x) - (α / 2) * ‖x‖ ^ 2))
    (hf_int : ∫ x, f x = 1) (u : EuclideanSpace ℝ (Fin n)) :
    ∫ x, Real.exp (inner ℝ u x) * f x ≤ Real.exp (‖u‖ ^ 2 / (2 * α)) := by
  let f₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => Real.exp (inner ℝ u x) * f x
  let f₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => Real.exp (inner ℝ (-u) y) * f y
  let m : EuclideanSpace ℝ (Fin n) → ℝ := fun z => Real.exp (‖u‖ ^ 2 / (2 * α)) * f z
  have hf₁ := exp_inner_mul_stronglyLogConcave_hasGaussianBound hα hf_cont hf_pos hf_even hf_conv u
  have hf₂ := exp_inner_mul_stronglyLogConcave_hasGaussianBound hα hf_cont hf_pos hf_even hf_conv (-u)
  have hm0 := exp_inner_mul_stronglyLogConcave_hasGaussianBound hα hf_cont hf_pos hf_even hf_conv 0
  have hm : HasGaussianBound m := by
    obtain ⟨C, c, hC, hc, hbd⟩ := hm0.bound
    refine ⟨continuous_const.mul hf_cont,
      fun z => mul_nonneg (Real.exp_pos _).le (hf_pos z).le,
      ⟨Real.exp (‖u‖ ^ 2 / (2 * α)) * C, c, mul_pos (Real.exp_pos _) hC, hc, fun z => ?_⟩⟩
    have hz := hbd z
    simp only [inner_zero_left, Real.exp_zero, one_mul] at hz
    calc m z = Real.exp (‖u‖ ^ 2 / (2 * α)) * f z := rfl
      _ ≤ Real.exp (‖u‖ ^ 2 / (2 * α)) * (C * Real.exp (-c * ‖z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le
      _ = (Real.exp (‖u‖ ^ 2 / (2 * α)) * C) * Real.exp (-c * ‖z‖ ^ 2) := by ring
  have hmid : ∀ x y, Real.sqrt (f₁ x * f₂ y) ≤ m ((2 : ℝ)⁻¹ • (x + y)) := by
    intro x y
    have hconv := hf_conv.2 (Set.mem_univ x) (Set.mem_univ y)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hsmul : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = (2 : ℝ)⁻¹ • (x + y) := by
      rw [← smul_add]; norm_num
    rw [hsmul] at hconv
    have hpara : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 2 * ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ 2 + (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
      have hp := parallelogram_law_with_norm ℝ x y
      have h1 : ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ 2 = (1 / 4 : ℝ) * ‖x + y‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; norm_num
      linarith
    have hlog_mid : (1 / 2 : ℝ) * (Real.log (f x) + Real.log (f y)) ≤
        Real.log (f ((2 : ℝ)⁻¹ • (x + y))) - (α / 8) * ‖x - y‖ ^ 2 := by
      have hmul_para : (1 / 2 : ℝ) * ((α / 2) * ‖x‖ ^ 2 + (α / 2) * ‖y‖ ^ 2) =
          (α / 2) * ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ 2 + (α / 8) * ‖x - y‖ ^ 2 := by
        calc (1 / 2 : ℝ) * ((α / 2) * ‖x‖ ^ 2 + (α / 2) * ‖y‖ ^ 2)
            = (α / 4) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by ring
          _ = (α / 4) * (2 * ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ 2 + (1 / 2 : ℝ) * ‖x - y‖ ^ 2) := by
              rw [hpara]
          _ = (α / 2) * ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ 2 + (α / 8) * ‖x - y‖ ^ 2 := by ring
      dsimp only [smul_eq_mul] at hconv
      linarith [hmul_para, hconv]
    have hcs_sq : (1 / 2 : ℝ) * inner ℝ u (x - y) - (α / 8) * ‖x - y‖ ^ 2 ≤ ‖u‖ ^ 2 / (2 * α) := by
      have hcs : inner ℝ u (x - y) ≤ ‖u‖ * ‖x - y‖ := real_inner_le_norm u (x - y)
      have hsq : 0 ≤ (‖u‖ / Real.sqrt (2 * α) - (Real.sqrt (2 * α) / 4) * ‖x - y‖) ^ 2 := sq_nonneg _
      have hsq_val : (‖u‖ / Real.sqrt (2 * α) - (Real.sqrt (2 * α) / 4) * ‖x - y‖) ^ 2 =
          ‖u‖ ^ 2 / (2 * α) - (1 / 2) * (‖u‖ * ‖x - y‖) + (α / 8) * ‖x - y‖ ^ 2 := by
        have hsq2 : Real.sqrt (2 * α) ^ 2 = 2 * α := Real.sq_sqrt (by linarith)
        field_simp
        rw [hsq2]
        ring
      linarith
    have hlog_f : Real.log (Real.sqrt (f₁ x * f₂ y)) ≤ Real.log (m ((2 : ℝ)⁻¹ • (x + y))) := by
      have hf₁_pos : 0 < f₁ x := mul_pos (Real.exp_pos _) (hf_pos x)
      have hf₂_pos : 0 < f₂ y := mul_pos (Real.exp_pos _) (hf_pos y)
      rw [Real.sqrt_eq_rpow, Real.log_rpow (mul_pos hf₁_pos hf₂_pos),
        Real.log_mul hf₁_pos.ne' hf₂_pos.ne', Real.log_mul (Real.exp_pos _).ne' (hf_pos x).ne',
        Real.log_mul (Real.exp_pos _).ne' (hf_pos y).ne', Real.log_exp, Real.log_exp]
      change (1 / 2 : ℝ) * (inner ℝ u x + Real.log (f x) + (inner ℝ (-u) y + Real.log (f y))) ≤
        Real.log (Real.exp (‖u‖ ^ 2 / (2 * α)) * f ((2 : ℝ)⁻¹ • (x + y)))
      rw [Real.log_mul (Real.exp_pos _).ne' (hf_pos _).ne', Real.log_exp, inner_neg_left]
      have hinner_diff : 1 / 2 * (inner ℝ u x + Real.log (f x) + (-inner ℝ u y + Real.log (f y))) =
          1 / 2 * inner ℝ u (x - y) + 1 / 2 * (Real.log (f x) + Real.log (f y)) := by
        rw [inner_sub_right]; ring
      rw [hinner_diff]
      linarith
    exact Real.log_le_log_iff (Real.sqrt_pos.mpr (mul_pos (mul_pos (Real.exp_pos _) (hf_pos x))
      (mul_pos (Real.exp_pos _) (hf_pos y)))) (mul_pos (Real.exp_pos _) (hf_pos _)) |>.mp hlog_f
  have hpl := prekopa_leindler hf₁ hf₂ hm hmid
  have heven_int : ∫ y, f₂ y = ∫ x, f₁ x := by
    have hcomp := integral_neg_eq_self f₂
    rw [← hcomp]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [f₁, f₂, hf_even, inner_neg_left, inner_neg_right]
  have hm_int : ∫ z, m z = Real.exp (‖u‖ ^ 2 / (2 * α)) := by
    rw [integral_const_mul, hf_int, mul_one]
  rw [heven_int, Real.sqrt_mul_self (integral_nonneg hf₁.nonneg), hm_int] at hpl
  exact hpl

private lemma factorial_two_mul_le (p : ℕ) :
    Nat.factorial (2 * p) ≤ (2 * p) ^ p * Nat.factorial p := by
  have hprod : ∀ m : ℕ, Nat.factorial (p + m) =
      Nat.factorial p * ∏ k ∈ Finset.range m, (p + 1 + k) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, Nat.factorial_succ, ih, Finset.prod_range_succ]
      ring
  have hle : ∏ k ∈ Finset.range p, (p + 1 + k) ≤ ∏ _k ∈ Finset.range p, (2 * p) := by
    refine Finset.prod_le_prod fun k hk => ?_
    rw [Finset.mem_range] at hk
    omega
  rw [two_mul, hprod p, mul_comm (Nat.factorial p)]
  refine Nat.mul_le_mul_right _ ?_
  calc ∏ k ∈ Finset.range p, (p + 1 + k)
      ≤ ∏ _k ∈ Finset.range p, (2 * p) := hle
    _ = (2 * p) ^ p := by simp
    _ = (p + p) ^ p := by rw [two_mul]

/-- **Even moment bound (`lrr:lem:ConcentrationForAlphaLogConcave(iv)`)**:
For any even `α`-strongly log-concave probability density `f` on `EuclideanSpace ℝ (Fin n)`
(`α > 0`), `p ≥ 1`, and `x`, `∫ y, ⟨x, y⟩ ^ (2 * p) * f y ≤ 2 * (e / α) ^ p * p! * ‖x‖ ^ (2 * p)`. -/
theorem even_moment_le_of_stronglyLogConcave {n : ℕ} {α : ℝ} (hα : 0 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x) (hf_even : ∀ x, f (-x) = f x)
    (hf_conv : ConvexOn ℝ Set.univ (fun x => -Real.log (f x) - (α / 2) * ‖x‖ ^ 2))
    (hf_int : ∫ x, f x = 1) (p : ℕ) (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y, (inner ℝ x y) ^ (2 * p) * f y ≤
      2 * (Real.exp 1 / α) ^ p * (Nat.factorial p : ℝ) * ‖x‖ ^ (2 * p) := by
  by_cases hx : x = 0
  · subst hx
    have hp0 : 2 * p ≠ 0 := by omega
    simp [hp0]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have pow_div_fac_le : ∀ z : ℝ, z ^ (2 * p) / (Nat.factorial (2 * p) : ℝ) ≤
      Real.exp z + Real.exp (-z) := by
    intro z
    have hpow_eq : z ^ (2 * p) = |z| ^ (2 * p) := by
      rw [pow_mul, ← sq_abs, ← pow_mul]
    rw [hpow_eq]
    have hsum := Real.sum_le_exp_of_nonneg (abs_nonneg z) (2 * p + 1)
    have hterm : |z| ^ (2 * p) / (Nat.factorial (2 * p) : ℝ) ≤
        ∑ i ∈ Finset.range (2 * p + 1), |z| ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i => |z| ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self _))
    have hexp_le : Real.exp |z| ≤ Real.exp z + Real.exp (-z) := by
      rcases abs_choice z with h | h <;> rw [h]
      · linarith [Real.exp_pos (-z)]
      · linarith [Real.exp_pos z]
    exact hterm.trans (hsum.trans hexp_le)
  have hint_pos_u : ∀ u : EuclideanSpace ℝ (Fin n),
      Integrable (fun y => Real.exp (inner ℝ u y) * f y) := fun u =>
    (exp_inner_mul_stronglyLogConcave_hasGaussianBound hα hf_cont hf_pos hf_even hf_conv u).integrable
  have hint_mom : Integrable (fun y => (inner ℝ x y) ^ (2 * p) * f y) := by
    have hdom : Integrable (fun y => (Nat.factorial (2 * p) : ℝ) *
        (Real.exp (inner ℝ x y) * f y + Real.exp (inner ℝ (-x) y) * f y)) :=
      ((hint_pos_u x).add (hint_pos_u (-x))).const_mul _
    refine Integrable.mono' hdom
      (((continuous_const.inner continuous_id).pow (2 * p)).mul hf_cont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    have hnn : 0 ≤ (inner ℝ x y) ^ (2 * p) * f y := by
      rw [pow_mul]
      exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (hf_pos y).le
    rw [Real.norm_of_nonneg hnn]
    have h1 := pow_div_fac_le (inner ℝ x y)
    have h2 : (inner ℝ x y) ^ (2 * p) ≤ (Nat.factorial (2 * p) : ℝ) *
        (Real.exp (inner ℝ x y) + Real.exp (inner ℝ (-x) y)) := by
      rw [inner_neg_left]
      have hfac_pos : (0 : ℝ) < (Nat.factorial (2 * p) : ℝ) := by
        exact_mod_cast Nat.factorial_pos (2 * p)
      exact (div_le_iff₀ hfac_pos).mp h1 |>.trans_eq (mul_comm _ _)
    calc (inner ℝ x y) ^ (2 * p) * f y
        ≤ ((Nat.factorial (2 * p) : ℝ) *
            (Real.exp (inner ℝ x y) + Real.exp (inner ℝ (-x) y))) * f y :=
          mul_le_mul_of_nonneg_right h2 (hf_pos y).le
      _ = (Nat.factorial (2 * p) : ℝ) *
            (Real.exp (inner ℝ x y) * f y + Real.exp (inner ℝ (-x) y) * f y) := by ring
  let t : ℝ := Real.sqrt (2 * α * (p : ℝ)) / ‖x‖
  have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr (by positivity)) hx_pos
  let u : EuclideanSpace ℝ (Fin n) := t • x
  have hu_norm_sq : ‖u‖ ^ 2 = 2 * α * (p : ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
    dsimp [t]
    rw [div_pow, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (pow_ne_zero 2 hx_pos.ne')]
  have hmgf1 := mgf_le_of_stronglyLogConcave hα hf_cont hf_pos hf_even hf_conv hf_int u
  have hmgf2 := mgf_le_of_stronglyLogConcave hα hf_cont hf_pos hf_even hf_conv hf_int (-u)
  rw [hu_norm_sq] at hmgf1
  rw [norm_neg, hu_norm_sq] at hmgf2
  have hdiv2α : 2 * α * (p : ℝ) / (2 * α) = (p : ℝ) := by field_simp
  rw [hdiv2α] at hmgf1 hmgf2
  have hpt : ∀ y : EuclideanSpace ℝ (Fin n),
      (t ^ (2 * p) / (Nat.factorial (2 * p) : ℝ)) * ((inner ℝ x y) ^ (2 * p) * f y) ≤
        Real.exp (inner ℝ u y) * f y + Real.exp (inner ℝ (-u) y) * f y := by
    intro y
    have h1 := pow_div_fac_le (inner ℝ u y)
    have hinner : inner ℝ u y = t * inner ℝ x y := by simp [u, real_inner_smul_left]
    have h1' : t ^ (2 * p) * (inner ℝ x y) ^ (2 * p) / (Nat.factorial (2 * p) : ℝ) ≤
        Real.exp (inner ℝ u y) + Real.exp (inner ℝ (-u) y) := by
      simpa [hinner, mul_pow, inner_neg_left] using h1
    rw [← add_mul]
    have heq : (t ^ (2 * p) / (Nat.factorial (2 * p) : ℝ)) * ((inner ℝ x y) ^ (2 * p) * f y) =
        (t ^ (2 * p) * (inner ℝ x y) ^ (2 * p) / (Nat.factorial (2 * p) : ℝ)) * f y := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right h1' (hf_pos y).le
  have hint_ineq := integral_mono (hint_mom.const_mul _) ((hint_pos_u u).add (hint_pos_u (-u))) hpt
  rw [integral_const_mul] at hint_ineq
  change (t ^ (2 * p) / (Nat.factorial (2 * p) : ℝ)) * ∫ y, (inner ℝ x y) ^ (2 * p) * f y ≤
    ∫ y, (Real.exp (inner ℝ u y) * f y + Real.exp (inner ℝ (-u) y) * f y) at hint_ineq
  rw [integral_add (hint_pos_u u) (hint_pos_u (-u))] at hint_ineq
  have hsum_mgf : (t ^ (2 * p) / (Nat.factorial (2 * p) : ℝ)) * ∫ y, (inner ℝ x y) ^ (2 * p) * f y ≤
      2 * Real.exp (p : ℝ) := hint_ineq.trans (by linarith)
  have ht_pow_pos : 0 < t ^ (2 * p) := pow_pos ht_pos _
  have hmom_bound : ∫ y, (inner ℝ x y) ^ (2 * p) * f y ≤
      2 * Real.exp (p : ℝ) * (Nat.factorial (2 * p) : ℝ) / t ^ (2 * p) := by
    rw [le_div_iff₀ ht_pow_pos]
    have hfac_pos : (0 : ℝ) < (Nat.factorial (2 * p) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (2 * p)
    rw [div_mul_eq_mul_div, div_le_iff₀ hfac_pos] at hsum_mgf
    linarith [hsum_mgf]
  have ht_pow : t ^ (2 * p) = (2 * α * (p : ℝ)) ^ p / ‖x‖ ^ (2 * p) := by
    rw [pow_mul, pow_mul]
    dsimp [t]
    rw [div_pow, Real.sq_sqrt (by positivity), div_pow]
  have hfac_real : (Nat.factorial (2 * p) : ℝ) ≤ (2 * (p : ℝ)) ^ p * (Nat.factorial p : ℝ) := by
    exact_mod_cast factorial_two_mul_le p
  have hexp_p : Real.exp (p : ℝ) = (Real.exp 1) ^ p := by
    rw [← Real.exp_natCast_mul, mul_one]
  refine hmom_bound.trans ?_
  rw [ht_pow, hexp_p, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
  calc 2 * (Real.exp 1) ^ p * (Nat.factorial (2 * p) : ℝ) * ‖x‖ ^ (2 * p)
      ≤ 2 * (Real.exp 1) ^ p * ((2 * (p : ℝ)) ^ p * (Nat.factorial p : ℝ)) * ‖x‖ ^ (2 * p) := by
        gcongr
    _ = 2 * (Real.exp 1 / α) ^ p * (Nat.factorial p : ℝ) * ‖x‖ ^ (2 * p) * (2 * α * (p : ℝ)) ^ p := by
        rw [div_pow, mul_pow, mul_pow]
        field_simp
        rw [mul_pow]

end SubgaussianMoments

section BoundaryCounts

private lemma latticeDet_zSpan_singleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (v : E) (hv : v ≠ 0) :
    latticeDet (Submodule.span ℤ ({v} : Set E)) = ‖v‖ := by
  let Γ : Submodule ℤ E := Submodule.span ℤ ({v} : Set E)
  have hliZ : LinearIndependent ℤ (fun _ : Fin 1 =>
      (⟨v, Submodule.subset_span (Set.mem_singleton v)⟩ : Γ)) :=
    Fintype.linearIndependent_iff.mpr fun c hc i => by
      have hcE : (c 0 : ℝ) • v = 0 := by
        have := congrArg (fun u : Γ => (u : E)) hc
        simpa [← Int.cast_smul_eq_zsmul ℝ] using this
      rcases smul_eq_zero.mp hcE with h | h
      · have : c 0 = 0 := Int.cast_eq_zero.mp h
        simpa [Fin.eq_zero i] using this
      · exact absurd h hv
  have hspZ : ⊤ ≤ Submodule.span ℤ (Set.range (fun _ : Fin 1 =>
      (⟨v, Submodule.subset_span (Set.mem_singleton v)⟩ : Γ))) := by
    intro y _
    have hy : (y : E) ∈ Submodule.span ℤ ({v} : Set E) := y.2
    rw [Submodule.mem_span_singleton] at hy
    rcases hy with ⟨z, hz⟩
    have hy' : y = z • (⟨v, Submodule.subset_span (Set.mem_singleton v)⟩ : Γ) := Subtype.ext hz.symm
    rw [hy']
    exact Submodule.smul_mem _ z (Submodule.subset_span ⟨0, rfl⟩)
  have : DiscreteTopology Γ := by
    refine discreteTopology_iff_isOpen_singleton.mpr fun y₀ => ?_
    have hball : ({y₀} : Set Γ) = Metric.ball y₀ ‖v‖ := by
      ext y
      simp only [Set.mem_singleton_iff, Metric.mem_ball, dist_eq_norm]
      constructor
      · rintro rfl
        simpa [norm_pos_iff] using hv
      · intro hlt
        have hmem : (y : E) - (y₀ : E) ∈ Γ := Γ.sub_mem y.2 y₀.2
        obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hmem
        have hz_norm : ‖(y : E) - (y₀ : E)‖ = |(z : ℝ)| * ‖v‖ := by
          rw [← hz, ← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs]
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hlt' : |(z : ℝ)| * ‖v‖ < 1 * ‖v‖ := by
          rw [one_mul, ← hz_norm]
          exact hlt
        have habs_lt : |(z : ℝ)| < 1 := lt_of_mul_lt_mul_right hlt' hv_pos.le
        have hz0 : z = 0 := by
          rcases abs_lt.mp habs_lt with ⟨h1, h2⟩
          have h1' : (-1 : ℤ) < z := by exact_mod_cast h1
          have h2' : z < (1 : ℤ) := by exact_mod_cast h2
          omega
        rw [hz0, zero_zsmul] at hz
        exact Subtype.ext (sub_eq_zero.mp hz.symm)
    rw [hball]
    exact Metric.isOpen_ball
  let b₀ : Module.Basis (Fin 1) ℤ Γ := Module.Basis.mk hliZ hspZ
  have hb₀_coe : ∀ i : Fin 1, (b₀ i : E) = v := fun i => by
    simp [b₀]
  have hrk : latticeRank Γ = 1 := latticeRank_eq_of_zBasis b₀
  let b : Module.Basis (Fin (latticeRank Γ)) ℤ Γ :=
    b₀.reindex (Fin.castOrderIso hrk.symm).toEquiv
  rw [latticeDet_eq_of_basis b]
  have hgram : (Matrix.gram ℝ (fun i : Fin (latticeRank Γ) => ((b i : Γ) : E))).det = ‖v‖ ^ 2 := by
    have h1 : Matrix.gram ℝ (fun i : Fin (latticeRank Γ) => ((b i : Γ) : E)) =
        (Matrix.gram ℝ (fun _ : Fin 1 => v)).submatrix
          (Fin.castOrderIso hrk).toEquiv (Fin.castOrderIso hrk).toEquiv := by
      ext i j
      simp [b, Matrix.gram_apply, hb₀_coe]
    rw [h1, Matrix.det_submatrix_equiv_self, Matrix.det_unique]
    simp [Matrix.gram_apply]
  rw [hgram, Real.sqrt_sq (norm_nonneg v)]

private lemma norm_ge_one_of_weaklyStable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Submodule ℤ E} (hws : IsWeaklyStable L) {x : L} (hx : x ≠ 0) :
    1 ≤ ‖(x : E)‖ := by
  let Γ : Submodule ℤ E := Submodule.span ℤ ({(x : E)} : Set E)
  have hΓ_le : Γ ≤ L := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr x.2)
  have hxE : (x : E) ≠ 0 := fun h => hx (Subtype.ext h)
  have hΓ_ne : Γ ≠ ⊥ := by
    intro h
    have hmem : (x : E) ∈ (⊥ : Submodule ℤ E) := h ▸ Submodule.subset_span (Set.mem_singleton _)
    exact hxE ((Submodule.mem_bot ℤ).mp hmem)
  have hdet := hws Γ hΓ_le hΓ_ne
  rwa [latticeDet_zSpan_singleton (x : E) hxE] at hdet

/-- **CNT-01 (`.tex:207`, `N = 0` boundary)**: In rank zero the short-vector count is `1`. -/
theorem count_short_vectors_rank_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    (h0 : latticeRank L = 0) :
    ∀ R : ℝ, 0 ≤ R → Nat.card {x : L // ‖(x : E)‖ ≤ R} = 1 := by
  intro R hR
  have hspan : latticeSpan L = ⊥ := Submodule.finrank_eq_zero.mp h0
  have : Unique {x : L // ‖(x : E)‖ ≤ R} :=
    { default := ⟨0, by simp [hR]⟩
      uniq := fun x => by
        apply Subtype.ext
        apply Subtype.ext
        have hmem : (x.1 : E) ∈ latticeSpan L := Submodule.subset_span x.1.2
        rw [hspan, Submodule.mem_bot] at hmem
        exact hmem }
  exact Nat.card_unique

/-- **CNT-03 (`.tex:208-209`, `0 ≤ R < 1` boundary)**: For any weakly stable lattice and
`0 ≤ R < 1`, the only lattice point of norm at most `R` is `0`, so the count is `1`. -/
theorem count_short_vectors_lt_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    (hws : IsWeaklyStable L) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    Nat.card {x : L // ‖(x : E)‖ ≤ R} = 1 := by
  have : Unique {x : L // ‖(x : E)‖ ≤ R} :=
    { default := ⟨0, by simp [hR0]⟩
      uniq := fun x => by
        apply Subtype.ext
        by_contra hx
        have h1 : 1 ≤ ‖(x.1 : E)‖ := norm_ge_one_of_weaklyStable hws hx
        linarith [x.2] }
  exact Nat.card_unique

/-- **CNT-02 (`.tex:207-208`, `N = 1` boundary)**: In rank one, spacing `‖λ₀‖ ≥ 1` gives
count at most `1 + 2 * R` for all `R ≥ 0`. -/
theorem count_short_vectors_rank_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    (h1 : latticeRank L = 1) (hws : IsWeaklyStable L) :
    ∀ R : ℝ, 0 ≤ R → (Nat.card {x : L // ‖(x : E)‖ ≤ R} : ℝ) ≤ 1 + 2 * R := by
  intro R hR
  obtain ⟨b⟩ := discrete_exists_zBasis L
  let b' : Module.Basis (Fin 1) ℤ L := b.reindex (Fin.castOrderIso h1).toEquiv
  let v : L := b' 0
  have hv_ne : v ≠ 0 := b'.ne_zero 0
  have hv_norm : 1 ≤ ‖(v : E)‖ := norm_ge_one_of_weaklyStable hws hv_ne
  let K : ℤ := Int.floor R
  have hK_nn : 0 ≤ K := Int.floor_nonneg.mpr hR
  let S : Finset ℤ := Finset.Icc (-K) K
  let φ : {x : L // ‖(x : E)‖ ≤ R} → S := fun x =>
    ⟨b'.repr x.1 0, by
      rw [Finset.mem_Icc]
      have hx_rep : x.1 = b'.repr x.1 0 • v := by
        have h := (b'.sum_repr x.1).symm
        simpa [Fin.sum_univ_one, v] using h
      have hxE : (x.1 : E) = ((b'.repr x.1 0 : ℤ) : ℝ) • (v : E) := by
        have h := congrArg (fun u : L => (u : E)) hx_rep
        simpa [← Int.cast_smul_eq_zsmul ℝ] using h
      have hnorm : |(b'.repr x.1 0 : ℝ)| ≤ R := by
        have hn : ‖(x.1 : E)‖ = |(b'.repr x.1 0 : ℝ)| * ‖(v : E)‖ := by
          rw [hxE, norm_smul, Real.norm_eq_abs]
        nlinarith [x.2, abs_nonneg (b'.repr x.1 0 : ℝ)]
      rw [abs_le] at hnorm
      constructor
      · rw [neg_le]
        exact Int.le_floor.mpr (by exact_mod_cast (by linarith [hnorm.1] : (-(b'.repr x.1 0) : ℝ) ≤ R))
      · exact Int.le_floor.mpr (by exact_mod_cast hnorm.2)⟩
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    apply Subtype.ext
    apply b'.repr.injective
    exact Finsupp.ext fun i => by rw [Fin.eq_zero i]; exact congrArg Subtype.val hxy
  have hcard_le : Nat.card {x : L // ‖(x : E)‖ ≤ R} ≤ S.card := by
    calc Nat.card {x : L // ‖(x : E)‖ ≤ R}
        ≤ Nat.card S := Nat.card_le_card_of_injective φ hφ_inj
      _ = Fintype.card S := Nat.card_eq_fintype_card
      _ = S.card := Fintype.card_coe S
  have hS_card : (S.card : ℝ) ≤ 1 + 2 * R := by
    have hcard_int : S.card = (2 * K + 1).toNat := by
      dsimp [S]
      rw [Int.card_Icc]
      congr 1
      ring
    have h2K : (0 : ℤ) ≤ 2 * K + 1 := by omega
    have hcast : ((2 * K + 1).toNat : ℝ) = (2 * (K : ℝ) + 1) := by
      have : ((2 * K + 1).toNat : ℤ) = 2 * K + 1 := Int.toNat_of_nonneg h2K
      exact_mod_cast this
    rw [hcard_int, hcast]
    have hKR : (K : ℝ) ≤ R := Int.floor_le R
    linarith
  exact (Nat.cast_le.mpr hcard_le).trans hS_card

end BoundaryCounts

section CountWeaklyStable

open MeasureTheory

private lemma cexp_I_mul_taylor_bound (d : ℕ) (t : ℝ) :
    ‖Complex.exp (Complex.I * t) -
        ∑ k ∈ Finset.range (d + 1), (Complex.I * t) ^ k / (Nat.factorial k : ℂ)‖ ≤
      |t| ^ (d + 1) / (Nat.factorial (d + 1) : ℝ) := by
  let rem : ℕ → ℝ → ℂ := fun m s =>
    Complex.exp (Complex.I * s) -
      ∑ k ∈ Finset.range (m + 1), (Complex.I * s) ^ k / (Nat.factorial k : ℂ)
  change ‖rem d t‖ ≤ |t| ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)
  have hrem_cont : ∀ m : ℕ, Continuous (rem m) := fun m => by
    dsimp [rem]
    refine (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub ?_
    refine continuous_finsetSum _ fun k _ => ?_
    exact ((continuous_const.mul Complex.continuous_ofReal).pow k).div_const _
  have hrem_deriv : ∀ m : ℕ, ∀ s : ℝ,
      HasDerivAt (rem (m + 1)) (Complex.I * rem m s) s := by
    intro m s
    have h_exp : HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)))
        (Complex.exp (Complex.I * (s : ℂ)) * (Complex.I * 1)) s := by
      have hlin : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ)) (Complex.I * 1) s :=
        (Complex.ofRealCLM.hasDerivAt).const_mul Complex.I
      exact (Complex.hasDerivAt_exp _).comp s hlin
    have h_poly : HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range (m + 2),
        (Complex.I * (u : ℂ)) ^ k / (Nat.factorial k : ℂ))
        (∑ k ∈ Finset.range (m + 2), if k = 0 then (0 : ℂ) else
          Complex.I * (Complex.I * (s : ℂ)) ^ (k - 1) / (Nat.factorial (k - 1) : ℂ)) s := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      cases k with
      | zero =>
        simpa [Nat.factorial_zero] using hasDerivAt_const s (1 : ℂ)
      | succ j =>
        have h1 : HasDerivAt (fun u : ℝ => (Complex.I * (u : ℂ)) ^ (j + 1))
            (((j + 1 : ℕ) : ℂ) * (Complex.I * (s : ℂ)) ^ j * (Complex.I * 1)) s := by
          have hlin : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ)) (Complex.I * 1) s :=
            (Complex.ofRealCLM.hasDerivAt).const_mul Complex.I
          exact (hasDerivAt_pow (j + 1) _).comp s hlin
        have h2 := h1.div_const (Nat.factorial (j + 1) : ℂ)
        have hj1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
        have heq_d : (((j + 1 : ℕ) : ℂ) * (Complex.I * (s : ℂ)) ^ j * (Complex.I * 1)) /
            (Nat.factorial (j + 1) : ℂ) =
            if j + 1 = 0 then (0 : ℂ) else
              Complex.I * (Complex.I * (s : ℂ)) ^ (j + 1 - 1) / (Nat.factorial (j + 1 - 1) : ℂ) := by
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
          field_simp [hj1]
        rw [← heq_d]
        exact h2
    have hsum_eq : (∑ k ∈ Finset.range (m + 2), if k = 0 then (0 : ℂ) else
        Complex.I * (Complex.I * (s : ℂ)) ^ (k - 1) / (Nat.factorial (k - 1) : ℂ)) =
        ∑ k ∈ Finset.range (m + 1), Complex.I * (Complex.I * (s : ℂ)) ^ k / (Nat.factorial k : ℂ) := by
      rw [Finset.sum_range_succ']
      simp
    have hsub := h_exp.sub h_poly
    have hderiv_eq : Complex.exp (Complex.I * (s : ℂ)) * (Complex.I * 1) -
        ∑ k ∈ Finset.range (m + 2), (if k = 0 then (0 : ℂ) else
          Complex.I * (Complex.I * (s : ℂ)) ^ (k - 1) / (Nat.factorial (k - 1) : ℂ)) =
        Complex.I * rem m s := by
      rw [hsum_eq]
      dsimp [rem]
      rw [mul_sub, Finset.mul_sum]
      ring_nf
    rw [hderiv_eq] at hsub
    exact hsub
  induction d generalizing t with
  | zero =>
    have h0 : rem 0 0 = 0 := by simp [rem]
    have hderiv0 : ∀ s : ℝ, HasDerivAt (rem 0) (Complex.I * Complex.exp (Complex.I * s)) s := by
      intro s
      have h_exp : HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)))
          (Complex.exp (Complex.I * (s : ℂ)) * (Complex.I * 1)) s :=
        (Complex.hasDerivAt_exp _).comp s ((Complex.ofRealCLM.hasDerivAt).const_mul Complex.I)
      have hsub := h_exp.sub (hasDerivAt_const s (1 : ℂ))
      change HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)) - 1) _ s at hsub
      have hfun : (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)) - 1) = rem 0 := by
        ext u; simp [rem]
      have hd : Complex.exp (Complex.I * (s : ℂ)) * (Complex.I * 1) - 0 =
          Complex.I * Complex.exp (Complex.I * (s : ℂ)) := by ring
      rw [hfun, hd] at hsub
      exact hsub
    have hftc : rem 0 t = ∫ s in (0 : ℝ)..t, Complex.I * Complex.exp (Complex.I * s) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hderiv0 s)
        ((continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 t)
      rw [h0, sub_zero] at h
      exact h.symm
    rw [hftc]
    have hle : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖Complex.I * Complex.exp (Complex.I * (s : ℂ))‖ ≤ (1 : ℝ) :=
      fun s _ => by
        rw [norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hle
    simpa [sub_zero] using hbd
  | succ m ih =>
    have hm0 : rem (m + 1) 0 = 0 := by
      dsimp [rem]
      rw [Finset.sum_range_succ']
      simp
    have hftc : rem (m + 1) t = ∫ s in (0 : ℝ)..t, Complex.I * rem m s := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hrem_deriv m s)
        ((continuous_const.mul (hrem_cont m)).intervalIntegrable 0 t)
      rw [hm0, sub_zero] at h
      exact h.symm
    rw [hftc]
    rcases le_total 0 t with ht | ht
    · have hle1 : ‖∫ s in (0 : ℝ)..t, Complex.I * rem m s‖ ≤
          ∫ s in (0 : ℝ)..t, ‖Complex.I * rem m s‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
      have hle2 : ∫ s in (0 : ℝ)..t, ‖Complex.I * rem m s‖ ≤
          ∫ s in (0 : ℝ)..t, s ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
        refine intervalIntegral.integral_mono_on ht
          ((continuous_const.mul (hrem_cont m)).norm.intervalIntegrable 0 t)
          (((continuous_pow (m + 1)).div_const _).intervalIntegrable 0 t)
          fun s hs => ?_
        rw [norm_mul, Complex.norm_I, one_mul]
        have hs0 : 0 ≤ s := hs.1
        simpa [abs_of_nonneg hs0] using ih s
      have hint_pow : ∫ s in (0 : ℝ)..t, s ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) =
          t ^ (m + 2) / (Nat.factorial (m + 2) : ℝ) := by
        rw [intervalIntegral.integral_div, integral_pow]
        simp only [zero_pow (Nat.succ_ne_zero (m + 1)), sub_zero]
        have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hfac : (Nat.factorial (m + 2) : ℝ) = ((m + 2 : ℕ) : ℝ) * (Nat.factorial (m + 1) : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        rw [hfac]
        field_simp [hm2]
        push_cast
        ring
      calc ‖∫ s in (0 : ℝ)..t, Complex.I * rem m s‖
          ≤ t ^ (m + 2) / (Nat.factorial (m + 2) : ℝ) := hle1.trans (hle2.trans_eq hint_pow)
        _ = |t| ^ (m + 2) / (Nat.factorial (m + 2) : ℝ) := by rw [abs_of_nonneg ht]
    · rw [intervalIntegral.integral_symm t 0, norm_neg]
      have hle1 : ‖∫ s in t..0, Complex.I * rem m s‖ ≤
          ∫ s in t..0, ‖Complex.I * rem m s‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
      have hle2 : ∫ s in t..0, ‖Complex.I * rem m s‖ ≤
          ∫ s in t..0, (-s) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
        refine intervalIntegral.integral_mono_on ht
          ((continuous_const.mul (hrem_cont m)).norm.intervalIntegrable t 0)
          ((((continuous_neg.pow (m + 1))).div_const _).intervalIntegrable t 0)
          fun s hs => ?_
        rw [norm_mul, Complex.norm_I, one_mul]
        have hs0 : s ≤ 0 := hs.2
        simpa [abs_of_nonpos hs0] using ih s
      have hint_pow : ∫ s in t..0, (-s) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) =
          (-t) ^ (m + 2) / (Nat.factorial (m + 2) : ℝ) := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_neg (fun u => u ^ (m + 1))]
        simp only [neg_zero, integral_pow, zero_pow (Nat.succ_ne_zero (m + 1)), sub_zero]
        have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hfac : (Nat.factorial (m + 2) : ℝ) = ((m + 2 : ℕ) : ℝ) * (Nat.factorial (m + 1) : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        rw [hfac]
        field_simp [hm2]
        push_cast
        ring
      calc ‖∫ s in t..0, Complex.I * rem m s‖
          ≤ (-t) ^ (m + 2) / (Nat.factorial (m + 2) : ℝ) := hle1.trans (hle2.trans_eq hint_pow)
        _ = |t| ^ (m + 2) / (Nat.factorial (m + 2) : ℝ) := by rw [abs_of_nonpos ht]

/-- Continuous complex-valued functions on `EuclideanSpace ℝ (Fin n)` with at most polynomial growth. -/
private structure PolyGrow (n : ℕ) where
  toFun : EuclideanSpace ℝ (Fin n) → ℂ
  cont : Continuous toFun
  poly_bound : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ x, ‖toFun x‖ ≤ C * (1 + ‖x‖) ^ k

private lemma PolyGrow.ext {n : ℕ} {g h : PolyGrow n} (hfun : g.toFun = h.toFun) : g = h := by
  cases g; cases h; simp only at hfun; subst hfun; rfl

private instance (n : ℕ) : Zero (PolyGrow n) where
  zero := ⟨0, continuous_zero, 0, 0, le_rfl, fun x => by simp⟩

private instance (n : ℕ) : One (PolyGrow n) where
  one := ⟨1, continuous_const, 1, 0, by norm_num, fun x => by simp⟩

private instance (n : ℕ) : Neg (PolyGrow n) where
  neg g := ⟨-g.toFun, g.cont.neg, by
    obtain ⟨C, k, hC, hbd⟩ := g.poly_bound
    exact ⟨C, k, hC, fun x => by simpa using hbd x⟩⟩

private instance (n : ℕ) : Add (PolyGrow n) where
  add g h := ⟨g.toFun + h.toFun, g.cont.add h.cont, by
    obtain ⟨C₁, k₁, hC₁, hbd₁⟩ := g.poly_bound
    obtain ⟨C₂, k₂, hC₂, hbd₂⟩ := h.poly_bound
    refine ⟨C₁ + C₂, max k₁ k₂, add_nonneg hC₁ hC₂, fun x => ?_⟩
    have hx1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hp₁ : (1 + ‖x‖) ^ k₁ ≤ (1 + ‖x‖) ^ (max k₁ k₂) :=
      pow_le_pow_right₀ hx1 (le_max_left _ _)
    have hp₂ : (1 + ‖x‖) ^ k₂ ≤ (1 + ‖x‖) ^ (max k₁ k₂) :=
      pow_le_pow_right₀ hx1 (le_max_right _ _)
    calc ‖g.toFun x + h.toFun x‖
        ≤ ‖g.toFun x‖ + ‖h.toFun x‖ := norm_add_le _ _
      _ ≤ C₁ * (1 + ‖x‖) ^ k₁ + C₂ * (1 + ‖x‖) ^ k₂ := add_le_add (hbd₁ x) (hbd₂ x)
      _ ≤ C₁ * (1 + ‖x‖) ^ (max k₁ k₂) + C₂ * (1 + ‖x‖) ^ (max k₁ k₂) :=
          add_le_add (mul_le_mul_of_nonneg_left hp₁ hC₁) (mul_le_mul_of_nonneg_left hp₂ hC₂)
      _ = (C₁ + C₂) * (1 + ‖x‖) ^ (max k₁ k₂) := by ring⟩

private instance (n : ℕ) : Sub (PolyGrow n) where
  sub g h := g + (-h)

private instance (n : ℕ) : SMul ℂ (PolyGrow n) where
  smul c g := ⟨fun x => c * g.toFun x, continuous_const.mul g.cont, by
    obtain ⟨C, k, hC, hbd⟩ := g.poly_bound
    refine ⟨‖c‖ * C, k, mul_nonneg (norm_nonneg _) hC, fun x => ?_⟩
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbd x) (norm_nonneg _)⟩

private instance (n : ℕ) : Mul (PolyGrow n) where
  mul g h := ⟨fun x => g.toFun x * h.toFun x, g.cont.mul h.cont, by
    obtain ⟨C₁, k₁, hC₁, hbd₁⟩ := g.poly_bound
    obtain ⟨C₂, k₂, hC₂, hbd₂⟩ := h.poly_bound
    refine ⟨C₁ * C₂, k₁ + k₂, mul_nonneg hC₁ hC₂, fun x => ?_⟩
    calc ‖g.toFun x * h.toFun x‖
        = ‖g.toFun x‖ * ‖h.toFun x‖ := norm_mul _ _
      _ ≤ (C₁ * (1 + ‖x‖) ^ k₁) * (C₂ * (1 + ‖x‖) ^ k₂) :=
          mul_le_mul (hbd₁ x) (hbd₂ x) (norm_nonneg _) (mul_nonneg hC₁ (by positivity))
      _ = (C₁ * C₂) * (1 + ‖x‖) ^ (k₁ + k₂) := by rw [pow_add]; ring⟩

private instance (n : ℕ) : AddCommGroup (PolyGrow n) where
  add_assoc a b c := PolyGrow.ext (add_assoc a.toFun b.toFun c.toFun)
  zero_add a := PolyGrow.ext (zero_add a.toFun)
  add_zero a := PolyGrow.ext (add_zero a.toFun)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := PolyGrow.ext (neg_add_cancel a.toFun)
  add_comm a b := PolyGrow.ext (add_comm a.toFun b.toFun)

private instance (n : ℕ) : Module ℂ (PolyGrow n) where
  one_smul a := PolyGrow.ext (by ext x; change 1 * a.toFun x = a.toFun x; ring)
  mul_smul c d a := PolyGrow.ext (by ext x; change (c * d) * a.toFun x = c * (d * a.toFun x); ring)
  smul_zero c := PolyGrow.ext (by ext x; change c * 0 = 0; ring)
  smul_add c a b := PolyGrow.ext (by ext x; change c * (a.toFun x + b.toFun x) = c * a.toFun x + c * b.toFun x; ring)
  add_smul c d a := PolyGrow.ext (by ext x; change (c + d) * a.toFun x = c * a.toFun x + d * a.toFun x; ring)
  zero_smul a := PolyGrow.ext (by ext x; change 0 * a.toFun x = 0; ring)

private lemma integrable_one_add_norm_pow_mul_exp {n : ℕ} (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) => (1 + ‖x‖) ^ k * Real.exp (-c * ‖x‖ ^ 2)) := by
  let M : ℝ := 2 ^ k * (2 / c) ^ k * (Nat.factorial k : ℝ) * Real.exp (c / 2)
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin n) => M * Real.exp (-(c / 2) * ‖x‖ ^ 2)) :=
    (integrable_exp_neg_mul_norm_sq (by linarith : 0 < c / 2)).const_mul M
  refine Integrable.mono' hdom
    (((continuous_const.add continuous_norm).pow k).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have hnn : 0 ≤ (1 + ‖x‖) ^ k * Real.exp (-c * ‖x‖ ^ 2) := by positivity
  rw [Real.norm_of_nonneg hnn]
  have h1 : 1 + ‖x‖ ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖x‖)]
  have h2 : (1 + ‖x‖) ^ k ≤ 2 ^ k * (1 + ‖x‖ ^ 2) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 k
  have h3 : ((c / 2) * (1 + ‖x‖ ^ 2)) ^ k / (Nat.factorial k : ℝ) ≤
      Real.exp ((c / 2) * (1 + ‖x‖ ^ 2)) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (c / 2) * (1 + ‖x‖ ^ 2)) (k + 1)
    exact (Finset.single_le_sum (f := fun i => ((c / 2) * (1 + ‖x‖ ^ 2)) ^ i / (Nat.factorial i : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans hsum
  have h4 : (1 + ‖x‖ ^ 2) ^ k ≤ (2 / c) ^ k * (Nat.factorial k : ℝ) * Real.exp (c / 2) *
      Real.exp ((c / 2) * ‖x‖ ^ 2) := by
    rw [mul_pow] at h3
    have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hc2_pos : 0 < (c / 2) ^ k := by positivity
    rw [div_le_iff₀ hfac_pos] at h3
    calc (1 + ‖x‖ ^ 2) ^ k
        = ((c / 2) * (2 / c)) ^ k * (1 + ‖x‖ ^ 2) ^ k := by
          rw [show c / 2 * (2 / c) = 1 by field_simp, one_pow, one_mul]
      _ = ((c / 2) ^ k * (1 + ‖x‖ ^ 2) ^ k) * (2 / c) ^ k := by
          rw [mul_pow, mul_right_comm]
      _ ≤ (Real.exp ((c / 2) * (1 + ‖x‖ ^ 2)) * (Nat.factorial k : ℝ)) * (2 / c) ^ k := by
          gcongr
      _ = (2 / c) ^ k * (Nat.factorial k : ℝ) * Real.exp (c / 2) *
          Real.exp ((c / 2) * ‖x‖ ^ 2) := by
          rw [mul_add, mul_one, Real.exp_add]; ring
  have hexp_comb : Real.exp ((c / 2) * ‖x‖ ^ 2) * Real.exp (-c * ‖x‖ ^ 2) =
      Real.exp (-(c / 2) * ‖x‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (1 + ‖x‖) ^ k * Real.exp (-c * ‖x‖ ^ 2)
      ≤ (2 ^ k * (1 + ‖x‖ ^ 2) ^ k) * Real.exp (-c * ‖x‖ ^ 2) := by gcongr
    _ ≤ (2 ^ k * ((2 / c) ^ k * (Nat.factorial k : ℝ) * Real.exp (c / 2) *
          Real.exp ((c / 2) * ‖x‖ ^ 2))) * Real.exp (-c * ‖x‖ ^ 2) := by gcongr
    _ = (2 ^ k * (2 / c) ^ k * (Nat.factorial k : ℝ) * Real.exp (c / 2)) *
          (Real.exp ((c / 2) * ‖x‖ ^ 2) * Real.exp (-c * ‖x‖ ^ 2)) := by ring
    _ = M * Real.exp (-(c / 2) * ‖x‖ ^ 2) := by rw [hexp_comb]

private lemma PolyGrow.integrable_mul_density {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x)
    (hf_bd : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x, f x ≤ C * Real.exp (-c * ‖x‖ ^ 2))
    (g h : PolyGrow n) :
    Integrable (fun y => starRingEnd ℂ (g.toFun y) * h.toFun y * (f y : ℂ)) := by
  obtain ⟨Cf, cf, hCf, hcf, hfbd⟩ := hf_bd
  obtain ⟨Cg, kg, hCg, hgbd⟩ := g.poly_bound
  obtain ⟨Ch, kh, hCh, hhbd⟩ := h.poly_bound
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      (Cg * Ch * Cf) * ((1 + ‖y‖) ^ (kg + kh) * Real.exp (-cf * ‖y‖ ^ 2))) :=
    (integrable_one_add_norm_pow_mul_exp (kg + kh) hcf).const_mul _
  refine Integrable.mono' hdom
    (((Complex.continuous_conj.comp g.cont).mul h.cont).mul
      (Complex.continuous_ofReal.comp hf_cont)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (hf_pos y).le]
  have hmul1 : ‖g.toFun y‖ * ‖h.toFun y‖ ≤ (Cg * (1 + ‖y‖) ^ kg) * (Ch * (1 + ‖y‖) ^ kh) :=
    mul_le_mul (hgbd y) (hhbd y) (norm_nonneg _) (mul_nonneg hCg (by positivity))
  calc ‖g.toFun y‖ * ‖h.toFun y‖ * f y
      ≤ ((Cg * (1 + ‖y‖) ^ kg) * (Ch * (1 + ‖y‖) ^ kh)) * (Cf * Real.exp (-cf * ‖y‖ ^ 2)) :=
        mul_le_mul hmul1 (hfbd y) (hf_pos y).le (mul_nonneg (mul_nonneg hCg (by positivity))
          (mul_nonneg hCh (by positivity)))
    _ = (Cg * Ch * Cf) * ((1 + ‖y‖) ^ (kg + kh) * Real.exp (-cf * ‖y‖ ^ 2)) := by
        rw [pow_add]; ring

private noncomputable def weightedInner {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g h : PolyGrow n) : ℂ :=
  ∫ y, starRingEnd ℂ (g.toFun y) * h.toFun y * (f y : ℂ)

@[instance_reducible] private noncomputable def weightedInner_core {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x)
    (hf_bd : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x, f x ≤ C * Real.exp (-c * ‖x‖ ^ 2)) :
    InnerProductSpace.Core ℂ (PolyGrow n) where
  inner := weightedInner f
  conj_inner_symm x y := by
    dsimp [weightedInner]
    rw [← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  re_inner_nonneg x := by
    dsimp [weightedInner]
    have heq : (fun z => starRingEnd ℂ (x.toFun z) * x.toFun z * (f z : ℂ)) =
        fun z => ((‖x.toFun z‖ ^ 2 * f z : ℝ) : ℂ) := by
      ext z
      rw [Complex.conj_mul']
      push_cast
      ring
    rw [heq]
    have hint_ofReal : ∫ z, ((‖x.toFun z‖ ^ 2 * f z : ℝ) : ℂ) =
        ((∫ z, ‖x.toFun z‖ ^ 2 * f z : ℝ) : ℂ) :=
      integral_ofReal
    rw [hint_ofReal, Complex.ofReal_re]
    exact integral_nonneg fun z => mul_nonneg (sq_nonneg _) (hf_pos z).le
  definite x hx := by
    dsimp [weightedInner] at hx
    have heq : (fun z => starRingEnd ℂ (x.toFun z) * x.toFun z * (f z : ℂ)) =
        fun z => ((‖x.toFun z‖ ^ 2 * f z : ℝ) : ℂ) := by
      ext z
      rw [Complex.conj_mul']
      push_cast
      ring
    rw [heq] at hx
    have hint_ofReal : ∫ z, ((‖x.toFun z‖ ^ 2 * f z : ℝ) : ℂ) =
        ((∫ z, ‖x.toFun z‖ ^ 2 * f z : ℝ) : ℂ) :=
      integral_ofReal
    rw [hint_ofReal] at hx
    have hx_real : ∫ z, ‖x.toFun z‖ ^ 2 * f z = 0 := Complex.ofReal_eq_zero.mp hx
    have hint : Integrable (fun z => ‖x.toFun z‖ ^ 2 * f z) := by
      have hintC := PolyGrow.integrable_mul_density hf_cont hf_pos hf_bd x x
      rw [heq] at hintC
      exact hintC.re.congr (Filter.Eventually.of_forall fun z => RCLike.ofReal_re _)
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun z => mul_nonneg (sq_nonneg _) (hf_pos z).le) hint).mp hx_real
    have hcont : Continuous (fun z => ‖x.toFun z‖ ^ 2 * f z) :=
      ((x.cont.norm).pow 2).mul hf_cont
    have hall : ∀ z, ‖x.toFun z‖ ^ 2 * f z = 0 := by
      intro z
      by_contra hz
      have hzpos : 0 < ‖x.toFun z‖ ^ 2 * f z :=
        lt_of_le_of_ne (mul_nonneg (sq_nonneg _) (hf_pos z).le) (Ne.symm hz)
      have hopen : IsOpen {w | 0 < ‖x.toFun w‖ ^ 2 * f w} :=
        isOpen_lt continuous_const hcont
      have hpos_meas : 0 < volume {w | 0 < ‖x.toFun w‖ ^ 2 * f w} :=
        hopen.measure_pos volume ⟨z, hzpos⟩
      have hzero_meas : volume {w | 0 < ‖x.toFun w‖ ^ 2 * f w} = 0 :=
        measure_mono_null (fun w hw => ne_of_gt hw) (ae_iff.mp hae)
      exact hpos_meas.ne' hzero_meas
    apply PolyGrow.ext
    ext z
    have hz := mul_eq_zero.mp (hall z)
    rcases hz with hz | hz
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
    · exact absurd hz (hf_pos z).ne'
  add_left x y z := by
    dsimp [weightedInner]
    have h1 := PolyGrow.integrable_mul_density hf_cont hf_pos hf_bd x z
    have h2 := PolyGrow.integrable_mul_density hf_cont hf_pos hf_bd y z
    rw [← integral_add h1 h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    change starRingEnd ℂ (x.toFun w + y.toFun w) * z.toFun w * (f w : ℂ) = _
    simp [map_add, add_mul]
  smul_left x y r := by
    dsimp [weightedInner]
    have hfun : (fun w => starRingEnd ℂ ((r • x).toFun w) * y.toFun w * (f w : ℂ)) =
        fun w => starRingEnd ℂ r * (starRingEnd ℂ (x.toFun w) * y.toFun w * (f w : ℂ)) := by
      ext w
      change starRingEnd ℂ (r * x.toFun w) * y.toFun w * (f w : ℂ) = _
      simp [map_mul, mul_assoc]
    rw [hfun, integral_const_mul]

private noncomputable def characterPoly {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : PolyGrow n where
  toFun y := Complex.exp (2 * Real.pi * Complex.I * (inner ℝ v y : ℂ))
  cont := Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
  poly_bound := ⟨1, 0, by norm_num, fun y => by
    have h : 2 * Real.pi * Complex.I * (inner ℝ v y : ℂ) =
        ((2 * Real.pi * inner ℝ v y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
    simp⟩

private lemma character_weightedInner_eq {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    (hfull : latticeSpan L = ⊤)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x)
    (hf_summ : ∀ x, Summable (fun γ : dualLattice L => f (x + (γ : EuclideanSpace ℝ (Fin n)))))
    (hf_sum : ∀ x, ∑' γ : dualLattice L, f (x + (γ : EuclideanSpace ℝ (Fin n))) =
      (latticeDet (dualLattice L))⁻¹)
    (hf_int : ∫ x, f x = 1)
    (l₁ l₂ : L) :
    weightedInner f (characterPoly (l₁ : EuclideanSpace ℝ (Fin n)))
      (characterPoly (l₂ : EuclideanSpace ℝ (Fin n))) = if l₁ = l₂ then 1 else 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let L_dual := dualLattice L
  have : DiscreteTopology L_dual := dualLattice_discrete L
  have hdual_span : latticeSpan L_dual = ⊤ := by
    rw [dualLattice_span, hfull]
  let μ : E := (l₂ : E) - (l₁ : E)
  have hμ_mem : μ ∈ L := L.sub_mem l₂.2 l₁.2
  have hμ_zero : μ = 0 ↔ l₁ = l₂ := by
    simp only [μ, sub_eq_zero, Subtype.ext_iff, eq_comm]
  let χ : E → ℂ := fun y => Complex.exp (2 * Real.pi * Complex.I * (inner ℝ μ y : ℂ))
  have hinner_eq : weightedInner f (characterPoly (l₁ : E)) (characterPoly (l₂ : E)) =
      ∫ y : E, χ y * (f y : ℂ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp [characterPoly, χ, μ]
    have hconj : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (l₁ : E) y : ℂ))) =
        Complex.exp (-(2 * Real.pi * Complex.I * (inner ℝ (l₁ : E) y : ℂ))) := by
      have harg : 2 * Real.pi * Complex.I * (inner ℝ (l₁ : E) y : ℂ) =
          ((2 * Real.pi * inner ℝ (l₁ : E) y : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring
    rw [hconj, ← Complex.exp_add]
    congr 2
    rw [inner_sub_left]
    push_cast
    ring
  rw [hinner_eq]
  obtain ⟨bL⟩ := discrete_exists_zBasis L_dual
  have hrk : latticeRank L_dual = n := by
    rw [latticeRank, hdual_span, finrank_top, finrank_euclideanSpace_fin]
  let bL' : Module.Basis (Fin n) ℤ L_dual := bL.reindex (Fin.castOrderIso hrk).toEquiv
  let bR : Module.Basis (Fin n) ℝ E :=
    ((zBasisToRealBasis bL).map (LinearEquiv.ofTop (latticeSpan L_dual) hdual_span)).reindex
      (Fin.castOrderIso hrk).toEquiv
  have hbR_coe : ∀ i : Fin n, (bR i : E) = (bL' i : E) := fun i => by
    simp [bR, bL', zBasisToRealBasis_coe]
  let Γ : Submodule ℤ E := Submodule.span ℤ (Set.range ⇑bR)
  have hΓ_eq : Γ = L_dual := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      rw [hbR_coe]
      exact (bL' i).2
    · intro x hx
      let lx : L_dual := ⟨x, hx⟩
      have hx_rep : lx = ∑ i : Fin n, bL'.repr lx i • bL' i := (bL'.sum_repr lx).symm
      have hxE : x = ∑ i : Fin n, bL'.repr lx i • (bR i : E) := by
        have h := congrArg (fun z : L_dual => (z : E)) hx_rep
        simp only [Submodule.coe_sum, SetLike.val_smul] at h
        simpa only [hbR_coe] using h
      rw [hxE]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let eΓL : Γ ≃ L_dual := Equiv.subtypeEquivRight (fun x => by rw [hΓ_eq])
  let F := ZSpan.fundamentalDomain bR
  have hF_meas : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet bR
  have hfd : MeasureTheory.IsAddFundamentalDomain Γ F volume :=
    ZSpan.isAddFundamentalDomain bR volume
  have : VAddInvariantMeasure (↥Γ) E volume :=
    ⟨fun c _ hs => (measurePreserving_add_left volume (c : E)).measure_preimage hs.nullMeasurableSet⟩
  have hf_intble : Integrable f := by
    have hlint : ∫⁻ x, ENNReal.ofReal (f x) < ⊤ := by
      have : ∫ x, f x = (∫⁻ x, ENNReal.ofReal (f x)).toReal :=
        integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => (hf_pos x).le)
          hf_cont.aestronglyMeasurable
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.toReal_top] at this
      linarith [hf_int]
    refine ⟨hf_cont.aestronglyMeasurable, ?_⟩
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_pos _).le] using hlint
  have hχ_norm : ∀ y, ‖χ y‖ = 1 := fun y => by
    have harg : 2 * Real.pi * Complex.I * (inner ℝ μ y : ℂ) =
        ((2 * Real.pi * inner ℝ μ y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [show χ y = Complex.exp (2 * Real.pi * Complex.I * (inner ℝ μ y : ℂ)) from rfl,
      harg, Complex.norm_exp_ofReal_mul_I]
  have hχf_cont : Continuous (fun y => χ y * (f y : ℂ)) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).mul
      (Complex.continuous_ofReal.comp hf_cont)
  have hχf_int : Integrable (fun y => χ y * (f y : ℂ)) := by
    refine Integrable.mono' hf_intble hχf_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul, hχ_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (hf_pos y).le]
  have hχ_per : ∀ (y : E) (γ : Γ), χ (y + (γ : E)) = χ y := by
    intro y γ
    have hγ_dual : (γ : E) ∈ L_dual := hΓ_eq ▸ γ.2
    obtain ⟨z, hz⟩ := hγ_dual.2 μ hμ_mem
    dsimp [χ]
    rw [inner_add_right, hz]
    push_cast
    rw [mul_add, Complex.exp_add]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) = 1 := by
      have : 2 * Real.pi * Complex.I * (z : ℂ) = (z : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [h1, mul_one]
  have hfold : ∫ y : E, χ y * (f y : ℂ) =
      ∑' γ : Γ, ∫ y in F, χ y * (f (y + (γ : E)) : ℂ) := by
    rw [hfd.integral_eq_tsum'' _ hχf_int]
    refine tsum_congr fun γ => setIntegral_congr_fun hF_meas fun y _ => ?_
    change χ ((γ : E) + y) * (f ((γ : E) + y) : ℂ) = χ y * (f (y + (γ : E)) : ℂ)
    rw [add_comm (γ : E) y, hχ_per y γ]
  have h_summ_norm : (∑' γ : Γ, ∫⁻ y in F, ‖χ y * (f (y + (γ : E)) : ℂ)‖ₑ) ≠ ⊤ := by
    have heq : (∑' γ : Γ, ∫⁻ y in F, ‖χ y * (f (y + (γ : E)) : ℂ)‖ₑ) =
        ∑' γ : Γ, ∫⁻ y in F, ENNReal.ofReal (f ((γ : E) + y)) := by
      refine tsum_congr fun γ => setLIntegral_congr_fun hF_meas fun y _ => ?_
      rw [eNorm_mul, ← eNorm_norm (χ y), hχ_norm, eNorm_one, one_mul,
        ← eNorm_norm ((f (y + (γ : E)) : ℝ) : ℂ), Complex.norm_real,
        Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs, abs_abs,
        abs_of_nonneg (hf_pos _).le, add_comm y (γ : E)]
    have hl : (∑' γ : Γ, ∫⁻ y in F, ENNReal.ofReal (f ((γ : E) + y))) =
        ∫⁻ x, ENNReal.ofReal (f x) := by
      rw [hfd.lintegral_eq_tsum'' (fun x => ENNReal.ofReal (f x))]
      rfl
    rw [heq, hl]
    exact hf_intble.lintegral_lt_top.ne
  have h_aesm : ∀ γ : Γ, AEStronglyMeasurable (fun y : E => χ y * (f (y + (γ : E)) : ℂ))
      (volume.restrict F) := fun γ =>
    ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id)))).mul
      (Complex.continuous_ofReal.comp (hf_cont.comp (continuous_id.add continuous_const)))).aestronglyMeasurable
  rw [hfold, ← integral_tsum h_aesm h_summ_norm]
  have hsum_F : ∫ y in F, ∑' γ : Γ, χ y * (f (y + (γ : E)) : ℂ) =
      (latticeDet L_dual : ℂ)⁻¹ * ∫ y in F, χ y := by
    have hfun : (fun y => ∑' γ : Γ, χ y * (f (y + (γ : E)) : ℂ)) =
        fun y => (latticeDet L_dual : ℂ)⁻¹ * χ y := by
      ext y
      have hsummΓ_real : Summable (fun γ : Γ => f (y + (γ : E))) :=
        eΓL.summable_iff.mpr (hf_summ y)
      have hsummΓ_C : Summable (fun γ : Γ => (f (y + (γ : E)) : ℂ)) :=
        Complex.ofRealCLM.summable hsummΓ_real
      rw [tsum_mul_left]
      have htsum_C : ∑' γ : Γ, (f (y + (γ : E)) : ℂ) =
          ((∑' γ : Γ, f (y + (γ : E)) : ℝ) : ℂ) :=
        (Complex.ofRealCLM.map_tsum hsummΓ_real).symm
      have htsum_eq : ∑' γ : Γ, f (y + (γ : E)) = ∑' l : L_dual, f (y + (l : E)) :=
        eΓL.tsum_eq (fun l : L_dual => f (y + (l : E)))
      rw [htsum_C, htsum_eq, hf_sum y]
      push_cast
      ring
    rw [hfun, integral_const_mul]
  rw [hsum_F]
  let eE : E ≃ₗ[ℝ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let T : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := bR.equivFun.symm.trans eE
  have hT_det : LinearMap.det (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ≠ 0 := by
    intro h0
    have h1 : LinearMap.det ((T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ∘ₗ
        (T.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) = 1 := by
      have hid : (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ∘ₗ
          (T.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = LinearMap.id := by
        ext x i; simp
      rw [hid, LinearMap.det_id]
    rw [LinearMap.det_comp, h0, zero_mul] at h1
    exact zero_ne_one h1
  let Q : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1)
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hpre : (WithLp.toLp 2) ⁻¹' F = T '' Q := by
    ext x
    simp only [Set.mem_preimage, F, ZSpan.mem_fundamentalDomain, Set.mem_image, Q,
      Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hx
      refine ⟨bR.equivFun (WithLp.toLp 2 x), fun i => by simpa using hx i, ?_⟩
      change eE (bR.equivFun.symm (bR.equivFun (WithLp.toLp 2 x))) = x
      simp [eE]
      rfl
    · rintro ⟨t, ht, rfl⟩
      have heq : WithLp.toLp 2 (T t) = bR.equivFun.symm t := by
        ext i; rfl
      rw [heq]
      intro i
      change bR.equivFun (bR.equivFun.symm t) i ∈ Set.Ico 0 1
      rw [LinearEquiv.apply_symm_apply]
      exact ht i
  have hvol_F : volume F = ENNReal.ofReal (latticeDet L_dual) := by
    let b₀ : Module.Basis (Fin n) ℝ (Fin n → ℝ) := bR.map eE
    have hpre₀ : (WithLp.toLp 2) ⁻¹' F = ZSpan.fundamentalDomain b₀ := by
      ext y
      simp only [Set.mem_preimage, F, ZSpan.mem_fundamentalDomain, b₀, Module.Basis.map_repr,
        LinearEquiv.trans_apply]
      rfl
    have hpres := (PiLp.volume_preserving_toLp (Fin n)).measure_preimage hF_meas.nullMeasurableSet
    rw [hpre₀, ZSpan.volume_fundamentalDomain b₀] at hpres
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
  have hT_cont : Continuous (T : (Fin n → ℝ) → (Fin n → ℝ)) :=
    LinearMap.continuous_on_pi _
  have hmap_T : Measure.map (T : (Fin n → ℝ) → (Fin n → ℝ)) (volume.restrict Q) =
      ENNReal.ofReal |LinearMap.det (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))|⁻¹ •
        volume.restrict (T '' Q) := by
    ext s hs
    rw [Measure.map_apply hT_cont.measurable hs, Measure.restrict_apply (hT_cont.measurable hs),
      smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    have hpre_s : (T ⁻¹' s) ∩ Q = T ⁻¹' (T '' Q ∩ s) := by
      ext t
      simp [T.injective.mem_set_image, and_comm]
    rw [hpre_s]
    have hlin := Real.map_linearMap_volume_pi_eq_smul_volume_pi hT_det
    have hmeas_int : MeasurableSet (T '' Q ∩ s) :=
      (T.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.measurableSet_image.mpr
        hQ_meas).inter hs
    have h := congrArg (fun ν : Measure (Fin n → ℝ) => ν (T '' Q ∩ s)) hlin
    rw [Measure.map_apply (LinearMap.continuous_on_pi (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))).measurable
      hmeas_int, smul_apply, smul_eq_mul, abs_inv] at h
    rw [Set.inter_comm s (T '' Q)]
    exact h
  have hvol_Q : (volume : Measure (Fin n → ℝ)) Q = 1 := by
    rw [show Q = Set.pi Set.univ (fun _ : Fin n => Set.Ico (0 : ℝ) 1) from rfl,
      volume_pi_pi]
    simp [Real.volume_Ico]
  have hdet_eq : |LinearMap.det (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| = latticeDet L_dual := by
    have h1 := congrArg (fun ν : Measure (Fin n → ℝ) => ν Set.univ) hmap_T
    rw [Measure.map_apply hT_cont.measurable MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hvol_Q,
      smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h1
    have hvol_TQ : (volume : Measure (Fin n → ℝ)) (T '' Q) = ENNReal.ofReal (latticeDet L_dual) := by
      rw [← hpre, (PiLp.volume_preserving_toLp (Fin n)).measure_preimage hF_meas.nullMeasurableSet,
        hvol_F]
    rw [hvol_TQ, ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _))] at h1
    have hpos_det : 0 < |LinearMap.det (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| :=
      abs_pos.mpr hT_det
    have hpos_lat : 0 < latticeDet L_dual := latticeDet_pos L_dual
    have hmul1 : |LinearMap.det (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))|⁻¹ * latticeDet L_dual = 1 := by
      rw [← ENNReal.ofReal_one] at h1
      exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) zero_le_one).mp h1.symm
    field_simp [hpos_det.ne'] at hmul1
    linarith
  have hset_F : ∫ y in F, χ y =
      (latticeDet L_dual : ℂ) * ∫ t in Q, χ (WithLp.toLp 2 (T t)) := by
    have hpres := (PiLp.volume_preserving_toLp (Fin n)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding χ F
    rw [← hpres, hpre]
    have hχ_cont : Continuous (fun x : Fin n → ℝ => χ (WithLp.toLp 2 x)) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).comp (PiLp.continuous_toLp 2 _)
    have hint_Q : ∫ t in Q, χ (WithLp.toLp 2 (T t)) =
        (|LinearMap.det (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))|⁻¹ : ℝ) •
          ∫ x in T '' Q, χ (WithLp.toLp 2 x) := by
      have hm := MeasureTheory.integral_map hT_cont.aemeasurable
        hχ_cont.aestronglyMeasurable (μ := (volume : Measure (Fin n → ℝ)).restrict Q)
      rw [hmap_T, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _))] at hm
      exact hm.symm
    rw [hdet_eq] at hint_Q
    rw [hint_Q, Complex.real_smul]
    push_cast
    have hpos : (latticeDet L_dual : ℂ) ≠ 0 := by
      exact_mod_cast (latticeDet_pos L_dual).ne'
    field_simp [hpos]
  rw [hset_F, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (latticeDet_pos L_dual).ne'), one_mul]
  let a : Fin n → ℤ := fun j => Classical.choose ((bL' j).2.2 μ hμ_mem)
  have ha_spec : ∀ j : Fin n, inner ℝ μ (bR j) = (a j : ℝ) := fun j => by
    rw [hbR_coe]
    exact Classical.choose_spec ((bL' j).2.2 μ hμ_mem)
  have hχ_prod : ∀ t : Fin n → ℝ, χ (WithLp.toLp 2 (T t)) =
      ∏ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * (a j : ℂ) * (t j : ℂ)) := by
    intro t
    have hTt : WithLp.toLp 2 (T t) = ∑ j : Fin n, t j • bR j := by
      have h1 : WithLp.toLp 2 (T t) = bR.equivFun.symm t := by
        ext i; rfl
      rw [h1, bR.equivFun_symm_apply]
    rw [hTt]
    dsimp [χ]
    rw [inner_sum]
    simp_rw [real_inner_smul_right, ha_spec]
    push_cast
    simp_rw [Finset.mul_sum]
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    ring
  simp_rw [hχ_prod]
  have hrestrict_pi : (volume : Measure (Fin n → ℝ)).restrict Q =
      Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
    dsimp [Q]
    rw [show (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ => volume) from rfl,
      Measure.restrict_pi_pi]
  rw [hrestrict_pi]
  have : ∀ _ : Fin n, IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) :=
    fun _ => ⟨by simp [Real.volume_Ico]⟩
  have hint_prod := integral_fintype_prod_eq_prod
    (fun j (s : ℝ) => Complex.exp (2 * Real.pi * Complex.I * (a j : ℂ) * (s : ℂ)))
    (μ := fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))
  rw [hint_prod]
  have h1d : ∀ j : Fin n,
      ∫ s in Set.Ico (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * (a j : ℂ) * (s : ℂ)) =
        if a j = 0 then 1 else 0 := by
    intro j
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    by_cases haj : a j = 0
    · simp [haj]
    · rw [ite_eq_right haj]
      let c : ℂ := 2 * Real.pi * Complex.I * (a j : ℂ)
      have hc : c ≠ 0 := by
        dsimp [c]
        simp [Real.pi_ne_zero, Complex.I_ne_zero, haj]
      have hderiv : ∀ s : ℝ, HasDerivAt (fun u : ℝ => Complex.exp (c * (u : ℂ)) / c)
          (Complex.exp (c * (s : ℂ))) s := fun s => by
        have h1 : HasDerivAt (fun u : ℝ => Complex.exp (c * (u : ℂ)))
            (Complex.exp (c * (s : ℂ)) * (c * 1)) s :=
          (Complex.hasDerivAt_exp _).comp s ((Complex.ofRealCLM.hasDerivAt).const_mul c)
        simpa [hc] using h1.div_const c
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hderiv s)
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1)
      have hrewrite : (fun s : ℝ => Complex.exp (2 * Real.pi * Complex.I * (a j : ℂ) * (s : ℂ))) =
          fun s : ℝ => Complex.exp (c * (s : ℂ)) := by
        ext s; simp [c]
      rw [hrewrite, hint]
      have hexp1 : Complex.exp c = 1 := by
        have : c = (a j : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp [c]; ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      simp [hexp1]
  simp_rw [h1d]
  have hprod_ite : (∏ j : Fin n, if a j = 0 then (1 : ℂ) else 0) =
      if (∀ j : Fin n, a j = 0) then 1 else 0 := by
    by_cases h : ∀ j : Fin n, a j = 0
    · simp [h]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨j₀, hj₀⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  rw [hprod_ite]
  have ha_iff : (∀ j : Fin n, a j = 0) ↔ μ = 0 := by
    constructor
    · intro ha0
      have hinner0 : ∀ j : Fin n, inner ℝ μ (bR j) = 0 := fun j => by
        rw [ha_spec j, ha0 j, Int.cast_zero]
      have hmem_span : μ ∈ Submodule.span ℝ (Set.range bR) := by
        rw [bR.span_eq]; trivial
      have hμ_self : inner ℝ μ μ = 0 := by
        refine Submodule.span_induction (p := fun w _ => inner ℝ μ w = 0)
          (by rintro _ ⟨j, rfl⟩; exact hinner0 j) (by simp)
          (fun u v _ _ hu hv => by simp [inner_add_right, hu, hv])
          (fun r u _ hu => by simp [inner_smul_right, hu]) hmem_span
      exact inner_self_eq_zero.mp hμ_self
    · intro hμ0 j
      have h : (a j : ℝ) = 0 := by rw [← ha_spec j, hμ0, inner_zero_left]
      exact Int.cast_eq_zero.mp h
  simp_rw [ha_iff, hμ_zero]

private noncomputable def coordExtPoly {n : ℕ} (i : Fin (n + 1)) : PolyGrow n where
  toFun y := if h : i.val < n then (y ⟨i.val, h⟩ : ℂ) else 1
  cont := by
    split_ifs with h
    · exact Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) ⟨i.val, h⟩)
    · exact continuous_const
  poly_bound := ⟨1, 1, by norm_num, fun y => by
    split_ifs with h
    · rw [Complex.norm_real, one_mul, pow_one]
      have hle : ‖y ⟨i.val, h⟩‖ ≤ ‖y‖ := PiLp.norm_apply_le y ⟨i.val, h⟩
      linarith [norm_nonneg y]
    · simp⟩

private instance (n : ℕ) : CommMonoid (PolyGrow n) where
  mul_assoc a b c := PolyGrow.ext (by ext x; change a.toFun x * b.toFun x * c.toFun x = a.toFun x * (b.toFun x * c.toFun x); ring)
  one_mul a := PolyGrow.ext (by ext x; change 1 * a.toFun x = a.toFun x; ring)
  mul_one a := PolyGrow.ext (by ext x; change a.toFun x * 1 = a.toFun x; ring)
  mul_comm a b := PolyGrow.ext (by ext x; change a.toFun x * b.toFun x = b.toFun x * a.toFun x; ring)

private noncomputable def multisetMono {n : ℕ} (m : Multiset (Fin (n + 1))) : PolyGrow n :=
  (m.map coordExtPoly).prod

private lemma multisetMono_toFun {n : ℕ} (m : Multiset (Fin (n + 1)))
    (y : EuclideanSpace ℝ (Fin n)) :
    (multisetMono m).toFun y = (m.map (fun i => (coordExtPoly i).toFun y)).prod := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | @cons i m ih =>
    dsimp [multisetMono]
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    change (coordExtPoly i).toFun y * (multisetMono m).toFun y = _
    rw [ih]

private lemma coordExtPoly_last {n : ℕ} : coordExtPoly (Fin.last n) = (1 : PolyGrow n) := by
  apply PolyGrow.ext
  ext y
  change (if h : (Fin.last n).val < n then (y ⟨(Fin.last n).val, h⟩ : ℂ) else 1) = 1
  simp

private lemma multisetMono_pad_last {n : ℕ} (m : Multiset (Fin (n + 1))) (k : ℕ) :
    multisetMono (m + Multiset.replicate k (Fin.last n)) = multisetMono m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.add_cons]
    dsimp [multisetMono]
    rw [Multiset.map_cons, Multiset.prod_cons, coordExtPoly_last, one_mul]
    exact ih

private noncomputable def polySubspace (n d : ℕ) : Submodule ℂ (PolyGrow n) :=
  Submodule.span ℂ (Set.range (fun s : Sym (Fin (n + 1)) d => multisetMono s.1))

private lemma multisetMono_mem_polySubspace {n d k : ℕ} (hk : k ≤ d)
    (s : Sym (Fin (n + 1)) k) :
    multisetMono s.1 ∈ polySubspace n d := by
  let s' : Sym (Fin (n + 1)) d :=
    ⟨s.1 + Multiset.replicate (d - k) (Fin.last n), by
      simp [Nat.add_sub_of_le hk]⟩
  have h1 : multisetMono s.1 = multisetMono s'.1 := (multisetMono_pad_last s.1 (d - k)).symm
  rw [h1]
  exact Submodule.subset_span ⟨s', rfl⟩

private noncomputable def innerPoly {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : PolyGrow n :=
  ∑ j : Fin n, (v j : ℂ) • coordExtPoly j.castSucc

private lemma innerPoly_toFun {n : ℕ} (v y : EuclideanSpace ℝ (Fin n)) :
    (innerPoly v).toFun y = (inner ℝ v y : ℂ) := by
  have heval : ∀ (S : Finset (Fin n)) (g : Fin n → PolyGrow n),
      (∑ j ∈ S, g j).toFun y = ∑ j ∈ S, (g j).toFun y := by
    intro S g
    classical
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (g a + ∑ j ∈ S, g j).toFun y = _
      rw [show (g a + ∑ j ∈ S, g j).toFun y = (g a).toFun y + (∑ j ∈ S, g j).toFun y from rfl, ih]
  rw [innerPoly, heval, PiLp.inner_apply]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcast : (coordExtPoly j.castSucc).toFun y = (y j : ℂ) := by
    change (if h : j.castSucc.val < n then (y ⟨j.castSucc.val, h⟩ : ℂ) else 1) = (y j : ℂ)
    simp [j.isLt]
  have hsmul : ((v j : ℂ) • coordExtPoly j.castSucc).toFun y =
      (v j : ℂ) * (coordExtPoly j.castSucc).toFun y := rfl
  rw [hsmul, hcast, RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]
  ring

private lemma poly_sum_mul {n : ℕ} (S : Finset (Fin n)) (g : Fin n → PolyGrow n) (h : PolyGrow n) :
    (∑ j ∈ S, g j) * h = ∑ j ∈ S, g j * h := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply PolyGrow.ext; ext y
    change 0 * h.toFun y = 0; ring
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd' : (g a + ∑ j ∈ S, g j) * h = g a * h + (∑ j ∈ S, g j) * h := by
      apply PolyGrow.ext; ext y
      change ((g a).toFun y + (∑ j ∈ S, g j).toFun y) * h.toFun y =
        (g a).toFun y * h.toFun y + (∑ j ∈ S, g j).toFun y * h.toFun y
      ring
    rw [hadd', ih]

private lemma innerPoly_pow_mem_span {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∀ k : ℕ, (innerPoly v) ^ k ∈
      Submodule.span ℂ (Set.range (fun s : Sym (Fin (n + 1)) k => multisetMono s.1))
  | 0 => by
    rw [pow_zero]
    exact Submodule.subset_span ⟨∅, rfl⟩
  | k + 1 => by
    rw [pow_succ']
    have hih := innerPoly_pow_mem_span v k
    nth_rw 1 [innerPoly]
    rw [poly_sum_mul]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hsmul : ((v j : ℂ) • coordExtPoly j.castSucc) * (innerPoly v) ^ k =
        (v j : ℂ) • (coordExtPoly j.castSucc * (innerPoly v) ^ k) := by
      apply PolyGrow.ext; ext y
      change ((v j : ℂ) * (coordExtPoly j.castSucc).toFun y) * ((innerPoly v) ^ k).toFun y =
        (v j : ℂ) * ((coordExtPoly j.castSucc).toFun y * ((innerPoly v) ^ k).toFun y)
      ring
    rw [hsmul]
    refine Submodule.smul_mem _ _ ?_
    refine Submodule.span_induction (p := fun g _ =>
        coordExtPoly j.castSucc * g ∈
          Submodule.span ℂ (Set.range (fun s : Sym (Fin (n + 1)) (k + 1) => multisetMono s.1)))
      ?_ ?_ ?_ ?_ hih
    · rintro _ ⟨s, rfl⟩
      let s' : Sym (Fin (n + 1)) (k + 1) := ⟨j.castSucc ::ₘ s.1, by simp⟩
      have heq : coordExtPoly j.castSucc * multisetMono s.1 = multisetMono s'.1 := by
        dsimp [multisetMono, s']
        rw [Multiset.map_cons, Multiset.prod_cons]
      rw [heq]
      exact Submodule.subset_span ⟨s', rfl⟩
    · have h0 : coordExtPoly j.castSucc * (0 : PolyGrow n) = 0 := by
        apply PolyGrow.ext; ext y
        change (coordExtPoly j.castSucc).toFun y * 0 = 0; ring
      rw [h0]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      have hadd : coordExtPoly j.castSucc * (a + b) =
          coordExtPoly j.castSucc * a + coordExtPoly j.castSucc * b := by
        apply PolyGrow.ext; ext y
        change (coordExtPoly j.castSucc).toFun y * (a.toFun y + b.toFun y) =
          (coordExtPoly j.castSucc).toFun y * a.toFun y +
          (coordExtPoly j.castSucc).toFun y * b.toFun y
        ring
      rw [hadd]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      have hsm : coordExtPoly j.castSucc * (c • a) = c • (coordExtPoly j.castSucc * a) := by
        apply PolyGrow.ext; ext y
        change (coordExtPoly j.castSucc).toFun y * (c * a.toFun y) =
          c * ((coordExtPoly j.castSucc).toFun y * a.toFun y)
        ring
      rw [hsm]; exact Submodule.smul_mem _ c ha

private noncomputable def taylorPoly {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (d : ℕ) : PolyGrow n :=
  ∑ k ∈ Finset.range (d + 1),
    ((2 * Real.pi * Complex.I) ^ k / (Nat.factorial k : ℂ)) • (innerPoly v) ^ k

private lemma taylorPoly_toFun {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (d : ℕ)
    (y : EuclideanSpace ℝ (Fin n)) :
    (taylorPoly v d).toFun y =
      ∑ k ∈ Finset.range (d + 1),
        (Complex.I * (2 * Real.pi * inner ℝ v y)) ^ k / (Nat.factorial k : ℂ) := by
  have heval_sum : ∀ (S : Finset ℕ) (g : ℕ → PolyGrow n),
      (∑ k ∈ S, g k).toFun y = ∑ k ∈ S, (g k).toFun y := by
    intro S g
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change (g a + ∑ k ∈ S, g k).toFun y = _
      rw [show (g a + ∑ k ∈ S, g k).toFun y = (g a).toFun y + (∑ k ∈ S, g k).toFun y from rfl, ih]
  have heval_pow : ∀ (g : PolyGrow n) (k : ℕ), (g ^ k).toFun y = (g.toFun y) ^ k := by
    intro g k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, pow_succ]
      change (g ^ k * g).toFun y = _
      rw [show (g ^ k * g).toFun y = (g ^ k).toFun y * g.toFun y from rfl, ih]
  rw [taylorPoly, heval_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change ((2 * Real.pi * Complex.I) ^ k / (Nat.factorial k : ℂ)) * ((innerPoly v) ^ k).toFun y = _
  rw [heval_pow, innerPoly_toFun]
  ring

private lemma taylorPoly_mem_polySubspace {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (d : ℕ) :
    taylorPoly v d ∈ polySubspace n d := by
  refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
  have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hmem := innerPoly_pow_mem_span v k
  have hle : Submodule.span ℂ (Set.range (fun s : Sym (Fin (n + 1)) k => multisetMono s.1)) ≤
      polySubspace n d := by
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    exact multisetMono_mem_polySubspace hk' s
  exact hle hmem

private lemma choose_add_le_pow (n d : ℕ) : Nat.choose (n + d) d ≤ (n + 1) ^ d := by
  have h1 : (n + d).descFactorial d = ∏ i ∈ Finset.range d, (n + d - i) :=
    Nat.descFactorial_eq_prod_range (n + d) d
  have h2 : ∏ i ∈ Finset.range d, (n + d - i) ≤
      ∏ i ∈ Finset.range d, ((n + 1) * (d - i)) := by
    refine Finset.prod_le_prod fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hdi : 1 ≤ d - i := by omega
    have hsub : n + d - i = n + (d - i) := by omega
    rw [hsub]
    nlinarith
  have h3 : ∏ i ∈ Finset.range d, ((n + 1) * (d - i)) = (n + 1) ^ d * d.factorial := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  have hle : d.factorial * Nat.choose (n + d) d ≤ d.factorial * (n + 1) ^ d := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, h1]
    exact h2.trans_eq (h3.trans (mul_comm _ _))
  exact Nat.le_of_mul_le_mul_left hle (Nat.factorial_pos d)

private lemma finrank_polySubspace_le (n d : ℕ) :
    Module.finrank ℂ (polySubspace n d) ≤ (n + 1) ^ d := by
  have h1 : Module.finrank ℂ (polySubspace n d) ≤ Fintype.card (Sym (Fin (n + 1)) d) :=
    finrank_range_le_card (fun s : Sym (Fin (n + 1)) d => multisetMono s.1)
  have h2 : Fintype.card (Sym (Fin (n + 1)) d) = Nat.choose (n + d) d := by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin]
    congr 1
    omega
  exact h1.trans (h2 ▸ choose_add_le_pow n d)

private lemma finite_and_nat_card_le_of_forall_finset_card_le {α : Type*} (M : ℕ)
    (hbd : ∀ S : Finset α, S.card ≤ M) : Finite α ∧ Nat.card α ≤ M := by
  classical
  have hfin : Finite α := by
    by_contra hinf
    have : Infinite α := not_finite_iff_infinite.mp hinf
    obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq α (M + 1)
    have := hbd S
    omega
  refine ⟨hfin, ?_⟩
  have : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  have h := hbd Finset.univ
  rwa [Finset.card_univ] at h

private lemma factorial_ge_div_exp_pow (m : ℕ) :
    ((m : ℝ) / Real.exp 1) ^ m ≤ (Nat.factorial m : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ)) (m + 1)
  have hterm : (m : ℝ) ^ m / (Nat.factorial m : ℝ) ≤
      ∑ i ∈ Finset.range (m + 1), (m : ℝ) ^ i / (Nat.factorial i : ℝ) :=
    Finset.single_le_sum (f := fun i => (m : ℝ) ^ i / (Nat.factorial i : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have h1 : (m : ℝ) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (m : ℝ) := hterm.trans hsum
  have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rw [div_le_iff₀ hfac_pos] at h1
  have hexp_m : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by rw [← Real.exp_natCast_mul, mul_one]
  rw [hexp_m] at h1
  rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) m)]
  linarith [h1]

private lemma eq_count_weakly_stable_euclidean {n : ℕ} (hn : 2 ≤ n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L]
    (hfull : latticeSpan L = ⊤) (hws : IsWeaklyStable L)
    {R : ℝ} (hR : 1 ≤ R) :
    let d : ℕ := Nat.ceil (1000 * R ^ 2)
    Finite {x : L // ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ R} ∧
      (Nat.card {x : L // ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ R} : ℝ) ≤ 2 * ((n + 1 : ℝ) ^ d) := by
  classical
  intro d
  let E := EuclideanSpace ℝ (Fin n)
  let L_dual := dualLattice L
  have : DiscreteTopology L_dual := dualLattice_discrete L
  have hdual_span : latticeSpan L_dual = ⊤ := by rw [dualLattice_span, hfull]
  have hdual_ws : IsWeaklyStable (dualLattice L_dual) := by
    rw [dualLattice_dualLattice]
    exact hws
  have hn1 : 1 ≤ n := by omega
  obtain ⟨f, hf_cont, hf_pos, hf_even, hf_conv, hf_summ, hf_sum, hf_int⟩ :=
    exists_logConcave_lift hn1 L_dual hdual_span hdual_ws
  let α : ℝ := 2 * Real.pi / Real.exp 1
  have hα_pos : 0 < α := by positivity
  have hf_conv' : ConvexOn ℝ Set.univ (fun x => -Real.log (f x) - (α / 2) * ‖x‖ ^ 2) := by
    convert hf_conv using 2 with x
    dsimp [α]; ring
  have hf_bd : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x, f x ≤ C * Real.exp (-c * ‖x‖ ^ 2) :=
    ⟨f 0, α / 2, hf_pos 0, by positivity,
      fun x => stronglyLogConcave_gaussian_upper_bound hf_pos hf_even hf_conv' x⟩
  let _instCore : InnerProductSpace.Core ℂ (PolyGrow n) :=
    weightedInner_core f hf_cont hf_pos hf_bd
  let _instNormed : NormedAddCommGroup (PolyGrow n) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let _instIPS : InnerProductSpace ℂ (PolyGrow n) := InnerProductSpace.ofCore _
  let W : Submodule ℂ (PolyGrow n) := polySubspace n d
  have hW_fin : FiniteDimensional ℂ W :=
    Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  let m := Module.finrank ℂ W
  have hm_le : m ≤ (n + 1) ^ d := finrank_polySubspace_le n d
  let eb : OrthonormalBasis (Fin m) ℂ W := stdOrthonormalBasis ℂ W
  let v : Fin m → PolyGrow n := fun i => (eb i : PolyGrow n)
  have hv_ortho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℂ (eb i) (eb j) = if i = j then 1 else 0
    exact orthonormal_iff_ite.mp eb.orthonormal i j
  have hv_mem : ∀ i : Fin m, v i ∈ W := fun i => (eb i).2
  have hχ_ortho : ∀ l₁ l₂ : L,
      inner ℂ (characterPoly (l₁ : E)) (characterPoly (l₂ : E)) =
        if l₁ = l₂ then 1 else 0 :=
    character_weightedInner_eq L hfull f hf_cont hf_pos hf_summ hf_sum hf_int
  have he_over_α : Real.exp 1 / α ≤ 2 := by
    dsimp [α]
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    have he3 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have hpi : 3.14 < Real.pi := Real.pi_gt_d2
    nlinarith [Real.exp_pos 1]
  have happrox_norm : ∀ x : L, ‖(x : E)‖ ≤ R →
      ‖characterPoly (x : E) - taylorPoly (x : E) d‖ ^ 2 ≤ 1 / 2 := by
    intro x hxR
    let p : ℕ := d + 1
    have hp1 : 1 ≤ p := Nat.succ_le_succ (Nat.zero_le d)
    have hnorm_sq : ‖characterPoly (x : E) - taylorPoly (x : E) d‖ ^ 2 =
        ∫ y, ‖(characterPoly (x : E)).toFun y - (taylorPoly (x : E) d).toFun y‖ ^ 2 * f y := by
      have hre : (inner ℂ (characterPoly (x : E) - taylorPoly (x : E) d)
          (characterPoly (x : E) - taylorPoly (x : E) d)).re =
          ‖characterPoly (x : E) - taylorPoly (x : E) d‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [← hre]
      change (weightedInner f (characterPoly (x : E) - taylorPoly (x : E) d)
        (characterPoly (x : E) - taylorPoly (x : E) d)).re = _
      dsimp [weightedInner]
      have heq : (fun y => starRingEnd ℂ ((characterPoly (x : E) - taylorPoly (x : E) d).toFun y) *
          (characterPoly (x : E) - taylorPoly (x : E) d).toFun y * (f y : ℂ)) =
          fun y => ((‖(characterPoly (x : E)).toFun y - (taylorPoly (x : E) d).toFun y‖ ^ 2 *
            f y : ℝ) : ℂ) := by
        ext y
        change starRingEnd ℂ ((characterPoly (x : E)).toFun y - (taylorPoly (x : E) d).toFun y) *
          ((characterPoly (x : E)).toFun y - (taylorPoly (x : E) d).toFun y) * (f y : ℂ) = _
        rw [Complex.conj_mul']
        push_cast
        ring
      rw [heq]
      have hint_ofReal : ∫ y, ((‖(characterPoly (x : E)).toFun y - (taylorPoly (x : E) d).toFun y‖ ^ 2 *
          f y : ℝ) : ℂ) =
          ((∫ y, ‖(characterPoly (x : E)).toFun y - (taylorPoly (x : E) d).toFun y‖ ^ 2 * f y : ℝ) : ℂ) :=
        integral_ofReal
      rw [hint_ofReal, Complex.ofReal_re]
    rw [hnorm_sq]
    have hmom := even_moment_le_of_stronglyLogConcave hα_pos hf_cont hf_pos hf_even hf_conv'
      hf_int p hp1 (x : E)
    have hint_mom : Integrable (fun y => (inner ℝ (x : E) y) ^ (2 * p) * f y) := by
      let g : PolyGrow n := (innerPoly (x : E)) ^ (2 * p)
      have h1 := PolyGrow.integrable_mul_density hf_cont hf_pos hf_bd 1 g
      have hreal : (fun y => starRingEnd ℂ ((1 : PolyGrow n).toFun y) * (g.toFun y) * (f y : ℂ)) =
          fun y => (((inner ℝ (x : E) y) ^ (2 * p) * f y : ℝ) : ℂ) := by
        ext y
        have hpow : (g.toFun y) = ((inner ℝ (x : E) y) ^ (2 * p) : ℂ) := by
          dsimp [g]
          have heval_pow : ∀ (q : PolyGrow n) (k : ℕ), (q ^ k).toFun y = (q.toFun y) ^ k := by
            intro q k
            induction k with
            | zero => rfl
            | succ k ih =>
              rw [pow_succ, pow_succ]
              change (q ^ k * q).toFun y = _
              rw [show (q ^ k * q).toFun y = (q ^ k).toFun y * q.toFun y from rfl, ih]
          rw [heval_pow, innerPoly_toFun]
        change starRingEnd ℂ (1 : ℂ) * g.toFun y * (f y : ℂ) = _
        rw [map_one, one_mul, hpow]
        push_cast; rfl
      rw [hreal] at h1
      exact h1.re.congr (Filter.Eventually.of_forall fun y => RCLike.ofReal_re _)
    have hint_diff : Integrable (fun y =>
        ‖(characterPoly (x : E)).toFun y - (taylorPoly (x : E) d).toFun y‖ ^ 2 * f y) := by
      have h1 := PolyGrow.integrable_mul_density hf_cont hf_pos hf_bd
        (characterPoly (x : E) - taylorPoly (x : E) d)
        (characterPoly (x : E) - taylorPoly (x : E) d)
      have heq : (fun y => starRingEnd ℂ ((characterPoly (x : E) - taylorPoly (x : E) d).toFun y) *
          (characterPoly (x : E) - taylorPoly (x : E) d).toFun y * (f y : ℂ)) =
          fun y => ((‖(characterPoly (x : E)).toFun y - (taylorPoly (x : E) d).toFun y‖ ^ 2 *
            f y : ℝ) : ℂ) := by
        ext y
        change starRingEnd ℂ ((characterPoly (x : E)).toFun y - (taylorPoly (x : E) d).toFun y) *
          ((characterPoly (x : E)).toFun y - (taylorPoly (x : E) d).toFun y) * (f y : ℂ) = _
        rw [Complex.conj_mul']; push_cast; ring
      rw [heq] at h1
      exact h1.re.congr (Filter.Eventually.of_forall fun y => RCLike.ofReal_re _)
    have hpt : ∀ y : E,
        ‖(characterPoly (x : E)).toFun y - (taylorPoly (x : E) d).toFun y‖ ^ 2 * f y ≤
          ((2 * Real.pi) ^ (2 * p) / ((Nat.factorial p : ℝ) ^ 2)) *
            ((inner ℝ (x : E) y) ^ (2 * p) * f y) := by
      intro y
      have htb := cexp_I_mul_taylor_bound d (2 * Real.pi * inner ℝ (x : E) y)
      push_cast at htb
      have heq_char : (characterPoly (x : E)).toFun y =
          Complex.exp (Complex.I * (2 * Real.pi * inner ℝ (x : E) y)) := by
        dsimp [characterPoly]; congr 1; ring
      rw [← heq_char, ← taylorPoly_toFun] at htb
      have hsq : ‖(characterPoly (x : E)).toFun y - (taylorPoly (x : E) d).toFun y‖ ^ 2 ≤
          (|2 * Real.pi * inner ℝ (x : E) y| ^ p / (Nat.factorial p : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htb 2
      have hpow_sq : (|2 * Real.pi * inner ℝ (x : E) y| ^ p / (Nat.factorial p : ℝ)) ^ 2 =
          ((2 * Real.pi) ^ (2 * p) / ((Nat.factorial p : ℝ) ^ 2)) *
            (inner ℝ (x : E) y) ^ (2 * p) := by
        rw [div_pow, ← pow_mul, mul_comm p 2, mul_pow]
        have hpi_nn : 0 ≤ 2 * Real.pi := by positivity
        rw [abs_mul, abs_of_nonneg hpi_nn, mul_pow, pow_mul (|inner ℝ (x : E) y|) 2 p,
          sq_abs, ← pow_mul, mul_pow]
        ring
      rw [hpow_sq] at hsq
      calc ‖(characterPoly (x : E)).toFun y - (taylorPoly (x : E) d).toFun y‖ ^ 2 * f y
          ≤ (((2 * Real.pi) ^ (2 * p) / (Nat.factorial p : ℝ) ^ 2) *
              (inner ℝ (x : E) y) ^ (2 * p)) * f y :=
            mul_le_mul_of_nonneg_right hsq (hf_pos y).le
        _ = ((2 * Real.pi) ^ (2 * p) / (Nat.factorial p : ℝ) ^ 2) *
              ((inner ℝ (x : E) y) ^ (2 * p) * f y) := by ring
    have hint_le := integral_mono hint_diff (hint_mom.const_mul _) hpt
    rw [integral_const_mul] at hint_le
    have hfac_pos : (0 : ℝ) < (Nat.factorial p : ℝ) := by exact_mod_cast Nat.factorial_pos p
    have hmom2 : ∫ y, (inner ℝ (x : E) y) ^ (2 * p) * f y ≤
        2 * 2 ^ p * (Nat.factorial p : ℝ) * R ^ (2 * p) := by
      have hpow_R : ‖(x : E)‖ ^ (2 * p) ≤ R ^ (2 * p) :=
        pow_le_pow_left₀ (norm_nonneg _) hxR _
      have he_pow : (Real.exp 1 / α) ^ p ≤ 2 ^ p := pow_le_pow_left₀ (by positivity) he_over_α p
      calc ∫ y, (inner ℝ (x : E) y) ^ (2 * p) * f y
          ≤ 2 * (Real.exp 1 / α) ^ p * (Nat.factorial p : ℝ) * ‖(x : E)‖ ^ (2 * p) := hmom
        _ ≤ 2 * 2 ^ p * (Nat.factorial p : ℝ) * R ^ (2 * p) := by gcongr
    have hstep1 : ∫ y, ‖(characterPoly (x : E)).toFun y - (taylorPoly (x : E) d).toFun y‖ ^ 2 * f y ≤
        2 * (8 * Real.pi ^ 2 * R ^ 2) ^ p / (Nat.factorial p : ℝ) := by
      refine hint_le.trans ?_
      calc ((2 * Real.pi) ^ (2 * p) / (Nat.factorial p : ℝ) ^ 2) *
            ∫ y, (inner ℝ (x : E) y) ^ (2 * p) * f y
          ≤ ((2 * Real.pi) ^ (2 * p) / (Nat.factorial p : ℝ) ^ 2) *
              (2 * 2 ^ p * (Nat.factorial p : ℝ) * R ^ (2 * p)) := by gcongr
        _ = 2 * (8 * Real.pi ^ 2 * R ^ 2) ^ p / (Nat.factorial p : ℝ) := by
            rw [pow_mul (2 * Real.pi), pow_mul R, mul_pow, mul_pow, mul_pow, mul_pow]
            have h8 : (8 : ℝ) ^ p = (2 ^ 2) ^ p * 2 ^ p := by
              rw [← mul_pow]; norm_num
            rw [h8]
            field_simp [hfac_pos.ne']
    have hstirling : (8 * Real.pi ^ 2 * R ^ 2) ^ p / (Nat.factorial p : ℝ) ≤ (1 / 4 : ℝ) ^ p := by
      have hfac_lb := factorial_ge_div_exp_pow p
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
      have hdiv_pos : 0 < ((p : ℝ) / Real.exp 1) ^ p := by positivity
      have hratio : (8 * Real.pi ^ 2 * R ^ 2) / ((p : ℝ) / Real.exp 1) ≤ 1 / 4 := by
        have hceil : (1000 * R ^ 2 : ℝ) < (p : ℝ) := by
          have h1 : 1000 * R ^ 2 ≤ (d : ℝ) := Nat.le_ceil _
          dsimp [p]
          push_cast
          linarith
        have hpi_ub : Real.pi < 3.15 := Real.pi_lt_d2
        have he_ub : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
        have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_gt_three]
        have hcoeff : 8 * Real.pi ^ 2 * Real.exp 1 < 250 := by nlinarith [sq_nonneg Real.pi]
        have hnum : 8 * Real.pi ^ 2 * Real.exp 1 * R ^ 2 < 250 * R ^ 2 :=
          mul_lt_mul_of_pos_right hcoeff (by positivity)
        rw [div_div_eq_mul_div, div_le_iff₀ hp_pos]
        have hmul_comm : 8 * Real.pi ^ 2 * R ^ 2 * Real.exp 1 =
            8 * Real.pi ^ 2 * Real.exp 1 * R ^ 2 := by ring
        rw [hmul_comm]
        linarith
      calc (8 * Real.pi ^ 2 * R ^ 2) ^ p / (Nat.factorial p : ℝ)
          ≤ (8 * Real.pi ^ 2 * R ^ 2) ^ p / ((p : ℝ) / Real.exp 1) ^ p :=
            div_le_div_of_nonneg_left (by positivity) hdiv_pos hfac_lb
        _ = ((8 * Real.pi ^ 2 * R ^ 2) / ((p : ℝ) / Real.exp 1)) ^ p := by rw [← div_pow]
        _ ≤ (1 / 4 : ℝ) ^ p := pow_le_pow_left₀ (by positivity) hratio p
    have hquarter : (1 / 4 : ℝ) ^ p ≤ 1 / 4 := by
      calc (1 / 4 : ℝ) ^ p ≤ (1 / 4 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hp1
        _ = 1 / 4 := pow_one _
    have hstep2 : 2 * (8 * Real.pi ^ 2 * R ^ 2) ^ p / (Nat.factorial p : ℝ) ≤ 2 * (1 / 4 : ℝ) ^ p := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hstirling (by norm_num)
    linarith [hstep1, hstep2, hquarter]
  have hfinset_bd : ∀ S : Finset {x : L // ‖(x : E)‖ ≤ R}, (S.card : ℝ) ≤ 2 * ((n + 1 : ℝ) ^ d) := by
    intro S
    let proj : PolyGrow n → PolyGrow n := fun g => ∑ i : Fin m, (inner ℂ (v i) g) • v i
    have hproj_ge : ∀ x : {x : L // ‖(x : E)‖ ≤ R}, (1 / 2 : ℝ) ≤ ‖proj (characterPoly (x.1 : E))‖ ^ 2 := by
      intro x
      let χ := characterPoly (x.1 : E)
      let q := taylorPoly (x.1 : E) d
      have hqW : q ∈ W := taylorPoly_mem_polySubspace (x.1 : E) d
      have hortho_proj : ∀ i : Fin m, inner ℂ (v i) (χ - proj χ) = 0 := by
        intro i
        rw [inner_sub_right, inner_sum]
        simp_rw [inner_smul_right, orthonormal_iff_ite.mp hv_ortho]
        simp
      have hortho_q : inner ℂ (proj χ - q) (χ - proj χ) = 0 := by
        have hmem : proj χ - q ∈ W := W.sub_mem (W.sum_mem fun i _ => W.smul_mem _ (hv_mem i)) hqW
        let w : W := ⟨proj χ - q, hmem⟩
        have hw : proj χ - q = ∑ i : Fin m, eb.repr w i • v i := by
          have h := congrArg (fun z : W => (z : PolyGrow n)) (eb.sum_repr w).symm
          simpa [v] using h
        rw [hw, sum_inner]
        simp_rw [inner_smul_left, hortho_proj, mul_zero, Finset.sum_const_zero]
      have hortho_p : inner ℂ (proj χ) (χ - proj χ) = 0 := by
        have hortho_proj' : ∀ i : Fin m,
            inner ℂ (v i) (χ - ∑ j : Fin m, (inner ℂ (v j) χ) • v j) = 0 := hortho_proj
        dsimp [proj]
        rw [sum_inner]
        simp_rw [inner_smul_left, hortho_proj', mul_zero, Finset.sum_const_zero]
      have hpyth1 : ‖χ‖ ^ 2 = ‖proj χ‖ ^ 2 + ‖χ - proj χ‖ ^ 2 := by
        have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (proj χ) (χ - proj χ) hortho_p
        simpa [sq, add_sub_cancel] using h
      have hpyth2 : ‖χ - q‖ ^ 2 = ‖proj χ - q‖ ^ 2 + ‖χ - proj χ‖ ^ 2 := by
        have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (proj χ - q) (χ - proj χ) hortho_q
        simpa [sq, sub_add_sub_cancel] using h
      have hχ_norm : ‖χ‖ ^ 2 = 1 := by
        have h1 : (inner ℂ χ χ).re = ‖χ‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
        rw [← h1, hχ_ortho x.1 x.1, ite_eq_left rfl]
        simp
      have hdiff_le := happrox_norm x.1 x.2
      nlinarith [sq_nonneg ‖proj χ - q‖]
    have hproj_sum_sq : ∀ x : {x : L // ‖(x : E)‖ ≤ R},
        ‖proj (characterPoly (x.1 : E))‖ ^ 2 = ∑ i : Fin m, ‖inner ℂ (v i) (characterPoly (x.1 : E))‖ ^ 2 := by
      intro x
      dsimp [proj]
      have hre : (inner ℂ (∑ i : Fin m, (inner ℂ (v i) (characterPoly (x.1 : E))) • v i)
          (∑ i : Fin m, (inner ℂ (v i) (characterPoly (x.1 : E))) • v i)).re =
          ‖∑ i : Fin m, (inner ℂ (v i) (characterPoly (x.1 : E))) • v i‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [← hre, sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hv_ortho]
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          ∑ j : Fin m, (starRingEnd ℂ) (inner ℂ (v i) (characterPoly (x.1 : E))) *
            (inner ℂ (v j) (characterPoly (x.1 : E)) * if i = j then (1 : ℂ) else 0) =
            ((‖inner ℂ (v i) (characterPoly (x.1 : E))‖ ^ 2 : ℝ) : ℂ) := by
        intro i _
        have hsub : ∀ j ∈ (Finset.univ : Finset (Fin m)),
            (starRingEnd ℂ) (inner ℂ (v i) (characterPoly (x.1 : E))) *
              (inner ℂ (v j) (characterPoly (x.1 : E)) * if i = j then (1 : ℂ) else 0) =
              if j = i then ((‖inner ℂ (v i) (characterPoly (x.1 : E))‖ ^ 2 : ℝ) : ℂ) else 0 := by
          intro j _
          by_cases hij : j = i
          · subst hij; rw [ite_eq_left rfl, mul_one, Complex.conj_mul']; simp
          · have hne : i ≠ j := Ne.symm hij
            simp [hij, hne]
        rw [Finset.sum_congr rfl hsub, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
      rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, Complex.ofReal_re]
    have hbessel : ∀ i : Fin m,
        ∑ x ∈ S, ‖inner ℂ (v i) (characterPoly (x.1 : E))‖ ^ 2 ≤ 1 := by
      intro i
      let u : PolyGrow n := v i
      let z : PolyGrow n := ∑ x ∈ S, (inner ℂ (characterPoly (x.1 : E)) u) • characterPoly (x.1 : E)
      have hzz : ‖z‖ ^ 2 = ∑ x ∈ S, ‖inner ℂ (characterPoly (x.1 : E)) u‖ ^ 2 := by
        have hz_re : (inner ℂ z z).re = ‖z‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
        rw [← hz_re]
        dsimp [z]
        rw [sum_inner]
        simp_rw [inner_sum, inner_smul_left, inner_smul_right, hχ_ortho]
        have hinner_ite : ∀ x ∈ S,
            ∑ y ∈ S, (starRingEnd ℂ) (inner ℂ (characterPoly (x.1 : E)) u) *
              (inner ℂ (characterPoly (y.1 : E)) u *
                if x.1 = y.1 then (1 : ℂ) else 0) =
              ((‖inner ℂ (characterPoly (x.1 : E)) u‖ ^ 2 : ℝ) : ℂ) := by
          intro x hx
          have hsub : ∀ y ∈ S,
              (starRingEnd ℂ) (inner ℂ (characterPoly (x.1 : E)) u) *
                (inner ℂ (characterPoly (y.1 : E)) u * if x.1 = y.1 then (1 : ℂ) else 0) =
                if y = x then ((‖inner ℂ (characterPoly (x.1 : E)) u‖ ^ 2 : ℝ) : ℂ) else 0 := by
            intro y _
            by_cases hxy : y = x
            · subst hxy
              rw [ite_eq_left rfl, mul_one, Complex.conj_mul']; simp
            · have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h.symm)
              simp [hxy, hne]
          rw [Finset.sum_congr rfl hsub, Finset.sum_ite_eq', ite_eq_left hx]
        rw [Finset.sum_congr rfl hinner_ite, ← Complex.ofReal_sum, Complex.ofReal_re]
      have huz : inner ℂ u z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        dsimp [z]
        rw [inner_sum]
        simp_rw [inner_smul_right, ← inner_conj_symm u]
        have hterm : ∀ x ∈ S,
            inner ℂ (characterPoly (x.1 : E)) u *
              (starRingEnd ℂ) (inner ℂ (characterPoly (x.1 : E)) u) =
              ((‖inner ℂ (characterPoly (x.1 : E)) u‖ ^ 2 : ℝ) : ℂ) := by
          intro x _
          rw [mul_comm, Complex.conj_mul']
          norm_cast
        rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, ← hzz]
      have hnonneg : 0 ≤ ‖u - z‖ ^ 2 := sq_nonneg _
      have hexp : ‖u - z‖ ^ 2 = ‖u‖ ^ 2 - 2 * (inner ℂ u z).re + ‖z‖ ^ 2 := by
        have hre : ‖u - z‖ ^ 2 = (inner ℂ (u - z) (u - z)).re := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        have hu : ‖u‖ ^ 2 = (inner ℂ u u).re := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        have hz : ‖z‖ ^ 2 = (inner ℂ z z).re := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        rw [hre, hu, hz, inner_sub_left, inner_sub_right, inner_sub_right]
        simp only [Complex.sub_re]
        have hsym : (inner ℂ z u).re = (inner ℂ u z).re := by
          rw [← inner_conj_symm u z, Complex.conj_re]
        linarith
      rw [huz, Complex.ofReal_re] at hexp
      have hu_norm : ‖u‖ ^ 2 = 1 := by
        have h1 : (inner ℂ u u).re = ‖u‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
        have h2 := orthonormal_iff_ite.mp hv_ortho i i
        rw [ite_eq_left rfl] at h2
        change (inner ℂ u u).re = _ at h1
        rw [h2] at h1
        simp [← h1]
      have hsum_eq : ∑ x ∈ S, ‖inner ℂ (v i) (characterPoly (x.1 : E))‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [hzz]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [norm_inner_symm (v i) (characterPoly (x.1 : E))]
      linarith
    have hsum1 : (1 / 2 : ℝ) * (S.card : ℝ) ≤ ∑ x ∈ S, ‖proj (characterPoly (x.1 : E))‖ ^ 2 := by
      calc (1 / 2 : ℝ) * (S.card : ℝ) = ∑ _x ∈ S, (1 / 2 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ x ∈ S, ‖proj (characterPoly (x.1 : E))‖ ^ 2 :=
            Finset.sum_le_sum fun x _ => hproj_ge x
    have hsum2 : ∑ x ∈ S, ‖proj (characterPoly (x.1 : E))‖ ^ 2 ≤ (m : ℝ) := by
      simp_rw [hproj_sum_sq]
      rw [Finset.sum_comm]
      calc ∑ i : Fin m, ∑ x ∈ S, ‖inner ℂ (v i) (characterPoly (x.1 : E))‖ ^ 2
          ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => hbessel i
        _ = (m : ℝ) := by simp
    have hm_real : (m : ℝ) ≤ (n + 1 : ℝ) ^ d := by exact_mod_cast hm_le
    linarith
  have hnat_bd : ∀ S : Finset {x : L // ‖(x : E)‖ ≤ R}, S.card ≤ 2 * (n + 1) ^ d := by
    intro S
    have h := hfinset_bd S
    have hcast : (S.card : ℝ) ≤ ((2 * (n + 1) ^ d : ℕ) : ℝ) := by
      simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add] using h
    exact_mod_cast hcast
  obtain ⟨hfin, hnat⟩ := finite_and_nat_card_le_of_forall_finset_card_le (2 * (n + 1) ^ d) hnat_bd
  refine ⟨hfin, ?_⟩
  have hcast : (Nat.card {x : L // ‖(x : E)‖ ≤ R} : ℝ) ≤ ((2 * (n + 1) ^ d : ℕ) : ℝ) := by
    exact_mod_cast hnat
  simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add] using hcast

private lemma latticeDet_map_isometryEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (Q : E₁ ≃ₗᵢ[ℝ] E₂) (L : Submodule ℤ E₁) [DiscreteTopology L] :
    DiscreteTopology (L.map (Q.toLinearMap.restrictScalars ℤ)) ∧
      latticeDet (L.map (Q.toLinearMap.restrictScalars ℤ)) = latticeDet L := by
  let L' := L.map (Q.toLinearMap.restrictScalars ℤ)
  have hdisc : DiscreteTopology L' := by
    have hmem : ∀ x : L', Q.symm x.1 ∈ L := fun x => by
      rcases x.2 with ⟨y, hy, hyx⟩
      rw [← hyx]; simpa using hy
    let f : L' → L := fun x => ⟨Q.symm x.1, hmem x⟩
    exact DiscreteTopology.of_continuous_injective (f := f)
      (Continuous.subtype_mk (Q.symm.continuous.comp continuous_subtypeVal) hmem)
      (fun x y hxy => Subtype.ext (Q.symm.injective (congrArg (fun u : L => (u : E₁)) hxy)))
  refine ⟨hdisc, ?_⟩
  obtain ⟨b⟩ := discrete_exists_zBasis L
  let eL : L ≃ₗ[ℤ] L' :=
    { toFun := fun x => ⟨Q x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨Q.symm y.1, by rcases y.2 with ⟨x, hx, hxy⟩; rw [← hxy]; simpa using hx⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp
      map_add' := fun x y => by ext; simp
      map_smul' := fun r x => by
        ext; simp only [RingHom.id_apply, SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ, map_smul] }
  let b' : Module.Basis (Fin (latticeRank L)) ℤ L' := b.map eL
  have hrk : latticeRank L' = latticeRank L := by
    have hsp : latticeSpan L' = Submodule.map Q.toLinearMap (latticeSpan L) := by
      unfold latticeSpan L'
      rw [Submodule.map_coe, LinearMap.coe_restrictScalars, ← Submodule.map_span]
    rw [latticeRank, hsp, LinearEquiv.finrank_map_eq Q.toLinearEquiv (latticeSpan L), latticeRank]
  let b'' : Module.Basis (Fin (latticeRank L')) ℤ L' := b'.reindex (Fin.castOrderIso hrk.symm).toEquiv
  rw [latticeDet_eq_of_basis b'', latticeDet_eq_of_basis b]
  congr 1
  have hsub : Matrix.gram ℝ (fun i => ((b'' i : L') : E₂)) =
      (Matrix.gram ℝ (fun i => (b i : E₁))).submatrix
        (Fin.castOrderIso hrk.symm).toEquiv.symm (Fin.castOrderIso hrk.symm).toEquiv.symm := by
    ext i j
    simp [b'', b', eL, Matrix.gram_apply, Q.inner_map_map]
  rw [hsub, Matrix.det_submatrix_equiv_self]

private lemma latticeDet_comap_subtype_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Submodule ℝ E) (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    (hΓ : Γ ≤ U.restrictScalars ℤ) :
    DiscreteTopology (Γ.comap (U.subtype.restrictScalars ℤ)) ∧
      latticeDet (Γ.comap (U.subtype.restrictScalars ℤ)) = latticeDet Γ := by
  let Γ' := Γ.comap (U.subtype.restrictScalars ℤ)
  have hdisc : DiscreteTopology Γ' := by
    refine DiscreteTopology.preimage_of_continuous_injective (Γ : Set E) ?_ (Submodule.subtype_injective _)
    exact LinearMap.continuous_of_finiteDimensional U.subtype
  refine ⟨hdisc, ?_⟩
  let e : Γ' ≃ₗ[ℤ] Γ :=
    { toFun := fun x => ⟨(x.1 : E), x.2⟩
      invFun := fun y => ⟨⟨y.1, hΓ y.2⟩, y.2⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun y => by ext; rfl
      map_add' := fun x y => by ext; rfl
      map_smul' := fun r x => by ext; rfl }
  obtain ⟨b⟩ := discrete_exists_zBasis Γ
  let b' : Module.Basis (Fin (latticeRank Γ)) ℤ Γ' := b.map e.symm
  have hrk : latticeRank Γ' = latticeRank Γ := by
    have hsp : Submodule.map U.subtype (latticeSpan Γ') = latticeSpan Γ := by
      unfold latticeSpan Γ'
      rw [Submodule.map_span]
      congr 1
      ext x
      simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_comap,
        LinearMap.coe_restrictScalars, Submodule.coe_subtype, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨hΓ hx, hx⟩⟩
    rw [latticeRank, ← Submodule.finrank_map_subtype_eq U (latticeSpan Γ'), hsp, latticeRank]
  let b'' : Module.Basis (Fin (latticeRank Γ')) ℤ Γ' := b'.reindex (Fin.castOrderIso hrk.symm).toEquiv
  rw [latticeDet_eq_of_basis b'', latticeDet_eq_of_basis b]
  congr 1
  have hsub : Matrix.gram ℝ (fun i => ((b'' i : Γ') : U)) =
      (Matrix.gram ℝ (fun i => (b i : E))).submatrix
        (Fin.castOrderIso hrk.symm).toEquiv.symm (Fin.castOrderIso hrk.symm).toEquiv.symm := by
    ext i j
    simp [b'', b', e, Matrix.gram_apply]
  rw [hsub, Matrix.det_submatrix_equiv_self]

/-- **LRR Lemma 4.3 (`eq:count`, general `N ≥ 0, R ≥ 0`)**:
For every weakly stable discrete lattice `L` of rank `N ≥ 0` in a finite-dimensional real
inner product space `E` and every `R ≥ 0`,
`Nat.card {x : L // ‖(x : E)‖ ≤ R} ≤ Real.exp (C * (1 + R ^ 2) * Real.log (2 * N))`. -/
theorem eq_count_weakly_stable.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L],
      IsWeaklyStable L → ∀ R : ℝ, 0 ≤ R →
      (Nat.card {x : L // ‖(x : E)‖ ≤ R} : ℝ) ≤
        Real.exp (C * (1 + R ^ 2) * Real.log (2 * (latticeRank L : ℝ))) := by
  refine ⟨1002, by norm_num, ?_⟩
  intro E _ _ _ L _ hws R hR
  by_cases h0 : latticeRank L = 0
  · rw [count_short_vectors_rank_zero L h0 R hR, h0]
    simp
  by_cases hR1 : R < 1
  · rw [count_short_vectors_lt_one L hws hR hR1]
    have hlog_nn : 0 ≤ Real.log (2 * (latticeRank L : ℝ)) := by
      apply Real.log_nonneg
      have hN1 : (1 : ℝ) ≤ (latticeRank L : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero h0
      linarith
    have hexp_ge : 1 ≤ Real.exp (1002 * (1 + R ^ 2) * Real.log (2 * (latticeRank L : ℝ))) := by
      rw [Real.one_le_exp_iff]
      exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hlog_nn
    simpa using hexp_ge
  push Not at hR1
  by_cases h1 : latticeRank L = 1
  · have hbd := count_short_vectors_rank_one L h1 hws R hR
    rw [h1]
    have hlog2 : (0.5 : ℝ) < Real.log 2 := by
      have hexp1 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
      have h1_lt : (1 : ℝ) < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp1
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
        ring
      linarith
    have hexp_ge : 1 + 2 * R ≤ Real.exp (1002 * (1 + R ^ 2) * Real.log (2 * ((1 : ℕ) : ℝ))) := by
      have hexp1 : 1002 * (1 + R ^ 2) * Real.log 2 + 1 ≤
          Real.exp (1002 * (1 + R ^ 2) * Real.log 2) :=
        Real.add_one_le_exp _
      have h2R : 2 * R ≤ 1 + R ^ 2 := by nlinarith [sq_nonneg (R - 1)]
      have h500 : 1 + 2 * R ≤ 1002 * (1 + R ^ 2) * Real.log 2 + 1 := by nlinarith
      simpa using h500.trans hexp1
    exact hbd.trans hexp_ge
  have hN2 : 2 ≤ latticeRank L := by omega
  let N : ℕ := latticeRank L
  let S := latticeSpan L
  let e : S ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) := (stdOrthonormalBasis ℝ S).repr
  let L_S : Submodule ℤ S := L.comap (S.subtype.restrictScalars ℤ)
  have hLS_disc : DiscreteTopology L_S :=
    (latticeDet_comap_subtype_eq S L (fun x hx => Submodule.subset_span hx)).1
  let L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin N)) := L_S.map (e.toLinearMap.restrictScalars ℤ)
  have hL₀_disc : DiscreteTopology L₀ := (latticeDet_map_isometryEquiv e L_S).1
  have hL₀_full : latticeSpan L₀ = ⊤ := by
    unfold latticeSpan L₀
    rw [Submodule.map_coe, LinearMap.coe_restrictScalars, ← Submodule.map_span]
    have hLS_span : Submodule.span ℝ (L_S : Set S) = ⊤ := by
      apply eq_top_iff.mpr
      intro x _
      have himg : Submodule.map S.subtype (Submodule.span ℝ (L_S : Set S)) = latticeSpan L := by
        rw [Submodule.map_span]
        congr 1
        ext w
        simp only [Set.mem_image, SetLike.mem_coe, L_S, Submodule.mem_comap,
          LinearMap.coe_restrictScalars, Submodule.coe_subtype, Subtype.exists, exists_and_right,
          exists_eq_right]
        exact ⟨fun ⟨_, hw⟩ => hw, fun hw => ⟨Submodule.subset_span hw, hw⟩⟩
      have hx_in : (x : E) ∈ Submodule.map S.subtype (Submodule.span ℝ (L_S : Set S)) := by
        rw [himg]; exact x.2
      rcases hx_in with ⟨y, hy, hyx⟩
      have hy_eq : y = x := Subtype.ext hyx
      rwa [← hy_eq]
    rw [hLS_span, Submodule.map_top, LinearMap.range_eq_top]
    exact e.surjective
  have hL₀_ws : IsWeaklyStable L₀ := by
    intro Γ₀ hΓ₀ hΓ₀_ne
    let Γ_S : Submodule ℤ S := Γ₀.comap (e.toLinearMap.restrictScalars ℤ)
    let Γ : Submodule ℤ E := Γ_S.map (S.subtype.restrictScalars ℤ)
    have hΓ₀_map : Γ₀ = Γ_S.map (e.toLinearMap.restrictScalars ℤ) := by
      ext y
      simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, Γ_S, Submodule.mem_comap]
      exact ⟨fun hy => ⟨e.symm y, by change e (e.symm y) ∈ Γ₀; simpa using hy,
          by change e (e.symm y) = y; simp⟩,
        fun ⟨x, hx, hxy⟩ => by change e x ∈ Γ₀ at hx; rwa [← hxy]⟩
    have hΓ_le : Γ ≤ L := by
      rintro _ ⟨x, hx, rfl⟩
      have hex : e x ∈ Γ₀ := hx
      have heL : e x ∈ L₀ := hΓ₀ hex
      rcases heL with ⟨y, hy, hyx⟩
      have hyx' : y = x := e.injective hyx
      rw [← hyx']
      exact hy
    have hΓ_ne : Γ ≠ ⊥ := by
      intro hbot
      apply hΓ₀_ne
      rw [hΓ₀_map, eq_bot_iff]
      rintro y ⟨x, hx, rfl⟩
      have hx_in : (x : E) ∈ Γ := ⟨x, hx, rfl⟩
      rw [hbot, Submodule.mem_bot] at hx_in
      have hx0 : x = 0 := Subtype.ext hx_in
      simp [hx0]
    have : DiscreteTopology Γ := discreteTopology_of_le hΓ_le
    have hΓ_comap : Γ.comap (S.subtype.restrictScalars ℤ) = Γ_S := by
      ext x
      simp only [Submodule.mem_comap, LinearMap.coe_restrictScalars, Submodule.coe_subtype, Γ]
      exact ⟨fun ⟨y, hy, hyx⟩ => (Subtype.ext hyx) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    have hΓ_S_disc : DiscreteTopology Γ_S := by
      rw [← hΓ_comap]
      exact (latticeDet_comap_subtype_eq S Γ (fun _ ⟨x, _, h⟩ => h ▸ x.2)).1
    have hdet_S : latticeDet Γ_S = latticeDet Γ := by
      rw [← hΓ_comap]
      exact (latticeDet_comap_subtype_eq S Γ (fun _ ⟨x, _, h⟩ => h ▸ x.2)).2
    have hdet_eq : latticeDet Γ₀ = latticeDet Γ := by
      rw [hΓ₀_map, (latticeDet_map_isometryEquiv e Γ_S).2, hdet_S]
    rw [hdet_eq]
    exact hws Γ hΓ_le hΓ_ne
  let φ : {x : L // ‖(x : E)‖ ≤ R} → {y : L₀ // ‖(y : EuclideanSpace ℝ (Fin N))‖ ≤ R} :=
    fun x => ⟨⟨e ⟨x.1.1, Submodule.subset_span x.1.2⟩,
      ⟨⟨x.1.1, Submodule.subset_span x.1.2⟩, x.1.2, rfl⟩⟩, by
      change ‖e ⟨x.1.1, Submodule.subset_span x.1.2⟩‖ ≤ R
      rw [e.norm_map]
      exact x.2⟩
  have hφ_inj : Function.Injective φ := fun x y hxy => by
    apply Subtype.ext
    apply Subtype.ext
    have h := congrArg (fun z : {y : L₀ // ‖(y : EuclideanSpace ℝ (Fin N))‖ ≤ R} =>
      (z.1 : EuclideanSpace ℝ (Fin N))) hxy
    dsimp [φ] at h
    exact congrArg (fun z : S => (z : E)) (e.injective h)
  obtain ⟨hfin_euc, heuc⟩ := eq_count_weakly_stable_euclidean hN2 L₀ hL₀_full hL₀_ws hR1
  have hcard_le : Nat.card {x : L // ‖(x : E)‖ ≤ R} ≤
      Nat.card {y : L₀ // ‖(y : EuclideanSpace ℝ (Fin N))‖ ≤ R} :=
    Nat.card_le_card_of_injective φ hφ_inj
  let d : ℕ := Nat.ceil (1000 * R ^ 2)
  have hbd1 : (Nat.card {x : L // ‖(x : E)‖ ≤ R} : ℝ) ≤ 2 * ((N + 1 : ℝ) ^ d) :=
    (Nat.cast_le.mpr hcard_le).trans heuc
  have hN1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    linarith
  have h2N_pos : 0 < 2 * (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have h2_le_2N : (2 : ℝ) ≤ 2 * (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    linarith
  have hbd2 : 2 * ((N + 1 : ℝ) ^ d) ≤ (2 * (N : ℝ)) ^ (d + 1) := by
    calc 2 * ((N + 1 : ℝ) ^ d)
        ≤ (2 * (N : ℝ)) * ((2 * (N : ℝ)) ^ d) := by
          gcongr
      _ = (2 * (N : ℝ)) ^ (d + 1) := by rw [pow_succ']
  have hd_ub : (d : ℝ) + 1 ≤ 1002 * (1 + R ^ 2) := by
    have hc : (d : ℝ) < 1000 * R ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hlog_pos : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
  have hbd3 : (2 * (N : ℝ)) ^ (d + 1) ≤ Real.exp (1002 * (1 + R ^ 2) * Real.log (2 * (N : ℝ))) := by
    conv_lhs => rw [← Real.exp_log h2N_pos, ← Real.exp_natCast_mul]
    rw [Real.exp_le_exp]
    push_cast
    exact mul_le_mul_of_nonneg_right hd_ub hlog_pos
  exact hbd1.trans (hbd2.trans hbd3)

end CountWeaklyStable

end RystsovSubexponentialMortality
