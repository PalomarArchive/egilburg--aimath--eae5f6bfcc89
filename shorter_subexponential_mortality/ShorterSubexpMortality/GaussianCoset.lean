module

public import RystsovSubexponentialMortality.LatticeCuts
public import RystsovSubexponentialMortality.GaussianPoisson
public import RystsovSubexponentialMortality.PrekopaSubgaussianAndCount
public import RystsovSubexponentialMortality.JohnEllipsoid
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-!
# Lattice Cuts, Weakly Stable Gaussian Mass, and Coset Representatives (§3)

Formalizes Section 3 of *Shorter subexponential zero words for finite rational matrix monoids*:

1. **Lemma 8 (`lem:cuts`)**:
   - Monotonicity `g < h → cutSubspace L g ≤ cutSubspace L h` and right-continuity of `cutSubspace`.
   - Boundary behavior: `cutSubspace L g = ⊥` for small `g > 0`, and `cutSubspace L g = latticeSpan L`
     for large `g`.
   - Existence of the left-limit cut `cutSubspaceLeft L g` (`U_{g-}`), which is itself a minimizer
     at scale `g`, with `g⁻¹ • π_{U_{g-}^⊥} L` weakly stable and `g • (L ∩ U_g)^*` weakly stable.
   - Existence of the first scale `g > 0` where any monotone predicate `P` turns on (`P (U_g)` and
     `¬ P (U_{g-})`).
2. **Weakly stable Gaussian mass bound (`ρ_s(Γ) ≤ 3/2`)**:
   Derived from `PrekopaSubgaussianAndCount.eq_count_weakly_stable` at
   `s ≤ c / √(log(2 + N))` (with `γ = 1`).
3. **Lemma 9 (`lem:coset`)**:
   For a full lattice `Γ` with `ρ_{1/s}(Γ^*) ≤ 3/2`, every coset `v + Γ` contains a representative
   `v + y` (`y ∈ Γ`) with `‖B (v + y)‖² ≤ 14 * s² * rectFrobeniusNormSq B`, proved directly from
   `GaussianPoisson.poisson_gaussian_lattice` without measure theory. Also provides the subspace
   wrapper `exists_coset_rep_on_subspace` for `Γ` spanning a subspace `U ≤ E`.
-/

set_option autoImplicit false

namespace ShorterSubexpMortality

open scoped BigOperators
open RystsovSubexponentialMortality

/-! ## Section 1: Lemma 8 (`lem:cuts`) — Nested Flag, Left-Limit Cut, and First Scale -/

section NestedCuts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Monotonicity of canonical cuts: `0 < g ≤ h → cutSubspace L g ≤ cutSubspace L h`. -/
theorem cutSubspace_mono (L : Submodule ℤ E) [DiscreteTopology L]
    {g h : ℝ} (hg : 0 < g) (hgh : g ≤ h) :
    cutSubspace L g ≤ cutSubspace L h := by
  rcases eq_or_lt_of_le hgh with rfl | hlt
  · exact le_rfl
  have hh : 0 < h := hg.trans hlt
  let U := cutSubspace L g
  let V := cutSubspace L h
  obtain ⟨hU_rat, hU_opt, _⟩ := lemma_cut_minimizer L hg
  obtain ⟨hV_rat, hV_opt, _⟩ := lemma_cut_minimizer L hh
  have hS_rat : IsRationalSubspace L (U ⊔ V) := hU_rat.sup hV_rat
  have hI_rat : IsRationalSubspace L (U ⊓ V) := hU_rat.inf hV_rat
  have hopt_g : cutObjective L g U ≤ cutObjective L g (U ⊓ V) := (hU_opt (U ⊓ V) hI_rat).1
  have hopt_h : cutObjective L h V ≤ cutObjective L h (U ⊔ V) := (hV_opt (U ⊔ V) hS_rat).1
  have hsub := latticeDet_sup_mul_inf_le hU_rat hV_rat
  have hdim_id : (Module.finrank ℝ ↥(U ⊔ V) : ℝ) + (Module.finrank ℝ ↥(U ⊓ V) : ℝ) =
      (Module.finrank ℝ U : ℝ) + (Module.finrank ℝ V : ℝ) := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U V
  let δ : ℝ := (Module.finrank ℝ U : ℝ) - (Module.finrank ℝ ↥(U ⊓ V) : ℝ)
  have hdim_S : (Module.finrank ℝ ↥(U ⊔ V) : ℝ) = (Module.finrank ℝ V : ℝ) + δ := by linarith
  have hprod_le : cutObjective L g U * cutObjective L h V ≤
      cutObjective L g (U ⊓ V) * cutObjective L h (U ⊔ V) :=
    mul_le_mul hopt_g hopt_h (cutObjective_pos hh V).le (cutObjective_pos hg (U ⊓ V)).le
  have hrhs_le : cutObjective L g (U ⊓ V) * cutObjective L h (U ⊔ V) ≤
      cutObjective L g U * cutObjective L h V * (g / h) ^ δ := by
    unfold cutObjective
    have hrpow : g ^ (-(Module.finrank ℝ ↥(U ⊓ V) : ℝ)) * h ^ (-(Module.finrank ℝ ↥(U ⊔ V) : ℝ)) =
        (g ^ (-(Module.finrank ℝ U : ℝ)) * h ^ (-(Module.finrank ℝ V : ℝ))) * (g / h) ^ δ := by
      rw [Real.div_rpow hg.le hh.le, div_eq_mul_inv, ← Real.rpow_neg hh.le]
      calc g ^ (-(Module.finrank ℝ ↥(U ⊓ V) : ℝ)) * h ^ (-(Module.finrank ℝ ↥(U ⊔ V) : ℝ))
        _ = (g ^ (-(Module.finrank ℝ U : ℝ)) * g ^ δ) * (h ^ (-(Module.finrank ℝ V : ℝ)) * h ^ (-δ)) := by
            rw [← Real.rpow_add hg, ← Real.rpow_add hh]
            congr 2 <;> linarith
        _ = (g ^ (-(Module.finrank ℝ U : ℝ)) * h ^ (-(Module.finrank ℝ V : ℝ))) * (g ^ δ * h ^ (-δ)) := by
            ring
    calc (latticeDet (L ⊓ (U ⊓ V).restrictScalars ℤ) * g ^ (-(Module.finrank ℝ ↥(U ⊓ V) : ℝ))) *
          (latticeDet (L ⊓ (U ⊔ V).restrictScalars ℤ) * h ^ (-(Module.finrank ℝ ↥(U ⊔ V) : ℝ)))
      _ = (latticeDet (L ⊓ (U ⊔ V).restrictScalars ℤ) * latticeDet (L ⊓ (U ⊓ V).restrictScalars ℤ)) *
          (g ^ (-(Module.finrank ℝ ↥(U ⊓ V) : ℝ)) * h ^ (-(Module.finrank ℝ ↥(U ⊔ V) : ℝ))) := by ring
      _ ≤ (latticeDet (L ⊓ U.restrictScalars ℤ) * latticeDet (L ⊓ V.restrictScalars ℤ)) *
          (g ^ (-(Module.finrank ℝ ↥(U ⊓ V) : ℝ)) * h ^ (-(Module.finrank ℝ ↥(U ⊔ V) : ℝ))) := by
          exact mul_le_mul_of_nonneg_right hsub
            (mul_nonneg (Real.rpow_nonneg hg.le _) (Real.rpow_nonneg hh.le _))
      _ = (latticeDet (L ⊓ U.restrictScalars ℤ) * g ^ (-(Module.finrank ℝ U : ℝ))) *
          (latticeDet (L ⊓ V.restrictScalars ℤ) * h ^ (-(Module.finrank ℝ V : ℝ))) * (g / h) ^ δ := by
          rw [hrpow]; ring
  have hpos : 0 < cutObjective L g U * cutObjective L h V :=
    mul_pos (cutObjective_pos hg U) (cutObjective_pos hh V)
  have hgh_ge : 1 ≤ (g / h) ^ δ := by
    have h1 : cutObjective L g U * cutObjective L h V * 1 ≤
        cutObjective L g U * cutObjective L h V * (g / h) ^ δ := by
      simpa using hprod_le.trans hrhs_le
    exact le_of_mul_le_mul_left h1 hpos
  have hδ_nn : 0 ≤ δ := by
    have hle : Module.finrank ℝ ↥(U ⊓ V) ≤ Module.finrank ℝ U := Submodule.finrank_mono inf_le_left
    have hleR : (Module.finrank ℝ ↥(U ⊓ V) : ℝ) ≤ (Module.finrank ℝ U : ℝ) := by exact_mod_cast hle
    linarith
  have hδ_zero : δ = 0 := by
    by_contra hne
    have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nn (Ne.symm hne)
    have hgh_lt1 : g / h < 1 := (div_lt_one hh).mpr hlt
    have hlt1 : (g / h) ^ δ < 1 := Real.rpow_lt_one (div_nonneg hg.le hh.le) hgh_lt1 hδ_pos
    linarith
  have hfin_eq : Module.finrank ℝ ↥(U ⊓ V) = Module.finrank ℝ U := by
    have : (Module.finrank ℝ ↥(U ⊓ V) : ℝ) = (Module.finrank ℝ U : ℝ) := by linarith
    exact_mod_cast this
  have hinf_eq : U ⊓ V = U := Submodule.eq_of_le_of_finrank_le inf_le_left hfin_eq.ge
  exact inf_eq_left.mp hinf_eq

/-- Every nonzero vector in a discrete weakly stable lattice has norm at least `1`. -/
lemma norm_ge_one_of_weaklyStable {L : Submodule ℤ E} [DiscreteTopology L]
    (hws : IsWeaklyStable L) {x : E} (hxL : x ∈ L) (hx0 : x ≠ 0) :
    1 ≤ ‖x‖ := by
  classical
  by_contra hlt
  push Not at hlt
  have hcard := count_short_vectors_lt_one L hws (norm_nonneg x) hlt
  have h0 : (⟨⟨0, L.zero_mem⟩, by simp [norm_nonneg]⟩ : {y : L // ‖(y : E)‖ ≤ ‖x‖}) ≠
      ⟨⟨x, hxL⟩, le_rfl⟩ := by
    intro heq
    exact hx0 (congrArg (fun z => (z.1 : E)) heq).symm
  have h2 : 2 ≤ Nat.card {y : L // ‖(y : E)‖ ≤ ‖x‖} := by
    have : Finite {y : L // ‖(y : E)‖ ≤ ‖x‖} := by
      by_contra hinf
      have : Infinite {y : L // ‖(y : E)‖ ≤ ‖x‖} := not_finite_iff_infinite.mp hinf
      rw [Nat.card_eq_zero_of_infinite] at hcard
      omega
    have := Fintype.ofFinite {y : L // ‖(y : E)‖ ≤ ‖x‖}
    rw [Nat.card_eq_fintype_card]
    let a : {y : L // ‖(y : E)‖ ≤ ‖x‖} := ⟨⟨0, L.zero_mem⟩, by simp [norm_nonneg]⟩
    let b : {y : L // ‖(y : E)‖ ≤ ‖x‖} := ⟨⟨x, hxL⟩, le_rfl⟩
    have hpair : ({a, b} : Finset {y : L // ‖(y : E)‖ ≤ ‖x‖}).card = 2 := Finset.card_pair h0
    rw [← hpair]
    exact Finset.card_le_univ _
  omega

/-- For sufficiently small `g > 0`, `cutSubspace L g = ⊥`. -/
theorem exists_cutSubspace_eq_bot (L : Submodule ℤ E) [DiscreteTopology L] :
    ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ → cutSubspace L g = ⊥ := by
  have : DiscreteTopology (dualLattice L) := dualLattice_discrete L
  obtain ⟨b⟩ := discrete_exists_zBasis (dualLattice L)
  let M : ℝ := 1 + ∑ i : Fin (latticeRank (dualLattice L)), ‖((b i : dualLattice L) : E)‖
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑ i : Fin (latticeRank (dualLattice L)), ‖((b i : dualLattice L) : E)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  refine ⟨M⁻¹, inv_pos.mpr hM_pos, fun g hg hlt => ?_⟩
  by_contra hne
  let U := cutSubspace L g
  have hU_ne : U ≠ ⊥ := hne
  obtain ⟨hU_rat, _, _⟩ := lemma_cut_minimizer L hg
  have hU_le : U ≤ latticeSpan (dualLattice L) := by
    rw [dualLattice_span L]
    exact hU_rat.le_latticeSpan
  have hex : ∃ i : Fin (latticeRank (dualLattice L)), U.starProjection ((b i : dualLattice L) : E) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hspan_orth : ∀ y ∈ latticeSpan (dualLattice L), U.starProjection y = 0 := by
      intro y hy
      have hsub : ((dualLattice L : Submodule ℤ E) : Set E) ⊆
          Submodule.span ℝ (Set.range fun i => ((b i : dualLattice L) : E)) := by
        intro z hz
        have hrepr := b.sum_repr ⟨z, hz⟩
        have hcoe : z = ∑ i, (b.repr ⟨z, hz⟩ i : ℝ) • ((b i : dualLattice L) : E) := by
          have h1 := congrArg (fun w : dualLattice L => (w : E)) hrepr.symm
          rw [Submodule.coe_sum] at h1
          exact h1.trans (Finset.sum_congr rfl fun i _ => by
            change ((b.repr ⟨z, hz⟩ i • b i : dualLattice L) : E) = _
            rw [Submodule.coe_smul_of_tower, Int.cast_smul_eq_zsmul])
        rw [hcoe]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hy' : y ∈ Submodule.span ℝ (Set.range fun i => ((b i : dualLattice L) : E)) :=
        Submodule.span_le.mpr hsub hy
      refine Submodule.span_induction (p := fun z _ => U.starProjection z = 0)
        (fun _ hz => by rcases hz with ⟨i, rfl⟩; exact hall i) (map_zero _)
        (fun x₁ x₂ _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])
        (fun c x _ hx => by rw [map_smul, hx, smul_zero]) hy'
    obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
    have hproj := hspan_orth u (hU_le huU)
    rw [Submodule.starProjection_eq_self_iff.mpr huU] at hproj
    exact hu0 hproj
  rcases hex with ⟨i, hi⟩
  let y : E := ((b i : dualLattice L) : E)
  let p : E := U.starProjection y
  have hp_mem : p ∈ dualLattice (L ⊓ U.restrictScalars ℤ) := by
    refine ⟨?_, fun x hx => ?_⟩
    · unfold latticeSpan
      rw [hU_rat]
      exact Submodule.starProjection_apply_mem U y
    · have hinner : inner ℝ x p = inner ℝ x y := by
        have hxU : x ∈ U := hx.2
        have hdecomp : y = p + Uᗮ.starProjection y :=
          (U.starProjection_add_starProjection_orthogonal y).symm
        conv_rhs => rw [hdecomp]
        rw [inner_add_right]
        have horth : inner ℝ x (Uᗮ.starProjection y) = 0 :=
          (Submodule.mem_orthogonal U _).mp (Submodule.starProjection_apply_mem Uᗮ y) x hxU
        rw [horth, add_zero]
      rw [hinner]
      exact (b i).2.2 x hx.1
  let LV := L ⊓ U.restrictScalars ℤ
  have : DiscreteTopology LV := discreteTopology_of_le inf_le_left
  have : DiscreteTopology (dualLattice LV) := dualLattice_discrete LV
  have : DiscreteTopology (scaleLattice g (dualLattice LV)) := scaleLattice_discrete hg.ne' _
  have hws := lemma_cut_dual_stable L hg
  have hgp_mem : g • p ∈ scaleLattice g (dualLattice LV) := ⟨p, hp_mem, rfl⟩
  have hgp_ne : g • p ≠ 0 := smul_ne_zero hg.ne' hi
  have hnorm1 : 1 ≤ ‖g • p‖ := norm_ge_one_of_weaklyStable hws hgp_mem hgp_ne
  rw [norm_smul, Real.norm_of_nonneg hg.le] at hnorm1
  have hp_le_y : ‖p‖ ≤ ‖y‖ := Submodule.norm_starProjection_apply_le U y
  have hy_lt_M : ‖y‖ < M := by
    have hle : ‖y‖ ≤ ∑ j : Fin (latticeRank (dualLattice L)), ‖((b j : dualLattice L) : E)‖ :=
      Finset.single_le_sum (f := fun j : Fin (latticeRank (dualLattice L)) => ‖((b j : dualLattice L) : E)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    linarith
  have hgM : g * M < 1 := by
    have := mul_lt_mul_of_pos_right hlt hM_pos
    rwa [inv_mul_cancel₀ hM_pos.ne'] at this
  have hprod : g * ‖p‖ < 1 := by
    calc g * ‖p‖ ≤ g * ‖y‖ := mul_le_mul_of_nonneg_left hp_le_y hg.le
      _ < g * M := mul_lt_mul_of_pos_left hy_lt_M hg
      _ < 1 := hgM
  linarith

/-- For sufficiently large `g > 0`, `cutSubspace L g = latticeSpan L`. -/
theorem exists_cutSubspace_eq_latticeSpan (L : Submodule ℤ E) [DiscreteTopology L] :
    ∃ g₁ : ℝ, 0 < g₁ ∧ ∀ g : ℝ, g₁ < g → cutSubspace L g = latticeSpan L := by
  obtain ⟨b⟩ := discrete_exists_zBasis L
  let M : ℝ := 1 + ∑ i : Fin (latticeRank L), ‖((b i : L) : E)‖
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑ i : Fin (latticeRank L), ‖((b i : L) : E)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  refine ⟨M, hM_pos, fun g hgt => ?_⟩
  have hg : 0 < g := hM_pos.trans hgt
  let U := cutSubspace L g
  obtain ⟨hU_rat, _, _⟩ := lemma_cut_minimizer L hg
  apply le_antisymm hU_rat.le_latticeSpan
  by_contra hnot
  have hex : ∃ i : Fin (latticeRank L), Uᗮ.starProjection ((b i : L) : E) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : (L : Set E) ⊆ (U : Set E) := by
      intro z hz
      have hrepr := b.sum_repr ⟨z, hz⟩
      have hcoe : z = ∑ i, (b.repr ⟨z, hz⟩ i : ℝ) • ((b i : L) : E) := by
        have h1 := congrArg (fun w : L => (w : E)) hrepr.symm
        rw [Submodule.coe_sum] at h1
        exact h1.trans (Finset.sum_congr rfl fun i _ => by
          change ((b.repr ⟨z, hz⟩ i • b i : L) : E) = _
          rw [Submodule.coe_smul_of_tower, Int.cast_smul_eq_zsmul])
      rw [hcoe]
      refine Submodule.sum_mem U fun i _ => Submodule.smul_mem U _ ?_
      have h0 : Uᗮ.starProjection ((b i : L) : E) = 0 := hall i
      have hdecomp := U.starProjection_add_starProjection_orthogonal ((b i : L) : E)
      rw [h0, add_zero] at hdecomp
      rw [← hdecomp]
      exact Submodule.starProjection_apply_mem U _
    exact hnot (Submodule.span_le.mpr hsub)
  rcases hex with ⟨i, hi⟩
  let y : E := ((b i : L) : E)
  let p : E := Uᗮ.starProjection y
  have : DiscreteTopology (projLattice L U) := projLattice_discrete_of_rational hU_rat
  have : DiscreteTopology (scaleLattice g⁻¹ (projLattice L U)) :=
    scaleLattice_discrete (inv_ne_zero hg.ne') _
  have hws := lemma_cut_proj_stable L hg
  have hp_mem : g⁻¹ • p ∈ scaleLattice g⁻¹ (projLattice L U) :=
    ⟨p, ⟨y, (b i).2, rfl⟩, rfl⟩
  have hp_ne : g⁻¹ • p ≠ 0 := smul_ne_zero (inv_ne_zero hg.ne') hi
  have hnorm1 : 1 ≤ ‖g⁻¹ • p‖ := norm_ge_one_of_weaklyStable hws hp_mem hp_ne
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hg).le] at hnorm1
  have hp_le_y : ‖p‖ ≤ ‖y‖ := Submodule.norm_starProjection_apply_le Uᗮ y
  have hy_lt_M : ‖y‖ < M := by
    have hle : ‖y‖ ≤ ∑ j : Fin (latticeRank L), ‖((b j : L) : E)‖ :=
      Finset.single_le_sum (f := fun j : Fin (latticeRank L) => ‖((b j : L) : E)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    linarith
  have hle : g ≤ ‖p‖ := by
    have := mul_le_mul_of_nonneg_left hnorm1 hg.le
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hg.ne', one_mul] at this
    exact this
  linarith

/-- Right-continuity of `cutSubspace`: for every `g > 0`, there is `h₁ > g` such that
`cutSubspace L h = cutSubspace L g` for all `h ∈ [g, h₁]`. -/
theorem cutSubspace_eventually_right_eq (L : Submodule ℤ E) [DiscreteTopology L]
    {g : ℝ} (hg : 0 < g) :
    ∃ h₁ : ℝ, g < h₁ ∧ ∀ h : ℝ, g ≤ h → h ≤ h₁ → cutSubspace L h = cutSubspace L g := by
  let S : Set ℕ := {k : ℕ | ∃ h : ℝ, g < h ∧ Module.finrank ℝ (cutSubspace L h) = k}
  have hS_ne : S.Nonempty := ⟨Module.finrank ℝ (cutSubspace L (g + 1)), g + 1, by linarith, rfl⟩
  obtain ⟨h₁, hh₁_gt, hh₁_min⟩ := Nat.sInf_mem hS_ne
  let Uplus := cutSubspace L h₁
  have hconst : ∀ h : ℝ, g < h → h ≤ h₁ → cutSubspace L h = Uplus := by
    intro h hgh hhle
    have hle : cutSubspace L h ≤ Uplus := cutSubspace_mono L (hg.trans hgh) hhle
    have hdim_ge : Module.finrank ℝ Uplus ≤ Module.finrank ℝ (cutSubspace L h) := by
      rw [hh₁_min]
      exact Nat.sInf_le ⟨h, hgh, rfl⟩
    exact Submodule.eq_of_le_of_finrank_le hle hdim_ge
  have hUplus_rat : IsRationalSubspace L Uplus := (lemma_cut_minimizer L (hg.trans hh₁_gt)).1
  have hUplus_opt : ∀ V : Submodule ℝ E, IsRationalSubspace L V →
      cutObjective L g Uplus ≤ cutObjective L g V := by
    intro V hV_rat
    have hle_near : ∀ h : ℝ, g < h → h ≤ h₁ → cutObjective L h Uplus ≤ cutObjective L h V := by
      intro h hgh hhle
      rw [← hconst h hgh hhle]
      exact ((lemma_cut_minimizer L (hg.trans hgh)).2.1 V hV_rat).1
    have hcont : ∀ W : Submodule ℝ E, ContinuousAt (fun t : ℝ => cutObjective L t W) g := by
      intro W
      unfold cutObjective
      exact continuousAt_const.mul (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hg.ne'))
    have h1 : Filter.Tendsto (fun t : ℝ => cutObjective L t Uplus)
        (nhdsWithin g (Set.Ioi g)) (nhds (cutObjective L g Uplus)) :=
      (hcont Uplus).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun t : ℝ => cutObjective L t V)
        (nhdsWithin g (Set.Ioi g)) (nhds (cutObjective L g V)) :=
      (hcont V).tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ h in nhdsWithin g (Set.Ioi g), cutObjective L h Uplus ≤ cutObjective L h V := by
      filter_upwards [Ioo_mem_nhdsGT hh₁_gt] with h ⟨hgh, hhlt⟩
      exact hle_near h hgh hhlt.le
    exact le_of_tendsto_of_tendsto h1 h2 hev
  obtain ⟨hUg_rat, hUg_opt, _⟩ := lemma_cut_minimizer L hg
  have hobj_eq : cutObjective L g Uplus = cutObjective L g (cutSubspace L g) :=
    le_antisymm (hUplus_opt (cutSubspace L g) hUg_rat) (hUg_opt Uplus hUplus_rat).1
  have hle_g : cutSubspace L g ≤ Uplus := cutSubspace_mono L hg hh₁_gt.le
  have hdim_le : Module.finrank ℝ Uplus ≤ Module.finrank ℝ (cutSubspace L g) :=
    ((hUg_opt Uplus hUplus_rat).2 hobj_eq).1
  have hUplus_eq : Uplus = cutSubspace L g :=
    (Submodule.eq_of_le_of_finrank_le hle_g hdim_le).symm
  refine ⟨h₁, hh₁_gt, fun h hgh hhle => ?_⟩
  rcases eq_or_lt_of_le hgh with rfl | hlt
  · rfl
  · exact (hconst h hlt hhle).trans hUplus_eq

/-- Left-limit cut `U_{g-}` at scale `g > 0`: equals `cutSubspace L h` for all `h` in a
left neighborhood `[h₀, g)` of `g`. -/
theorem exists_cutSubspaceLeft (L : Submodule ℤ E) [DiscreteTopology L]
    {g : ℝ} (hg : 0 < g) :
    ∃ (U_left : Submodule ℝ E) (h₀ : ℝ),
      0 < h₀ ∧ h₀ < g ∧
      (∀ h : ℝ, h₀ ≤ h → h < g → cutSubspace L h = U_left) ∧
      IsRationalSubspace L U_left ∧
      U_left ≤ cutSubspace L g ∧
      (∀ V : Submodule ℝ E, IsRationalSubspace L V →
        cutObjective L g U_left ≤ cutObjective L g V) ∧
      IsWeaklyStable (scaleLattice g⁻¹ (projLattice L U_left)) := by
  classical
  let S : Set ℕ := {k : ℕ | ∃ h : ℝ, 0 < h ∧ h < g ∧ Module.finrank ℝ (cutSubspace L h) = k}
  have hS_ne : S.Nonempty := ⟨Module.finrank ℝ (cutSubspace L (g / 2)), g / 2, by linarith, by linarith, rfl⟩
  have hS_bdd : BddAbove S := ⟨latticeRank L, by
    rintro _ ⟨h, hh, _, rfl⟩
    exact Submodule.finrank_mono (lemma_cut_minimizer L hh).1.le_latticeSpan⟩
  have hmax_mem : sSup S ∈ S := Nat.sSup_mem hS_ne hS_bdd
  rcases hmax_mem with ⟨h₀, hh₀_pos, hh₀_lt, hh₀_dim⟩
  let U_left := cutSubspace L h₀
  have hconst : ∀ h : ℝ, h₀ ≤ h → h < g → cutSubspace L h = U_left := by
    intro h hh0 hhg
    have hle : U_left ≤ cutSubspace L h := cutSubspace_mono L hh₀_pos hh0
    have hdim_le : Module.finrank ℝ (cutSubspace L h) ≤ Module.finrank ℝ U_left := by
      rw [hh₀_dim]
      exact le_csSup hS_bdd ⟨h, hh₀_pos.trans_le hh0, hhg, rfl⟩
    exact (Submodule.eq_of_le_of_finrank_le hle hdim_le).symm
  have hU_rat : IsRationalSubspace L U_left := (lemma_cut_minimizer L hh₀_pos).1
  have hU_le : U_left ≤ cutSubspace L g := cutSubspace_mono L hh₀_pos hh₀_lt.le
  have hU_opt : ∀ V : Submodule ℝ E, IsRationalSubspace L V →
      cutObjective L g U_left ≤ cutObjective L g V := by
    intro V hV_rat
    have hcont : ∀ W : Submodule ℝ E, ContinuousAt (fun t : ℝ => cutObjective L t W) g := by
      intro W
      unfold cutObjective
      exact continuousAt_const.mul (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hg.ne'))
    have h1 : Filter.Tendsto (fun t : ℝ => cutObjective L t U_left)
        (nhdsWithin g (Set.Iio g)) (nhds (cutObjective L g U_left)) :=
      (hcont U_left).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun t : ℝ => cutObjective L t V)
        (nhdsWithin g (Set.Iio g)) (nhds (cutObjective L g V)) :=
      (hcont V).tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ h in nhdsWithin g (Set.Iio g), cutObjective L h U_left ≤ cutObjective L h V := by
      filter_upwards [Ioo_mem_nhdsLT hh₀_lt] with h ⟨hh0, hhg⟩
      rw [← hconst h hh0.le hhg]
      exact ((lemma_cut_minimizer L (hh₀_pos.trans hh0)).2.1 V hV_rat).1
    exact le_of_tendsto_of_tendsto h1 h2 hev
  have hws : IsWeaklyStable (scaleLattice g⁻¹ (projLattice L U_left)) := by
    have : DiscreteTopology (projLattice L U_left) := projLattice_discrete_of_rational hU_rat
    intro Γ hΓ_le hΓ_ne
    let Γ₀ := scaleLattice g Γ
    have hΓ_eq : Γ = scaleLattice g⁻¹ Γ₀ := by
      rw [show scaleLattice g⁻¹ Γ₀ = scaleLattice g⁻¹ (scaleLattice g Γ) from rfl,
        scaleLattice_scaleLattice, inv_mul_cancel₀ hg.ne', scaleLattice_one]
    have hΓ₀_le : Γ₀ ≤ projLattice L U_left := by
      calc Γ₀ = scaleLattice g Γ := rfl
        _ ≤ scaleLattice g (scaleLattice g⁻¹ (projLattice L U_left)) := scaleLattice_mono hΓ_le
        _ = projLattice L U_left := by
            rw [scaleLattice_scaleLattice, mul_inv_cancel₀ hg.ne', scaleLattice_one]
    have hΓ₀_ne : Γ₀ ≠ ⊥ := scaleLattice_ne_bot hg.ne' hΓ_ne
    have : DiscreteTopology Γ₀ := discreteTopology_of_le hΓ₀_le
    have hdet_ge : ∀ h : ℝ, h₀ ≤ h → h < g → h ^ latticeRank Γ₀ ≤ latticeDet Γ₀ := by
      intro h hh0 hhg
      have hh : 0 < h := hh₀_pos.trans_le hh0
      have hws_h := lemma_cut_proj_stable L hh
      rw [hconst h hh0 hhg] at hws_h
      have h1 : 1 ≤ latticeDet (scaleLattice h⁻¹ Γ₀) :=
        hws_h (scaleLattice h⁻¹ Γ₀) (scaleLattice_mono hΓ₀_le) (scaleLattice_ne_bot (inv_ne_zero hh.ne') hΓ₀_ne)
      rw [latticeDet_scaleLattice (inv_pos.mpr hh) Γ₀] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg hh.le (latticeRank Γ₀))
      rw [mul_one, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hh.ne', one_pow, one_mul] at hmul
      exact hmul
    have hdet_g : g ^ latticeRank Γ₀ ≤ latticeDet Γ₀ := by
      have hcont : ContinuousAt (fun t : ℝ => t ^ latticeRank Γ₀) g :=
        (continuous_pow (latticeRank Γ₀)).continuousAt
      have hev : ∀ᶠ h in nhdsWithin g (Set.Iio g), h ^ latticeRank Γ₀ ≤ latticeDet Γ₀ := by
        filter_upwards [Ioo_mem_nhdsLT hh₀_lt] with h ⟨hh0, hhg⟩
        exact hdet_ge h hh0.le hhg
      exact le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev
    rw [hΓ_eq, latticeDet_scaleLattice (inv_pos.mpr hg) Γ₀]
    calc (1 : ℝ) = (g⁻¹) ^ latticeRank Γ₀ * g ^ latticeRank Γ₀ := by
          rw [← mul_pow, inv_mul_cancel₀ hg.ne', one_pow]
      _ ≤ (g⁻¹) ^ latticeRank Γ₀ * latticeDet Γ₀ :=
          mul_le_mul_of_nonneg_left hdet_g (pow_nonneg (inv_pos.mpr hg).le _)
  exact ⟨U_left, h₀, hh₀_pos, hh₀_lt, hconst, hU_rat, hU_le, hU_opt, hws⟩

/-- **First active cut scale**: For any monotone predicate `P : Submodule ℝ E → Prop` with
`¬ P ⊥` and `P (latticeSpan L)`, there exists a scale `g > 0` and its left-limit cut `U_left`
such that `P (cutSubspace L g)` holds, `¬ P U_left`, `U_left ≤ cutSubspace L g`,
`g⁻¹ • π_{U_left^⊥} L` is weakly stable, and `g • (L ∩ cutSubspace L g)^*` is weakly stable. -/
theorem exists_first_cut_scale (L : Submodule ℤ E) [DiscreteTopology L]
    (P : Submodule ℝ E → Prop) (_hP_mono : ∀ U V, U ≤ V → P U → P V)
    (hP_bot : ¬ P ⊥) (hP_top : P (latticeSpan L)) :
    ∃ (g : ℝ) (U_left : Submodule ℝ E),
      0 < g ∧
      IsRationalSubspace L U_left ∧
      IsRationalSubspace L (cutSubspace L g) ∧
      U_left ≤ cutSubspace L g ∧
      P (cutSubspace L g) ∧
      ¬ P U_left ∧
      IsWeaklyStable (scaleLattice g⁻¹ (projLattice L U_left)) ∧
      IsWeaklyStable (scaleLattice g (dualLattice (L ⊓ (cutSubspace L g).restrictScalars ℤ))) := by
  obtain ⟨g₀, hg₀_pos, hg₀⟩ := exists_cutSubspace_eq_bot L
  obtain ⟨g₁, hg₁_pos, hg₁⟩ := exists_cutSubspace_eq_latticeSpan L
  let S : Set ℝ := {g : ℝ | 0 < g ∧ P (cutSubspace L g)}
  have hS_ne : S.Nonempty := ⟨g₁ + 1, by linarith, by rw [hg₁ (g₁ + 1) (by linarith)]; exact hP_top⟩
  have hS_lb : ∀ g ∈ S, g₀ ≤ g := by
    intro g ⟨hg_pos, hgP⟩
    by_contra hlt
    push Not at hlt
    rw [hg₀ g hg_pos hlt] at hgP
    exact hP_bot hgP
  have hS_bdd : BddBelow S := ⟨g₀, hS_lb⟩
  let g_star := sInf S
  have hg_pos : 0 < g_star := lt_of_lt_of_le hg₀_pos (le_csInf hS_ne hS_lb)
  obtain ⟨h₁, hh₁_gt, hh₁_eq⟩ := cutSubspace_eventually_right_eq L hg_pos
  have hP_star : P (cutSubspace L g_star) := by
    obtain ⟨g', ⟨hg'_pos, hg'P⟩, hg'_lt⟩ := exists_lt_of_csInf_lt hS_ne hh₁_gt
    have hg'_ge : g_star ≤ g' := csInf_le hS_bdd ⟨hg'_pos, hg'P⟩
    rw [← hh₁_eq g' hg'_ge hg'_lt.le]
    exact hg'P
  obtain ⟨U_left, h₀, hh₀_pos, hh₀_lt, hconst, hU_rat, hU_le, _, hws_proj⟩ :=
    exists_cutSubspaceLeft L hg_pos
  have hnotP_left : ¬ P U_left := by
    intro hP_l
    rw [← hconst h₀ le_rfl hh₀_lt] at hP_l
    have : g_star ≤ h₀ := csInf_le hS_bdd ⟨hh₀_pos, hP_l⟩
    linarith
  exact ⟨g_star, U_left, hg_pos, hU_rat, (lemma_cut_minimizer L hg_pos).1,
    hU_le, hP_star, hnotP_left, hws_proj, lemma_cut_dual_stable L hg_pos⟩

end NestedCuts

/-! ## Section 2: Weakly Stable Gaussian Mass Bound (`ρ_s(Γ) ≤ 3/2`) -/

section GaussianMass

/-- Discrete Gaussian mass `ρ_s(Γ) = ∑_{x ∈ Γ} exp(-π ‖x‖² / s²)`. -/
noncomputable def rhoLattice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : ℝ) (Γ : Submodule ℤ E) : ℝ :=
  ∑' x : Γ, Real.exp (-Real.pi * ‖(x : E)‖ ^ 2 / s ^ 2)

lemma summable_rhoLattice_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Γ : Submodule ℤ E) [DiscreteTopology Γ] (v : E)
    {s : ℝ} (hs : 0 < s) :
    Summable (fun x : Γ => Real.exp (-Real.pi * ‖v + (x : E)‖ ^ 2 / s ^ 2)) := by
  have hdom := summable_poly_mul_exp_neg_sq_lattice Γ (div_pos Real.pi_pos (sq_pos_of_pos hs)) v 0
  refine hdom.congr fun x => ?_
  simp only [pow_zero, one_mul]
  congr 1
  ring

lemma summable_rhoLattice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    {s : ℝ} (hs : 0 < s) :
    Summable (fun x : Γ => Real.exp (-Real.pi * ‖(x : E)‖ ^ 2 / s ^ 2)) := by
  simpa using summable_rhoLattice_shift Γ 0 hs

/-- Scaling property: `ρ_s(c • Γ) = ρ_{s / c}(Γ)` for `c > 0`. -/
lemma rhoLattice_scaleLattice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c s : ℝ} (hc : 0 < c) (Γ : Submodule ℤ E) :
    rhoLattice s (scaleLattice c Γ) = rhoLattice (s / c) Γ := by
  unfold rhoLattice
  let e : Γ ≃ scaleLattice c Γ :=
    { toFun := fun x => ⟨c • (x : E), ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨c⁻¹ • (y : E), by
        rcases y.2 with ⟨x, hx, hy⟩
        have hxy : c • x = (y : E) := hy
        have : c⁻¹ • (y : E) = x := by
          rw [← hxy, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
        rwa [this]⟩
      left_inv := fun x => Subtype.ext (by simp [smul_smul, inv_mul_cancel₀ hc.ne'])
      right_inv := fun y => Subtype.ext (by simp [smul_smul, mul_inv_cancel₀ hc.ne']) }
  rw [← Equiv.tsum_eq e]
  refine tsum_congr fun x => ?_
  change Real.exp (-Real.pi * ‖c • (x : E)‖ ^ 2 / s ^ 2) =
    Real.exp (-Real.pi * ‖(x : E)‖ ^ 2 / (s / c) ^ 2)
  rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow, div_pow]
  congr 1
  field_simp [hc.ne']

/-- **Weakly stable Gaussian mass estimate (Section 3, `γ = 1`)**:
There exists an absolute constant `c > 0` such that for every discrete weakly stable lattice
`Γ` of rank `N` in a finite-dimensional real inner product space `E`, and every
`0 < s ≤ c / √(log(2 + N))`, we have `ρ_s(Γ) ≤ 3 / 2`. -/
theorem exists_rhoLattice_le_three_halves.{u} :
    ∃ c : ℝ, 0 < c ∧ ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (Γ : Submodule ℤ E) [DiscreteTopology Γ],
      IsWeaklyStable Γ → ∀ {s : ℝ}, 0 < s →
      s ≤ c / Real.sqrt (Real.log (2 + (latticeRank Γ : ℝ))) →
      rhoLattice s Γ ≤ 3 / 2 := by
  obtain ⟨C, hC_pos, hcount⟩ := eq_count_weakly_stable.{u}
  let c : ℝ := 1 / Real.sqrt (10 * C + 10)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, ?_⟩
  intro E _ _ _ Γ _ hws s hs hs_le
  classical
  let N := latticeRank Γ
  have hlog_pos : 0 < Real.log (2 + (N : ℝ)) := by
    apply Real.log_pos
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  by_cases hN0 : N = 0
  · have hbot : Γ = ⊥ := by
      have hspan : latticeSpan Γ = ⊥ := Submodule.finrank_eq_zero.mp hN0
      rw [eq_bot_iff]
      intro x hx
      have : x ∈ latticeSpan Γ := Submodule.subset_span hx
      rw [hspan] at this
      exact this
    unfold rhoLattice
    rw [tsum_eq_single (0 : Γ)]
    · simp; norm_num
    · intro x hx
      exfalso
      apply hx
      apply Subtype.ext
      have hmem : (x : E) ∈ (⊥ : Submodule ℤ E) := hbot ▸ x.2
      exact hmem
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (2 + (N : ℝ)) := by
    have h3 : (3 : ℝ) ≤ 2 + (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      linarith
    have he : Real.exp 1 ≤ 2 + (N : ℝ) := Real.exp_one_lt_d9.le.trans (by linarith)
    exact (Real.le_log_iff_exp_le (by linarith)).mpr he
  have hlog2N : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (2 + (N : ℝ)) := by
    have hsq : 2 * (N : ℝ) ≤ (2 + (N : ℝ)) ^ 2 := by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    have hpos : (0 : ℝ) < 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      linarith
    calc Real.log (2 * (N : ℝ)) ≤ Real.log ((2 + (N : ℝ)) ^ 2) := Real.log_le_log hpos hsq
      _ = 2 * Real.log (2 + (N : ℝ)) := by rw [Real.log_pow]; ring
  have hinv_s2 : (10 * C + 10) * Real.log (2 + (N : ℝ)) ≤ 1 / s ^ 2 := by
    have hsq_le : s ^ 2 ≤ (1 / (10 * C + 10)) / Real.log (2 + (N : ℝ)) := by
      have h1 := pow_le_pow_left₀ hs.le hs_le 2
      rw [div_pow, Real.sq_sqrt hlog_pos.le] at h1
      have hc2 : c ^ 2 = 1 / (10 * C + 10) := by
        dsimp [c]; rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
      rwa [hc2] at h1
    have hmul := mul_le_mul_of_nonneg_right hsq_le (mul_pos (by linarith : (0 : ℝ) < 10 * C + 10) hlog_pos).le
    have hrhs : (1 / (10 * C + 10)) / Real.log (2 + (N : ℝ)) *
        ((10 * C + 10) * Real.log (2 + (N : ℝ))) = 1 := by
      field_simp [hlog_pos.ne', (by linarith : 10 * C + 10 ≠ 0)]
    rw [hrhs] at hmul
    rw [le_div_iff₀ (sq_pos_of_pos hs)]
    linarith
  have hpi_s2 : (30 * C + 30) * Real.log (2 + (N : ℝ)) ≤ Real.pi / s ^ 2 := by
    have h1 := mul_le_mul (le_of_lt Real.pi_gt_three) hinv_s2 (by positivity) (by positivity)
    have h2 : Real.pi * (1 / s ^ 2) = Real.pi / s ^ 2 := by ring
    linarith
  unfold rhoLattice
  refine Real.tsum_le_of_sum_le (fun _ => (Real.exp_pos _).le) fun F => ?_
  let M : ℕ := 1 + F.sup fun x => Nat.floor ‖(x : E)‖
  let f : Γ → ℝ := fun x => Real.exp (-Real.pi * ‖(x : E)‖ ^ 2 / s ^ 2)
  have hf_nn : ∀ x : Γ, 0 ≤ f x := fun _ => (Real.exp_pos _).le
  let shell (m : ℕ) : Finset Γ := F.filter fun x => x ≠ 0 ∧ Nat.floor ‖(x : E)‖ = m
  have hF_sub : F ⊆ {0} ∪ (Finset.Icc 1 M).biUnion shell := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · rw [Finset.mem_union, Finset.mem_biUnion]
      right
      have hge1 : 1 ≤ ‖(x : E)‖ := norm_ge_one_of_weaklyStable hws x.2 (fun h => hx0 (Subtype.ext h))
      have hm1 : 1 ≤ Nat.floor ‖(x : E)‖ := Nat.le_floor (by exact_mod_cast hge1)
      have hmM : Nat.floor ‖(x : E)‖ ≤ M := by
        have hle := Finset.le_sup (f := fun y : Γ => Nat.floor ‖(y : E)‖) hx
        omega
      exact ⟨Nat.floor ‖(x : E)‖, Finset.mem_Icc.mpr ⟨hm1, hmM⟩,
        Finset.mem_filter.mpr ⟨hx, hx0, rfl⟩⟩
  have hdisj0 : Disjoint ({0} : Finset Γ) ((Finset.Icc 1 M).biUnion shell) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_biUnion]
    rintro ⟨m, _, hm⟩
    exact (Finset.mem_filter.mp hm).2.1 rfl
  have hdisj_shells : Set.PairwiseDisjoint (↑(Finset.Icc 1 M) : Set ℕ) shell := by
    intro m₁ _ m₂ _ hne
    change Disjoint (shell m₁) (shell m₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((Finset.mem_filter.mp hx₁).2.2.symm.trans (Finset.mem_filter.mp hx₂).2.2)
  have hsum_split : ∑ x ∈ F, f x ≤ f 0 + ∑ m ∈ Finset.Icc 1 M, ∑ x ∈ shell m, f x := by
    calc ∑ x ∈ F, f x
      _ ≤ ∑ x ∈ {0} ∪ (Finset.Icc 1 M).biUnion shell, f x :=
          Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun x _ _ => hf_nn x
      _ = (∑ x ∈ ({0} : Finset Γ), f x) + ∑ x ∈ (Finset.Icc 1 M).biUnion shell, f x :=
          Finset.sum_union hdisj0
      _ = f 0 + ∑ m ∈ Finset.Icc 1 M, ∑ x ∈ shell m, f x := by
          rw [Finset.sum_singleton, Finset.sum_biUnion hdisj_shells]
  have hf0 : f 0 = 1 := by simp [f]
  have hshell_le : ∀ m ∈ Finset.Icc 1 M, ∑ x ∈ shell m, f x ≤ (Real.exp (-30)) ^ m := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hcard_le : ((shell m).card : ℝ) ≤
        Real.exp (C * (1 + ((m : ℝ) + 1) ^ 2) * Real.log (2 * (N : ℝ))) := by
      have hcount_m := hcount Γ hws ((m : ℝ) + 1) (by positivity)
      have hsub_card : (shell m).card ≤ Nat.card {x : Γ // ‖(x : E)‖ ≤ (m : ℝ) + 1} := by
        have hmem_le : ∀ x ∈ shell m, ‖(x : E)‖ ≤ (m : ℝ) + 1 := by
          intro x hx
          have hfl : Nat.floor ‖(x : E)‖ = m := (Finset.mem_filter.mp hx).2.2
          have hlt := Nat.lt_floor_add_one ‖(x : E)‖
          rw [hfl] at hlt
          exact hlt.le
        have hfin_ball : Finite {x : Γ // ‖(x : E)‖ ≤ (m : ℝ) + 1} := by
          let S_ball : Set E := (Γ : Set E) ∩ {x : E | ‖x‖ ≤ (m : ℝ) + 1}
          have hcomp : IsCompact {x : E | ‖x‖ ≤ (m : ℝ) + 1} := by
            simpa [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : E) ((m : ℝ) + 1)
          have hclosed : IsClosed (Γ : Set E) := AddSubgroup.isClosed_of_discreteTopology (U := Γ.toAddSubgroup)
          have hcomp_inter : IsCompact S_ball := hcomp.inter_left hclosed
          have hdisc : IsDiscrete S_ball := by
            rw [isDiscrete_iff_discreteTopology]
            let ι : S_ball → Γ := fun x => ⟨x.1, x.2.1⟩
            have hinj : Function.Injective ι := fun a b hab =>
              Subtype.ext (congrArg (fun z : Γ => (z : E)) hab)
            have hcont : Continuous ι := continuous_subtypeVal.subtype_mk _
            exact DiscreteTopology.of_continuous_injective hcont hinj
          have hfin_set : S_ball.Finite := hcomp_inter.finite hdisc
          have : Finite S_ball := hfin_set.to_subtype
          let ψ : {x : Γ // ‖(x : E)‖ ≤ (m : ℝ) + 1} → S_ball :=
            fun x => ⟨x.1.1, x.1.2, x.2⟩
          have hψ_inj : Function.Injective ψ := fun a b hab =>
            Subtype.ext (Subtype.ext (congrArg (fun z : S_ball => (z : E)) hab))
          exact Finite.of_injective ψ hψ_inj
        have := Fintype.ofFinite {x : Γ // ‖(x : E)‖ ≤ (m : ℝ) + 1}
        rw [Nat.card_eq_fintype_card]
        let ι : {x // x ∈ shell m} → {x : Γ // ‖(x : E)‖ ≤ (m : ℝ) + 1} :=
          fun x => ⟨x.1, hmem_le x.1 x.2⟩
        have hι_inj : Function.Injective ι := fun a b hab =>
          Subtype.ext (congrArg (fun z : {x : Γ // ‖(x : E)‖ ≤ (m : ℝ) + 1} => z.1) hab)
        simpa [Fintype.card_coe] using Fintype.card_le_of_injective ι hι_inj
      exact (Nat.cast_le.mpr hsub_card).trans hcount_m
    have hterm_le : ∀ x ∈ shell m, f x ≤ Real.exp (-Real.pi * (m : ℝ) ^ 2 / s ^ 2) := by
      intro x hx
      have hfl : Nat.floor ‖(x : E)‖ = m := (Finset.mem_filter.mp hx).2.2
      have hm_le : (m : ℝ) ≤ ‖(x : E)‖ := by
        rw [← hfl]; exact Nat.floor_le (norm_nonneg _)
      have hsq : (m : ℝ) ^ 2 ≤ ‖(x : E)‖ ^ 2 := by nlinarith
      apply Real.exp_le_exp.mpr
      have h1 : Real.pi * (m : ℝ) ^ 2 / s ^ 2 ≤ Real.pi * ‖(x : E)‖ ^ 2 / s ^ 2 := by gcongr
      have h2 : -Real.pi * ‖(x : E)‖ ^ 2 / s ^ 2 = -(Real.pi * ‖(x : E)‖ ^ 2 / s ^ 2) := by ring
      have h3 : -Real.pi * (m : ℝ) ^ 2 / s ^ 2 = -(Real.pi * (m : ℝ) ^ 2 / s ^ 2) := by ring
      linarith
    calc ∑ x ∈ shell m, f x
      _ ≤ ∑ _x ∈ shell m, Real.exp (-Real.pi * (m : ℝ) ^ 2 / s ^ 2) :=
          Finset.sum_le_sum hterm_le
      _ = ((shell m).card : ℝ) * Real.exp (-Real.pi * (m : ℝ) ^ 2 / s ^ 2) := by simp
      _ ≤ Real.exp (C * (1 + ((m : ℝ) + 1) ^ 2) * Real.log (2 * (N : ℝ))) *
          Real.exp (-Real.pi * (m : ℝ) ^ 2 / s ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
      _ = Real.exp (C * (1 + ((m : ℝ) + 1) ^ 2) * Real.log (2 * (N : ℝ)) -
          Real.pi * (m : ℝ) ^ 2 / s ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-30 * (m : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have h5m2 : 1 + ((m : ℝ) + 1) ^ 2 ≤ 5 * (m : ℝ) ^ 2 := by nlinarith
          have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := by
            apply Real.log_nonneg
            have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
            linarith
          have h1 : C * (1 + ((m : ℝ) + 1) ^ 2) * Real.log (2 * (N : ℝ)) ≤
              10 * C * (m : ℝ) ^ 2 * Real.log (2 + (N : ℝ)) := by
            calc C * (1 + ((m : ℝ) + 1) ^ 2) * Real.log (2 * (N : ℝ))
              _ ≤ C * (5 * (m : ℝ) ^ 2) * (2 * Real.log (2 + (N : ℝ))) := by
                  have ha : C * (1 + ((m : ℝ) + 1) ^ 2) ≤ C * (5 * (m : ℝ) ^ 2) :=
                    mul_le_mul_of_nonneg_left h5m2 hC_pos.le
                  exact mul_le_mul ha hlog2N hlog_nn (by positivity)
              _ = 10 * C * (m : ℝ) ^ 2 * Real.log (2 + (N : ℝ)) := by ring
          have h2 : (30 * C + 30) * (m : ℝ) ^ 2 * Real.log (2 + (N : ℝ)) ≤
              Real.pi * (m : ℝ) ^ 2 / s ^ 2 := by
            have := mul_le_mul_of_nonneg_right hpi_s2 (sq_nonneg (m : ℝ))
            have heq : Real.pi / s ^ 2 * (m : ℝ) ^ 2 = Real.pi * (m : ℝ) ^ 2 / s ^ 2 := by ring
            linarith
          have hm2_ge : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
          have h3 : 30 * (m : ℝ) ≤ 30 * (m : ℝ) ^ 2 * Real.log (2 + (N : ℝ)) := by nlinarith
          have h4 : 0 ≤ 20 * C * (m : ℝ) ^ 2 * Real.log (2 + (N : ℝ)) := by positivity
          linarith
      _ = (Real.exp (-30)) ^ m := by rw [← Real.exp_natCast_mul]; congr 1; ring
  have hgeom : ∑ m ∈ Finset.Icc 1 M, (Real.exp (-30)) ^ m ≤ 1 / 2 := by
    let r : ℝ := Real.exp (-30)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_le : r ≤ 1 / 3 := by
      have he30 : (3 : ℝ) ≤ Real.exp 30 := by
        have h1 := Real.add_one_le_exp (30 : ℝ)
        linarith
      have : r = (Real.exp 30)⁻¹ := Real.exp_neg 30
      rw [this, one_div]
      exact inv_anti₀ (by norm_num) he30
    have hsub : ∑ m ∈ Finset.Icc 1 M, r ^ m ≤ ∑ m ∈ Finset.range (M + 1), r ^ (m + 1) := by
      have hinc : Finset.Icc 1 M ⊆ (Finset.range (M + 1)).image (· + 1) := by
        intro m hm
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hmM⟩
        exact Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      calc ∑ m ∈ Finset.Icc 1 M, r ^ m
        _ ≤ ∑ m ∈ (Finset.range (M + 1)).image (· + 1), r ^ m :=
            Finset.sum_le_sum_of_subset_of_nonneg hinc fun _ _ _ => pow_nonneg hr_pos.le _
        _ = ∑ m ∈ Finset.range (M + 1), r ^ (m + 1) := by
            rw [Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
    have hgs : ∑ m ∈ Finset.range (M + 1), r ^ (m + 1) = r * ((1 - r ^ (M + 1)) / (1 - r)) := by
      have hfactor : ∑ m ∈ Finset.range (M + 1), r ^ (m + 1) =
          r * ∑ m ∈ Finset.range (M + 1), r ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by rw [pow_succ']
      rw [hfactor, geom_sum_eq (by linarith)]
      have : (r ^ (M + 1) - 1) / (r - 1) = (1 - r ^ (M + 1)) / (1 - r) := by
        rw [← neg_sub 1 (r ^ (M + 1)), ← neg_sub 1 r, neg_div_neg_eq]
      rw [this]
    have hbd : r * ((1 - r ^ (M + 1)) / (1 - r)) ≤ 1 / 2 := by
      have h1mr : 2 / 3 ≤ 1 - r := by linarith
      have hnum : 1 - r ^ (M + 1) ≤ 1 := by linarith [pow_nonneg hr_pos.le (M + 1)]
      have hdiv : (1 - r ^ (M + 1)) / (1 - r) ≤ 1 / (2 / 3) := by
        exact div_le_div₀ zero_le_one hnum (by positivity) h1mr
      calc r * ((1 - r ^ (M + 1)) / (1 - r))
        _ ≤ (1 / 3) * (1 / (2 / 3)) :=
            mul_le_mul hr_le hdiv (div_nonneg (by linarith [pow_le_one₀ hr_pos.le (by linarith : r ≤ 1) (n := M + 1)]) (by linarith)) (by norm_num)
        _ = 1 / 2 := by norm_num
    exact hsub.trans (hgs ▸ hbd)
  have hsum_shells : ∑ m ∈ Finset.Icc 1 M, ∑ x ∈ shell m, f x ≤ 1 / 2 :=
    (Finset.sum_le_sum hshell_le).trans hgeom
  linarith

end GaussianMass

/-! ## Section 3: Lemma 9 (`lem:coset`) — Discrete Gaussian Coset Representative -/

section CosetRepresentative

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Elementary inequality `z² ≤ 2 * (exp z + exp (-z))` for all `z : ℝ`. -/
private lemma sq_le_two_mul_exp_add_exp_neg (z : ℝ) :
    z ^ 2 ≤ 2 * (Real.exp z + Real.exp (-z)) := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → t ^ 2 / 2 ≤ Real.exp t := by
    intro t ht
    have h3 := Real.sum_le_exp_of_nonneg ht 3
    simp [Finset.sum_range_succ, Nat.factorial] at h3
    linarith
  rcases le_total 0 z with hz | hz
  · have h1 := hnonneg z hz
    linarith [Real.exp_pos (-z)]
  · have h1 := hnonneg (-z) (by linarith)
    have hsq : (-z) ^ 2 = z ^ 2 := by ring
    rw [hsq] at h1
    linarith [Real.exp_pos z]

/-- Shifted Gaussian mass bounds from Poisson summation when `ρ_{1/s}(Γ^*) ≤ 3/2`. -/
lemma shifted_gauss_mass_bounds (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    (hfull : latticeSpan Γ = ⊤) {s : ℝ} (hs : 0 < s)
    (hrho : rhoLattice (1 / s) (dualLattice Γ) ≤ 3 / 2) (v : E) :
    (1 / 2 : ℝ) * (s ^ Module.finrank ℝ E / latticeDet Γ) ≤
      (∑' y : Γ, Real.exp (-Real.pi * ‖v + (y : E)‖ ^ 2 / s ^ 2)) ∧
    (∑' y : Γ, Real.exp (-Real.pi * ‖v + (y : E)‖ ^ 2 / s ^ 2)) ≤
      (3 / 2 : ℝ) * (s ^ Module.finrank ℝ E / latticeDet Γ) := by
  classical
  have : DiscreteTopology (dualLattice Γ) := dualLattice_discrete Γ
  have hpois := poisson_gaussian_lattice Γ hfull v hs
  have hre_lhs : (∑' y : Γ, (Real.exp (-Real.pi * ‖v + (y : E)‖ ^ 2 / s ^ 2) : ℂ)).re =
      ∑' y : Γ, Real.exp (-Real.pi * ‖v + (y : E)‖ ^ 2 / s ^ 2) := by
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  have hC_pos : 0 < s ^ Module.finrank ℝ E / latticeDet Γ :=
    div_pos (pow_pos hs _) (latticeDet_pos Γ)
  let c : ℝ := s ^ Module.finrank ℝ E / latticeDet Γ
  let g : dualLattice Γ → ℂ := fun y' =>
    (Real.exp (-Real.pi * s ^ 2 * ‖(y' : E)‖ ^ 2) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * inner ℝ (y' : E) v)
  let a : dualLattice Γ → ℝ := fun y' => Real.exp (-Real.pi * s ^ 2 * ‖(y' : E)‖ ^ 2)
  have ha_eq : ∀ y' : dualLattice Γ, a y' = Real.exp (-Real.pi * ‖(y' : E)‖ ^ 2 / (1 / s) ^ 2) := by
    intro y'; dsimp [a]; congr 1; field_simp [hs.ne']
  have ha_summ : Summable a := by
    have hs' := summable_rhoLattice (dualLattice Γ) (one_div_pos.mpr hs)
    exact hs'.congr fun y' => (ha_eq y').symm
  have hnorm_g : ∀ y' : dualLattice Γ, ‖g y'‖ = a y' := by
    intro y'
    dsimp [g, a]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hphase : ‖Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (y' : E) v : ℂ))‖ = 1 := by
      have : 2 * Real.pi * Complex.I * (inner ℝ (y' : E) v : ℂ) =
          ((2 * Real.pi * inner ℝ (y' : E) v : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hphase, mul_one]
  have hg_summ : Summable g := Summable.of_norm (by simpa [hnorm_g] using ha_summ)
  have htsum_a : ∑' y' : dualLattice Γ, a y' = rhoLattice (1 / s) (dualLattice Γ) :=
    tsum_congr ha_eq
  have hg0 : g 0 = 1 := by simp [g]
  have ha0 : a 0 = 1 := by simp [a]
  have hg_split : ∑' y' : dualLattice Γ, g y' =
      1 + ∑' y' : {y' : dualLattice Γ // y' ≠ 0}, g y'.1 := by
    have h1 := hg_summ.tsum_eq_add_tsum_ite (0 : dualLattice Γ)
    rw [hg0] at h1
    rw [h1]
    congr 1
    have hsupp : Function.support (fun x : dualLattice Γ => if x = 0 then (0 : ℂ) else g x) ⊆
        {y' : dualLattice Γ | y' ≠ 0} := by
      intro y' hy'
      simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hy' ⊢
      intro h0; exact hy' (by simp [h0])
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    refine tsum_congr fun y' => ?_
    exact ite_eq_right y'.2
  have ha_split : ∑' y' : dualLattice Γ, a y' =
      1 + ∑' y' : {y' : dualLattice Γ // y' ≠ 0}, a y'.1 := by
    have h1 := ha_summ.tsum_eq_add_tsum_ite (0 : dualLattice Γ)
    rw [ha0] at h1
    rw [h1]
    congr 1
    have hsupp : Function.support (fun x : dualLattice Γ => if x = 0 then (0 : ℝ) else a x) ⊆
        {y' : dualLattice Γ | y' ≠ 0} := by
      intro y' hy'
      simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hy' ⊢
      intro h0; exact hy' (by simp [h0])
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    refine tsum_congr fun y' => ?_
    exact ite_eq_right y'.2
  have htail_le : ‖∑' y' : {y' : dualLattice Γ // y' ≠ 0}, g y'.1‖ ≤ 1 / 2 := by
    have hg_sub_summ : Summable (fun y' : {y' : dualLattice Γ // y' ≠ 0} => g y'.1) :=
      hg_summ.comp_injective Subtype.val_injective
    calc ‖∑' y' : {y' : dualLattice Γ // y' ≠ 0}, g y'.1‖
      _ ≤ ∑' y' : {y' : dualLattice Γ // y' ≠ 0}, ‖g y'.1‖ :=
          norm_tsum_le_tsum_norm (hg_sub_summ.norm)
      _ = ∑' y' : {y' : dualLattice Γ // y' ≠ 0}, a y'.1 := tsum_congr fun y' => hnorm_g y'.1
      _ = rhoLattice (1 / s) (dualLattice Γ) - 1 := by linarith [htsum_a, ha_split]
      _ ≤ 1 / 2 := by linarith
  have hre_tail : |(∑' y' : {y' : dualLattice Γ // y' ≠ 0}, g y'.1).re| ≤ 1 / 2 :=
    (Complex.abs_re_le_norm _).trans htail_le
  have hre_rhs : (∑' y : Γ, Real.exp (-Real.pi * ‖v + (y : E)‖ ^ 2 / s ^ 2)) =
      c * (1 + (∑' y' : {y' : dualLattice Γ // y' ≠ 0}, g y'.1).re) := by
    have hre := congrArg Complex.re hpois
    rw [hre_lhs] at hre
    have hc_cast : ((s ^ Module.finrank ℝ E / latticeDet Γ : ℝ) : ℂ) =
        (s ^ Module.finrank ℝ E / latticeDet Γ : ℂ) := by push_cast; rfl
    rw [← hc_cast] at hre
    change _ = ((c : ℂ) * ∑' y' : dualLattice Γ, g y').re at hre
    rw [Complex.re_ofReal_mul, hg_split, Complex.add_re, Complex.one_re] at hre
    exact hre
  rw [hre_rhs]
  have habs := abs_le.mp hre_tail
  constructor <;> nlinarith

/-- **Lemma 9 (`lem:coset`, full-rank lattice form)**:
If `Γ` is a discrete full-rank lattice in `E` and `ρ_{1/s}(Γ^*) ≤ 3/2`, then for any coset
`v + Γ` and any linear map `B : E →ₗ[ℝ] F`, there exists `y ∈ Γ` such that
`‖B (v + y)‖² ≤ 14 * s² * rectFrobeniusNormSq B`. -/
theorem exists_coset_rep (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    (hfull : latticeSpan Γ = ⊤) {s : ℝ} (hs : 0 < s)
    (hrho : rhoLattice (1 / s) (dualLattice Γ) ≤ 3 / 2)
    (v : E) (B : E →ₗ[ℝ] F) :
    ∃ y ∈ Γ, ‖B (v + y)‖ ^ 2 ≤ 14 * s ^ 2 * rectFrobeniusNormSq B := by
  let w : Γ → ℝ := fun y => Real.exp (-Real.pi * ‖v + (y : E)‖ ^ 2 / s ^ 2)
  have hw_pos : ∀ y : Γ, 0 < w y := fun _ => Real.exp_pos _
  have hw_summ : Summable w := summable_rhoLattice_shift Γ v hs
  obtain ⟨hZ_lo, _⟩ := shifted_gauss_mass_bounds Γ hfull hs hrho v
  let Z : ℝ := ∑' y : Γ, w y
  have hmgf : ∀ (u : E) (t : ℝ),
      Summable (fun y : Γ => w y * Real.exp (t * inner ℝ u (v + (y : E)))) ∧
      (∑' y : Γ, w y * Real.exp (t * inner ℝ u (v + (y : E)))) ≤
        3 * Real.exp (s ^ 2 * t ^ 2 * ‖u‖ ^ 2 / (4 * Real.pi)) * Z := by
    intro u t
    let c : ℝ := s ^ 2 * t / (2 * Real.pi)
    let v' : E := v - c • u
    have hcomp_sq : ∀ y : Γ,
        w y * Real.exp (t * inner ℝ u (v + (y : E))) =
        Real.exp (s ^ 2 * t ^ 2 * ‖u‖ ^ 2 / (4 * Real.pi)) *
          Real.exp (-Real.pi * ‖v' + (y : E)‖ ^ 2 / s ^ 2) := by
      intro y
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have hv'_eq : v' + (y : E) = (v + (y : E)) - c • u := by dsimp [v']; abel
      rw [hv'_eq, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, real_inner_comm (v + (y : E)) u]
      dsimp [c]
      field_simp [hs.ne', Real.pi_ne_zero]
      ring
    have hsumm_v' := summable_rhoLattice_shift Γ v' hs
    have hsumm : Summable (fun y : Γ => w y * Real.exp (t * inner ℝ u (v + (y : E)))) :=
      (hsumm_v'.mul_left _).congr fun y => (hcomp_sq y).symm
    refine ⟨hsumm, ?_⟩
    have htsum_eq : (∑' y : Γ, w y * Real.exp (t * inner ℝ u (v + (y : E)))) =
        Real.exp (s ^ 2 * t ^ 2 * ‖u‖ ^ 2 / (4 * Real.pi)) *
          ∑' y : Γ, Real.exp (-Real.pi * ‖v' + (y : E)‖ ^ 2 / s ^ 2) := by
      rw [← tsum_mul_left]
      exact tsum_congr hcomp_sq
    rw [htsum_eq]
    obtain ⟨_, hZ'_hi⟩ := shifted_gauss_mass_bounds Γ hfull hs hrho v'
    have h3Z : (∑' y : Γ, Real.exp (-Real.pi * ‖v' + (y : E)‖ ^ 2 / s ^ 2)) ≤ 3 * Z := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left h3Z
      (Real.exp_pos (s ^ 2 * t ^ 2 * ‖u‖ ^ 2 / (4 * Real.pi))).le
    linarith
  have h12e_le : 12 * Real.exp (1 / (4 * Real.pi)) ≤ 14 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have harg : 1 / (4 * Real.pi) ≤ 1 / 12 := by
      apply one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hexp : Real.exp (1 / (4 * Real.pi)) ≤ Real.exp (1 / 12) := Real.exp_le_exp.mpr harg
    have he12 : Real.exp (1 / 12 : ℝ) ≤ 7 / 6 := by
      have hpow : (Real.exp (1 / 12 : ℝ)) ^ 12 ≤ (7 / 6 : ℝ) ^ 12 := by
        rw [← Real.exp_natCast_mul]
        norm_num
        exact Real.exp_one_lt_d9.le.trans (by norm_num)
      by_contra hgt
      push Not at hgt
      have hlt : (7 / 6 : ℝ) ^ 12 < (Real.exp (1 / 12 : ℝ)) ^ 12 :=
        pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      linarith
    linarith
  have h2nd : ∀ u : E,
      Summable (fun y : Γ => w y * (inner ℝ u (v + (y : E))) ^ 2) ∧
      (∑' y : Γ, w y * (inner ℝ u (v + (y : E))) ^ 2) ≤ 14 * s ^ 2 * ‖u‖ ^ 2 * Z := by
    intro u
    by_cases hu : u = 0
    · subst hu
      simp only [inner_zero_left, zero_pow (by norm_num : 2 ≠ 0), mul_zero, norm_zero,
        tsum_zero, zero_mul]
      exact ⟨summable_zero, le_rfl⟩
    have hun_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let t : ℝ := 1 / (s * ‖u‖)
    obtain ⟨hs_pos, hb_pos⟩ := hmgf u t
    obtain ⟨hs_neg, hb_neg⟩ := hmgf u (-t)
    have hdom_le : ∀ y : Γ, w y * (inner ℝ u (v + (y : E))) ^ 2 ≤
        (2 * s ^ 2 * ‖u‖ ^ 2) *
          (w y * Real.exp (t * inner ℝ u (v + (y : E))) +
           w y * Real.exp ((-t) * inner ℝ u (v + (y : E)))) := by
      intro y
      have hsq := sq_le_two_mul_exp_add_exp_neg (t * inner ℝ u (v + (y : E)))
      have hmul := mul_le_mul_of_nonneg_left hsq (mul_pos (hw_pos y) (mul_pos (sq_pos_of_pos hs) (sq_pos_of_pos hun_pos))).le
      have hlhs : w y * (s ^ 2 * ‖u‖ ^ 2) * (t * inner ℝ u (v + (y : E))) ^ 2 =
          w y * (inner ℝ u (v + (y : E))) ^ 2 := by
        dsimp [t]; field_simp [hs.ne', hun_pos.ne']
      rw [hlhs] at hmul
      have hrhs : w y * (s ^ 2 * ‖u‖ ^ 2) * (2 * (Real.exp (t * inner ℝ u (v + (y : E))) +
            Real.exp (-(t * inner ℝ u (v + (y : E)))))) =
          2 * s ^ 2 * ‖u‖ ^ 2 *
            (w y * Real.exp (t * inner ℝ u (v + (y : E))) +
             w y * Real.exp ((-t) * inner ℝ u (v + (y : E)))) := by
        rw [neg_mul]; ring
      linarith
    have hsumm : Summable (fun y : Γ => w y * (inner ℝ u (v + (y : E))) ^ 2) :=
      Summable.of_nonneg_of_le (fun y => mul_nonneg (hw_pos y).le (sq_nonneg _))
        hdom_le ((hs_pos.add hs_neg).mul_left _)
    refine ⟨hsumm, ?_⟩
    have htsum_le := hsumm.tsum_le_tsum hdom_le ((hs_pos.add hs_neg).mul_left _)
    rw [tsum_mul_left, hs_pos.tsum_add hs_neg] at htsum_le
    have harg : s ^ 2 * t ^ 2 * ‖u‖ ^ 2 / (4 * Real.pi) = 1 / (4 * Real.pi) := by
      dsimp [t]; field_simp [hs.ne', hun_pos.ne']
    have harg_neg : s ^ 2 * (-t) ^ 2 * ‖u‖ ^ 2 / (4 * Real.pi) = 1 / (4 * Real.pi) := by
      rw [neg_sq]; exact harg
    rw [harg] at hb_pos
    rw [harg_neg] at hb_neg
    have hZ_nn : 0 ≤ Z := tsum_nonneg fun y => (hw_pos y).le
    calc ∑' y : Γ, w y * (inner ℝ u (v + (y : E))) ^ 2
      _ ≤ 2 * s ^ 2 * ‖u‖ ^ 2 *
          (3 * Real.exp (1 / (4 * Real.pi)) * Z + 3 * Real.exp (1 / (4 * Real.pi)) * Z) := by
          exact htsum_le.trans (mul_le_mul_of_nonneg_left (add_le_add hb_pos hb_neg) (by positivity))
      _ = (12 * Real.exp (1 / (4 * Real.pi))) * (s ^ 2 * ‖u‖ ^ 2 * Z) := by ring
      _ ≤ 14 * (s ^ 2 * ‖u‖ ^ 2 * Z) :=
          mul_le_mul_of_nonneg_right h12e_le (by positivity)
      _ = 14 * s ^ 2 * ‖u‖ ^ 2 * Z := by ring
  let bF := stdOrthonormalBasis ℝ F
  have hnormB : ∀ x : E, ‖B x‖ ^ 2 = ∑ j : Fin (Module.finrank ℝ F), (inner ℝ (LinearMap.adjoint B (bF j)) x) ^ 2 := by
    intro x
    rw [← bF.sum_sq_norm_inner_right (B x)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs, LinearMap.adjoint_inner_left]
  have hsumm_B : Summable (fun y : Γ => w y * ‖B (v + (y : E))‖ ^ 2) := by
    have hsum : Summable (fun y : Γ => ∑ j : Fin (Module.finrank ℝ F),
        w y * (inner ℝ (LinearMap.adjoint B (bF j)) (v + (y : E))) ^ 2) :=
      summable_sum fun j _ => (h2nd (LinearMap.adjoint B (bF j))).1
    exact hsum.congr fun y => by rw [hnormB (v + (y : E)), Finset.mul_sum]
  have hmean_B : (∑' y : Γ, w y * ‖B (v + (y : E))‖ ^ 2) ≤
      (14 * s ^ 2 * rectFrobeniusNormSq B) * Z := by
    have heq : (∑' y : Γ, w y * ‖B (v + (y : E))‖ ^ 2) =
        ∑ j : Fin (Module.finrank ℝ F),
          ∑' y : Γ, w y * (inner ℝ (LinearMap.adjoint B (bF j)) (v + (y : E))) ^ 2 := by
      rw [← Summable.tsum_finsetSum (fun j _ => (h2nd (LinearMap.adjoint B (bF j))).1)]
      exact tsum_congr fun y => by rw [hnormB (v + (y : E)), Finset.mul_sum]
    rw [heq]
    calc ∑ j : Fin (Module.finrank ℝ F),
          ∑' y : Γ, w y * (inner ℝ (LinearMap.adjoint B (bF j)) (v + (y : E))) ^ 2
      _ ≤ ∑ j : Fin (Module.finrank ℝ F), 14 * s ^ 2 * ‖LinearMap.adjoint B (bF j)‖ ^ 2 * Z :=
          Finset.sum_le_sum fun j _ => (h2nd (LinearMap.adjoint B (bF j))).2
      _ = 14 * s ^ 2 * (∑ j : Fin (Module.finrank ℝ F), ‖LinearMap.adjoint B (bF j)‖ ^ 2) * Z := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = (14 * s ^ 2 * rectFrobeniusNormSq B) * Z := by
          rw [rectFrobeniusNormSq_eq_sum_adjoint_orthonormalBasis bF B]
  by_contra hnone
  push Not at hnone
  let M : ℝ := 14 * s ^ 2 * rectFrobeniusNormSq B
  have hlt : (∑' y : Γ, w y * M) < (∑' y : Γ, w y * ‖B (v + (y : E))‖ ^ 2) := by
    refine Summable.tsum_lt_tsum (i := (0 : Γ)) (fun y => ?_) ?_ (hw_summ.mul_right M) hsumm_B
    · exact mul_le_mul_of_nonneg_left (hnone y.1 y.2).le (hw_pos y).le
    · exact mul_lt_mul_of_pos_left (hnone 0 Γ.zero_mem) (hw_pos 0)
  rw [tsum_mul_right] at hlt
  linarith

/-- Subspace wrapper for Lemma 9 (`lem:coset`): if `Γ ≤ E` is a discrete lattice whose real span
is `U = latticeSpan Γ`, `v ∈ U`, `ρ_{1/s}(Γ^*) ≤ 3/2`, and `B : E →ₗ[ℝ] F`, then there exists
`y ∈ Γ` such that `‖B (v + y)‖² ≤ 14 * s² * rectFrobeniusNormSq B`. -/
theorem exists_coset_rep_on_subspace (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    {s : ℝ} (hs : 0 < s)
    (hrho : rhoLattice (1 / s) (dualLattice Γ) ≤ 3 / 2)
    {v : E} (hv : v ∈ latticeSpan Γ) (B : E →ₗ[ℝ] F) :
    ∃ y ∈ Γ, ‖B (v + y)‖ ^ 2 ≤ 14 * s ^ 2 * rectFrobeniusNormSq B := by
  let U := latticeSpan Γ
  let Γ_U : Submodule ℤ U := Γ.comap (U.subtype.restrictScalars ℤ)
  have hΓ_U_disc : DiscreteTopology Γ_U := by
    let ι : Γ_U → Γ := fun x => ⟨x.1.1, x.2⟩
    have hinj : Function.Injective ι := fun a b hab =>
      Subtype.ext (Subtype.ext (congrArg (fun z : Γ => (z : E)) hab))
    have hcont : Continuous ι := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    exact DiscreteTopology.of_continuous_injective hcont hinj
  have hfull : latticeSpan Γ_U = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hmap : Submodule.map U.subtype (latticeSpan Γ_U) = U := by
      unfold latticeSpan
      rw [Submodule.map_span]
      have himg : U.subtype '' (Γ_U : Set U) = (Γ : Set E) := by
        ext z
        simp only [Set.mem_image, SetLike.mem_coe, Submodule.coe_subtype]
        constructor
        · rintro ⟨⟨w, _⟩, hw, rfl⟩; exact hw
        · intro hz; exact ⟨⟨z, Submodule.subset_span hz⟩, hz, rfl⟩
      rw [himg]
      rfl
    have hx_mem : (x : E) ∈ Submodule.map U.subtype (latticeSpan Γ_U) := by rw [hmap]; exact x.2
    rcases hx_mem with ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    rwa [← this]
  have hrho_U : rhoLattice (1 / s) (dualLattice Γ_U) ≤ 3 / 2 := by
    have heq : rhoLattice (1 / s) (dualLattice Γ_U) = rhoLattice (1 / s) (dualLattice Γ) := by
      unfold rhoLattice
      let e : dualLattice Γ_U ≃ dualLattice Γ :=
        { toFun := fun y => ⟨y.1.1, ⟨y.1.2, fun x hx => y.2.2 ⟨x, Submodule.subset_span hx⟩ hx⟩⟩
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, ⟨by rw [hfull]; trivial, fun x hx => y.2.2 x.1 hx⟩⟩
          left_inv := fun y => Subtype.ext (Subtype.ext rfl)
          right_inv := fun y => Subtype.ext rfl }
      rw [← Equiv.tsum_eq e]
      rfl
    rwa [heq]
  -- Apply `exists_coset_rep` inside `U` to `B_U = B ∘ₗ U.subtype`.
  let B_U : U →ₗ[ℝ] F := B.comp U.subtype
  obtain ⟨y, hy, hbound⟩ := exists_coset_rep Γ_U hfull hs hrho_U ⟨v, hv⟩ B_U
  -- Bound `rectFrobeniusNormSq B_U ≤ rectFrobeniusNormSq B`.
  have hfrob_le : rectFrobeniusNormSq B_U ≤ rectFrobeniusNormSq B := by
    let bU := stdOrthonormalBasis ℝ U
    let bUp := stdOrthonormalBasis ℝ Uᗮ
    have hd_add : Module.finrank ℝ U + Module.finrank ℝ Uᗮ = Module.finrank ℝ E :=
      Submodule.finrank_add_finrank_orthogonal U
    let eSum : Fin (Module.finrank ℝ U) ⊕ Fin (Module.finrank ℝ Uᗮ) ≃ Fin (Module.finrank ℝ E) :=
      finSumFinEquiv.trans (Fin.castOrderIso hd_add).toEquiv
    let bFun : Fin (Module.finrank ℝ E) → E := fun idx =>
      match eSum.symm idx with
      | Sum.inl i => (bU i : E)
      | Sum.inr j => (bUp j : E)
    have hb_orth : Orthonormal ℝ bFun := by
      rw [orthonormal_iff_ite]
      intro i j
      dsimp only [bFun]
      cases hi : eSum.symm i with
      | inl i' =>
        cases hj : eSum.symm j with
        | inl j' =>
          have hij : (i = j) ↔ (i' = j') := by
            constructor
            · intro h; subst h; rw [hi] at hj; exact Sum.inl.inj hj
            · intro h; subst h; apply eSum.symm.injective; rw [hi, hj]
          simp only [hij]
          exact orthonormal_iff_ite.mp bU.orthonormal i' j'
        | inr j' =>
          have hne : i ≠ j := by intro h; subst h; rw [hi] at hj; cases hj
          rw [ite_eq_right hne]
          exact (Submodule.mem_orthogonal U _).mp (bUp j').2 _ (bU i').2
      | inr i' =>
        cases hj : eSum.symm j with
        | inl j' =>
          have hne : i ≠ j := by intro h; subst h; rw [hi] at hj; cases hj
          rw [ite_eq_right hne]
          exact (Submodule.mem_orthogonal' U _).mp (bUp i').2 _ (bU j').2
        | inr j' =>
          have hij : (i = j) ↔ (i' = j') := by
            constructor
            · intro h; subst h; rw [hi] at hj; exact Sum.inr.inj hj
            · intro h; subst h; apply eSum.symm.injective; rw [hi, hj]
          simp only [hij]
          exact orthonormal_iff_ite.mp bUp.orthonormal i' j'
    let bE : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E :=
      OrthonormalBasis.mkOfOrthogonalEqBot hb_orth (by
        rw [Submodule.orthogonal_eq_bot_iff]
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hb_orth.linearIndependent, Fintype.card_fin])
    have hb_apply : ∀ idx, bE idx = bFun idx := fun idx => by simp [bE]
    have hb_inl : ∀ i, bE (eSum (Sum.inl i)) = (bU i : E) := fun i => by
      rw [hb_apply]; dsimp only [bFun]; rw [Equiv.symm_apply_apply]
    rw [rectFrobeniusNormSq_eq_sum_orthonormalBasis bU B_U,
      rectFrobeniusNormSq_eq_sum_orthonormalBasis bE B,
      ← Equiv.sum_comp eSum, Fintype.sum_sum_type]
    have hleft : (∑ i : Fin (Module.finrank ℝ U), ‖B_U (bU i)‖ ^ 2) =
        ∑ i : Fin (Module.finrank ℝ U), ‖B (bE (eSum (Sum.inl i)))‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [hb_inl i]; rfl
    rw [hleft]
    linarith [Finset.sum_nonneg (s := Finset.univ)
      (f := fun j : Fin (Module.finrank ℝ Uᗮ) => ‖B (bE (eSum (Sum.inr j)))‖ ^ 2)
      (fun _ _ => sq_nonneg _)]
  refine ⟨y.1, hy, ?_⟩
  have h1 : ‖B (v + y.1)‖ ^ 2 = ‖B_U (⟨v, hv⟩ + y)‖ ^ 2 := rfl
  rw [h1]
  exact hbound.trans (mul_le_mul_of_nonneg_left hfrob_le (by positivity))

end CosetRepresentative

end ShorterSubexpMortality
