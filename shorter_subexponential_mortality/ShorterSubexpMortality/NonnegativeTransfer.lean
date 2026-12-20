module

public import ShorterSubexpMortality.Defs
public import RystsovSubexponentialMortality.NonnegativeReduction

@[expose] public section

/-!
# Nonnegative Matrix Transfer (Corollary 2)

Transfers any rational `shorterExp` (or `annalsExp`) mortality bound to entrywise
nonnegative real matrices by reusing the strongly-connected component reduction
`RystsovSubexponentialMortality.nonneg_mortal_reduces_to_rat_blocks`.
-/

set_option autoImplicit false

namespace ShorterSubexpMortality

open RystsovSubexponentialMortality

/-- **Corollary 2 (`cor:nonnegative`) transfer**:
Any `O(√d · log²(2d))` mortality bound on finite rational matrix monoids transfers
verbatim (with an absolute additive constant) to finite entrywise nonnegative real
matrix monoids. -/
theorem corollary_nonnegative_shorter_of_rat.{u}
    (hrat : ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (_ : 1 ≤ d) {A : Type u}
      (M : A → Matrix (Fin d) (Fin d) ℚ),
      IsMortalMonoid M →
      Real.log (1 + (shortestZeroLen M : ℝ)) ≤ C * shorterExp d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} (_ : 1 ≤ d) {A : Type u}
      (M : A → Matrix (Fin d) (Fin d) ℝ),
      IsNonnegMatrix M → IsMortalMonoid M →
      Real.log (1 + (shortestZeroLen M : ℝ)) ≤ C * shorterExp d := by
  obtain ⟨C, hCpos, hC⟩ := hrat
  refine ⟨C + 2, by linarith, ?_⟩
  intro d hd A M hnn hm
  obtain ⟨m, ds, Ts, hm1, hmd, hds_bd, hTsMortal, hlen⟩ :=
    nonneg_mortal_reduces_to_rat_blocks hd M hnn hm
  have hblock_exp : ∀ k : Fin m,
      1 + (shortestZeroLen (Ts k) : ℝ) ≤ Real.exp (C * shorterExp d) := by
    intro k
    have hlog : Real.log (1 + (shortestZeroLen (Ts k) : ℝ)) ≤ C * shorterExp d := by
      calc
        Real.log (1 + (shortestZeroLen (Ts k) : ℝ)) ≤ C * shorterExp (ds k) :=
          hC (hds_bd k).1 (Ts k) (hTsMortal k)
        _ ≤ C * shorterExp d :=
          mul_le_mul_of_nonneg_left (shorterExp_mono (hds_bd k).1 (hds_bd k).2) hCpos.le
    have hpos : 0 < 1 + (shortestZeroLen (Ts k) : ℝ) := by positivity
    calc
      1 + (shortestZeroLen (Ts k) : ℝ) = Real.exp (Real.log (1 + (shortestZeroLen (Ts k) : ℝ))) :=
        (Real.exp_log hpos).symm
      _ ≤ Real.exp (C * shorterExp d) := Real.exp_le_exp.mpr hlog
  have hsum_le : 1 + (shortestZeroLen M : ℝ) ≤ (d : ℝ) * Real.exp (C * shorterExp d) := by
    have hlen_r : (shortestZeroLen M : ℝ) ≤ ∑ k : Fin m, (shortestZeroLen (Ts k) : ℝ) := by
      exact_mod_cast hlen
    have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hmd_r : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmd
    calc
      1 + (shortestZeroLen M : ℝ) ≤ (m : ℝ) + ∑ k : Fin m, (shortestZeroLen (Ts k) : ℝ) := by
        linarith
      _ = ∑ k : Fin m, (1 + (shortestZeroLen (Ts k) : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      _ ≤ ∑ _k : Fin m, Real.exp (C * shorterExp d) :=
        Finset.sum_le_sum fun k _ => hblock_exp k
      _ = (m : ℝ) * Real.exp (C * shorterExp d) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ (d : ℝ) * Real.exp (C * shorterExp d) :=
        mul_le_mul_of_nonneg_right hmd_r (Real.exp_pos _).le
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega : d ≠ 0)
  have hlog_d : Real.log (d : ℝ) ≤ logDim d := by
    unfold logDim
    exact Real.log_le_log hd_pos (by linarith)
  have hlog_le : Real.log (1 + (shortestZeroLen M : ℝ)) ≤
      Real.log (d : ℝ) + C * shorterExp d := by
    calc
      Real.log (1 + (shortestZeroLen M : ℝ))
          ≤ Real.log ((d : ℝ) * Real.exp (C * shorterExp d)) :=
        Real.log_le_log (by positivity) hsum_le
      _ = Real.log (d : ℝ) + C * shorterExp d := by
        rw [Real.log_mul hd_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hL : logDim d ≤ 2 * shorterExp d := logDim_le_two_mul_shorterExp hd
  linarith

end ShorterSubexpMortality
