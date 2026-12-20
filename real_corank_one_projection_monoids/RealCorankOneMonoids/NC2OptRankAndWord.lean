module

public import RealCorankOneMonoids.NC2ComponentWords

@[expose] public section

set_option autoImplicit false

open scoped Matrix

namespace RealCorankOneMonoids

/-! ### Stage 5: Full Section 5 Schema Circuit (`schemaOptCompSC`, `schemaOptPrefixSC`, `schemaOptRankAndWordSC`) -/

@[reducible] def optNi (d m B : ℕ) : ℕ :=
  m * d * d * (2 * B + 1)

@[reducible] def optWInt (d B : ℕ) : ℕ :=
  d * d * B + B + 5

@[reducible] def optWT (d B : ℕ) : ℕ :=
  2 * optWInt d B + Nat.log 2 (d + 1) + 2

@[reducible] def optTNumOff (d m B : ℕ) : ℕ :=
  m + d * m * optWInt d B + m * d * optWInt d B

@[reducible] def optContactOff (d m B : ℕ) : ℕ :=
  optTNumOff d m B + m * m * optWT d B + m * m * optWT d B

@[reducible] def optPrepOut (d m B : ℕ) : ℕ :=
  optContactOff d m B + m * m

@[reducible] def optWOut (N : ℕ) : ℕ :=
  Nat.log 2 (N + 2) + 1

@[reducible] def optWSum (N : ℕ) : ℕ :=
  2 * optWOut N + 4

@[reducible] def optCWStride (N m : ℕ) : ℕ :=
  optWSum N + m * optWSum N

@[reducible] def schemaOptCompOut (N m : ℕ) : ℕ :=
  m + m * optWSum N + m * optCWStride N m

@[reducible] def schemaOptPfxOut (N m : ℕ) : ℕ :=
  optWSum N + optWSum N + m * optWSum N + m * optCWStride N m

/-! #### Stage 5 Logspace, Bit-Width, and Reachability Helpers -/

private lemma ls_optNi {k : ℕ} {d m B : ℕ → (Fin k → ℕ) → ℕ}
    (hd : IsLogspaceComputableFn k d) (hm : IsLogspaceComputableFn k m)
    (hB : IsLogspaceComputableFn k B) :
    IsLogspaceComputableFn k (fun n p => optNi (d n p) (m n p) (B n p)) :=
  ls_mul (ls_mul (ls_mul hm hd) hd) (ls_add (ls_mul (ls_const 2) hB) (ls_const 1))

private lemma ls_optWInt {k : ℕ} {d B : ℕ → (Fin k → ℕ) → ℕ}
    (hd : IsLogspaceComputableFn k d) (hB : IsLogspaceComputableFn k B) :
    IsLogspaceComputableFn k (fun n p => optWInt (d n p) (B n p)) :=
  ls_add (ls_add (ls_mul (ls_mul hd hd) hB) hB) (ls_const 5)

private lemma ls_optWT {k : ℕ} {d B : ℕ → (Fin k → ℕ) → ℕ}
    (hd : IsLogspaceComputableFn k d) (hB : IsLogspaceComputableFn k B) :
    IsLogspaceComputableFn k (fun n p => optWT (d n p) (B n p)) :=
  ls_add (ls_add (ls_mul (ls_const 2) (ls_optWInt hd hB)) (ls_log2 (ls_add hd (ls_const 1)))) (ls_const 2)

private lemma ls_optTNumOff {k : ℕ} {d m B : ℕ → (Fin k → ℕ) → ℕ}
    (hd : IsLogspaceComputableFn k d) (hm : IsLogspaceComputableFn k m)
    (hB : IsLogspaceComputableFn k B) :
    IsLogspaceComputableFn k (fun n p => optTNumOff (d n p) (m n p) (B n p)) :=
  ls_add (ls_add hm (ls_mul (ls_mul hd hm) (ls_optWInt hd hB)))
    (ls_mul (ls_mul hm hd) (ls_optWInt hd hB))

private lemma ls_optContactOff {k : ℕ} {d m B : ℕ → (Fin k → ℕ) → ℕ}
    (hd : IsLogspaceComputableFn k d) (hm : IsLogspaceComputableFn k m)
    (hB : IsLogspaceComputableFn k B) :
    IsLogspaceComputableFn k (fun n p => optContactOff (d n p) (m n p) (B n p)) :=
  ls_add (ls_add (ls_optTNumOff hd hm hB) (ls_mul (ls_mul hm hm) (ls_optWT hd hB)))
    (ls_mul (ls_mul hm hm) (ls_optWT hd hB))

private lemma ls_optPrepOut {k : ℕ} {d m B : ℕ → (Fin k → ℕ) → ℕ}
    (hd : IsLogspaceComputableFn k d) (hm : IsLogspaceComputableFn k m)
    (hB : IsLogspaceComputableFn k B) :
    IsLogspaceComputableFn k (fun n p => optPrepOut (d n p) (m n p) (B n p)) :=
  ls_add (ls_optContactOff hd hm hB) (ls_mul hm hm)

private lemma ls_optWOut {k : ℕ} {N : ℕ → (Fin k → ℕ) → ℕ}
    (hN : IsLogspaceComputableFn k N) :
    IsLogspaceComputableFn k (fun n p => optWOut (N n p)) :=
  ls_add (ls_log2 (ls_add hN (ls_const 2))) (ls_const 1)

private lemma ls_optWSum {k : ℕ} {N : ℕ → (Fin k → ℕ) → ℕ}
    (hN : IsLogspaceComputableFn k N) :
    IsLogspaceComputableFn k (fun n p => optWSum (N n p)) :=
  ls_add (ls_mul (ls_const 2) (ls_optWOut hN)) (ls_const 4)

private lemma ls_optCWStride {k : ℕ} {N m : ℕ → (Fin k → ℕ) → ℕ}
    (hN : IsLogspaceComputableFn k N) (hm : IsLogspaceComputableFn k m) :
    IsLogspaceComputableFn k (fun n p => optCWStride (N n p) (m n p)) :=
  ls_add (ls_optWSum hN) (ls_mul hm (ls_optWSum hN))

private lemma ls_schemaOptCompOut {k : ℕ} {N m : ℕ → (Fin k → ℕ) → ℕ}
    (hN : IsLogspaceComputableFn k N) (hm : IsLogspaceComputableFn k m) :
    IsLogspaceComputableFn k (fun n p => schemaOptCompOut (N n p) (m n p)) :=
  ls_add (ls_add hm (ls_mul hm (ls_optWSum hN))) (ls_mul hm (ls_optCWStride hN hm))

private lemma ls_schemaOptPfxOut {k : ℕ} {N m : ℕ → (Fin k → ℕ) → ℕ}
    (hN : IsLogspaceComputableFn k N) (hm : IsLogspaceComputableFn k m) :
    IsLogspaceComputableFn k (fun n p => schemaOptPfxOut (N n p) (m n p)) :=
  ls_add (ls_add (ls_add (ls_optWSum hN) (ls_optWSum hN)) (ls_mul hm (ls_optWSum hN)))
    (ls_mul hm (ls_optCWStride hN hm))

private lemma log2_le_mul_of_le_pow {x a k : ℕ} (ha : 2 ≤ a) (hk : 1 ≤ k) (hx : x ≤ a ^ k) :
    Nat.log 2 x ≤ 2 * k * Nat.log 2 a := by
  have hlt : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by decide) a
  have hpow : x < 2 ^ (k * (Nat.log 2 a + 1)) := by
    rw [mul_comm, pow_mul]
    exact lt_of_le_of_lt hx (Nat.pow_lt_pow_left hlt (by omega))
  have hlog : Nat.log 2 x ≤ k * (Nat.log 2 a + 1) := by
    by_cases hx0 : x = 0
    · subst hx0; simp
    · exact Nat.le_of_lt (Nat.log_lt_of_lt_pow hx0 hpow)
  have hlog_ge1 : 1 ≤ Nat.log 2 a := Nat.le_log_of_pow_le (by decide) (by simpa using ha)
  nlinarith

private lemma optWOut_bounds (N : ℕ) :
    N + 2 < 2 ^ optWOut N ∧
    3 < 2 ^ optWOut N ∧
    optWOut N ≤ N + 3 ∧
    optWSum N ≤ 2 * N + 10 ∧
    1 ≤ optWSum N ∧
    optWOut N ≤ optWSum N ∧
    ∀ m ≤ N, m * m + m < 2 ^ (optWSum N - 1) ∧ m < 2 ^ optWOut N ∧ m < 2 ^ optWSum N := by
  have hlt : N + 2 < 2 ^ optWOut N := Nat.lt_pow_succ_log_self (by decide) (N + 2)
  have hlog_ge1 : 1 ≤ Nat.log 2 (N + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have h3 : 3 < 2 ^ optWOut N := by
    have hpow4 : 2 ^ 2 ≤ 2 ^ optWOut N := Nat.pow_le_pow_right (by decide) (by dsimp only [optWOut]; omega)
    omega
  have hle_out : optWOut N ≤ N + 3 := by
    have := Nat.log_le_self 2 (N + 2)
    dsimp only [optWOut]; omega
  have hle_sum : optWSum N ≤ 2 * N + 10 := by dsimp only [optWSum]; omega
  refine ⟨hlt, h3, hle_out, hle_sum, by dsimp only [optWSum]; omega, by dsimp only [optWSum]; omega, fun m hm => ?_⟩
  have hm_out : m < 2 ^ optWOut N := by omega
  have hpow_sub : 2 ^ (optWSum N - 1) = 8 * (2 ^ optWOut N) ^ 2 := by
    have h1 : optWSum N - 1 = 2 * optWOut N + 3 := by dsimp only [optWSum]; omega
    rw [h1, pow_add, show 2 ^ (2 * optWOut N) = (2 ^ optWOut N) ^ 2 by rw [mul_comm, pow_mul]]
    ring
  have hsq : m * m + m < 2 ^ (optWSum N - 1) := by
    rw [hpow_sub]; nlinarith
  have hm_sum : m < 2 ^ optWSum N := by
    have hpow_le : 2 ^ (optWSum N - 1) ≤ 2 ^ optWSum N := Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith
  exact ⟨hsq, hm_out, hm_sum⟩

private lemma optWT_le_poly (d B N : ℕ) (hd : d ≤ N) (hB : B ≤ N) :
    optWT d B ≤ 2 * N ^ 3 + 3 * N + 15 := by
  have hlog : Nat.log 2 (d + 1) ≤ d + 1 := Nat.log_le_self 2 (d + 1)
  have hdd : d * d ≤ N * N := Nat.mul_le_mul hd hd
  have hddb : d * d * B ≤ N ^ 3 := by
    calc d * d * B ≤ N * N * N := Nat.mul_le_mul hdd hB
      _ = N ^ 3 := by ring
  dsimp only [optWT, optWInt]
  omega

private lemma contactReach_notId_of_notId {d m : ℕ} [NeZero d]
    (P : Fin m → Matrix (Fin d) (Fin d) ℚ) (i j : Fin m)
    (hi : isIdMat (P i) = false) (hr : contactReach P i j = true) :
    isIdMat (P j) = false := by
  have hd := (boolMatPow_reach_iff_diReach (contactArc P) i j).mp hr
  cases hd with
  | refl => exact hi
  | tail _ hab =>
    simp only [contactArc, Bool.and_eq_true, Bool.not_eq_true'] at hab
    exact hab.1.2

private lemma sameSCC_row_eq {d m : ℕ} [NeZero d]
    (P : Fin m → Matrix (Fin d) (Fin d) ℚ) (i j : Fin m) (hi : isIdMat (P i) = false) :
    ((!isIdMat (P i)) && (!isIdMat (P j)) && contactReach P i j && contactReach P j i) = sameSCC P i j := by
  dsimp only [sameSCC]
  rw [hi, Bool.not_false, Bool.true_and]
  cases h1 : contactReach P i j
  · simp
  · have hj := contactReach_notId_of_notId P i j hi h1
    simp [hj]

/-! #### Stage 5A: `schemaOptCompSC` (ClearDenom + SCC + `predCount` + Per-SCC Words) -/

def optReachSC (d m B : ℕ) : SC (optNi d m B) ((m + 1) * (m * m)) :=
  scPipe (clearDenomStageSC d m B)
    (scOf (boolMatPowBatchCircuit m)
      (boolMatPowBatchCircuit_numInputs m) (boolMatPowBatchCircuit_numOutputs m))
    fun i => ⟨optContactOff d m B + i.1, by dsimp only [optContactOff, optTNumOff, optWT, optWInt]; omega⟩

def optSCCBaseSC (d m B : ℕ) : SC (optNi d m B) (optPrepOut d m B + (m + 1) * (m * m)) :=
  scShare (clearDenomStageSC d m B) (optReachSC d m B)

def optSameSCCEntrySC (d m B : ℕ) (hm0 : m ≠ 0) (ij : Fin (m * m)) :
    SC (optNi d m B) 1 :=
  let i := ij.1 / m
  let j := ij.1 % m
  have hi : i < m := div_lt_of_lt_mul_left ij.2
  have hj : j < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)
  let sccBase := optSCCBaseSC d m B
  let rClosOff := optPrepOut d m B + m * (m * m)
  let not1SC := scOf (bitwiseNotCircuit 1)
    (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1)
  let and4SC := scOf (balancedBoolTreeCircuit 4 false)
    (balancedBoolTreeCircuit_numInputs 4 false) (balancedBoolTreeCircuit_numOutputs 4 false)
  let notI := scPipeDirect (scPipe sccBase (scWire 1 1 id) fun _ =>
    ⟨i, by dsimp only [optPrepOut, optContactOff, optTNumOff]; omega⟩) not1SC
  let notJ := scPipeDirect (scPipe sccBase (scWire 1 1 id) fun _ =>
    ⟨j, by dsimp only [optPrepOut, optContactOff, optTNumOff]; omega⟩) not1SC
  let rIJ := scPipe sccBase (scWire 1 1 id) fun _ =>
    have hProd := mul_add_lt_mul_left hi hj
    have hAdd : m * (m * m) + m * m = (m + 1) * (m * m) := by ring
    ⟨rClosOff + i * m + j, by dsimp only [rClosOff]; omega⟩
  let rJI := scPipe sccBase (scWire 1 1 id) fun _ =>
    have hProd := mul_add_lt_mul_left hj hi
    have hAdd : m * (m * m) + m * m = (m + 1) * (m * m) := by ring
    ⟨rClosOff + j * m + i, by dsimp only [rClosOff]; omega⟩
  scPipeDirect (scShare notI (scShare notJ (scShare rIJ rJI))) and4SC

def optSameSCCSC (d m B : ℕ) (hm0 : m ≠ 0) : SC (optNi d m B) (m * m) :=
  scCastOut (mul_one (m * m)) (scArray (optNi d m B) 1 (m * m) (optSameSCCEntrySC d m B hm0))

def optIsRepEntrySC (d m B : ℕ) (hm0 : m ≠ 0) (r : Fin m) : SC (optNi d m B) 1 :=
  let row := scPipe (optSameSCCSC d m B hm0) (scWire m m id) fun j =>
    ⟨r.1 * m + j.1, mul_add_lt_mul_left r.2 j.2⟩
  let prioMSC := scOf (priorityFirstCircuit m)
    (priorityFirstCircuit_numInputs m) (priorityFirstCircuit_numOutputs m)
  scPipe (scPipeDirect row prioMSC) (scWire 1 1 id) fun _ => r

def optIsRepSC (d m B : ℕ) (hm0 : m ≠ 0) : SC (optNi d m B) m :=
  scCastOut (mul_one m) (scArray (optNi d m B) 1 m (optIsRepEntrySC d m B hm0))

def optPredCountEntrySC (N d m B : ℕ) (r : Fin m) : SC (optNi d m B) (optWSum N) :=
  let popSC := scOf (popcountCircuit m (optWSum N))
    (popcountCircuit_numInputs m (optWSum N)) (popcountCircuit_numOutputs m (optWSum N))
  scPipe (optSCCBaseSC d m B) popSC fun x =>
    have hProd := mul_add_lt_mul_left x.2 r.2
    have hAdd : m * (m * m) + m * m = (m + 1) * (m * m) := by ring
    ⟨optPrepOut d m B + m * (m * m) + x.1 * m + r.1, by omega⟩

def optPredCountSC (N d m B : ℕ) : SC (optNi d m B) (m * optWSum N) :=
  scArray (optNi d m B) (optWSum N) m (optPredCountEntrySC N d m B)

def optCompWordRawRSC (N d m B : ℕ) (hm0 : m ≠ 0) (r : Fin m) :
    SC (optNi d m B) (optCWStride N m) :=
  let psPair := scShare (clearDenomStageSC d m B) (optSameSCCSC d m B hm0)
  scPipe psPair (componentWordSC m (optWT d B) (optWSum N)) fun b =>
    if hb : b.1 < m then ⟨b.1, by omega⟩
    else if hb2 : b.1 < m + m * m * optWT d B then
      ⟨optTNumOff d m B + (b.1 - m), by dsimp only [optTNumOff, optWT, optWInt] at *; omega⟩
    else
      let j := b.1 - (m + m * m * optWT d B)
      have hj : j < m := by
        have hb2' := b.2
        dsimp only [j, compNi, optWT, optWInt] at *
        omega
      have hProd := mul_add_lt_mul_left r.2 hj
      ⟨optPrepOut d m B + r.1 * m + j, by dsimp only [optPrepOut, optContactOff, optTNumOff, optWT, optWInt] at *; omega⟩

def optCompWordRSC (N d m B : ℕ) (hm0 : m ≠ 0) (r : Fin m) :
    SC (optNi d m B) (optCWStride N m) :=
  let maskWSC := scOf (maskCircuit (optCWStride N m))
    (maskCircuit_numInputs (optCWStride N m)) (maskCircuit_numOutputs (optCWStride N m))
  scPipe (scShare (optIsRepSC d m B hm0) (optCompWordRawRSC N d m B hm0 r)) maskWSC fun b =>
    if hb0 : b.1 = 0 then ⟨r.1, by have := r.2; omega⟩
    else ⟨m + (b.1 - 1), by have := b.2; omega⟩

def optCompWordsSC (N d m B : ℕ) (hm0 : m ≠ 0) :
    SC (optNi d m B) (m * optCWStride N m) :=
  scArray (optNi d m B) (optCWStride N m) m (optCompWordRSC N d m B hm0)

def schemaOptCompSC (N d m B : ℕ) (hm0 : m ≠ 0) (_hd0 : d ≠ 0) (_hb0 : B ≠ 0) :
    SC (optNi d m B) (schemaOptCompOut N m) :=
  scShare (scShare (optIsRepSC d m B hm0) (optPredCountSC N d m B)) (optCompWordsSC N d m B hm0)

private def schemaOptCompCircuit (N d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) :
    BoolCircuit :=
  (schemaOptCompSC N d m B hm0 hd0 hb0).c

@[simp] private lemma schemaOptCompCircuit_numInputs (N d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0)
    (hb0 : B ≠ 0) :
    (schemaOptCompCircuit N d m B hm0 hd0 hb0).numInputs = m * d * d * (2 * B + 1) :=
  (schemaOptCompSC N d m B hm0 hd0 hb0).hIn

@[simp] private lemma schemaOptCompCircuit_numOutputs (N d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0)
    (hb0 : B ≠ 0) :
    (schemaOptCompCircuit N d m B hm0 hd0 hb0).numOutputs = schemaOptCompOut N m :=
  (schemaOptCompSC N d m B hm0 hd0 hb0).hOut

private lemma optReachSC_size :
    ∃ p : Polynomial ℕ, ∀ N d m B, d ≤ N → m ≤ N → B ≤ N →
      (optReachSC d m B).c.size ≤ p.eval N := by
  obtain ⟨pcd, hpcd⟩ := clearDenomStageCircuit_correct_and_uniform.2.2.1
  obtain ⟨pb, hpb⟩ := boolMatPowBatchCircuit_correct_and_uniform.2.2.1
  refine ⟨pcd.comp (Polynomial.C 3 * Polynomial.X) + pb + Polynomial.C 10, fun N d m B hd hm hB => ?_⟩
  dsimp only [optReachSC]
  have h1 : (clearDenomStageSC d m B).c.size ≤ pcd.eval (3 * N) :=
    le_trans (hpcd d m B) (nat_poly_eval_mono pcd (by omega))
  have h2 : (boolMatPowBatchCircuit m).size ≤ pb.eval N :=
    le_trans (hpb m) (nat_poly_eval_mono pb hm)
  simp only [scPipe_size, scOf, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C]
  omega

private lemma optReachSC_depth :
    ∃ c : ℕ, ∀ N d m B, d ≤ N → m ≤ N → B ≤ N →
      (optReachSC d m B).c.circuitDepth ≤ c * (Nat.log 2 (N + 2)) ^ 2 := by
  obtain ⟨ccd, hccd⟩ := clearDenomStageCircuit_correct_and_uniform.2.2.2
  obtain ⟨cb, hcb⟩ := boolMatPowBatchCircuit_correct_and_uniform.2.2.2
  refine ⟨36 * ccd + cb + 2, fun N d m B hd hm hB => ?_⟩
  dsimp only [optReachSC]
  have hlog1 : 1 ≤ Nat.log 2 (N + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : Nat.log 2 (N + 2) ≤ (Nat.log 2 (N + 2)) ^ 2 := by nlinarith
  have hdmb : d * m * B + d + m + B + 2 ≤ (N + 2) ^ 3 := by
    have h1 : d * m * B ≤ N * N * N := Nat.mul_le_mul (Nat.mul_le_mul hd hm) hB
    nlinarith
  have hlogCD : Nat.log 2 (d * m * B + d + m + B + 2) ≤ 6 * Nat.log 2 (N + 2) :=
    log2_le_mul_of_le_pow (by omega) (by omega) hdmb
  have hlogCD_sq : (Nat.log 2 (d * m * B + d + m + B + 2)) ^ 2 ≤ 36 * (Nat.log 2 (N + 2)) ^ 2 := by
    have := Nat.mul_le_mul hlogCD hlogCD; nlinarith
  have hcd : (clearDenomStageSC d m B).c.circuitDepth ≤ ccd * (36 * (Nat.log 2 (N + 2)) ^ 2) :=
    le_trans (hccd d m B) (Nat.mul_le_mul_left ccd hlogCD_sq)
  have hlogM : Nat.log 2 (m + 2) ≤ Nat.log 2 (N + 2) := Nat.log_mono_right (by omega)
  have hb := le_trans (hcb m) (Nat.mul_le_mul_left cb (Nat.pow_le_pow_left hlogM 2))
  refine le_trans (scPipe_depth _ _ _) ?_
  simp only [scOf]; nlinarith

private lemma optSCCBaseSC_size :
    ∃ p : Polynomial ℕ, ∀ N d m B, d ≤ N → m ≤ N → B ≤ N →
      (optSCCBaseSC d m B).c.size ≤ p.eval N := by
  obtain ⟨pcd, hpcd⟩ := clearDenomStageCircuit_correct_and_uniform.2.2.1
  obtain ⟨pr, hpr⟩ := optReachSC_size
  refine ⟨pcd.comp (Polynomial.C 3 * Polynomial.X) + pr + Polynomial.C 2, fun N d m B hd hm hB => ?_⟩
  dsimp only [optSCCBaseSC]
  have h1 : (clearDenomStageSC d m B).c.size ≤ pcd.eval (3 * N) :=
    le_trans (hpcd d m B) (nat_poly_eval_mono pcd (by omega : d + m + B ≤ 3 * N))
  have h2 := hpr N d m B hd hm hB
  simp only [scShare_size, Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C]
  omega

private lemma optSCCBaseSC_depth :
    ∃ c : ℕ, ∀ N d m B, d ≤ N → m ≤ N → B ≤ N →
      (optSCCBaseSC d m B).c.circuitDepth ≤ c * (Nat.log 2 (N + 2)) ^ 2 := by
  obtain ⟨ccd, hccd⟩ := clearDenomStageCircuit_correct_and_uniform.2.2.2
  obtain ⟨cr, hcr⟩ := optReachSC_depth
  refine ⟨36 * ccd + cr + 1, fun N d m B hd hm hB => ?_⟩
  dsimp only [optSCCBaseSC]
  have hdmb : d * m * B + d + m + B + 2 ≤ (N + 2) ^ 3 := by
    have h1 : d * m * B ≤ N * N * N := Nat.mul_le_mul (Nat.mul_le_mul hd hm) hB
    nlinarith
  have hlogCD : Nat.log 2 (d * m * B + d + m + B + 2) ≤ 6 * Nat.log 2 (N + 2) :=
    log2_le_mul_of_le_pow (by omega) (by omega) hdmb
  have hlogCD_sq : (Nat.log 2 (d * m * B + d + m + B + 2)) ^ 2 ≤ 36 * (Nat.log 2 (N + 2)) ^ 2 := by
    have := Nat.mul_le_mul hlogCD hlogCD; nlinarith
  have hcd : (clearDenomStageSC d m B).c.circuitDepth ≤ ccd * (36 * (Nat.log 2 (N + 2)) ^ 2) :=
    le_trans (hccd d m B) (Nat.mul_le_mul_left ccd hlogCD_sq)
  have hr := hcr N d m B hd hm hB
  exact le_trans (scShare_depth _ _) (max_le (by nlinarith) (by nlinarith))

private lemma optSameSCCSC_size :
    ∃ p : Polynomial ℕ, ∀ N d m B (hm0 : m ≠ 0), d ≤ N → m ≤ N → B ≤ N →
      (optSameSCCSC d m B hm0).c.size ≤ p.eval N := by
  obtain ⟨pb, hpb⟩ := optSCCBaseSC_size
  refine ⟨Polynomial.X ^ 2 * (Polynomial.C 4 * pb + Polynomial.C 41) + Polynomial.C 10,
    fun N d m B hm0 hd hm hB => ?_⟩
  dsimp only [optSameSCCSC]
  rw [scCastOut_size]
  have hbase := hpb N d m B hd hm hB
  have hnot := bitwiseNotCircuit_size 1
  have hand := balancedBoolTreeCircuit_size 4 false
  have harr := scArray_size_le (optNi d m B) 1 (m * m) (optSameSCCEntrySC d m B hm0)
    (4 * pb.eval N + 40) fun ij => by
      dsimp only [optSameSCCEntrySC]
      simp only [scPipeDirect_size, scShare_size, scPipe_size, scWire_size, scOf]
      omega
  have hmm : m * m ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul hm hm
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  exact le_trans harr (by nlinarith)

private lemma optSameSCCSC_depth :
    ∃ c : ℕ, ∀ N d m B (hm0 : m ≠ 0), d ≤ N → m ≤ N → B ≤ N →
      (optSameSCCSC d m B hm0).c.circuitDepth ≤ c * (Nat.log 2 (N + 2)) ^ 2 := by
  obtain ⟨cb, hcb⟩ := optSCCBaseSC_depth
  refine ⟨cb + 20, fun N d m B hm0 hd hm hB => ?_⟩
  dsimp only [optSameSCCSC]
  rw [scCastOut_depth]
  have hlog1 : 1 ≤ Nat.log 2 (N + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : Nat.log 2 (N + 2) ≤ (Nat.log 2 (N + 2)) ^ 2 := by nlinarith
  have hbase := hcb N d m B hd hm hB
  have hnot := bitwiseNotCircuit_circuitDepth 1
  have hand := balancedBoolTreeCircuit_circuitDepth 4 false
  have hlog5 : Nat.log 2 (4 + 1) ≤ 3 := by decide
  refine scArray_depth_le (optNi d m B) 1 (m * m) (optSameSCCEntrySC d m B hm0) _ fun ij => ?_
  dsimp only [optSameSCCEntrySC]
  refine le_trans (scPipeDirect_depth _ _) ?_
  have hnot_d : ∀ (w : Fin 1 → Fin (optPrepOut d m B + (m + 1) * (m * m))),
      (scPipeDirect (scPipe (optSCCBaseSC d m B) (scWire 1 1 id) w)
        (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))).c.circuitDepth ≤
      (cb + 4) * (Nat.log 2 (N + 2)) ^ 2 := fun w => by
    refine le_trans (scPipeDirect_depth _ _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipe_depth _ _ _) 1) _) ?_
    rw [scWire_depth]; simp only [scOf]; nlinarith
  have hw_d : ∀ (w : Fin 1 → Fin (optPrepOut d m B + (m + 1) * (m * m))),
      (scPipe (optSCCBaseSC d m B) (scWire 1 1 id) w).c.circuitDepth ≤
      (cb + 4) * (Nat.log 2 (N + 2)) ^ 2 := fun w => by
    refine le_trans (scPipe_depth _ _ _) ?_
    rw [scWire_depth]; nlinarith
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (le_trans (scShare_depth _ _) (max_le (hnot_d _)
      (le_trans (scShare_depth _ _) (max_le (hnot_d _)
        (le_trans (scShare_depth _ _) (max_le (hw_d _) (hw_d _))))))) 1) _) ?_
  simp only [scOf]; nlinarith

private lemma optIsRepSC_size :
    ∃ p : Polynomial ℕ, ∀ N d m B (hm0 : m ≠ 0), d ≤ N → m ≤ N → B ≤ N →
      (optIsRepSC d m B hm0).c.size ≤ p.eval N := by
  obtain ⟨ps, hps⟩ := optSameSCCSC_size
  refine ⟨Polynomial.X * (ps + Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 12 * Polynomial.X + Polynomial.C 12) +
      Polynomial.C 5,
    fun N d m B hm0 hd hm hB => ?_⟩
  dsimp only [optIsRepSC]
  rw [scCastOut_size]
  have hs := hps N d m B hm0 hd hm hB
  have hp : (priorityFirstCircuit m).size ≤ 6 * N ^ 2 + 10 * N := by
    have h0 := priorityFirstCircuit_size m
    have hmm : m * m ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul hm hm
    nlinarith
  have harr := scArray_size_le (optNi d m B) 1 m (optIsRepEntrySC d m B hm0)
    (ps.eval N + 6 * N ^ 2 + 12 * N + 11) fun r => by
      dsimp only [optIsRepEntrySC]
      simp only [scPipe_size, scPipeDirect_size, scWire_size, scOf]
      omega
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  exact le_trans harr (by nlinarith)

private lemma optIsRepSC_depth :
    ∃ c : ℕ, ∀ N d m B (hm0 : m ≠ 0), d ≤ N → m ≤ N → B ≤ N →
      (optIsRepSC d m B hm0).c.circuitDepth ≤ c * (Nat.log 2 (N + 2)) ^ 2 := by
  obtain ⟨cs, hcs⟩ := optSameSCCSC_depth
  refine ⟨cs + 12, fun N d m B hm0 hd hm hB => ?_⟩
  dsimp only [optIsRepSC]
  rw [scCastOut_depth]
  have hlog1 : 1 ≤ Nat.log 2 (N + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : Nat.log 2 (N + 2) ≤ (Nat.log 2 (N + 2)) ^ 2 := by nlinarith
  have hs := hcs N d m B hm0 hd hm hB
  have hlogM : Nat.log 2 (m + 1) ≤ Nat.log 2 (N + 2) := Nat.log_mono_right (by omega)
  have hp := priorityFirstCircuit_circuitDepth m
  refine scArray_depth_le (optNi d m B) 1 m (optIsRepEntrySC d m B hm0) _ fun r => ?_
  dsimp only [optIsRepEntrySC]
  refine le_trans (scPipe_depth _ _ _) ?_
  rw [scWire_depth]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipeDirect_depth _ _) 1) 0) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right (scPipe_depth _ _ _) 1) _) 1) 0) ?_
  rw [scWire_depth]; simp only [scOf]; nlinarith

private lemma optPredCountSC_size :
    ∃ p : Polynomial ℕ, ∀ N d m B, d ≤ N → m ≤ N → B ≤ N →
      (optPredCountSC N d m B).c.size ≤ p.eval N := by
  obtain ⟨pb, hpb⟩ := optSCCBaseSC_size
  obtain ⟨pp, hpp⟩ := popcountCircuit_size
  refine ⟨Polynomial.X * (pb + pp.comp (Polynomial.C 3 * Polynomial.X + Polynomial.C 10) + Polynomial.C 11) +
    Polynomial.C 5, fun N d m B hd hm hB => ?_⟩
  dsimp only [optPredCountSC]
  have hb := hpb N d m B hd hm hB
  have hw := (optWOut_bounds N).2.2.2.1
  have hp : (popcountCircuit m (optWSum N)).size ≤ pp.eval (3 * N + 10) :=
    le_trans (hpp m (optWSum N)) (nat_poly_eval_mono pp (by omega))
  have harr := scArray_size_le (optNi d m B) (optWSum N) m (optPredCountEntrySC N d m B)
    (pb.eval N + pp.eval (3 * N + 10) + 10) fun r => by
      dsimp only [optPredCountEntrySC]
      simp only [scPipe_size, scOf]; omega
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_X, Polynomial.eval_C]
  exact le_trans harr (by nlinarith)

private lemma optPredCountSC_depth :
    ∃ c : ℕ, ∀ N d m B, d ≤ N → m ≤ N → B ≤ N →
      (optPredCountSC N d m B).c.circuitDepth ≤ c * (Nat.log 2 (N + 2)) ^ 2 := by
  obtain ⟨cb, hcb⟩ := optSCCBaseSC_depth
  obtain ⟨cp, hcp⟩ := popcountCircuit_circuitDepth
  refine ⟨cb + 2 * cp + 10, fun N d m B hd hm hB => ?_⟩
  dsimp only [optPredCountSC]
  have hlog1 : 1 ≤ Nat.log 2 (N + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : Nat.log 2 (N + 2) ≤ (Nat.log 2 (N + 2)) ^ 2 := by nlinarith
  have hb := hcb N d m B hd hm hB
  have hlogM4 : Nat.log 2 (m + 4) ≤ 2 * Nat.log 2 (N + 2) := by
    have hlt2 : m + 4 ≤ 2 * (N + 2) := by omega
    have hlog2 : Nat.log 2 (m + 4) ≤ Nat.log 2 (2 * (N + 2)) := Nat.log_mono_right hlt2
    rw [mul_comm, Nat.log_mul_base (by decide) (by omega)] at hlog2
    omega
  have hp := le_trans (hcp m (optWSum N)) (Nat.add_le_add_right (Nat.mul_le_mul_left cp hlogM4) 3)
  refine scArray_depth_le (optNi d m B) (optWSum N) m (optPredCountEntrySC N d m B) _ fun r => ?_
  dsimp only [optPredCountEntrySC]
  refine le_trans (scPipe_depth _ _ _) ?_
  simp only [scOf]; nlinarith

private lemma optCompWordsSC_size :
    ∃ p : Polynomial ℕ, ∀ N d m B (hm0 : m ≠ 0), d ≤ N → m ≤ N → B ≤ N →
      (optCompWordsSC N d m B hm0).c.size ≤ p.eval N := by
  obtain ⟨pcd, hpcd⟩ := clearDenomStageCircuit_correct_and_uniform.2.2.1
  obtain ⟨ps, hps⟩ := optSameSCCSC_size
  obtain ⟨pir, hpir⟩ := optIsRepSC_size
  obtain ⟨pcw, hpcw⟩ := componentWordCircuit_size
  let qArg : Polynomial ℕ := Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 6 * Polynomial.X + Polynomial.C 25
  refine ⟨Polynomial.X * (pir + pcd.comp (Polynomial.C 3 * Polynomial.X) + ps + pcw.comp qArg +
      Polynomial.C 12 * Polynomial.X ^ 2 + Polynomial.C 72 * Polynomial.X + Polynomial.C 61) + Polynomial.C 10,
    fun N d m B hm0 hd hm hB => ?_⟩
  dsimp only [optCompWordsSC]
  have h1 : (clearDenomStageSC d m B).c.size ≤ pcd.eval (3 * N) :=
    le_trans (hpcd d m B) (nat_poly_eval_mono pcd (by omega : d + m + B ≤ 3 * N))
  have h2 := hps N d m B hm0 hd hm hB
  have h3 := hpir N d m B hm0 hd hm hB
  have hwt := optWT_le_poly d B N hd hB
  have hws := (optWOut_bounds N).2.2.2.1
  have harg : m + optWT d B + optWSum N ≤ qArg.eval N := by
    dsimp only [qArg]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    omega
  have h4 : (componentWordSC m (optWT d B) (optWSum N)).c.size ≤ pcw.eval (qArg.eval N) :=
    le_trans (hpcw m (optWT d B) (optWSum N)) (nat_poly_eval_mono pcw harg)
  have hmask_le : (maskCircuit (optCWStride N m)).size ≤ 12 * N ^ 2 + 72 * N + 60 := by
    have hmask := maskCircuit_size (optCWStride N m)
    have hcw_le : optCWStride N m ≤ 2 * N ^ 2 + 12 * N + 10 := by
      dsimp only [optCWStride]
      have : m * optWSum N ≤ N * (2 * N + 10) := Nat.mul_le_mul hm hws
      nlinarith
    omega
  have harr := scArray_size_le (optNi d m B) (optCWStride N m) m (optCompWordRSC N d m B hm0)
    (pir.eval N + pcd.eval (3 * N) + ps.eval N + pcw.eval (qArg.eval N) +
      (12 * N ^ 2 + 72 * N + 60)) fun r => by
      dsimp only [optCompWordRSC, optCompWordRawRSC]
      simp only [scPipe_size, scShare_size, scOf]
      omega
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_comp,
    Polynomial.eval_X, Polynomial.eval_C]
  exact le_trans harr (by nlinarith)

private lemma optCompWordsSC_depth :
    ∃ c : ℕ, ∀ N d m B (hm0 : m ≠ 0), d ≤ N → m ≤ N → B ≤ N →
      (optCompWordsSC N d m B hm0).c.circuitDepth ≤ c * (Nat.log 2 (N + 2)) ^ 2 := by
  obtain ⟨ccd, hccd⟩ := clearDenomStageCircuit_correct_and_uniform.2.2.2
  obtain ⟨cs, hcs⟩ := optSameSCCSC_depth
  obtain ⟨cir, hcir⟩ := optIsRepSC_depth
  obtain ⟨ccw, hccw⟩ := componentWordCircuit_depth
  refine ⟨36 * ccd + cs + cir + 100 * ccw + 20, fun N d m B hm0 hd hm hB => ?_⟩
  let L := (Nat.log 2 (N + 2)) ^ 2
  have hL1 : 1 ≤ L := by
    have h1 : 1 ≤ Nat.log 2 (N + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
    dsimp only [L]; nlinarith
  have hcd : (clearDenomStageSC d m B).c.circuitDepth ≤ (36 * ccd) * L := by
    have hdmb : d * m * B + d + m + B + 2 ≤ (N + 2) ^ 3 := by
      have h1 : d * m * B ≤ N * N * N := Nat.mul_le_mul (Nat.mul_le_mul hd hm) hB
      nlinarith
    have hlogCD : Nat.log 2 (d * m * B + d + m + B + 2) ≤ 6 * Nat.log 2 (N + 2) :=
      log2_le_mul_of_le_pow (by omega) (by omega) hdmb
    have hsq : (Nat.log 2 (d * m * B + d + m + B + 2)) ^ 2 ≤ 36 * L := by
      have := Nat.pow_le_pow_left hlogCD 2; dsimp only [L]; linarith [show (6 * Nat.log 2 (N + 2)) ^ 2 = 36 * (Nat.log 2 (N + 2)) ^ 2 by ring]
    calc (clearDenomStageSC d m B).c.circuitDepth
        ≤ ccd * (Nat.log 2 (d * m * B + d + m + B + 2)) ^ 2 := hccd d m B
      _ ≤ ccd * (36 * L) := Nat.mul_le_mul_left ccd hsq
      _ = (36 * ccd) * L := by ring
  have hs : (optSameSCCSC d m B hm0).c.circuitDepth ≤ cs * L := hcs N d m B hm0 hd hm hB
  have hir : (optIsRepSC d m B hm0).c.circuitDepth ≤ cir * L := hcir N d m B hm0 hd hm hB
  have hcw : (componentWordSC m (optWT d B) (optWSum N)).c.circuitDepth ≤ (100 * ccw) * L := by
    have hwt := optWT_le_poly d B N hd hB
    have hws := (optWOut_bounds N).2.2.2.1
    have hcwArg : m + optWT d B + optWSum N + 2 ≤ (N + 2) ^ 5 := by
      have hsum : m + optWT d B + optWSum N + 2 ≤ 2 * N ^ 3 + 6 * N + 27 := by omega
      have hpow5 : (N + 2) ^ 5 = N ^ 5 + 10 * N ^ 4 + 40 * N ^ 3 + 80 * N ^ 2 + 80 * N + 32 := by ring
      omega
    have hlogCW : Nat.log 2 (m + optWT d B + optWSum N + 2) ≤ 10 * Nat.log 2 (N + 2) :=
      log2_le_mul_of_le_pow (by omega) (by omega) hcwArg
    have hsq : (Nat.log 2 (m + optWT d B + optWSum N + 2)) ^ 2 ≤ 100 * L := by
      have := Nat.pow_le_pow_left hlogCW 2; dsimp only [L]; linarith [show (10 * Nat.log 2 (N + 2)) ^ 2 = 100 * (Nat.log 2 (N + 2)) ^ 2 by ring]
    calc (componentWordSC m (optWT d B) (optWSum N)).c.circuitDepth
        ≤ ccw * (Nat.log 2 (m + optWT d B + optWSum N + 2)) ^ 2 := hccw m (optWT d B) (optWSum N)
      _ ≤ ccw * (100 * L) := Nat.mul_le_mul_left ccw hsq
      _ = (100 * ccw) * L := by ring
  have hmask := maskCircuit_circuitDepth (optCWStride N m)
  dsimp only [optCompWordsSC]
  refine scArray_depth_le (optNi d m B) (optCWStride N m) m (optCompWordRSC N d m B hm0) _ fun r => ?_
  have hraw : (optCompWordRawRSC N d m B hm0 r).c.circuitDepth ≤ (36 * ccd + cs + 100 * ccw + 4) * L := by
    dsimp only [optCompWordRawRSC]
    have hsh : (scShare (clearDenomStageSC d m B) (optSameSCCSC d m B hm0)).c.circuitDepth ≤ (36 * ccd + cs) * L :=
      le_trans (scShare_depth _ _) (max_le (by linarith) (by linarith))
    have hp := scPipe_depth (scShare (clearDenomStageSC d m B) (optSameSCCSC d m B hm0))
      (componentWordSC m (optWT d B) (optWSum N))
    linarith [hp (fun b =>
      if hb : b.1 < m then ⟨b.1, by omega⟩
      else if hb2 : b.1 < m + m * m * optWT d B then
        ⟨optTNumOff d m B + (b.1 - m), by dsimp only [optTNumOff, optWT, optWInt] at *; omega⟩
      else
        let j := b.1 - (m + m * m * optWT d B)
        have hj : j < m := by have hb2' := b.2; dsimp only [j, compNi, optWT, optWInt] at *; omega
        have hProd := mul_add_lt_mul_left r.2 hj
        ⟨optPrepOut d m B + r.1 * m + j, by dsimp only [optPrepOut, optContactOff, optTNumOff, optWT, optWInt] at *; omega⟩)]
  dsimp only [optCompWordRSC]
  have hsh2 : (scShare (optIsRepSC d m B hm0) (optCompWordRawRSC N d m B hm0 r)).c.circuitDepth ≤
      (36 * ccd + cs + cir + 100 * ccw + 4) * L :=
    le_trans (scShare_depth _ _) (max_le (by linarith) (by linarith))
  refine le_trans (scPipe_depth _ _ _) ?_
  change _ ≤ _ * L
  simp only [scOf]; linarith

private lemma schemaOptCompSC_size :
    ∃ p : Polynomial ℕ, ∀ N d m B (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0),
      d ≤ N → m ≤ N → B ≤ N →
      (schemaOptCompSC N d m B hm0 hd0 hb0).c.size ≤ p.eval N := by
  obtain ⟨p1, hp1⟩ := optIsRepSC_size
  obtain ⟨p2, hp2⟩ := optPredCountSC_size
  obtain ⟨p3, hp3⟩ := optCompWordsSC_size
  refine ⟨p1 + p2 + p3 + Polynomial.C 4, fun N d m B hm0 hd0 hb0 hd hm hB => ?_⟩
  dsimp only [schemaOptCompSC]
  have h1 := hp1 N d m B hm0 hd hm hB
  have h2 := hp2 N d m B hd hm hB
  have h3 := hp3 N d m B hm0 hd hm hB
  simp only [scShare_size, Polynomial.eval_add, Polynomial.eval_C]
  omega

private lemma schemaOptCompSC_depth :
    ∃ c : ℕ, ∀ N d m B (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0),
      d ≤ N → m ≤ N → B ≤ N →
      (schemaOptCompSC N d m B hm0 hd0 hb0).c.circuitDepth ≤ c * (Nat.log 2 (N + 2)) ^ 2 := by
  obtain ⟨c1, hc1⟩ := optIsRepSC_depth
  obtain ⟨c2, hc2⟩ := optPredCountSC_depth
  obtain ⟨c3, hc3⟩ := optCompWordsSC_depth
  refine ⟨c1 + c2 + c3 + 1, fun N d m B hm0 hd0 hb0 hd hm hB => ?_⟩
  dsimp only [schemaOptCompSC]
  have h1 := hc1 N d m B hm0 hd hm hB
  have h2 := hc2 N d m B hd hm hB
  have h3 := hc3 N d m B hm0 hd hm hB
  exact le_trans (scShare_depth _ _) (max_le
    (le_trans (scShare_depth _ _) (max_le (by nlinarith) (by nlinarith)))
    (by nlinarith))

private lemma schemaOptCompSC_eval
    {N d m B : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B)
    (hdN : d ≤ N) (hmN : m ≤ N) (hBN : B ≤ N)
    (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (hvalid : IsValidRatInput d m P) (hbnd : ∀ i r c, IsBoundedRat B (P i r c))
    (x : Fin (optNi d m B) → Bool)
    (hx : ∀ k, x k = (encodePayload d m B P)[k.1]'(by
      have hlen := (encodeRatInput_length_and_bounds d m B hd hm hB P).1
      have hk := k.2
      simp only [encodeRatInput, encLen, List.length_append] at hlen
      dsimp only [optNi] at hk
      omega)) :
    letI : NeZero d := ⟨by omega⟩
    let hm0 : m ≠ 0 := by omega
    let hd0 : d ≠ 0 := by omega
    let hb0 : B ≠ 0 := by omega
    let out := scEval (schemaOptCompSC N d m B hm0 hd0 hb0) x
    let repWord (r : Fin m) : List (Fin m) :=
      if (!isIdMat (P r)) && decide (sccRep P r = r) then componentWord P r else []
    (∀ r : Fin m, out ⟨r.1, by dsimp only [schemaOptCompOut]; omega⟩ =
      ((!isIdMat (P r)) && decide (sccRep P r = r))) ∧
    (∀ r : Fin m,
      bitsToNat (fun b : Fin (optWSum N) =>
        out ⟨m + r.1 * optWSum N + b.1, by
          have := mul_add_lt_mul_left r.2 b.2
          dsimp only [schemaOptCompOut]; omega⟩) = predCount P r) ∧
    (∀ r : Fin m, (repWord r).length ≤ m ∧
      bitsToNat (fun b : Fin (optWSum N) =>
        out ⟨m + m * optWSum N + r.1 * optCWStride N m + b.1, by
          have h1 : b.1 < optCWStride N m := by dsimp only [optCWStride]; omega
          have := mul_add_lt_mul_left r.2 h1
          dsimp only [schemaOptCompOut]; omega⟩) = (repWord r).length) ∧
    (∀ (r k : Fin m) (hk : k.1 < (repWord r).length),
      bitsToNat (fun b : Fin (optWSum N) =>
        out ⟨m + m * optWSum N + r.1 * optCWStride N m + optWSum N + k.1 * optWSum N + b.1, by
          have h1 : optWSum N + k.1 * optWSum N + b.1 < optCWStride N m := by
            have := mul_add_lt_mul_left k.2 b.2; dsimp only [optCWStride]; omega
          have := mul_add_lt_mul_left r.2 h1
          dsimp only [schemaOptCompOut]; omega⟩) = ((repWord r)[k.1]'hk).1) := by
  let _ : NeZero d := ⟨by omega⟩
  intro hm0 hd0 hb0 out repWord
  obtain ⟨hQ, hD, hisId, _, _, htNum, _, harc⟩ :=
    clearDenomStageCircuit_eval_full d m B hd hm hB P hvalid hbnd x hx
  let Q (i : Fin m) : ℤ := ∏ r : Fin d, ∏ c : Fin d, ((P i r c).den : ℤ)
  let Ddiag (i : Fin m) : ℤ :=
    if isIdMat (P i) then 1
    else Q i * ((pivotDenom (P i)).num : ℤ) / ((pivotDenom (P i)).den : ℤ)
  have hprep_eq : ∀ o : Fin (optPrepOut d m B),
      scEval (clearDenomStageSC d m B) x o =
        (clearDenomStageCircuit d m B).eval
          (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 (clearDenomStageCircuit_numInputs d m B)⟩)
          ⟨o.1, Nat.lt_of_lt_of_eq o.2 (clearDenomStageCircuit_numOutputs d m B).symm⟩ := fun o => rfl
  have hprep_isId : ∀ i : Fin m,
      scEval (clearDenomStageSC d m B) x ⟨i.1, by omega⟩ = isIdMat (P i) := fun i =>
    (hprep_eq ⟨i.1, by dsimp only [optPrepOut, optContactOff, optTNumOff]; omega⟩).trans (hisId i)
  have hprep_arc : ∀ i j : Fin m,
      scEval (clearDenomStageSC d m B) x
        ⟨optContactOff d m B + i.1 * m + j.1, by
          have := mul_add_lt_mul_left i.2 j.2; dsimp only [optContactOff, optTNumOff, optWT, optWInt] at *; omega⟩ =
        contactArc P i j := fun i j =>
    (hprep_eq ⟨optContactOff d m B + i.1 * m + j.1, by
      have := mul_add_lt_mul_left i.2 j.2; dsimp only [optPrepOut]; omega⟩).trans (harc i j)
  have hreach_ev : ∀ i j : Fin m,
      scEval (optReachSC d m B) x
        ⟨m * (m * m) + i.1 * m + j.1, by
          have h1 := mul_add_lt_mul_left i.2 j.2
          have h2 : m * (m * m) + m * m = (m + 1) * (m * m) := by ring
          omega⟩ = contactReach P i j := by
    intro i j
    dsimp only [optReachSC]
    rw [scEval_scPipe]
    let xArc : Fin (m * m) → Bool := fun u =>
      scEval (clearDenomStageSC d m B) x ⟨optContactOff d m B + u.1, by dsimp only [optContactOff, optTNumOff, optWT, optWInt] at *; omega⟩
    have hxArc : ∀ a b : Fin m, xArc ⟨a.1 * m + b.1, mul_add_lt_mul_left a.2 b.2⟩ = contactArc P a b := fun a b => by
      dsimp only [xArc]
      have heq : (⟨optContactOff d m B + (a.1 * m + b.1), by
            have := mul_add_lt_mul_left a.2 b.2; dsimp only [optPrepOut, optContactOff, optTNumOff, optWT, optWInt] at *; omega⟩ :
            Fin (optPrepOut d m B)) =
          ⟨optContactOff d m B + a.1 * m + b.1, by
            have := mul_add_lt_mul_left a.2 b.2; dsimp only [optPrepOut, optContactOff, optTNumOff, optWT, optWInt] at *; omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq]; exact hprep_arc a b
    have hpow := (boolMatPowBatchCircuit_correct_and_uniform.1 m (contactArc P) xArc hxArc).2 i j
    dsimp only [scEval, scOf]
    exact (boolCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl).trans hpow
  have hbase_isId : ∀ i : Fin m,
      scEval (optSCCBaseSC d m B) x ⟨i.1, by dsimp only [optPrepOut, optContactOff, optTNumOff]; omega⟩ =
        isIdMat (P i) := fun i => by
    dsimp only [optSCCBaseSC]
    rw [scEval_scShare_left _ _ _ _ (by dsimp only [optPrepOut, optContactOff, optTNumOff]; omega)]
    exact hprep_isId i
  have hbase_reach : ∀ i j : Fin m,
      scEval (optSCCBaseSC d m B) x
        ⟨optPrepOut d m B + m * (m * m) + i.1 * m + j.1, by
          have h1 := mul_add_lt_mul_left i.2 j.2
          have h2 : m * (m * m) + m * m = (m + 1) * (m * m) := by ring
          omega⟩ = contactReach P i j := fun i j => by
    dsimp only [optSCCBaseSC]
    rw [scEval_scShare_right _ _ _ _ (by omega)]
    have heq : (⟨optPrepOut d m B + m * (m * m) + i.1 * m + j.1 - optPrepOut d m B, by
          have h1 := mul_add_lt_mul_left i.2 j.2
          have h2 : m * (m * m) + m * m = (m + 1) * (m * m) := by ring
          omega⟩ : Fin ((m + 1) * (m * m))) =
        ⟨m * (m * m) + i.1 * m + j.1, by
          have h1 := mul_add_lt_mul_left i.2 j.2
          have h2 : m * (m * m) + m * m = (m + 1) * (m * m) := by ring
          omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq]; exact hreach_ev i j
  have hsame_ev : ∀ i j : Fin m,
      scEval (optSameSCCSC d m B hm0) x ⟨i.1 * m + j.1, mul_add_lt_mul_left i.2 j.2⟩ =
        ((!isIdMat (P i)) && (!isIdMat (P j)) && contactReach P i j && contactReach P j i) := by
    intro i j
    dsimp only [optSameSCCSC]
    rw [scEval_scCastOut, scEval_scArray_one]
    dsimp only [optSameSCCEntrySC]
    rw [scEval_scPipeDirect]
    have hdiv : (i.1 * m + j.1) / m = i.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hm0), Nat.div_eq_of_lt j.2, Nat.add_zero]
    have hmod : (i.1 * m + j.1) % m = j.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    let hi' : (i.1 * m + j.1) / m < m := div_lt_of_lt_mul_left (mul_add_lt_mul_left i.2 j.2)
    let hj' : (i.1 * m + j.1) % m < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)
    let notI := scPipeDirect (scPipe (optSCCBaseSC d m B) (scWire 1 1 id) fun _ =>
      ⟨(i.1 * m + j.1) / m, by dsimp only [optPrepOut, optContactOff, optTNumOff]; omega⟩)
      (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
    let notJ := scPipeDirect (scPipe (optSCCBaseSC d m B) (scWire 1 1 id) fun _ =>
      ⟨(i.1 * m + j.1) % m, by dsimp only [optPrepOut, optContactOff, optTNumOff]; omega⟩)
      (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
    let rIJ := scPipe (optSCCBaseSC d m B) (scWire 1 1 id) fun _ =>
      have hProd := mul_add_lt_mul_left hi' hj'
      have hAdd : m * (m * m) + m * m = (m + 1) * (m * m) := by ring
      ⟨optPrepOut d m B + m * (m * m) + ((i.1 * m + j.1) / m) * m + (i.1 * m + j.1) % m, by omega⟩
    let rJI := scPipe (optSCCBaseSC d m B) (scWire 1 1 id) fun _ =>
      have hProd := mul_add_lt_mul_left hj' hi'
      have hAdd : m * (m * m) + m * m = (m + 1) * (m * m) := by ring
      ⟨optPrepOut d m B + m * (m * m) + ((i.1 * m + j.1) % m) * m + (i.1 * m + j.1) / m, by omega⟩
    let all4 := scShare notI (scShare notJ (scShare rIJ rJI))
    have hb0_ev : scEval all4 x ⟨0, by decide⟩ = !isIdMat (P i) := by
      dsimp only [all4, notI]
      rw [scEval_scShare_left _ _ _ _ (by decide), scEval_scPipeDirect, scEval_not1, scEval_scPipe, scEval_scWire]
      have heq : (⟨(i.1 * m + j.1) / m, by dsimp only [optPrepOut, optContactOff, optTNumOff]; omega⟩ :
          Fin (optPrepOut d m B + (m + 1) * (m * m))) =
          ⟨i.1, by dsimp only [optPrepOut, optContactOff, optTNumOff]; omega⟩ := Fin.ext hdiv
      rw [heq, hbase_isId i]
    have hb1_ev : scEval all4 x ⟨1, by decide⟩ = !isIdMat (P j) := by
      dsimp only [all4, notJ]
      rw [scEval_scShare_right _ _ _ _ (by decide), scEval_scShare_left _ _ _ _ (by decide),
          scEval_scPipeDirect, scEval_not1, scEval_scPipe, scEval_scWire]
      have heq : (⟨(i.1 * m + j.1) % m, by dsimp only [optPrepOut, optContactOff, optTNumOff]; omega⟩ :
          Fin (optPrepOut d m B + (m + 1) * (m * m))) =
          ⟨j.1, by dsimp only [optPrepOut, optContactOff, optTNumOff]; omega⟩ := Fin.ext hmod
      rw [heq, hbase_isId j]
    have hb2_ev : scEval all4 x ⟨2, by decide⟩ = contactReach P i j := by
      dsimp only [all4, rIJ]
      rw [scEval_scShare_right _ _ _ _ (by decide), scEval_scShare_right _ _ _ _ (by decide),
          scEval_scShare_left _ _ _ _ (by decide), scEval_scPipe, scEval_scWire]
      have heq : (⟨optPrepOut d m B + m * (m * m) + ((i.1 * m + j.1) / m) * m + (i.1 * m + j.1) % m, by
            have h1 := mul_add_lt_mul_left hi' hj'
            have h2 : m * (m * m) + m * m = (m + 1) * (m * m) := by ring
            omega⟩ : Fin (optPrepOut d m B + (m + 1) * (m * m))) =
          ⟨optPrepOut d m B + m * (m * m) + i.1 * m + j.1, by
            have h1 := mul_add_lt_mul_left i.2 j.2
            have h2 : m * (m * m) + m * m = (m + 1) * (m * m) := by ring
            omega⟩ := Fin.ext (by dsimp only; rw [hdiv, hmod])
      rw [heq]; exact hbase_reach i j
    have hb3_ev : scEval all4 x ⟨3, by decide⟩ = contactReach P j i := by
      dsimp only [all4, rJI]
      rw [scEval_scShare_right _ _ _ _ (by decide), scEval_scShare_right _ _ _ _ (by decide),
          scEval_scShare_right _ _ _ _ (by decide), scEval_scPipe, scEval_scWire]
      have heq : (⟨optPrepOut d m B + m * (m * m) + ((i.1 * m + j.1) % m) * m + (i.1 * m + j.1) / m, by
            have h1 := mul_add_lt_mul_left hj' hi'
            have h2 : m * (m * m) + m * m = (m + 1) * (m * m) := by ring
            omega⟩ : Fin (optPrepOut d m B + (m + 1) * (m * m))) =
          ⟨optPrepOut d m B + m * (m * m) + j.1 * m + i.1, by
            have h1 := mul_add_lt_mul_left j.2 i.2
            have h2 : m * (m * m) + m * m = (m + 1) * (m * m) := by ring
            omega⟩ := Fin.ext (by dsimp only; rw [hdiv, hmod])
      rw [heq]; exact hbase_reach j i
    apply Bool.eq_iff_iff.mpr
    change scEval (scOf (balancedBoolTreeCircuit 4 false)
        (balancedBoolTreeCircuit_numInputs 4 false) (balancedBoolTreeCircuit_numOutputs 4 false))
      (fun u => scEval all4 x u) ⟨0, by decide⟩ = true ↔ _
    rw [scEval_treeAnd]
    simp only [Bool.and_eq_true]
    constructor
    · intro hall
      have h0 := hall ⟨0, by decide⟩; rw [hb0_ev] at h0
      have h1 := hall ⟨1, by decide⟩; rw [hb1_ev] at h1
      have h2 := hall ⟨2, by decide⟩; rw [hb2_ev] at h2
      have h3 := hall ⟨3, by decide⟩; rw [hb3_ev] at h3
      exact ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ u
      fin_cases u
      · exact hb0_ev.trans h0
      · exact hb1_ev.trans h1
      · exact hb2_ev.trans h2
      · exact hb3_ev.trans h3
  have hisRep_ev : ∀ r : Fin m,
      scEval (optIsRepSC d m B hm0) x r = ((!isIdMat (P r)) && decide (sccRep P r = r)) := by
    intro r
    dsimp only [optIsRepSC]
    rw [scEval_scCastOut, scEval_scArray_one]
    dsimp only [optIsRepEntrySC]
    rw [scEval_scPipe, scEval_scWire, scEval_scPipeDirect]
    apply Bool.eq_iff_iff.mpr
    rw [scEval_prio]
    have hrow : ∀ j : Fin m,
        scEval (scPipe (optSameSCCSC d m B hm0) (scWire m m id) fun j =>
          ⟨r.1 * m + j.1, mul_add_lt_mul_left r.2 j.2⟩) x j =
          ((!isIdMat (P r)) && (!isIdMat (P j)) && contactReach P r j && contactReach P j r) := fun j => by
      rw [scEval_scPipe, scEval_scWire]; exact hsame_ev r j
    simp_rw [hrow]
    cases hid : isIdMat (P r)
    · simp only [Bool.not_false, Bool.true_and]
      have hsame_r : ∀ j : Fin m,
          ((!isIdMat (P j)) && contactReach P r j && contactReach P j r) = sameSCC P r j := fun j => by
        have h := sameSCC_row_eq P r j hid
        rw [hid, Bool.not_false, Bool.true_and] at h
        exact h
      simp_rw [hsame_r]
      have hrr : sameSCC P r r = true := (sameSCC_equiv_and_rep P).1.refl r
      simp only [hrr, true_and, decide_eq_true_eq]
      constructor
      · rintro ⟨_, hall⟩
        have hfind : (List.finRange m).find? (fun j => sameSCC P r j) = some r := by
          rw [find?_finRange_eq_some_iff]
          exact ⟨hrr, fun j hj => hall j hj⟩
        dsimp only [sccRep]; rw [hfind]; rfl
      · intro hrep
        refine ⟨by simpa [sameSCC] using hrr, fun j hj => ?_⟩
        have hfind_isSome : ((List.finRange m).find? (fun j => sameSCC P r j)).isSome = true := by
          rw [List.find?_isSome]; exact ⟨r, List.mem_finRange r, hrr⟩
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hfind_isSome
        have hur : u = r := by dsimp only [sccRep] at hrep; rw [hu] at hrep; exact hrep
        rw [hur] at hu
        exact ((find?_finRange_eq_some_iff _ r).mp hu).2 j hj
    · simp
  have hpred_ev : ∀ r : Fin m,
      bitsToNat (fun b : Fin (optWSum N) =>
        scEval (optPredCountSC N d m B) x ⟨r.1 * optWSum N + b.1, mul_add_lt_mul_left r.2 b.2⟩) =
        predCount P r := by
    intro r
    have hfit : m < 2 ^ optWSum N := ((optWOut_bounds N).2.2.2.2.2.2 m hmN).2.2
    have hbits : (fun b : Fin (optWSum N) =>
        scEval (optPredCountSC N d m B) x ⟨r.1 * optWSum N + b.1, mul_add_lt_mul_left r.2 b.2⟩) =
        fun b : Fin (optWSum N) => scEval (optPredCountEntrySC N d m B r) x b := by
      funext b; dsimp only [optPredCountSC]
      exact scEval_scArray_w (optWOut_bounds N).2.2.2.2.1 _ x r b
    rw [hbits]
    dsimp only [optPredCountEntrySC]
    simp_rw [scEval_scPipe]
    rw [scEval_popcount m (optWSum N) _ hfit]
    dsimp only [predCount]
    rw [filter_finRange_length_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hbase_reach j r]
  have hcw_ev : ∀ r : Fin m,
      (repWord r).length ≤ m ∧
      (bitsToNat (fun b : Fin (optWSum N) =>
        scEval (optCompWordsSC N d m B hm0) x
          ⟨r.1 * optCWStride N m + b.1, mul_add_lt_mul_left r.2 (by dsimp only [optCWStride]; omega)⟩) =
        (repWord r).length) ∧
      (∀ (k : Fin m) (hk : k.1 < (repWord r).length),
        bitsToNat (fun b : Fin (optWSum N) =>
          scEval (optCompWordsSC N d m B hm0) x
            ⟨r.1 * optCWStride N m + optWSum N + k.1 * optWSum N + b.1, by
              have h1 : optWSum N + k.1 * optWSum N + b.1 < optCWStride N m := by
                have := mul_add_lt_mul_left k.2 b.2; dsimp only [optCWStride]; omega
              have h2 := mul_add_lt_mul_left r.2 h1
              omega⟩) = ((repWord r)[k.1]'hk).1) := by
    intro r
    have hcw_at : ∀ o : Fin (optCWStride N m),
        scEval (optCompWordsSC N d m B hm0) x ⟨r.1 * optCWStride N m + o.1, mul_add_lt_mul_left r.2 o.2⟩ =
          (((!isIdMat (P r)) && decide (sccRep P r = r)) &&
            scEval (optCompWordRawRSC N d m B hm0 r) x o) := fun o => by
      dsimp only [optCompWordsSC]
      have hpos : 0 < optCWStride N m := by
        have := (optWOut_bounds N).2.2.2.2.1; dsimp only [optCWStride]; omega
      rw [scEval_scArray_w hpos]
      dsimp only [optCompWordRSC]
      rw [scEval_scPipe, scEval_mask]
      simp only [↓reduceDIte, show ¬ (1 + o.1 = 0) by omega, show 1 + o.1 - 1 = o.1 by omega]
      rw [scEval_scShare_left _ _ _ _ r.2, hisRep_ev r,
          scEval_scShare_right _ _ _ _ (by omega)]
      congr 2; exact Fin.ext (by dsimp only; omega)
    by_cases hrep : ((!isIdMat (P r)) && decide (sccRep P r = r)) = true
    · have hr_notId : isIdMat (P r) = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrep; exact hrep.1
      have hwrep : repWord r = componentWord P r := if_pos hrep
      let xC : Fin (compNi m (optWT d B)) → Bool := fun b =>
        scEval (scShare (clearDenomStageSC d m B) (optSameSCCSC d m B hm0)) x
          (if hb : b.1 < m then ⟨b.1, by omega⟩
           else if hb2 : b.1 < m + m * m * optWT d B then
             ⟨optTNumOff d m B + (b.1 - m), by dsimp only [optTNumOff, optWT, optWInt] at *; omega⟩
           else
             let j := b.1 - (m + m * m * optWT d B)
             have hj : j < m := by have hb2' := b.2; dsimp only [j, compNi, optWT, optWInt] at *; omega
             have hProd := mul_add_lt_mul_left r.2 hj
             ⟨optPrepOut d m B + r.1 * m + j, by dsimp only [optPrepOut, optContactOff, optTNumOff, optWT, optWInt] at *; omega⟩)
      let T_num : Fin m → Fin m → ℤ := fun i j =>
        bitsToInt (fun b : Fin (optWT d B) =>
          scEval (clearDenomStageSC d m B) x
            ⟨optTNumOff d m B + (i.1 * m + j.1) * optWT d B + b.1, by
              have hProd := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
              dsimp only [optTNumOff, optWT, optWInt] at *; omega⟩)
      have hcSpec : CompInputSpec (fun i => isIdMat (P i))
          (fun i => (!isIdMat (P i)) && sameSCC P r i) (contactArray P) T_num Ddiag Q xC := by
        refine ⟨?_, ?_, ?_, hD, fun j => by have hqj := hQ j; dsimp only at hqj; dsimp only [Q]; omega, ?_⟩
        · intro i
          dsimp only [xC]
          rw [dif_pos i.2, scEval_scShare_left _ _ _ _ (by omega)]
          exact hprep_isId i
        · intro j
          dsimp only [xC]
          rw [dif_neg (by omega), dif_neg (by omega),
              scEval_scShare_right _ _ _ _ (by dsimp only [optPrepOut, optContactOff, optTNumOff, optWT, optWInt] at *; omega)]
          have heq : (⟨optPrepOut d m B + r.1 * m + (m + m * m * optWT d B + j.1 - (m + m * m * optWT d B)) - optPrepOut d m B, by
                have := mul_add_lt_mul_left r.2 j.2; omega⟩ : Fin (m * m)) =
              ⟨r.1 * m + j.1, mul_add_lt_mul_left r.2 j.2⟩ := Fin.ext (by dsimp only; omega)
          rw [heq, hsame_ev r j, sameSCC_row_eq P r j hr_notId]
          cases hs : sameSCC P r j
          · simp
          · dsimp only [sameSCC] at hs
            simp only [Bool.and_eq_true] at hs
            have hj := contactReach_notId_of_notId P r j hr_notId hs.1
            simp [hj]
        · intro i j
          dsimp only [T_num]; congr 1; funext b; dsimp only [xC]
          have hlt2 : m + (i.1 * m + j.1) * optWT d B + b.1 < m + m * m * optWT d B := by
            have := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2; omega
          have hltP : optTNumOff d m B + (m + (i.1 * m + j.1) * optWT d B + b.1 - m) < optPrepOut d m B := by
            have := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2
            dsimp only [optPrepOut, optContactOff, optTNumOff, optWT, optWInt] at *; omega
          rw [dif_neg (by omega), dif_pos hlt2, scEval_scShare_left _ _ _ _ hltP]
          congr 1; exact Fin.ext (by dsimp only; omega)
        · intro i j
          dsimp only [T_num]
          exact htNum i j
      have hwT2 : 2 ≤ optWT d B := by dsimp only [optWT, optWInt]; omega
      have hws0 : optWSum N ≠ 0 := by have := (optWOut_bounds N).2.2.2.2.1; omega
      have hwsM : m < 2 ^ optWSum N := ((optWOut_bounds N).2.2.2.2.2.2 m hmN).2.2
      have hws3 : 3 < 2 ^ optWSum N :=
        lt_of_lt_of_le (optWOut_bounds N).2.1 (Nat.pow_le_pow_right (by decide) (optWOut_bounds N).2.2.2.2.2.1)
      have hev := componentWordSC_eval hm0 hwT2 hws0 hwsM hws3 P hvalid r hr_notId T_num Ddiag Q xC hcSpec
      rw [hwrep]
      refine ⟨hev.1, ?_, fun k hk => ?_⟩
      · rw [← hev.2.1]; congr 1; funext b
        rw [hcw_at ⟨b.1, by dsimp only [optCWStride]; omega⟩, hrep, Bool.true_and]
        dsimp only [optCompWordRawRSC]; exact scEval_scPipe _ _ _ x _
      · rw [← hev.2.2 k hk]; congr 1; funext b
        have ho : optWSum N + k.1 * optWSum N + b.1 < optCWStride N m := by
          have := mul_add_lt_mul_left k.2 b.2; dsimp only [optCWStride]; omega
        have heq_idx : (⟨r.1 * optCWStride N m + optWSum N + k.1 * optWSum N + b.1, by
              have := mul_add_lt_mul_left r.2 ho; omega⟩ : Fin (m * optCWStride N m)) =
            ⟨r.1 * optCWStride N m + (optWSum N + k.1 * optWSum N + b.1), mul_add_lt_mul_left r.2 ho⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [heq_idx, hcw_at ⟨optWSum N + k.1 * optWSum N + b.1, ho⟩, hrep, Bool.true_and]
        dsimp only [optCompWordRawRSC]; exact scEval_scPipe _ _ _ x _
    · have hrep_f : ((!isIdMat (P r)) && decide (sccRep P r = r)) = false := by
        cases h : ((!isIdMat (P r)) && decide (sccRep P r = r)) <;> simp_all
      have hwrep : repWord r = [] := if_neg hrep
      rw [hwrep]
      refine ⟨Nat.zero_le m, ?_, fun k hk => absurd hk (by simp)⟩
      have hzero : (fun b : Fin (optWSum N) =>
          scEval (optCompWordsSC N d m B hm0) x
            ⟨r.1 * optCWStride N m + b.1, mul_add_lt_mul_left r.2 (by dsimp only [optCWStride]; omega)⟩) =
          fun _ => false := by
        funext b
        rw [hcw_at ⟨b.1, by dsimp only [optCWStride]; omega⟩, hrep_f, Bool.false_and]
      rw [hzero]; simp [bitsToNat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    dsimp only [out, schemaOptCompSC]
    rw [scEval_scShare_left _ _ _ _ (by omega), scEval_scShare_left _ _ _ _ r.2]
    exact hisRep_ev r
  · intro r
    rw [← hpred_ev r]; congr 1; funext b
    dsimp only [out, schemaOptCompSC]
    have hlt1 : m + r.1 * optWSum N + b.1 < m + m * optWSum N := by
      have := mul_add_lt_mul_left r.2 b.2; omega
    rw [scEval_scShare_left _ _ _ _ hlt1, scEval_scShare_right _ _ _ _ (by omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)
  · intro r
    refine ⟨(hcw_ev r).1, ?_⟩
    rw [← (hcw_ev r).2.1]; congr 1; funext b
    dsimp only [out, schemaOptCompSC]
    rw [scEval_scShare_right _ _ _ _ (by omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)
  · intro r k hk
    rw [← (hcw_ev r).2.2 k hk]; congr 1; funext b
    dsimp only [out, schemaOptCompSC]
    rw [scEval_scShare_right _ _ _ _ (by omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)

/-! #### Stage 5A Parameterized Logspace Uniformity (`HasParamDirectCircuitGen`) -/

private lemma optReachSC_gen {k : ℕ} (d m B : ℕ → (Fin k → ℕ) → ℕ)
    (hd : IsLogspaceComputableFn k d) (hm : IsLogspaceComputableFn k m)
    (hB : IsLogspaceComputableFn k B) :
    HasParamDirectCircuitGen k (fun n p => (optReachSC (d n p) (m n p) (B n p)).c) := by
  dsimp only [optReachSC]
  refine scPipe_hasParamDirectGen
    (fun n p => clearDenomStageSC (d n p) (m n p) (B n p))
    (fun n p => scOf (boolMatPowBatchCircuit (m n p))
      (boolMatPowBatchCircuit_numInputs (m n p)) (boolMatPowBatchCircuit_numOutputs (m n p)))
    _
    (clearDenomStageCircuit_hasParamDirectGen_param d m B hd hm hB)
    (boolMatPowBatchCircuit_hasParamDirectGen_param m hm) ?_
  have hdW := isLogspaceComputableFn_weakenLast hd
  have hmW := isLogspaceComputableFn_weakenLast hm
  have hBW := isLogspaceComputableFn_weakenLast hB
  exact isLogspaceComputableFn_congr (fun _ _ => rfl)
    (ls_ifLt (ls_proj (Fin.last k)) (ls_mul hmW hmW)
      (ls_add (ls_optContactOff hdW hmW hBW) (ls_proj (Fin.last k))) (ls_const 0))

private lemma optSCCBaseSC_gen {k : ℕ} (d m B : ℕ → (Fin k → ℕ) → ℕ)
    (hd : IsLogspaceComputableFn k d) (hm : IsLogspaceComputableFn k m)
    (hB : IsLogspaceComputableFn k B) :
    HasParamDirectCircuitGen k (fun n p => (optSCCBaseSC (d n p) (m n p) (B n p)).c) :=
  scShare_hasParamDirectGen _ _
    (clearDenomStageCircuit_hasParamDirectGen_param d m B hd hm hB)
    (optReachSC_gen d m B hd hm hB)

private lemma optSameSCCSC_gen {k : ℕ} (d m B : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p)
    (hd : IsLogspaceComputableFn k d) (hm : IsLogspaceComputableFn k m)
    (hB : IsLogspaceComputableFn k B) :
    HasParamDirectCircuitGen k (fun n p => (optSameSCCSC (d n p) (m n p) (B n p) (Nat.ne_of_gt (hm_pos n p))).c) := by
  dsimp only [optSameSCCSC]
  refine scCastOut_gen (fun n p => mul_one (m n p * m n p)) _ ?_
  refine scArray_gen_clamped
    (fun n p => optNi (d n p) (m n p) (B n p)) (fun _ _ => 1) (fun n p => m n p * m n p)
    (fun n p => Nat.mul_pos (hm_pos n p) (hm_pos n p)) _
    (ls_optNi hd hm hB) (ls_const 1) (ls_mul hm hm) ?_
  let d1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => d n (fun j => q j.castSucc)
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n (fun j => q j.castSucc)
  let B1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => B n (fun j => q j.castSucc)
  have hd1 : IsLogspaceComputableFn (k + 1) d1 := isLogspaceComputableFn_weakenLast hd
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hB1 : IsLogspaceComputableFn (k + 1) B1 := isLogspaceComputableFn_weakenLast hB
  have hbase1 : HasParamDirectCircuitGen (k + 1) (fun n q => (optSCCBaseSC (d1 n q) (m1 n q) (B1 n q)).c) :=
    optSCCBaseSC_gen d1 m1 B1 hd1 hm1 hB1
  let ij1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q =>
    (optFin (q (Fin.last k)) (m1 n q * m1 n q) (Nat.mul_pos (hm_pos n _) (hm_pos n _))).1
  have hij1 : IsLogspaceComputableFn (k + 1) ij1 :=
    ls_optFin (fun n q => Nat.mul_pos (hm_pos n _) (hm_pos n _)) (ls_proj (Fin.last k)) (ls_mul hm1 hm1)
  have hwire1 : HasParamDirectCircuitGen (k + 1) (fun _ _ => (scWire 1 1 id).c) :=
    scWireId_gen (fun _ _ => 1) (ls_const 1)
  have hnot1 : HasParamDirectCircuitGen (k + 1) (fun _ _ => bitwiseNotCircuit 1) :=
    bitwiseNotCircuit_hasParamDirectGen (fun _ _ => 1) (ls_const 1)
  have hand4 : HasParamDirectCircuitGen (k + 1) (fun _ _ => balancedBoolTreeCircuit 4 false) :=
    balancedBoolTreeCircuit_hasParamDirectGen (fun _ _ => 4) false (ls_const 4)
  have hnotI : HasParamDirectCircuitGen (k + 1) (fun n q =>
      (scPipeDirect (scPipe (optSCCBaseSC (d1 n q) (m1 n q) (B1 n q)) (scWire 1 1 id) fun _ =>
        ⟨ij1 n q / m1 n q, by
          have := div_lt_of_lt_mul_left (optFin (q (Fin.last k)) (m1 n q * m1 n q) (Nat.mul_pos (hm_pos n _) (hm_pos n _))).2
          dsimp only [ij1, optPrepOut, optContactOff, optTNumOff]; omega⟩)
        (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))).c) := by
    refine scPipeDirect_hasParamDirectGen _ _ ?_ hnot1
    refine scPipe_hasParamDirectGen _ _ _ hbase1 hwire1 ?_
    exact isLogspaceComputableFn_congr (fun _ _ => rfl)
      (ls_ifLt (ls_proj (Fin.last (k + 1))) (ls_const 1)
        (ls_div (isLogspaceComputableFn_weakenLast hij1) (isLogspaceComputableFn_weakenLast hm1)) (ls_const 0))
  have hnotJ : HasParamDirectCircuitGen (k + 1) (fun n q =>
      (scPipeDirect (scPipe (optSCCBaseSC (d1 n q) (m1 n q) (B1 n q)) (scWire 1 1 id) fun _ =>
        ⟨ij1 n q % m1 n q, by
          have := Nat.mod_lt (ij1 n q) (hm_pos n (fun j => q j.castSucc))
          dsimp only [ij1, m1, optPrepOut, optContactOff, optTNumOff] at *; omega⟩)
        (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))).c) := by
    refine scPipeDirect_hasParamDirectGen _ _ ?_ hnot1
    refine scPipe_hasParamDirectGen _ _ _ hbase1 hwire1 ?_
    exact isLogspaceComputableFn_congr (fun _ _ => rfl)
      (ls_ifLt (ls_proj (Fin.last (k + 1))) (ls_const 1)
        (ls_mod (isLogspaceComputableFn_weakenLast hij1) (isLogspaceComputableFn_weakenLast hm1)) (ls_const 0))
  have hrIJ : HasParamDirectCircuitGen (k + 1) (fun n q =>
      (scPipe (optSCCBaseSC (d1 n q) (m1 n q) (B1 n q)) (scWire 1 1 id) fun _ =>
        have hi := div_lt_of_lt_mul_left (optFin (q (Fin.last k)) (m1 n q * m1 n q) (Nat.mul_pos (hm_pos n _) (hm_pos n _))).2
        have hj := Nat.mod_lt (ij1 n q) (hm_pos n (fun j => q j.castSucc))
        have hProd := mul_add_lt_mul_left hi hj
        have hAdd : m1 n q * (m1 n q * m1 n q) + m1 n q * m1 n q = (m1 n q + 1) * (m1 n q * m1 n q) := by ring
        ⟨optPrepOut (d1 n q) (m1 n q) (B1 n q) + m1 n q * (m1 n q * m1 n q) +
          (ij1 n q / m1 n q) * m1 n q + ij1 n q % m1 n q, by dsimp only [ij1, m1] at *; omega⟩).c) := by
    refine scPipe_hasParamDirectGen _ _ _ hbase1 hwire1 ?_
    have hdW := isLogspaceComputableFn_weakenLast hd1
    have hmW := isLogspaceComputableFn_weakenLast hm1
    have hBW := isLogspaceComputableFn_weakenLast hB1
    have hijW := isLogspaceComputableFn_weakenLast hij1
    exact isLogspaceComputableFn_congr (fun _ _ => rfl)
      (ls_ifLt (ls_proj (Fin.last (k + 1))) (ls_const 1)
        (ls_add (ls_add (ls_add (ls_optPrepOut hdW hmW hBW) (ls_mul hmW (ls_mul hmW hmW)))
          (ls_mul (ls_div hijW hmW) hmW)) (ls_mod hijW hmW)) (ls_const 0))
  have hrJI : HasParamDirectCircuitGen (k + 1) (fun n q =>
      (scPipe (optSCCBaseSC (d1 n q) (m1 n q) (B1 n q)) (scWire 1 1 id) fun _ =>
        have hi := div_lt_of_lt_mul_left (optFin (q (Fin.last k)) (m1 n q * m1 n q) (Nat.mul_pos (hm_pos n _) (hm_pos n _))).2
        have hj := Nat.mod_lt (ij1 n q) (hm_pos n (fun j => q j.castSucc))
        have hProd := mul_add_lt_mul_left hj hi
        have hAdd : m1 n q * (m1 n q * m1 n q) + m1 n q * m1 n q = (m1 n q + 1) * (m1 n q * m1 n q) := by ring
        ⟨optPrepOut (d1 n q) (m1 n q) (B1 n q) + m1 n q * (m1 n q * m1 n q) +
          (ij1 n q % m1 n q) * m1 n q + ij1 n q / m1 n q, by dsimp only [ij1, m1] at *; omega⟩).c) := by
    refine scPipe_hasParamDirectGen _ _ _ hbase1 hwire1 ?_
    have hdW := isLogspaceComputableFn_weakenLast hd1
    have hmW := isLogspaceComputableFn_weakenLast hm1
    have hBW := isLogspaceComputableFn_weakenLast hB1
    have hijW := isLogspaceComputableFn_weakenLast hij1
    exact isLogspaceComputableFn_congr (fun _ _ => rfl)
      (ls_ifLt (ls_proj (Fin.last (k + 1))) (ls_const 1)
        (ls_add (ls_add (ls_add (ls_optPrepOut hdW hmW hBW) (ls_mul hmW (ls_mul hmW hmW)))
          (ls_mul (ls_mod hijW hmW) hmW)) (ls_div hijW hmW)) (ls_const 0))
  refine hasParamDirectCircuitGen_congr (fun n q => rfl)
    (scPipeDirect_hasParamDirectGen _ _
      (scShare_hasParamDirectGen _ _ hnotI
        (scShare_hasParamDirectGen _ _ hnotJ (scShare_hasParamDirectGen _ _ hrIJ hrJI)))
      hand4)

private lemma optIsRepSC_gen {k : ℕ} (d m B : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p)
    (hd : IsLogspaceComputableFn k d) (hm : IsLogspaceComputableFn k m)
    (hB : IsLogspaceComputableFn k B) :
    HasParamDirectCircuitGen k (fun n p => (optIsRepSC (d n p) (m n p) (B n p) (Nat.ne_of_gt (hm_pos n p))).c) := by
  dsimp only [optIsRepSC]
  refine scCastOut_gen (fun n p => mul_one (m n p)) _ ?_
  refine scArray_gen_clamped
    (fun n p => optNi (d n p) (m n p) (B n p)) (fun _ _ => 1) m hm_pos _
    (ls_optNi hd hm hB) (ls_const 1) hm ?_
  let d1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => d n (fun j => q j.castSucc)
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n (fun j => q j.castSucc)
  let B1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => B n (fun j => q j.castSucc)
  have hd1 : IsLogspaceComputableFn (k + 1) d1 := isLogspaceComputableFn_weakenLast hd
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hB1 : IsLogspaceComputableFn (k + 1) B1 := isLogspaceComputableFn_weakenLast hB
  let r1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q =>
    (optFin (q (Fin.last k)) (m1 n q) (hm_pos n _)).1
  have hr1 : IsLogspaceComputableFn (k + 1) r1 :=
    ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last k)) hm1
  have hsame1 := optSameSCCSC_gen d1 m1 B1 (fun n q => hm_pos n _) hd1 hm1 hB1
  have hrow : HasParamDirectCircuitGen (k + 1) (fun n q =>
      (scPipe (optSameSCCSC (d1 n q) (m1 n q) (B1 n q) (Nat.ne_of_gt (hm_pos n _)))
        (scWire (m1 n q) (m1 n q) id) fun j =>
          ⟨r1 n q * m1 n q + j.1,
            mul_add_lt_mul_left (optFin (q (Fin.last k)) (m1 n q) (hm_pos n _)).2 j.2⟩).c) := by
    refine scPipe_hasParamDirectGen _ _ _ hsame1 (scWireId_gen m1 hm1) ?_
    have hmW := isLogspaceComputableFn_weakenLast hm1
    have hrW := isLogspaceComputableFn_weakenLast hr1
    exact isLogspaceComputableFn_congr (fun _ _ => rfl)
      (ls_ifLt (ls_proj (Fin.last (k + 1))) hmW
        (ls_add (ls_mul hrW hmW) (ls_proj (Fin.last (k + 1)))) (ls_const 0))
  have hprio : HasParamDirectCircuitGen (k + 1) (fun n q => priorityFirstCircuit (m1 n q)) :=
    priorityFirstCircuit_hasParamDirectGen m1 hm1
  have hfirst := scPipeDirect_hasParamDirectGen _
    (fun n q => scOf (priorityFirstCircuit (m1 n q))
      (priorityFirstCircuit_numInputs (m1 n q)) (priorityFirstCircuit_numOutputs (m1 n q)))
    hrow hprio
  refine hasParamDirectCircuitGen_congr (fun n q => rfl)
    (scPipe_hasParamDirectGen _ _ _ hfirst (scWireId_gen (fun _ _ => 1) (ls_const 1)) ?_)
  exact isLogspaceComputableFn_congr (fun _ _ => rfl)
    (ls_ifLt (ls_proj (Fin.last (k + 1))) (ls_const 1)
      (isLogspaceComputableFn_weakenLast hr1) (ls_const 0))

private lemma optPredCountSC_gen {k : ℕ} (Nfn d m B : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p)
    (hN : IsLogspaceComputableFn k Nfn) (hd : IsLogspaceComputableFn k d)
    (hm : IsLogspaceComputableFn k m) (hB : IsLogspaceComputableFn k B) :
    HasParamDirectCircuitGen k (fun n p => (optPredCountSC (Nfn n p) (d n p) (m n p) (B n p)).c) := by
  dsimp only [optPredCountSC]
  refine scArray_gen_clamped
    (fun n p => optNi (d n p) (m n p) (B n p)) (fun n p => optWSum (Nfn n p)) m hm_pos _
    (ls_optNi hd hm hB) (ls_optWSum hN) hm ?_
  let Nfn1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => Nfn n (fun j => q j.castSucc)
  let d1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => d n (fun j => q j.castSucc)
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n (fun j => q j.castSucc)
  let B1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => B n (fun j => q j.castSucc)
  have hN1 : IsLogspaceComputableFn (k + 1) Nfn1 := isLogspaceComputableFn_weakenLast hN
  have hd1 : IsLogspaceComputableFn (k + 1) d1 := isLogspaceComputableFn_weakenLast hd
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hB1 : IsLogspaceComputableFn (k + 1) B1 := isLogspaceComputableFn_weakenLast hB
  let r1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q =>
    (optFin (q (Fin.last k)) (m1 n q) (hm_pos n _)).1
  have hr1 : IsLogspaceComputableFn (k + 1) r1 :=
    ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last k)) hm1
  have hbase1 := optSCCBaseSC_gen d1 m1 B1 hd1 hm1 hB1
  have hpop1 := popcountCircuit_hasParamDirectGen m1 (fun n q => optWSum (Nfn1 n q)) hm1 (ls_optWSum hN1)
  refine hasParamDirectCircuitGen_congr (fun n q => rfl)
    (scPipe_hasParamDirectGen _ _ _ hbase1 hpop1 ?_)
  have hdW := isLogspaceComputableFn_weakenLast hd1
  have hmW := isLogspaceComputableFn_weakenLast hm1
  have hBW := isLogspaceComputableFn_weakenLast hB1
  have hrW := isLogspaceComputableFn_weakenLast hr1
  exact isLogspaceComputableFn_congr (fun _ _ => rfl)
    (ls_ifLt (ls_proj (Fin.last (k + 1))) hmW
      (ls_add (ls_add (ls_add (ls_optPrepOut hdW hmW hBW) (ls_mul hmW (ls_mul hmW hmW)))
        (ls_mul (ls_proj (Fin.last (k + 1))) hmW)) hrW) (ls_const 0))

private lemma optCompWordsSC_gen {k : ℕ} (Nfn d m B : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p)
    (hN : IsLogspaceComputableFn k Nfn) (hd : IsLogspaceComputableFn k d)
    (hm : IsLogspaceComputableFn k m) (hB : IsLogspaceComputableFn k B) :
    HasParamDirectCircuitGen k (fun n p => (optCompWordsSC (Nfn n p) (d n p) (m n p) (B n p)
      (Nat.ne_of_gt (hm_pos n p))).c) := by
  dsimp only [optCompWordsSC]
  refine scArray_gen_clamped
    (fun n p => optNi (d n p) (m n p) (B n p)) (fun n p => optCWStride (Nfn n p) (m n p)) m hm_pos _
    (ls_optNi hd hm hB) (ls_optCWStride hN hm) hm ?_
  let Nfn1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => Nfn n (fun j => q j.castSucc)
  let d1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => d n (fun j => q j.castSucc)
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n (fun j => q j.castSucc)
  let B1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => B n (fun j => q j.castSucc)
  have hN1 : IsLogspaceComputableFn (k + 1) Nfn1 := isLogspaceComputableFn_weakenLast hN
  have hd1 : IsLogspaceComputableFn (k + 1) d1 := isLogspaceComputableFn_weakenLast hd
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hB1 : IsLogspaceComputableFn (k + 1) B1 := isLogspaceComputableFn_weakenLast hB
  let r1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q =>
    (optFin (q (Fin.last k)) (m1 n q) (hm_pos n _)).1
  have hr1 : IsLogspaceComputableFn (k + 1) r1 :=
    ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last k)) hm1
  have hps1 : HasParamDirectCircuitGen (k + 1) (fun n q =>
      (scShare (clearDenomStageSC (d1 n q) (m1 n q) (B1 n q))
        (optSameSCCSC (d1 n q) (m1 n q) (B1 n q) (Nat.ne_of_gt (hm_pos n _)))).c) :=
    scShare_hasParamDirectGen _ _
      (clearDenomStageCircuit_hasParamDirectGen_param d1 m1 B1 hd1 hm1 hB1)
      (optSameSCCSC_gen d1 m1 B1 (fun n q => hm_pos n _) hd1 hm1 hB1)
  have hcw1 : HasParamDirectCircuitGen (k + 1) (fun n q =>
      (componentWordSC (m1 n q) (optWT (d1 n q) (B1 n q)) (optWSum (Nfn1 n q))).c) :=
    componentWordCircuit_hasParamDirectGen m1 (fun n q => optWT (d1 n q) (B1 n q))
      (fun n q => optWSum (Nfn1 n q)) hm1 (ls_optWT hd1 hB1) (ls_optWSum hN1)
  let cNi1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q =>
    compNi (m1 n q) (optWT (d1 n q) (B1 n q))
  have hcNi1 : IsLogspaceComputableFn (k + 1) cNi1 :=
    ls_add (ls_add hm1 (ls_mul (ls_mul hm1 hm1) (ls_optWT hd1 hB1))) hm1
  have hraw1 : HasParamDirectCircuitGen (k + 1) (fun n q =>
      (optCompWordRawRSC (Nfn1 n q) (d1 n q) (m1 n q) (B1 n q) (Nat.ne_of_gt (hm_pos n _))
        (optFin (q (Fin.last k)) (m1 n q) (hm_pos n _))).c) := by
    dsimp only [optCompWordRawRSC]
    refine scPipe_hasParamDirectGen _ _ _ hps1 hcw1 ?_
    have hdW := isLogspaceComputableFn_weakenLast hd1
    have hmW := isLogspaceComputableFn_weakenLast hm1
    have hBW := isLogspaceComputableFn_weakenLast hB1
    have hrW := isLogspaceComputableFn_weakenLast hr1
    have hcNiW := isLogspaceComputableFn_weakenLast hcNi1
    have hbW := ls_proj (k := k + 2) (Fin.last (k + 1))
    have hmmWT := ls_add hmW (ls_mul (ls_mul hmW hmW) (ls_optWT hdW hBW))
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (ls_ifLt hbW hcNiW
        (ls_ifLt hbW hmW hbW
          (ls_ifLt hbW hmmWT
            (ls_add (ls_optTNumOff hdW hmW hBW) (ls_sub hbW hmW))
            (ls_add (ls_add (ls_optPrepOut hdW hmW hBW) (ls_mul hrW hmW)) (ls_sub hbW hmmWT))))
        (ls_const 0))
    dsimp only [hbW, hmmWT, cNi1, compNi]
    split_ifs <;> rfl
  have hisRep1 := optIsRepSC_gen d1 m1 B1 (fun n q => hm_pos n _) hd1 hm1 hB1
  have hmask1 := maskCircuit_hasParamDirectGen (fun n q => optCWStride (Nfn1 n q) (m1 n q))
    (ls_optCWStride hN1 hm1)
  refine hasParamDirectCircuitGen_congr (fun n q => rfl)
    (scPipe_hasParamDirectGen _ _ _ (scShare_hasParamDirectGen _ _ hisRep1 hraw1) hmask1 ?_)
  have hNW := isLogspaceComputableFn_weakenLast hN1
  have hmW := isLogspaceComputableFn_weakenLast hm1
  have hrW := isLogspaceComputableFn_weakenLast hr1
  have hbW := ls_proj (k := k + 2) (Fin.last (k + 1))
  refine isLogspaceComputableFn_congr (fun n q => ?_)
    (ls_ifLt hbW (ls_add (ls_const 1) (ls_optCWStride hNW hmW))
      (ls_ifEq hbW (ls_const 0) hrW (ls_add hmW (ls_sub hbW (ls_const 1))))
      (ls_const 0))
  dsimp only [hbW]
  split_ifs <;> rfl

private lemma schemaOptCompSC_gen {k : ℕ} (Nfn d m B : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hd_pos : ∀ n p, 0 < d n p) (hb_pos : ∀ n p, 0 < B n p)
    (hN : IsLogspaceComputableFn k Nfn) (hd : IsLogspaceComputableFn k d)
    (hm : IsLogspaceComputableFn k m) (hB : IsLogspaceComputableFn k B) :
    HasParamDirectCircuitGen k (fun n p =>
      (schemaOptCompSC (Nfn n p) (d n p) (m n p) (B n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hd_pos n p)) (Nat.ne_of_gt (hb_pos n p))).c) :=
  scShare_hasParamDirectGen _ _
    (scShare_hasParamDirectGen _ _
      (optIsRepSC_gen d m B hm_pos hd hm hB)
      (optPredCountSC_gen Nfn d m B hm_pos hN hd hm hB))
    (optCompWordsSC_gen Nfn d m B hm_pos hN hd hm hB)


/-! #### Stage 5B: `schemaOptPrefixSC` (Reverse Topological Prefix Sums + Total Length + `optRank`) -/

private lemma filter_finRange_map_sum {m : ℕ} (p : Fin m → Bool) (g : Fin m → ℕ) :
    (((List.finRange m).filter p).map g).sum = ∑ i : Fin m, if p i then g i else 0 := by
  have h1 : ∀ (l : List (Fin m)), ((l.filter p).map g).sum =
      (l.map fun i => if p i then g i else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases hp : p a
      · simp [ih]
      · simp [ih]
  rw [h1, ← Fin.sum_univ_def]

private lemma flatMap_getElem_iff_take {α β : Type*} (S : List α) (f : α → List β) :
    (∀ (i : ℕ) (hi : i < S.length) (k : ℕ) (hk : k < (f (S[i]'hi)).length),
      ∃ hlt : ((S.take i).flatMap f).length + k < (S.flatMap f).length,
        (S.flatMap f)[((S.take i).flatMap f).length + k]'hlt = (f (S[i]'hi))[k]'hk) ∧
    (∀ (t : ℕ) (ht : t < (S.flatMap f).length),
      ∃ (i : ℕ) (hi : i < S.length) (k : ℕ) (hk : k < (f (S[i]'hi)).length),
        ((S.take i).flatMap f).length + k = t ∧
        (S.flatMap f)[t]'ht = (f (S[i]'hi))[k]'hk) ∧
    (∀ (i₁ i₂ : ℕ) (hi₁ : i₁ < S.length) (hi₂ : i₂ < S.length)
       (k₁ k₂ : ℕ) (hk₁ : k₁ < (f (S[i₁]'hi₁)).length) (hk₂ : k₂ < (f (S[i₂]'hi₂)).length),
      ((S.take i₁).flatMap f).length + k₁ = ((S.take i₂).flatMap f).length + k₂ →
      i₁ = i₂ ∧ k₁ = k₂) := by
  have hsplit : ∀ (L : List α) (i : ℕ) (hi : i < L.length),
      L = L.take i ++ (L[i]'hi :: L.drop (i + 1)) := fun L i hi => by
    have h1 := (List.take_append_drop i L).symm
    rw [List.drop_eq_getElem_cons hi] at h1
    exact h1
  refine ⟨?_, ?_, ?_⟩
  · intro i hi k hk
    have hS : S.flatMap f = (S.take i).flatMap f ++ (f (S[i]'hi) ++ (S.drop (i + 1)).flatMap f) := by
      conv_lhs => rw [hsplit S i hi]
      rw [List.flatMap_append, List.flatMap_cons]
    have hlt : ((S.take i).flatMap f).length + k < (S.flatMap f).length := by
      rw [hS, List.length_append, List.length_append]; omega
    refine ⟨hlt, ?_⟩
    have hget : (S.flatMap f)[((S.take i).flatMap f).length + k]'hlt =
        ((S.take i).flatMap f ++ (f (S[i]'hi) ++ (S.drop (i + 1)).flatMap f))[((S.take i).flatMap f).length + k]'(by rw [← hS]; exact hlt) := by
      congr 1
    rw [hget, List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem_append_left hk]
  · induction S with
    | nil => intro t ht; simp at ht
    | cons a rest ih =>
      intro t ht
      rw [List.flatMap_cons] at ht
      by_cases hlt : t < (f a).length
      · refine ⟨0, by simp, t, hlt, by simp, ?_⟩
        have hget : ((a :: rest).flatMap f)[t]'(by rw [List.flatMap_cons]; exact ht) =
            (f a ++ rest.flatMap f)[t]'ht := by congr 1
        rw [hget, List.getElem_append_left hlt]; rfl
      · have ht' : t - (f a).length < (rest.flatMap f).length := by
          rw [List.length_append] at ht; omega
        obtain ⟨i, hi, k, hk, hpos, hval⟩ := ih (t - (f a).length) ht'
        refine ⟨i + 1, by simp [hi], k, by simpa using hk, ?_, ?_⟩
        · simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]; omega
        · have hget : ((a :: rest).flatMap f)[t]'(by rw [List.flatMap_cons]; exact ht) =
              (f a ++ rest.flatMap f)[t]'ht := by congr 1
          rw [hget, List.getElem_append_right (by omega)]
          exact hval
  · intro i₁ i₂ hi₁ hi₂ k₁ k₂ hk₁ hk₂ heq
    have hmono : ∀ (a b : ℕ) (ha : a < S.length) (hb : b < S.length), a < b →
        ((S.take a).flatMap f).length + (f (S[a]'ha)).length ≤ ((S.take b).flatMap f).length := by
      intro a b ha hb hab
      have htake_b : S.take b = S.take a ++ (S[a]'ha :: (S.drop (a + 1)).take (b - (a + 1))) := by
        have h1 : S.take b = (S.take b).take a ++ ((S.take b)[a]'(by rw [List.length_take]; omega) ::
            (S.take b).drop (a + 1)) := hsplit (S.take b) a (by rw [List.length_take]; omega)
        rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hab), List.getElem_take,
            List.drop_take] at h1
        exact h1
      rw [htake_b, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append]
      omega
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have := hmono i₁ i₂ hi₁ hi₂ hlt; omega
    · exact ⟨rfl, by omega⟩
    · have := hmono i₂ i₁ hi₂ hi₁ hgt; omega

private lemma sccRepsList_order_and_prefix {d m : ℕ} [NeZero d]
    (P : Fin m → Matrix (Fin d) (Fin d) ℚ) :
    let isRep (r : Fin m) : Bool := (!isIdMat (P r)) && decide (sccRep P r = r)
    let lt : Fin m → Fin m → Prop := fun a b =>
      predCount P b < predCount P a ∨ (predCount P a = predCount P b ∧ a.1 < b.1)
    let repWord (r : Fin m) : List (Fin m) := if isRep r then componentWord P r else []
    (sccRepsList P).Nodup ∧
    (∀ r : Fin m, r ∈ sccRepsList P ↔ isRep r = true) ∧
    (optWord P).length = ∑ r : Fin m, (repWord r).length ∧
    (∀ (i : ℕ) (hi : i < (sccRepsList P).length),
      (((sccRepsList P).take i).flatMap (componentWord P)).length =
        ∑ r' : Fin m, if isRep r' && decide (lt r' ((sccRepsList P)[i]'hi)) then (repWord r').length else 0) := by
  intro isRep lt repWord
  let base : List (Fin m) := (List.finRange m).filter isRep
  let le : Fin m → Fin m → Bool := fun a b => decide (lt a b ∨ a = b)
  have hle_eq : ∀ a b : Fin m, revTopoLe P a b = le a b := fun a b => by
    apply Bool.eq_iff_iff.mpr
    by_cases hab : a = b
    · subst hab; simp [revTopoLe, le]
    · have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
      simp only [revTopoLe, le, lt, hab, or_false, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq]
      omega
  have hle_rel : (fun a b : Fin m => revTopoLe P a b = true) = (fun a b : Fin m => le a b = true) := by
    funext a b; rw [hle_eq]
  have hS_eq : sccRepsList P = base.insertionSort (fun a b => le a b = true) := by
    dsimp only [sccRepsList, base, isRep]; simp only [hle_eq]
  have hperm : (sccRepsList P).Perm base := hS_eq ▸ List.perm_insertionSort _ base
  have hbase_nd : base.Nodup := (List.nodup_finRange m).filter isRep
  have hS_nd : (sccRepsList P).Nodup := hperm.nodup_iff.mpr hbase_nd
  have hS_mem : ∀ r : Fin m, r ∈ sccRepsList P ↔ isRep r = true := fun r => by
    rw [hperm.mem_iff]; simp [base]
  have hirr : ∀ a, ¬ lt a a := fun a h => by dsimp only [lt] at h; omega
  have htrans : ∀ a b c, lt a b → lt b c → lt a c := fun a b c hab hbc => by
    dsimp only [lt] at hab hbc ⊢; omega
  have htot : ∀ a b : Fin m, a ≠ b → lt a b ∨ lt b a := fun a b hab => by
    have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
    dsimp only [lt]; omega
  have hle_trans : ∀ a b c, le a b = true → le b c = true → le a c = true := fun a b c hab hbc => by
    simp only [le, decide_eq_true_eq] at hab hbc ⊢
    rcases hab with hab | rfl <;> rcases hbc with hbc | rfl
    · exact Or.inl (htrans a b c hab hbc)
    · exact Or.inl hab
    · exact Or.inl hbc
    · exact Or.inr rfl
  have hle_total : ∀ a b, le a b = true ∨ le b a = true := fun a b => by
    simp only [le, decide_eq_true_eq]
    by_cases hab : a = b
    · exact Or.inl (Or.inr hab)
    · rcases htot a b hab with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
  have : IsTrans (Fin m) (fun a b => le a b = true) := ⟨hle_trans⟩
  have : Std.Total (fun a b => le a b = true) := ⟨hle_total⟩
  have hS_pw : (sccRepsList P).Pairwise (fun a b => le a b = true) :=
    hS_eq ▸ List.pairwise_insertionSort (fun a b => le a b = true) base
  have htot_len : (optWord P).length = ∑ r : Fin m, (repWord r).length := by
    dsimp only [optWord]
    rw [List.length_flatMap, (hperm.map (fun r => (componentWord P r).length)).sum_eq]
    dsimp only [base]
    rw [filter_finRange_map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [repWord]; cases isRep r <;> simp
  refine ⟨hS_nd, hS_mem, htot_len, fun i hi => ?_⟩
  let r : Fin m := (sccRepsList P)[i]'hi
  have hlt_iff : ∀ (j : ℕ) (hj : j < (sccRepsList P).length), lt ((sccRepsList P)[j]'hj) r ↔ j < i := by
    intro j hj
    constructor
    · intro hlt_jr
      by_contra hge
      have hle_ij : i ≤ j := by omega
      rcases eq_or_lt_of_le hle_ij with rfl | hlt_ij
      · exact hirr _ hlt_jr
      · have hp := (List.pairwise_iff_getElem.mp hS_pw) i j hi hj hlt_ij
        simp only [le, decide_eq_true_eq] at hp
        rcases hp with h | h
        · exact hirr _ (htrans _ _ _ h hlt_jr)
        · change r = (sccRepsList P)[j]'hj at h; rw [← h] at hlt_jr; exact hirr _ hlt_jr
    · intro hj_lt
      have hp := (List.pairwise_iff_getElem.mp hS_pw) j i hj hi hj_lt
      simp only [le, decide_eq_true_eq] at hp
      rcases hp with h | h
      · exact h
      · exfalso
        have hinj := (List.nodup_iff_injective_getElem.mp hS_nd) (a₁ := ⟨j, hj⟩) (a₂ := ⟨i, hi⟩) h
        have : j = i := congrArg Fin.val hinj
        omega
  have htake_eq : (sccRepsList P).take i = (sccRepsList P).filter fun a => decide (lt a r) := by
    have htd : sccRepsList P = (sccRepsList P).take i ++ (sccRepsList P).drop i :=
      (List.take_append_drop i (sccRepsList P)).symm
    conv_rhs => rw [htd, List.filter_append]
    have h1 : ((sccRepsList P).take i).filter (fun a => decide (lt a r)) = (sccRepsList P).take i := by
      rw [List.filter_eq_self]
      intro a ha
      rw [List.mem_iff_getElem] at ha
      obtain ⟨j, hj, rfl⟩ := ha
      have hj_i : j < i := by rw [List.length_take] at hj; omega
      have hj_S : j < (sccRepsList P).length := lt_trans hj_i hi
      simp only [List.getElem_take, decide_eq_true_eq]
      exact (hlt_iff j hj_S).mpr hj_i
    have h2 : ((sccRepsList P).drop i).filter (fun a => decide (lt a r)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      rw [List.mem_iff_getElem] at ha
      obtain ⟨j, hj, rfl⟩ := ha
      have hj_S : i + j < (sccRepsList P).length := by rw [List.length_drop] at hj; omega
      simp only [List.getElem_drop, decide_eq_true_eq]
      intro hlt_a
      have := (hlt_iff (i + j) hj_S).mp hlt_a
      omega
    rw [h1, h2, List.append_nil]
  rw [htake_eq, List.length_flatMap]
  have hperm_f : ((sccRepsList P).filter fun a => decide (lt a r)).Perm
      (base.filter fun a => decide (lt a r)) := hperm.filter _
  rw [(hperm_f.map (fun a => (componentWord P a).length)).sum_eq]
  dsimp only [base]
  rw [List.filter_filter, filter_finRange_map_sum]
  refine Finset.sum_congr rfl fun r' _ => ?_
  dsimp only [repWord]
  cases hr' : isRep r' <;> cases hlt' : decide (lt r' r) <;> simp

def optEarlierLenSC (N d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0)
    (r r' : Fin m) : SC (optNi d m B) (optWSum N) :=
  let ni := optNi d m B
  let wSum := optWSum N
  let cwStride := optCWStride N m
  let compOut := schemaOptCompOut N m
  let comp := schemaOptCompSC N d m B hm0 hd0 hb0
  let ltSC := scOf (ltNatCircuit wSum) (ltNatCircuit_numInputs wSum) (ltNatCircuit_numOutputs wSum)
  let eqSC := scOf (eqBitsCircuit wSum) (eqBitsCircuit_numInputs wSum) (eqBitsCircuit_numOutputs wSum)
  let and1SC := scOf (bitwiseOpCircuit 1 true)
    (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true)
  let or1SC := scOf (bitwiseOpCircuit 1 false)
    (bitwiseOpCircuit_numInputs 1 false) (bitwiseOpCircuit_numOutputs 1 false)
  let maskWSumSC := scOf (maskCircuit wSum) (maskCircuit_numInputs wSum) (maskCircuit_numOutputs wSum)
  let ltPred := scPipe comp ltSC fun b =>
    if hb : b.1 < wSum then
      have hProd := mul_add_lt_mul_left r.2 hb
      ⟨m + r.1 * wSum + b.1, by dsimp only [schemaOptCompOut, wSum] at *; omega⟩
    else
      have hProd := mul_add_lt_mul_left r'.2 (by omega : b.1 - wSum < wSum)
      ⟨m + r'.1 * wSum + (b.1 - wSum), by dsimp only [schemaOptCompOut, wSum] at *; omega⟩
  let eqPred := scPipe comp eqSC fun b =>
    if hb : b.1 < wSum then
      have hProd := mul_add_lt_mul_left r.2 hb
      ⟨m + r.1 * wSum + b.1, by dsimp only [schemaOptCompOut, wSum] at *; omega⟩
    else
      have hProd := mul_add_lt_mul_left r'.2 (by omega : b.1 - wSum < wSum)
      ⟨m + r'.1 * wSum + (b.1 - wSum), by dsimp only [schemaOptCompOut, wSum] at *; omega⟩
  let idxLt := scConst ni 1 (fun _ => decide (r'.1 < r.1))
  let tie := scPipeDirect (scCastOut (by decide : 1 + 1 = 2 * 1) (scShare eqPred idxLt)) and1SC
  let before := scPipeDirect (scCastOut (by decide : 1 + 1 = 2 * 1) (scShare ltPred tie)) or1SC
  let isBefore := scPipe (scShare comp before) and1SC fun b =>
    if b.1 = 0 then ⟨r'.1, by have := r'.2; dsimp only [schemaOptCompOut]; omega⟩
    else ⟨compOut, by omega⟩
  scPipe (scShare isBefore comp) maskWSumSC fun b =>
    if hb0 : b.1 = 0 then ⟨0, by omega⟩
    else
      have hb2 : b.1 - 1 < cwStride := by
        have := b.2; dsimp only [cwStride, optCWStride, wSum] at *; omega
      have hProd := mul_add_lt_mul_left r'.2 hb2
      ⟨1 + (m + m * wSum) + r'.1 * cwStride + (b.1 - 1),
        by dsimp only [schemaOptCompOut, cwStride, optCWStride, wSum] at *; omega⟩

def optStartPosRSC (N d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0)
    (r : Fin m) : SC (optNi d m B) (optWSum N) :=
  let wSum := optWSum N
  let earlierLens := scArray (optNi d m B) wSum m (optEarlierLenSC N d m B hm0 hd0 hb0 r)
  let iterAddSC := scOf (iterAddCircuit m wSum)
    (iterAddCircuit_numInputs m wSum) (iterAddCircuit_numOutputs m wSum)
  scPipe (scPipeDirect earlierLens iterAddSC) (scWire wSum wSum id) fun b => ⟨b.1, by omega⟩

def optStartPosSC (N d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) :
    SC (optNi d m B) (m * optWSum N) :=
  scArray (optNi d m B) (optWSum N) m (optStartPosRSC N d m B hm0 hd0 hb0)

def optTotalLenSC (N d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) :
    SC (optNi d m B) (optWSum N) :=
  let wSum := optWSum N
  let cwStride := optCWStride N m
  let comp := schemaOptCompSC N d m B hm0 hd0 hb0
  let lensArr := scArray (optNi d m B) wSum m fun r =>
    scPipe comp (scWire wSum wSum id) fun b =>
      have hb2 : b.1 < cwStride := by
        have := b.2; dsimp only [cwStride, optCWStride, wSum] at *; omega
      have hProd := mul_add_lt_mul_left r.2 hb2
      ⟨m + m * wSum + r.1 * cwStride + b.1, by dsimp only [schemaOptCompOut, cwStride, optCWStride, wSum] at *; omega⟩
  let iterAddSC := scOf (iterAddCircuit m wSum)
    (iterAddCircuit_numInputs m wSum) (iterAddCircuit_numOutputs m wSum)
  scPipe (scPipeDirect lensArr iterAddSC) (scWire wSum wSum id) fun b => ⟨b.1, by omega⟩

def optSSC (N d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) :
    SC (optNi d m B) (optWSum N) :=
  let wSum := optWSum N
  let dConst := scConst (optNi d m B) wSum (fun b => decide ((d / 2 ^ b.1) % 2 = 1))
  let subWSumSC := scOf (subTwosCircuit wSum)
    (subTwosCircuit_numInputs wSum) (subTwosCircuit_numOutputs wSum)
  scPipeDirect (scCastOut (two_mul wSum).symm (scShare dConst (optTotalLenSC N d m B hm0 hd0 hb0))) subWSumSC

def optCompWordsOnlySC (N d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) :
    SC (optNi d m B) (m * optCWStride N m) :=
  let cw := m * optCWStride N m
  scPipe (schemaOptCompSC N d m B hm0 hd0 hb0) (scWire cw cw id) fun b =>
    ⟨m + m * optWSum N + b.1, by dsimp only [schemaOptCompOut, cw]; omega⟩

def schemaOptPrefixSC (N d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) :
    SC (optNi d m B) (schemaOptPfxOut N m) :=
  scShare
    (scShare
      (scShare (optSSC N d m B hm0 hd0 hb0) (optTotalLenSC N d m B hm0 hd0 hb0))
      (optStartPosSC N d m B hm0 hd0 hb0))
    (optCompWordsOnlySC N d m B hm0 hd0 hb0)

private def schemaOptPrefixCircuit (N d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) :
    BoolCircuit :=
  (schemaOptPrefixSC N d m B hm0 hd0 hb0).c

@[simp] private lemma schemaOptPrefixCircuit_numInputs (N d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0)
    (hb0 : B ≠ 0) :
    (schemaOptPrefixCircuit N d m B hm0 hd0 hb0).numInputs = m * d * d * (2 * B + 1) :=
  (schemaOptPrefixSC N d m B hm0 hd0 hb0).hIn

@[simp] private lemma schemaOptPrefixCircuit_numOutputs (N d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0)
    (hb0 : B ≠ 0) :
    (schemaOptPrefixCircuit N d m B hm0 hd0 hb0).numOutputs = schemaOptPfxOut N m :=
  (schemaOptPrefixSC N d m B hm0 hd0 hb0).hOut

private lemma optStartPosSC_size :
    ∃ p : Polynomial ℕ, ∀ N d m B (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0),
      d ≤ N → m ≤ N → B ≤ N →
      (optStartPosSC N d m B hm0 hd0 hb0).c.size ≤ p.eval N := by
  obtain ⟨pc, hpc⟩ := schemaOptCompSC_size
  obtain ⟨plt, hplt⟩ := ltNatCircuit_size
  obtain ⟨pia, hpia⟩ := iterAddCircuit_correct_and_uniform.2.2.1
  let pIn : Polynomial ℕ :=
    Polynomial.C 4 * pc + plt.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 10) +
    Polynomial.C 60 * Polynomial.X + Polynomial.C 400
  let pR : Polynomial ℕ :=
    Polynomial.X * (pIn + Polynomial.C 1) + pia.comp (Polynomial.C 3 * Polynomial.X + Polynomial.C 10) +
    Polynomial.C 2 * Polynomial.X + Polynomial.C 20
  refine ⟨Polynomial.X * (pR + Polynomial.C 1) + Polynomial.C 10,
    fun N d m B hm0 hd0 hb0 hd hm hB => ?_⟩
  dsimp only [optStartPosSC]
  have hcomp := hpc N d m B hm0 hd0 hb0 hd hm hB
  have hws := (optWOut_bounds N).2.2.2.1
  have hlt := le_trans (hplt (optWSum N)) (nat_poly_eval_mono plt (by omega : optWSum N ≤ 2 * N + 10))
  have heq := eqBitsCircuit_size (optWSum N)
  have hmask := maskCircuit_size (optWSum N)
  have hand := bitwiseOpCircuit_size 1 true
  have hor := bitwiseOpCircuit_size 1 false
  have hia := le_trans (hpia m (optWSum N)) (nat_poly_eval_mono pia (by omega : m + optWSum N ≤ 3 * N + 10))
  have harr := scArray_size_le (optNi d m B) (optWSum N) m (optStartPosRSC N d m B hm0 hd0 hb0)
    (pR.eval N) fun r => by
      dsimp only [optStartPosRSC]
      simp only [scPipe_size, scPipeDirect_size, scWire_size, scOf]
      have hinner := scArray_size_le (optNi d m B) (optWSum N) m (optEarlierLenSC N d m B hm0 hd0 hb0 r)
        (pIn.eval N) fun r' => by
        dsimp only [optEarlierLenSC, pIn]
        simp only [scPipe_size, scPipeDirect_size, scCastOut_size, scShare_size, scConst_size, scOf,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C]
        omega
      have hmul : m * (pIn.eval N + 1) ≤ N * (pIn.eval N + 1) := Nat.mul_le_mul_right _ hm
      dsimp only [pR]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C]
      omega
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  exact le_trans harr (by nlinarith)

private lemma optEarlierLenSC_depth :
    ∃ c : ℕ, ∀ N d m B (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) (r r' : Fin m),
      d ≤ N → m ≤ N → B ≤ N →
      (optEarlierLenSC N d m B hm0 hd0 hb0 r r').c.circuitDepth ≤ c * (Nat.log 2 (N + 2)) ^ 2 := by
  obtain ⟨cc, hcc⟩ := schemaOptCompSC_depth
  obtain ⟨clt, hclt⟩ := ltNatCircuit_circuitDepth
  refine ⟨cc + 8 * clt + 30, fun N d m B hm0 hd0 hb0 r r' hd hm hB => ?_⟩
  let L := (Nat.log 2 (N + 2)) ^ 2
  have hlog1 : 1 ≤ Nat.log 2 (N + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : Nat.log 2 (N + 2) ≤ L := by dsimp only [L]; nlinarith
  have hL1 : 1 ≤ L := le_trans hlog1 hsq
  have hcomp : (schemaOptCompSC N d m B hm0 hd0 hb0).c.circuitDepth ≤ cc * L := hcc N d m B hm0 hd0 hb0 hd hm hB
  have hws := (optWOut_bounds N).2.2.2.1
  have hlogW : Nat.log 2 (optWSum N + 2) ≤ 8 * Nat.log 2 (N + 2) :=
    log2_le_mul_of_le_pow (by omega) (by omega) (by
      have : (N + 2) ^ 4 = N ^ 4 + 8 * N ^ 3 + 24 * N ^ 2 + 32 * N + 16 := by ring
      omega : optWSum N + 2 ≤ (N + 2) ^ 4)
  have hlt : (ltNatCircuit (optWSum N)).circuitDepth ≤ (8 * clt) * L := by
    have h1 := le_trans (hclt (optWSum N)) (Nat.mul_le_mul_left clt hlogW)
    have h2 : clt * (8 * Nat.log 2 (N + 2)) ≤ clt * (8 * L) := Nat.mul_le_mul_left clt (Nat.mul_le_mul_left 8 hsq)
    linarith [show clt * (8 * L) = (8 * clt) * L by ring]
  have heq : (eqBitsCircuit (optWSum N)).circuitDepth ≤ 18 * L := by
    have h1 := eqBitsCircuit_circuitDepth (optWSum N)
    have h2 : Nat.log 2 (optWSum N + 1) ≤ 8 * Nat.log 2 (N + 2) := le_trans (Nat.log_mono_right (by omega)) hlogW
    linarith
  have hmask := maskCircuit_circuitDepth (optWSum N)
  have hand := bitwiseOpCircuit_circuitDepth 1 true
  have hor := bitwiseOpCircuit_circuitDepth 1 false
  dsimp only [optEarlierLenSC]
  change _ ≤ _ * L
  refine le_trans (scPipe_depth _ _ _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) 1) _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (max_le (c := (cc + 8 * clt + 26) * L) ?_ (by linarith)) 1) _) ?_
  · refine le_trans (scPipe_depth _ _ _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) 1) _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (max_le (c := (cc + 8 * clt + 24) * L) (by linarith) ?_) 1) _) ?_
    · refine le_trans (scPipeDirect_depth _ _) ?_
      rw [scCastOut_depth]
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) 1) _) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
        (max_le (c := (cc + 8 * clt + 22) * L)
          (le_trans (scPipe_depth _ _ _) (by simp only [scOf]; linarith)) ?_) 1) _) ?_
      · refine le_trans (scPipeDirect_depth _ _) ?_
        rw [scCastOut_depth]
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
          (le_trans (scShare_depth _ _) (max_le (c := (cc + 19) * L)
            (le_trans (scPipe_depth _ _ _) (by simp only [scOf]; linarith))
            (by rw [scConst_depth]; exact Nat.zero_le _))) 1) _) ?_
        simp only [scOf]; linarith
      · simp only [scOf]; linarith
    · simp only [scOf]; linarith
  · simp only [scOf]; linarith

private lemma optStartPosSC_depth :
    ∃ c : ℕ, ∀ N d m B (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0),
      d ≤ N → m ≤ N → B ≤ N →
      (optStartPosSC N d m B hm0 hd0 hb0).c.circuitDepth ≤ c * (Nat.log 2 (N + 2)) ^ 2 := by
  obtain ⟨ce, hce⟩ := optEarlierLenSC_depth
  obtain ⟨cia, hcia⟩ := iterAddCircuit_correct_and_uniform.2.2.2
  refine ⟨ce + 8 * cia + 6, fun N d m B hm0 hd0 hb0 hd hm hB => ?_⟩
  let L := (Nat.log 2 (N + 2)) ^ 2
  have hlog1 : 1 ≤ Nat.log 2 (N + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : Nat.log 2 (N + 2) ≤ L := by dsimp only [L]; nlinarith
  have hL1 : 1 ≤ L := le_trans hlog1 hsq
  have hws := (optWOut_bounds N).2.2.2.1
  have hlogIA : Nat.log 2 (m + optWSum N + 2) ≤ 8 * Nat.log 2 (N + 2) :=
    log2_le_mul_of_le_pow (by omega) (by omega) (by
      have : (N + 2) ^ 4 = N ^ 4 + 8 * N ^ 3 + 24 * N ^ 2 + 32 * N + 16 := by ring
      omega : m + optWSum N + 2 ≤ (N + 2) ^ 4)
  have hia : (iterAddCircuit m (optWSum N)).circuitDepth ≤ (8 * cia) * L := by
    have h1 := le_trans (hcia m (optWSum N)) (Nat.mul_le_mul_left cia hlogIA)
    have h2 : cia * (8 * Nat.log 2 (N + 2)) ≤ cia * (8 * L) := Nat.mul_le_mul_left cia (Nat.mul_le_mul_left 8 hsq)
    linarith [show cia * (8 * L) = (8 * cia) * L by ring]
  dsimp only [optStartPosSC]
  refine scArray_depth_le (optNi d m B) (optWSum N) m (optStartPosRSC N d m B hm0 hd0 hb0) _ fun r => ?_
  dsimp only [optStartPosRSC]
  change _ ≤ _ * L
  refine le_trans (scPipe_depth _ _ _) ?_
  rw [scWire_depth]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipeDirect_depth _ _) 1) 0) ?_
  have hinner : (scArray (optNi d m B) (optWSum N) m (optEarlierLenSC N d m B hm0 hd0 hb0 r)).c.circuitDepth ≤ ce * L :=
    scArray_depth_le (optNi d m B) (optWSum N) m (optEarlierLenSC N d m B hm0 hd0 hb0 r) _
      fun r' => hce N d m B hm0 hd0 hb0 r r' hd hm hB
  simp only [scOf]; linarith

private lemma optTotalLenSC_size :
    ∃ p : Polynomial ℕ, ∀ N d m B (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0),
      d ≤ N → m ≤ N → B ≤ N →
      (optTotalLenSC N d m B hm0 hd0 hb0).c.size ≤ p.eval N := by
  obtain ⟨pc, hpc⟩ := schemaOptCompSC_size
  obtain ⟨pia, hpia⟩ := iterAddCircuit_correct_and_uniform.2.2.1
  refine ⟨Polynomial.X * (pc + Polynomial.C 2 * Polynomial.X + Polynomial.C 12) +
      pia.comp (Polynomial.C 3 * Polynomial.X + Polynomial.C 10) + Polynomial.C 2 * Polynomial.X + Polynomial.C 20,
    fun N d m B hm0 hd0 hb0 hd hm hB => ?_⟩
  dsimp only [optTotalLenSC]
  have hcomp := hpc N d m B hm0 hd0 hb0 hd hm hB
  have hws := (optWOut_bounds N).2.2.2.1
  have hia := le_trans (hpia m (optWSum N)) (nat_poly_eval_mono pia (by omega : m + optWSum N ≤ 3 * N + 10))
  simp only [scPipe_size, scPipeDirect_size, scWire_size, scOf]
  have harr := scArray_size_le (optNi d m B) (optWSum N) m
    (fun r : Fin m => scPipe (schemaOptCompSC N d m B hm0 hd0 hb0) (scWire (optWSum N) (optWSum N) id) fun b =>
      have hb2 : b.1 < optCWStride N m := by have := b.2; dsimp only [optCWStride] at *; omega
      have hProd := mul_add_lt_mul_left r.2 hb2
      ⟨m + m * optWSum N + r.1 * optCWStride N m + b.1, by dsimp only [schemaOptCompOut, optCWStride] at *; omega⟩)
    (pc.eval N + 2 * N + 11) fun r => by
      simp only [scPipe_size, scWire_size]; omega
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C]
  nlinarith

private lemma optTotalLenSC_depth :
    ∃ c : ℕ, ∀ N d m B (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0),
      d ≤ N → m ≤ N → B ≤ N →
      (optTotalLenSC N d m B hm0 hd0 hb0).c.circuitDepth ≤ c * (Nat.log 2 (N + 2)) ^ 2 := by
  obtain ⟨cc, hcc⟩ := schemaOptCompSC_depth
  obtain ⟨cia, hcia⟩ := iterAddCircuit_correct_and_uniform.2.2.2
  refine ⟨cc + 8 * cia + 8, fun N d m B hm0 hd0 hb0 hd hm hB => ?_⟩
  let L := (Nat.log 2 (N + 2)) ^ 2
  have hlog1 : 1 ≤ Nat.log 2 (N + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : Nat.log 2 (N + 2) ≤ L := by dsimp only [L]; nlinarith
  have hL1 : 1 ≤ L := le_trans hlog1 hsq
  have hcomp : (schemaOptCompSC N d m B hm0 hd0 hb0).c.circuitDepth ≤ cc * L := hcc N d m B hm0 hd0 hb0 hd hm hB
  have hws := (optWOut_bounds N).2.2.2.1
  have hlogIA : Nat.log 2 (m + optWSum N + 2) ≤ 8 * Nat.log 2 (N + 2) :=
    log2_le_mul_of_le_pow (by omega) (by omega) (by
      have : (N + 2) ^ 4 = N ^ 4 + 8 * N ^ 3 + 24 * N ^ 2 + 32 * N + 16 := by ring
      omega : m + optWSum N + 2 ≤ (N + 2) ^ 4)
  have hia : (iterAddCircuit m (optWSum N)).circuitDepth ≤ (8 * cia) * L := by
    have h1 := le_trans (hcia m (optWSum N)) (Nat.mul_le_mul_left cia hlogIA)
    have h2 : cia * (8 * Nat.log 2 (N + 2)) ≤ cia * (8 * L) := Nat.mul_le_mul_left cia (Nat.mul_le_mul_left 8 hsq)
    linarith [show cia * (8 * L) = (8 * cia) * L by ring]
  dsimp only [optTotalLenSC]
  change _ ≤ _ * L
  refine le_trans (scPipe_depth _ _ _) ?_
  rw [scWire_depth]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipeDirect_depth _ _) 1) 0) ?_
  have harr : (scArray (optNi d m B) (optWSum N) m
      (fun r : Fin m => scPipe (schemaOptCompSC N d m B hm0 hd0 hb0) (scWire (optWSum N) (optWSum N) id) fun b =>
        have hb2 : b.1 < optCWStride N m := by have := b.2; dsimp only [optCWStride] at *; omega
        have hProd := mul_add_lt_mul_left r.2 hb2
        ⟨m + m * optWSum N + r.1 * optCWStride N m + b.1, by dsimp only [schemaOptCompOut, optCWStride] at *; omega⟩)).c.circuitDepth ≤
      (cc + 2) * L :=
    scArray_depth_le (optNi d m B) (optWSum N) m _ _ fun r => by
      refine le_trans (scPipe_depth _ _ _) ?_; rw [scWire_depth]; linarith
  simp only [scOf]; linarith

private lemma schemaOptPrefixSC_size :
    ∃ p : Polynomial ℕ, ∀ N d m B (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0),
      d ≤ N → m ≤ N → B ≤ N →
      (schemaOptPrefixSC N d m B hm0 hd0 hb0).c.size ≤ p.eval N := by
  obtain ⟨pc, hpc⟩ := schemaOptCompSC_size
  obtain ⟨psp, hpsp⟩ := optStartPosSC_size
  obtain ⟨ptl, hptl⟩ := optTotalLenSC_size
  obtain ⟨psub, hpsub⟩ := subTwosCircuit_size
  refine ⟨pc + psp + Polynomial.C 2 * ptl + psub.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 10) +
      Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 12 * Polynomial.X ^ 2 +
      Polynomial.C 14 * Polynomial.X + Polynomial.C 30,
    fun N d m B hm0 hd0 hb0 hd hm hB => ?_⟩
  dsimp only [schemaOptPrefixSC, optSSC, optCompWordsOnlySC]
  have hc := hpc N d m B hm0 hd0 hb0 hd hm hB
  have hsp := hpsp N d m B hm0 hd0 hb0 hd hm hB
  have htl := hptl N d m B hm0 hd0 hb0 hd hm hB
  have hws := (optWOut_bounds N).2.2.2.1
  have hsub := le_trans (hpsub (optWSum N)) (nat_poly_eval_mono psub (by omega : optWSum N ≤ 2 * N + 10))
  have hmcw : m * optCWStride N m ≤ 2 * N ^ 3 + 12 * N ^ 2 + 10 * N := by
    have hcw_le : optCWStride N m ≤ 2 * N ^ 2 + 12 * N + 10 := by
      dsimp only [optCWStride]
      have : m * optWSum N ≤ N * (2 * N + 10) := Nat.mul_le_mul hm hws
      nlinarith
    calc m * optCWStride N m ≤ N * (2 * N ^ 2 + 12 * N + 10) := Nat.mul_le_mul hm hcw_le
      _ = 2 * N ^ 3 + 12 * N ^ 2 + 10 * N := by ring
  simp only [scShare_size, scPipeDirect_size, scCastOut_size, scConst_size, scPipe_size, scWire_size, scOf,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_comp,
    Polynomial.eval_X, Polynomial.eval_C]
  omega

private lemma schemaOptPrefixSC_depth :
    ∃ c : ℕ, ∀ N d m B (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0),
      d ≤ N → m ≤ N → B ≤ N →
      (schemaOptPrefixSC N d m B hm0 hd0 hb0).c.circuitDepth ≤ c * (Nat.log 2 (N + 2)) ^ 2 := by
  obtain ⟨cc, hcc⟩ := schemaOptCompSC_depth
  obtain ⟨csp, hcsp⟩ := optStartPosSC_depth
  obtain ⟨ctl, hctl⟩ := optTotalLenSC_depth
  obtain ⟨csub, hcsub⟩ := subTwosCircuit_circuitDepth
  refine ⟨cc + csp + ctl + 8 * csub + 10, fun N d m B hm0 hd0 hb0 hd hm hB => ?_⟩
  let L := (Nat.log 2 (N + 2)) ^ 2
  have hlog1 : 1 ≤ Nat.log 2 (N + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : Nat.log 2 (N + 2) ≤ L := by dsimp only [L]; nlinarith
  have hL1 : 1 ≤ L := le_trans hlog1 hsq
  have hc : (schemaOptCompSC N d m B hm0 hd0 hb0).c.circuitDepth ≤ cc * L := hcc N d m B hm0 hd0 hb0 hd hm hB
  have hsp : (optStartPosSC N d m B hm0 hd0 hb0).c.circuitDepth ≤ csp * L := hcsp N d m B hm0 hd0 hb0 hd hm hB
  have htl : (optTotalLenSC N d m B hm0 hd0 hb0).c.circuitDepth ≤ ctl * L := hctl N d m B hm0 hd0 hb0 hd hm hB
  have hws := (optWOut_bounds N).2.2.2.1
  have hlogW : Nat.log 2 (optWSum N + 2) ≤ 8 * Nat.log 2 (N + 2) :=
    log2_le_mul_of_le_pow (by omega) (by omega) (by
      have : (N + 2) ^ 4 = N ^ 4 + 8 * N ^ 3 + 24 * N ^ 2 + 32 * N + 16 := by ring
      omega : optWSum N + 2 ≤ (N + 2) ^ 4)
  have hsub : (subTwosCircuit (optWSum N)).circuitDepth ≤ (8 * csub) * L := by
    have h1 := le_trans (hcsub (optWSum N)) (Nat.mul_le_mul_left csub hlogW)
    have h2 : csub * (8 * Nat.log 2 (N + 2)) ≤ csub * (8 * L) := Nat.mul_le_mul_left csub (Nat.mul_le_mul_left 8 hsq)
    linarith [show csub * (8 * L) = (8 * csub) * L by ring]
  have hoptS : (optSSC N d m B hm0 hd0 hb0).c.circuitDepth ≤ (ctl + 8 * csub + 4) * L := by
    dsimp only [optSSC]
    refine le_trans (scPipeDirect_depth _ _) ?_
    rw [scCastOut_depth]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (le_trans (scShare_depth _ _) (max_le (by rw [scConst_depth]; exact Nat.zero_le _) htl)) 1) _) ?_
    simp only [scOf]; linarith
  have hcw : (optCompWordsOnlySC N d m B hm0 hd0 hb0).c.circuitDepth ≤ (cc + 2) * L := by
    dsimp only [optCompWordsOnlySC]
    refine le_trans (scPipe_depth _ _ _) ?_; rw [scWire_depth]; linarith
  dsimp only [schemaOptPrefixSC]
  change _ ≤ _ * L
  exact le_trans (scShare_depth _ _) (max_le
    (le_trans (scShare_depth _ _) (max_le
      (le_trans (scShare_depth _ _) (max_le (by linarith) (by linarith)))
      (by linarith)))
    (by linarith))

private lemma optEarlierLenSC_eval {N d m B : ℕ}
    (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0)
    (x : Fin (optNi d m B) → Bool)
    (isRepVal : Fin m → Bool) (predVal lenVal : Fin m → ℕ)
    (hrep_ev : ∀ r : Fin m,
      scEval (schemaOptCompSC N d m B hm0 hd0 hb0) x ⟨r.1, by dsimp only [schemaOptCompOut]; omega⟩ = isRepVal r)
    (hpred_ev : ∀ r : Fin m,
      bitsToNat (fun b : Fin (optWSum N) =>
        scEval (schemaOptCompSC N d m B hm0 hd0 hb0) x
          ⟨m + r.1 * optWSum N + b.1, by have := mul_add_lt_mul_left r.2 b.2; dsimp only [schemaOptCompOut]; omega⟩) =
        predVal r)
    (hlen_ev : ∀ r : Fin m,
      bitsToNat (fun b : Fin (optWSum N) =>
        scEval (schemaOptCompSC N d m B hm0 hd0 hb0) x
          ⟨m + m * optWSum N + r.1 * optCWStride N m + b.1, by
            have h1 : b.1 < optCWStride N m := by dsimp only [optCWStride]; omega
            have := mul_add_lt_mul_left r.2 h1; dsimp only [schemaOptCompOut]; omega⟩) = lenVal r)
    (r r' : Fin m) :
    bitsToNat (fun b : Fin (optWSum N) => scEval (optEarlierLenSC N d m B hm0 hd0 hb0 r r') x b) =
      if isRepVal r' && decide (predVal r < predVal r' ∨ (predVal r' = predVal r ∧ r'.1 < r.1)) then lenVal r' else 0 := by
  let wSum := optWSum N
  let comp := schemaOptCompSC N d m B hm0 hd0 hb0
  let ltPred := scPipe comp (scOf (ltNatCircuit wSum) (ltNatCircuit_numInputs wSum) (ltNatCircuit_numOutputs wSum))
    fun b => if hb : b.1 < wSum then
      have hProd := mul_add_lt_mul_left r.2 hb
      ⟨m + r.1 * wSum + b.1, by dsimp only [schemaOptCompOut, wSum] at *; omega⟩
    else
      have hProd := mul_add_lt_mul_left r'.2 (by omega : b.1 - wSum < wSum)
      ⟨m + r'.1 * wSum + (b.1 - wSum), by dsimp only [schemaOptCompOut, wSum] at *; omega⟩
  let eqPred := scPipe comp (scOf (eqBitsCircuit wSum) (eqBitsCircuit_numInputs wSum) (eqBitsCircuit_numOutputs wSum))
    fun b => if hb : b.1 < wSum then
      have hProd := mul_add_lt_mul_left r.2 hb
      ⟨m + r.1 * wSum + b.1, by dsimp only [schemaOptCompOut, wSum] at *; omega⟩
    else
      have hProd := mul_add_lt_mul_left r'.2 (by omega : b.1 - wSum < wSum)
      ⟨m + r'.1 * wSum + (b.1 - wSum), by dsimp only [schemaOptCompOut, wSum] at *; omega⟩
  have hlt_ev : scEval ltPred x ⟨0, by decide⟩ = decide (predVal r < predVal r') := by
    dsimp only [ltPred]; rw [scEval_scPipe, scEval_ltNat]
    have hL : bitsToNat (fun b : Fin wSum => scEval comp x (if hb : b.1 < wSum then
        ⟨m + r.1 * wSum + b.1, by have := mul_add_lt_mul_left r.2 hb; dsimp only [schemaOptCompOut, wSum] at *; omega⟩
        else ⟨m + r'.1 * wSum + (b.1 - wSum), by have := mul_add_lt_mul_left r'.2 (by omega : b.1 - wSum < wSum); dsimp only [schemaOptCompOut, wSum] at *; omega⟩)) =
        predVal r := by
      rw [← hpred_ev r]; congr 1; funext b; rw [dif_pos b.2]
    have hR : bitsToNat (fun b : Fin wSum => scEval comp x (if hb : wSum + b.1 < wSum then
        ⟨m + r.1 * wSum + (wSum + b.1), by have := mul_add_lt_mul_left r.2 hb; dsimp only [schemaOptCompOut, wSum] at *; omega⟩
        else ⟨m + r'.1 * wSum + (wSum + b.1 - wSum), by have := mul_add_lt_mul_left r'.2 (by omega : wSum + b.1 - wSum < wSum); dsimp only [schemaOptCompOut, wSum] at *; omega⟩)) =
        predVal r' := by
      rw [← hpred_ev r']; congr 1; funext b; rw [dif_neg (by omega)]
      congr 1; exact Fin.ext (by dsimp only [wSum]; omega)
    rw [hL, hR]
  have heq_ev : scEval eqPred x ⟨0, by decide⟩ = decide (predVal r = predVal r') := by
    dsimp only [eqPred]
    apply Bool.eq_iff_iff.mpr
    rw [scEval_scPipe, scEval_eqBits_nat, decide_eq_true_eq]
    have hL : bitsToNat (fun b : Fin wSum => scEval comp x (if hb : b.1 < wSum then
        ⟨m + r.1 * wSum + b.1, by have := mul_add_lt_mul_left r.2 hb; dsimp only [schemaOptCompOut, wSum] at *; omega⟩
        else ⟨m + r'.1 * wSum + (b.1 - wSum), by have := mul_add_lt_mul_left r'.2 (by omega : b.1 - wSum < wSum); dsimp only [schemaOptCompOut, wSum] at *; omega⟩)) =
        predVal r := by
      rw [← hpred_ev r]; congr 1; funext b; rw [dif_pos b.2]
    have hR : bitsToNat (fun b : Fin wSum => scEval comp x (if hb : wSum + b.1 < wSum then
        ⟨m + r.1 * wSum + (wSum + b.1), by have := mul_add_lt_mul_left r.2 hb; dsimp only [schemaOptCompOut, wSum] at *; omega⟩
        else ⟨m + r'.1 * wSum + (wSum + b.1 - wSum), by have := mul_add_lt_mul_left r'.2 (by omega : wSum + b.1 - wSum < wSum); dsimp only [schemaOptCompOut, wSum] at *; omega⟩)) =
        predVal r' := by
      rw [← hpred_ev r']; congr 1; funext b; rw [dif_neg (by omega)]
      congr 1; exact Fin.ext (by dsimp only [wSum]; omega)
    rw [hL, hR]
  have hbit : ∀ b : Fin wSum,
      scEval (optEarlierLenSC N d m B hm0 hd0 hb0 r r') x b =
        ((isRepVal r' && decide (predVal r < predVal r' ∨ (predVal r' = predVal r ∧ r'.1 < r.1))) &&
          scEval comp x ⟨m + m * wSum + r'.1 * optCWStride N m + b.1, by
            have h1 : b.1 < optCWStride N m := by dsimp only [optCWStride, wSum]; omega
            have := mul_add_lt_mul_left r'.2 h1; dsimp only [schemaOptCompOut, wSum]; omega⟩) := by
    intro b
    dsimp only [optEarlierLenSC]
    rw [scEval_scPipe, scEval_mask]
    simp only [↓reduceDIte, show ¬ (1 + b.1 = 0) by omega, show 1 + b.1 - 1 = b.1 by omega]
    have hge1 : 1 ≤ 1 + (m + m * wSum) + r'.1 * optCWStride N m + b.1 := by omega
    rw [scEval_scShare_left _ _ _ _ (by decide), scEval_scShare_right _ _ _ _ hge1]
    apply congrArg₂ Bool.and
    · rw [scEval_scPipe, scEval_and1]
      simp only [↓reduceIte, show ¬ (1 = 0) by decide]
      have hlt_r' : r'.1 < schemaOptCompOut N m := by have := r'.2; dsimp only [schemaOptCompOut]; omega
      have hge_c : schemaOptCompOut N m ≤ schemaOptCompOut N m := le_rfl
      rw [scEval_scShare_left _ _ _ _ hlt_r', hrep_ev r', scEval_scShare_right _ _ _ _ hge_c]
      have hzero : (⟨schemaOptCompOut N m - schemaOptCompOut N m, by omega⟩ : Fin 1) = ⟨0, by decide⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hzero, scEval_scPipeDirect, scEval_or1, scEval_scCastOut, scEval_scCastOut]
      rw [scEval_scShare_left _ _ _ _ (by decide), scEval_scShare_right _ _ _ _ (by decide)]
      have h01 : ∀ h, (⟨(⟨1, by decide⟩ : Fin 2).1 - 1, h⟩ : Fin 1) = ⟨0, by decide⟩ := fun _ => Fin.ext rfl
      rw [scEval_scPipeDirect, h01, scEval_and1, scEval_scCastOut, scEval_scCastOut]
      rw [scEval_scShare_left _ _ _ _ (by decide), scEval_scShare_right _ _ _ _ (by decide), scEval_scConst]
      change (isRepVal r' && (scEval ltPred x ⟨0, by decide⟩ ||
        (scEval eqPred x ⟨0, by decide⟩ && decide (r'.1 < r.1)))) = _
      rw [hlt_ev, heq_ev]
      apply congrArg (Bool.and (isRepVal r'))
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor <;> rintro (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1.symm, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1.symm, h2⟩
    · exact congrArg (scEval comp x) (Fin.ext (by dsimp only [wSum]; omega))
  cases hcond : isRepVal r' && decide (predVal r < predVal r' ∨ (predVal r' = predVal r ∧ r'.1 < r.1))
  · have hz : (fun b : Fin (optWSum N) => scEval (optEarlierLenSC N d m B hm0 hd0 hb0 r r') x b) = fun _ => false := by
      funext b; rw [hbit b, hcond, Bool.false_and]
    rw [hz]; simp [bitsToNat]
  · have ht : (fun b : Fin (optWSum N) => scEval (optEarlierLenSC N d m B hm0 hd0 hb0 r r') x b) =
        fun b : Fin (optWSum N) => scEval comp x ⟨m + m * wSum + r'.1 * optCWStride N m + b.1, by
          have h1 : b.1 < optCWStride N m := by dsimp only [optCWStride, wSum]; omega
          have := mul_add_lt_mul_left r'.2 h1; dsimp only [schemaOptCompOut, wSum]; omega⟩ := by
      funext b; rw [hbit b, hcond, Bool.true_and]
    rw [ht]; exact hlen_ev r'

private lemma schemaOptPrefixSC_eval
    {N d m B : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B)
    (hdN : d ≤ N) (hmN : m ≤ N) (hBN : B ≤ N)
    (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (hvalid : IsValidRatInput d m P) (hbnd : ∀ i r c, IsBoundedRat B (P i r c))
    (hfin : Set.Finite (GenMonoid (ratGenSet P) : Set (Module.End ℝ (Fin d → ℝ))))
    (x : Fin (optNi d m B) → Bool)
    (hx : ∀ k, x k = (encodePayload d m B P)[k.1]'(by
      have hlen := (encodeRatInput_length_and_bounds d m B hd hm hB P).1
      have hk := k.2
      simp only [encodeRatInput, encLen, List.length_append] at hlen
      dsimp only [optNi] at hk
      omega)) :
    letI : NeZero d := ⟨by omega⟩
    let hm0 : m ≠ 0 := by omega
    let hd0 : d ≠ 0 := by omega
    let hb0 : B ≠ 0 := by omega
    let out := scEval (schemaOptPrefixSC N d m B hm0 hd0 hb0) x
    let isRep (r : Fin m) : Bool := (!isIdMat (P r)) && decide (sccRep P r = r)
    let lt : Fin m → Fin m → Prop := fun a b =>
      predCount P b < predCount P a ∨ (predCount P a = predCount P b ∧ a.1 < b.1)
    let repWord (r : Fin m) : List (Fin m) := if isRep r then componentWord P r else []
    (bitsToNat (fun b : Fin (optWSum N) =>
      out ⟨b.1, by dsimp only [schemaOptPfxOut]; omega⟩) = optRank P) ∧
    (bitsToNat (fun b : Fin (optWSum N) =>
      out ⟨optWSum N + b.1, by dsimp only [schemaOptPfxOut]; omega⟩) = (optWord P).length) ∧
    (∀ r : Fin m,
      bitsToNat (fun b : Fin (optWSum N) =>
        out ⟨optWSum N + optWSum N + r.1 * optWSum N + b.1, by
          have := mul_add_lt_mul_left r.2 b.2; dsimp only [schemaOptPfxOut]; omega⟩) =
        ∑ r' : Fin m, if isRep r' && decide (lt r' r) then (repWord r').length else 0) ∧
    (∀ r : Fin m, (repWord r).length ≤ m ∧
      bitsToNat (fun b : Fin (optWSum N) =>
        out ⟨optWSum N + optWSum N + m * optWSum N + r.1 * optCWStride N m + b.1, by
          have h1 : b.1 < optCWStride N m := by dsimp only [optCWStride]; omega
          have := mul_add_lt_mul_left r.2 h1; dsimp only [schemaOptPfxOut]; omega⟩) = (repWord r).length) ∧
    (∀ (r k : Fin m) (hk : k.1 < (repWord r).length),
      bitsToNat (fun b : Fin (optWSum N) =>
        out ⟨optWSum N + optWSum N + m * optWSum N + r.1 * optCWStride N m + optWSum N + k.1 * optWSum N + b.1, by
          have h1 : optWSum N + k.1 * optWSum N + b.1 < optCWStride N m := by
            have := mul_add_lt_mul_left k.2 b.2; dsimp only [optCWStride]; omega
          have := mul_add_lt_mul_left r.2 h1; dsimp only [schemaOptPfxOut]; omega⟩) =
        ((repWord r)[k.1]'hk).1) := by
  let _ : NeZero d := ⟨by omega⟩
  intro hm0 hd0 hb0 out isRep lt repWord
  obtain ⟨hrep_ev, hpred_ev, hlen_ev, hword_ev⟩ :=
    schemaOptCompSC_eval (N := N) hd hm hB hdN hmN hBN P hvalid hbnd x hx
  have hord := sccRepsList_order_and_prefix P
  have hopt := optWord_correct_and_optimal hvalid hfin
  have hwb := optWOut_bounds N
  have hws1 : 1 ≤ optWSum N := hwb.2.2.2.2.1
  have hmm_lt : m * m + m < 2 ^ (optWSum N - 1) := (hwb.2.2.2.2.2.2 m hmN).1
  have hpow_le : 2 ^ (optWSum N - 1) ≤ 2 ^ optWSum N := Nat.pow_le_pow_right (by decide) (by omega)
  have hlen_lt_half : ∀ r : Fin m, (repWord r).length < 2 ^ (optWSum N - 1) := fun r => by
    have h1 := (hlen_ev r).1; nlinarith
  have hearlier : ∀ r r' : Fin m,
      bitsToNat (fun b : Fin (optWSum N) => scEval (optEarlierLenSC N d m B hm0 hd0 hb0 r r') x b) =
        if isRep r' && decide (lt r' r) then (repWord r').length else 0 := fun r r' =>
    optEarlierLenSC_eval hm0 hd0 hb0 x isRep (predCount P) (fun r => (repWord r).length)
      hrep_ev hpred_ev (fun r => (hlen_ev r).2) r r'
  have hstart_ev : ∀ r : Fin m,
      bitsToNat (fun b : Fin (optWSum N) => scEval (optStartPosSC N d m B hm0 hd0 hb0) x
        ⟨r.1 * optWSum N + b.1, mul_add_lt_mul_left r.2 b.2⟩) =
        ∑ r' : Fin m, if isRep r' && decide (lt r' r) then (repWord r').length else 0 := by
    intro r
    have hbits : (fun b : Fin (optWSum N) => scEval (optStartPosSC N d m B hm0 hd0 hb0) x
        ⟨r.1 * optWSum N + b.1, mul_add_lt_mul_left r.2 b.2⟩) =
        fun b : Fin (optWSum N) => scEval (optStartPosRSC N d m B hm0 hd0 hb0 r) x b := by
      funext b; dsimp only [optStartPosSC]; exact scEval_scArray_w hws1 _ x r b
    rw [hbits]
    dsimp only [optStartPosRSC]
    refine Eq.trans (congrArg bitsToNat (funext fun b => by rw [scEval_scPipe, scEval_scWire, scEval_scPipeDirect])) ?_
    dsimp only [id]
    have hitem_eq : ∀ k : Fin m,
        bitsToNat (fun i : Fin (optWSum N) =>
          scEval (scArray (optNi d m B) (optWSum N) m (optEarlierLenSC N d m B hm0 hd0 hb0 r)) x
            ⟨k.1 * optWSum N + i.1, mul_add_lt_mul_left k.2 i.2⟩) =
          if isRep k && decide (lt k r) then (repWord k).length else 0 := fun k =>
      Eq.trans (congrArg bitsToNat (funext fun i => scEval_scArray_w hws1 _ x k i)) (hearlier r k)
    have hsum_le : (∑ k : Fin m, if isRep k && decide (lt k r) then (repWord k).length else 0) ≤ m * m := by
      calc (∑ k : Fin m, if isRep k && decide (lt k r) then (repWord k).length else 0)
          ≤ ∑ _k : Fin m, m := Finset.sum_le_sum fun k _ => by split_ifs; exact (hlen_ev k).1; exact Nat.zero_le m
        _ = m * m := by simp
    rw [scEval_iterAdd_nat m (optWSum N) hws1 _
      (fun k => by rw [hitem_eq k]; split_ifs; exact hlen_lt_half k; exact Nat.pos_of_ne_zero (by positivity))
      (by simp_rw [hitem_eq]; omega)]
    exact Finset.sum_congr rfl fun k _ => hitem_eq k
  have htot_ev :
      bitsToNat (fun b : Fin (optWSum N) => scEval (optTotalLenSC N d m B hm0 hd0 hb0) x b) =
        (optWord P).length := by
    let lensArr : SC (optNi d m B) (m * optWSum N) := scArray (optNi d m B) (optWSum N) m fun r =>
      scPipe (schemaOptCompSC N d m B hm0 hd0 hb0) (scWire (optWSum N) (optWSum N) id) fun b =>
        have hb2 : b.1 < optCWStride N m := by have := b.2; dsimp only [optCWStride] at *; omega
        have hProd := mul_add_lt_mul_left r.2 hb2
        ⟨m + m * optWSum N + r.1 * optCWStride N m + b.1, by dsimp only [schemaOptCompOut, optCWStride] at *; omega⟩
    have hpipe : (fun b : Fin (optWSum N) => scEval (optTotalLenSC N d m B hm0 hd0 hb0) x b) =
        fun b : Fin (optWSum N) => scEval (scOf (iterAddCircuit m (optWSum N))
          (iterAddCircuit_numInputs m (optWSum N)) (iterAddCircuit_numOutputs m (optWSum N)))
          (fun u => scEval lensArr x u) ⟨b.1, by omega⟩ := by
      funext b; dsimp only [optTotalLenSC, lensArr]; rw [scEval_scPipe, scEval_scWire, scEval_scPipeDirect]; rfl
    rw [hpipe]
    have hitem_eq : ∀ k : Fin m,
        bitsToNat (fun i : Fin (optWSum N) =>
          scEval lensArr x ⟨k.1 * optWSum N + i.1, mul_add_lt_mul_left k.2 i.2⟩) = (repWord k).length := fun k =>
      Eq.trans (congrArg bitsToNat (funext fun i => by
        dsimp only [lensArr]; rw [scEval_scArray_w hws1, scEval_scPipe, scEval_scWire]; rfl)) (hlen_ev k).2
    have hsum_le : (∑ k : Fin m, (repWord k).length) ≤ m * m := by
      calc (∑ k : Fin m, (repWord k).length)
          ≤ ∑ _k : Fin m, m := Finset.sum_le_sum fun k _ => (hlen_ev k).1
        _ = m * m := by simp
    rw [scEval_iterAdd_nat m (optWSum N) hws1 _
      (fun k => by rw [hitem_eq k]; exact hlen_lt_half k)
      (by simp_rw [hitem_eq]; omega)]
    rw [hord.2.2.1]
    exact Finset.sum_congr rfl fun k _ => hitem_eq k
  have hoptS_ev :
      bitsToNat (fun b : Fin (optWSum N) => scEval (optSSC N d m B hm0 hd0 hb0) x b) = optRank P := by
    dsimp only [optSSC]
    refine Eq.trans (congrArg bitsToNat (funext fun b => scEval_scPipeDirect _ _ x b)) ?_
    have hA : bitsToNat (fun i : Fin (optWSum N) =>
        scEval (scCastOut (two_mul (optWSum N)).symm
          (scShare (scConst (optNi d m B) (optWSum N) fun b => decide ((d / 2 ^ b.1) % 2 = 1))
            (optTotalLenSC N d m B hm0 hd0 hb0))) x ⟨i.1, by omega⟩) = d :=
      Eq.trans (congrArg bitsToNat (funext fun i => by
        rw [scEval_scCastOut, scEval_scShare_left _ _ _ _ i.2, scEval_scConst]))
        (bitsToNat_encode d (hwb.2.2.2.2.2.2 d hdN).2.2)
    have hB_eq : bitsToNat (fun i : Fin (optWSum N) =>
        scEval (scCastOut (two_mul (optWSum N)).symm
          (scShare (scConst (optNi d m B) (optWSum N) fun b => decide ((d / 2 ^ b.1) % 2 = 1))
            (optTotalLenSC N d m B hm0 hd0 hb0))) x ⟨optWSum N + i.1, by omega⟩) = (optWord P).length :=
      Eq.trans (congrArg bitsToNat (funext fun i => by
        have hge : optWSum N ≤ optWSum N + i.1 := by omega
        rw [scEval_scCastOut, scEval_scShare_right _ _ _ _ hge]
        exact congrArg (scEval (optTotalLenSC N d m B hm0 hd0 hb0) x) (Fin.ext (by dsimp only; omega)))) htot_ev
    have hle_d : (optWord P).length ≤ d := by omega
    rw [scEval_subTwos_nat (optWSum N) hws1 _ (by rw [hA, hB_eq]; exact hle_d), hA, hB_eq]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Eq.trans (congrArg bitsToNat (funext fun b => ?_)) hoptS_ev
    dsimp only [out, schemaOptPrefixSC]
    have hlt1 : b.1 < optWSum N + optWSum N + m * optWSum N := by omega
    have hlt2 : b.1 < optWSum N + optWSum N := by omega
    rw [scEval_scShare_left _ _ _ _ hlt1, scEval_scShare_left _ _ _ _ hlt2, scEval_scShare_left _ _ _ _ b.2]
  · refine Eq.trans (congrArg bitsToNat (funext fun b => ?_)) htot_ev
    dsimp only [out, schemaOptPrefixSC]
    have hlt1 : optWSum N + b.1 < optWSum N + optWSum N + m * optWSum N := by omega
    have hlt2 : optWSum N + b.1 < optWSum N + optWSum N := by omega
    have hge3 : optWSum N ≤ optWSum N + b.1 := by omega
    rw [scEval_scShare_left _ _ _ _ hlt1, scEval_scShare_left _ _ _ _ hlt2, scEval_scShare_right _ _ _ _ hge3]
    exact congrArg (scEval (optTotalLenSC N d m B hm0 hd0 hb0) x) (Fin.ext (by dsimp only; omega))
  · intro r
    refine Eq.trans (congrArg bitsToNat (funext fun b => ?_)) (hstart_ev r)
    dsimp only [out, schemaOptPrefixSC]
    have hlt1 : optWSum N + optWSum N + r.1 * optWSum N + b.1 < optWSum N + optWSum N + m * optWSum N := by
      have := mul_add_lt_mul_left r.2 b.2; omega
    have hge2 : optWSum N + optWSum N ≤ optWSum N + optWSum N + r.1 * optWSum N + b.1 := by omega
    rw [scEval_scShare_left _ _ _ _ hlt1, scEval_scShare_right _ _ _ _ hge2]
    exact congrArg (scEval (optStartPosSC N d m B hm0 hd0 hb0) x) (Fin.ext (by dsimp only; omega))
  · intro r
    refine ⟨(hlen_ev r).1, Eq.trans (congrArg bitsToNat (funext fun b => ?_)) (hlen_ev r).2⟩
    dsimp only [out, schemaOptPrefixSC]
    have hge1 : optWSum N + optWSum N + m * optWSum N ≤
        optWSum N + optWSum N + m * optWSum N + r.1 * optCWStride N m + b.1 := by omega
    rw [scEval_scShare_right _ _ _ _ hge1]
    dsimp only [optCompWordsOnlySC]
    rw [scEval_scPipe, scEval_scWire]
    exact congrArg (scEval (schemaOptCompSC N d m B hm0 hd0 hb0) x) (Fin.ext (by dsimp only [id]; omega))
  · intro r k hk
    refine Eq.trans (congrArg bitsToNat (funext fun b => ?_)) (hword_ev r k hk)
    dsimp only [out, schemaOptPrefixSC]
    have hge1 : optWSum N + optWSum N + m * optWSum N ≤
        optWSum N + optWSum N + m * optWSum N + r.1 * optCWStride N m + optWSum N + k.1 * optWSum N + b.1 := by omega
    rw [scEval_scShare_right _ _ _ _ hge1]
    dsimp only [optCompWordsOnlySC]
    rw [scEval_scPipe, scEval_scWire]
    exact congrArg (scEval (schemaOptCompSC N d m B hm0 hd0 hb0) x) (Fin.ext (by dsimp only [id]; omega))

/-! #### Stage 5B Parameterized Logspace Uniformity (`HasParamDirectCircuitGen`) -/

private lemma optStartPosSC_gen {k : ℕ} (Nfn d m B : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hd_pos : ∀ n p, 0 < d n p) (hb_pos : ∀ n p, 0 < B n p)
    (hN : IsLogspaceComputableFn k Nfn) (hd : IsLogspaceComputableFn k d)
    (hm : IsLogspaceComputableFn k m) (hB : IsLogspaceComputableFn k B) :
    HasParamDirectCircuitGen k (fun n p =>
      (optStartPosSC (Nfn n p) (d n p) (m n p) (B n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hd_pos n p)) (Nat.ne_of_gt (hb_pos n p))).c) := by
  dsimp only [optStartPosSC]
  refine scArray_gen_clamped
    (fun n p => optNi (d n p) (m n p) (B n p)) (fun n p => optWSum (Nfn n p)) m hm_pos _
    (ls_optNi hd hm hB) (ls_optWSum hN) hm ?_
  let Nfn1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => Nfn n (fun j => q j.castSucc)
  let d1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => d n (fun j => q j.castSucc)
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n (fun j => q j.castSucc)
  let B1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => B n (fun j => q j.castSucc)
  have hN1 : IsLogspaceComputableFn (k + 1) Nfn1 := isLogspaceComputableFn_weakenLast hN
  have hd1 : IsLogspaceComputableFn (k + 1) d1 := isLogspaceComputableFn_weakenLast hd
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hB1 : IsLogspaceComputableFn (k + 1) B1 := isLogspaceComputableFn_weakenLast hB
  let r1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q =>
    (optFin (q (Fin.last k)) (m1 n q) (hm_pos n _)).1
  have hr1 : IsLogspaceComputableFn (k + 1) r1 :=
    ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last k)) hm1
  have hearlier1 : HasParamDirectCircuitGen (k + 1) (fun n q =>
      (scArray (optNi (d1 n q) (m1 n q) (B1 n q)) (optWSum (Nfn1 n q)) (m1 n q)
        (optEarlierLenSC (Nfn1 n q) (d1 n q) (m1 n q) (B1 n q)
          (Nat.ne_of_gt (hm_pos n _)) (Nat.ne_of_gt (hd_pos n _)) (Nat.ne_of_gt (hb_pos n _))
          (optFin (q (Fin.last k)) (m1 n q) (hm_pos n _)))).c) := by
    refine scArray_gen_clamped
      (fun n q => optNi (d1 n q) (m1 n q) (B1 n q)) (fun n q => optWSum (Nfn1 n q)) m1
      (fun n q => hm_pos n _) _ (ls_optNi hd1 hm1 hB1) (ls_optWSum hN1) hm1 ?_
    let Nfn2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n q => Nfn1 n (fun j => q j.castSucc)
    let d2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n q => d1 n (fun j => q j.castSucc)
    let m2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n q => m1 n (fun j => q j.castSucc)
    let B2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n q => B1 n (fun j => q j.castSucc)
    have hN2 : IsLogspaceComputableFn (k + 2) Nfn2 := isLogspaceComputableFn_weakenLast hN1
    have hd2 : IsLogspaceComputableFn (k + 2) d2 := isLogspaceComputableFn_weakenLast hd1
    have hm2 : IsLogspaceComputableFn (k + 2) m2 := isLogspaceComputableFn_weakenLast hm1
    have hB2 : IsLogspaceComputableFn (k + 2) B2 := isLogspaceComputableFn_weakenLast hB1
    let r2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n q => r1 n (fun j => q j.castSucc)
    let r'2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n q =>
      (optFin (q (Fin.last (k + 1))) (m2 n q) (hm_pos n _)).1
    have hr2 : IsLogspaceComputableFn (k + 2) r2 := isLogspaceComputableFn_weakenLast hr1
    have hr'2 : IsLogspaceComputableFn (k + 2) r'2 :=
      ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last (k + 1))) hm2
    have hcomp2 := schemaOptCompSC_gen Nfn2 d2 m2 B2
      (fun n q => hm_pos n _) (fun n q => hd_pos n _) (fun n q => hb_pos n _) hN2 hd2 hm2 hB2
    let wS2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n q => optWSum (Nfn2 n q)
    have hwS2 : IsLogspaceComputableFn (k + 2) wS2 := ls_optWSum hN2
    have hpredWire : IsLogspaceComputableFn (k + 3) (fun n a =>
        let q := fun j : Fin (k + 2) => a j.castSucc
        let b := a (Fin.last (k + 2))
        if b < 2 * wS2 n q then
          if b < wS2 n q then m2 n q + r2 n q * wS2 n q + b
          else m2 n q + r'2 n q * wS2 n q + (b - wS2 n q)
        else 0) := by
      have hmW := isLogspaceComputableFn_weakenLast hm2
      have hrW := isLogspaceComputableFn_weakenLast hr2
      have hr'W := isLogspaceComputableFn_weakenLast hr'2
      have hwSW := isLogspaceComputableFn_weakenLast hwS2
      have hbW := ls_proj (k := k + 3) (Fin.last (k + 2))
      exact ls_ifLt hbW (ls_mul (ls_const 2) hwSW)
        (ls_ifLt hbW hwSW
          (ls_add (ls_add hmW (ls_mul hrW hwSW)) hbW)
          (ls_add (ls_add hmW (ls_mul hr'W hwSW)) (ls_sub hbW hwSW)))
        (ls_const 0)
    have hltPred : HasParamDirectCircuitGen (k + 2) (fun n q =>
        (scPipe (schemaOptCompSC (Nfn2 n q) (d2 n q) (m2 n q) (B2 n q)
            (Nat.ne_of_gt (hm_pos n _)) (Nat.ne_of_gt (hd_pos n _)) (Nat.ne_of_gt (hb_pos n _)))
          (scOf (ltNatCircuit (wS2 n q)) (ltNatCircuit_numInputs (wS2 n q)) (ltNatCircuit_numOutputs (wS2 n q)))
          fun b =>
            if hb : b.1 < wS2 n q then
              have hr2_lt : r2 n q < m2 n q := (optFin _ (m2 n q) (hm_pos n _)).2
              have hProd := mul_add_lt_mul_left hr2_lt hb
              ⟨m2 n q + r2 n q * wS2 n q + b.1, by dsimp only [schemaOptCompOut, wS2] at *; omega⟩
            else
              have hr'2_lt : r'2 n q < m2 n q := (optFin _ (m2 n q) (hm_pos n _)).2
              have hProd := mul_add_lt_mul_left hr'2_lt (by omega : b.1 - wS2 n q < wS2 n q)
              ⟨m2 n q + r'2 n q * wS2 n q + (b.1 - wS2 n q), by dsimp only [schemaOptCompOut, wS2] at *; omega⟩).c) :=
      scPipe_hasParamDirectGen _ _ _ hcomp2 (ltNatCircuit_hasParamDirectGen wS2 hwS2)
        (isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl) hpredWire)
    have heqPred : HasParamDirectCircuitGen (k + 2) (fun n q =>
        (scPipe (schemaOptCompSC (Nfn2 n q) (d2 n q) (m2 n q) (B2 n q)
            (Nat.ne_of_gt (hm_pos n _)) (Nat.ne_of_gt (hd_pos n _)) (Nat.ne_of_gt (hb_pos n _)))
          (scOf (eqBitsCircuit (wS2 n q)) (eqBitsCircuit_numInputs (wS2 n q)) (eqBitsCircuit_numOutputs (wS2 n q)))
          fun b =>
            if hb : b.1 < wS2 n q then
              have hr2_lt : r2 n q < m2 n q := (optFin _ (m2 n q) (hm_pos n _)).2
              have hProd := mul_add_lt_mul_left hr2_lt hb
              ⟨m2 n q + r2 n q * wS2 n q + b.1, by dsimp only [schemaOptCompOut, wS2] at *; omega⟩
            else
              have hr'2_lt : r'2 n q < m2 n q := (optFin _ (m2 n q) (hm_pos n _)).2
              have hProd := mul_add_lt_mul_left hr'2_lt (by omega : b.1 - wS2 n q < wS2 n q)
              ⟨m2 n q + r'2 n q * wS2 n q + (b.1 - wS2 n q), by dsimp only [schemaOptCompOut, wS2] at *; omega⟩).c) :=
      scPipe_hasParamDirectGen _ _ _ hcomp2 (eqBitsCircuit_hasParamDirectGen wS2 hwS2)
        (isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl) hpredWire)
    have hidxLt : HasParamDirectCircuitGen (k + 2) (fun n q =>
        (scConst (optNi (d2 n q) (m2 n q) (B2 n q)) 1 fun _ => decide (r'2 n q < r2 n q)).c) := by
      refine scConst_gen (fun n q => optNi (d2 n q) (m2 n q) (B2 n q)) (fun _ _ => 1) _
        (ls_optNi hd2 hm2 hB2) (ls_const 1) ?_
      refine isLogspaceComputableFn_congr (fun n a => ?_)
        (ls_ifLt (ls_proj (Fin.last (k + 2))) (ls_const 1)
          (ls_ifLt (isLogspaceComputableFn_weakenLast hr'2) (isLogspaceComputableFn_weakenLast hr2)
            (ls_const 1) (ls_const 0)) (ls_const 0))
      dsimp only; split_ifs <;> simp_all
    have hand1 := bitwiseOpCircuit_hasParamDirectGen (k := k + 2) (fun _ _ => 1) true (ls_const 1)
    have hor1 := bitwiseOpCircuit_hasParamDirectGen (k := k + 2) (fun _ _ => 1) false (ls_const 1)
    have htie := scPipeDirect_hasParamDirectGen _
      (fun _ _ => scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true))
      (scCastOut_gen (fun _ _ => (by decide : 1 + 1 = 2 * 1)) _ (scShare_hasParamDirectGen _ _ heqPred hidxLt)) hand1
    have hbefore := scPipeDirect_hasParamDirectGen _
      (fun _ _ => scOf (bitwiseOpCircuit 1 false) (bitwiseOpCircuit_numInputs 1 false) (bitwiseOpCircuit_numOutputs 1 false))
      (scCastOut_gen (fun _ _ => (by decide : 1 + 1 = 2 * 1)) _ (scShare_hasParamDirectGen _ _ hltPred htie)) hor1
    have hisBefore := scPipe_hasParamDirectGen _
      (fun _ _ => scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true))
      (fun n q b => if b.1 = 0 then ⟨r'2 n q, by
          have := (optFin (q (Fin.last (k + 1))) (m2 n q) (hm_pos n _)).2
          dsimp only [r'2, schemaOptCompOut]; omega⟩
        else ⟨schemaOptCompOut (Nfn2 n q) (m2 n q), by omega⟩)
      (scShare_hasParamDirectGen _ _ hcomp2 hbefore) hand1 (by
        have hNW := isLogspaceComputableFn_weakenLast hN2
        have hmW := isLogspaceComputableFn_weakenLast hm2
        have hr'W := isLogspaceComputableFn_weakenLast hr'2
        have hbW := ls_proj (k := k + 3) (Fin.last (k + 2))
        refine isLogspaceComputableFn_congr (fun n a => ?_)
          (ls_ifLt hbW (ls_const 2) (ls_ifEq hbW (ls_const 0) hr'W (ls_schemaOptCompOut hNW hmW)) (ls_const 0))
        dsimp only [hbW]; split_ifs <;> rfl)
    have hmask2 := maskCircuit_hasParamDirectGen wS2 hwS2
    refine hasParamDirectCircuitGen_congr (fun n q => rfl)
      (scPipe_hasParamDirectGen _ _ _ (scShare_hasParamDirectGen _ _ hisBefore hcomp2) hmask2 ?_)
    have hNW := isLogspaceComputableFn_weakenLast hN2
    have hmW := isLogspaceComputableFn_weakenLast hm2
    have hr'W := isLogspaceComputableFn_weakenLast hr'2
    have hwSW := isLogspaceComputableFn_weakenLast hwS2
    have hbW := ls_proj (k := k + 3) (Fin.last (k + 2))
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ls_ifLt hbW (ls_add (ls_const 1) hwSW)
        (ls_ifEq hbW (ls_const 0) (ls_const 0)
          (ls_add (ls_add (ls_add (ls_const 1) (ls_add hmW (ls_mul hmW hwSW)))
            (ls_mul hr'W (ls_optCWStride hNW hmW))) (ls_sub hbW (ls_const 1))))
        (ls_const 0))
    dsimp only [hbW]; split_ifs <;> rfl
  have hia1 := iterAddCircuit_hasParamDirectGen_param m1 (fun n q => optWSum (Nfn1 n q)) hm1 (ls_optWSum hN1)
  have hsum1 := scPipeDirect_hasParamDirectGen _
    (fun n q => scOf (iterAddCircuit (m1 n q) (optWSum (Nfn1 n q)))
      (iterAddCircuit_numInputs (m1 n q) (optWSum (Nfn1 n q)))
      (iterAddCircuit_numOutputs (m1 n q) (optWSum (Nfn1 n q))))
    hearlier1 hia1
  refine hasParamDirectCircuitGen_congr (fun n q => rfl)
    (scPipe_hasParamDirectGen _ _ _ hsum1 (scWireId_gen (fun n q => optWSum (Nfn1 n q)) (ls_optWSum hN1)) ?_)
  exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
    (ls_ifLt (ls_proj (Fin.last (k + 1))) (isLogspaceComputableFn_weakenLast (ls_optWSum hN1))
      (ls_proj (Fin.last (k + 1))) (ls_const 0))

private lemma optTotalLenSC_gen {k : ℕ} (Nfn d m B : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hd_pos : ∀ n p, 0 < d n p) (hb_pos : ∀ n p, 0 < B n p)
    (hN : IsLogspaceComputableFn k Nfn) (hd : IsLogspaceComputableFn k d)
    (hm : IsLogspaceComputableFn k m) (hB : IsLogspaceComputableFn k B) :
    HasParamDirectCircuitGen k (fun n p =>
      (optTotalLenSC (Nfn n p) (d n p) (m n p) (B n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hd_pos n p)) (Nat.ne_of_gt (hb_pos n p))).c) := by
  dsimp only [optTotalLenSC]
  have hlens : HasParamDirectCircuitGen k (fun n p =>
      (scArray (optNi (d n p) (m n p) (B n p)) (optWSum (Nfn n p)) (m n p) fun r =>
        scPipe (schemaOptCompSC (Nfn n p) (d n p) (m n p) (B n p)
            (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hd_pos n p)) (Nat.ne_of_gt (hb_pos n p)))
          (scWire (optWSum (Nfn n p)) (optWSum (Nfn n p)) id) fun b =>
            have hb2 : b.1 < optCWStride (Nfn n p) (m n p) := by
              have := b.2; dsimp only [optCWStride] at *; omega
            have hProd := mul_add_lt_mul_left r.2 hb2
            ⟨m n p + m n p * optWSum (Nfn n p) + r.1 * optCWStride (Nfn n p) (m n p) + b.1,
              by dsimp only [schemaOptCompOut, optCWStride] at *; omega⟩).c) := by
    refine scArray_gen_clamped
      (fun n p => optNi (d n p) (m n p) (B n p)) (fun n p => optWSum (Nfn n p)) m hm_pos _
      (ls_optNi hd hm hB) (ls_optWSum hN) hm ?_
    let Nfn1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => Nfn n (fun j => q j.castSucc)
    let d1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => d n (fun j => q j.castSucc)
    let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n (fun j => q j.castSucc)
    let B1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => B n (fun j => q j.castSucc)
    have hN1 : IsLogspaceComputableFn (k + 1) Nfn1 := isLogspaceComputableFn_weakenLast hN
    have hd1 : IsLogspaceComputableFn (k + 1) d1 := isLogspaceComputableFn_weakenLast hd
    have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
    have hB1 : IsLogspaceComputableFn (k + 1) B1 := isLogspaceComputableFn_weakenLast hB
    let r1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q =>
      (optFin (q (Fin.last k)) (m1 n q) (hm_pos n _)).1
    have hr1 : IsLogspaceComputableFn (k + 1) r1 :=
      ls_optFin (fun n q => hm_pos n _) (ls_proj (Fin.last k)) hm1
    have hcomp1 := schemaOptCompSC_gen Nfn1 d1 m1 B1
      (fun n q => hm_pos n _) (fun n q => hd_pos n _) (fun n q => hb_pos n _) hN1 hd1 hm1 hB1
    refine scPipe_hasParamDirectGen _ _ _ hcomp1 (scWireId_gen (fun n q => optWSum (Nfn1 n q)) (ls_optWSum hN1)) ?_
    have hNW := isLogspaceComputableFn_weakenLast hN1
    have hmW := isLogspaceComputableFn_weakenLast hm1
    have hrW := isLogspaceComputableFn_weakenLast hr1
    have hbW := ls_proj (k := k + 2) (Fin.last (k + 1))
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only [hbW]; split_ifs <;> rfl)
      (ls_ifLt hbW (ls_optWSum hNW)
        (ls_add (ls_add (ls_add hmW (ls_mul hmW (ls_optWSum hNW))) (ls_mul hrW (ls_optCWStride hNW hmW))) hbW)
        (ls_const 0))
  have hia := iterAddCircuit_hasParamDirectGen_param m (fun n p => optWSum (Nfn n p)) hm (ls_optWSum hN)
  refine scPipe_hasParamDirectGen _ _ _
    (scPipeDirect_hasParamDirectGen _
      (fun n p => scOf (iterAddCircuit (m n p) (optWSum (Nfn n p)))
        (iterAddCircuit_numInputs (m n p) (optWSum (Nfn n p)))
        (iterAddCircuit_numOutputs (m n p) (optWSum (Nfn n p))))
      hlens hia)
    (scWireId_gen (fun n p => optWSum (Nfn n p)) (ls_optWSum hN)) ?_
  exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
    (ls_ifLt (ls_proj (Fin.last k)) (isLogspaceComputableFn_weakenLast (ls_optWSum hN))
      (ls_proj (Fin.last k)) (ls_const 0))

private lemma schemaOptPrefixSC_gen {k : ℕ} (Nfn d m B : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hd_pos : ∀ n p, 0 < d n p) (hb_pos : ∀ n p, 0 < B n p)
    (hN : IsLogspaceComputableFn k Nfn) (hd : IsLogspaceComputableFn k d)
    (hm : IsLogspaceComputableFn k m) (hB : IsLogspaceComputableFn k B) :
    HasParamDirectCircuitGen k (fun n p =>
      (schemaOptPrefixSC (Nfn n p) (d n p) (m n p) (B n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hd_pos n p)) (Nat.ne_of_gt (hb_pos n p))).c) := by
  have htot := optTotalLenSC_gen Nfn d m B hm_pos hd_pos hb_pos hN hd hm hB
  have hoptS : HasParamDirectCircuitGen k (fun n p =>
      (optSSC (Nfn n p) (d n p) (m n p) (B n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hd_pos n p)) (Nat.ne_of_gt (hb_pos n p))).c) := by
    dsimp only [optSSC]
    exact scPipeDirect_hasParamDirectGen _ _
      (scCastOut_gen (fun n p => (two_mul (optWSum (Nfn n p))).symm) _
        (scShare_hasParamDirectGen _ _
          (scConstBits_gen (fun n p => optNi (d n p) (m n p) (B n p))
            (fun n p => optWSum (Nfn n p)) d (ls_optNi hd hm hB) (ls_optWSum hN) hd)
          htot))
      (subTwosCircuit_hasParamDirectGen_param (fun n p => optWSum (Nfn n p)) (ls_optWSum hN))
  have hstart := optStartPosSC_gen Nfn d m B hm_pos hd_pos hb_pos hN hd hm hB
  have hcw : HasParamDirectCircuitGen k (fun n p =>
      (optCompWordsOnlySC (Nfn n p) (d n p) (m n p) (B n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hd_pos n p)) (Nat.ne_of_gt (hb_pos n p))).c) := by
    dsimp only [optCompWordsOnlySC]
    refine scPipe_hasParamDirectGen _ _ _
      (schemaOptCompSC_gen Nfn d m B hm_pos hd_pos hb_pos hN hd hm hB)
      (scWireId_gen (fun n p => m n p * optCWStride (Nfn n p) (m n p)) (ls_mul hm (ls_optCWStride hN hm))) ?_
    have hNW := isLogspaceComputableFn_weakenLast hN
    have hmW := isLogspaceComputableFn_weakenLast hm
    have hbW := ls_proj (k := k + 1) (Fin.last k)
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only [hbW]; split_ifs <;> rfl)
      (ls_ifLt hbW (ls_mul hmW (ls_optCWStride hNW hmW))
        (ls_add (ls_add hmW (ls_mul hmW (ls_optWSum hNW))) hbW) (ls_const 0))
  exact scShare_hasParamDirectGen _ _
    (scShare_hasParamDirectGen _ _ (scShare_hasParamDirectGen _ _ hoptS htot) hstart) hcw

/-! #### Stage 5C: `schemaOptRankAndWordSC` (Slot Scattering + Main Theorem) -/

def optSlotPairMatchEntrySC (N d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0)
    (t : ℕ) (rk : Fin (m * m)) : SC (optNi d m B) 1 :=
  let ni := optNi d m B
  let wSum := optWSum N
  let cwStride := optCWStride N m
  let offStart := wSum + wSum
  let offComp := wSum + wSum + m * wSum
  let pfxOut := schemaOptPfxOut N m
  let pfx := schemaOptPrefixSC N d m B hm0 hd0 hb0
  let ltSC := scOf (ltNatCircuit wSum) (ltNatCircuit_numInputs wSum) (ltNatCircuit_numOutputs wSum)
  let eqSC := scOf (eqBitsCircuit wSum) (eqBitsCircuit_numInputs wSum) (eqBitsCircuit_numOutputs wSum)
  let claSC := scOf (claAddCircuit wSum) (claAddCircuit_numInputs wSum) (claAddCircuit_numOutputs wSum)
  let and1SC := scOf (bitwiseOpCircuit 1 true)
    (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true)
  let r := rk.1 / m
  let k := rk.1 % m
  have hr : r < m := div_lt_of_lt_mul_left rk.2
  have hk : k < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)
  let kConst := scConst ni wSum (fun b => decide ((k / 2 ^ b.1) % 2 = 1))
  let tConst := scConst ni wSum (fun b => decide ((t / 2 ^ b.1) % 2 = 1))
  let kLtLen := scPipe (scShare kConst pfx) ltSC fun b =>
    if hb : b.1 < wSum then ⟨b.1, by omega⟩
    else
      have hb2 : b.1 - wSum < cwStride := by
        have := b.2; dsimp only [cwStride, optCWStride, wSum] at *; omega
      have hProd := mul_add_lt_mul_left hr hb2
      ⟨wSum + offComp + r * cwStride + (b.1 - wSum),
        by dsimp only [pfxOut, schemaOptPfxOut, offComp, cwStride, wSum] at *; omega⟩
  let sumPos := scPipe (scShare pfx kConst) claSC fun b =>
    if hb : b.1 < wSum then
      have hProd := mul_add_lt_mul_left hr hb
      ⟨offStart + r * wSum + b.1,
        by dsimp only [pfxOut, schemaOptPfxOut, offStart, wSum] at *; omega⟩
    else ⟨pfxOut + (b.1 - wSum), by have := b.2; omega⟩
  let sumPosTrunc := scPipe sumPos (scWire wSum wSum id) fun b => ⟨b.1, by have := b.2; omega⟩
  let eqTExact := scPipeDirect (scCastOut (two_mul wSum).symm (scShare sumPosTrunc tConst)) eqSC
  scPipeDirect (scCastOut (by decide : 1 + 1 = 2 * 1) (scShare kLtLen eqTExact)) and1SC

def optSlotPairMatchesSC (N d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0)
    (t : ℕ) : SC (optNi d m B) (m * m) :=
  scCastOut (mul_one (m * m)) (scArray (optNi d m B) 1 (m * m) (optSlotPairMatchEntrySC N d m B hm0 hd0 hb0 t))

def optSlotWordSC (N d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0)
    (t : ℕ) : SC (optNi d m B) (optWOut N) :=
  let wOut := optWOut N
  let wSum := optWSum N
  let cwStride := optCWStride N m
  let offComp := wSum + wSum + m * wSum
  let pfx := schemaOptPrefixSC N d m B hm0 hd0 hb0
  let selMMSC := scOf (selectOneHotCircuit (m * m) wSum)
    (selectOneHotCircuit_numInputs (m * m) wSum) (selectOneHotCircuit_numOutputs (m * m) wSum)
  let picked := scPipe (scShare (optSlotPairMatchesSC N d m B hm0 hd0 hb0 t) pfx) selMMSC fun b =>
    if hb : b.1 < m * m then ⟨b.1, by omega⟩
    else
      let rest := b.1 - m * m
      let rk := rest / wSum
      let bit := rest % wSum
      let r := rk / m
      let k := rk % m
      have hrest : rest < m * m * wSum := by have := b.2; dsimp only [rest] at *; omega
      have hr : r < m := div_div_lt_of_lt_mul3 hrest
      have hk : k < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)
      have hbit : bit < wSum := Nat.mod_lt _ (by dsimp only [wSum, optWSum]; omega)
      have hProdK : wSum + k * wSum + bit < cwStride := by
        dsimp only [cwStride, optCWStride, wSum] at *; have := mul_add_lt_mul_left hk hbit; omega
      have hProdR := mul_add_lt_mul_left hr hProdK
      ⟨m * m + offComp + r * cwStride + wSum + k * wSum + bit,
        by dsimp only [schemaOptPfxOut, offComp, cwStride, wSum] at *; omega⟩
  scPipe picked (scWire wOut wOut id) fun b =>
    ⟨b.1, by have := b.2; dsimp only [wSum, optWSum, wOut, optWOut] at *; omega⟩

def optSlot0SC (N d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) :
    SC (optNi d m B) (optWOut N) :=
  scPipe (schemaOptPrefixSC N d m B hm0 hd0 hb0) (scWire (optWOut N) (optWOut N) id) fun b =>
    ⟨b.1, by have := b.2; dsimp only [schemaOptPfxOut, optWSum, optWOut] at *; omega⟩

def optSlot1SC (N d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) :
    SC (optNi d m B) (optWOut N) :=
  scPipe (schemaOptPrefixSC N d m B hm0 hd0 hb0) (scWire (optWOut N) (optWOut N) id) fun b =>
    ⟨optWSum N + b.1, by have := b.2; dsimp only [schemaOptPfxOut, optWSum, optWOut] at *; omega⟩

def optSlotSC (N d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0)
    (slot : Fin (2 + N)) : SC (optNi d m B) (optWOut N) :=
  if slot.1 = 0 then optSlot0SC N d m B hm0 hd0 hb0
  else if slot.1 = 1 then optSlot1SC N d m B hm0 hd0 hb0
  else optSlotWordSC N d m B hm0 hd0 hb0 (slot.1 - 2)

lemma optOutputBits_eq (N : ℕ) : (2 + N) * optWOut N = optOutputBits N := rfl

def schemaOptRankAndWordNonDegSC (N d m B : ℕ) (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) :
    SC (optNi d m B) (optOutputBits N) :=
  scCastOut (optOutputBits_eq N) (scArray (optNi d m B) (optWOut N) (2 + N) (optSlotSC N d m B hm0 hd0 hb0))

def schemaOptRankAndWordSC (N d m B : ℕ) :
    SC (m * d * d * (2 * B + 1)) (optOutputBits N) :=
  let ni := m * d * d * (2 * B + 1)
  let wOut := Nat.log 2 (N + 2) + 1
  if hdeg : m = 0 ∨ d = 0 ∨ B = 0 then
    scConst ni (optOutputBits N) fun idx =>
      let slot := idx.1 / wOut
      let bit := idx.1 % wOut
      if slot = 0 then decide ((d / 2 ^ bit) % 2 = 1) else false
  else
    schemaOptRankAndWordNonDegSC N d m B
      (fun h => hdeg (Or.inl h))
      (fun h => hdeg (Or.inr (Or.inl h)))
      (fun h => hdeg (Or.inr (Or.inr h)))

/-- Schema circuit for **Section 5 `optWord` & `optRank`** parameterized by `(N, d, m, B)`:
computes cleared denominators → SCC decomposition & reverse topological order via `predCount` →
per-SCC deduplication & shortest-path tree word (transposing & reversing if dual) → parallel
prefix-sum concatenation into `optOutputBits N` bits. -/
def schemaOptRankAndWordCircuit (N d m B : ℕ) : BoolCircuit :=
  (schemaOptRankAndWordSC N d m B).c

@[simp] lemma schemaOptRankAndWordCircuit_numInputs (N d m B : ℕ) :
    (schemaOptRankAndWordCircuit N d m B).numInputs = m * d * d * (2 * B + 1) :=
  (schemaOptRankAndWordSC N d m B).hIn

@[simp] lemma schemaOptRankAndWordCircuit_numOutputs (N d m B : ℕ) :
    (schemaOptRankAndWordCircuit N d m B).numOutputs = optOutputBits N :=
  (schemaOptRankAndWordSC N d m B).hOut

private lemma schemaOptRankAndWordNonDegSC_size :
    ∃ p : Polynomial ℕ, ∀ N d m B (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0),
      d ≤ N → m ≤ N → B ≤ N →
      (schemaOptRankAndWordNonDegSC N d m B hm0 hd0 hb0).c.size ≤ p.eval N := by
  obtain ⟨ppfx, hppfx⟩ := schemaOptPrefixSC_size
  obtain ⟨plt, hplt⟩ := ltNatCircuit_size
  obtain ⟨pcla, hpcla⟩ := claAddCircuit_correct_and_uniform.2.2.1
  let pEntry : Polynomial ℕ :=
    Polynomial.C 2 * ppfx + plt.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 10) +
    pcla.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 10) +
    Polynomial.C 40 * Polynomial.X + Polynomial.C 300
  let pSlot : Polynomial ℕ :=
    Polynomial.X ^ 2 * (pEntry + Polynomial.C 1) + ppfx +
    Polynomial.C 40 * Polynomial.X ^ 3 + Polynomial.C 300 * Polynomial.X ^ 2 +
    Polynomial.C 210 * Polynomial.X + Polynomial.C 420
  refine ⟨(Polynomial.X + Polynomial.C 2) * (pSlot + Polynomial.C 1) + Polynomial.C 10,
    fun N d m B hm0 hd0 hb0 hd hm hB => ?_⟩
  dsimp only [schemaOptRankAndWordNonDegSC]
  rw [scCastOut_size]
  have hpfx := hppfx N d m B hm0 hd0 hb0 hd hm hB
  have hwo := (optWOut_bounds N).2.2.1
  have hws := (optWOut_bounds N).2.2.2.1
  have hlt := le_trans (hplt (optWSum N)) (nat_poly_eval_mono plt (by omega : optWSum N ≤ 2 * N + 10))
  have hcla := le_trans (hpcla (optWSum N)) (nat_poly_eval_mono pcla (by omega : optWSum N ≤ 2 * N + 10))
  have heq := eqBitsCircuit_size (optWSum N)
  have hand := bitwiseOpCircuit_size 1 true
  have hmm : m * m ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul hm hm
  have hsel : (selectOneHotCircuit (m * m) (optWSum N)).size ≤ 40 * N ^ 3 + 300 * N ^ 2 + 200 * N + 300 := by
    have hs0 := selectOneHotCircuit_size (m * m) (optWSum N)
    nlinarith
  have hmatch : ∀ t, (optSlotPairMatchesSC N d m B hm0 hd0 hb0 t).c.size ≤ N ^ 2 * (pEntry.eval N + 1) := fun t => by
    dsimp only [optSlotPairMatchesSC]
    rw [scCastOut_size]
    have harr := scArray_size_le (optNi d m B) 1 (m * m) (optSlotPairMatchEntrySC N d m B hm0 hd0 hb0 t)
      (pEntry.eval N) fun rk => by
        dsimp only [optSlotPairMatchEntrySC, pEntry]
        simp only [scPipeDirect_size, scCastOut_size, scShare_size, scPipe_size, scConst_size, scWire_size, scOf,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C]
        omega
    exact le_trans harr (Nat.mul_le_mul_right _ hmm)
  have hslot_le := scArray_size_le (optNi d m B) (optWOut N) (2 + N) (optSlotSC N d m B hm0 hd0 hb0)
    (pSlot.eval N) fun slot => by
      dsimp only [optSlotSC]
      split_ifs
      · dsimp only [optSlot0SC, pSlot]
        simp only [scPipe_size, scWire_size,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        omega
      · dsimp only [optSlot1SC, pSlot]
        simp only [scPipe_size, scWire_size,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        omega
      · dsimp only [optSlotWordSC, pSlot]
        have hm' := hmatch (slot.1 - 2)
        simp only [scPipe_size, scShare_size, scWire_size, scOf,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        omega
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  exact le_trans hslot_le (by nlinarith)

private lemma optSlotPairMatchesSC_depth :
    ∃ c : ℕ, ∀ N d m B (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) (t : ℕ),
      d ≤ N → m ≤ N → B ≤ N →
      (optSlotPairMatchesSC N d m B hm0 hd0 hb0 t).c.circuitDepth ≤ c * (Nat.log 2 (N + 2)) ^ 2 := by
  obtain ⟨cpfx, hcpfx⟩ := schemaOptPrefixSC_depth
  obtain ⟨clt, hclt⟩ := ltNatCircuit_circuitDepth
  obtain ⟨ccla, hccla⟩ := claAddCircuit_correct_and_uniform.2.2.2
  refine ⟨cpfx + 8 * clt + 8 * ccla + 30, fun N d m B hm0 hd0 hb0 t hd hm hB => ?_⟩
  let L := (Nat.log 2 (N + 2)) ^ 2
  have hlog1 : 1 ≤ Nat.log 2 (N + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : Nat.log 2 (N + 2) ≤ L := by dsimp only [L]; nlinarith
  have hL1 : 1 ≤ L := le_trans hlog1 hsq
  have hpfx : (schemaOptPrefixSC N d m B hm0 hd0 hb0).c.circuitDepth ≤ cpfx * L :=
    hcpfx N d m B hm0 hd0 hb0 hd hm hB
  have hws := (optWOut_bounds N).2.2.2.1
  have hlogW : Nat.log 2 (optWSum N + 2) ≤ 8 * Nat.log 2 (N + 2) :=
    log2_le_mul_of_le_pow (by omega) (by omega) (by
      have hpow4 : (N + 2) ^ 4 = N ^ 4 + 8 * N ^ 3 + 24 * N ^ 2 + 32 * N + 16 := by ring
      have : optWSum N + 2 ≤ 2 * N + 12 := by omega
      nlinarith : optWSum N + 2 ≤ (N + 2) ^ 4)
  have hlogW_L : Nat.log 2 (optWSum N + 2) ≤ 8 * L := by linarith
  have hlogW1_L : Nat.log 2 (optWSum N + 1) ≤ 8 * L :=
    le_trans (Nat.log_mono_right (by omega)) hlogW_L
  have hlt : (ltNatCircuit (optWSum N)).circuitDepth ≤ 8 * clt * L :=
    le_trans (hclt (optWSum N)) (le_trans (Nat.mul_le_mul_left clt hlogW_L) (by rw [← Nat.mul_assoc, Nat.mul_comm clt 8]))
  have hcla : (claAddCircuit (optWSum N)).circuitDepth ≤ 8 * ccla * L :=
    le_trans (hccla (optWSum N)) (le_trans (Nat.mul_le_mul_left ccla hlogW_L) (by rw [← Nat.mul_assoc, Nat.mul_comm ccla 8]))
  have heq : (eqBitsCircuit (optWSum N)).circuitDepth ≤ 18 * L := by
    have := eqBitsCircuit_circuitDepth (optWSum N); linarith
  have hand : (bitwiseOpCircuit 1 true).circuitDepth ≤ 1 := bitwiseOpCircuit_circuitDepth 1 true
  dsimp only [optSlotPairMatchesSC]
  rw [scCastOut_depth]
  refine scArray_depth_le (optNi d m B) 1 (m * m) _ _ fun rk => ?_
  dsimp only [optSlotPairMatchEntrySC]
  change _ ≤ _ * L
  refine le_trans (scPipeDirect_depth _ _) ?_
  rw [scCastOut_depth]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) 1) _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (max_le (c := (cpfx + 8 * clt + 8 * ccla + 24) * L) ?_ ?_) 1) _) ?_
  · refine le_trans (scPipe_depth _ _ _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (le_trans (scShare_depth _ _) (max_le (by rw [scConst_depth]; exact Nat.zero_le _) hpfx)) 1) _) ?_
    simp only [scOf]; linarith
  · refine le_trans (scPipeDirect_depth _ _) ?_
    rw [scCastOut_depth]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (le_trans (scShare_depth _ _) (max_le (c := (cpfx + 8 * ccla + 4) * L) ?_
        (by rw [scConst_depth]; exact Nat.zero_le _))) 1) _) ?_
    · refine le_trans (scPipe_depth _ _ _) ?_; rw [scWire_depth]
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipe_depth _ _ _) 1) 0) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.add_le_add_right
          (le_trans (scShare_depth _ _) (max_le hpfx (by rw [scConst_depth]; exact Nat.zero_le _))) 1) _) 1) 0) ?_
      simp only [scOf]; linarith
    · simp only [scOf]; linarith
  · simp only [scOf]; linarith

private lemma schemaOptRankAndWordNonDegSC_depth :
    ∃ c : ℕ, ∀ N d m B (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0),
      d ≤ N → m ≤ N → B ≤ N →
      (schemaOptRankAndWordNonDegSC N d m B hm0 hd0 hb0).c.circuitDepth ≤ c * (Nat.log 2 (N + 2)) ^ 2 := by
  obtain ⟨cpfx, hcpfx⟩ := schemaOptPrefixSC_depth
  obtain ⟨cmatch, hcmatch⟩ := optSlotPairMatchesSC_depth
  refine ⟨cpfx + cmatch + 15, fun N d m B hm0 hd0 hb0 hd hm hB => ?_⟩
  let L := (Nat.log 2 (N + 2)) ^ 2
  have hlog1 : 1 ≤ Nat.log 2 (N + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
  have hsq : Nat.log 2 (N + 2) ≤ L := by dsimp only [L]; nlinarith
  have hL1 : 1 ≤ L := le_trans hlog1 hsq
  have hpfx : (schemaOptPrefixSC N d m B hm0 hd0 hb0).c.circuitDepth ≤ cpfx * L :=
    hcpfx N d m B hm0 hd0 hb0 hd hm hB
  have hlogMM : Nat.log 2 (m * m + 1) ≤ 4 * Nat.log 2 (N + 2) :=
    log2_le_mul_of_le_pow (by omega) (by omega) (by
      have hmm : m * m ≤ N * N := Nat.mul_le_mul hm hm; nlinarith : m * m + 1 ≤ (N + 2) ^ 2)
  have hsel : (selectOneHotCircuit (m * m) (optWSum N)).circuitDepth ≤ 10 * L := by
    have := selectOneHotCircuit_circuitDepth (m * m) (optWSum N); linarith
  dsimp only [schemaOptRankAndWordNonDegSC]
  rw [scCastOut_depth]
  refine scArray_depth_le (optNi d m B) (optWOut N) (2 + N) (optSlotSC N d m B hm0 hd0 hb0) _ fun slot => ?_
  dsimp only [optSlotSC]
  change _ ≤ _ * L
  split_ifs
  · dsimp only [optSlot0SC]
    refine le_trans (scPipe_depth _ _ _) ?_; rw [scWire_depth]; linarith [Nat.zero_le (cmatch * L)]
  · dsimp only [optSlot1SC]
    refine le_trans (scPipe_depth _ _ _) ?_; rw [scWire_depth]; linarith [Nat.zero_le (cmatch * L)]
  · have hmatch : (optSlotPairMatchesSC N d m B hm0 hd0 hb0 (slot.1 - 2)).c.circuitDepth ≤ cmatch * L :=
      hcmatch N d m B hm0 hd0 hb0 (slot.1 - 2) hd hm hB
    dsimp only [optSlotWordSC]
    refine le_trans (scPipe_depth _ _ _) ?_; rw [scWire_depth]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipe_depth _ _ _) 1) 0) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right
        (le_trans (scShare_depth _ _)
          (max_le (c := (cpfx + cmatch) * L) (by linarith) (by linarith))) 1) _) 1) 0) ?_
    simp only [scOf]; linarith

private lemma optSlotWordSC_gen {k : ℕ} (Nfn d m B tfn : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hd_pos : ∀ n p, 0 < d n p) (hb_pos : ∀ n p, 0 < B n p)
    (hN : IsLogspaceComputableFn k Nfn) (hd : IsLogspaceComputableFn k d)
    (hm : IsLogspaceComputableFn k m) (hB : IsLogspaceComputableFn k B)
    (ht : IsLogspaceComputableFn k tfn) :
    HasParamDirectCircuitGen k (fun n p =>
      (optSlotWordSC (Nfn n p) (d n p) (m n p) (B n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hd_pos n p)) (Nat.ne_of_gt (hb_pos n p))
        (tfn n p)).c) := by
  have hmatches : HasParamDirectCircuitGen k (fun n p =>
      (optSlotPairMatchesSC (Nfn n p) (d n p) (m n p) (B n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hd_pos n p)) (Nat.ne_of_gt (hb_pos n p))
        (tfn n p)).c) := by
    dsimp only [optSlotPairMatchesSC]
    refine scCastOut_gen (fun n p => mul_one (m n p * m n p)) _ ?_
    refine scArray_gen_clamped
      (fun n p => optNi (d n p) (m n p) (B n p)) (fun _ _ => 1) (fun n p => m n p * m n p)
      (fun n p => Nat.mul_pos (hm_pos n p) (hm_pos n p)) _
      (ls_optNi hd hm hB) (ls_const 1) (ls_mul hm hm) ?_
    let Nfn1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => Nfn n (fun j => q j.castSucc)
    let d1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => d n (fun j => q j.castSucc)
    let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n (fun j => q j.castSucc)
    let B1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => B n (fun j => q j.castSucc)
    let t1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => tfn n (fun j => q j.castSucc)
    have hN1 : IsLogspaceComputableFn (k + 1) Nfn1 := isLogspaceComputableFn_weakenLast hN
    have hd1 : IsLogspaceComputableFn (k + 1) d1 := isLogspaceComputableFn_weakenLast hd
    have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
    have hB1 : IsLogspaceComputableFn (k + 1) B1 := isLogspaceComputableFn_weakenLast hB
    have ht1 : IsLogspaceComputableFn (k + 1) t1 := isLogspaceComputableFn_weakenLast ht
    let rk1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q =>
      (optFin (q (Fin.last k)) (m1 n q * m1 n q) (Nat.mul_pos (hm_pos n _) (hm_pos n _))).1
    have hrk1 : IsLogspaceComputableFn (k + 1) rk1 :=
      ls_optFin (fun n q => Nat.mul_pos (hm_pos n _) (hm_pos n _)) (ls_proj (Fin.last k)) (ls_mul hm1 hm1)
    let wS1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => optWSum (Nfn1 n q)
    have hwS1 : IsLogspaceComputableFn (k + 1) wS1 := ls_optWSum hN1
    have hpfx1 := schemaOptPrefixSC_gen Nfn1 d1 m1 B1
      (fun n q => hm_pos n _) (fun n q => hd_pos n _) (fun n q => hb_pos n _) hN1 hd1 hm1 hB1
    have hkC1 := scConstBits_gen (fun n q => optNi (d1 n q) (m1 n q) (B1 n q)) wS1
      (fun n q => rk1 n q % m1 n q) (ls_optNi hd1 hm1 hB1) hwS1 (ls_mod hrk1 hm1)
    have htC1 := scConstBits_gen (fun n q => optNi (d1 n q) (m1 n q) (B1 n q)) wS1
      t1 (ls_optNi hd1 hm1 hB1) hwS1 ht1
    let kLtSC : ∀ n q, SC (optNi (d1 n q) (m1 n q) (B1 n q)) 1 := fun n q =>
      scPipe (scShare (scConst (optNi (d1 n q) (m1 n q) (B1 n q)) (wS1 n q) fun b => decide (((rk1 n q % m1 n q) / 2 ^ b.1) % 2 = 1))
          (schemaOptPrefixSC (Nfn1 n q) (d1 n q) (m1 n q) (B1 n q)
            (Nat.ne_of_gt (hm_pos n _)) (Nat.ne_of_gt (hd_pos n _)) (Nat.ne_of_gt (hb_pos n _))))
        (scOf (ltNatCircuit (wS1 n q)) (ltNatCircuit_numInputs (wS1 n q)) (ltNatCircuit_numOutputs (wS1 n q)))
        fun b =>
          if hb : b.1 < wS1 n q then ⟨b.1, by omega⟩
          else
            have hr : rk1 n q / m1 n q < m1 n q :=
              div_lt_of_lt_mul_left (optFin (q (Fin.last k)) (m1 n q * m1 n q) (Nat.mul_pos (hm_pos n _) (hm_pos n _))).2
            have hb2 : b.1 - wS1 n q < optCWStride (Nfn1 n q) (m1 n q) := by
              have := b.2; dsimp only [optCWStride, wS1] at *; omega
            have hProd := mul_add_lt_mul_left hr hb2
            ⟨wS1 n q + (wS1 n q + wS1 n q + m1 n q * wS1 n q) +
              (rk1 n q / m1 n q) * optCWStride (Nfn1 n q) (m1 n q) + (b.1 - wS1 n q),
              by dsimp only [schemaOptPfxOut, optCWStride, wS1] at *; omega⟩
    have hkLt : HasParamDirectCircuitGen (k + 1) (fun n q => (kLtSC n q).c) := by
      refine scPipe_hasParamDirectGen _ _ _ (scShare_hasParamDirectGen _ _ hkC1 hpfx1)
        (ltNatCircuit_hasParamDirectGen wS1 hwS1) ?_
      have hNW := isLogspaceComputableFn_weakenLast hN1
      have hmW := isLogspaceComputableFn_weakenLast hm1
      have hrkW := isLogspaceComputableFn_weakenLast hrk1
      have hwSW := isLogspaceComputableFn_weakenLast hwS1
      have hbW := ls_proj (k := k + 2) (Fin.last (k + 1))
      refine isLogspaceComputableFn_congr (fun _ _ => by dsimp only [hbW]; split_ifs <;> rfl)
        (ls_ifLt hbW (ls_mul (ls_const 2) hwSW)
          (ls_ifLt hbW hwSW hbW
            (ls_add (ls_add (ls_add hwSW (ls_add (ls_add hwSW hwSW) (ls_mul hmW hwSW)))
              (ls_mul (ls_div hrkW hmW) (ls_optCWStride hNW hmW))) (ls_sub hbW hwSW)))
          (ls_const 0))
    let sumPosSC : ∀ n q, SC (optNi (d1 n q) (m1 n q) (B1 n q)) (wS1 n q + 1) := fun n q =>
      scPipe (scShare (schemaOptPrefixSC (Nfn1 n q) (d1 n q) (m1 n q) (B1 n q)
            (Nat.ne_of_gt (hm_pos n _)) (Nat.ne_of_gt (hd_pos n _)) (Nat.ne_of_gt (hb_pos n _)))
          (scConst (optNi (d1 n q) (m1 n q) (B1 n q)) (wS1 n q) fun b => decide (((rk1 n q % m1 n q) / 2 ^ b.1) % 2 = 1)))
        (scOf (claAddCircuit (wS1 n q)) (claAddCircuit_numInputs (wS1 n q)) (claAddCircuit_numOutputs (wS1 n q)))
        fun b =>
          if hb : b.1 < wS1 n q then
            have hr : rk1 n q / m1 n q < m1 n q :=
              div_lt_of_lt_mul_left (optFin (q (Fin.last k)) (m1 n q * m1 n q) (Nat.mul_pos (hm_pos n _) (hm_pos n _))).2
            have hProd := mul_add_lt_mul_left hr hb
            ⟨wS1 n q + wS1 n q + (rk1 n q / m1 n q) * wS1 n q + b.1,
              by dsimp only [schemaOptPfxOut, wS1] at *; omega⟩
          else ⟨schemaOptPfxOut (Nfn1 n q) (m1 n q) + (b.1 - wS1 n q), by have := b.2; omega⟩
    have hsumPos : HasParamDirectCircuitGen (k + 1) (fun n q => (sumPosSC n q).c) := by
      refine scPipe_hasParamDirectGen _ _ _ (scShare_hasParamDirectGen _ _ hpfx1 hkC1)
        (claAddCircuit_hasParamDirectGen_param wS1 hwS1) ?_
      have hNW := isLogspaceComputableFn_weakenLast hN1
      have hmW := isLogspaceComputableFn_weakenLast hm1
      have hrkW := isLogspaceComputableFn_weakenLast hrk1
      have hwSW := isLogspaceComputableFn_weakenLast hwS1
      have hbW := ls_proj (k := k + 2) (Fin.last (k + 1))
      refine isLogspaceComputableFn_congr (fun _ _ => by dsimp only [hbW]; split_ifs <;> rfl)
        (ls_ifLt hbW (ls_mul (ls_const 2) hwSW)
          (ls_ifLt hbW hwSW
            (ls_add (ls_add (ls_add hwSW hwSW) (ls_mul (ls_div hrkW hmW) hwSW)) hbW)
            (ls_add (ls_schemaOptPfxOut hNW hmW) (ls_sub hbW hwSW)))
          (ls_const 0))
    have htrunc : HasParamDirectCircuitGen (k + 1) (fun n q =>
        (scPipe (sumPosSC n q) (scWire (wS1 n q) (wS1 n q) id) fun b => ⟨b.1, by have := b.2; omega⟩).c) := by
      refine scPipe_hasParamDirectGen _ _ _ hsumPos (scWireId_gen wS1 hwS1) ?_
      exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
        (ls_ifLt (ls_proj (Fin.last (k + 1))) (isLogspaceComputableFn_weakenLast hwS1)
          (ls_proj (Fin.last (k + 1))) (ls_const 0))
    have heqT := scPipeDirect_hasParamDirectGen _
      (fun n q => scOf (eqBitsCircuit (wS1 n q)) (eqBitsCircuit_numInputs (wS1 n q)) (eqBitsCircuit_numOutputs (wS1 n q)))
      (scCastOut_gen (fun n q => (two_mul (wS1 n q)).symm) _ (scShare_hasParamDirectGen _ _ htrunc htC1))
      (eqBitsCircuit_hasParamDirectGen wS1 hwS1)
    refine hasParamDirectCircuitGen_congr (fun n q => rfl)
      (scPipeDirect_hasParamDirectGen _
        (fun _ _ => scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true))
        (scCastOut_gen (fun _ _ => (by decide : 1 + 1 = 2 * 1)) _ (scShare_hasParamDirectGen _ _ hkLt heqT))
        (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1)))
  have hpfx := schemaOptPrefixSC_gen Nfn d m B hm_pos hd_pos hb_pos hN hd hm hB
  have hsel := selectOneHotCircuit_hasParamDirectGen (fun n p => m n p * m n p) (fun n p => optWSum (Nfn n p))
    (ls_mul hm hm) (ls_optWSum hN)
  have hpicked : HasParamDirectCircuitGen k (fun n p =>
      (scPipe (scShare (optSlotPairMatchesSC (Nfn n p) (d n p) (m n p) (B n p)
            (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hd_pos n p)) (Nat.ne_of_gt (hb_pos n p)) (tfn n p))
          (schemaOptPrefixSC (Nfn n p) (d n p) (m n p) (B n p)
            (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hd_pos n p)) (Nat.ne_of_gt (hb_pos n p))))
        (scOf (selectOneHotCircuit (m n p * m n p) (optWSum (Nfn n p)))
          (selectOneHotCircuit_numInputs (m n p * m n p) (optWSum (Nfn n p)))
          (selectOneHotCircuit_numOutputs (m n p * m n p) (optWSum (Nfn n p))))
        fun b =>
          if hb : b.1 < m n p * m n p then ⟨b.1, by omega⟩
          else
            let wSum := optWSum (Nfn n p)
            let rest := b.1 - m n p * m n p
            let rk := rest / wSum
            let bit := rest % wSum
            let r := rk / m n p
            let k := rk % m n p
            have hrest : rest < m n p * m n p * wSum := by have := b.2; dsimp only [rest, wSum] at *; omega
            have hr : r < m n p := div_div_lt_of_lt_mul3 hrest
            have hk : k < m n p := Nat.mod_lt _ (hm_pos n p)
            have hbit : bit < wSum := Nat.mod_lt _ (by dsimp only [wSum, optWSum]; omega)
            have hProdK : wSum + k * wSum + bit < optCWStride (Nfn n p) (m n p) := by
              dsimp only [optCWStride, wSum] at *; have := mul_add_lt_mul_left hk hbit; omega
            have hProdR := mul_add_lt_mul_left hr hProdK
            ⟨m n p * m n p + (wSum + wSum + m n p * wSum) + r * optCWStride (Nfn n p) (m n p) + wSum + k * wSum + bit,
              by dsimp only [schemaOptPfxOut, optCWStride, wSum] at *; omega⟩).c) := by
    refine scPipe_hasParamDirectGen _ _ _ (scShare_hasParamDirectGen _ _ hmatches hpfx) hsel ?_
    have hNW := isLogspaceComputableFn_weakenLast hN
    have hmW := isLogspaceComputableFn_weakenLast hm
    have hwSW := ls_optWSum hNW
    have hmmW := ls_mul hmW hmW
    have hbW := ls_proj (k := k + 1) (Fin.last k)
    have hrest := ls_sub hbW hmmW
    have hrk := ls_div hrest hwSW
    have hbit := ls_mod hrest hwSW
    have hr := ls_div hrk hmW
    have hk := ls_mod hrk hmW
    refine isLogspaceComputableFn_congr (fun _ _ => by dsimp only [hbW, hrest, hrk, hbit, hr, hk, hmmW, hwSW]; split_ifs <;> rfl)
      (ls_ifLt hbW (ls_add hmmW (ls_mul hmmW hwSW))
        (ls_ifLt hbW hmmW hbW
          (ls_add (ls_add (ls_add (ls_add (ls_add hmmW (ls_add (ls_add hwSW hwSW) (ls_mul hmW hwSW)))
            (ls_mul hr (ls_optCWStride hNW hmW))) hwSW) (ls_mul hk hwSW)) hbit))
        (ls_const 0))
  dsimp only [optSlotWordSC]
  refine scPipe_hasParamDirectGen _ _ _ hpicked (scWireId_gen (fun n p => optWOut (Nfn n p)) (ls_optWOut hN)) ?_
  exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
    (ls_ifLt (ls_proj (Fin.last k)) (isLogspaceComputableFn_weakenLast (ls_optWOut hN))
      (ls_proj (Fin.last k)) (ls_const 0))

private lemma schemaOptRankAndWordNonDegSC_gen {k : ℕ} (Nfn d m B : ℕ → (Fin k → ℕ) → ℕ)
    (hm_pos : ∀ n p, 0 < m n p) (hd_pos : ∀ n p, 0 < d n p) (hb_pos : ∀ n p, 0 < B n p)
    (hN : IsLogspaceComputableFn k Nfn) (hd : IsLogspaceComputableFn k d)
    (hm : IsLogspaceComputableFn k m) (hB : IsLogspaceComputableFn k B) :
    HasParamDirectCircuitGen k (fun n p =>
      (schemaOptRankAndWordNonDegSC (Nfn n p) (d n p) (m n p) (B n p)
        (Nat.ne_of_gt (hm_pos n p)) (Nat.ne_of_gt (hd_pos n p)) (Nat.ne_of_gt (hb_pos n p))).c) := by
  dsimp only [schemaOptRankAndWordNonDegSC]
  refine scCastOut_gen (fun n p => optOutputBits_eq (Nfn n p)) _ ?_
  refine scArray_gen_clamped
    (fun n p => optNi (d n p) (m n p) (B n p)) (fun n p => optWOut (Nfn n p)) (fun n p => 2 + Nfn n p)
    (fun _ _ => by omega) _ (ls_optNi hd hm hB) (ls_optWOut hN) (ls_add (ls_const 2) hN) ?_
  let Nfn1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => Nfn n (fun j => q j.castSucc)
  let d1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => d n (fun j => q j.castSucc)
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => m n (fun j => q j.castSucc)
  let B1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q => B n (fun j => q j.castSucc)
  have hN1 : IsLogspaceComputableFn (k + 1) Nfn1 := isLogspaceComputableFn_weakenLast hN
  have hd1 : IsLogspaceComputableFn (k + 1) d1 := isLogspaceComputableFn_weakenLast hd
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hm
  have hB1 : IsLogspaceComputableFn (k + 1) B1 := isLogspaceComputableFn_weakenLast hB
  let slot1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n q =>
    (optFin (q (Fin.last k)) (2 + Nfn1 n q) (by omega)).1
  have hslot1 : IsLogspaceComputableFn (k + 1) slot1 :=
    ls_optFin (fun _ _ => by omega) (ls_proj (Fin.last k)) (ls_add (ls_const 2) hN1)
  have hpfx1 := schemaOptPrefixSC_gen Nfn1 d1 m1 B1
    (fun n q => hm_pos n _) (fun n q => hd_pos n _) (fun n q => hb_pos n _) hN1 hd1 hm1 hB1
  have hwOut1 := scWireId_gen (fun n q => optWOut (Nfn1 n q)) (ls_optWOut hN1)
  have hs0 : HasParamDirectCircuitGen (k + 1) (fun n q =>
      (optSlot0SC (Nfn1 n q) (d1 n q) (m1 n q) (B1 n q)
        (Nat.ne_of_gt (hm_pos n _)) (Nat.ne_of_gt (hd_pos n _)) (Nat.ne_of_gt (hb_pos n _))).c) := by
    dsimp only [optSlot0SC]
    refine scPipe_hasParamDirectGen _ _ _ hpfx1 hwOut1 ?_
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> rfl)
      (ls_ifLt (ls_proj (Fin.last (k + 1))) (isLogspaceComputableFn_weakenLast (ls_optWOut hN1))
        (ls_proj (Fin.last (k + 1))) (ls_const 0))
  have hs1 : HasParamDirectCircuitGen (k + 1) (fun n q =>
      (optSlot1SC (Nfn1 n q) (d1 n q) (m1 n q) (B1 n q)
        (Nat.ne_of_gt (hm_pos n _)) (Nat.ne_of_gt (hd_pos n _)) (Nat.ne_of_gt (hb_pos n _))).c) := by
    dsimp only [optSlot1SC]
    refine scPipe_hasParamDirectGen _ _ _ hpfx1 hwOut1 ?_
    have hNW := isLogspaceComputableFn_weakenLast hN1
    have hbW := ls_proj (k := k + 2) (Fin.last (k + 1))
    exact isLogspaceComputableFn_congr (fun _ _ => by dsimp only [hbW]; split_ifs <;> rfl)
      (ls_ifLt hbW (ls_optWOut hNW) (ls_add (ls_optWSum hNW) hbW) (ls_const 0))
  have hsWord := optSlotWordSC_gen Nfn1 d1 m1 B1 (fun n q => slot1 n q - 2)
    (fun n q => hm_pos n _) (fun n q => hd_pos n _) (fun n q => hb_pos n _) hN1 hd1 hm1 hB1
    (ls_sub hslot1 (ls_const 2))
  have hinner := hasParamDirectCircuitGen_ite (fun n q => slot1 n q - 1) _ _
    (ls_sub hslot1 (ls_const 1)) hs1 hsWord
  have houter := hasParamDirectCircuitGen_ite slot1 _ _ hslot1 hs0 hinner
  refine hasParamDirectCircuitGen_congr (fun n q => ?_) houter
  dsimp only [optSlotSC]
  by_cases h0 : slot1 n q = 0
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : slot1 n q = 1
    · rw [if_pos (by omega : slot1 n q - 1 = 0), if_pos h1]
    · rw [if_neg (by omega : slot1 n q - 1 ≠ 0), if_neg h1]

private lemma schemaOptRankAndWordCircuit_hasParamDirectGen :
    HasParamDirectCircuitGen 3 (fun N p => schemaOptRankAndWordCircuit N (p 0) (p 1) (p 2)) := by
  have hN : IsLogspaceComputableFn 3 (fun N _ => N) := ls_n
  have hd : IsLogspaceComputableFn 3 (fun _ p => p 0) := ls_proj 0
  have hm : IsLogspaceComputableFn 3 (fun _ p => p 1) := ls_proj 1
  have hB : IsLogspaceComputableFn 3 (fun _ p => p 2) := ls_proj 2
  have hdeg_gen : HasParamDirectCircuitGen 3 (fun N p =>
      (scConst (optNi (p 0) (p 1) (p 2)) (optOutputBits N) fun idx =>
        let wOut := Nat.log 2 (N + 2) + 1
        if idx.1 / wOut = 0 then decide ((p 0 / 2 ^ (idx.1 % wOut)) % 2 = 1) else false).c) := by
    refine scConst_gen (fun _ p => optNi (p 0) (p 1) (p 2)) (fun N _ => optOutputBits N) _
      (ls_optNi hd hm hB) (ls_mul (ls_add (ls_const 2) hN) (ls_optWOut hN)) ?_
    have hNW := isLogspaceComputableFn_weakenLast hN
    have hdW := isLogspaceComputableFn_weakenLast hd
    have hwOutW := ls_optWOut hNW
    have hidx := ls_proj (k := 4) (Fin.last 3)
    refine isLogspaceComputableFn_congr (fun N a => ?_)
      (ls_ifLt hidx (ls_mul (ls_add (ls_const 2) hNW) hwOutW)
        (ls_ifEq (ls_div hidx hwOutW) (ls_const 0)
          (ls_bitTest hdW (ls_mod hidx hwOutW)) (ls_const 0))
        (ls_const 0))
    dsimp only [hidx, hwOutW, optWOut]
    by_cases h1 : a (Fin.last 3) < optOutputBits N
    · have h1' : a (Fin.last 3) < (2 + N) * (Nat.log 2 (N + 2) + 1) := h1
      rw [dif_pos h1, if_pos h1']
      by_cases h2 : a (Fin.last 3) / (Nat.log 2 (N + 2) + 1) = 0
      · rw [if_pos h2, if_pos h2]
        have h0_eq : (0 : Fin 3).castSucc = (0 : Fin 4) := rfl
        have h3_eq : Fin.last 3 = (3 : Fin 4) := rfl
        simp only [h0_eq, h3_eq]
        by_cases h3 : a 0 / 2 ^ (a 3 % (Nat.log 2 (N + 2) + 1)) % 2 = 1
        · simp [h3]
        · have hmod := Nat.mod_two_eq_zero_or_one (a 0 / 2 ^ (a 3 % (Nat.log 2 (N + 2) + 1)))
          have h0 : a 0 / 2 ^ (a 3 % (Nat.log 2 (N + 2) + 1)) % 2 = 0 := by omega
          simp [h3, h0]
      · rw [if_neg h2, if_neg h2]; rfl
    · have h1' : ¬ a (Fin.last 3) < (2 + N) * (Nat.log 2 (N + 2) + 1) := h1
      rw [dif_neg h1, if_neg h1']
  let dNZ : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => optNZ (p 0)
  let mNZ : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => optNZ (p 1)
  let BNZ : ℕ → (Fin 3 → ℕ) → ℕ := fun _ p => optNZ (p 2)
  have hnondeg_gen := schemaOptRankAndWordNonDegSC_gen (fun N _ => N) dNZ mNZ BNZ
    (fun _ _ => optNZ_pos _) (fun _ _ => optNZ_pos _) (fun _ _ => optNZ_pos _)
    hN (ls_optNZ hd) (ls_optNZ hm) (ls_optNZ hB)
  have hite := hasParamDirectCircuitGen_ite (fun _ p => p 0 * p 1 * p 2) _ _
    (ls_mul (ls_mul hd hm) hB) hdeg_gen hnondeg_gen
  refine hasParamDirectCircuitGen_congr (fun N p => ?_) hite
  dsimp only [schemaOptRankAndWordCircuit, schemaOptRankAndWordSC]
  by_cases hdeg : p 1 = 0 ∨ p 0 = 0 ∨ p 2 = 0
  · have hmul0 : p 0 * p 1 * p 2 = 0 := by rcases hdeg with h | h | h <;> simp [h]
    rw [if_pos hmul0, dif_pos hdeg]
  · push Not at hdeg
    obtain ⟨hm0, hd0, hB0⟩ := hdeg
    have hmulne : p 0 * p 1 * p 2 ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero hd0 hm0) hB0
    rw [if_neg hmulne, dif_neg (by omega)]
    have hfn : ∀ a b c ha hb hc a' b' c' ha' hb' hc', a = a' → b = b' → c = c' →
        (schemaOptRankAndWordNonDegSC N a b c ha hb hc).c =
          (schemaOptRankAndWordNonDegSC N a' b' c' ha' hb' hc').c := by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl; rfl
    exact hfn _ _ _ _ _ _ _ _ _ _ _ _ (optNZ_eq_self hd0) (optNZ_eq_self hm0) (optNZ_eq_self hB0)

private lemma optSlotPairMatchesSC_eval {N d m B : ℕ}
    (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) (hmN : m ≤ N)
    (x : Fin (optNi d m B) → Bool) (t : ℕ) (htN : t < N)
    (startVal lenVal : Fin m → ℕ)
    (hstart : ∀ r : Fin m,
      bitsToNat (fun b : Fin (optWSum N) =>
        scEval (schemaOptPrefixSC N d m B hm0 hd0 hb0) x
          ⟨optWSum N + optWSum N + r.1 * optWSum N + b.1, by
            have := mul_add_lt_mul_left r.2 b.2; dsimp only [schemaOptPfxOut]; omega⟩) = startVal r)
    (hlen : ∀ r : Fin m, lenVal r ≤ m ∧
      bitsToNat (fun b : Fin (optWSum N) =>
        scEval (schemaOptPrefixSC N d m B hm0 hd0 hb0) x
          ⟨optWSum N + optWSum N + m * optWSum N + r.1 * optCWStride N m + b.1, by
            have h1 : b.1 < optCWStride N m := by have := b.2; dsimp only [optCWStride]; omega
            have := mul_add_lt_mul_left r.2 h1; dsimp only [schemaOptPfxOut]; omega⟩) = lenVal r)
    (hstart_le : ∀ r : Fin m, startVal r ≤ m * m) :
    ∀ r k : Fin m,
      scEval (optSlotPairMatchesSC N d m B hm0 hd0 hb0 t) x ⟨r.1 * m + k.1, mul_add_lt_mul_left r.2 k.2⟩ = true ↔
        k.1 < lenVal r ∧ startVal r + k.1 = t := by
  intro r k
  have hwb := optWOut_bounds N
  dsimp only [optSlotPairMatchesSC]
  rw [scEval_scCastOut, scEval_scArray_one]
  dsimp only [optSlotPairMatchEntrySC]
  have hdiv : (r.1 * m + k.1) / m = r.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hm0), Nat.div_eq_of_lt k.2, Nat.add_zero]
  have hmod : (r.1 * m + k.1) % m = k.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
  have hge_and : 1 ≤ 1 := le_refl 1
  rw [scEval_scPipeDirect, scEval_and1, scEval_scCastOut, scEval_scCastOut,
      scEval_scShare_left _ _ _ _ (by decide), scEval_scShare_right _ _ _ _ hge_and]
  rw [Bool.and_eq_true]
  refine and_congr ?_ ?_
  · rw [scEval_scPipe, scEval_ltNat, decide_eq_true_eq]
    have hL : bitsToNat (fun b : Fin (optWSum N) =>
        scEval (scShare (scConst (optNi d m B) (optWSum N) fun b => decide (((r.1 * m + k.1) % m / 2 ^ b.1) % 2 = 1))
          (schemaOptPrefixSC N d m B hm0 hd0 hb0)) x ⟨b.1, by omega⟩) = k.1 := by
      have heq : (fun b : Fin (optWSum N) =>
          scEval (scShare (scConst (optNi d m B) (optWSum N) fun b => decide (((r.1 * m + k.1) % m / 2 ^ b.1) % 2 = 1))
            (schemaOptPrefixSC N d m B hm0 hd0 hb0)) x ⟨b.1, by omega⟩) =
          fun b : Fin (optWSum N) => decide ((k.1 / 2 ^ b.1) % 2 = 1) := by
        funext b; rw [scEval_scShare_left _ _ _ _ b.2, scEval_scConst, hmod]
      rw [heq]; exact bitsToNat_encode k.1 (lt_trans k.2 (hwb.2.2.2.2.2.2 m hmN).2.2)
    have hR : bitsToNat (fun b : Fin (optWSum N) =>
        scEval (scShare (scConst (optNi d m B) (optWSum N) fun b => decide (((r.1 * m + k.1) % m / 2 ^ b.1) % 2 = 1))
          (schemaOptPrefixSC N d m B hm0 hd0 hb0)) x
          ⟨optWSum N + (optWSum N + optWSum N + m * optWSum N) + ((r.1 * m + k.1) / m) * optCWStride N m + (optWSum N + b.1 - optWSum N), by
            have h1 : b.1 < optCWStride N m := by have := b.2; dsimp only [optCWStride]; omega
            have := mul_add_lt_mul_left (div_lt_of_lt_mul_left (mul_add_lt_mul_left r.2 k.2)) h1
            dsimp only [schemaOptPfxOut]; omega⟩) = lenVal r := by
      rw [← (hlen r).2]; congr 1; funext b
      have hgeR : optWSum N ≤ optWSum N + (optWSum N + optWSum N + m * optWSum N) +
          ((r.1 * m + k.1) / m) * optCWStride N m + (optWSum N + b.1 - optWSum N) := by omega
      rw [scEval_scShare_right _ _ _ _ hgeR]
      congr 1; exact Fin.ext (by dsimp only; rw [hdiv]; omega)
    have hnot : ∀ b : Fin (optWSum N), ¬ (optWSum N + b.1 < optWSum N) := fun b => by omega
    simp only [Fin.is_lt, ↓reduceDIte, hnot]
    rw [hL, hR]
  · have h01 : ∀ h, (⟨1 - 1, h⟩ : Fin 1) = ⟨0, by decide⟩ := fun _ => Fin.ext rfl
    rw [h01, scEval_scPipeDirect, scEval_eqBits_nat]
    have hlr : ∀ a b c d : ℕ, a = c → b = d → (a = b ↔ c = d) := fun _ _ _ _ h1 h2 => by rw [h1, h2]
    refine hlr _ _ _ _ ?_ ?_
    · refine Eq.trans (congrArg bitsToNat (funext fun b => by
        rw [scEval_scCastOut, scEval_scShare_left _ _ _ _ b.2, scEval_scPipe, scEval_scWire, scEval_scPipe])) ?_
      dsimp only [id]
      have htr := bitsToNat_trunc (by omega : optWSum N ≤ optWSum N + 1)
        (fun b : Fin (optWSum N + 1) => scEval (scOf (claAddCircuit (optWSum N))
          (claAddCircuit_numInputs (optWSum N)) (claAddCircuit_numOutputs (optWSum N)))
          (fun i => scEval (scShare (schemaOptPrefixSC N d m B hm0 hd0 hb0)
            (scConst (optNi d m B) (optWSum N) fun b => decide (((r.1 * m + k.1) % m / 2 ^ b.1) % 2 = 1))) x
            (if hb : i.1 < optWSum N then
              ⟨optWSum N + optWSum N + ((r.1 * m + k.1) / m) * optWSum N + i.1, by
                have := mul_add_lt_mul_left (div_lt_of_lt_mul_left (mul_add_lt_mul_left r.2 k.2)) hb
                dsimp only [schemaOptPfxOut]; omega⟩
             else ⟨schemaOptPfxOut N m + (i.1 - optWSum N), by have := i.2; omega⟩)) b)
      rw [scEval_claAdd] at htr
      have hA : bitsToNat (fun i : Fin (optWSum N) =>
          scEval (scShare (schemaOptPrefixSC N d m B hm0 hd0 hb0)
            (scConst (optNi d m B) (optWSum N) fun b => decide (((r.1 * m + k.1) % m / 2 ^ b.1) % 2 = 1))) x
            (if hb : i.1 < optWSum N then
              ⟨optWSum N + optWSum N + ((r.1 * m + k.1) / m) * optWSum N + i.1, by
                have := mul_add_lt_mul_left (div_lt_of_lt_mul_left (mul_add_lt_mul_left r.2 k.2)) hb
                dsimp only [schemaOptPfxOut]; omega⟩
             else ⟨schemaOptPfxOut N m + (i.1 - optWSum N), by have := i.2; omega⟩)) = startVal r := by
        rw [← hstart r]; congr 1; funext i
        have hltA : optWSum N + optWSum N + (r.1 * m + k.1) / m * optWSum N + i.1 < schemaOptPfxOut N m := by
          have := mul_add_lt_mul_left (div_lt_of_lt_mul_left (mul_add_lt_mul_left r.2 k.2)) i.2
          dsimp only [schemaOptPfxOut]; omega
        rw [dif_pos i.2, scEval_scShare_left _ _ _ _ hltA]
        congr 1; exact Fin.ext (by dsimp only; rw [hdiv])
      have hB : bitsToNat (fun i : Fin (optWSum N) =>
          scEval (scShare (schemaOptPrefixSC N d m B hm0 hd0 hb0)
            (scConst (optNi d m B) (optWSum N) fun b => decide (((r.1 * m + k.1) % m / 2 ^ b.1) % 2 = 1))) x
            (if hb : optWSum N + i.1 < optWSum N then
              ⟨optWSum N + optWSum N + ((r.1 * m + k.1) / m) * optWSum N + (optWSum N + i.1), by
                have := mul_add_lt_mul_left (div_lt_of_lt_mul_left (mul_add_lt_mul_left r.2 k.2)) hb
                dsimp only [schemaOptPfxOut]; omega⟩
             else ⟨schemaOptPfxOut N m + (optWSum N + i.1 - optWSum N), by have := i.2; omega⟩)) = k.1 := by
        refine Eq.trans (congrArg bitsToNat (funext fun i => ?_))
          (bitsToNat_encode k.1 (lt_trans k.2 (hwb.2.2.2.2.2.2 m hmN).2.2))
        have hgeB : schemaOptPfxOut N m ≤ schemaOptPfxOut N m + (optWSum N + i.1 - optWSum N) := by omega
        rw [dif_neg (by omega), scEval_scShare_right _ _ _ _ hgeB, scEval_scConst, hmod]
        congr 1; simp
      rw [hA, hB] at htr
      have hsum_lt : startVal r + k.1 < 2 ^ optWSum N := by
        have h1 := (hwb.2.2.2.2.2.2 m hmN).1
        have h2 : 2 ^ (optWSum N - 1) ≤ 2 ^ optWSum N := Nat.pow_le_pow_right (by decide) (by omega)
        have hst := hstart_le r
        have := k.2; omega
      rw [Nat.mod_eq_of_lt hsum_lt] at htr
      exact htr
    · refine Eq.trans (congrArg bitsToNat (funext fun b => ?_))
        (bitsToNat_encode t (hwb.2.2.2.2.2.2 t (Nat.le_of_lt htN)).2.2)
      have hgeT : optWSum N ≤ optWSum N + b.1 := by omega
      rw [scEval_scCastOut, scEval_scShare_right _ _ _ _ hgeT, scEval_scConst]
      congr 1; simp

private lemma optSlotWordSC_eval {N d m B : ℕ}
    (hm0 : m ≠ 0) (hd0 : d ≠ 0) (hb0 : B ≠ 0) (hmN : m ≤ N)
    (x : Fin (optNi d m B) → Bool) (t : ℕ) (r0 k0 : Fin m) (letter : ℕ) (hlet : letter < m)
    (huniq : ∀ j : Fin (m * m),
      scEval (optSlotPairMatchesSC N d m B hm0 hd0 hb0 t) x j = true ↔
        j = ⟨r0.1 * m + k0.1, mul_add_lt_mul_left r0.2 k0.2⟩)
    (hword : bitsToNat (fun b : Fin (optWSum N) =>
      scEval (schemaOptPrefixSC N d m B hm0 hd0 hb0) x
        ⟨optWSum N + optWSum N + m * optWSum N + r0.1 * optCWStride N m + optWSum N + k0.1 * optWSum N + b.1, by
          have h1 : optWSum N + k0.1 * optWSum N + b.1 < optCWStride N m := by
            have := mul_add_lt_mul_left k0.2 b.2; dsimp only [optCWStride]; omega
          have := mul_add_lt_mul_left r0.2 h1; dsimp only [schemaOptPfxOut]; omega⟩) = letter) :
    bitsToNat (fun b : Fin (optWOut N) => scEval (optSlotWordSC N d m B hm0 hd0 hb0 t) x b) = letter := by
  have hwb := optWOut_bounds N
  let j0 : Fin (m * m) := ⟨r0.1 * m + k0.1, mul_add_lt_mul_left r0.2 k0.2⟩
  have htrunc_in : (fun b : Fin (optWOut N) => scEval (optSlotWordSC N d m B hm0 hd0 hb0 t) x b) =
      fun b : Fin (optWOut N) =>
        scEval (schemaOptPrefixSC N d m B hm0 hd0 hb0) x
          ⟨optWSum N + optWSum N + m * optWSum N + r0.1 * optCWStride N m + optWSum N + k0.1 * optWSum N + b.1, by
            have hbS : b.1 < optWSum N := lt_of_lt_of_le b.2 hwb.2.2.2.2.2.1
            have h1 : optWSum N + k0.1 * optWSum N + b.1 < optCWStride N m := by
              have := mul_add_lt_mul_left k0.2 hbS; dsimp only [optCWStride]; omega
            have := mul_add_lt_mul_left r0.2 h1; dsimp only [schemaOptPfxOut]; omega⟩ := by
    funext b
    dsimp only [optSlotWordSC]
    rw [scEval_scPipe, scEval_scWire, scEval_scPipe]
    rw [scEval_selOH_unique (m * m) (optWSum N) _ j0 _ _]
    · have hbS : b.1 < optWSum N := lt_of_lt_of_le b.2 hwb.2.2.2.2.2.1
      have hgeP : m * m ≤ m * m + (optWSum N + optWSum N + m * optWSum N) +
          ((m * m + j0.1 * optWSum N + b.1 - m * m) / optWSum N / m) * optCWStride N m + optWSum N +
          ((m * m + j0.1 * optWSum N + b.1 - m * m) / optWSum N % m) * optWSum N +
          (m * m + j0.1 * optWSum N + b.1 - m * m) % optWSum N := by omega
      dsimp only [id]
      rw [dif_neg (by omega), scEval_scShare_right _ _ _ _ hgeP]
      have hdiv_w : (m * m + j0.1 * optWSum N + b.1 - m * m) / optWSum N = j0.1 := by
        rw [Nat.add_assoc (m * m), Nat.add_sub_cancel_left, Nat.mul_comm, Nat.mul_add_div hwb.2.2.2.2.1,
            Nat.div_eq_of_lt hbS, Nat.add_zero]
      have hmod_w : (m * m + j0.1 * optWSum N + b.1 - m * m) % optWSum N = b.1 := by
        rw [Nat.add_assoc (m * m), Nat.add_sub_cancel_left, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hbS]
      have hdiv_m : j0.1 / m = r0.1 := by
        dsimp only [j0]
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero hm0), Nat.div_eq_of_lt k0.2, Nat.add_zero]
      have hmod_m : j0.1 % m = k0.1 := by
        dsimp only [j0]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k0.2]
      congr 1; exact Fin.ext (by dsimp only; rw [hdiv_w, hmod_w, hdiv_m, hmod_m]; omega)
    · rw [dif_pos j0.2, scEval_scShare_left _ _ _ _ j0.2]; exact (huniq j0).mpr rfl
    · intro j hj; rw [dif_pos j.2, scEval_scShare_left _ _ _ _ j.2] at hj; exact (huniq j).mp hj
  rw [htrunc_in]
  have htr := bitsToNat_trunc hwb.2.2.2.2.2.1 (fun b : Fin (optWSum N) =>
    scEval (schemaOptPrefixSC N d m B hm0 hd0 hb0) x
      ⟨optWSum N + optWSum N + m * optWSum N + r0.1 * optCWStride N m + optWSum N + k0.1 * optWSum N + b.1, by
        have h1 : optWSum N + k0.1 * optWSum N + b.1 < optCWStride N m := by
          have := mul_add_lt_mul_left k0.2 b.2; dsimp only [optCWStride]; omega
        have := mul_add_lt_mul_left r0.2 h1; dsimp only [schemaOptPfxOut]; omega⟩)
  rw [hword] at htr
  have hlet_lt : letter < 2 ^ optWOut N :=
    lt_trans hlet (hwb.2.2.2.2.2.2 m hmN).2.1
  rw [Nat.mod_eq_of_lt hlet_lt] at htr
  exact htr

/-- Correctness, polynomial size, `O(log² N)` depth, and parameterized logspace uniformity for
`schemaOptRankAndWordCircuit`.
*Proof hint*: Show `clearDenomStageCircuit_correct_and_uniform`,
`boolMatPowBatchCircuit_correct_and_uniform`, `shortestPathTreeCircuit_correct_and_uniform`, and
`predCount` sorting make `schemaOptRankAndWordCircuit` simulate `optRank` and `optWord` bit-for-bit,
then verify depth `O(log² N)` and `HasParamDirectCircuitGen 3` using the circuit composition lemmas. -/
lemma schemaOptRankAndWordCircuit_correct_and_uniform :
    (∀ d m B (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B)
      (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
      (hvalid : IsValidRatInput d m P) (hbnd : ∀ i r c, IsBoundedRat B (P i r c))
      (hfin : Set.Finite (GenMonoid (ratGenSet P) : Set (Module.End ℝ (Fin d → ℝ))))
      (x : Fin (m * d * d * (2 * B + 1)) → Bool),
      (∀ k, x k = (encodePayload d m B P)[k.1]'(by
        have hlen := (encodeRatInput_length_and_bounds d m B hd hm hB P).1
        simp only [encodeRatInput, encLen, List.length_append] at hlen
        omega)) →
      letI : NeZero d := ⟨by omega⟩
      let N := encLen d m B
      decodeOptOutput N (fun o => (schemaOptRankAndWordCircuit N d m B).eval
        (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 (schemaOptRankAndWordCircuit_numInputs N d m B)⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.2 (schemaOptRankAndWordCircuit_numOutputs N d m B).symm⟩) =
        (optRank P, (optWord P).map Fin.val)) ∧
    HasParamDirectCircuitGen 3 (fun N p => schemaOptRankAndWordCircuit N (p 0) (p 1) (p 2)) ∧
    (∃ pS : Polynomial ℕ, ∀ N d m B, 1 ≤ d → 1 ≤ m → 1 ≤ B → encLen d m B = N →
      (schemaOptRankAndWordCircuit N d m B).size ≤ pS.eval N) ∧
    (∃ dS : ℕ, ∀ N d m B, 1 ≤ d → 1 ≤ m → 1 ≤ B → encLen d m B = N →
      (schemaOptRankAndWordCircuit N d m B).circuitDepth ≤ dS * (Nat.log 2 (N + 2)) ^ 2) := by
  refine ⟨?_, schemaOptRankAndWordCircuit_hasParamDirectGen, ?_, ?_⟩
  · intro d m B hd hm hB P hvalid hbnd hfin x hx
    let _ : NeZero d := ⟨by omega⟩
    let N := encLen d m B
    have hbnds := encodeRatInput_length_and_bounds d m B hd hm hB P
    have hdN : d ≤ N := hbnds.2.1
    have hmN : m ≤ N := hbnds.2.2.1
    have hBN : B ≤ N := hbnds.2.2.2.1
    have hm0 : m ≠ 0 := by omega
    have hd0 : d ≠ 0 := by omega
    have hb0 : B ≠ 0 := by omega
    have hndeg : ¬ (m = 0 ∨ d = 0 ∨ B = 0) := by omega
    have hwb := optWOut_bounds N
    have hopt := optWord_correct_and_optimal hvalid hfin
    have hord := sccRepsList_order_and_prefix P
    have hfm := flatMap_getElem_iff_take (sccRepsList P) (componentWord P)
    obtain ⟨hoptS, htotLen, hstart, hlen, hword⟩ :=
      schemaOptPrefixSC_eval (N := N) hd hm hB hdN hmN hBN P hvalid hbnd hfin x hx
    let isRep (r : Fin m) : Bool := (!isIdMat (P r)) && decide (sccRep P r = r)
    let lt : Fin m → Fin m → Prop := fun a b =>
      predCount P b < predCount P a ∨ (predCount P a = predCount P b ∧ a.1 < b.1)
    let repWord (r : Fin m) : List (Fin m) := if isRep r then componentWord P r else []
    let startVal (r : Fin m) : ℕ :=
      ∑ r' : Fin m, if isRep r' && decide (lt r' r) then (repWord r').length else 0
    have hstart_le : ∀ r : Fin m, startVal r ≤ m * m := fun r => by
      calc startVal r ≤ ∑ _r' : Fin m, m := Finset.sum_le_sum fun r' _ => by
            split_ifs; exact (hlen r').1; exact Nat.zero_le m
        _ = m * m := by simp
    let bits : Fin (optOutputBits N) → Bool := fun o =>
      (schemaOptRankAndWordCircuit N d m B).eval
        (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 (schemaOptRankAndWordCircuit_numInputs N d m B)⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.2 (schemaOptRankAndWordCircuit_numOutputs N d m B).symm⟩
    have hbits_eq : ∀ o : Fin (optOutputBits N),
        bits o = scEval (schemaOptRankAndWordNonDegSC N d m B hm0 hd0 hb0) x o := fun o => by
      have h1 : bits o = scEval (schemaOptRankAndWordSC N d m B) x o := rfl
      rw [h1]
      dsimp only [schemaOptRankAndWordSC]
      rw [dif_neg hndeg]
    have hslice_eq : ∀ (slot : Fin (2 + N)),
        decodeNatBits ((List.range (optWOut N)).map fun b =>
          if h : slot.1 * optWOut N + b < optOutputBits N then bits ⟨slot.1 * optWOut N + b, h⟩ else false) =
          bitsToNat (fun b : Fin (optWOut N) => scEval (optSlotSC N d m B hm0 hd0 hb0 slot) x b) := fun slot => by
      have hmap : ((List.range (optWOut N)).map fun b =>
          if h : slot.1 * optWOut N + b < optOutputBits N then bits ⟨slot.1 * optWOut N + b, h⟩ else false) =
          (List.range (optWOut N)).map fun b =>
            if h : b < optWOut N then scEval (optSlotSC N d m B hm0 hd0 hb0 slot) x ⟨b, h⟩ else false := by
        refine List.map_congr_left fun b hb => ?_
        have hb' : b < optWOut N := List.mem_range.mp hb
        have hlt : slot.1 * optWOut N + b < optOutputBits N := mul_add_lt_mul_left slot.2 hb'
        rw [dif_pos hlt, dif_pos hb', hbits_eq]
        dsimp only [schemaOptRankAndWordNonDegSC]
        rw [scEval_scCastOut]
        exact scEval_scArray_w (by dsimp only [optWOut]; omega) _ x slot ⟨b, hb'⟩
      rw [hmap, decodeNatBits_range_eq_bitsToNat]
    have hslot0 : bitsToNat (fun b : Fin (optWOut N) =>
        scEval (optSlotSC N d m B hm0 hd0 hb0 ⟨0, by omega⟩) x b) = optRank P := by
      dsimp only [optSlotSC]; rw [if_pos rfl]; dsimp only [optSlot0SC]
      refine Eq.trans (congrArg bitsToNat (funext fun b => by rw [scEval_scPipe, scEval_scWire])) ?_
      dsimp only [id]
      have htr := bitsToNat_trunc hwb.2.2.2.2.2.1 (fun b : Fin (optWSum N) =>
        scEval (schemaOptPrefixSC N d m B hm0 hd0 hb0) x ⟨b.1, by dsimp only [schemaOptPfxOut]; omega⟩)
      rw [hoptS] at htr
      have hrank_lt : optRank P < 2 ^ optWOut N := by
        have : optRank P ≤ d := by dsimp only [optRank]; omega
        have := (hwb.2.2.2.2.2.2 d hdN).2.1; omega
      rw [Nat.mod_eq_of_lt hrank_lt] at htr
      exact htr
    have hslot1 : bitsToNat (fun b : Fin (optWOut N) =>
        scEval (optSlotSC N d m B hm0 hd0 hb0 ⟨1, by omega⟩) x b) = (optWord P).length := by
      dsimp only [optSlotSC]; rw [if_neg (by decide), if_pos rfl]; dsimp only [optSlot1SC]
      refine Eq.trans (congrArg bitsToNat (funext fun b => by rw [scEval_scPipe, scEval_scWire])) ?_
      dsimp only [id]
      have htr := bitsToNat_trunc hwb.2.2.2.2.2.1 (fun b : Fin (optWSum N) =>
        scEval (schemaOptPrefixSC N d m B hm0 hd0 hb0) x ⟨optWSum N + b.1, by dsimp only [schemaOptPfxOut]; omega⟩)
      rw [htotLen] at htr
      have hlen_lt : (optWord P).length < 2 ^ optWOut N := by
        have := (hwb.2.2.2.2.2.2 d hdN).2.1; omega
      rw [Nat.mod_eq_of_lt hlen_lt] at htr
      exact htr
    have hslotT : ∀ (t : ℕ) (ht : t < (optWord P).length),
        bitsToNat (fun b : Fin (optWOut N) =>
          scEval (optSlotSC N d m B hm0 hd0 hb0 ⟨2 + t, by omega⟩) x b) =
          ((optWord P)[t]'ht).1 := by
      intro t ht
      have htN : t < N := by omega
      have hmatch_iff := optSlotPairMatchesSC_eval hm0 hd0 hb0 hmN x t htN startVal
        (fun r => (repWord r).length) hstart hlen hstart_le
      obtain ⟨i0, hi0, k0, hk0, hpos0, hval0⟩ := hfm.2.1 t ht
      let r0 : Fin m := (sccRepsList P)[i0]'hi0
      have hr0_rep : isRep r0 = true := (hord.2.1 r0).mp (List.getElem_mem hi0)
      have hr0_rw : repWord r0 = componentWord P r0 := if_pos hr0_rep
      have hk0_rw : k0 < (repWord r0).length := by rw [hr0_rw]; exact hk0
      have hk0_lt_m : k0 < m := lt_of_lt_of_le hk0_rw (hlen r0).1
      let k0Fin : Fin m := ⟨k0, hk0_lt_m⟩
      have hstart_r0 : startVal r0 = (((sccRepsList P).take i0).flatMap (componentWord P)).length :=
        (hord.2.2.2 i0 hi0).symm
      let j0 : Fin (m * m) := ⟨r0.1 * m + k0Fin.1, mul_add_lt_mul_left r0.2 k0Fin.2⟩
      have hj0_sel : scEval (optSlotPairMatchesSC N d m B hm0 hd0 hb0 t) x j0 = true :=
        (hmatch_iff r0 k0Fin).mpr ⟨hk0_rw, (congrArg (· + k0) hstart_r0).trans hpos0⟩
      have hj0_uniq : ∀ j : Fin (m * m), scEval (optSlotPairMatchesSC N d m B hm0 hd0 hb0 t) x j = true → j = j0 := by
        intro j hj
        let r1 : Fin m := ⟨j.1 / m, div_lt_of_lt_mul_left j.2⟩
        let k1 : Fin m := ⟨j.1 % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)⟩
        have hj_eq : j = ⟨r1.1 * m + k1.1, mul_add_lt_mul_left r1.2 k1.2⟩ :=
          Fin.ext (by dsimp only [r1, k1]; have hdm := Nat.div_add_mod j.1 m; rw [Nat.mul_comm] at hdm; omega)
        rw [hj_eq] at hj
        obtain ⟨hk1, hpos1⟩ := (hmatch_iff r1 k1).mp hj
        have hr1_rep : isRep r1 = true := by
          by_contra hf
          have hnf : isRep r1 = false := Bool.eq_false_iff.mpr hf
          have hrw_nil : repWord r1 = [] := if_neg (by rw [hnf]; exact Bool.false_ne_true)
          rw [hrw_nil] at hk1
          exact Nat.not_lt_zero k1.1 hk1
        have hr1_mem : r1 ∈ sccRepsList P := (hord.2.1 r1).mpr hr1_rep
        rw [List.mem_iff_getElem] at hr1_mem
        obtain ⟨i1, hi1, hr1_get⟩ := hr1_mem
        have hstart_r1 : startVal r1 = (((sccRepsList P).take i1).flatMap (componentWord P)).length := by
          rw [← hr1_get]; exact (hord.2.2.2 i1 hi1).symm
        have hr1_rw : repWord r1 = componentWord P r1 := if_pos hr1_rep
        have hk1' : k1.1 < (componentWord P ((sccRepsList P)[i1]'hi1)).length := by
          rw [hr1_get, ← hr1_rw]; exact hk1
        have heq_pos : (((sccRepsList P).take i1).flatMap (componentWord P)).length + k1.1 =
            (((sccRepsList P).take i0).flatMap (componentWord P)).length + k0 := by
          rw [← hstart_r1, hpos1, ← hpos0]
        obtain ⟨hi_eq, hk_eq⟩ := hfm.2.2 i1 i0 hi1 hi0 k1.1 k0 hk1' hk0 heq_pos
        subst hi_eq
        have hr_eq : r1 = r0 := hr1_get.symm
        apply Fin.ext
        rw [hj_eq]; dsimp only [j0, k0Fin]; rw [hr_eq, hk_eq]
      have huniq : ∀ j : Fin (m * m),
          scEval (optSlotPairMatchesSC N d m B hm0 hd0 hb0 t) x j = true ↔ j = j0 :=
        fun j => ⟨hj0_uniq j, fun h => h ▸ hj0_sel⟩
      dsimp only [optSlotSC]
      rw [if_neg (by omega), if_neg (by omega)]
      have hsub2 : 2 + t - 2 = t := by omega
      rw [hsub2]
      have hslot_val := optSlotWordSC_eval hm0 hd0 hb0 hmN x t r0 k0Fin
        ((repWord r0)[k0Fin.1]'hk0_rw).1 ((repWord r0)[k0Fin.1]'hk0_rw).2 huniq (hword r0 k0Fin hk0_rw)
      rw [hslot_val]
      have hget_rw : (repWord r0)[k0Fin.1]'hk0_rw = (componentWord P r0)[k0]'hk0 := by
        simp only [hr0_rw, k0Fin]
      exact congrArg Fin.val (hget_rw.trans hval0.symm)
    dsimp only [decodeOptOutput]
    apply Prod.ext
    · exact (hslice_eq ⟨0, by omega⟩).trans hslot0
    · have hs1 : decodeNatBits ((List.range (optWOut N)).map fun b =>
          if h : 1 * optWOut N + b < optOutputBits N then bits ⟨1 * optWOut N + b, h⟩ else false) =
          (optWord P).length := (hslice_eq ⟨1, by omega⟩).trans hslot1
      have hmin : min (optWord P).length N = (optWord P).length := Nat.min_eq_left (by omega)
      change (List.range (min (decodeNatBits ((List.range (optWOut N)).map fun b =>
          if h : 1 * optWOut N + b < optOutputBits N then bits ⟨1 * optWOut N + b, h⟩ else false)) N)).map _ = _
      rw [hs1, hmin]
      refine List.ext_getElem (by simp) fun t ht1 ht2 => ?_
      have ht : t < (optWord P).length := by simpa using ht1
      simp only [List.getElem_map, List.getElem_range]
      exact (hslice_eq ⟨2 + t, by omega⟩).trans (hslotT t ht)
  · obtain ⟨pS, hpS⟩ := schemaOptRankAndWordNonDegSC_size
    refine ⟨pS, fun N d m B hd hm hB hN => ?_⟩
    have hbnds := encodeRatInput_length_and_bounds d m B hd hm hB (fun _ => 1)
    have hdN : d ≤ N := hN ▸ hbnds.2.1
    have hmN : m ≤ N := hN ▸ hbnds.2.2.1
    have hBN : B ≤ N := hN ▸ hbnds.2.2.2.1
    dsimp only [schemaOptRankAndWordCircuit, schemaOptRankAndWordSC]
    rw [dif_neg (by omega)]
    exact hpS N d m B (by omega) (by omega) (by omega) hdN hmN hBN
  · obtain ⟨dS, hdS⟩ := schemaOptRankAndWordNonDegSC_depth
    refine ⟨dS, fun N d m B hd hm hB hN => ?_⟩
    have hbnds := encodeRatInput_length_and_bounds d m B hd hm hB (fun _ => 1)
    have hdN : d ≤ N := hN ▸ hbnds.2.1
    have hmN : m ≤ N := hN ▸ hbnds.2.2.1
    have hBN : B ≤ N := hN ▸ hbnds.2.2.2.1
    dsimp only [schemaOptRankAndWordCircuit, schemaOptRankAndWordSC]
    rw [dif_neg (by omega)]
    exact hdS N d m B (by omega) (by omega) (by omega) hdN hmN hBN

end RealCorankOneMonoids
