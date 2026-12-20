module

public import RealCorankOneMonoids.NC2ArithmeticCircuits

@[expose] public section

set_option autoImplicit false

open scoped Matrix

namespace RealCorankOneMonoids

section NC2ArithmeticMatrixAndGraphPrimitives

/-! ### `pow2ChainCircuit` uniformity -/

private def p2GatesAux (g0 s : ℕ) : ℕ → ℕ
  | 0 => g0
  | m + 1 => 2 * p2GatesAux g0 s m + s

private lemma p2GatesAux_numGates (init sq : BoolCircuit) (w : ℕ)
    (hinit : init.numOutputs = w) (hsqIn : sq.numInputs = 2 * w)
    (hsqOut : sq.numOutputs = w) (m : ℕ) :
    (pow2ChainCircuit init sq w hinit hsqIn hsqOut m).numGates = p2GatesAux init.numGates sq.numGates m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (pow2ChainCircuit init sq w hinit hsqIn hsqOut m).numGates +
      ((pow2ChainCircuit init sq w hinit hsqIn hsqOut m).numGates + sq.numGates) = _
    rw [ih, p2GatesAux]; omega

private lemma p2GatesAux_add_le (g0 s m : ℕ) :
    p2GatesAux g0 s m + s = 2 ^ m * (g0 + s) := by
  induction m with
  | zero => simp [p2GatesAux]
  | succ m ih =>
    rw [p2GatesAux, pow_succ, mul_two]
    nlinarith

private lemma p2GatesAux_mono (g0 s : ℕ) {a b : ℕ} (hab : a ≤ b) :
    p2GatesAux g0 s a ≤ p2GatesAux g0 s b := by
  have ha := p2GatesAux_add_le g0 s a
  have hb := p2GatesAux_add_le g0 s b
  have hp : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
  have := Nat.mul_le_mul_right (g0 + s) hp
  omega

private lemma p2GatesAux_sub_div (g0 s m : ℕ) :
    (p2GatesAux g0 s (m + 1) - s) / 2 = p2GatesAux g0 s m := by
  rw [p2GatesAux]
  have : 2 * p2GatesAux g0 s m + s - s = 2 * p2GatesAux g0 s m := by omega
  rw [this, Nat.mul_div_right _ (by norm_num)]

private lemma p2GatesRec_eq (g0 s m : ℕ) :
    natRec0 (fun t acc => if t = 0 then g0 else 2 * acc + s) (m + 1) = p2GatesAux g0 s m := by
  induction m with
  | zero => simp [natRec0, p2GatesAux]
  | succ m ih =>
    change (if m + 1 = 0 then g0 else 2 * natRec0 _ (m + 1) + s) = _
    rw [if_neg (Nat.succ_ne_zero m), ih, p2GatesAux]

private lemma p2GatesRec_bound (g0 s M i : ℕ) (hi : i ≤ M + 1) :
    natRec0 (fun t acc => if t = 0 then g0 else 2 * acc + s) i ≤ 2 ^ M * (g0 + s) := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i' =>
    rw [p2GatesRec_eq]
    have h1 : i' ≤ M := by omega
    have hle := p2GatesAux_mono g0 s h1
    have h2 := p2GatesAux_add_le g0 s M
    omega

private lemma p2GatesAux_comp {k : ℕ}
    (g0 s M : ℕ → (Fin k → ℕ) → ℕ)
    (hg0 : IsLogspaceComputableFn k g0) (hs : IsLogspaceComputableFn k s) (hM : IsLogspaceComputableFn k M)
    (hM_pow : ∀ K, ∃ Kp, ∀ n (a : Fin k → ℕ), (∀ j, a j < (n + 2) ^ K) → 2 ^ M n a < (n + 2) ^ Kp) :
    IsLogspaceComputableFn k fun n p => p2GatesAux (g0 n p) (s n p) (M n p) := by
  let cl := isLogspaceComputableFn_closure
  let step : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n a =>
    let p : Fin k → ℕ := fun i => a i.castSucc.castSucc
    let t := a (Fin.last k).castSucc
    let acc := a (Fin.last (k + 1))
    if t = 0 then g0 n p else 2 * acc + s n p
  have hstep : IsLogspaceComputableFn (k + 2) step := by
    let pFn : ℕ → (Fin (k + 2) → ℕ) → (Fin k → ℕ) := fun _ a i => a i.castSucc.castSucc
    let htFn : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun _ a => a (Fin.last k).castSucc
    let haccFn : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun _ a => a (Fin.last (k + 1))
    have hg0' : IsLogspaceComputableFn (k + 2) fun n a => g0 n (pFn n a) :=
      isLogspaceComputableFn_weakenLast (isLogspaceComputableFn_weakenLast hg0)
    have hs' : IsLogspaceComputableFn (k + 2) fun n a => s n (pFn n a) :=
      isLogspaceComputableFn_weakenLast (isLogspaceComputableFn_weakenLast hs)
    have ht : IsLogspaceComputableFn (k + 2) htFn := cl.2.1 (k + 2) (Fin.last k).castSucc
    have hacc : IsLogspaceComputableFn (k + 2) haccFn := cl.2.1 (k + 2) (Fin.last (k + 1))
    exact ifEq_u htFn (fun _ _ => 0) (fun n a => g0 n (pFn n a))
      (fun n a => 2 * haccFn n a + s n (pFn n a)) ht (cl.1 (k + 2) 0) hg0'
      (cl.2.2.2.1 (k + 2) _ _ (cl.2.2.2.2.2.1 (k + 2) _ _ (cl.1 (k + 2) 2) hacc) hs')
  have hstep_snoc : ∀ n a t acc, step n (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) a t) acc) =
      if t = 0 then g0 n a else 2 * acc + s n a := by
    intro n a t acc
    let v : Fin (k + 2) → ℕ := Fin.snoc (Fin.snoc a t) acc
    change (if v (Fin.last k).castSucc = 0 then g0 n (fun i => v i.castSucc.castSucc)
      else 2 * v (Fin.last (k + 1)) + s n (fun i => v i.castSucc.castSucc)) = _
    have hp : (fun i : Fin k => v i.castSucc.castSucc) = a := by
      funext i; dsimp only [v]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    have ht : v (Fin.last k).castSucc = t := by
      dsimp only [v]; rw [Fin.snoc_castSucc, Fin.snoc_last]
    have ha : v (Fin.last (k + 1)) = acc := Fin.snoc_last _ _
    rw [hp, ht, ha]
  have hrec := cl.2.2.2.2.2.2.2.2.2.2 k (fun n p => M n p + 1) step
    (cl.2.2.2.1 k _ _ hM (cl.1 k 1)) hstep (by
      intro K
      obtain ⟨Kp, hKp⟩ := hM_pow K
      obtain ⟨Kg0, hKg0⟩ := isLogspaceComputableFn_polyBound hg0 K
      obtain ⟨Ks, hKs⟩ := isLogspaceComputableFn_polyBound hs K
      refine ⟨Kp + max Kg0 Ks + 1, fun n a ha i hi => ?_⟩
      rw [nat_rec_congr_eq (hstep_snoc n a)]
      have hbd := p2GatesRec_bound (g0 n a) (s n a) (M n a) i hi
      have hM_lt := hKp n a ha
      have hg0_lt := hKg0 n a ha
      have hs_lt := hKs n a ha
      have hsum : g0 n a + s n a < 2 * (n + 2) ^ max Kg0 Ks := by
        have h1 : (n + 2) ^ Kg0 ≤ (n + 2) ^ max Kg0 Ks := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
        have h2 : (n + 2) ^ Ks ≤ (n + 2) ^ max Kg0 Ks := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
        omega
      have hprod : 2 ^ M n a * (g0 n a + s n a) < (n + 2) ^ Kp * (2 * (n + 2) ^ max Kg0 Ks) := by
        have hpos : 0 < g0 n a + s n a ∨ g0 n a + s n a = 0 := Nat.eq_zero_or_pos _ |>.symm
        rcases hpos with hpos | h0
        · calc 2 ^ M n a * (g0 n a + s n a) < (n + 2) ^ Kp * (g0 n a + s n a) := Nat.mul_lt_mul_of_pos_right hM_lt hpos
            _ ≤ (n + 2) ^ Kp * (2 * (n + 2) ^ max Kg0 Ks) := Nat.mul_le_mul_left _ (Nat.le_of_lt hsum)
        · rw [h0, mul_zero]; positivity
      have h2le : 2 ≤ n + 2 := by omega
      have hpow_eq : (n + 2) ^ Kp * (2 * (n + 2) ^ max Kg0 Ks) ≤ (n + 2) ^ (Kp + max Kg0 Ks + 1) := by
        rw [pow_add, pow_add, pow_one]
        nlinarith [Nat.mul_le_mul_right ((n + 2) ^ max Kg0 Ks) (Nat.mul_le_mul_left ((n + 2) ^ Kp) h2le)]
      omega)
  refine isLogspaceComputableFn_congr (fun n p => ?_) hrec
  exact ((nat_rec_congr_eq (hstep_snoc n p) (M n p + 1)).trans (p2GatesRec_eq (g0 n p) (s n p) (M n p))).symm

private lemma pow2ChainCircuit_outputGate_eq (init sq : BoolCircuit) (w : ℕ)
    (hinit : init.numOutputs = w) (hsqIn : sq.numInputs = 2 * w)
    (hsqOut : sq.numOutputs = w) :
    ∀ (m : ℕ) (o : Fin ((m + 1) * w)),
      ((pow2ChainCircuit init sq w hinit hsqIn hsqOut m).outputGate
        ⟨o.1, by rw [pow2ChainCircuit_numOutputs]; exact o.isLt⟩).1 =
        if h : o.1 < w then (init.outputGate ⟨o.1, by rw [hinit]; exact h⟩).1
        else
          have hw0 : 0 < w := by
            by_contra hw; simp only [Nat.not_lt, Nat.le_zero] at hw; subst hw; exact absurd o.isLt (by omega)
          2 * p2GatesAux init.numGates sq.numGates (o.1 / w - 1) +
            (sq.outputGate ⟨o.1 % w, by rw [hsqOut]; exact Nat.mod_lt _ hw0⟩).1 := by
  intro m
  induction m with
  | zero =>
    intro o
    have ho : o.1 < w := by simpa using o.isLt
    rw [dif_pos ho]
    rfl
  | succ m ih =>
    intro o
    let prev := pow2ChainCircuit init sq w hinit hsqIn hsqOut m
    let wire : Fin sq.numInputs → Fin prev.numInputs ⊕ Fin prev.numOutputs := fun i =>
      let loc := if i.1 < w then i.1 else i.1 - w
      Sum.inr ⟨m * w + loc, by
        have hi : i.1 < 2 * w := Nat.lt_of_lt_of_eq i.2 hsqIn
        have hloc : loc < w := by dsimp [loc]; split_ifs <;> omega
        rw [pow2ChainCircuit_numOutputs]; nlinarith⟩
    let nextSq := composeCircuit prev sq wire
    have hstep : pow2ChainCircuit init sq w hinit hsqIn hsqOut (m + 1) =
        shareParCircuit prev nextSq (composeCircuit_numInputs _ _ _).symm := rfl
    have hprev_out : prev.numOutputs = (m + 1) * w := pow2ChainCircuit_numOutputs _ _ _ _ _ _ m
    have hnext_out : nextSq.numOutputs = w := by dsimp only [nextSq]; rw [composeCircuit_numOutputs, hsqOut]
    have ho_lt_next : o.1 < (m + 1) * w + w :=
      Nat.lt_of_lt_of_eq o.isLt (Nat.succ_mul (m + 1) w)
    have hout_share :
        ((shareParCircuit prev nextSq (composeCircuit_numInputs _ _ _).symm).outputGate
          ⟨o.1, by change o.1 < prev.numOutputs + nextSq.numOutputs; omega⟩).1 =
        if hlt : o.1 < prev.numOutputs then (prev.outputGate ⟨o.1, hlt⟩).1
        else prev.numGates + (nextSq.outputGate ⟨o.1 - prev.numOutputs, by omega⟩).1 := by
      dsimp only [shareParCircuit, parCircuit]
      split_ifs <;> rfl
    have hfin_out : ∀ (C₁ C₂ : BoolCircuit) (h : C₁ = C₂) (x : Fin C₁.numOutputs),
        (C₁.outputGate x).1 = (C₂.outputGate ⟨x.1, Nat.lt_of_lt_of_eq x.isLt (congrArg BoolCircuit.numOutputs h)⟩).1 := by
      intro C₁ C₂ h x; subst h; rfl
    rw [hfin_out _ _ hstep, hout_share]
    by_cases hlt : o.1 < prev.numOutputs
    · rw [dif_pos hlt]
      exact ih ⟨o.1, hprev_out ▸ hlt⟩
    · rw [dif_neg hlt]
      have ho_ge : (m + 1) * w ≤ o.1 := by rw [← hprev_out]; exact Nat.le_of_not_lt hlt
      have hw0 : 0 < w := by
        by_contra hw; simp only [Nat.not_lt, Nat.le_zero] at hw; subst hw; exact absurd o.isLt (by omega)
      have ho_not_w : ¬ o.1 < w := by
        have : w ≤ (m + 1) * w := Nat.le_mul_of_pos_left w (Nat.succ_pos m)
        omega
      rw [dif_neg ho_not_w]
      have hdiv_eq : o.1 / w = m + 1 := by
        have heq : o.1 = w * (m + 1) + (o.1 - (m + 1) * w) := by rw [mul_comm w (m + 1)]; omega
        have hrem : o.1 - (m + 1) * w < w := by omega
        rw [heq, Nat.mul_add_div hw0, Nat.div_eq_of_lt hrem, add_zero]
      have hmod_eq : o.1 % w = o.1 - (m + 1) * w := by
        have heq : o.1 = w * (m + 1) + (o.1 - (m + 1) * w) := by rw [mul_comm w (m + 1)]; omega
        have hrem : o.1 - (m + 1) * w < w := by omega
        conv_lhs => rw [heq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
      have hnext : (nextSq.outputGate ⟨o.1 - prev.numOutputs, by omega⟩).1 =
          prev.numGates + (sq.outputGate ⟨o.1 % w, by rw [hsqOut]; exact Nat.mod_lt _ hw0⟩).1 := by
        change prev.numGates + (sq.outputGate ⟨o.1 - prev.numOutputs, _⟩).1 =
          prev.numGates + (sq.outputGate ⟨o.1 % w, _⟩).1
        exact congrArg (prev.numGates + ·) (congrArg Fin.val (congrArg sq.outputGate
          (Fin.ext (show o.1 - prev.numOutputs = o.1 % w by rw [hprev_out, hmod_eq]))))
      rw [hnext, p2GatesAux_numGates]
      have hsub1 : o.1 / w - 1 = m := by omega
      dsimp only
      rw [hsub1]
      omega

private def pack5 (R a b c d e : ℕ) : ℕ :=
  (((a * R + b) * R + c) * R + d) * R + e

private lemma pack5_lt {R a b c d e : ℕ}
    (ha : a < R) (hb : b < R) (hc : c < R) (hd : d < R) (he : e < R) :
    pack5 R a b c d e < R ^ 5 := by
  change (((a * R + b) * R + c) * R + d) * R + e < R ^ 5
  have h1 : a * R + b < R ^ 2 := by nlinarith
  have h2 : (a * R + b) * R + c < R ^ 3 := by nlinarith
  have h3 : ((a * R + b) * R + c) * R + d < R ^ 4 := by nlinarith
  nlinarith

private lemma div_mod_radix (R x y : ℕ) (hy : y < R) :
    (x * R + y) / R = x ∧ (x * R + y) % R = y := by
  have hR : 0 < R := Nat.zero_lt_of_lt hy
  exact ⟨by rw [Nat.mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt hy, add_zero],
         by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]⟩

private lemma unpack5 {R a b c d e : ℕ}
    (_ha : a < R) (hb : b < R) (hc : c < R) (hd : d < R) (he : e < R) :
    let S := pack5 R a b c d e
    S % R = e ∧
    (S / R) % R = d ∧
    (S / R / R) % R = c ∧
    (S / R / R / R) % R = b ∧
    S / R / R / R / R = a := by
  dsimp only [pack5]
  have ⟨h1, hm1⟩ := div_mod_radix R (((a * R + b) * R + c) * R + d) e he
  have ⟨h2, hm2⟩ := div_mod_radix R ((a * R + b) * R + c) d hd
  have ⟨h3, hm3⟩ := div_mod_radix R (a * R + b) c hc
  have ⟨h4, hm4⟩ := div_mod_radix R a b hb
  refine ⟨hm1, ?_, ?_, ?_, ?_⟩
  · rw [h1, hm2]
  · rw [h1, h2, hm3]
  · rw [h1, h2, h3, hm4]
  · rw [h1, h2, h3, h4]

private def p2Eval (s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ × ℕ × ℕ × ℕ)
  | 0, gCur, cur, outerShift, stagePlus1, gStage => (gCur, cur, outerShift, stagePlus1, gStage)
  | m + 1, gCur, cur, outerShift, stagePlus1, gStage =>
      let gNext := (gCur - s) / 2
      if stagePlus1 ≠ 0 then p2Eval s m gNext cur outerShift stagePlus1 gStage
      else if cur < gNext then p2Eval s m gNext cur outerShift 0 0
      else if cur < 2 * gNext then p2Eval s m gNext (cur - gNext) (outerShift + gNext) 0 0
      else p2Eval s m gNext (cur - 2 * gNext) outerShift (m + 1) gNext

private lemma p2Eval_succ_eq (s m gCur cur outerShift stagePlus1 gStage : ℕ) :
    p2Eval s (m + 1) gCur cur outerShift stagePlus1 gStage =
      let gNext := (gCur - s) / 2
      if stagePlus1 ≠ 0 then p2Eval s m gNext cur outerShift stagePlus1 gStage
      else if cur < gNext then p2Eval s m gNext cur outerShift 0 0
      else if cur < 2 * gNext then p2Eval s m gNext (cur - gNext) (outerShift + gNext) 0 0
      else p2Eval s m gNext (cur - 2 * gNext) outerShift (m + 1) gNext := rfl

private lemma p2Eval_stage_nz (s m gCur cur outerShift stagePlus1 gStage : ℕ) (h : stagePlus1 ≠ 0) :
    let r := p2Eval s m gCur cur outerShift stagePlus1 gStage
    r.2.1 = cur ∧ r.2.2.1 = outerShift ∧ r.2.2.2.1 = stagePlus1 ∧ r.2.2.2.2 = gStage := by
  induction m generalizing gCur with
  | zero => simp [p2Eval]
  | succ m ih =>
    dsimp only [p2Eval]
    rw [if_pos h]
    exact ih _

private lemma p2Eval_shift (s m gCur cur outerShift stagePlus1 gStage Δ : ℕ) :
    let r1 := p2Eval s m gCur cur outerShift stagePlus1 gStage
    let r2 := p2Eval s m gCur cur (outerShift + Δ) stagePlus1 gStage
    r2.1 = r1.1 ∧ r2.2.1 = r1.2.1 ∧ r2.2.2.1 = r1.2.2.1 + Δ ∧ r2.2.2.2.1 = r1.2.2.2.1 ∧ r2.2.2.2.2 = r1.2.2.2.2 := by
  induction m generalizing gCur cur outerShift stagePlus1 gStage with
  | zero => simp [p2Eval]
  | succ m ih =>
    dsimp only [p2Eval]
    split_ifs
    · exact ih _ _ _ _ _
    · exact ih _ _ _ _ _
    · have := ih ((gCur - s) / 2) (cur - (gCur - s) / 2) (outerShift + (gCur - s) / 2) 0 0
      rwa [show outerShift + Δ + (gCur - s) / 2 = outerShift + (gCur - s) / 2 + Δ by omega]
    · exact ih _ _ _ _ _

private lemma composeCircuit_numGates_u (A B : BoolCircuit) (f) :
    (composeCircuit A B f).numGates = A.numGates + B.numGates := rfl

private def p2DecodedOk (init sq : BoolCircuit) (w : ℕ)
    (hinit : init.numOutputs = w) (_hsqIn : sq.numInputs = 2 * w)
    (hsqOut : sq.numOutputs = w)
    (L : ℕ) (C : BoolCircuit) (g : Fin C.numGates)
    (cur outerShift stagePlus1 gStage : ℕ) : Prop :=
  if stagePlus1 = 0 then
    ∃ (hcur : cur < init.numGates),
      (C.gate g).tag = (init.gate ⟨cur, hcur⟩).tag ∧
      (C.gate g).arg1 = (if (init.gate ⟨cur, hcur⟩).tag ≤ 1 then (init.gate ⟨cur, hcur⟩).arg1
        else outerShift + (init.gate ⟨cur, hcur⟩).arg1) ∧
      (C.gate g).arg2 = (if (init.gate ⟨cur, hcur⟩).tag ≤ 2 then (init.gate ⟨cur, hcur⟩).arg2
        else outerShift + (init.gate ⟨cur, hcur⟩).arg2) ∧
      C.depth g = init.depth ⟨cur, hcur⟩
  else
    ∃ (hm : stagePlus1 - 1 < L) (hcur : cur < sq.numGates),
      let m := stagePlus1 - 1
      let Cm := pow2ChainCircuit init sq w hinit _hsqIn hsqOut m
      gStage = Cm.numGates ∧
      C.depth g = init.circuitDepth + m * (if sq.numGates = 0 then 0 else 1 + sq.circuitDepth) + 1 + sq.depth ⟨cur, hcur⟩ ∧
      if (sq.gate ⟨cur, hcur⟩).tag = 1 then
        ∃ (_ : (sq.gate ⟨cur, hcur⟩).arg1 < 2 * w),
          let loc := if (sq.gate ⟨cur, hcur⟩).arg1 < w then (sq.gate ⟨cur, hcur⟩).arg1 else (sq.gate ⟨cur, hcur⟩).arg1 - w
          (C.gate g).tag = 3 ∧
          (C.gate g).arg1 = outerShift + gStage +
            (Cm.outputGate ⟨m * w + loc, by
              have hloc : loc < w := by dsimp only [loc]; split_ifs <;> omega
              rw [pow2ChainCircuit_numOutputs]; nlinarith⟩).1 ∧
          (C.gate g).arg2 = outerShift + gStage +
            (Cm.outputGate ⟨m * w + loc, by
              have hloc : loc < w := by dsimp only [loc]; split_ifs <;> omega
              rw [pow2ChainCircuit_numOutputs]; nlinarith⟩).1
      else
        (C.gate g).tag = (sq.gate ⟨cur, hcur⟩).tag ∧
        (C.gate g).arg1 = (if (sq.gate ⟨cur, hcur⟩).tag = 0 then (sq.gate ⟨cur, hcur⟩).arg1
          else outerShift + 2 * gStage + (sq.gate ⟨cur, hcur⟩).arg1) ∧
        (C.gate g).arg2 = (if (sq.gate ⟨cur, hcur⟩).tag ≤ 2 then (sq.gate ⟨cur, hcur⟩).arg2
          else outerShift + 2 * gStage + (sq.gate ⟨cur, hcur⟩).arg2)

private lemma p2DecodedOk_shift (init sq : BoolCircuit) (w : ℕ)
    (hinit : init.numOutputs = w) (hsqIn : sq.numInputs = 2 * w)
    (hsqOut : sq.numOutputs = w)
    (L : ℕ) (C₁ C₂ : BoolCircuit) (g₁ : Fin C₁.numGates) (g₂ : Fin C₂.numGates)
    (htag : (C₂.gate g₂).tag = (C₁.gate g₁).tag)
    (ha1 : (C₂.gate g₂).arg1 =
      if (C₁.gate g₁).tag ≤ 1 then (C₁.gate g₁).arg1 else C₁.numGates + (C₁.gate g₁).arg1)
    (ha2 : (C₂.gate g₂).arg2 =
      if (C₁.gate g₁).tag ≤ 2 then (C₁.gate g₁).arg2 else C₁.numGates + (C₁.gate g₁).arg2)
    (hd : C₂.depth g₂ = C₁.depth g₁)
    (cur outerShift stagePlus1 gStage : ℕ)
    (h : p2DecodedOk init sq w hinit hsqIn hsqOut L C₁ g₁ cur outerShift stagePlus1 gStage) :
    p2DecodedOk init sq w hinit hsqIn hsqOut L C₂ g₂ cur (outerShift + C₁.numGates) stagePlus1 gStage := by
  dsimp only [p2DecodedOk] at h ⊢
  by_cases hst : stagePlus1 = 0
  · rw [if_pos hst] at h ⊢
    obtain ⟨hcur, ht, h1, h2, hdp⟩ := h
    refine ⟨hcur, htag.trans ht, ?_, ?_, hd.trans hdp⟩
    · rw [ha1, ht]; by_cases hle1 : (init.gate ⟨cur, hcur⟩).tag ≤ 1
      · simp [hle1, h1]
      · simp [hle1, h1]; omega
    · rw [ha2, ht]; by_cases hle2 : (init.gate ⟨cur, hcur⟩).tag ≤ 2
      · simp [hle2, h2]
      · simp [hle2, h2]; omega
  · rw [if_neg hst] at h ⊢
    obtain ⟨hm, hcur, hgs, hdp, hsq⟩ := h
    refine ⟨hm, hcur, hgs, hd.trans hdp, ?_⟩
    by_cases htag1 : (sq.gate ⟨cur, hcur⟩).tag = 1
    · rw [if_pos htag1] at hsq ⊢
      obtain ⟨hi, hgt, h1, h2⟩ := hsq
      refine ⟨hi, htag.trans hgt, ?_, ?_⟩
      · rw [ha1, hgt]; simp [h1]; omega
      · rw [ha2, hgt]; simp [h2]; omega
    · rw [if_neg htag1] at hsq ⊢
      obtain ⟨hgt, h1, h2⟩ := hsq
      refine ⟨htag.trans hgt, ?_, ?_⟩
      · rw [ha1, hgt]
        by_cases h0 : (sq.gate ⟨cur, hcur⟩).tag = 0
        · simp [h0, h1]
        · have hgt1 : 1 < (sq.gate ⟨cur, hcur⟩).tag := by
            cases hq : sq.gate ⟨cur, hcur⟩ <;> simp_all [GateOp.tag]
          simp [h0, h1, show ¬ (sq.gate ⟨cur, hcur⟩).tag ≤ 1 by omega]; omega
      · rw [ha2, hgt]
        by_cases hle2 : (sq.gate ⟨cur, hcur⟩).tag ≤ 2
        · simp [hle2, h2]
        · simp [hle2, h2]; omega

private lemma p2DecodedOk_mono (init sq : BoolCircuit) (w : ℕ)
    (hinit : init.numOutputs = w) (hsqIn : sq.numInputs = 2 * w)
    (hsqOut : sq.numOutputs = w)
    {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) {C₁ C₂ : BoolCircuit} (g₁ : Fin C₁.numGates) (g₂ : Fin C₂.numGates)
    (htag : (C₂.gate g₂).tag = (C₁.gate g₁).tag)
    (ha1 : (C₂.gate g₂).arg1 = (C₁.gate g₁).arg1)
    (ha2 : (C₂.gate g₂).arg2 = (C₁.gate g₁).arg2)
    (hd : C₂.depth g₂ = C₁.depth g₁)
    {cur outerShift stagePlus1 gStage : ℕ}
    (h : p2DecodedOk init sq w hinit hsqIn hsqOut L₁ C₁ g₁ cur outerShift stagePlus1 gStage) :
    p2DecodedOk init sq w hinit hsqIn hsqOut L₂ C₂ g₂ cur outerShift stagePlus1 gStage := by
  dsimp only [p2DecodedOk] at h ⊢
  by_cases hst : stagePlus1 = 0
  · rw [if_pos hst] at h ⊢
    obtain ⟨hcur, hgt, h1, h2, hdp⟩ := h
    exact ⟨hcur, htag.trans hgt, ha1.trans h1, ha2.trans h2, hd.trans hdp⟩
  · rw [if_neg hst] at h ⊢
    obtain ⟨hm, hcur, hgs, hdp, hsq⟩ := h
    refine ⟨lt_of_lt_of_le hm hL, hcur, hgs, hd.trans hdp, ?_⟩
    by_cases htag1 : (sq.gate ⟨cur, hcur⟩).tag = 1
    · rw [if_pos htag1] at hsq ⊢
      obtain ⟨hi, htg, h1, h2⟩ := hsq
      exact ⟨hi, htag.trans htg, ha1.trans h1, ha2.trans h2⟩
    · rw [if_neg htag1] at hsq ⊢
      obtain ⟨htg, h1, h2⟩ := hsq
      exact ⟨htag.trans htg, ha1.trans h1, ha2.trans h2⟩

private lemma nextSq_gate_case (init sq : BoolCircuit) (w : ℕ)
    (hinit : init.numOutputs = w) (hsqIn : sq.numInputs = 2 * w)
    (hsqOut : sq.numOutputs = w) (L' : ℕ)
    (C' : BoolCircuit) (hC' : C' = pow2ChainCircuit init sq w hinit hsqIn hsqOut L')
    (wire : Fin sq.numInputs → Fin C'.numInputs ⊕ Fin C'.numOutputs)
    (hwire : wire = fun i =>
      let loc := if i.1 < w then i.1 else i.1 - w
      Sum.inr ⟨L' * w + loc, by
        have hi : i.1 < 2 * w := Nat.lt_of_lt_of_eq i.2 hsqIn
        have hloc : loc < w := by dsimp [loc]; split_ifs <;> omega
        rw [hC', pow2ChainCircuit_numOutputs]; nlinarith⟩)
    (nextSq : BoolCircuit) (hnextSq : nextSq = composeCircuit C' sq wire)
    (Cout : BoolCircuit) (g : Fin Cout.numGates) (locB : Fin nextSq.numGates)
    (cur : ℕ) (hcur : cur < sq.numGates) (hcur_eq : locB.1 - C'.numGates = cur)
    (hlocB : locB.1 ≥ C'.numGates)
    (hsp_tag : (Cout.gate g).tag = (nextSq.gate locB).tag)
    (hsp_a1 : (Cout.gate g).arg1 =
      if (nextSq.gate locB).tag ≤ 1 then (nextSq.gate locB).arg1 else C'.numGates + (nextSq.gate locB).arg1)
    (hsp_a2 : (Cout.gate g).arg2 =
      if (nextSq.gate locB).tag ≤ 2 then (nextSq.gate locB).arg2 else C'.numGates + (nextSq.gate locB).arg2)
    (q : GateOp sq.numInputs sq.numGates)
    (hq : sq.gate ⟨cur, hcur⟩ = q) :
    if (sq.gate ⟨cur, hcur⟩).tag = 1 then
      ∃ (_ : (sq.gate ⟨cur, hcur⟩).arg1 < 2 * w),
        let loc := if (sq.gate ⟨cur, hcur⟩).arg1 < w
          then (sq.gate ⟨cur, hcur⟩).arg1
          else (sq.gate ⟨cur, hcur⟩).arg1 - w
        (Cout.gate g).tag = 3 ∧
        (Cout.gate g).arg1 = 0 + C'.numGates +
          ((pow2ChainCircuit init sq w hinit hsqIn hsqOut (L' + 1 - 1)).outputGate ⟨(L' + 1 - 1) * w + loc, by
            have hloc : loc < w := by dsimp only [loc]; split_ifs <;> omega
            rw [pow2ChainCircuit_numOutputs]; nlinarith⟩).1 ∧
        (Cout.gate g).arg2 = 0 + C'.numGates +
          ((pow2ChainCircuit init sq w hinit hsqIn hsqOut (L' + 1 - 1)).outputGate ⟨(L' + 1 - 1) * w + loc, by
            have hloc : loc < w := by dsimp only [loc]; split_ifs <;> omega
            rw [pow2ChainCircuit_numOutputs]; nlinarith⟩).1
    else
      (Cout.gate g).tag = (sq.gate ⟨cur, hcur⟩).tag ∧
      (Cout.gate g).arg1 = (if (sq.gate ⟨cur, hcur⟩).tag = 0
        then (sq.gate ⟨cur, hcur⟩).arg1
        else 0 + 2 * C'.numGates + (sq.gate ⟨cur, hcur⟩).arg1) ∧
      (Cout.gate g).arg2 = (if (sq.gate ⟨cur, hcur⟩).tag ≤ 2
        then (sq.gate ⟨cur, hcur⟩).arg2
        else 0 + 2 * C'.numGates + (sq.gate ⟨cur, hcur⟩).arg2) := by
  subst hnextSq
  have hnot_lt : ¬ locB.1 < C'.numGates := by omega
  have hcur_loc : locB.1 - C'.numGates < sq.numGates := by omega
  have hloc_idx : (⟨locB.1 - C'.numGates, hcur_loc⟩ : Fin sq.numGates) = ⟨cur, hcur⟩ := Fin.ext hcur_eq
  cases q with
  | const b0 =>
    have hnot1 : (sq.gate ⟨cur, hcur⟩).tag ≠ 1 := by rw [hq]; simp [GateOp.tag]
    rw [if_neg hnot1]
    have hcmp : (composeCircuit C' sq wire).gate locB = GateOp.const b0 := by
      dsimp only [composeCircuit]; rw [dif_neg hnot_lt, hloc_idx, hq]
    rw [hsp_tag, hsp_a1, hsp_a2, hcmp, hq]
    simp [GateOp.tag, GateOp.arg1, GateOp.arg2]
  | input idx =>
    have htag1 : (sq.gate ⟨cur, hcur⟩).tag = 1 := by rw [hq]; rfl
    rw [if_pos htag1]
    have hi : (sq.gate ⟨cur, hcur⟩).arg1 < 2 * w := by
      rw [hq, GateOp.arg1]; exact Nat.lt_of_lt_of_eq idx.isLt hsqIn
    let loc := if (sq.gate ⟨cur, hcur⟩).arg1 < w
      then (sq.gate ⟨cur, hcur⟩).arg1
      else (sq.gate ⟨cur, hcur⟩).arg1 - w
    let out := C'.outputGate ⟨L' * w + loc, by
      have hloc : loc < w := by dsimp only [loc]; split_ifs <;> omega
      rw [hC', pow2ChainCircuit_numOutputs]; nlinarith⟩
    have hcmp : (composeCircuit C' sq wire).gate locB =
        GateOp.and ⟨out.1, by rw [composeCircuit_numGates_u]; exact Nat.lt_of_lt_of_le out.isLt (Nat.le_add_right _ _)⟩
          ⟨out.1, by rw [composeCircuit_numGates_u]; exact Nat.lt_of_lt_of_le out.isLt (Nat.le_add_right _ _)⟩ := by
      dsimp only [composeCircuit]; rw [dif_neg hnot_lt, hloc_idx, hq, hwire]
      have hfin : (C'.outputGate ⟨L' * w + if idx.1 < w then idx.1 else idx.1 - w, by
          have hi : idx.1 < 2 * w := Nat.lt_of_lt_of_eq idx.2 hsqIn
          have hloc : (if idx.1 < w then idx.1 else idx.1 - w) < w := by split_ifs <;> omega
          rw [hC', pow2ChainCircuit_numOutputs]; nlinarith⟩).1 = out.1 :=
        congrArg Fin.val (congrArg C'.outputGate (Fin.ext (by dsimp only [out, loc]; simp [hq, GateOp.arg1])))
      exact congrArg₂ GateOp.and (Fin.ext hfin) (Fin.ext hfin)
    have hout_eq : ((pow2ChainCircuit init sq w hinit hsqIn hsqOut (L' + 1 - 1)).outputGate
        ⟨(L' + 1 - 1) * w + loc, by
          have hloc : loc < w := by dsimp only [loc]; split_ifs <;> omega
          rw [pow2ChainCircuit_numOutputs]; nlinarith⟩).1 = out.1 := by
      subst hC'; rfl
    refine ⟨hi, ?_, ?_, ?_⟩
    · rw [hsp_tag, hcmp]; rfl
    · rw [hsp_a1, hcmp, hout_eq]; simp [GateOp.tag, GateOp.arg1, out, loc]
    · rw [hsp_a2, hcmp, hout_eq]; simp [GateOp.tag, GateOp.arg2, out, loc]
  | not c =>
    have hnot1 : (sq.gate ⟨cur, hcur⟩).tag ≠ 1 := by rw [hq]; simp [GateOp.tag]
    rw [if_neg hnot1]
    have hcmp : (composeCircuit C' sq wire).gate locB =
        GateOp.not ⟨C'.numGates + c.1, by rw [composeCircuit_numGates_u]; omega⟩ := by
      dsimp only [composeCircuit]; rw [dif_neg hnot_lt, hloc_idx, hq]
    rw [hsp_tag, hsp_a1, hsp_a2, hcmp, hq]
    simp [GateOp.tag, GateOp.arg1, GateOp.arg2]; omega
  | and c1 c2 =>
    have hnot1 : (sq.gate ⟨cur, hcur⟩).tag ≠ 1 := by rw [hq]; simp [GateOp.tag]
    rw [if_neg hnot1]
    have hcmp : (composeCircuit C' sq wire).gate locB =
        GateOp.and ⟨C'.numGates + c1.1, by rw [composeCircuit_numGates_u]; omega⟩
          ⟨C'.numGates + c2.1, by rw [composeCircuit_numGates_u]; omega⟩ := by
      dsimp only [composeCircuit]; rw [dif_neg hnot_lt, hloc_idx, hq]
    rw [hsp_tag, hsp_a1, hsp_a2, hcmp, hq]
    simp [GateOp.tag, GateOp.arg1, GateOp.arg2]; constructor <;> omega
  | or c1 c2 =>
    have hnot1 : (sq.gate ⟨cur, hcur⟩).tag ≠ 1 := by rw [hq]; simp [GateOp.tag]
    rw [if_neg hnot1]
    have hcmp : (composeCircuit C' sq wire).gate locB =
        GateOp.or ⟨C'.numGates + c1.1, by rw [composeCircuit_numGates_u]; omega⟩
          ⟨C'.numGates + c2.1, by rw [composeCircuit_numGates_u]; omega⟩ := by
      dsimp only [composeCircuit]; rw [dif_neg hnot_lt, hloc_idx, hq]
    rw [hsp_tag, hsp_a1, hsp_a2, hcmp, hq]
    simp [GateOp.tag, GateOp.arg1, GateOp.arg2]; constructor <;> omega

private lemma fin_sup_add (a b : ℕ) (f : Fin a → ℕ) (gf : Fin b → ℕ) :
    Finset.univ.sup (fun i : Fin (a + b) => if h : i.1 < a then f ⟨i.1, h⟩ else gf ⟨i.1 - a, by omega⟩) =
    max (Finset.univ.sup f) (Finset.univ.sup gf) := by
  let F : Fin (a + b) → ℕ := fun i => if h : i.1 < a then f ⟨i.1, h⟩ else gf ⟨i.1 - a, by omega⟩
  change Finset.univ.sup F = _
  refine le_antisymm (Finset.sup_le fun i _ => by
    dsimp only [F]; split_ifs with hi
    · exact le_max_of_le_left (Finset.le_sup (f := f) (Finset.mem_univ (⟨i.1, hi⟩ : Fin a)))
    · exact le_max_of_le_right (Finset.le_sup (f := gf) (Finset.mem_univ (⟨i.1 - a, by omega⟩ : Fin b))))
    (max_le (Finset.sup_le fun i _ => by
      let j1 : Fin (a + b) := ⟨i.1, by omega⟩
      have hj : F j1 = f i := dif_pos i.isLt
      exact hj ▸ Finset.le_sup (f := F) (Finset.mem_univ j1))
      (Finset.sup_le fun i _ => by
      let j2 : Fin (a + b) := ⟨a + i.1, by omega⟩
      have hj : F j2 = gf i := by
        dsimp only [F]; rw [dif_neg (by dsimp [j2]; omega)]
        congr 1; exact Fin.ext (Nat.add_sub_cancel_left a i.1)
      exact hj ▸ Finset.le_sup (f := F) (Finset.mem_univ j2)))

private lemma pow2ChainCircuit_circuitDepth (init sq : BoolCircuit) (w : ℕ)
    (hinit : init.numOutputs = w) (hsqIn : sq.numInputs = 2 * w)
    (hsqOut : sq.numOutputs = w) (L : ℕ) :
    (pow2ChainCircuit init sq w hinit hsqIn hsqOut L).circuitDepth =
      init.circuitDepth + L * (if sq.numGates = 0 then 0 else 1 + sq.circuitDepth) := by
  induction L with
  | zero => change init.circuitDepth = _; simp
  | succ m ihm =>
    let prev := pow2ChainCircuit init sq w hinit hsqIn hsqOut m
    let wire : Fin sq.numInputs → Fin prev.numInputs ⊕ Fin prev.numOutputs := fun i =>
      let loc := if i.1 < w then i.1 else i.1 - w
      Sum.inr ⟨m * w + loc, by
        have hi : i.1 < 2 * w := Nat.lt_of_lt_of_eq i.2 hsqIn
        have hloc : loc < w := by dsimp [loc]; split_ifs <;> omega
        rw [pow2ChainCircuit_numOutputs]; nlinarith⟩
    have heq : (pow2ChainCircuit init sq w hinit hsqIn hsqOut (m + 1)).circuitDepth =
        max prev.circuitDepth (composeCircuit prev sq wire).circuitDepth := by
      change (shareParCircuit prev (composeCircuit prev sq wire) (composeCircuit_numInputs _ _ _).symm).circuitDepth = _
      dsimp only [BoolCircuit.circuitDepth, shareParCircuit, parCircuit]
      exact fin_sup_add _ _ _ _
    rw [heq, composeCircuit_circuitDepth_eq, ihm]
    by_cases hs : sq.numGates = 0
    · simp [hs]
    · simp [hs]; rw [Nat.succ_mul]; omega

private lemma p2Trace_step_spec (init sq : BoolCircuit) (w : ℕ)
    (hinit : init.numOutputs = w) (hsqIn : sq.numInputs = 2 * w)
    (hsqOut : sq.numOutputs = w) :
    ∀ (L : ℕ) (g : Fin (pow2ChainCircuit init sq w hinit hsqIn hsqOut L).numGates),
      let r := p2Eval sq.numGates L (p2GatesAux init.numGates sq.numGates L) g.1 0 0 0
      p2DecodedOk init sq w hinit hsqIn hsqOut L (pow2ChainCircuit init sq w hinit hsqIn hsqOut L) g
        r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 := by
  intro L
  induction L with
  | zero =>
    intro g
    have hg0' : g.1 < init.numGates := g.isLt
    have hgi : (pow2ChainCircuit init sq w hinit hsqIn hsqOut 0).gate g = init.gate ⟨g.1, hg0'⟩ := rfl
    dsimp only [p2Eval, p2DecodedOk]
    rw [if_pos rfl, hgi]
    refine ⟨hg0', rfl, ?_, ?_, rfl⟩
    · by_cases h1 : (init.gate ⟨g.1, hg0'⟩).tag ≤ 1 <;> (simp [h1]; try rfl)
    · by_cases h2 : (init.gate ⟨g.1, hg0'⟩).tag ≤ 2 <;> (simp [h2]; try rfl)
  | succ L' ih =>
    intro g
    let g0 := init.numGates
    let s := sq.numGates
    let C' := pow2ChainCircuit init sq w hinit hsqIn hsqOut L'
    let wire : Fin sq.numInputs → Fin C'.numInputs ⊕ Fin C'.numOutputs := fun i =>
      let loc := if i.1 < w then i.1 else i.1 - w
      Sum.inr ⟨L' * w + loc, by
        have hi : i.1 < 2 * w := Nat.lt_of_lt_of_eq i.2 hsqIn
        have hloc : loc < w := by dsimp [loc]; split_ifs <;> omega
        rw [pow2ChainCircuit_numOutputs]; nlinarith⟩
    let nextSq := composeCircuit C' sq wire
    have hstep : pow2ChainCircuit init sq w hinit hsqIn hsqOut (L' + 1) =
        shareParCircuit C' nextSq (composeCircuit_numInputs _ _ _).symm := rfl
    have hgL' : (p2GatesAux g0 s (L' + 1) - s) / 2 = C'.numGates := by
      rw [p2GatesAux_sub_div, p2GatesAux_numGates]
    have hg_tot : g.1 < C'.numGates + (C'.numGates + s) := by
      have := g.isLt
      change g.1 < C'.numGates + nextSq.numGates at this
      exact this
    have hshare_gate : ∀ (A B : BoolCircuit) (h12 : A.numInputs = B.numInputs)
        (q : Fin (shareParCircuit A B h12).numGates),
        (if hA : q.1 < A.numGates then
          ((shareParCircuit A B h12).gate q).tag = (A.gate ⟨q.1, hA⟩).tag ∧
          ((shareParCircuit A B h12).gate q).arg1 = (A.gate ⟨q.1, hA⟩).arg1 ∧
          ((shareParCircuit A B h12).gate q).arg2 = (A.gate ⟨q.1, hA⟩).arg2 ∧
          (shareParCircuit A B h12).depth q = A.depth ⟨q.1, hA⟩
        else
          let locB : Fin B.numGates := ⟨q.1 - A.numGates, by have := q.isLt; simp [shareParCircuit, parCircuit] at this; omega⟩
          ((shareParCircuit A B h12).gate q).tag = (B.gate locB).tag ∧
          ((shareParCircuit A B h12).gate q).arg1 = (if (B.gate locB).tag ≤ 1 then (B.gate locB).arg1 else A.numGates + (B.gate locB).arg1) ∧
          ((shareParCircuit A B h12).gate q).arg2 = (if (B.gate locB).tag ≤ 2 then (B.gate locB).arg2 else A.numGates + (B.gate locB).arg2) ∧
          (shareParCircuit A B h12).depth q = B.depth locB) := by
      intro A B h12 q
      by_cases hA : q.1 < A.numGates
      · rw [dif_pos hA]
        have hd : (shareParCircuit A B h12).depth q = A.depth ⟨q.1, hA⟩ := dif_pos hA
        refine ⟨?_, ?_, ?_, hd⟩ <;> dsimp only [shareParCircuit, parCircuit] <;> rw [dif_pos hA] <;>
          cases A.gate ⟨q.1, hA⟩ <;> simp [GateOp.tag, GateOp.arg1, GateOp.arg2]
      · rw [dif_neg hA]
        have hd : (shareParCircuit A B h12).depth q = B.depth ⟨q.1 - A.numGates, by
            have := q.isLt; simp [shareParCircuit, parCircuit] at this; omega⟩ := dif_neg hA
        dsimp only
        refine ⟨?_, ?_, ?_, hd⟩ <;> dsimp only [shareParCircuit, parCircuit] <;> rw [dif_neg hA] <;>
          cases hB : B.gate ⟨q.1 - A.numGates, _⟩ <;> simp [GateOp.tag, GateOp.arg1, GateOp.arg2]
    let gSp : Fin (shareParCircuit C' nextSq (composeCircuit_numInputs _ _ _).symm).numGates :=
      ⟨g.1, by rw [← hstep]; exact g.isLt⟩
    have hsp := hshare_gate C' nextSq (composeCircuit_numInputs _ _ _).symm gSp
    have hg_eq : (pow2ChainCircuit init sq w hinit hsqIn hsqOut (L' + 1)).gate g =
        (shareParCircuit C' nextSq (composeCircuit_numInputs _ _ _).symm).gate gSp := rfl
    have hd_eq : (pow2ChainCircuit init sq w hinit hsqIn hsqOut (L' + 1)).depth g =
        (shareParCircuit C' nextSq (composeCircuit_numInputs _ _ _).symm).depth gSp := rfl
    have hp2_step : ∀ r0, r0 = p2Eval s (L' + 1) (p2GatesAux g0 s (L' + 1)) g.1 0 0 0 →
        r0 =
          if g.1 < C'.numGates then p2Eval s L' C'.numGates g.1 0 0 0
          else if g.1 < 2 * C'.numGates then p2Eval s L' C'.numGates (g.1 - C'.numGates) (0 + C'.numGates) 0 0
          else p2Eval s L' C'.numGates (g.1 - 2 * C'.numGates) 0 (L' + 1) C'.numGates := by
      intro r0 hr0; subst hr0
      conv_lhs => unfold p2Eval
      rw [if_neg (by omega), hgL']
    have hp2_rew := hp2_step _ rfl
    by_cases h1 : g.1 < C'.numGates
    · rw [if_pos h1] at hp2_rew
      have hcoord : (p2Eval s (L' + 1) (p2GatesAux g0 s (L' + 1)) g.1 0 0 0).2 =
          (p2Eval s L' C'.numGates g.1 0 0 0).2 := congrArg Prod.snd hp2_rew
      have hc1 : (p2Eval s (L' + 1) (p2GatesAux g0 s (L' + 1)) g.1 0 0 0).2.1 =
          (p2Eval s L' C'.numGates g.1 0 0 0).2.1 := congrArg Prod.fst hcoord
      have hc2 : (p2Eval s (L' + 1) (p2GatesAux g0 s (L' + 1)) g.1 0 0 0).2.2.1 =
          (p2Eval s L' C'.numGates g.1 0 0 0).2.2.1 := congrArg (fun p => p.2.1) hcoord
      have hc3 : (p2Eval s (L' + 1) (p2GatesAux g0 s (L' + 1)) g.1 0 0 0).2.2.2.1 =
          (p2Eval s L' C'.numGates g.1 0 0 0).2.2.2.1 := congrArg (fun p => p.2.2.1) hcoord
      have hc4 : (p2Eval s (L' + 1) (p2GatesAux g0 s (L' + 1)) g.1 0 0 0).2.2.2.2 =
          (p2Eval s L' C'.numGates g.1 0 0 0).2.2.2.2 := congrArg (fun p => p.2.2.2) hcoord
      have h1' : gSp.1 < C'.numGates := h1
      rw [dif_pos h1'] at hsp
      have hfin_sp : (⟨gSp.1, h1'⟩ : Fin C'.numGates) = ⟨g.1, h1⟩ := Fin.ext rfl
      rw [hfin_sp] at hsp
      have hih := ih ⟨g.1, h1⟩
      dsimp only
      rw [hc1, hc2, hc3, hc4]
      have hC'_ng : C'.numGates = p2GatesAux g0 s L' := p2GatesAux_numGates init sq w hinit hsqIn hsqOut L'
      rw [← hC'_ng] at hih
      have hgt_eq : ((pow2ChainCircuit init sq w hinit hsqIn hsqOut (L' + 1)).gate g).tag = (C'.gate ⟨g.1, h1⟩).tag :=
        (congrArg GateOp.tag hg_eq).trans hsp.1
      have ha1_eq : ((pow2ChainCircuit init sq w hinit hsqIn hsqOut (L' + 1)).gate g).arg1 = (C'.gate ⟨g.1, h1⟩).arg1 :=
        (congrArg GateOp.arg1 hg_eq).trans hsp.2.1
      have ha2_eq : ((pow2ChainCircuit init sq w hinit hsqIn hsqOut (L' + 1)).gate g).arg2 = (C'.gate ⟨g.1, h1⟩).arg2 :=
        (congrArg GateOp.arg2 hg_eq).trans hsp.2.2.1
      have hdp_eq : (pow2ChainCircuit init sq w hinit hsqIn hsqOut (L' + 1)).depth g = C'.depth ⟨g.1, h1⟩ :=
        hd_eq.trans hsp.2.2.2
      dsimp only [s, C'] at hih ⊢
      exact p2DecodedOk_mono init sq w hinit hsqIn hsqOut (Nat.le_succ L')
        ⟨g.1, h1⟩ g hgt_eq ha1_eq ha2_eq hdp_eq hih
    · have h1' : ¬ gSp.1 < C'.numGates := h1
      rw [dif_neg h1'] at hsp
      let locB : Fin nextSq.numGates := ⟨g.1 - C'.numGates, by rw [composeCircuit_numGates_u]; omega⟩
      have hlocB_eq : (⟨gSp.1 - C'.numGates, by have := gSp.isLt; simp [shareParCircuit, parCircuit] at this; omega⟩ :
          Fin nextSq.numGates) = locB := Fin.ext rfl
      dsimp only at hsp
      rw [hlocB_eq] at hsp
      by_cases h2 : g.1 < 2 * C'.numGates
      · rw [if_neg h1, if_pos h2] at hp2_rew
        have hloc : g.1 - C'.numGates < C'.numGates := by omega
        have hcomp_gate : (nextSq.gate locB).tag = (C'.gate ⟨g.1 - C'.numGates, hloc⟩).tag ∧
            (nextSq.gate locB).arg1 = (C'.gate ⟨g.1 - C'.numGates, hloc⟩).arg1 ∧
            (nextSq.gate locB).arg2 = (C'.gate ⟨g.1 - C'.numGates, hloc⟩).arg2 ∧
            nextSq.depth locB = C'.depth ⟨g.1 - C'.numGates, hloc⟩ := by
          dsimp only [nextSq, composeCircuit, locB]
          refine ⟨?_, ?_, ?_, dif_pos hloc⟩ <;>
            (try rw [dif_pos hloc]) <;> cases C'.gate ⟨g.1 - C'.numGates, hloc⟩ <;> simp [GateOp.tag, GateOp.arg1, GateOp.arg2]
        have hsh := p2Eval_shift s L' C'.numGates (g.1 - C'.numGates) 0 0 0 C'.numGates
        have hcoord : (p2Eval s (L' + 1) (p2GatesAux g0 s (L' + 1)) g.1 0 0 0).2 =
            (p2Eval s L' C'.numGates (g.1 - C'.numGates) (0 + C'.numGates) 0 0).2 := congrArg Prod.snd hp2_rew
        dsimp only at hsh hcoord
        have hc1 : (p2Eval s (L' + 1) (p2GatesAux g0 s (L' + 1)) g.1 0 0 0).2.1 =
            (p2Eval s L' C'.numGates (g.1 - C'.numGates) 0 0 0).2.1 := (congrArg Prod.fst hcoord).trans hsh.2.1
        have hc2 : (p2Eval s (L' + 1) (p2GatesAux g0 s (L' + 1)) g.1 0 0 0).2.2.1 =
            (p2Eval s L' C'.numGates (g.1 - C'.numGates) 0 0 0).2.2.1 + C'.numGates := (congrArg (fun p => p.2.1) hcoord).trans hsh.2.2.1
        have hc3 : (p2Eval s (L' + 1) (p2GatesAux g0 s (L' + 1)) g.1 0 0 0).2.2.2.1 =
            (p2Eval s L' C'.numGates (g.1 - C'.numGates) 0 0 0).2.2.2.1 := (congrArg (fun p => p.2.2.1) hcoord).trans hsh.2.2.2.1
        have hc4 : (p2Eval s (L' + 1) (p2GatesAux g0 s (L' + 1)) g.1 0 0 0).2.2.2.2 =
            (p2Eval s L' C'.numGates (g.1 - C'.numGates) 0 0 0).2.2.2.2 := (congrArg (fun p => p.2.2.2) hcoord).trans hsh.2.2.2.2
        dsimp only
        rw [hc1, hc2, hc3, hc4]
        have hih := ih ⟨g.1 - C'.numGates, hloc⟩
        have hC'_ng : C'.numGates = p2GatesAux g0 s L' := p2GatesAux_numGates init sq w hinit hsqIn hsqOut L'
        rw [← hC'_ng] at hih
        have hlift := p2DecodedOk_shift init sq w hinit hsqIn hsqOut L' C'
          (pow2ChainCircuit init sq w hinit hsqIn hsqOut (L' + 1)) ⟨g.1 - C'.numGates, hloc⟩ g
          ((congrArg GateOp.tag hg_eq).trans (hsp.1.trans hcomp_gate.1))
          ((congrArg GateOp.arg1 hg_eq).trans (hsp.2.1.trans (by rw [hcomp_gate.1, hcomp_gate.2.1])))
          ((congrArg GateOp.arg2 hg_eq).trans (hsp.2.2.1.trans (by rw [hcomp_gate.1, hcomp_gate.2.2.1])))
          (hd_eq.trans (hsp.2.2.2.trans hcomp_gate.2.2.2))
          _ _ _ _ hih
        dsimp only [s, C'] at hlift ⊢
        exact p2DecodedOk_mono init sq w hinit hsqIn hsqOut (Nat.le_succ L') g g rfl rfl rfl rfl hlift
      · rw [if_neg h1, if_neg h2] at hp2_rew
        have hres := p2Eval_stage_nz s L' C'.numGates (g.1 - 2 * C'.numGates) 0 (L' + 1) C'.numGates (Nat.succ_ne_zero L')
        have hcoord : (p2Eval s (L' + 1) (p2GatesAux g0 s (L' + 1)) g.1 0 0 0).2 =
            (p2Eval s L' C'.numGates (g.1 - 2 * C'.numGates) 0 (L' + 1) C'.numGates).2 := congrArg Prod.snd hp2_rew
        dsimp only at hres hcoord
        have hc1 : (p2Eval s (L' + 1) (p2GatesAux g0 s (L' + 1)) g.1 0 0 0).2.1 = g.1 - 2 * C'.numGates :=
          (congrArg Prod.fst hcoord).trans hres.1
        have hc2 : (p2Eval s (L' + 1) (p2GatesAux g0 s (L' + 1)) g.1 0 0 0).2.2.1 = 0 :=
          (congrArg (fun p => p.2.1) hcoord).trans hres.2.1
        have hc3 : (p2Eval s (L' + 1) (p2GatesAux g0 s (L' + 1)) g.1 0 0 0).2.2.2.1 = L' + 1 :=
          (congrArg (fun p => p.2.2.1) hcoord).trans hres.2.2.1
        have hc4 : (p2Eval s (L' + 1) (p2GatesAux g0 s (L' + 1)) g.1 0 0 0).2.2.2.2 = C'.numGates :=
          (congrArg (fun p => p.2.2.2) hcoord).trans hres.2.2.2
        dsimp only
        rw [hc1, hc2, hc3, hc4]
        dsimp only [p2DecodedOk]
        rw [if_neg (Nat.succ_ne_zero L')]
        have hcur : g.1 - 2 * C'.numGates < s := by omega
        have hcomp_sq_depth : nextSq.depth locB =
            C'.circuitDepth + 1 + sq.depth ⟨g.1 - 2 * C'.numGates, hcur⟩ := by
          dsimp only [nextSq, composeCircuit, locB]
          rw [dif_neg (by omega)]
          congr 1; congr 1; apply Fin.ext; dsimp; omega
        have hC'_depth : C'.circuitDepth =
            init.circuitDepth + L' * (if s = 0 then 0 else 1 + sq.circuitDepth) :=
          pow2ChainCircuit_circuitDepth init sq w hinit hsqIn hsqOut L'
        refine ⟨by omega, hcur, rfl, ?_, ?_⟩
        · rw [hd_eq, hsp.2.2.2, hcomp_sq_depth, hC'_depth]; dsimp only [s]; simp
        · exact nextSq_gate_case init sq w hinit hsqIn hsqOut L' C' rfl wire rfl nextSq rfl
            (shareParCircuit C' nextSq (composeCircuit_numInputs _ _ _).symm) gSp locB
            (g.1 - 2 * C'.numGates) hcur (by dsimp only [locB]; omega) (by dsimp only [locB]; omega)
            hsp.1 hsp.2.1 hsp.2.2.1
            (sq.gate ⟨g.1 - 2 * C'.numGates, hcur⟩) rfl

private lemma substGateTag {k : ℕ} (C : ℕ → (Fin k → ℕ) → BoolCircuit)
    (hC : HasParamDirectCircuitGen k C) (idx : ℕ → (Fin (k + 1) → ℕ) → ℕ)
    (hidx : IsLogspaceComputableFn (k + 1) idx) :
    IsLogspaceComputableFn (k + 1) fun n a =>
      let p : Fin k → ℕ := fun i => a i.castSucc
      if h : idx n a < (C n p).numGates then ((C n p).gate ⟨idx n a, h⟩).tag else 0 := by
  refine isLogspaceComputableFn_congr (fun n a => ?_) (isLogspaceComputableFn_substLast hC.gateTag_comp hidx)
  dsimp only
  have hsub : (fun i : Fin k => Fin.snoc (α := fun _ => ℕ) (fun j : Fin k => a j.castSucc) (idx n a) i.castSucc) =
      fun i => a i.castSucc := by funext i; exact Fin.snoc_castSucc _ _ _
  have hlast : Fin.snoc (α := fun _ => ℕ) (fun j : Fin k => a j.castSucc) (idx n a) (Fin.last k) = idx n a :=
    Fin.snoc_last _ _
  rw [hsub, hlast]

private lemma substGateArg1 {k : ℕ} (C : ℕ → (Fin k → ℕ) → BoolCircuit)
    (hC : HasParamDirectCircuitGen k C) (idx : ℕ → (Fin (k + 1) → ℕ) → ℕ)
    (hidx : IsLogspaceComputableFn (k + 1) idx) :
    IsLogspaceComputableFn (k + 1) fun n a =>
      let p : Fin k → ℕ := fun i => a i.castSucc
      if h : idx n a < (C n p).numGates then ((C n p).gate ⟨idx n a, h⟩).arg1 else 0 := by
  refine isLogspaceComputableFn_congr (fun n a => ?_) (isLogspaceComputableFn_substLast hC.gateArg1_comp hidx)
  dsimp only
  have hsub : (fun i : Fin k => Fin.snoc (α := fun _ => ℕ) (fun j : Fin k => a j.castSucc) (idx n a) i.castSucc) =
      fun i => a i.castSucc := by funext i; exact Fin.snoc_castSucc _ _ _
  have hlast : Fin.snoc (α := fun _ => ℕ) (fun j : Fin k => a j.castSucc) (idx n a) (Fin.last k) = idx n a :=
    Fin.snoc_last _ _
  rw [hsub, hlast]

private lemma substGateArg2 {k : ℕ} (C : ℕ → (Fin k → ℕ) → BoolCircuit)
    (hC : HasParamDirectCircuitGen k C) (idx : ℕ → (Fin (k + 1) → ℕ) → ℕ)
    (hidx : IsLogspaceComputableFn (k + 1) idx) :
    IsLogspaceComputableFn (k + 1) fun n a =>
      let p : Fin k → ℕ := fun i => a i.castSucc
      if h : idx n a < (C n p).numGates then ((C n p).gate ⟨idx n a, h⟩).arg2 else 0 := by
  refine isLogspaceComputableFn_congr (fun n a => ?_) (isLogspaceComputableFn_substLast hC.gateArg2_comp hidx)
  dsimp only
  have hsub : (fun i : Fin k => Fin.snoc (α := fun _ => ℕ) (fun j : Fin k => a j.castSucc) (idx n a) i.castSucc) =
      fun i => a i.castSucc := by funext i; exact Fin.snoc_castSucc _ _ _
  have hlast : Fin.snoc (α := fun _ => ℕ) (fun j : Fin k => a j.castSucc) (idx n a) (Fin.last k) = idx n a :=
    Fin.snoc_last _ _
  rw [hsub, hlast]

private lemma substGateDepth {k : ℕ} (C : ℕ → (Fin k → ℕ) → BoolCircuit)
    (hC : HasParamDirectCircuitGen k C) (idx : ℕ → (Fin (k + 1) → ℕ) → ℕ)
    (hidx : IsLogspaceComputableFn (k + 1) idx) :
    IsLogspaceComputableFn (k + 1) fun n a =>
      let p : Fin k → ℕ := fun i => a i.castSucc
      if h : idx n a < (C n p).numGates then (C n p).depth ⟨idx n a, h⟩ else 0 := by
  refine isLogspaceComputableFn_congr (fun n a => ?_) (isLogspaceComputableFn_substLast hC.depth_comp hidx)
  dsimp only
  have hsub : (fun i : Fin k => Fin.snoc (α := fun _ => ℕ) (fun j : Fin k => a j.castSucc) (idx n a) i.castSucc) =
      fun i => a i.castSucc := by funext i; exact Fin.snoc_castSucc _ _ _
  have hlast : Fin.snoc (α := fun _ => ℕ) (fun j : Fin k => a j.castSucc) (idx n a) (Fin.last k) = idx n a :=
    Fin.snoc_last _ _
  rw [hsub, hlast]

private lemma substOutputGate {k : ℕ} (C : ℕ → (Fin k → ℕ) → BoolCircuit)
    (hC : HasParamDirectCircuitGen k C) (idx : ℕ → (Fin (k + 1) → ℕ) → ℕ)
    (hidx : IsLogspaceComputableFn (k + 1) idx) :
    IsLogspaceComputableFn (k + 1) fun n a =>
      let p : Fin k → ℕ := fun i => a i.castSucc
      if h : idx n a < (C n p).numOutputs then ((C n p).outputGate ⟨idx n a, h⟩).1 else 0 := by
  refine isLogspaceComputableFn_congr (fun n a => ?_) (isLogspaceComputableFn_substLast hC.outputGate_comp hidx)
  dsimp only
  have hsub : (fun i : Fin k => Fin.snoc (α := fun _ => ℕ) (fun j : Fin k => a j.castSucc) (idx n a) i.castSucc) =
      fun i => a i.castSucc := by funext i; exact Fin.snoc_castSucc _ _ _
  have hlast : Fin.snoc (α := fun _ => ℕ) (fun j : Fin k => a j.castSucc) (idx n a) (Fin.last k) = idx n a :=
    Fin.snoc_last _ _
  rw [hsub, hlast]

private lemma p2Eval_trace_comp {k : ℕ}
    (g0 s L g : ℕ → (Fin k → ℕ) → ℕ)
    (hg0 : IsLogspaceComputableFn k g0) (hs : IsLogspaceComputableFn k s)
    (hL : IsLogspaceComputableFn k L) (hg : IsLogspaceComputableFn k g)
    (hL_pow : ∀ K, ∃ Kp, ∀ n (a : Fin k → ℕ), (∀ j, a j < (n + 2) ^ K) → 2 ^ L n a < (n + 2) ^ Kp) :
    IsLogspaceComputableFn k (fun n p =>
      (p2Eval (s n p) (L n p) (p2GatesAux (g0 n p) (s n p) (L n p))
        (min (g n p) (p2GatesAux (g0 n p) (s n p) (L n p))) 0 0 0).2.1) ∧
    IsLogspaceComputableFn k (fun n p =>
      (p2Eval (s n p) (L n p) (p2GatesAux (g0 n p) (s n p) (L n p))
        (min (g n p) (p2GatesAux (g0 n p) (s n p) (L n p))) 0 0 0).2.2.1) ∧
    IsLogspaceComputableFn k (fun n p =>
      (p2Eval (s n p) (L n p) (p2GatesAux (g0 n p) (s n p) (L n p))
        (min (g n p) (p2GatesAux (g0 n p) (s n p) (L n p))) 0 0 0).2.2.2.1) ∧
    IsLogspaceComputableFn k (fun n p =>
      (p2Eval (s n p) (L n p) (p2GatesAux (g0 n p) (s n p) (L n p))
        (min (g n p) (p2GatesAux (g0 n p) (s n p) (L n p))) 0 0 0).2.2.2.2) := by
  let cl := isLogspaceComputableFn_closure
  let G : ℕ → (Fin k → ℕ) → ℕ := fun n p => p2GatesAux (g0 n p) (s n p) (L n p)
  let R : ℕ → (Fin k → ℕ) → ℕ := fun n p => g0 n p + s n p + G n p + L n p + 2
  let gMin : ℕ → (Fin k → ℕ) → ℕ := fun n p => min (g n p) (G n p)
  have hG : IsLogspaceComputableFn k G := p2GatesAux_comp g0 s L hg0 hs hL hL_pow
  have hR : IsLogspaceComputableFn k R :=
    cl.2.2.2.1 k _ _ (cl.2.2.2.1 k _ _ (cl.2.2.2.1 k _ _ (cl.2.2.2.1 k _ _ hg0 hs) hG) hL) (cl.1 k 2)
  have hgMin : IsLogspaceComputableFn k gMin := min_u g G hg hG
  let packFn : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n a =>
    let p : Fin k → ℕ := fun i => a i.castSucc.castSucc
    let t := a (Fin.last k).castSucc
    let acc := a (Fin.last (k + 1))
    let r := R n p
    if t = 0 then pack5 r (G n p) (gMin n p) 0 0 0
    else
      let gStage := if r = 0 then 0 else acc % r
      let q1 := if r = 0 then 0 else acc / r
      let stagePlus1 := if r = 0 then 0 else q1 % r
      let q2 := if r = 0 then 0 else q1 / r
      let outerShift := if r = 0 then 0 else q2 % r
      let q3 := if r = 0 then 0 else q2 / r
      let cur := if r = 0 then 0 else q3 % r
      let gCur := if r = 0 then 0 else q3 / r
      let gNext := (gCur - s n p) / 2
      if stagePlus1 = 0 then
        if cur < gNext then pack5 r gNext cur outerShift 0 0
        else if cur < 2 * gNext then pack5 r gNext (cur - gNext) (outerShift + gNext) 0 0
        else pack5 r gNext (cur - 2 * gNext) outerShift (L n p - (t - 1)) gNext
      else pack5 r gNext cur outerShift stagePlus1 gStage
  have hpack5_c : ∀ (r a1 a2 a3 a4 a5 : ℕ → (Fin (k + 2) → ℕ) → ℕ),
      IsLogspaceComputableFn (k + 2) r → IsLogspaceComputableFn (k + 2) a1 →
      IsLogspaceComputableFn (k + 2) a2 → IsLogspaceComputableFn (k + 2) a3 →
      IsLogspaceComputableFn (k + 2) a4 → IsLogspaceComputableFn (k + 2) a5 →
      IsLogspaceComputableFn (k + 2) fun n a => pack5 (r n a) (a1 n a) (a2 n a) (a3 n a) (a4 n a) (a5 n a) := by
    intro r a1 a2 a3 a4 a5 hr h1 h2 h3 h4 h5
    dsimp only [pack5]
    exact cl.2.2.2.1 _ _ _ (cl.2.2.2.2.2.1 _ _ _ (cl.2.2.2.1 _ _ _ (cl.2.2.2.2.2.1 _ _ _
      (cl.2.2.2.1 _ _ _ (cl.2.2.2.2.2.1 _ _ _ (cl.2.2.2.1 _ _ _ (cl.2.2.2.2.2.1 _ _ _ h1 hr) h2) hr) h3) hr) h4) hr) h5
  have hpackFn : IsLogspaceComputableFn (k + 2) packFn := by
    let pFn : ℕ → (Fin (k + 2) → ℕ) → (Fin k → ℕ) := fun _ a i => a i.castSucc.castSucc
    let tFn : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun _ a => a (Fin.last k).castSucc
    let accFn : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun _ a => a (Fin.last (k + 1))
    let rFn : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n a => R n (pFn n a)
    let sFn : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n a => s n (pFn n a)
    let LFn : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n a => L n (pFn n a)
    let GFn : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n a => G n (pFn n a)
    let gmFn : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n a => gMin n (pFn n a)
    have hr : IsLogspaceComputableFn (k + 2) rFn := isLogspaceComputableFn_weakenLast (isLogspaceComputableFn_weakenLast hR)
    have hs' : IsLogspaceComputableFn (k + 2) sFn := isLogspaceComputableFn_weakenLast (isLogspaceComputableFn_weakenLast hs)
    have hL' : IsLogspaceComputableFn (k + 2) LFn := isLogspaceComputableFn_weakenLast (isLogspaceComputableFn_weakenLast hL)
    have hG' : IsLogspaceComputableFn (k + 2) GFn := isLogspaceComputableFn_weakenLast (isLogspaceComputableFn_weakenLast hG)
    have hgm' : IsLogspaceComputableFn (k + 2) gmFn := isLogspaceComputableFn_weakenLast (isLogspaceComputableFn_weakenLast hgMin)
    have ht : IsLogspaceComputableFn (k + 2) tFn := cl.2.1 (k + 2) (Fin.last k).castSucc
    have hacc : IsLogspaceComputableFn (k + 2) accFn := cl.2.1 (k + 2) (Fin.last (k + 1))
    have hq1 : IsLogspaceComputableFn (k + 2) fun n a => if rFn n a = 0 then 0 else accFn n a / rFn n a :=
      cl.2.2.2.2.2.2.1 _ accFn rFn hacc hr
    have hgStage : IsLogspaceComputableFn (k + 2) fun n a => if rFn n a = 0 then 0 else accFn n a % rFn n a :=
      cl.2.2.2.2.2.2.2.1 _ accFn rFn hacc hr
    have hq2 : IsLogspaceComputableFn (k + 2) fun n a => if rFn n a = 0 then 0 else (if rFn n a = 0 then 0 else accFn n a / rFn n a) / rFn n a :=
      cl.2.2.2.2.2.2.1 _ _ rFn hq1 hr
    have hsp1 : IsLogspaceComputableFn (k + 2) fun n a => if rFn n a = 0 then 0 else (if rFn n a = 0 then 0 else accFn n a / rFn n a) % rFn n a :=
      cl.2.2.2.2.2.2.2.1 _ _ rFn hq1 hr
    have hq3 : IsLogspaceComputableFn (k + 2) fun n a => if rFn n a = 0 then 0 else (if rFn n a = 0 then 0 else (if rFn n a = 0 then 0 else accFn n a / rFn n a) / rFn n a) / rFn n a :=
      cl.2.2.2.2.2.2.1 _ _ rFn hq2 hr
    have hos : IsLogspaceComputableFn (k + 2) fun n a => if rFn n a = 0 then 0 else (if rFn n a = 0 then 0 else (if rFn n a = 0 then 0 else accFn n a / rFn n a) / rFn n a) % rFn n a :=
      cl.2.2.2.2.2.2.2.1 _ _ rFn hq2 hr
    have hcur : IsLogspaceComputableFn (k + 2) fun n a => if rFn n a = 0 then 0 else (if rFn n a = 0 then 0 else (if rFn n a = 0 then 0 else (if rFn n a = 0 then 0 else accFn n a / rFn n a) / rFn n a) / rFn n a) % rFn n a :=
      cl.2.2.2.2.2.2.2.1 _ _ rFn hq3 hr
    have hgCur : IsLogspaceComputableFn (k + 2) fun n a => if rFn n a = 0 then 0 else (if rFn n a = 0 then 0 else (if rFn n a = 0 then 0 else (if rFn n a = 0 then 0 else accFn n a / rFn n a) / rFn n a) / rFn n a) / rFn n a :=
      cl.2.2.2.2.2.2.1 _ _ rFn hq3 hr
    have hgNext : IsLogspaceComputableFn (k + 2) fun n a =>
        (if rFn n a = 0 then 0 else (if rFn n a = 0 then 0 else (if rFn n a = 0 then 0 else (if rFn n a = 0 then 0 else accFn n a / rFn n a) / rFn n a) / rFn n a) / rFn n a - sFn n a) / 2 := by
      refine isLogspaceComputableFn_congr (fun n a => ?_)
        (cl.2.2.2.2.2.2.1 _ (fun n a => _ - sFn n a) (fun _ _ => 2)
          (cl.2.2.2.2.1 _ _ sFn hgCur hs') (cl.1 _ 2))
      simp
    have hz : IsLogspaceComputableFn (k + 2) (fun _ _ => 0) := cl.1 _ 0
    have hinitPack := hpack5_c rFn GFn gmFn (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) hr hG' hgm' hz hz hz
    have hbr1 := hpack5_c rFn _ _ _ _ _ hr hgNext hcur hos hsp1 hgStage
    have hbr2 := hpack5_c rFn _ _ _ _ _ hr hgNext hcur hos hz hz
    have hbr3 := hpack5_c rFn _ _ _ _ _ hr hgNext (cl.2.2.2.2.1 _ _ _ hcur hgNext) (cl.2.2.2.1 _ _ _ hos hgNext) hz hz
    have hbr4 := hpack5_c rFn _ _ _ _ _ hr hgNext
      (cl.2.2.2.2.1 _ _ _ hcur (cl.2.2.2.2.2.1 _ _ _ (cl.1 _ 2) hgNext)) hos
      (cl.2.2.2.2.1 _ _ _ hL' (cl.2.2.2.2.1 _ _ _ ht (cl.1 _ 1))) hgNext
    exact ifEqC ht hz hinitPack
      (ifEqC hsp1 hz
        (ifLtC hcur hgNext hbr2
          (ifLtC hcur (cl.2.2.2.2.2.1 _ _ _ (cl.1 _ 2) hgNext) hbr3 hbr4))
        hbr1)
  have hstep_snoc : ∀ (n : ℕ) (a : Fin k → ℕ) (t acc : ℕ),
      packFn n (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) a t) acc) =
      (let r := R n a
       if t = 0 then pack5 r (G n a) (gMin n a) 0 0 0
       else
         let gStage := acc % r
         let stagePlus1 := (acc / r) % r
         let outerShift := (acc / r / r) % r
         let cur := (acc / r / r / r) % r
         let gCur := acc / r / r / r / r
         let gNext := (gCur - s n a) / 2
         if stagePlus1 = 0 then
           if cur < gNext then pack5 r gNext cur outerShift 0 0
           else if cur < 2 * gNext then pack5 r gNext (cur - gNext) (outerShift + gNext) 0 0
           else pack5 r gNext (cur - 2 * gNext) outerShift (L n a - (t - 1)) gNext
         else pack5 r gNext cur outerShift stagePlus1 gStage) := by
    intro n a t acc
    have hr0 : R n a ≠ 0 := by dsimp only [R]; omega
    dsimp only [packFn]
    have hv1 : (fun i : Fin k => Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) a t) acc i.castSucc.castSucc) = a := by
      funext i; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    have hv2 : Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) a t) acc (Fin.last k).castSucc = t := by
      rw [Fin.snoc_castSucc, Fin.snoc_last]
    have hv3 : Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) a t) acc (Fin.last (k + 1)) = acc :=
      Fin.snoc_last _ _
    rw [hv1, hv2, hv3]
    simp only [hr0, ↓reduceIte]
  have hinv : ∀ (n : ℕ) (a : Fin k → ℕ) (t : ℕ), t ≤ L n a →
      let S := natRec0 (fun i acc => packFn n (Fin.snoc (Fin.snoc a i) acc)) (t + 1)
      ∃ gCur cur outerShift stagePlus1 gStage,
        gCur = p2GatesAux (g0 n a) (s n a) (L n a - t) ∧
        cur < R n a ∧ outerShift + gCur ≤ G n a ∧ stagePlus1 ≤ L n a ∧ gStage ≤ G n a ∧
        S = pack5 (R n a) gCur cur outerShift stagePlus1 gStage ∧
        p2Eval (s n a) (L n a - t) gCur cur outerShift stagePlus1 gStage =
          p2Eval (s n a) (L n a) (G n a) (gMin n a) 0 0 0 := by
    intro n a t ht
    induction t with
    | zero =>
      intro S
      dsimp only [S, natRec0]
      rw [hstep_snoc, if_pos rfl]
      have hG_lt : G n a < R n a := by dsimp only [R]; omega
      have hgm_lt : gMin n a < R n a := lt_of_le_of_lt (Nat.min_le_right _ _) hG_lt
      exact ⟨G n a, gMin n a, 0, 0, 0, by simp [G], hgm_lt, by simp, Nat.zero_le _, Nat.zero_le _, rfl, by simp [G]⟩
    | succ t ih =>
      intro S
      have ht_le : t ≤ L n a := Nat.le_of_lt ht
      obtain ⟨gCur, cur, outerShift, stagePlus1, gStage, hgC, hcur_lt, hos_le, hsp_le, hgs_le, hS_eq, hev⟩ := ih ht_le
      have hG_lt : G n a < R n a := by dsimp only [R]; omega
      have hgCur_le : gCur ≤ G n a := hgC ▸ p2GatesAux_mono (g0 n a) (s n a) (Nat.sub_le _ _)
      have hgCur_lt : gCur < R n a := lt_of_le_of_lt hgCur_le hG_lt
      have hos_lt : outerShift < R n a := lt_of_le_of_lt (by omega) hG_lt
      have hsp_lt : stagePlus1 < R n a := by dsimp only [R]; omega
      have hgs_lt : gStage < R n a := lt_of_le_of_lt hgs_le hG_lt
      have hup := unpack5 hgCur_lt hcur_lt hos_lt hsp_lt hgs_lt
      have hm_eq : L n a - t = (L n a - (t + 1)) + 1 := by omega
      let m := L n a - (t + 1)
      have hgNext_eq : (gCur - s n a) / 2 = p2GatesAux (g0 n a) (s n a) m := by
        rw [hgC, hm_eq, p2GatesAux_sub_div]
      have hgNext_le_gCur : 2 * p2GatesAux (g0 n a) (s n a) m + s n a = gCur := by
        rw [hgC, hm_eq, p2GatesAux]
      have hgNext_le_gCur' : 2 * p2GatesAux (g0 n a) (s n a) (L n a - (t + 1)) + s n a = gCur := hgNext_le_gCur
      have hgNext_le_G : p2GatesAux (g0 n a) (s n a) m ≤ G n a :=
        p2GatesAux_mono (g0 n a) (s n a) (Nat.sub_le _ _)
      have hS_succ : S = packFn n (Fin.snoc (Fin.snoc a (t + 1))
          (natRec0 (fun i acc => packFn n (Fin.snoc (Fin.snoc a i) acc)) (t + 1))) := rfl
      rw [hS_succ, hstep_snoc, if_neg (Nat.succ_ne_zero t), hS_eq]
      dsimp only at hup ⊢
      rw [hup.1, hup.2.1, hup.2.2.1, hup.2.2.2.1, hup.2.2.2.2, hgNext_eq]
      rw [hm_eq, p2Eval_succ_eq] at hev
      rw [hgNext_eq] at hev
      dsimp only at hev
      have hLt_eq2 : L n a - (t + 1 - 1) = m + 1 := by omega
      by_cases h1 : stagePlus1 = 0
      · rw [if_pos h1]
        rw [if_neg (fun hn => hn h1)] at hev
        by_cases h2 : cur < p2GatesAux (g0 n a) (s n a) m
        · rw [if_pos h2] at hev ⊢
          exact ⟨_, cur, outerShift, 0, 0, rfl, hcur_lt, by omega, Nat.zero_le _, Nat.zero_le _, rfl, hev⟩
        · rw [if_neg h2] at hev ⊢
          by_cases h3 : cur < 2 * p2GatesAux (g0 n a) (s n a) m
          · rw [if_pos h3] at hev ⊢
            exact ⟨_, cur - _, outerShift + _, 0, 0, rfl, by omega, by omega, Nat.zero_le _, Nat.zero_le _, rfl, hev⟩
          · rw [if_neg h3] at hev ⊢
            rw [hLt_eq2]
            exact ⟨_, cur - 2 * _, outerShift, m + 1, _, rfl, by omega, by omega, by omega, hgNext_le_G, rfl, hev⟩
      · rw [if_neg h1]
        rw [if_pos h1] at hev
        exact ⟨p2GatesAux (g0 n a) (s n a) m, cur, outerShift, stagePlus1, gStage, rfl, hcur_lt, by omega, hsp_le, hgs_le, rfl, hev⟩
  let S_end : ℕ → (Fin k → ℕ) → ℕ := fun n p =>
    Nat.rec 0 (fun i acc => packFn n (Fin.snoc (Fin.snoc p i) acc)) (L n p + 1)
  have hrec : IsLogspaceComputableFn k S_end := by
    refine cl.2.2.2.2.2.2.2.2.2.2 k (fun n p => L n p + 1) packFn
      (cl.2.2.2.1 k _ _ hL (cl.1 k 1)) hpackFn ?_
    intro K
    obtain ⟨KR, hKR⟩ := isLogspaceComputableFn_polyBound hR K
    refine ⟨5 * KR, fun n a ha i hi => ?_⟩
    rw [nat_rec_eq_natRec0]
    cases i with
    | zero => dsimp only [natRec0]; exact Nat.pow_pos (by omega)
    | succ t =>
      have ht : t ≤ L n a := by omega
      obtain ⟨gCur, cur, outerShift, stagePlus1, gStage, hgC, hcur_lt, hos_le, hsp_le, hgs_le, hS_eq, _⟩ :=
        hinv n a t ht
      have hG_lt : G n a < R n a := by dsimp only [R]; omega
      have hgCur_lt : gCur < R n a :=
        lt_of_le_of_lt (hgC ▸ p2GatesAux_mono (g0 n a) (s n a) (Nat.sub_le _ _)) hG_lt
      have hos_lt : outerShift < R n a := lt_of_le_of_lt (by omega) hG_lt
      have hsp_lt : stagePlus1 < R n a := by dsimp only [R]; omega
      have hgs_lt : gStage < R n a := lt_of_le_of_lt hgs_le hG_lt
      have hlt5 : pack5 (R n a) gCur cur outerShift stagePlus1 gStage < (R n a) ^ 5 :=
        pack5_lt hgCur_lt hcur_lt hos_lt hsp_lt hgs_lt
      rw [hS_eq]
      have hR_lt := hKR n a ha
      calc pack5 (R n a) gCur cur outerShift stagePlus1 gStage < (R n a) ^ 5 := hlt5
        _ ≤ ((n + 2) ^ KR) ^ 5 := Nat.pow_le_pow_left (Nat.le_of_lt hR_lt) 5
        _ = (n + 2) ^ (5 * KR) := by rw [← pow_mul, mul_comm KR 5]
  have hunpack_end : ∀ n a,
      (S_end n a / R n a / R n a / R n a) % R n a =
        (p2Eval (s n a) (L n a) (G n a) (gMin n a) 0 0 0).2.1 ∧
      (S_end n a / R n a / R n a) % R n a =
        (p2Eval (s n a) (L n a) (G n a) (gMin n a) 0 0 0).2.2.1 ∧
      (S_end n a / R n a) % R n a =
        (p2Eval (s n a) (L n a) (G n a) (gMin n a) 0 0 0).2.2.2.1 ∧
      S_end n a % R n a =
        (p2Eval (s n a) (L n a) (G n a) (gMin n a) 0 0 0).2.2.2.2 := by
    intro n a
    obtain ⟨gCur, cur, outerShift, stagePlus1, gStage, hgC, hcur_lt, hos_le, hsp_le, hgs_le, hS_eq, hev⟩ :=
      hinv n a (L n a) (le_refl _)
    have hG_lt : G n a < R n a := by dsimp only [R]; omega
    have hgCur_lt : gCur < R n a :=
      lt_of_le_of_lt (hgC ▸ p2GatesAux_mono (g0 n a) (s n a) (Nat.sub_le _ _)) hG_lt
    have hos_lt : outerShift < R n a := lt_of_le_of_lt (by omega) hG_lt
    have hsp_lt : stagePlus1 < R n a := by dsimp only [R]; omega
    have hgs_lt : gStage < R n a := lt_of_le_of_lt hgs_le hG_lt
    have hup := unpack5 hgCur_lt hcur_lt hos_lt hsp_lt hgs_lt
    rw [Nat.sub_self, p2Eval] at hev
    have hSe : S_end n a = pack5 (R n a) gCur cur outerShift stagePlus1 gStage := by
      dsimp only [S_end]; rw [nat_rec_eq_natRec0]; exact hS_eq
    rw [hSe, ← hev]
    dsimp only at hup
    exact ⟨hup.2.2.2.1, hup.2.2.1, hup.2.1, hup.1⟩
  have hq1 : IsLogspaceComputableFn k fun n a => if R n a = 0 then 0 else S_end n a / R n a :=
    cl.2.2.2.2.2.2.1 k S_end R hrec hR
  have hq2 : IsLogspaceComputableFn k fun n a => if R n a = 0 then 0 else (if R n a = 0 then 0 else S_end n a / R n a) / R n a :=
    cl.2.2.2.2.2.2.1 k _ R hq1 hR
  have hq3 : IsLogspaceComputableFn k fun n a =>
      if R n a = 0 then 0 else (if R n a = 0 then 0 else (if R n a = 0 then 0 else S_end n a / R n a) / R n a) / R n a :=
    cl.2.2.2.2.2.2.1 k _ R hq2 hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine isLogspaceComputableFn_congr (fun n a => ?_) (cl.2.2.2.2.2.2.2.1 k _ R hq3 hR)
    have hr0 : R n a ≠ 0 := by dsimp only [R]; omega
    simp only [hr0, ↓reduceIte]; exact (hunpack_end n a).1.symm
  · refine isLogspaceComputableFn_congr (fun n a => ?_) (cl.2.2.2.2.2.2.2.1 k _ R hq2 hR)
    have hr0 : R n a ≠ 0 := by dsimp only [R]; omega
    simp only [hr0, ↓reduceIte]; exact (hunpack_end n a).2.1.symm
  · refine isLogspaceComputableFn_congr (fun n a => ?_) (cl.2.2.2.2.2.2.2.1 k _ R hq1 hR)
    have hr0 : R n a ≠ 0 := by dsimp only [R]; omega
    simp only [hr0, ↓reduceIte]; exact (hunpack_end n a).2.2.1.symm
  · refine isLogspaceComputableFn_congr (fun n a => ?_) (cl.2.2.2.2.2.2.2.1 k S_end R hrec hR)
    have hr0 : R n a ≠ 0 := by dsimp only [R]; omega
    simp only [hr0, ↓reduceIte]; exact (hunpack_end n a).2.2.2.symm

lemma pow2ChainCircuit_preserve_paramDirectGen {k : ℕ}
    (init sq : ℕ → (Fin k → ℕ) → BoolCircuit)
    (w : ℕ → (Fin k → ℕ) → ℕ)
    (hinit : ∀ n p, (init n p).numOutputs = w n p)
    (hsqIn : ∀ n p, (sq n p).numInputs = 2 * w n p)
    (hsqOut : ∀ n p, (sq n p).numOutputs = w n p)
    (L : ℕ → (Fin k → ℕ) → ℕ)
    (hinit_gen : HasParamDirectCircuitGen k init)
    (hsq_gen : HasParamDirectCircuitGen k sq)
    (hw : IsLogspaceComputableFn k w)
    (hL : IsLogspaceComputableFn k L)
    (hL_pow : ∀ K, ∃ Kp, ∀ n (a : Fin k → ℕ), (∀ j, a j < (n + 2) ^ K) → 2 ^ L n a < (n + 2) ^ Kp) :
    HasParamDirectCircuitGen k
      (fun n p => pow2ChainCircuit (init n p) (sq n p) (w n p) (hinit n p) (hsqIn n p) (hsqOut n p) (L n p)) := by
  let cl := isLogspaceComputableFn_closure
  let C : ℕ → (Fin k → ℕ) → BoolCircuit :=
    fun n p => pow2ChainCircuit (init n p) (sq n p) (w n p) (hinit n p) (hsqIn n p) (hsqOut n p) (L n p)
  have hnumIn : IsLogspaceComputableFn k fun n p => (C n p).numInputs := by
    refine isLogspaceComputableFn_congr (fun n p => ?_) hinit_gen.numInputs_comp
    dsimp only [C]; rw [pow2ChainCircuit_numInputs]
  have hnumG : IsLogspaceComputableFn k fun n p => (C n p).numGates := by
    refine isLogspaceComputableFn_congr (fun n p => ?_)
      (p2GatesAux_comp (fun n p => (init n p).numGates) (fun n p => (sq n p).numGates) L
        hinit_gen.numGates_comp hsq_gen.numGates_comp hL hL_pow)
    exact p2GatesAux_numGates _ _ _ _ _ _ _
  have hnumOut : IsLogspaceComputableFn k fun n p => (C n p).numOutputs := by
    refine isLogspaceComputableFn_congr (fun n p => ?_)
      (cl.2.2.2.2.2.1 k _ _ (cl.2.2.2.1 k _ _ hL (cl.1 k 1)) hw)
    dsimp only [C]; rw [pow2ChainCircuit_numOutputs]
  let pFn : ℕ → (Fin (k + 1) → ℕ) → (Fin k → ℕ) := fun _ a i => a i.castSucc
  let gFn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun _ a => a (Fin.last k)
  let g0Fn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => (init n (pFn n a)).numGates
  let sFn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => (sq n (pFn n a)).numGates
  let wFn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => w n (pFn n a)
  let LFn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => L n (pFn n a)
  let ngFn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => (C n (pFn n a)).numGates
  let noFn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => (C n (pFn n a)).numOutputs
  have hgFn : IsLogspaceComputableFn (k + 1) gFn := cl.2.1 (k + 1) (Fin.last k)
  have hg0Fn : IsLogspaceComputableFn (k + 1) g0Fn := isLogspaceComputableFn_weakenLast hinit_gen.numGates_comp
  have hsFn : IsLogspaceComputableFn (k + 1) sFn := isLogspaceComputableFn_weakenLast hsq_gen.numGates_comp
  have hwFn : IsLogspaceComputableFn (k + 1) wFn := isLogspaceComputableFn_weakenLast hw
  have hLFn : IsLogspaceComputableFn (k + 1) LFn := isLogspaceComputableFn_weakenLast hL
  have hngFn : IsLogspaceComputableFn (k + 1) ngFn := isLogspaceComputableFn_weakenLast hnumG
  have hnoFn : IsLogspaceComputableFn (k + 1) noFn := isLogspaceComputableFn_weakenLast hnumOut
  have hL_pow' : ∀ K, ∃ Kp, ∀ n (a : Fin (k + 1) → ℕ), (∀ j, a j < (n + 2) ^ K) → 2 ^ LFn n a < (n + 2) ^ Kp := by
    intro K; obtain ⟨Kp, hKp⟩ := hL_pow K
    exact ⟨Kp, fun n a ha => hKp n (pFn n a) (fun j => ha j.castSucc)⟩
  obtain ⟨htr_cur, htr_os, htr_sp, htr_gs⟩ :=
    p2Eval_trace_comp g0Fn sFn LFn gFn hg0Fn hsFn hLFn hgFn hL_pow'
  let curFn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
    (p2Eval (sFn n a) (LFn n a) (p2GatesAux (g0Fn n a) (sFn n a) (LFn n a))
      (min (gFn n a) (p2GatesAux (g0Fn n a) (sFn n a) (LFn n a))) 0 0 0).2.1
  let osFn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
    (p2Eval (sFn n a) (LFn n a) (p2GatesAux (g0Fn n a) (sFn n a) (LFn n a))
      (min (gFn n a) (p2GatesAux (g0Fn n a) (sFn n a) (LFn n a))) 0 0 0).2.2.1
  let spFn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
    (p2Eval (sFn n a) (LFn n a) (p2GatesAux (g0Fn n a) (sFn n a) (LFn n a))
      (min (gFn n a) (p2GatesAux (g0Fn n a) (sFn n a) (LFn n a))) 0 0 0).2.2.2.1
  let gsFn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
    (p2Eval (sFn n a) (LFn n a) (p2GatesAux (g0Fn n a) (sFn n a) (LFn n a))
      (min (gFn n a) (p2GatesAux (g0Fn n a) (sFn n a) (LFn n a))) 0 0 0).2.2.2.2
  have hinitTag := substGateTag init hinit_gen curFn htr_cur
  have hinitArg1 := substGateArg1 init hinit_gen curFn htr_cur
  have hinitArg2 := substGateArg2 init hinit_gen curFn htr_cur
  have hinitDepth := substGateDepth init hinit_gen curFn htr_cur
  have hsqTag := substGateTag sq hsq_gen curFn htr_cur
  have hsqArg1 := substGateArg1 sq hsq_gen curFn htr_cur
  have hsqArg2 := substGateArg2 sq hsq_gen curFn htr_cur
  have hsqDepth := substGateDepth sq hsq_gen curFn htr_cur
  have hgateTag : IsLogspaceComputableFn (k + 1) fun n a =>
      if h : gFn n a < ngFn n a then ((C n (pFn n a)).gate ⟨gFn n a, h⟩).tag else 0 := by
    let body := fun n a =>
      if spFn n a = 0 then
        if h : curFn n a < g0Fn n a then ((init n (pFn n a)).gate ⟨curFn n a, h⟩).tag else 0
      else
        if (if h : curFn n a < sFn n a then ((sq n (pFn n a)).gate ⟨curFn n a, h⟩).tag else 0) = 1 then 3
        else (if h : curFn n a < sFn n a then ((sq n (pFn n a)).gate ⟨curFn n a, h⟩).tag else 0)
    have hbody : IsLogspaceComputableFn (k + 1) body :=
      ifEqC htr_sp (cl.1 _ 0) hinitTag
        (ifEqC hsqTag (cl.1 _ 1) (cl.1 _ 3) hsqTag)
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtC hgFn hngFn hbody (cl.1 _ 0))
    by_cases hlt : gFn n a < ngFn n a
    · rw [dif_pos hlt, if_pos hlt]
      have hmin : min (gFn n a) (p2GatesAux (g0Fn n a) (sFn n a) (LFn n a)) = gFn n a := by
        have hng : ngFn n a = p2GatesAux (g0Fn n a) (sFn n a) (LFn n a) :=
          p2GatesAux_numGates _ _ _ _ _ _ _
        exact min_eq_left (by omega)
      have heval_eq : p2Eval (sq n (pFn n a)).numGates (LFn n a)
            (p2GatesAux (init n (pFn n a)).numGates (sq n (pFn n a)).numGates (LFn n a))
            (min (gFn n a) (p2GatesAux (init n (pFn n a)).numGates (sq n (pFn n a)).numGates (LFn n a))) 0 0 0 =
          p2Eval (sq n (pFn n a)).numGates (LFn n a)
            (p2GatesAux (init n (pFn n a)).numGates (sq n (pFn n a)).numGates (LFn n a)) (gFn n a) 0 0 0 :=
        congrArg (fun x => p2Eval _ _ _ x 0 0 0) hmin
      have hspec := p2Trace_step_spec (init n (pFn n a)) (sq n (pFn n a)) (wFn n a)
        (hinit n (pFn n a)) (hsqIn n (pFn n a)) (hsqOut n (pFn n a)) (LFn n a) ⟨gFn n a, hlt⟩
      dsimp only [body, curFn, spFn, g0Fn, sFn]
      simp only [heval_eq]
      dsimp only [p2DecodedOk] at hspec
      by_cases hst : (p2Eval (sq n (pFn n a)).numGates (LFn n a) (p2GatesAux (init n (pFn n a)).numGates (sq n (pFn n a)).numGates (LFn n a)) (gFn n a) 0 0 0).2.2.2.1 = 0
      · rw [if_pos hst] at hspec ⊢
        obtain ⟨hcur, hgt, _, _, _⟩ := hspec
        simp only [dif_pos hcur]
        exact hgt
      · rw [if_neg hst] at hspec ⊢
        obtain ⟨_, hcur, _, _, hsq⟩ := hspec
        simp only [dif_pos hcur]
        by_cases htag1 : ((sq n (pFn n a)).gate ⟨_, hcur⟩).tag = 1
        · rw [if_pos htag1] at hsq ⊢
          obtain ⟨_, htg, _, _⟩ := hsq
          exact htg
        · rw [if_neg htag1] at hsq ⊢
          obtain ⟨htg, _, _⟩ := hsq
          exact htg
    · rw [dif_neg hlt, if_neg hlt]
  let sqArg1Raw : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
    if h : curFn n a < sFn n a then ((sq n (pFn n a)).gate ⟨curFn n a, h⟩).arg1 else 0
  let locFn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
    if sqArg1Raw n a < wFn n a then sqArg1Raw n a else sqArg1Raw n a - wFn n a
  have hlocFn : IsLogspaceComputableFn (k + 1) locFn :=
    ifLtC hsqArg1 hwFn hsqArg1 (cl.2.2.2.2.1 _ _ _ hsqArg1 hwFn)
  let mPredFn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => min (spFn n a - 2) (LFn n a)
  have hmPredFn : IsLogspaceComputableFn (k + 1) mPredFn :=
    min_u (fun n a => spFn n a - 2) LFn (cl.2.2.2.2.1 _ _ _ htr_sp (cl.1 _ 2)) hLFn
  have hmPred_pow : ∀ K, ∃ Kp, ∀ n (a : Fin (k + 1) → ℕ), (∀ j, a j < (n + 2) ^ K) → 2 ^ mPredFn n a < (n + 2) ^ Kp := by
    intro K; obtain ⟨Kp, hKp⟩ := hL_pow' K
    refine ⟨Kp, fun n a ha => lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (Nat.min_le_right _ _)) (hKp n a ha)⟩
  have hcmGatesFn : IsLogspaceComputableFn (k + 1) fun n a => p2GatesAux (g0Fn n a) (sFn n a) (mPredFn n a) :=
    p2GatesAux_comp g0Fn sFn mPredFn hg0Fn hsFn hmPredFn hmPred_pow
  have hinitOutLoc := substOutputGate init hinit_gen locFn hlocFn
  have hsqOutLoc := substOutputGate sq hsq_gen locFn hlocFn
  let outValFn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
    if spFn n a - 1 = 0 then
      (if h : locFn n a < (init n (pFn n a)).numOutputs then ((init n (pFn n a)).outputGate ⟨locFn n a, h⟩).1 else 0)
    else
      2 * p2GatesAux (g0Fn n a) (sFn n a) (mPredFn n a) +
        (if h : locFn n a < (sq n (pFn n a)).numOutputs then ((sq n (pFn n a)).outputGate ⟨locFn n a, h⟩).1 else 0)
  have houtValFn : IsLogspaceComputableFn (k + 1) outValFn :=
    ifEqC (cl.2.2.2.2.1 _ _ _ htr_sp (cl.1 _ 1)) (cl.1 _ 0) hinitOutLoc
      (cl.2.2.2.1 _ _ _ (cl.2.2.2.2.2.1 _ _ _ (cl.1 _ 2) hcmGatesFn) hsqOutLoc)
  have houtVal_eq : ∀ n a (hst : spFn n a ≠ 0) (hm : spFn n a - 1 < LFn n a) (hcur : curFn n a < sFn n a)
      (harg : ((sq n (pFn n a)).gate ⟨curFn n a, hcur⟩).arg1 < 2 * wFn n a),
      let m := spFn n a - 1
      let loc := if ((sq n (pFn n a)).gate ⟨curFn n a, hcur⟩).arg1 < wFn n a
        then ((sq n (pFn n a)).gate ⟨curFn n a, hcur⟩).arg1
        else ((sq n (pFn n a)).gate ⟨curFn n a, hcur⟩).arg1 - wFn n a
      ((pow2ChainCircuit (init n (pFn n a)) (sq n (pFn n a)) (wFn n a) (hinit n (pFn n a)) (hsqIn n (pFn n a)) (hsqOut n (pFn n a)) m).outputGate
        ⟨m * wFn n a + loc, by
          have hloc : loc < wFn n a := by dsimp only [loc]; split_ifs <;> omega
          rw [pow2ChainCircuit_numOutputs]; nlinarith⟩).1 = outValFn n a := by
    intro n a hst hm hcur harg m loc
    have hloc_lt : loc < wFn n a := by dsimp only [loc]; split_ifs <;> omega
    have hw_pos : 0 < wFn n a := lt_of_le_of_lt (Nat.zero_le _) hloc_lt
    have hloc_eq : locFn n a = loc := by
      dsimp only [locFn, sqArg1Raw, loc]
      simp only [dif_pos hcur]
    have hpow_eq := pow2ChainCircuit_outputGate_eq (init n (pFn n a)) (sq n (pFn n a)) (wFn n a)
      (hinit n (pFn n a)) (hsqIn n (pFn n a)) (hsqOut n (pFn n a)) m
      ⟨m * wFn n a + loc, by nlinarith⟩
    dsimp only at hpow_eq
    refine hpow_eq.trans ?_
    dsimp only [outValFn]
    by_cases hm0 : m = 0
    · rw [if_pos hm0]
      have hlt_w : m * wFn n a + loc < wFn n a := by rw [hm0, zero_mul, zero_add]; exact hloc_lt
      rw [dif_pos hlt_w]
      have ho_lt : locFn n a < (init n (pFn n a)).numOutputs := by rw [hloc_eq, hinit]; exact hloc_lt
      rw [dif_pos ho_lt]
      exact congrArg Fin.val (congrArg (init n (pFn n a)).outputGate (Fin.ext (by simp [hm0, hloc_eq])))
    · have hnot_w : ¬ m * wFn n a + loc < wFn n a := by
        have : wFn n a ≤ m * wFn n a := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm0)
        omega
      rw [if_neg hm0, dif_neg hnot_w]
      have hdiv : (m * wFn n a + loc) / wFn n a = m := by
        rw [mul_comm, Nat.mul_add_div hw_pos, Nat.div_eq_of_lt hloc_lt, add_zero]
      have hmod : (m * wFn n a + loc) % wFn n a = loc := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hloc_lt]
      have hmPred_eq : mPredFn n a = m - 1 := by
        dsimp only [mPredFn, m]
        have h1 : spFn n a - 2 = m - 1 := by omega
        rw [h1]
        exact min_eq_left (by omega)
      have ho_lt : locFn n a < (sq n (pFn n a)).numOutputs := by rw [hloc_eq, hsqOut]; exact hloc_lt
      simp only [hmPred_eq, hdiv, hmod, dif_pos ho_lt]
      congr 1
      exact congrArg Fin.val (congrArg (sq n (pFn n a)).outputGate (Fin.ext hloc_eq.symm))
  have houtVal_subst : ∀ n a (ev : ℕ × ℕ × ℕ × ℕ × ℕ)
      (hev : ev = p2Eval (sq n (pFn n a)).numGates (LFn n a)
        (p2GatesAux (init n (pFn n a)).numGates (sq n (pFn n a)).numGates (LFn n a))
        (min (gFn n a) (p2GatesAux (init n (pFn n a)).numGates (sq n (pFn n a)).numGates (LFn n a))) 0 0 0)
      (hst : ev.2.2.2.1 ≠ 0) (hm : ev.2.2.2.1 - 1 < LFn n a) (hcur : ev.2.1 < (sq n (pFn n a)).numGates)
      (harg : ((sq n (pFn n a)).gate ⟨ev.2.1, hcur⟩).arg1 < 2 * wFn n a),
      ((pow2ChainCircuit (init n (pFn n a)) (sq n (pFn n a)) (wFn n a) (hinit n (pFn n a)) (hsqIn n (pFn n a)) (hsqOut n (pFn n a)) (ev.2.2.2.1 - 1)).outputGate
        ⟨(ev.2.2.2.1 - 1) * wFn n a +
          (if ((sq n (pFn n a)).gate ⟨ev.2.1, hcur⟩).arg1 < wFn n a
           then ((sq n (pFn n a)).gate ⟨ev.2.1, hcur⟩).arg1
           else ((sq n (pFn n a)).gate ⟨ev.2.1, hcur⟩).arg1 - wFn n a), by
          have hloc : (if ((sq n (pFn n a)).gate ⟨ev.2.1, hcur⟩).arg1 < wFn n a
            then ((sq n (pFn n a)).gate ⟨ev.2.1, hcur⟩).arg1
            else ((sq n (pFn n a)).gate ⟨ev.2.1, hcur⟩).arg1 - wFn n a) < wFn n a := by split_ifs <;> omega
          rw [pow2ChainCircuit_numOutputs]; nlinarith⟩).1 = outValFn n a := by
    intro n a ev hev hst hm hcur harg
    subst hev
    exact houtVal_eq n a hst hm hcur harg
  have hgateArg1 : IsLogspaceComputableFn (k + 1) fun n a =>
      if h : gFn n a < ngFn n a then ((C n (pFn n a)).gate ⟨gFn n a, h⟩).arg1 else 0 := by
    let body := fun n a =>
      if spFn n a = 0 then
        if (if h : curFn n a < g0Fn n a then ((init n (pFn n a)).gate ⟨curFn n a, h⟩).tag else 0) ≤ 1 then
          (if h : curFn n a < g0Fn n a then ((init n (pFn n a)).gate ⟨curFn n a, h⟩).arg1 else 0)
        else
          osFn n a + (if h : curFn n a < g0Fn n a then ((init n (pFn n a)).gate ⟨curFn n a, h⟩).arg1 else 0)
      else
        if (if h : curFn n a < sFn n a then ((sq n (pFn n a)).gate ⟨curFn n a, h⟩).tag else 0) = 1 then
          osFn n a + gsFn n a + outValFn n a
        else if (if h : curFn n a < sFn n a then ((sq n (pFn n a)).gate ⟨curFn n a, h⟩).tag else 0) = 0 then
          (if h : curFn n a < sFn n a then ((sq n (pFn n a)).gate ⟨curFn n a, h⟩).arg1 else 0)
        else
          osFn n a + 2 * gsFn n a +
            (if h : curFn n a < sFn n a then ((sq n (pFn n a)).gate ⟨curFn n a, h⟩).arg1 else 0)
    have hbody : IsLogspaceComputableFn (k + 1) body :=
      ifEqC htr_sp (cl.1 _ 0)
        (ifLeC hinitTag (cl.1 _ 1) hinitArg1 (cl.2.2.2.1 _ _ _ htr_os hinitArg1))
        (ifEqC hsqTag (cl.1 _ 1)
          (cl.2.2.2.1 _ _ _ (cl.2.2.2.1 _ _ _ htr_os htr_gs) houtValFn)
          (ifEqC hsqTag (cl.1 _ 0) hsqArg1
            (cl.2.2.2.1 _ _ _ (cl.2.2.2.1 _ _ _ htr_os (cl.2.2.2.2.2.1 _ _ _ (cl.1 _ 2) htr_gs)) hsqArg1)))
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtC hgFn hngFn hbody (cl.1 _ 0))
    by_cases hlt : gFn n a < ngFn n a
    · rw [dif_pos hlt, if_pos hlt]
      have hmin : min (gFn n a) (p2GatesAux (g0Fn n a) (sFn n a) (LFn n a)) = gFn n a :=
        min_eq_left (by have hng : ngFn n a = p2GatesAux (g0Fn n a) (sFn n a) (LFn n a) := p2GatesAux_numGates _ _ _ _ _ _ _; omega)
      have heval_eq : p2Eval (sq n (pFn n a)).numGates (LFn n a)
            (p2GatesAux (init n (pFn n a)).numGates (sq n (pFn n a)).numGates (LFn n a))
            (min (gFn n a) (p2GatesAux (init n (pFn n a)).numGates (sq n (pFn n a)).numGates (LFn n a))) 0 0 0 =
          p2Eval (sq n (pFn n a)).numGates (LFn n a)
            (p2GatesAux (init n (pFn n a)).numGates (sq n (pFn n a)).numGates (LFn n a)) (gFn n a) 0 0 0 :=
        congrArg (fun x => p2Eval _ _ _ x 0 0 0) hmin
      have hspec := p2Trace_step_spec (init n (pFn n a)) (sq n (pFn n a)) (wFn n a)
        (hinit n (pFn n a)) (hsqIn n (pFn n a)) (hsqOut n (pFn n a)) (LFn n a) ⟨gFn n a, hlt⟩
      dsimp only [body, curFn, osFn, spFn, gsFn, g0Fn, sFn]
      simp only [heval_eq]
      dsimp only [p2DecodedOk] at hspec
      by_cases hst : (p2Eval (sq n (pFn n a)).numGates (LFn n a) (p2GatesAux (init n (pFn n a)).numGates (sq n (pFn n a)).numGates (LFn n a)) (gFn n a) 0 0 0).2.2.2.1 = 0
      · rw [if_pos hst] at hspec ⊢
        obtain ⟨hcur, _, ha1, _, _⟩ := hspec
        simp only [dif_pos hcur]
        exact ha1
      · rw [if_neg hst] at hspec ⊢
        obtain ⟨hm, hcur, _, _, hsq⟩ := hspec
        simp only [dif_pos hcur]
        by_cases htag1 : ((sq n (pFn n a)).gate ⟨_, hcur⟩).tag = 1
        · rw [if_pos htag1] at hsq ⊢
          obtain ⟨harg, _, ha1, _⟩ := hsq
          have hout := houtVal_subst n a _ heval_eq.symm hst hm hcur harg
          rw [← hout]
          exact ha1
        · rw [if_neg htag1] at hsq ⊢
          obtain ⟨_, ha1, _⟩ := hsq
          exact ha1
    · rw [dif_neg hlt, if_neg hlt]
  have hgateArg2 : IsLogspaceComputableFn (k + 1) fun n a =>
      if h : gFn n a < ngFn n a then ((C n (pFn n a)).gate ⟨gFn n a, h⟩).arg2 else 0 := by
    let body := fun n a =>
      if spFn n a = 0 then
        if (if h : curFn n a < g0Fn n a then ((init n (pFn n a)).gate ⟨curFn n a, h⟩).tag else 0) ≤ 2 then
          (if h : curFn n a < g0Fn n a then ((init n (pFn n a)).gate ⟨curFn n a, h⟩).arg2 else 0)
        else
          osFn n a + (if h : curFn n a < g0Fn n a then ((init n (pFn n a)).gate ⟨curFn n a, h⟩).arg2 else 0)
      else
        if (if h : curFn n a < sFn n a then ((sq n (pFn n a)).gate ⟨curFn n a, h⟩).tag else 0) = 1 then
          osFn n a + gsFn n a + outValFn n a
        else if (if h : curFn n a < sFn n a then ((sq n (pFn n a)).gate ⟨curFn n a, h⟩).tag else 0) ≤ 2 then
          (if h : curFn n a < sFn n a then ((sq n (pFn n a)).gate ⟨curFn n a, h⟩).arg2 else 0)
        else
          osFn n a + 2 * gsFn n a +
            (if h : curFn n a < sFn n a then ((sq n (pFn n a)).gate ⟨curFn n a, h⟩).arg2 else 0)
    have hbody : IsLogspaceComputableFn (k + 1) body :=
      ifEqC htr_sp (cl.1 _ 0)
        (ifLeC hinitTag (cl.1 _ 2) hinitArg2 (cl.2.2.2.1 _ _ _ htr_os hinitArg2))
        (ifEqC hsqTag (cl.1 _ 1)
          (cl.2.2.2.1 _ _ _ (cl.2.2.2.1 _ _ _ htr_os htr_gs) houtValFn)
          (ifLeC hsqTag (cl.1 _ 2) hsqArg2
            (cl.2.2.2.1 _ _ _ (cl.2.2.2.1 _ _ _ htr_os (cl.2.2.2.2.2.1 _ _ _ (cl.1 _ 2) htr_gs)) hsqArg2)))
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtC hgFn hngFn hbody (cl.1 _ 0))
    by_cases hlt : gFn n a < ngFn n a
    · rw [dif_pos hlt, if_pos hlt]
      have hmin : min (gFn n a) (p2GatesAux (g0Fn n a) (sFn n a) (LFn n a)) = gFn n a :=
        min_eq_left (by have hng : ngFn n a = p2GatesAux (g0Fn n a) (sFn n a) (LFn n a) := p2GatesAux_numGates _ _ _ _ _ _ _; omega)
      have heval_eq : p2Eval (sq n (pFn n a)).numGates (LFn n a)
            (p2GatesAux (init n (pFn n a)).numGates (sq n (pFn n a)).numGates (LFn n a))
            (min (gFn n a) (p2GatesAux (init n (pFn n a)).numGates (sq n (pFn n a)).numGates (LFn n a))) 0 0 0 =
          p2Eval (sq n (pFn n a)).numGates (LFn n a)
            (p2GatesAux (init n (pFn n a)).numGates (sq n (pFn n a)).numGates (LFn n a)) (gFn n a) 0 0 0 :=
        congrArg (fun x => p2Eval _ _ _ x 0 0 0) hmin
      have hspec := p2Trace_step_spec (init n (pFn n a)) (sq n (pFn n a)) (wFn n a)
        (hinit n (pFn n a)) (hsqIn n (pFn n a)) (hsqOut n (pFn n a)) (LFn n a) ⟨gFn n a, hlt⟩
      dsimp only [body, curFn, osFn, spFn, gsFn, g0Fn, sFn]
      simp only [heval_eq]
      dsimp only [p2DecodedOk] at hspec
      by_cases hst : (p2Eval (sq n (pFn n a)).numGates (LFn n a) (p2GatesAux (init n (pFn n a)).numGates (sq n (pFn n a)).numGates (LFn n a)) (gFn n a) 0 0 0).2.2.2.1 = 0
      · rw [if_pos hst] at hspec ⊢
        obtain ⟨hcur, _, _, ha2, _⟩ := hspec
        simp only [dif_pos hcur]
        exact ha2
      · rw [if_neg hst] at hspec ⊢
        obtain ⟨hm, hcur, _, _, hsq⟩ := hspec
        simp only [dif_pos hcur]
        by_cases htag1 : ((sq n (pFn n a)).gate ⟨_, hcur⟩).tag = 1
        · rw [if_pos htag1] at hsq ⊢
          obtain ⟨harg, _, _, ha2⟩ := hsq
          have hout := houtVal_subst n a _ heval_eq.symm hst hm hcur harg
          rw [← hout]
          exact ha2
        · rw [if_neg htag1] at hsq ⊢
          obtain ⟨_, _, ha2⟩ := hsq
          exact ha2
    · rw [dif_neg hlt, if_neg hlt]
  have hinitCD : IsLogspaceComputableFn (k + 1) fun n a => (init n (pFn n a)).circuitDepth :=
    isLogspaceComputableFn_weakenLast (hasParamDirectCircuitGen_circuitDepth init hinit_gen)
  have hsqCD : IsLogspaceComputableFn (k + 1) fun n a => (sq n (pFn n a)).circuitDepth :=
    isLogspaceComputableFn_weakenLast (hasParamDirectCircuitGen_circuitDepth sq hsq_gen)
  have hdepth : IsLogspaceComputableFn (k + 1) fun n a =>
      if h : gFn n a < ngFn n a then (C n (pFn n a)).depth ⟨gFn n a, h⟩ else 0 := by
    let body := fun n a =>
      if spFn n a = 0 then
        if h : curFn n a < g0Fn n a then (init n (pFn n a)).depth ⟨curFn n a, h⟩ else 0
      else
        (init n (pFn n a)).circuitDepth +
          (spFn n a - 1) * (if sFn n a = 0 then 0 else 1 + (sq n (pFn n a)).circuitDepth) + 1 +
          (if h : curFn n a < sFn n a then (sq n (pFn n a)).depth ⟨curFn n a, h⟩ else 0)
    have hbody : IsLogspaceComputableFn (k + 1) body :=
      ifEqC htr_sp (cl.1 _ 0) hinitDepth
        (cl.2.2.2.1 _ _ _
          (cl.2.2.2.1 _ _ _
            (cl.2.2.2.1 _ _ _ hinitCD
              (cl.2.2.2.2.2.1 _ _ _ (cl.2.2.2.2.1 _ _ _ htr_sp (cl.1 _ 1))
                (ifEqC hsFn (cl.1 _ 0) (cl.1 _ 0) (cl.2.2.2.1 _ _ _ (cl.1 _ 1) hsqCD))))
            (cl.1 _ 1))
          hsqDepth)
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtC hgFn hngFn hbody (cl.1 _ 0))
    by_cases hlt : gFn n a < ngFn n a
    · rw [dif_pos hlt, if_pos hlt]
      have hmin : min (gFn n a) (p2GatesAux (g0Fn n a) (sFn n a) (LFn n a)) = gFn n a :=
        min_eq_left (by have hng : ngFn n a = p2GatesAux (g0Fn n a) (sFn n a) (LFn n a) := p2GatesAux_numGates _ _ _ _ _ _ _; omega)
      have heval_eq : p2Eval (sq n (pFn n a)).numGates (LFn n a)
            (p2GatesAux (init n (pFn n a)).numGates (sq n (pFn n a)).numGates (LFn n a))
            (min (gFn n a) (p2GatesAux (init n (pFn n a)).numGates (sq n (pFn n a)).numGates (LFn n a))) 0 0 0 =
          p2Eval (sq n (pFn n a)).numGates (LFn n a)
            (p2GatesAux (init n (pFn n a)).numGates (sq n (pFn n a)).numGates (LFn n a)) (gFn n a) 0 0 0 :=
        congrArg (fun x => p2Eval _ _ _ x 0 0 0) hmin
      have hspec := p2Trace_step_spec (init n (pFn n a)) (sq n (pFn n a)) (wFn n a)
        (hinit n (pFn n a)) (hsqIn n (pFn n a)) (hsqOut n (pFn n a)) (LFn n a) ⟨gFn n a, hlt⟩
      dsimp only [body, curFn, spFn, g0Fn, sFn]
      simp only [heval_eq]
      dsimp only [p2DecodedOk] at hspec
      by_cases hst : (p2Eval (sq n (pFn n a)).numGates (LFn n a) (p2GatesAux (init n (pFn n a)).numGates (sq n (pFn n a)).numGates (LFn n a)) (gFn n a) 0 0 0).2.2.2.1 = 0
      · rw [if_pos hst] at hspec ⊢
        obtain ⟨hcur, _, _, _, hdp⟩ := hspec
        simp only [dif_pos hcur]
        exact hdp
      · rw [if_neg hst] at hspec ⊢
        obtain ⟨_, hcur, _, hdp, _⟩ := hspec
        simp only [dif_pos hcur]
        exact hdp
    · rw [dif_neg hlt, if_neg hlt]
  have houtputGate : IsLogspaceComputableFn (k + 1) fun n a =>
      if h : gFn n a < noFn n a then ((C n (pFn n a)).outputGate ⟨gFn n a, h⟩).1 else 0 := by
    let qDivFn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => if wFn n a = 0 then 0 else gFn n a / wFn n a
    let oModFn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => if wFn n a = 0 then 0 else gFn n a % wFn n a
    let mOutFn : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => min (qDivFn n a - 1) (LFn n a)
    have hqDiv : IsLogspaceComputableFn (k + 1) qDivFn := cl.2.2.2.2.2.2.1 _ gFn wFn hgFn hwFn
    have hoMod : IsLogspaceComputableFn (k + 1) oModFn := cl.2.2.2.2.2.2.2.1 _ gFn wFn hgFn hwFn
    have hmOut : IsLogspaceComputableFn (k + 1) mOutFn :=
      min_u (fun n a => qDivFn n a - 1) LFn (cl.2.2.2.2.1 _ _ _ hqDiv (cl.1 _ 1)) hLFn
    have hmOut_pow : ∀ K, ∃ Kp, ∀ n (a : Fin (k + 1) → ℕ), (∀ j, a j < (n + 2) ^ K) → 2 ^ mOutFn n a < (n + 2) ^ Kp := by
      intro K; obtain ⟨Kp, hKp⟩ := hL_pow' K
      refine ⟨Kp, fun n a ha => lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (Nat.min_le_right _ _)) (hKp n a ha)⟩
    have hmOutGates := p2GatesAux_comp g0Fn sFn mOutFn hg0Fn hsFn hmOut hmOut_pow
    have hinitOutG := substOutputGate init hinit_gen gFn hgFn
    have hsqOutMod := substOutputGate sq hsq_gen oModFn hoMod
    let body := fun n a =>
      if gFn n a < wFn n a then
        if h : gFn n a < (init n (pFn n a)).numOutputs then ((init n (pFn n a)).outputGate ⟨gFn n a, h⟩).1 else 0
      else
        2 * p2GatesAux (g0Fn n a) (sFn n a) (mOutFn n a) +
          (if h : oModFn n a < (sq n (pFn n a)).numOutputs then ((sq n (pFn n a)).outputGate ⟨oModFn n a, h⟩).1 else 0)
    have hbody : IsLogspaceComputableFn (k + 1) body :=
      ifLtC hgFn hwFn hinitOutG (cl.2.2.2.1 _ _ _ (cl.2.2.2.2.2.1 _ _ _ (cl.1 _ 2) hmOutGates) hsqOutMod)
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtC hgFn hnoFn hbody (cl.1 _ 0))
    by_cases hlt : gFn n a < noFn n a
    · rw [dif_pos hlt, if_pos hlt]
      have ho_lt' : gFn n a < (LFn n a + 1) * wFn n a := by
        simpa [C, noFn, pow2ChainCircuit_numOutputs] using hlt
      have heq := pow2ChainCircuit_outputGate_eq (init n (pFn n a)) (sq n (pFn n a)) (wFn n a)
        (hinit n (pFn n a)) (hsqIn n (pFn n a)) (hsqOut n (pFn n a)) (LFn n a) ⟨gFn n a, ho_lt'⟩
      dsimp only at heq
      refine heq.trans ?_
      dsimp only [body]
      by_cases hw_lt : gFn n a < wFn n a
      · rw [dif_pos hw_lt, if_pos hw_lt]
        have hi_lt : gFn n a < (init n (pFn n a)).numOutputs := by rw [hinit]; exact hw_lt
        rw [dif_pos hi_lt]
      · rw [dif_neg hw_lt, if_neg hw_lt]
        have hw_pos : 0 < wFn n a := by
          by_contra hw0
          have hwz : wFn n a = 0 := by omega
          rw [hwz, mul_zero] at ho_lt'
          omega
        have hw_ne : wFn n a ≠ 0 := by omega
        have hqDiv_lt : gFn n a / wFn n a < LFn n a + 1 :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ho_lt')
        have hmOut_eq : mOutFn n a = gFn n a / wFn n a - 1 := by
          dsimp only [mOutFn, qDivFn]
          rw [if_neg hw_ne]
          exact min_eq_left (by omega)
        have hoMod_eq : oModFn n a = gFn n a % wFn n a := by
          dsimp only [oModFn]; rw [if_neg hw_ne]
        have hs_lt : oModFn n a < (sq n (pFn n a)).numOutputs := by
          rw [hoMod_eq, hsqOut]; exact Nat.mod_lt _ hw_pos
        rw [hmOut_eq, dif_pos hs_lt]
        congr 1
        exact congrArg Fin.val (congrArg (sq n (pFn n a)).outputGate (Fin.ext hoMod_eq.symm))
    · rw [dif_neg hlt, if_neg hlt]
  exact ⟨hnumIn, hnumG, hnumOut, hgateTag, hgateArg1, hgateArg2, hdepth, houtputGate⟩

private lemma pow2ChainCircuit_eval_prefix (init sq : BoolCircuit) (w : ℕ)
    (hinit : init.numOutputs = w) (hsqIn : sq.numInputs = 2 * w)
    (hsqOut : sq.numOutputs = w) :
    ∀ (L s : ℕ) (hs : s ≤ L)
      (x : Fin (pow2ChainCircuit init sq w hinit hsqIn hsqOut L).numInputs → Bool)
      (bit : Fin w),
      (pow2ChainCircuit init sq w hinit hsqIn hsqOut L).eval x
        ⟨s * w + bit.1, by
          rw [pow2ChainCircuit_numOutputs]
          exact mul_add_lt_mul_left (Nat.lt_succ_of_le hs) bit.2⟩ =
      (pow2ChainCircuit init sq w hinit hsqIn hsqOut s).eval
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2
          ((pow2ChainCircuit_numInputs init sq w hinit hsqIn hsqOut s).trans
            (pow2ChainCircuit_numInputs init sq w hinit hsqIn hsqOut L).symm)⟩)
        ⟨s * w + bit.1, by
          rw [pow2ChainCircuit_numOutputs]
          exact mul_add_lt_mul_left (Nat.lt_succ_self s) bit.2⟩ := by
  intro L
  induction L with
  | zero =>
    intro s hs x bit
    have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
    subst hs0
    exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
  | succ m ihm =>
    intro s hs x bit
    by_cases hsm : s = m + 1
    · subst hsm
      exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
    · have hs_le : s ≤ m := by omega
      let prev := pow2ChainCircuit init sq w hinit hsqIn hsqOut m
      let nextSq := composeCircuit prev sq fun i =>
        let loc := if i.1 < w then i.1 else i.1 - w
        Sum.inr ⟨m * w + loc, by
          have hi : i.1 < 2 * w := Nat.lt_of_lt_of_eq i.2 hsqIn
          have hloc : loc < w := by dsimp only [loc]; split_ifs <;> omega
          rw [pow2ChainCircuit_numOutputs]; nlinarith⟩
      have heq_step : pow2ChainCircuit init sq w hinit hsqIn hsqOut (m + 1) =
          shareParCircuit prev nextSq (composeCircuit_numInputs _ _ _).symm := rfl
      have hprev_in : prev.numInputs = init.numInputs := pow2ChainCircuit_numInputs init sq w hinit hsqIn hsqOut m
      have hprev_out : prev.numOutputs = (m + 1) * w := pow2ChainCircuit_numOutputs init sq w hinit hsqIn hsqOut m
      have hlt_prev : s * w + bit.1 < prev.numOutputs := by
        rw [hprev_out]; exact mul_add_lt_mul_left (Nat.lt_succ_of_le hs_le) bit.2
      have h1 : (pow2ChainCircuit init sq w hinit hsqIn hsqOut (m + 1)).eval x
          ⟨s * w + bit.1, by rw [pow2ChainCircuit_numOutputs]; exact mul_add_lt_mul_left (Nat.lt_succ_of_le hs) bit.2⟩ =
          prev.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2
            (hprev_in.trans (pow2ChainCircuit_numInputs init sq w hinit hsqIn hsqOut (m + 1)).symm)⟩)
            ⟨s * w + bit.1, hlt_prev⟩ := by
        refine (arithmeticCircuit_eval_congr heq_step _
          (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2
            ((shareParCircuit_numInputs prev nextSq _).trans
              (hprev_in.trans (pow2ChainCircuit_numInputs init sq w hinit hsqIn hsqOut (m + 1)).symm))⟩)
          (fun _ _ _ => rfl)
          _ ⟨s * w + bit.1, by rw [shareParCircuit_numOutputs]; exact lt_of_lt_of_le hlt_prev (Nat.le_add_right _ _)⟩ rfl).trans ?_
        refine (shareParCircuit_eval prev nextSq _ _ _).trans ?_
        rw [dif_pos hlt_prev]
        exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
      refine h1.trans ?_
      refine (ihm s hs_le _ bit).trans ?_
      exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl

private lemma pow2ChainCircuit_eval_hom {M : Type*} [Monoid M]
    (init sq : BoolCircuit) (w : ℕ)
    (hinit : init.numOutputs = w) (hsqIn : sq.numInputs = 2 * w)
    (hsqOut : sq.numOutputs = w)
    (inv : (Fin w → Bool) → M)
    (h_sq : ∀ v : Fin (2 * w) → Bool,
      inv (fun o : Fin w => sq.eval (fun i => v ⟨i.1, Nat.lt_of_lt_of_eq i.2 hsqIn⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.isLt hsqOut.symm⟩) =
      inv (fun i : Fin w => v ⟨i.1, by omega⟩) *
        inv (fun i : Fin w => v ⟨w + i.1, by omega⟩))
    (L : ℕ) (s : Fin (L + 1))
    (x : Fin (pow2ChainCircuit init sq w hinit hsqIn hsqOut L).numInputs → Bool) :
    inv (fun bit : Fin w =>
      (pow2ChainCircuit init sq w hinit hsqIn hsqOut L).eval x
        ⟨s.1 * w + bit.1, by
          rw [pow2ChainCircuit_numOutputs]
          exact mul_add_lt_mul_left s.isLt bit.isLt⟩) =
    (inv (fun bit : Fin w =>
      init.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (pow2ChainCircuit_numInputs init sq w hinit hsqIn hsqOut L).symm⟩)
        ⟨bit.1, Nat.lt_of_lt_of_eq bit.isLt hinit.symm⟩)) ^ (2 ^ s.1) := by
  let xInit : Fin init.numInputs → Bool := fun i =>
    x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (pow2ChainCircuit_numInputs init sq w hinit hsqIn hsqOut L).symm⟩
  have hpref : (fun bit : Fin w =>
      (pow2ChainCircuit init sq w hinit hsqIn hsqOut L).eval x
        ⟨s.1 * w + bit.1, by
          rw [pow2ChainCircuit_numOutputs]
          exact mul_add_lt_mul_left s.isLt bit.isLt⟩) =
      fun bit : Fin w =>
        (pow2ChainCircuit init sq w hinit hsqIn hsqOut s.1).eval
          (fun i => xInit ⟨i.1, Nat.lt_of_lt_of_eq i.2 (pow2ChainCircuit_numInputs init sq w hinit hsqIn hsqOut s.1)⟩)
          ⟨s.1 * w + bit.1, by
            rw [pow2ChainCircuit_numOutputs]
            exact mul_add_lt_mul_left (Nat.lt_succ_self s.1) bit.isLt⟩ := by
    funext bit
    refine (pow2ChainCircuit_eval_prefix init sq w hinit hsqIn hsqOut L s.1 (Nat.le_of_lt_succ s.isLt) x bit).trans ?_
    exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
  rw [hpref]
  have hmain : ∀ k : ℕ,
      inv (fun bit : Fin w =>
        (pow2ChainCircuit init sq w hinit hsqIn hsqOut k).eval
          (fun i => xInit ⟨i.1, Nat.lt_of_lt_of_eq i.2 (pow2ChainCircuit_numInputs init sq w hinit hsqIn hsqOut k)⟩)
          ⟨k * w + bit.1, by
            rw [pow2ChainCircuit_numOutputs]
            exact mul_add_lt_mul_left (Nat.lt_succ_self k) bit.isLt⟩) =
      (inv (fun bit : Fin w =>
        init.eval xInit ⟨bit.1, Nat.lt_of_lt_of_eq bit.isLt hinit.symm⟩)) ^ (2 ^ k) := by
    intro k
    induction k with
    | zero =>
      have h0 : pow2ChainCircuit init sq w hinit hsqIn hsqOut 0 = init := rfl
      have hvec : (fun bit : Fin w =>
          (pow2ChainCircuit init sq w hinit hsqIn hsqOut 0).eval
            (fun i => xInit ⟨i.1, Nat.lt_of_lt_of_eq i.2 (pow2ChainCircuit_numInputs init sq w hinit hsqIn hsqOut 0)⟩)
            ⟨0 * w + bit.1, by
              rw [pow2ChainCircuit_numOutputs]
              exact mul_add_lt_mul_left (Nat.lt_succ_self 0) bit.isLt⟩) =
          fun bit : Fin w => init.eval xInit ⟨bit.1, Nat.lt_of_lt_of_eq bit.isLt hinit.symm⟩ := by
        funext bit
        exact arithmeticCircuit_eval_congr h0 _ _ (fun _ _ _ => rfl) _ _ (by simp)
      rw [hvec, pow_zero, pow_one]
    | succ m ihm =>
      let prev := pow2ChainCircuit init sq w hinit hsqIn hsqOut m
      let nextSq := composeCircuit prev sq fun i =>
        let loc := if i.1 < w then i.1 else i.1 - w
        Sum.inr ⟨m * w + loc, by
          have hi : i.1 < 2 * w := Nat.lt_of_lt_of_eq i.2 hsqIn
          have hloc : loc < w := by dsimp only [loc]; split_ifs <;> omega
          rw [pow2ChainCircuit_numOutputs]; nlinarith⟩
      have heq_step : pow2ChainCircuit init sq w hinit hsqIn hsqOut (m + 1) =
          shareParCircuit prev nextSq (composeCircuit_numInputs _ _ _).symm := rfl
      have hprev_in : prev.numInputs = init.numInputs := pow2ChainCircuit_numInputs init sq w hinit hsqIn hsqOut m
      have hprev_out : prev.numOutputs = (m + 1) * w := pow2ChainCircuit_numOutputs init sq w hinit hsqIn hsqOut m
      let vPrev : Fin w → Bool := fun bit =>
        prev.eval (fun i => xInit ⟨i.1, Nat.lt_of_lt_of_eq i.2 hprev_in⟩)
          ⟨m * w + bit.1, by rw [hprev_out]; exact mul_add_lt_mul_left (Nat.lt_succ_self m) bit.isLt⟩
      let vPair : Fin (2 * w) → Bool := fun i =>
        if hi : i.1 < w then vPrev ⟨i.1, hi⟩ else vPrev ⟨i.1 - w, by omega⟩
      have hstep : (fun bit : Fin w =>
          (pow2ChainCircuit init sq w hinit hsqIn hsqOut (m + 1)).eval
            (fun i => xInit ⟨i.1, Nat.lt_of_lt_of_eq i.2 (pow2ChainCircuit_numInputs init sq w hinit hsqIn hsqOut (m + 1))⟩)
            ⟨(m + 1) * w + bit.1, by
              rw [pow2ChainCircuit_numOutputs]
              exact mul_add_lt_mul_left (Nat.lt_succ_self (m + 1)) bit.isLt⟩) =
          fun bit : Fin w =>
            sq.eval (fun i => vPair ⟨i.1, Nat.lt_of_lt_of_eq i.2 hsqIn⟩)
              ⟨bit.1, Nat.lt_of_lt_of_eq bit.isLt hsqOut.symm⟩ := by
        funext bit
        have hnot : ¬ (m + 1) * w + bit.1 < prev.numOutputs := by rw [hprev_out]; omega
        have h1 : (pow2ChainCircuit init sq w hinit hsqIn hsqOut (m + 1)).eval
            (fun i => xInit ⟨i.1, Nat.lt_of_lt_of_eq i.2 (pow2ChainCircuit_numInputs init sq w hinit hsqIn hsqOut (m + 1))⟩)
            ⟨(m + 1) * w + bit.1, by
              rw [pow2ChainCircuit_numOutputs]
              exact mul_add_lt_mul_left (Nat.lt_succ_self (m + 1)) bit.isLt⟩ =
            (shareParCircuit prev nextSq (composeCircuit_numInputs _ _ _).symm).eval
              (fun i => xInit ⟨i.1, Nat.lt_of_lt_of_eq i.2 ((shareParCircuit_numInputs prev nextSq _).trans hprev_in)⟩)
              ⟨(m + 1) * w + bit.1, by
                rw [shareParCircuit_numOutputs, hprev_out, composeCircuit_numOutputs, hsqOut]
                exact Nat.add_lt_add_left bit.isLt _⟩ :=
          arithmeticCircuit_eval_congr heq_step _ _ (fun _ _ _ => rfl) _ _ rfl
        refine h1.trans ((shareParCircuit_eval prev nextSq _ _ _).trans ?_)
        rw [dif_neg hnot]
        have hsub : (m + 1) * w + bit.1 - prev.numOutputs = bit.1 := by rw [hprev_out]; omega
        refine (arithmeticCircuit_eval_congr rfl _
          (fun i => xInit ⟨i.1, Nat.lt_of_lt_of_eq i.2 ((composeCircuit_numInputs _ _ _).trans hprev_in)⟩)
          (fun _ _ _ => rfl) _ ⟨bit.1, by rw [composeCircuit_numOutputs, hsqOut]; exact bit.isLt⟩ hsub).trans ?_
        refine (composeCircuit_eval prev sq _ _ _).trans ?_
        refine arithmeticCircuit_eval_congr rfl _ _ (fun i hi _ => ?_) _ _ rfl
        dsimp only
        have hi2w : i < 2 * w := Nat.lt_of_lt_of_eq hi hsqIn
        by_cases hiw : i < w
        · simp only [hiw, ↓reduceIte]
          dsimp only [vPair, vPrev]; rw [dif_pos hiw]
          exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
        · simp only [hiw, ↓reduceIte]
          dsimp only [vPair, vPrev]; rw [dif_neg hiw]
          exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
      rw [hstep, h_sq vPair]
      have hl : (fun i : Fin w => vPair ⟨i.1, by omega⟩) = vPrev := by
        funext i; dsimp only [vPair]; rw [dif_pos i.isLt]
      have hr : (fun i : Fin w => vPair ⟨w + i.1, by omega⟩) = vPrev := by
        funext i; dsimp only [vPair]
        have hnot : ¬ w + i.1 < w := by omega
        rw [dif_neg hnot]
        congr 1; ext; dsimp; omega
      rw [hl, hr, ihm, ← pow_add, ← two_mul, ← pow_succ']
  exact hmain s.1

private lemma pow2ChainCircuit_size (init sq : BoolCircuit) (w : ℕ)
    (hinit : init.numOutputs = w) (hsqIn : sq.numInputs = 2 * w)
    (hsqOut : sq.numOutputs = w) (L : ℕ) :
    (pow2ChainCircuit init sq w hinit hsqIn hsqOut L).size ≤ 2 ^ L * (init.size + sq.size) := by
  change (pow2ChainCircuit init sq w hinit hsqIn hsqOut L).numGates ≤ 2 ^ L * (init.numGates + sq.numGates)
  rw [p2GatesAux_numGates]
  have h := p2GatesAux_add_le init.numGates sq.numGates L
  omega

private lemma signExt_bitsToInt_eq {b w : ℕ} (hb : 1 ≤ b) (hbw : b ≤ w) (v : Fin b → Bool) :
    bitsToInt (fun i : Fin w =>
      if h : i.1 < b then v ⟨i.1, h⟩ else v ⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩) =
      bitsToInt v := by
  let ext : Fin w → Bool := fun i =>
    if h : i.1 < b then v ⟨i.1, h⟩ else v ⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩
  have hmodw := bitsToInt_emod_eq_bitsToNat (by omega : 0 < w) ext
  have hzw : ((bitsToInt ext : ℤ) : ZMod (2 ^ w)) = (bitsToNat ext : ZMod (2 ^ w)) := by
    rw [← Int.cast_natCast (bitsToNat ext)]
    exact (ZMod.intCast_eq_intCast_iff (bitsToInt ext) (bitsToNat ext : ℤ) (2 ^ w)).mpr
      (by push_cast [Int.ModEq]; rw [hmodw, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast bitsToNat_lt_two_pow ext)])
  have hmodv := signExt_bitsToNat_zmod hb hbw v
  have hz_eq : ((bitsToInt ext : ℤ) : ZMod (2 ^ w)) = ((bitsToInt v : ℤ) : ZMod (2 ^ w)) := by
    rw [hzw]; exact hmodv
  have heq_mod : bitsToInt ext % (2 ^ w : ℤ) = bitsToInt v % (2 ^ w : ℤ) :=
    (ZMod.intCast_eq_intCast_iff _ _ (2 ^ w)).mp hz_eq
  have hbd_ext := bitsToInt_bounds (by omega : 0 < w) ext
  have hbd_v := bitsToInt_bounds (by omega : 0 < b) v
  have hpow : (2 ^ (b - 1) : ℤ) ≤ (2 ^ (w - 1) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
  exact int_eq_of_bounds_of_emod_eq (by positivity : (0 : ℤ) < 2 ^ (w - 1)) hbd_ext.1 hbd_ext.2
    (le_trans (neg_le_neg hpow) hbd_v.1) (lt_of_lt_of_le hbd_v.2 hpow)
    (by rw [← pow_succ', show w - 1 + 1 = w by omega]; exact heq_mod)

lemma intMatMulCircuit_eval (r c k b : ℕ)
    (A : Matrix (Fin r) (Fin k) ℤ) (B : Matrix (Fin k) (Fin c) ℤ)
    (x : Fin ((r * k + k * c) * b) → Bool) (hb : 2 ≤ b)
    (hA : ∀ i j, bitsToInt (fun bit : Fin b => x ⟨(i.1 * k + j.1) * b + bit.1,
      lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2)
        (Nat.mul_le_mul_right b (Nat.le_add_right _ _))⟩) = A i j)
    (hB : ∀ i j, bitsToInt (fun bit : Fin b => x ⟨r * k * b + (i.1 * c + j.1) * b + bit.1, by
      have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2
      calc r * k * b + (i.1 * c + j.1) * b + bit.1
          = r * k * b + ((i.1 * c + j.1) * b + bit.1) := by ring
        _ < r * k * b + (k * c) * b := Nat.add_lt_add_left h1 _
        _ = (r * k + k * c) * b := by ring⟩) = B i j) :
    let wOut := 2 * b + Nat.log 2 (k + 1) + 2
    ∀ i j, bitsToInt (fun bit : Fin wOut =>
      (intMatMulCircuit r c k b).eval (fun t => x ⟨t.1, Nat.lt_of_lt_of_eq t.2 (intMatMulCircuit_numInputs r c k b)⟩)
        ⟨(i.1 * c + j.1) * wOut + bit.1, by
          simp only [intMatMulCircuit_numOutputs]
          exact mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩) = (A * B) i j := by
  intro wOut i j
  have hc : 0 < c := Nat.pos_of_ne_zero (fun hc0 => by subst hc0; exact Fin.elim0 j)
  let ni := (r * k + k * c) * b
  let rc : Fin (r * c) := ⟨i.1 * c + j.1, mul_add_lt_mul_left i.isLt j.isLt⟩
  have hrc_div : rc.1 / c = i.1 := by
    dsimp only [rc]; rw [mul_comm i.1 c, Nat.mul_add_div hc, Nat.div_eq_of_lt j.isLt, add_zero]
  have hrc_mod : rc.1 % c = j.1 := by
    dsimp only [rc]; rw [mul_comm i.1 c, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  let pairMap (t : Fin k) (bit : Fin (2 * b)) : Fin ni :=
    if hbit : bit.1 < b then
      ⟨(i.1 * k + t.1) * b + bit.1,
        Nat.lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left i.isLt t.isLt) hbit)
          (Nat.mul_le_mul_right b (Nat.le_add_right _ _))⟩
    else
      ⟨r * k * b + (t.1 * c + j.1) * b + (bit.1 - b), by
        have hbit_lt : bit.1 < 2 * b := bit.2
        have hlt : bit.1 - b < b := by omega
        simpa [ni, add_mul, add_assoc] using
          Nat.add_lt_add_left (mul_add_lt_mul_left (mul_add_lt_mul_left t.isLt j.isLt) hlt) (r * k * b)⟩
  let pairFn (t : Fin k) : BoolCircuit :=
    wirePermCircuit ni (2 * b) (pairMap t)
  let prodFn (t : Fin k) : BoolCircuit :=
    composeCircuit (pairFn t) (mulCircuit b) (fun u => Sum.inr ⟨u.1, by
      have hu : u.1 < 2 * b := Nat.lt_of_lt_of_eq u.2 (mulCircuit_numInputs b)
      dsimp only [pairFn]; rw [wirePermCircuit_numOutputs]; exact hu⟩)
  let prods : BoolCircuit := shareParArrayCircuit ni (2 * b) k prodFn
    (fun _ => by dsimp only [prodFn, pairFn]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs])
    (fun _ => by dsimp only [prodFn]; rw [composeCircuit_numOutputs, mulCircuit_numOutputs])
  let dotC : BoolCircuit := composeCircuit prods (iterAddCircuit k (2 * b))
    (fun u => Sum.inr ⟨u.1, by
      have hu : u.1 < k * (2 * b) := Nat.lt_of_lt_of_eq u.2 (iterAddCircuit_numInputs k (2 * b))
      dsimp only [prods]; rw [shareParArrayCircuit_numOutputs]; exact hu⟩)
  have hdot_in : dotC.numInputs = ni := by
    dsimp only [dotC, prods]; rw [composeCircuit_numInputs, shareParArrayCircuit_numInputs]
  have hdot_out : dotC.numOutputs = wOut := by
    dsimp only [dotC]; rw [composeCircuit_numOutputs, iterAddCircuit_numOutputs]
  let outVec : Fin wOut → Bool := fun bit =>
    dotC.eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 hdot_in⟩)
      ⟨bit.1, Nat.lt_of_lt_of_eq bit.isLt hdot_out.symm⟩
  have heq_out : (fun bit : Fin wOut =>
      (intMatMulCircuit r c k b).eval (fun t => x ⟨t.1, Nat.lt_of_lt_of_eq t.2 (intMatMulCircuit_numInputs r c k b)⟩)
        ⟨(i.1 * c + j.1) * wOut + bit.1, by
          simp only [intMatMulCircuit_numOutputs]
          exact mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩) = outVec := by
    funext bit
    refine (arithmeticCircuit_eval_congr (rfl : intMatMulCircuit r c k b = intMatMulCircuit r c k b) _
      (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (intMatMulCircuit_numInputs r c k b)⟩)
      (fun _ _ _ => rfl) _ _ rfl).trans ?_
    dsimp only [intMatMulCircuit]
    refine (shareParArrayCircuit_eval ni wOut (r * c) _ _ _ _ _).trans ?_
    have hdiv : ((i.1 * c + j.1) * wOut + bit.1) / wOut = i.1 * c + j.1 := by
      rw [mul_comm (i.1 * c + j.1) wOut, Nat.mul_add_div (by omega), Nat.div_eq_of_lt bit.isLt, add_zero]
    have hmod : ((i.1 * c + j.1) * wOut + bit.1) % wOut = bit.1 := by
      rw [mul_comm (i.1 * c + j.1) wOut, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.isLt]
    have hidx_eq : (⟨((i.1 * c + j.1) * wOut + bit.1) / wOut, by
        have hlt := mul_add_lt_mul_left (mul_add_lt_mul_left i.isLt j.isLt) bit.isLt
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm wOut (r * c)]; exact hlt)⟩ : Fin (r * c)) = rc := by
      ext; exact hdiv
    have hdot_congr : ∀ t : Fin k,
        (composeCircuit
          (wirePermCircuit ni (2 * b) fun b0 =>
            if hbit : b0.1 < b then
              ⟨((rc.1 / c) * k + t.1) * b + b0.1,
                lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left (by rw [hrc_div]; exact i.isLt) t.isLt) hbit)
                  (Nat.mul_le_mul_right b (Nat.le_add_right _ _))⟩
            else
              ⟨r * k * b + (t.1 * c + (rc.1 % c)) * b + (b0.1 - b), by
                have hlt : b0.1 - b < b := by have := b0.isLt; omega
                simpa [ni, add_mul, add_assoc] using
                  Nat.add_lt_add_left (mul_add_lt_mul_left (mul_add_lt_mul_left t.isLt (by rw [hrc_mod]; exact j.isLt)) hlt) (r * k * b)⟩)
          (mulCircuit b) (fun u => Sum.inr ⟨u.1, Nat.lt_of_lt_of_eq u.2
            (by rw [mulCircuit_numInputs, wirePermCircuit_numOutputs])⟩)) = prodFn t := by
      intro t
      dsimp only [prodFn]
      congr 1
      · refine wirePermArithmeticCircuit_congr rfl fun idx h1 h2 => ?_
        dsimp only [pairMap]
        by_cases hlt : idx < b
        · simp only [hlt, ↓reduceDIte]; congr 1; simp only [hrc_div]
        · simp only [hlt, ↓reduceDIte]; congr 1; simp only [hrc_mod]
    refine (arithmeticCircuit_eval_congr (by
        rw [hidx_eq]
        dsimp only [dotC, prods]
        exact composeArithmeticCircuit_congr_eq
          (shareParArrayArithmeticCircuit_congr ni (2 * b) k _ prodFn _ _ _ _ hdot_congr)
          rfl (fun _ => rfl)) _
      (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 hdot_in⟩)
      (fun _ _ _ => rfl) _ ⟨bit.1, Nat.lt_of_lt_of_eq bit.isLt hdot_out.symm⟩ hmod).trans rfl
  rw [heq_out]
  let prodsOut : Fin (k * (2 * b)) → Bool := fun idx =>
    prods.eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by dsimp only [prods]; rw [shareParArrayCircuit_numInputs])⟩)
      ⟨idx.1, Nat.lt_of_lt_of_eq idx.isLt (by dsimp only [prods]; rw [shareParArrayCircuit_numOutputs])⟩
  have hout_add : bitsToInt outVec = bitsToInt ((iterAddCircuit k (2 * b)).eval
      (fun u => prodsOut ⟨u.1, Nat.lt_of_lt_of_eq u.2 (iterAddCircuit_numInputs k (2 * b))⟩)) := by
    refine bitsToInt_congr (iterAddCircuit_numOutputs k (2 * b)).symm _ _ fun bit h1 _ => ?_
    dsimp only [outVec, dotC]
    refine (composeCircuit_eval prods (iterAddCircuit k (2 * b)) _ _ _).trans ?_
    exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
  rw [hout_add, iterAddCircuit_correct_and_uniform.1 k (2 * b) prodsOut (by omega : 1 ≤ 2 * b)]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  let pairOut : Fin (2 * b) → Bool := fun bit =>
    (pairFn t).eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (wirePermCircuit_numInputs ni (2 * b) _)⟩)
      ⟨bit.1, Nat.lt_of_lt_of_eq bit.isLt (wirePermCircuit_numOutputs ni (2 * b) _).symm⟩
  have hpair_eval : ∀ bit : Fin (2 * b), pairOut bit =
      if hbit : bit.1 < b then
        x ⟨(i.1 * k + t.1) * b + bit.1,
          Nat.lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left i.isLt t.isLt) hbit)
            (Nat.mul_le_mul_right b (Nat.le_add_right _ _))⟩
      else
        x ⟨r * k * b + (t.1 * c + j.1) * b + (bit.1 - b), by
          have hlt : bit.1 - b < b := by have := bit.isLt; omega
          simpa [ni, add_mul, add_assoc] using
            Nat.add_lt_add_left (mul_add_lt_mul_left (mul_add_lt_mul_left t.isLt j.isLt) hlt) (r * k * b)⟩ := by
    intro bit
    dsimp only [pairOut, pairFn]
    refine (wirePermCircuit_eval_fin ni (2 * b) (pairMap t) _ bit).trans ?_
    dsimp only [pairMap]
    split_ifs <;> rfl
  have hslice_mul : bitsToInt (fun bit : Fin (2 * b) => prodsOut ⟨t.1 * (2 * b) + bit.1, mul_add_lt_mul_left t.isLt bit.isLt⟩) =
      bitsToInt ((mulCircuit b).eval (fun u => pairOut ⟨u.1, Nat.lt_of_lt_of_eq u.2 (mulCircuit_numInputs b)⟩)) := by
    refine bitsToInt_congr (mulCircuit_numOutputs b).symm _ _ fun bit h1 _ => ?_
    dsimp only [prodsOut, prods]
    refine (shareParArrayCircuit_eval ni (2 * b) k prodFn _ _ _ _).trans ?_
    have hdiv : (t.1 * (2 * b) + bit) / (2 * b) = t.1 := by
      rw [mul_comm t.1 (2 * b), Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1, add_zero]
    have hmod : (t.1 * (2 * b) + bit) % (2 * b) = bit := by
      rw [mul_comm t.1 (2 * b), Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
    have hidx_eq : (⟨(t.1 * (2 * b) + bit) / (2 * b),
        Nat.div_lt_of_lt_mul (by rw [mul_comm (2 * b) k]; exact mul_add_lt_mul_left t.isLt h1)⟩ : Fin k) = t := by
      ext; exact hdiv
    have hprod_eq : prodFn ⟨(t.1 * (2 * b) + bit) / (2 * b),
        Nat.div_lt_of_lt_mul (by rw [mul_comm (2 * b) k]; exact mul_add_lt_mul_left t.isLt h1)⟩ = prodFn t :=
      congrArg prodFn hidx_eq
    refine (arithmeticCircuit_eval_congr hprod_eq _
      (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by dsimp only [prodFn, pairFn]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs])⟩)
      (fun _ _ _ => rfl) _ ⟨bit, by dsimp only [prodFn]; rw [composeCircuit_numOutputs, mulCircuit_numOutputs]; exact h1⟩ hmod).trans ?_
    dsimp only [prodFn]
    refine (composeCircuit_eval (pairFn t) (mulCircuit b) _ _ _).trans ?_
    exact arithmeticCircuit_eval_congr rfl _ _ (fun u hu _ => by
      dsimp only
      exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl) _ _ rfl
  rw [hslice_mul, mulCircuit_correct_and_uniform.1 b pairOut hb]
  have ha_eq : (fun u : Fin b => pairOut ⟨u.1, by omega⟩) =
      fun u : Fin b => x ⟨(i.1 * k + t.1) * b + u.1,
        lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left i.2 t.2) u.2)
          (Nat.mul_le_mul_right b (Nat.le_add_right _ _))⟩ := by
    funext u; rw [hpair_eval ⟨u.1, by omega⟩, dif_pos u.isLt]
  have hb_eq : (fun u : Fin b => pairOut ⟨b + u.1, by omega⟩) =
      fun u : Fin b => x ⟨r * k * b + (t.1 * c + j.1) * b + u.1, by
        have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left t.2 j.2) u.2
        calc r * k * b + (t.1 * c + j.1) * b + u.1
            = r * k * b + ((t.1 * c + j.1) * b + u.1) := by ring
          _ < r * k * b + (k * c) * b := Nat.add_lt_add_left h1 _
          _ = (r * k + k * c) * b := by ring⟩ := by
    funext u; rw [hpair_eval ⟨b + u.1, by omega⟩, dif_neg (by omega : ¬ b + u.1 < b)]
    congr 1; ext; dsimp; omega
  rw [ha_eq, hb_eq, hA i t, hB t j]

lemma intMatMulCircuit_size :
    ∃ p : Polynomial ℕ, ∀ r c k b, (intMatMulCircuit r c k b).size ≤ p.eval (r + c + k + b) := by
  obtain ⟨p_mul, hp_mul⟩ := mulCircuit_correct_and_uniform.2.2.1
  obtain ⟨p_add, hp_add⟩ := iterAddCircuit_correct_and_uniform.2.2.1
  let P : Polynomial ℕ :=
    (Polynomial.X ^ 2) * (Polynomial.X * (Polynomial.C 2 * Polynomial.X + p_mul.comp Polynomial.X + 1) +
      p_add.comp (Polynomial.C 3 * Polynomial.X) + 1)
  refine ⟨P, fun r c k b => ?_⟩
  let M := r + c + k + b
  have hr : r ≤ M := by omega
  have hc : c ≤ M := by omega
  have hk : k ≤ M := by omega
  have hb : b ≤ M := by omega
  have hrc : r * c ≤ M ^ 2 := by nlinarith
  have hm_le : (mulCircuit b).size ≤ p_mul.eval M :=
    le_trans (hp_mul b) (nat_poly_eval_mono p_mul hb)
  have ha_le : (iterAddCircuit k (2 * b)).size ≤ p_add.eval (3 * M) :=
    le_trans (hp_add k (2 * b)) (nat_poly_eval_mono p_add (by omega))
  dsimp only [intMatMulCircuit]
  refine le_trans (shareParArrayCircuit_size_le _ _ (r * c) _ _ _
    (M * (2 * M + p_mul.eval M + 1) + p_add.eval (3 * M)) fun rc => ?_) ?_
  · rw [composeCircuit_size]
    refine Nat.add_le_add ?_ ha_le
    refine le_trans (shareParArrayCircuit_size_le _ _ k _ _ _ (2 * M + p_mul.eval M) fun t => ?_) ?_
    · rw [composeCircuit_size, wirePermCircuit_size]; omega
    · exact Nat.mul_le_mul_right _ hk
  · dsimp only [P]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_one]
    exact Nat.mul_le_mul hrc (Nat.add_le_add_right le_rfl 1)

lemma intMatMulCircuit_circuitDepth :
    ∃ d : ℕ, ∀ r c k b, (intMatMulCircuit r c k b).circuitDepth ≤ d * Nat.log 2 (k + b + 2) := by
  obtain ⟨cm, hcm⟩ := mulCircuit_correct_and_uniform.2.2.2
  obtain ⟨ca, hca⟩ := iterAddCircuit_correct_and_uniform.2.2.2
  refine ⟨cm + 2 * ca + 4, fun r c k b => ?_⟩
  dsimp only [intMatMulCircuit]
  refine shareParArrayCircuit_circuitDepth_le _ _ _ _ _ _ ((cm + 2 * ca + 4) * Nat.log 2 (k + b + 2)) fun rc => ?_
  refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
  refine le_trans (Nat.add_le_add (Nat.add_le_add_right
    (shareParArrayCircuit_circuitDepth_le _ _ k _ _ _ (cm * Nat.log 2 (b + 2) + 1) fun t => ?_) 1)
    (hca k (2 * b))) ?_
  · refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    rw [wirePermCircuit_circuitDepth]
    have := hcm b; omega
  · have hlog1 : Nat.log 2 (b + 2) ≤ Nat.log 2 (k + b + 2) := Nat.log_mono_right (by omega)
    have hlog_ge : 1 ≤ Nat.log 2 (k + b + 2) := Nat.log_pos (by norm_num) (by omega)
    have hlog2 : Nat.log 2 (k + 2 * b + 2) ≤ 2 * Nat.log 2 (k + b + 2) := by
      have hlt_pow : k + 2 * b + 2 < 2 ^ (Nat.log 2 (k + b + 2) + 2) := by
        have h2 := Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (k + b + 2)) (by norm_num : 0 < 2)
        calc k + 2 * b + 2 ≤ 2 * (k + b + 2) := by omega
          _ < 2 * 2 ^ (Nat.log 2 (k + b + 2) + 1) := h2
          _ = 2 ^ (Nat.log 2 (k + b + 2) + 2) := by rw [mul_comm, ← pow_succ]
      have hlog_le : Nat.log 2 (k + 2 * b + 2) ≤ Nat.log 2 (k + b + 2) + 1 := by
        by_contra hgt
        have h1 : Nat.log 2 (k + b + 2) + 2 ≤ Nat.log 2 (k + 2 * b + 2) := by omega
        have h2 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h1
        have h3 := Nat.pow_log_le_self 2 (by omega : k + 2 * b + 2 ≠ 0)
        omega
      omega
    have hm_le := Nat.mul_le_mul_left cm hlog1
    have ha_le := Nat.mul_le_mul_left ca hlog2
    nlinarith

private lemma wirePermCircuit_congr_all {ni₁ ni₂ no₁ no₂ : ℕ}
    (hni : ni₁ = ni₂) (hno : no₁ = no₂)
    {f₁ : Fin no₁ → Fin ni₁} {f₂ : Fin no₂ → Fin ni₂}
    (hf : ∀ (k : ℕ) (h₁ : k < no₁) (h₂ : k < no₂), (f₁ ⟨k, h₁⟩).1 = (f₂ ⟨k, h₂⟩).1) :
    wirePermCircuit ni₁ no₁ f₁ = wirePermCircuit ni₂ no₂ f₂ := by
  subst hni; subst hno
  congr 1; funext k
  exact Fin.ext (hf k.1 k.2 k.2)

private lemma shareParArrayCircuit_congr_all {ni1 ni2 ho1 ho2 k1 k2 : ℕ}
    (hni : ni1 = ni2) (hho : ho1 = ho2) (hk : k1 = k2)
    {f1 : Fin k1 → BoolCircuit} {f2 : Fin k2 → BoolCircuit}
    {hi1 : ∀ i, (f1 i).numInputs = ni1} {ho1' : ∀ i, (f1 i).numOutputs = ho1}
    {hi2 : ∀ i, (f2 i).numInputs = ni2} {ho2' : ∀ i, (f2 i).numOutputs = ho2}
    (hf : ∀ i1 i2, i1.1 = i2.1 → f1 i1 = f2 i2) :
    shareParArrayCircuit ni1 ho1 k1 f1 hi1 ho1' = shareParArrayCircuit ni2 ho2 k2 f2 hi2 ho2' := by
  subst hni; subst hho; subst hk
  exact shareParArrayArithmeticCircuit_congr ni1 ho1 k1 f1 f2 hi1 ho1' hi2 ho2' (fun i => hf i i rfl)

lemma intMatMulCircuit_hasParamDirectGen_param {m : ℕ}
    (r c k b : ℕ → (Fin m → ℕ) → ℕ)
    (hr : IsLogspaceComputableFn m r) (hc : IsLogspaceComputableFn m c)
    (hk : IsLogspaceComputableFn m k) (hb : IsLogspaceComputableFn m b) :
    HasParamDirectCircuitGen m (fun n p => intMatMulCircuit (r n p) (c n p) (k n p) (b n p)) := by
  let cl := isLogspaceComputableFn_closure
  let wDotFn : ℕ → (Fin m → ℕ) → ℕ := fun n p => 2 * b n p + Nat.log 2 (k n p + 1) + 2
  let niFn : ℕ → (Fin m → ℕ) → ℕ := fun n p => (r n p * k n p + k n p * c n p) * b n p
  let rcCnt : ℕ → (Fin m → ℕ) → ℕ := fun n p => r n p * c n p
  have hwDot : IsLogspaceComputableFn m wDotFn :=
    cl.2.2.2.1 m _ _ (cl.2.2.2.1 m _ _ (cl.2.2.2.2.2.1 m _ _ (cl.1 m 2) hb)
      (cl.2.2.2.2.2.2.2.2.1 m _ (cl.2.2.2.1 m _ _ hk (cl.1 m 1)))) (cl.1 m 2)
  have hni : IsLogspaceComputableFn m niFn :=
    cl.2.2.2.2.2.1 m _ _ (cl.2.2.2.1 m _ _ (cl.2.2.2.2.2.1 m _ _ hr hk) (cl.2.2.2.2.2.1 m _ _ hk hc)) hb
  have hrcCnt : IsLogspaceComputableFn m rcCnt := cl.2.2.2.2.2.1 m _ _ hr hc
  have hb2 : IsLogspaceComputableFn m (fun n p => 2 * b n p) := cl.2.2.2.2.2.1 m _ _ (cl.1 m 2) hb
  let r' : ℕ → (Fin (m + 2) → ℕ) → ℕ := fun n a => r n fun i => a i.castSucc.castSucc
  let c' : ℕ → (Fin (m + 2) → ℕ) → ℕ := fun n a => c n fun i => a i.castSucc.castSucc
  let k' : ℕ → (Fin (m + 2) → ℕ) → ℕ := fun n a => k n fun i => a i.castSucc.castSucc
  let b' : ℕ → (Fin (m + 2) → ℕ) → ℕ := fun n a => b n fun i => a i.castSucc.castSucc
  let rNZ' : ℕ → (Fin (m + 2) → ℕ) → ℕ := fun n a => if r' n a = 0 then 1 else r' n a
  let cNZ' : ℕ → (Fin (m + 2) → ℕ) → ℕ := fun n a => if c' n a = 0 then 1 else c' n a
  let kNZ' : ℕ → (Fin (m + 2) → ℕ) → ℕ := fun n a => if k' n a = 0 then 1 else k' n a
  let niNZ' : ℕ → (Fin (m + 2) → ℕ) → ℕ := fun n a => (rNZ' n a * kNZ' n a + kNZ' n a * cNZ' n a) * b' n a
  have hr' : IsLogspaceComputableFn (m + 2) r' := isLogspaceComputableFn_weakenLast (isLogspaceComputableFn_weakenLast hr)
  have hc' : IsLogspaceComputableFn (m + 2) c' := isLogspaceComputableFn_weakenLast (isLogspaceComputableFn_weakenLast hc)
  have hk' : IsLogspaceComputableFn (m + 2) k' := isLogspaceComputableFn_weakenLast (isLogspaceComputableFn_weakenLast hk)
  have hb' : IsLogspaceComputableFn (m + 2) b' := isLogspaceComputableFn_weakenLast (isLogspaceComputableFn_weakenLast hb)
  have hrNZ' : IsLogspaceComputableFn (m + 2) rNZ' := ifEqI_loc hr' (cl.1 (m + 2) 0) (cl.1 (m + 2) 1) hr'
  have hcNZ' : IsLogspaceComputableFn (m + 2) cNZ' := ifEqI_loc hc' (cl.1 (m + 2) 0) (cl.1 (m + 2) 1) hc'
  have hkNZ' : IsLogspaceComputableFn (m + 2) kNZ' := ifEqI_loc hk' (cl.1 (m + 2) 0) (cl.1 (m + 2) 1) hk'
  have hrNZ'_pos : ∀ n a, 0 < rNZ' n a := fun n a => by dsimp only [rNZ']; split_ifs <;> omega
  have hcNZ'_pos : ∀ n a, 0 < cNZ' n a := fun n a => by dsimp only [cNZ']; split_ifs <;> omega
  have hkNZ'_pos : ∀ n a, 0 < kNZ' n a := fun n a => by dsimp only [kNZ']; split_ifs <;> omega
  have hniNZ' : IsLogspaceComputableFn (m + 2) niNZ' :=
    cl.2.2.2.2.2.1 (m + 2) _ _ (cl.2.2.2.1 (m + 2) _ _ (cl.2.2.2.2.2.1 (m + 2) _ _ hrNZ' hkNZ')
      (cl.2.2.2.2.2.1 (m + 2) _ _ hkNZ' hcNZ')) hb'
  let pairWire (n : ℕ) (a : Fin (m + 2) → ℕ) (bit : Fin (2 * b' n a)) : Fin (niNZ' n a) :=
    let rc := a (Fin.last m).castSucc
    let t := a (Fin.last (m + 1))
    let i := rc / cNZ' n a
    let j := rc % cNZ' n a
    if hok : rc < rNZ' n a * cNZ' n a ∧ t < kNZ' n a then
      have hi : i < rNZ' n a := div_lt_of_lt_mul_left hok.1
      have hj : j < cNZ' n a := Nat.mod_lt _ (hcNZ'_pos n a)
      if hbit : bit.1 < b' n a then
        ⟨(i * kNZ' n a + t) * b' n a + bit.1,
          Nat.lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left hi hok.2) hbit)
            (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩
      else
        ⟨rNZ' n a * kNZ' n a * b' n a + (t * cNZ' n a + j) * b' n a + (bit.1 - b' n a), by
          have hbit_lt : bit.1 < 2 * b' n a := bit.2
          have hlt : bit.1 - b' n a < b' n a := by omega
          simpa [niNZ', add_mul, add_assoc] using
            Nat.add_lt_add_left (mul_add_lt_mul_left (mul_add_lt_mul_left hok.2 hj) hlt)
              (rNZ' n a * kNZ' n a * b' n a)⟩
    else
      ⟨0, by
        have hbpos : 0 < b' n a := by have := bit.2; omega
        have h1 : 0 < rNZ' n a * kNZ' n a + kNZ' n a * cNZ' n a :=
          Nat.add_pos_left (Nat.mul_pos (hrNZ'_pos n a) (hkNZ'_pos n a)) _
        exact Nat.mul_pos h1 hbpos⟩
  let pairNZ : ℕ → (Fin (m + 2) → ℕ) → BoolCircuit := fun n a =>
    wirePermCircuit (niNZ' n a) (2 * b' n a) (pairWire n a)
  have hpairNZ : HasParamDirectCircuitGen (m + 2) pairNZ := by
    refine wirePermCircuit_hasParamDirectGen niNZ' (fun n a => 2 * b' n a) pairWire
      hniNZ' (cl.2.2.2.2.2.1 (m + 2) _ _ (cl.1 (m + 2) 2) hb') ?_
    let b'' : ℕ → (Fin (m + 3) → ℕ) → ℕ := fun n a => b' n fun i => a i.castSucc
    let r'' : ℕ → (Fin (m + 3) → ℕ) → ℕ := fun n a => rNZ' n fun i => a i.castSucc
    let c'' : ℕ → (Fin (m + 3) → ℕ) → ℕ := fun n a => cNZ' n fun i => a i.castSucc
    let k'' : ℕ → (Fin (m + 3) → ℕ) → ℕ := fun n a => kNZ' n fun i => a i.castSucc
    let rc'' : ℕ → (Fin (m + 3) → ℕ) → ℕ := fun _ a => a (Fin.last m).castSucc.castSucc
    let t'' : ℕ → (Fin (m + 3) → ℕ) → ℕ := fun _ a => a (Fin.last (m + 1)).castSucc
    let bit'' : ℕ → (Fin (m + 3) → ℕ) → ℕ := fun _ a => a (Fin.last (m + 2))
    have hb'' := isLogspaceComputableFn_weakenLast hb'
    have hr'' := isLogspaceComputableFn_weakenLast hrNZ'
    have hc'' := isLogspaceComputableFn_weakenLast hcNZ'
    have hk'' := isLogspaceComputableFn_weakenLast hkNZ'
    have hrc'' : IsLogspaceComputableFn (m + 3) rc'' := cl.2.1 (m + 3) (Fin.last m).castSucc.castSucc
    have ht'' : IsLogspaceComputableFn (m + 3) t'' := cl.2.1 (m + 3) (Fin.last (m + 1)).castSucc
    have hbit'' : IsLogspaceComputableFn (m + 3) bit'' := cl.2.1 (m + 3) (Fin.last (m + 2))
    have hc_ne'' : ∀ n a, c'' n a ≠ 0 := fun n a => Nat.ne_of_gt (hcNZ'_pos n (fun i => a i.castSucc))
    let i'' : ℕ → (Fin (m + 3) → ℕ) → ℕ := fun n a => if c'' n a = 0 then 0 else rc'' n a / c'' n a
    let j'' : ℕ → (Fin (m + 3) → ℕ) → ℕ := fun n a => if c'' n a = 0 then 0 else rc'' n a % c'' n a
    have hi'' : IsLogspaceComputableFn (m + 3) i'' := cl.2.2.2.2.2.2.1 (m + 3) _ _ hrc'' hc''
    have hj'' : IsLogspaceComputableFn (m + 3) j'' := cl.2.2.2.2.2.2.2.1 (m + 3) _ _ hrc'' hc''
    have hbr1 : IsLogspaceComputableFn (m + 3) fun n a => (i'' n a * k'' n a + t'' n a) * b'' n a + bit'' n a :=
      cl.2.2.2.1 (m + 3) _ _ (cl.2.2.2.2.2.1 (m + 3) _ _
        (cl.2.2.2.1 (m + 3) _ _ (cl.2.2.2.2.2.1 (m + 3) _ _ hi'' hk'') ht'') hb'') hbit''
    have hbr2 : IsLogspaceComputableFn (m + 3) fun n a =>
        r'' n a * k'' n a * b'' n a + (t'' n a * c'' n a + j'' n a) * b'' n a + (bit'' n a - b'' n a) :=
      cl.2.2.2.1 (m + 3) _ _ (cl.2.2.2.1 (m + 3) _ _
        (cl.2.2.2.2.2.1 (m + 3) _ _ (cl.2.2.2.2.2.1 (m + 3) _ _ hr'' hk'') hb'')
        (cl.2.2.2.2.2.1 (m + 3) _ _ (cl.2.2.2.1 (m + 3) _ _ (cl.2.2.2.2.2.1 (m + 3) _ _ ht'' hc'') hj'') hb''))
        (cl.2.2.2.2.1 (m + 3) _ _ hbit'' hb'')
    have hb2'' : IsLogspaceComputableFn (m + 3) fun n a => 2 * b'' n a :=
      cl.2.2.2.2.2.1 (m + 3) _ _ (cl.1 (m + 3) 2) hb''
    have hrc_lim : IsLogspaceComputableFn (m + 3) fun n a => r'' n a * c'' n a :=
      cl.2.2.2.2.2.1 (m + 3) _ _ hr'' hc''
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtI_loc hbit'' hb2''
        (ifLtI_loc hrc'' hrc_lim (ifLtI_loc ht'' hk'' (ifLtI_loc hbit'' hb'' hbr1 hbr2) (cl.1 (m + 3) 0)) (cl.1 (m + 3) 0))
        (cl.1 (m + 3) 0))
    dsimp only [pairWire, r'', c'', k'', b'', rc'', t'', bit'', i'', j'']
    have hc_ne : cNZ' n (fun i => a i.castSucc) ≠ 0 := hc_ne'' n a
    by_cases hbit_lt : a (Fin.last (m + 2)) < 2 * b' n (fun i => a i.castSucc)
    · rw [dif_pos hbit_lt, if_pos hbit_lt]
      by_cases hrc_ok : a (Fin.last m).castSucc.castSucc < rNZ' n (fun i => a i.castSucc) * cNZ' n (fun i => a i.castSucc)
      · rw [if_pos hrc_ok]
        by_cases ht_ok : a (Fin.last (m + 1)).castSucc < kNZ' n (fun i => a i.castSucc)
        · rw [dif_pos ⟨hrc_ok, ht_ok⟩, if_pos ht_ok]
          simp only [hc_ne, ↓reduceIte]
          by_cases hbit_b : a (Fin.last (m + 2)) < b' n (fun i => a i.castSucc)
          · rw [dif_pos hbit_b, if_pos hbit_b]
          · rw [dif_neg hbit_b, if_neg hbit_b]
        · rw [dif_neg (fun h => ht_ok h.2), if_neg ht_ok]
      · rw [dif_neg (fun h => hrc_ok h.1), if_neg hrc_ok]
    · rw [dif_neg hbit_lt, if_neg hbit_lt]
  let mulB : ℕ → (Fin (m + 2) → ℕ) → BoolCircuit := fun n a => mulCircuit (b' n a)
  have hmulB : HasParamDirectCircuitGen (m + 2) mulB := mulCircuit_hasParamDirectGen_param b' hb'
  let prodNZ : ℕ → (Fin (m + 2) → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (pairNZ n a) (mulB n a) (fun u => Sum.inr ⟨u.1, by
      have hu : u.1 < 2 * b' n a := Nat.lt_of_lt_of_eq u.2 (mulCircuit_numInputs _)
      dsimp only [pairNZ]; rw [wirePermCircuit_numOutputs]; exact hu⟩)
  have hprodNZ : HasParamDirectCircuitGen (m + 2) prodNZ :=
    composeCircuit_inr_id_loc pairNZ mulB hpairNZ hmulB _
  let condProd : ℕ → (Fin (m + 2) → ℕ) → ℕ := fun n a =>
    if a (Fin.last m).castSucc < r' n a * c' n a then
      if a (Fin.last (m + 1)) < k' n a then 1 else 0
    else 0
  have hcondProd : IsLogspaceComputableFn (m + 2) condProd :=
    ifLtI_loc (cl.2.1 (m + 2) (Fin.last m).castSucc) (cl.2.2.2.2.2.1 (m + 2) _ _ hr' hc')
      (ifLtI_loc (cl.2.1 (m + 2) (Fin.last (m + 1))) hk' (cl.1 (m + 2) 1) (cl.1 (m + 2) 0))
      (cl.1 (m + 2) 0)
  let ni'' : ℕ → (Fin (m + 2) → ℕ) → ℕ := fun n a => niFn n fun i => a i.castSucc.castSucc
  have hni'' : IsLogspaceComputableFn (m + 2) ni'' := isLogspaceComputableFn_weakenLast (isLogspaceComputableFn_weakenLast hni)
  let dummyProd : ℕ → (Fin (m + 2) → ℕ) → BoolCircuit := fun n a => constCircuit (ni'' n a) (2 * b' n a) (fun _ => false)
  have hdummyProd : HasParamDirectCircuitGen (m + 2) dummyProd :=
    constCircuit_hasParamDirectGen ni'' (fun n a => 2 * b' n a) (fun _ _ _ => false)
      hni'' (cl.2.2.2.2.2.1 (m + 2) _ _ (cl.1 (m + 2) 2) hb')
      (isLogspaceComputableFn_congr (fun n a => by
        by_cases h : a (Fin.last (m + 2)) < 2 * b' n (fun i => a i.castSucc) <;> simp [h]) (cl.1 (m + 3) 0))
  let prodBody : ℕ → (Fin (m + 2) → ℕ) → BoolCircuit := fun n a =>
    if condProd n a = 0 then dummyProd n a else prodNZ n a
  have hprodBody : HasParamDirectCircuitGen (m + 2) prodBody :=
    hasParamDirectCircuitGen_ite condProd dummyProd prodNZ hcondProd hdummyProd hprodNZ
  have hprod_in : ∀ n (a : Fin (m + 1) → ℕ) (t : Fin (k n fun i => a i.castSucc)),
      (prodBody n (Fin.snoc a t.1)).numInputs = niFn n (fun i => a i.castSucc) := by
    intro n a t
    have hk_nz : k n (fun i => a i.castSucc) ≠ 0 := by have := t.isLt; omega
    by_cases hrc : a (Fin.last m) < r n (fun i => a i.castSucc) * c n (fun i => a i.castSucc)
    · have hr_nz : r n (fun i => a i.castSucc) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hrc; exact Nat.not_lt_zero _ hrc
      have hc_nz : c n (fun i => a i.castSucc) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hrc; exact Nat.not_lt_zero _ hrc
      have hcond1 : condProd n (Fin.snoc a t.1) = 1 := by
        dsimp only [condProd, r', c', k']
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [if_pos hrc, if_pos t.isLt]
      dsimp only [prodBody]; rw [if_neg (by omega), composeCircuit_numInputs]
      dsimp only [pairNZ, wirePermCircuit_numInputs, niNZ', rNZ', cNZ', kNZ', r', c', k', b', niFn]
      simp only [Fin.snoc_castSucc, hr_nz, hc_nz, hk_nz, ↓reduceIte]
    · have hcond0 : condProd n (Fin.snoc a t.1) = 0 := by
        dsimp only [condProd, r', c']
        simp only [Fin.snoc_castSucc]
        rw [if_neg hrc]
      dsimp only [prodBody, dummyProd]; rw [if_pos hcond0, constCircuit_numInputs]
      dsimp only [ni'', niFn]; simp only [Fin.snoc_castSucc]
  have hprod_out : ∀ n (a : Fin (m + 1) → ℕ) (t : Fin (k n fun i => a i.castSucc)),
      (prodBody n (Fin.snoc a t.1)).numOutputs = 2 * b n (fun i => a i.castSucc) := by
    intro n a t
    dsimp only [prodBody]
    split_ifs
    · dsimp only [dummyProd]; rw [constCircuit_numOutputs]
      dsimp only [b']; simp only [Fin.snoc_castSucc]
    · dsimp only [prodNZ, mulB]; rw [composeCircuit_numOutputs, mulCircuit_numOutputs]
      dsimp only [b']; simp only [Fin.snoc_castSucc]
  let prodsBody : ℕ → (Fin (m + 1) → ℕ) → BoolCircuit := fun n a =>
    shareParArrayCircuit (niFn n fun i => a i.castSucc) (2 * b n fun i => a i.castSucc)
      (k n fun i => a i.castSucc) (fun t => prodBody n (Fin.snoc a t.1)) (hprod_in n a) (hprod_out n a)
  have hprodsBody : HasParamDirectCircuitGen (m + 1) prodsBody :=
    shareParArrayCircuit_preserve_paramDirectGen
      (fun n a => niFn n fun i => a i.castSucc) (fun n a => 2 * b n fun i => a i.castSucc)
      (fun n a => k n fun i => a i.castSucc) prodBody
      (isLogspaceComputableFn_weakenLast hni) (isLogspaceComputableFn_weakenLast hb2)
      (isLogspaceComputableFn_weakenLast hk) hprodBody hprod_in hprod_out
  let iterB : ℕ → (Fin (m + 1) → ℕ) → BoolCircuit := fun n a =>
    iterAddCircuit (k n fun i => a i.castSucc) (2 * b n fun i => a i.castSucc)
  have hiterB : HasParamDirectCircuitGen (m + 1) iterB :=
    iterAddCircuit_hasParamDirectGen_param
      (fun n a => k n fun i => a i.castSucc) (fun n a => 2 * b n fun i => a i.castSucc)
      (isLogspaceComputableFn_weakenLast hk) (isLogspaceComputableFn_weakenLast hb2)
  let dotNZ : ℕ → (Fin (m + 1) → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (prodsBody n a) (iterB n a) (fun u => Sum.inr ⟨u.1, by
      have hu : u.1 < (k n fun i => a i.castSucc) * (2 * b n fun i => a i.castSucc) :=
        Nat.lt_of_lt_of_eq u.2 (iterAddCircuit_numInputs _ _)
      dsimp only [prodsBody]; rw [shareParArrayCircuit_numOutputs]; exact hu⟩)
  have hdotNZ : HasParamDirectCircuitGen (m + 1) dotNZ :=
    composeCircuit_inr_id_loc prodsBody iterB hprodsBody hiterB _
  have hdot_in : ∀ n p (rc : Fin (rcCnt n p)),
      (dotNZ n (Fin.snoc p rc.1)).numInputs = niFn n p := by
    intro n p rc
    dsimp only [dotNZ, prodsBody]
    rw [composeCircuit_numInputs, shareParArrayCircuit_numInputs]
    simp only [Fin.snoc_castSucc]
  have hdot_out : ∀ n p (rc : Fin (rcCnt n p)),
      (dotNZ n (Fin.snoc p rc.1)).numOutputs = wDotFn n p := by
    intro n p rc
    dsimp only [dotNZ, iterB]
    rw [composeCircuit_numOutputs, iterAddCircuit_numOutputs]
    simp only [Fin.snoc_castSucc]; rfl
  let allDot : ℕ → (Fin m → ℕ) → BoolCircuit := fun n p =>
    shareParArrayCircuit (niFn n p) (wDotFn n p) (rcCnt n p) (fun rc => dotNZ n (Fin.snoc p rc.1))
      (hdot_in n p) (hdot_out n p)
  have hallDot : HasParamDirectCircuitGen m allDot :=
    shareParArrayCircuit_preserve_paramDirectGen niFn wDotFn rcCnt dotNZ hni hwDot hrcCnt hdotNZ hdot_in hdot_out
  refine hasParamDirectCircuitGen_congr_loc (fun n p => ?_) hallDot
  dsimp only [allDot, intMatMulCircuit]
  refine shareParArrayArithmeticCircuit_congr (niFn n p) (wDotFn n p) (rcCnt n p) _ _ _ _ _ _ fun rc => ?_
  have hrc_lt : rc.1 < r n p * c n p := rc.isLt
  have hr_nz : r n p ≠ 0 := by intro h0; rw [h0, zero_mul] at hrc_lt; exact Nat.not_lt_zero _ hrc_lt
  have hc_nz : c n p ≠ 0 := by intro h0; rw [h0, mul_zero] at hrc_lt; exact Nat.not_lt_zero _ hrc_lt
  have hsnoc_p : (fun i : Fin m => (Fin.snoc (α := fun _ => ℕ) p rc.1) i.castSucc) = p := by
    funext i; simp only [Fin.snoc_castSucc]
  dsimp only [dotNZ]
  refine composeArithmeticCircuit_congr_eq ?_ (by dsimp only [iterB]; rw [hsnoc_p]) (fun _ => rfl)
  dsimp only [prodsBody]
  have hni_snoc : niFn n (fun i => (Fin.snoc (α := fun _ => ℕ) p rc.1) i.castSucc) = niFn n p := by rw [hsnoc_p]
  have hho_snoc : 2 * b n (fun i => (Fin.snoc (α := fun _ => ℕ) p rc.1) i.castSucc) = 2 * b n p := by rw [hsnoc_p]
  have hk_snoc : k n (fun i => (Fin.snoc (α := fun _ => ℕ) p rc.1) i.castSucc) = k n p := by rw [hsnoc_p]
  refine shareParArrayCircuit_congr_all hni_snoc hho_snoc hk_snoc fun t1 t2 ht => ?_
  have ht_lt : t1.1 < k n p := ht ▸ t2.isLt
  have hk_nz : k n p ≠ 0 := by intro h0; rw [h0] at ht_lt; exact Nat.not_lt_zero _ ht_lt
  have hcond1 : condProd n (Fin.snoc (Fin.snoc p rc.1) t1.1) = 1 := by
    dsimp only [condProd, r', c', k']
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [if_pos hrc_lt, if_pos ht_lt]
  dsimp only [prodBody, prodNZ, mulB]
  rw [if_neg (by omega)]
  have hpair_eq : pairNZ n (Fin.snoc (Fin.snoc p rc.1) t1.1) =
      wirePermCircuit (niFn n p) (2 * b n p) fun bit =>
        if hbit : bit.1 < b n p then
          ⟨((rc.1 / c n p) * k n p + t2.1) * b n p + bit.1,
            Nat.lt_of_lt_of_le
              (mul_add_lt_mul_left (mul_add_lt_mul_left (Nat.div_lt_of_lt_mul (by rwa [mul_comm (c n p)])) t2.isLt) hbit)
              (Nat.mul_le_mul_right (b n p) (Nat.le_add_right _ _))⟩
        else
          ⟨r n p * k n p * b n p + (t2.1 * c n p + rc.1 % c n p) * b n p + (bit.1 - b n p), by
            have hmod_lt : rc.1 % c n p < c n p := Nat.mod_lt _ (Nat.pos_of_ne_zero hc_nz)
            have hlt : bit.1 - b n p < b n p := by have := bit.2; omega
            simpa [niFn, add_mul, add_assoc] using
              Nat.add_lt_add_left (mul_add_lt_mul_left (mul_add_lt_mul_left t2.isLt hmod_lt) hlt) (r n p * k n p * b n p)⟩ := by
    dsimp only [pairNZ]
    refine wirePermCircuit_congr_all ?_ (by dsimp only [b']; simp only [Fin.snoc_castSucc]) fun bit h1 h2 => ?_
    · dsimp only [niNZ', rNZ', cNZ', kNZ', r', c', k', b', niFn]
      simp only [Fin.snoc_castSucc, hr_nz, hc_nz, hk_nz, ↓reduceIte]
    dsimp only [pairWire]
    have hr'_eq : rNZ' n (Fin.snoc (Fin.snoc p rc.1) t1.1) = r n p := by
      dsimp only [rNZ', r']; simp only [Fin.snoc_castSucc, hr_nz, ↓reduceIte]
    have hc'_eq : cNZ' n (Fin.snoc (Fin.snoc p rc.1) t1.1) = c n p := by
      dsimp only [cNZ', c']; simp only [Fin.snoc_castSucc, hc_nz, ↓reduceIte]
    have hk'_eq : kNZ' n (Fin.snoc (Fin.snoc p rc.1) t1.1) = k n p := by
      dsimp only [kNZ', k']; simp only [Fin.snoc_castSucc, hk_nz, ↓reduceIte]
    have hok : (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) p rc.1) t1.1) (Fin.last m).castSucc <
        rNZ' n (Fin.snoc (Fin.snoc p rc.1) t1.1) * cNZ' n (Fin.snoc (Fin.snoc p rc.1) t1.1) ∧
        (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) p rc.1) t1.1) (Fin.last (m + 1)) < kNZ' n (Fin.snoc (Fin.snoc p rc.1) t1.1) := by
      rw [hr'_eq, hc'_eq, hk'_eq]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact ⟨hrc_lt, ht_lt⟩
    rw [dif_pos hok]
    have hb_eq : b' n (Fin.snoc (Fin.snoc p rc.1) t1.1) = b n p := by
      dsimp only [b']; simp only [Fin.snoc_castSucc]
    by_cases hbit : bit < b' n (Fin.snoc (Fin.snoc p rc.1) t1.1)
    · have hbit' : bit < b n p := by rwa [hb_eq] at hbit
      rw [dif_pos hbit, dif_pos hbit']
      simp only [hc'_eq, hk'_eq, hb_eq, Fin.snoc_castSucc, Fin.snoc_last]
      simp only [ht]
    · have hbit' : ¬ bit < b n p := by rwa [hb_eq] at hbit
      rw [dif_neg hbit, dif_neg hbit']
      simp only [hr'_eq, hc'_eq, hk'_eq, hb_eq, Fin.snoc_castSucc, Fin.snoc_last]
      simp only [ht]
  have hb_snoc : b' n (Fin.snoc (Fin.snoc p rc.1) t1.1) = b n p := by
    dsimp only [b']; simp only [Fin.snoc_castSucc]
  exact composeArithmeticCircuit_congr_eq hpair_eq (congrArg mulCircuit hb_snoc) (fun _ => rfl)

private lemma isLogspaceComputableFn_bitTest {m : ℕ}
    (t k : ℕ → (Fin m → ℕ) → ℕ)
    (ht : IsLogspaceComputableFn m t)
    (hk : IsLogspaceComputableFn m k)
    (ht_bnd : ∀ K, ∃ Kt, ∀ n (a : Fin m → ℕ), (∀ j, a j < (n + 2) ^ K) → t n a ≤ (n + 2) ^ Kt) :
    IsLogspaceComputableFn m fun n p => (t n p / 2 ^ k n p) % 2 := by
  let cl := isLogspaceComputableFn_closure
  let step : ℕ → (Fin (m + 2) → ℕ) → ℕ := fun n a =>
    let p : Fin m → ℕ := fun i => a i.castSucc.castSucc
    let idx := a (Fin.last m).castSucc
    let acc := a (Fin.last (m + 1))
    if idx = 0 then t n p / 2 else acc / 2
  have hstep : IsLogspaceComputableFn (m + 2) step := by
    have ht'' := isLogspaceComputableFn_weakenLast (isLogspaceComputableFn_weakenLast ht)
    exact cl.2.2.2.2.2.2.2.2.2.1 (m + 2)
      (fun _ a => a (Fin.last m).castSucc)
      (fun _ a => a (Fin.last (m + 1)) / 2)
      (fun n a => t n (fun i => a i.castSucc.castSucc) / 2)
      (cl.2.1 (m + 2) (Fin.last m).castSucc)
      (cl.2.2.2.2.2.2.1 (m + 2) _ _ (cl.2.1 (m + 2) (Fin.last (m + 1))) (cl.1 (m + 2) 2))
      (cl.2.2.2.2.2.2.1 (m + 2) _ _ ht'' (cl.1 (m + 2) 2))
  have hrec_eq : ∀ (n : ℕ) (p : Fin m → ℕ) (s : ℕ),
      (if s = 0 then t n p else Nat.rec 0 (fun i acc => step n (Fin.snoc (Fin.snoc p i) acc)) s) =
        t n p / 2 ^ s := by
    intro n p s
    have hstep_fn : ∀ i acc, step n (Fin.snoc (Fin.snoc p i) acc) = if i = 0 then t n p / 2 else acc / 2 := by
      intro i acc
      dsimp only [step]
      have hp : (fun j : Fin m =>
          (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) p i) acc) j.castSucc.castSucc) = p := by
        funext j; simp only [Fin.snoc_castSucc]
      rw [hp]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    induction s with
    | zero => simp
    | succ s ih =>
      rw [if_neg (Nat.succ_ne_zero s)]
      change step n (Fin.snoc (Fin.snoc p s) (Nat.rec 0 (fun i acc => step n (Fin.snoc (Fin.snoc p i) acc)) s)) = _
      rw [hstep_fn]
      cases s with
      | zero => simp [pow_one]
      | succ s' =>
        have hs' : Nat.succ s' ≠ 0 := Nat.succ_ne_zero s'
        rw [if_neg hs'] at ih ⊢
        rw [ih, Nat.div_div_eq_div_mul, ← pow_succ]
  have hrec_le : ∀ n p i, Nat.rec 0 (fun m0 acc => step n (Fin.snoc (Fin.snoc p m0) acc)) i ≤ t n p := by
    intro n p i
    cases i with
    | zero => exact Nat.zero_le _
    | succ i' =>
      have h1 := hrec_eq n p (i' + 1)
      rw [if_neg (Nat.succ_ne_zero i')] at h1
      rw [h1]
      exact Nat.div_le_self _ _
  have hrec : IsLogspaceComputableFn m fun n p =>
      Nat.rec 0 (fun i acc => step n (Fin.snoc (Fin.snoc p i) acc)) (k n p) := by
    refine cl.2.2.2.2.2.2.2.2.2.2 m k step hk hstep fun K => ?_
    obtain ⟨Kt, hKt⟩ := ht_bnd K
    refine ⟨Kt + 1, fun n a ha i _ => ?_⟩
    exact lt_of_le_of_lt (le_trans (hrec_le n a i) (hKt n a ha))
      (Nat.pow_lt_pow_right (by omega : 1 < n + 2) (Nat.lt_succ_self Kt))
  refine isLogspaceComputableFn_congr (fun n p => ?_)
    (cl.2.2.2.2.2.2.2.1 m _ _ (ifEqI_loc hk (cl.1 m 0) ht hrec) (cl.1 m 2))
  simp only [show (2 : ℕ) ≠ 0 by norm_num, ↓reduceIte, hrec_eq]

private lemma binary_nat_sum (L t : ℕ) (ht : t < 2 ^ (L + 1)) :
    (∑ k : Fin (L + 1), if (t / 2 ^ k.1) % 2 = 1 then 2 ^ k.1 else 0) = t := by
  induction L generalizing t with
  | zero =>
    rw [Fin.sum_univ_one]
    have ht2 : t < 2 := by simpa using ht
    interval_cases t <;> simp
  | succ L ih =>
    rw [Fin.sum_univ_succ]
    have htail : (∑ i : Fin (L + 1), if (t / 2 ^ i.succ.1) % 2 = 1 then 2 ^ i.succ.1 else 0) =
        2 * (∑ i : Fin (L + 1), if ((t / 2) / 2 ^ i.1) % 2 = 1 then 2 ^ i.1 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdiv : t / 2 ^ i.succ.1 = (t / 2) / 2 ^ i.1 := by
        rw [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
      have hpow : 2 ^ i.succ.1 = 2 * 2 ^ i.1 := by rw [Fin.val_succ, pow_succ']
      rw [hdiv, hpow]
      split_ifs <;> omega
    have ht_half : t / 2 < 2 ^ (L + 1) := by
      rw [pow_succ'] at ht
      exact Nat.div_lt_of_lt_mul ht
    rw [htail, ih (t / 2) ht_half]
    simp only [Fin.val_zero, pow_zero, Nat.div_one]
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

private lemma matrix_pow_entry_natAbs_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (K : ℕ)
    (hM : ∀ i j, (M i j).natAbs ≤ K) :
    ∀ t : ℕ, ∀ i j, ((M ^ t) i j).natAbs ≤ if t = 0 then 1 else n ^ (t - 1) * K ^ t := by
  intro t
  induction t with
  | zero =>
    intro i j
    rw [pow_zero, if_pos rfl]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  | succ t ih =>
    intro i j
    rw [if_neg (Nat.succ_ne_zero t)]
    cases t with
    | zero =>
      simpa [pow_one] using hM i j
    | succ t' =>
      rw [pow_succ, Matrix.mul_apply]
      have htri : (∑ u : Fin n, (M ^ (t' + 1)) i u * M u j).natAbs ≤
          ∑ u : Fin n, ((M ^ (t' + 1)) i u * M u j).natAbs := by
        clear ih hM
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ihs _)
      refine le_trans htri ?_
      have hterm : ∀ u ∈ (Finset.univ : Finset (Fin n)),
          ((M ^ (t' + 1)) i u * M u j).natAbs ≤ (n ^ t' * K ^ (t' + 1)) * K := by
        intro u _
        rw [Int.natAbs_mul]
        have hu := ih i u
        rw [if_neg (Nat.succ_ne_zero t')] at hu
        exact Nat.mul_le_mul hu (hM u j)
      have hsum := Finset.sum_le_sum hterm
      simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum
      refine le_trans hsum (le_of_eq ?_)
      simp only [Nat.succ_sub_one, pow_succ']
      ring

lemma intMatPowBatchCircuit_eval :
    ∀ n b (M : Matrix (Fin n) (Fin n) ℤ) (x : Fin (n * n * b) → Bool),
      2 ≤ b →
      (∀ i j, bitsToInt (fun bit : Fin b => x ⟨(i.1 * n + j.1) * b + bit.1,
        mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩) = M i j) →
      let bMat := n * (b + Nat.log 2 (n + 1) + 3) + 2
      ∀ (t : Fin n) i j, bitsToInt (fun bit : Fin bMat =>
        (intMatPowBatchCircuit n b).eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (intMatPowBatchCircuit_numInputs n b)⟩)
          ⟨t.1 * (n * n * bMat) + (i.1 * n + j.1) * bMat + bit.1, by
            dsimp only [bMat] at bit ⊢
            simp only [intMatPowBatchCircuit_numOutputs]
            have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2
            have h2 := mul_add_lt_mul_left t.2 h1
            simpa [bMat, add_assoc] using h2⟩) = (M ^ t.1) i j := by
  intro n b M x hb hM bMat t i j
  have hb0 : b ≠ 0 := by omega
  have hbMat2 : 2 ≤ bMat := by dsimp only [bMat]; omega
  have hbbMat : b ≤ bMat := by
    dsimp only [bMat]
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (fun hn0 => by subst hn0; exact Fin.elim0 t)
    calc b ≤ 1 * (b + Nat.log 2 (n + 1) + 3) := by omega
      _ ≤ n * (b + Nat.log 2 (n + 1) + 3) := Nat.mul_le_mul_right _ hn1
      _ ≤ n * (b + Nat.log 2 (n + 1) + 3) + 2 := Nat.le_add_right _ _
  let matBits := n * n * bMat
  let initM : BoolCircuit :=
    if hb0' : b = 0 then constCircuit (n * n * b) matBits (fun _ => false)
    else wirePermCircuit (n * n * b) matBits fun idx =>
      let cell := idx.1 / bMat
      let bit := idx.1 % bMat
      have hcell : cell < n * n := div_lt_of_lt_mul_left idx.2
      if hbit : bit < b then ⟨cell * b + bit, mul_add_lt_mul_left hcell hbit⟩
      else ⟨cell * b + (b - 1),
        mul_add_lt_mul_left hcell (Nat.sub_lt (Nat.pos_of_ne_zero hb0') Nat.zero_lt_one)⟩
  let raw := intMatMulCircuit n n n bMat
  let mulTruncMat : BoolCircuit :=
    composeCircuit raw (wirePermCircuit raw.numOutputs matBits fun idx =>
      let cell := idx.1 / bMat
      let bit := idx.1 % bMat
      have hcell : cell < n * n := div_lt_of_lt_mul_left idx.2
      let wOut := 2 * bMat + Nat.log 2 (n + 1) + 2
      ⟨cell * wOut + bit, by
        have hlt : bit < bMat := Nat.mod_lt _ (by omega)
        have hbound : cell * wOut + bit < n * n * wOut :=
          mul_add_lt_mul_left hcell (lt_of_lt_of_le hlt (by omega))
        exact Nat.lt_of_lt_of_eq hbound (by rw [← intMatMulCircuit_numOutputs n n n bMat])⟩)
      (fun idx => Sum.inr ⟨idx.1, Nat.lt_of_lt_of_eq idx.2 (wirePermCircuit_numInputs _ _ _)⟩)
  let L := Nat.log 2 (n + 1)
  have hinitOut : initM.numOutputs = matBits := by
    dsimp only [initM]; rw [dif_neg hb0, wirePermCircuit_numOutputs]
  have hmulIn : mulTruncMat.numInputs = 2 * matBits := by
    dsimp only [mulTruncMat, raw]; rw [composeCircuit_numInputs, intMatMulCircuit_numInputs]; dsimp only [matBits]; ring
  have hmulOut : mulTruncMat.numOutputs = matBits := by
    dsimp only [mulTruncMat]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]
  let chain := pow2ChainCircuit initM mulTruncMat matBits hinitOut hmulIn hmulOut L
  let idMatBits : Fin matBits → Bool := fun idx =>
    let cell := idx.1 / bMat
    let bit := idx.1 % bMat
    decide (cell / n = cell % n ∧ bit = 0)
  let idConst := constCircuit (n * n * b) matBits idMatBits
  have hchainIn : chain.numInputs = idConst.numInputs := by
    dsimp only [chain, idConst, initM]
    rw [pow2ChainCircuit_numInputs, constCircuit_numInputs, dif_neg hb0, wirePermCircuit_numInputs]
  let allWithId := shareParCircuit chain idConst hchainIn
  have hallOut : allWithId.numOutputs = (L + 1) * matBits + matBits := by
    dsimp only [allWithId, chain, idConst]
    rw [shareParCircuit_numOutputs, pow2ChainCircuit_numOutputs, constCircuit_numOutputs]
  let inv : (Fin matBits → Bool) → Matrix (Fin n) (Fin n) (ZMod (2 ^ bMat)) := fun v r0 c0 =>
    ((bitsToInt (fun bit : Fin bMat =>
      v ⟨(r0.1 * n + c0.1) * bMat + bit.1, mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2⟩) : ℤ) : ZMod (2 ^ bMat))
  have h_id : inv idMatBits = 1 := by
    ext r0 c0
    let cellVec : Fin bMat → Bool := fun bit =>
      idMatBits ⟨(r0.1 * n + c0.1) * bMat + bit.1, mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2⟩
    have hcell_div : ∀ bit : Fin bMat, ((r0.1 * n + c0.1) * bMat + bit.1) / bMat = r0.1 * n + c0.1 := by
      intro bit; rw [mul_comm (r0.1 * n + c0.1) bMat, Nat.mul_add_div (by omega), Nat.div_eq_of_lt bit.2, add_zero]
    have hcell_mod : ∀ bit : Fin bMat, ((r0.1 * n + c0.1) * bMat + bit.1) % bMat = bit.1 := by
      intro bit; rw [mul_comm (r0.1 * n + c0.1) bMat, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.2]
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun hn0 => by subst hn0; exact Fin.elim0 r0)
    have hrc_div : (r0.1 * n + c0.1) / n = r0.1 := by
      rw [mul_comm r0.1 n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt c0.2, add_zero]
    have hrc_mod : (r0.1 * n + c0.1) % n = c0.1 := by
      rw [mul_comm r0.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt c0.2]
    dsimp only [inv]
    change ((bitsToInt cellVec : ℤ) : ZMod (2 ^ bMat)) = (1 : Matrix (Fin n) (Fin n) (ZMod (2 ^ bMat))) r0 c0
    by_cases hrc : r0 = c0
    · subst hrc
      have hvec : cellVec = fun bit => decide (bit.1 = 0) := by
        funext bit; dsimp only [cellVec, idMatBits]
        rw [hcell_div bit, hcell_mod bit, hrc_div, hrc_mod]; simp
      have hmsb : cellVec ⟨bMat - 1, by omega⟩ = false := by rw [hvec]; simp [show bMat - 1 ≠ 0 by omega]
      have hnat : bitsToNat cellVec = 1 := by
        rw [hvec]; unfold bitsToNat
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro u _ hu; have hu0 : u.1 ≠ 0 := fun h => hu (Fin.ext h); simp [hu0]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [bitsToInt_msb_false (by omega : 0 < bMat) cellVec hmsb, hnat]
      simp
    · have hrc_ne : r0.1 ≠ c0.1 := fun h => hrc (Fin.ext h)
      have hvec : cellVec = fun _ => false := by
        funext bit; dsimp only [cellVec, idMatBits]
        rw [hcell_div bit, hcell_mod bit, hrc_div, hrc_mod]; simp [hrc_ne]
      have hmsb : cellVec ⟨bMat - 1, by omega⟩ = false := by rw [hvec]
      have hnat : bitsToNat cellVec = 0 := by rw [hvec]; unfold bitsToNat; simp
      rw [bitsToInt_msb_false (by omega : 0 < bMat) cellVec hmsb, hnat]
      simp [hrc]
  have h_mul : ∀ v : Fin (2 * matBits) → Bool,
      inv (fun o : Fin matBits => mulTruncMat.eval (fun u => v ⟨u.1, Nat.lt_of_lt_of_eq u.2 hmulIn⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.isLt hmulOut.symm⟩) =
      inv (fun idx : Fin matBits => v ⟨idx.1, by omega⟩) *
        inv (fun idx : Fin matBits => v ⟨matBits + idx.1, by omega⟩) := by
    intro v
    let vA : Matrix (Fin n) (Fin n) ℤ := fun r0 c0 =>
      bitsToInt (fun bit : Fin bMat =>
        v ⟨(r0.1 * n + c0.1) * bMat + bit.1, by
          have := mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2; dsimp only [matBits]; omega⟩)
    let vB : Matrix (Fin n) (Fin n) ℤ := fun r0 c0 =>
      bitsToInt (fun bit : Fin bMat =>
        v ⟨matBits + (r0.1 * n + c0.1) * bMat + bit.1, by
          have := mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2; dsimp only [matBits]; omega⟩)
    have hv_in : ∀ r0 c0, bitsToInt (fun bit : Fin bMat =>
        v ⟨(r0.1 * n + c0.1) * bMat + bit.1, by
          dsimp only [matBits]
          rw [show 2 * (n * n * bMat) = (n * n + n * n) * bMat by ring]
          exact lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2)
            (Nat.mul_le_mul_right bMat (Nat.le_add_right (n * n) (n * n)))⟩) = vA r0 c0 := fun _ _ => rfl
    have hv_inB : ∀ r0 c0, bitsToInt (fun bit : Fin bMat =>
        v ⟨n * n * bMat + (r0.1 * n + c0.1) * bMat + bit.1, by
          have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2
          calc n * n * bMat + (r0.1 * n + c0.1) * bMat + bit.1
              = n * n * bMat + ((r0.1 * n + c0.1) * bMat + bit.1) := by ring
            _ < n * n * bMat + (n * n) * bMat := Nat.add_lt_add_left h1 _
            _ = (n * n + n * n) * bMat := by ring
            _ = 2 * matBits := by dsimp only [matBits]; ring⟩) = vB r0 c0 := fun _ _ => rfl
    have hraw := intMatMulCircuit_eval n n n bMat vA vB
      (fun u => v ⟨u.1, by rw [show 2 * matBits = (n * n + n * n) * bMat by dsimp only [matBits]; ring]; exact u.isLt⟩) hbMat2 hv_in hv_inB
    ext r0 c0
    let wOut := 2 * bMat + Nat.log 2 (n + 1) + 2
    let rawCell : Fin wOut → Bool := fun bit =>
      raw.eval (fun u => v ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by
        dsimp only [raw]; rw [intMatMulCircuit_numInputs]; dsimp only [matBits]; ring)⟩)
        ⟨(r0.1 * n + c0.1) * wOut + bit.1, by
          simp only [raw, intMatMulCircuit_numOutputs]
          exact mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2⟩
    let truncCell : Fin bMat → Bool := fun bit =>
      mulTruncMat.eval (fun u => v ⟨u.1, Nat.lt_of_lt_of_eq u.2 hmulIn⟩)
        ⟨(r0.1 * n + c0.1) * bMat + bit.1,
          Nat.lt_of_lt_of_eq (mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2) hmulOut.symm⟩
    have htrunc_eq : truncCell = fun bit : Fin bMat => rawCell ⟨bit.1, by omega⟩ := by
      funext bit
      dsimp only [truncCell, mulTruncMat]
      refine (composeCircuit_eval raw _ _ _ _).trans ?_
      let rawOut : Fin raw.numOutputs → Bool := fun u =>
        raw.eval (fun u0 => v ⟨u0.1, Nat.lt_of_lt_of_eq u0.2 (by
          dsimp only [raw]; rw [intMatMulCircuit_numInputs]; dsimp only [matBits]; ring)⟩) u
      refine (arithmeticCircuit_eval_congr rfl _ (fun u => rawOut ⟨u.1, Nat.lt_of_lt_of_eq u.2 (wirePermCircuit_numInputs _ _ _)⟩)
        (fun _ _ _ => by dsimp only [rawOut]; exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl)
        _ ⟨(r0.1 * n + c0.1) * bMat + bit.1, Nat.lt_of_lt_of_eq (mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2) (wirePermCircuit_numOutputs _ _ _).symm⟩ rfl).trans ?_
      refine (wirePermCircuit_eval_fin raw.numOutputs matBits _ rawOut
        ⟨(r0.1 * n + c0.1) * bMat + bit.1, mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2⟩).trans ?_
      have hdiv : ((r0.1 * n + c0.1) * bMat + bit.1) / bMat = r0.1 * n + c0.1 := by
        rw [mul_comm (r0.1 * n + c0.1) bMat, Nat.mul_add_div (by omega), Nat.div_eq_of_lt bit.2, add_zero]
      have hmod : ((r0.1 * n + c0.1) * bMat + bit.1) % bMat = bit.1 := by
        rw [mul_comm (r0.1 * n + c0.1) bMat, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.2]
      dsimp only [rawOut, rawCell]
      exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ (by dsimp [wOut]; rw [hdiv, hmod])
    have hmod_trunc := bitsToInt_emod_eq_bitsToNat (by omega : 0 < bMat) truncCell
    have hz_trunc : ((bitsToInt truncCell : ℤ) : ZMod (2 ^ bMat)) = (bitsToNat truncCell : ZMod (2 ^ bMat)) := by
      rw [← Int.cast_natCast (bitsToNat truncCell)]
      exact (ZMod.intCast_eq_intCast_iff (bitsToInt truncCell) (bitsToNat truncCell : ℤ) (2 ^ bMat)).mpr
        (by push_cast [Int.ModEq]; rw [hmod_trunc, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast bitsToNat_lt_two_pow truncCell)])
    have hnat_trunc : bitsToNat truncCell = bitsToNat rawCell % 2 ^ bMat := by
      rw [htrunc_eq]; exact bitsToNat_trunc (by omega : bMat ≤ wOut) rawCell
    have hz_mod : ((bitsToNat rawCell % 2 ^ bMat : ℕ) : ZMod (2 ^ bMat)) = (bitsToNat rawCell : ZMod (2 ^ bMat)) :=
      (ZMod.natCast_eq_natCast_iff _ _ (2 ^ bMat)).mpr (Nat.mod_modEq (bitsToNat rawCell) (2 ^ bMat))
    have hz_raw : (bitsToNat rawCell : ZMod (2 ^ bMat)) = ((bitsToInt rawCell : ℤ) : ZMod (2 ^ bMat)) := by
      have hmod2 := bitsToInt_emod_eq_bitsToNat (by omega : 0 < wOut) rawCell
      have hdvd : (2 ^ bMat : ℤ) ∣ (2 ^ wOut : ℤ) :=
        ⟨2 ^ (wOut - bMat), by rw [← pow_add, Nat.add_sub_cancel' (by omega : bMat ≤ wOut)]⟩
      have hmod' := congrArg (· % (2 ^ bMat : ℤ)) hmod2
      rw [Int.emod_emod_of_dvd _ hdvd] at hmod'
      rw [← Int.cast_natCast (bitsToNat rawCell)]
      exact (ZMod.intCast_eq_intCast_iff (bitsToNat rawCell : ℤ) (bitsToInt rawCell) (2 ^ bMat)).mpr hmod'.symm
    have hraw_rc : bitsToInt rawCell = (vA * vB) r0 c0 := by
      refine (bitsToInt_congr rfl _ _ fun bit _ _ => ?_).trans (hraw r0 c0)
      exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
    dsimp only [inv]
    change ((bitsToInt truncCell : ℤ) : ZMod (2 ^ bMat)) = _
    rw [hz_trunc, hnat_trunc, hz_mod, hz_raw, hraw_rc, Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [vA, vB, matBits]
    congr 1; congr 1
    refine bitsToInt_congr rfl _ _ fun bit _ _ => ?_
    congr 1; ext; dsimp only; omega
  let Mz : Matrix (Fin n) (Fin n) (ZMod (2 ^ bMat)) := fun r0 c0 => (M r0 c0 : ZMod (2 ^ bMat))
  let xIn : Fin initM.numInputs → Bool := fun u =>
    x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by dsimp only [initM]; rw [dif_neg hb0, wirePermCircuit_numInputs])⟩
  have hinit_inv : inv (fun bit : Fin matBits =>
      initM.eval xIn ⟨bit.1, Nat.lt_of_lt_of_eq bit.2 hinitOut.symm⟩) = Mz := by
    ext r0 c0
    let extCell : Fin bMat → Bool := fun bit =>
      initM.eval xIn ⟨(r0.1 * n + c0.1) * bMat + bit.1,
        Nat.lt_of_lt_of_eq (mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2) hinitOut.symm⟩
    let origCell : Fin b → Bool := fun bit =>
      x ⟨(r0.1 * n + c0.1) * b + bit.1, mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2⟩
    have hext_cell : extCell = fun bit : Fin bMat =>
        if hbit : bit.1 < b then origCell ⟨bit.1, hbit⟩
        else origCell ⟨b - 1, Nat.sub_lt (Nat.pos_of_ne_zero hb0) Nat.zero_lt_one⟩ := by
      funext bit
      dsimp only [extCell, initM]
      refine (arithmeticCircuit_eval_congr (dif_neg hb0) _
        (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (wirePermCircuit_numInputs _ _ _)⟩)
        (fun _ _ _ => rfl) _
        ⟨(r0.1 * n + c0.1) * bMat + bit.1, Nat.lt_of_lt_of_eq (mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2) (wirePermCircuit_numOutputs _ _ _).symm⟩
        rfl).trans ?_
      refine (wirePermCircuit_eval_fin (n * n * b) matBits _ x
        ⟨(r0.1 * n + c0.1) * bMat + bit.1, mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2⟩).trans ?_
      have hdiv : ((r0.1 * n + c0.1) * bMat + bit.1) / bMat = r0.1 * n + c0.1 := by
        rw [mul_comm (r0.1 * n + c0.1) bMat, Nat.mul_add_div (by omega), Nat.div_eq_of_lt bit.2, add_zero]
      have hmod : ((r0.1 * n + c0.1) * bMat + bit.1) % bMat = bit.1 := by
        rw [mul_comm (r0.1 * n + c0.1) bMat, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.2]
      simp only [hdiv, hmod]
      split_ifs <;> rfl
    have hcell_val : bitsToInt extCell = M r0 c0 := by
      rw [hext_cell, signExt_bitsToInt_eq (by omega : 1 ≤ b) hbbMat origCell]
      exact hM r0 c0
    dsimp only [inv, Mz]
    change ((bitsToInt extCell : ℤ) : ZMod (2 ^ bMat)) = (M r0 c0 : ZMod (2 ^ bMat))
    rw [hcell_val]
  let allVec : Fin ((L + 1) * matBits + matBits) → Bool := fun idx =>
    allWithId.eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by
      dsimp only [allWithId, chain, initM]
      rw [shareParCircuit_numInputs, pow2ChainCircuit_numInputs, dif_neg hb0, wirePermCircuit_numInputs])⟩)
      ⟨idx.1, Nat.lt_of_lt_of_eq idx.2 hallOut.symm⟩
  have hslot_chain : ∀ k : Fin (L + 1),
      inv (fun bit : Fin matBits => allVec ⟨k.1 * matBits + bit.1,
        Nat.lt_of_lt_of_le (mul_add_lt_mul_left k.2 bit.2) (Nat.le_add_right _ _)⟩) = Mz ^ (2 ^ k.1) := by
    intro k
    have hslice : (fun bit : Fin matBits => allVec ⟨k.1 * matBits + bit.1,
        Nat.lt_of_lt_of_le (mul_add_lt_mul_left k.2 bit.2) (Nat.le_add_right _ _)⟩) =
        fun bit : Fin matBits =>
          chain.eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by
            dsimp only [chain, initM]; rw [pow2ChainCircuit_numInputs, dif_neg hb0, wirePermCircuit_numInputs])⟩)
            ⟨k.1 * matBits + bit.1, by
              dsimp only [chain]; rw [pow2ChainCircuit_numOutputs]; exact mul_add_lt_mul_left k.2 bit.2⟩ := by
      funext bit
      dsimp only [allVec, allWithId]
      have hlt : k.1 * matBits + bit.1 < chain.numOutputs := by
        dsimp only [chain]; rw [pow2ChainCircuit_numOutputs]; exact mul_add_lt_mul_left k.2 bit.2
      refine (shareParCircuit_eval chain idConst hchainIn _ _).trans ?_
      rw [dif_pos hlt]
      exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
    rw [hslice]
    have hpow := pow2ChainCircuit_eval_hom initM mulTruncMat matBits hinitOut hmulIn hmulOut inv h_mul L k
      (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by
        dsimp only [chain, initM]; rw [pow2ChainCircuit_numInputs, dif_neg hb0, wirePermCircuit_numInputs])⟩)
    have hinit_in_eq : (fun bit : Fin matBits =>
        initM.eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by
          dsimp only [initM]; rw [dif_neg hb0, wirePermCircuit_numInputs])⟩)
          ⟨bit.1, Nat.lt_of_lt_of_eq bit.2 hinitOut.symm⟩) =
        fun bit : Fin matBits => initM.eval xIn ⟨bit.1, Nat.lt_of_lt_of_eq bit.2 hinitOut.symm⟩ := by
      funext bit
      exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
    rw [hpow, hinit_in_eq, hinit_inv]
  have hslot_id : inv (fun bit : Fin matBits =>
      allVec ⟨(L + 1) * matBits + bit.1, Nat.add_lt_add_left bit.2 _⟩) = 1 := by
    have hslice : (fun bit : Fin matBits =>
        allVec ⟨(L + 1) * matBits + bit.1, Nat.add_lt_add_left bit.2 _⟩) = idMatBits := by
      funext bit
      dsimp only [allVec, allWithId]
      have hnot : ¬ (L + 1) * matBits + bit.1 < chain.numOutputs := by
        dsimp only [chain]; rw [pow2ChainCircuit_numOutputs]; omega
      refine (shareParCircuit_eval chain idConst hchainIn _ _).trans ?_
      rw [dif_neg hnot]
      have hsub : (L + 1) * matBits + bit.1 - chain.numOutputs = bit.1 := by
        dsimp only [chain]; rw [pow2ChainCircuit_numOutputs]; omega
      refine (arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ ⟨bit.1, by dsimp only [idConst]; rw [constCircuit_numOutputs]; exact bit.2⟩ hsub).trans ?_
      exact constCircuit_eval (n * n * b) matBits idMatBits _ _
    rw [hslice, h_id]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun hn0 => by subst hn0; exact Fin.elim0 t)
  have hmat_pos : 0 < matBits := by
    dsimp only [matBits]; exact Nat.mul_pos (Nat.mul_pos hn_pos hn_pos) (by omega)
  let selectK : BoolCircuit := shareParArrayCircuit ((L + 1) * matBits + matBits) matBits (L + 1)
    (fun k =>
      let bitOn := (t.1 / 2 ^ k.1) % 2 = 1
      wirePermCircuit ((L + 1) * matBits + matBits) matBits fun bit =>
        if bitOn then
          ⟨k.1 * matBits + bit.1,
            Nat.lt_of_lt_of_le (mul_add_lt_mul_left k.2 bit.2) (Nat.le_add_right _ _)⟩
        else
          ⟨(L + 1) * matBits + bit.1, Nat.add_lt_add_left bit.2 _⟩)
    (fun _ => wirePermCircuit_numInputs _ _ _) (fun _ => wirePermCircuit_numOutputs _ _ _)
  let tree : BoolCircuit := binaryTreeCombineCircuit (L + 1) matBits mulTruncMat hmulIn hmulOut idMatBits
  let powT : BoolCircuit := composeCircuit selectK tree (fun idx => Sum.inr ⟨idx.1, by
    have hi : idx.1 < (L + 1) * matBits :=
      Nat.lt_of_lt_of_eq idx.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)
    dsimp only [selectK]; rw [shareParArrayCircuit_numOutputs]; exact hi⟩)
  let powTVec : Fin matBits → Bool := fun bit =>
    powT.eval (fun u => allVec ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by
      dsimp only [powT, selectK]; rw [composeCircuit_numInputs, shareParArrayCircuit_numInputs])⟩)
      ⟨bit.1, Nat.lt_of_lt_of_eq bit.2 (by
        dsimp only [powT]; rw [composeCircuit_numOutputs, binaryTreeCombineCircuit_numOutputs])⟩
  have hbatch_eq : (fun bit : Fin bMat =>
      (intMatPowBatchCircuit n b).eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (intMatPowBatchCircuit_numInputs n b)⟩)
        ⟨t.1 * (n * n * bMat) + (i.1 * n + j.1) * bMat + bit.1, by
          dsimp only [bMat] at bit ⊢
          simp only [intMatPowBatchCircuit_numOutputs]
          have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2
          have h2 := mul_add_lt_mul_left t.2 h1
          simpa [bMat, add_assoc] using h2⟩) =
      fun bit : Fin bMat =>
        powTVec ⟨(i.1 * n + j.1) * bMat + bit.1, mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩ := by
    funext bit
    dsimp only [intMatPowBatchCircuit]
    refine (composeCircuit_eval _ _ _ _ _).trans ?_
    refine (shareParArrayCircuit_eval _ matBits n _ _ _ _ _).trans ?_
    have hidx_nat : t.1 * (n * n * bMat) + (i.1 * n + j.1) * bMat + bit.1 =
        t.1 * matBits + ((i.1 * n + j.1) * bMat + bit.1) := by dsimp only [matBits]; ring
    have hrem : (i.1 * n + j.1) * bMat + bit.1 < matBits :=
      mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2
    have hdiv : (t.1 * (n * n * bMat) + (i.1 * n + j.1) * bMat + bit.1) / matBits = t.1 := by
      rw [hidx_nat, mul_comm t.1 matBits, Nat.mul_add_div hmat_pos, Nat.div_eq_of_lt hrem, add_zero]
    have hmod : (t.1 * (n * n * bMat) + (i.1 * n + j.1) * bMat + bit.1) % matBits = (i.1 * n + j.1) * bMat + bit.1 := by
      rw [hidx_nat, mul_comm t.1 matBits, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
    dsimp only [powTVec]
    refine arithmeticCircuit_eval_congr ?_ _ _ (fun _ _ _ => by
      dsimp only [allVec]; exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl) _ _ hmod
    dsimp only [powT, selectK, tree, mulTruncMat, raw]
    refine composeArithmeticCircuit_congr_eq (shareParArrayArithmeticCircuit_congr _ _ (L + 1) _ _ _ _ _ _ fun k =>
      wirePermArithmeticCircuit_congr rfl fun bit_1 _ _ => by simp only [hdiv]; split_ifs <;> rfl)
      rfl (fun _ => rfl)
  let selectOut : Fin ((L + 1) * matBits) → Bool := fun idx =>
    selectK.eval (fun u => allVec ⟨u.1, Nat.lt_of_lt_of_eq u.2 (shareParArrayCircuit_numInputs _ _ _ _ _ _)⟩)
      ⟨idx.1, Nat.lt_of_lt_of_eq idx.2 (shareParArrayCircuit_numOutputs _ _ _ _ _ _).symm⟩
  have hpowT_tree : powTVec = fun bit : Fin matBits =>
      tree.eval (fun u => selectOut ⟨u.1, Nat.lt_of_lt_of_eq u.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)⟩)
        ⟨bit.1, Nat.lt_of_lt_of_eq bit.2 (binaryTreeCombineCircuit_numOutputs _ _ _ _ _ _).symm⟩ := by
    funext bit
    dsimp only [powTVec, powT]
    refine (composeCircuit_eval selectK tree _ _ _).trans ?_
    exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => by
      dsimp only [selectOut]
      exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl) _ _ rfl
  have htree_eval := binaryTreeCombineCircuit_eval_hom (L + 1) matBits mulTruncMat hmulIn hmulOut idMatBits
    inv h_id h_mul (fun u => selectOut ⟨u.1, Nat.lt_of_lt_of_eq u.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)⟩)
  have hinv_powT : inv powTVec =
      (List.ofFn fun k : Fin (L + 1) =>
        inv (fun bit : Fin matBits => selectOut ⟨k.1 * matBits + bit.1, mul_add_lt_mul_left k.2 bit.2⟩)).prod := by
    rw [hpowT_tree]; exact htree_eval
  have hterm : ∀ k : Fin (L + 1),
      inv (fun bit : Fin matBits => selectOut ⟨k.1 * matBits + bit.1, mul_add_lt_mul_left k.2 bit.2⟩) =
        if (t.1 / 2 ^ k.1) % 2 = 1 then Mz ^ (2 ^ k.1) else 1 := by
    intro k
    have hslice : (fun bit : Fin matBits => selectOut ⟨k.1 * matBits + bit.1, mul_add_lt_mul_left k.2 bit.2⟩) =
        if (t.1 / 2 ^ k.1) % 2 = 1 then
          (fun bit : Fin matBits => allVec ⟨k.1 * matBits + bit.1,
            Nat.lt_of_lt_of_le (mul_add_lt_mul_left k.2 bit.2) (Nat.le_add_right _ _)⟩)
        else
          (fun bit : Fin matBits => allVec ⟨(L + 1) * matBits + bit.1, Nat.add_lt_add_left bit.2 _⟩) := by
      funext bit
      dsimp only [selectOut, selectK]
      refine (shareParArrayCircuit_eval _ matBits (L + 1) _ _ _ _ _).trans ?_
      have hdiv : (k.1 * matBits + bit.1) / matBits = k.1 := by
        rw [mul_comm k.1 matBits, Nat.mul_add_div hmat_pos, Nat.div_eq_of_lt bit.2, add_zero]
      have hmod : (k.1 * matBits + bit.1) % matBits = bit.1 := by
        rw [mul_comm k.1 matBits, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.2]
      have hk_eq : (⟨(k.1 * matBits + bit.1) / matBits,
          Nat.div_lt_of_lt_mul (by rw [mul_comm matBits (L + 1)]; exact mul_add_lt_mul_left k.2 bit.2)⟩ : Fin (L + 1)) = k := by
        ext; exact hdiv
      have hcirc_eq : (fun k0 : Fin (L + 1) =>
          wirePermCircuit ((L + 1) * matBits + matBits) matBits fun bit0 =>
            if (t.1 / 2 ^ k0.1) % 2 = 1 then
              ⟨k0.1 * matBits + bit0.1, Nat.lt_of_lt_of_le (mul_add_lt_mul_left k0.2 bit0.2) (Nat.le_add_right _ _)⟩
            else ⟨(L + 1) * matBits + bit0.1, Nat.add_lt_add_left bit0.2 _⟩) ⟨(k.1 * matBits + bit.1) / matBits, _⟩ =
          wirePermCircuit ((L + 1) * matBits + matBits) matBits fun bit0 =>
            if (t.1 / 2 ^ k.1) % 2 = 1 then
              ⟨k.1 * matBits + bit0.1, Nat.lt_of_lt_of_le (mul_add_lt_mul_left k.2 bit0.2) (Nat.le_add_right _ _)⟩
            else ⟨(L + 1) * matBits + bit0.1, Nat.add_lt_add_left bit0.2 _⟩ :=
        congrArg (fun k0 : Fin (L + 1) =>
          wirePermCircuit ((L + 1) * matBits + matBits) matBits fun bit0 =>
            if (t.1 / 2 ^ k0.1) % 2 = 1 then
              ⟨k0.1 * matBits + bit0.1, Nat.lt_of_lt_of_le (mul_add_lt_mul_left k0.2 bit0.2) (Nat.le_add_right _ _)⟩
            else ⟨(L + 1) * matBits + bit0.1, Nat.add_lt_add_left bit0.2 _⟩) hk_eq
      refine (arithmeticCircuit_eval_congr hcirc_eq _ _ (fun _ _ _ => rfl) _
        ⟨bit.1, Nat.lt_of_lt_of_eq bit.2 (wirePermCircuit_numOutputs _ _ _).symm⟩ hmod).trans ?_
      refine (wirePermCircuit_eval_fin _ matBits _ allVec bit).trans ?_
      by_cases hbon : (t.1 / 2 ^ k.1) % 2 = 1
      · rw [if_pos hbon, if_pos hbon]
      · rw [if_neg hbon, if_neg hbon]
    rw [hslice]
    split_ifs
    · exact hslot_chain k
    · exact hslot_id
  have hprod_mz : inv powTVec = Mz ^ t.1 := by
    rw [hinv_powT]
    simp_rw [hterm]
    have hpow_form : (List.ofFn fun k : Fin (L + 1) =>
        if (t.1 / 2 ^ k.1) % 2 = 1 then Mz ^ (2 ^ k.1) else (1 : Matrix (Fin n) (Fin n) (ZMod (2 ^ bMat)))).prod =
        (List.ofFn fun k : Fin (L + 1) =>
          Mz ^ (if (t.1 / 2 ^ k.1) % 2 = 1 then 2 ^ k.1 else 0)).prod := by
      congr 2; funext k; split_ifs <;> simp
    rw [hpow_form]
    have hpow_sum : ∀ m (f : Fin m → ℕ),
        (List.ofFn fun k : Fin m => Mz ^ (f k)).prod = Mz ^ (∑ k : Fin m, f k) := by
      intro m f
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, ih (fun k => f k.succ), pow_add Mz]
    rw [hpow_sum, binary_nat_sum L t.1 (lt_trans t.2 (lt_trans (Nat.lt_succ_self n)
      (Nat.lt_pow_succ_log_self (by norm_num) (n + 1))))]
  have hz_entry : ((bitsToInt (fun bit : Fin bMat =>
      powTVec ⟨(i.1 * n + j.1) * bMat + bit.1, mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩) : ℤ) :
      ZMod (2 ^ bMat)) = ((M ^ t.1) i j : ZMod (2 ^ bMat)) := by
    have h1 := congrFun (congrFun hprod_mz i) j
    have h2 : (Mz ^ t.1) i j = ((M ^ t.1) i j : ZMod (2 ^ bMat)) := by
      have hm : (Mz ^ t.1) = ((M ^ t.1).map (Int.castRingHom (ZMod (2 ^ bMat)))) := by
        induction t.1 with
        | zero => ext a b0; by_cases h : a = b0 <;> simp [h]
        | succ s ih =>
          rw [pow_succ Mz s, pow_succ M s, ih]
          ext a b0
          simp only [Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom, Mz]
          push_cast; rfl
      rw [hm]; rfl
    exact h1.trans h2
  have heq_mod := (ZMod.intCast_eq_intCast_iff _ _ (2 ^ bMat)).mp hz_entry
  have hbd_lhs := bitsToInt_bounds (by omega : 0 < bMat)
    (fun bit : Fin bMat => powTVec ⟨(i.1 * n + j.1) * bMat + bit.1, mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩)
  have hM_abs : ∀ r0 c0, (M r0 c0).natAbs ≤ 2 ^ (b - 1) := by
    intro r0 c0
    rw [← hM r0 c0]
    let z := bitsToInt (fun bit : Fin b => x ⟨(r0.1 * n + c0.1) * b + bit.1, mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2⟩)
    have hbd := bitsToInt_bounds (by omega : 0 < b)
      (fun bit : Fin b => x ⟨(r0.1 * n + c0.1) * b + bit.1, mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2⟩)
    have h1 : (z.natAbs : ℤ) ≤ (2 ^ (b - 1) : ℤ) := by
      by_cases h0 : 0 ≤ z
      · rw [Int.natAbs_of_nonneg h0]; exact le_of_lt hbd.2
      · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0)]; linarith [hbd.1]
    exact Int.ofNat_le.mp (by simpa only [z, Nat.cast_pow, Nat.cast_ofNat] using h1)
  have hpow_abs := matrix_pow_entry_natAbs_le M (2 ^ (b - 1)) hM_abs t.1 i j
  have hnat_lt : ((M ^ t.1) i j).natAbs < 2 ^ (bMat - 1) := by
    by_cases ht0 : t.1 = 0
    · rw [if_pos ht0] at hpow_abs
      have hpow1 : 1 < 2 ^ (bMat - 1) := Nat.one_lt_two_pow (by omega)
      exact lt_of_le_of_lt hpow_abs hpow1
    · rw [if_neg ht0] at hpow_abs
      have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 t)
      have hn_lt : n < 2 ^ (Nat.log 2 (n + 1) + 1) :=
        lt_trans (Nat.lt_succ_self n) (Nat.lt_pow_succ_log_self (by norm_num) (n + 1))
      have h1 : n ^ (t.1 - 1) ≤ (2 ^ (Nat.log 2 (n + 1) + 1)) ^ n :=
        le_trans (Nat.pow_le_pow_right hn_pos (by omega)) (Nat.pow_le_pow_left (le_of_lt hn_lt) n)
      have h2 : (2 ^ (b - 1)) ^ t.1 ≤ (2 ^ (b - 1)) ^ n :=
        Nat.pow_le_pow_right Nat.one_le_two_pow (le_of_lt t.2)
      have h3 : n ^ (t.1 - 1) * (2 ^ (b - 1)) ^ t.1 ≤ 2 ^ (n * (b + Nat.log 2 (n + 1))) := by
        refine le_trans (Nat.mul_le_mul h1 h2) (le_of_eq ?_)
        rw [← pow_mul, ← pow_mul, ← pow_add, ← add_mul, mul_comm _ n]
        congr 2; omega
      have hexp_lt : n * (b + Nat.log 2 (n + 1)) < bMat - 1 := by
        dsimp only [bMat]
        have : n * (b + Nat.log 2 (n + 1)) ≤ n * (b + Nat.log 2 (n + 1) + 3) :=
          Nat.mul_le_mul_left n (by omega)
        omega
      exact lt_of_le_of_lt (le_trans hpow_abs h3) (Nat.pow_lt_pow_right (by norm_num) hexp_lt)
  have hbd_rhs : -(2 ^ (bMat - 1) : ℤ) ≤ (M ^ t.1) i j ∧ (M ^ t.1) i j < (2 ^ (bMat - 1) : ℤ) := by
    have hv_lt : (((M ^ t.1) i j).natAbs : ℤ) < (2 ^ (bMat - 1) : ℤ) := by exact_mod_cast hnat_lt
    have hv_pos : (0 : ℤ) < (2 ^ (bMat - 1) : ℤ) := by positivity
    constructor
    · by_cases h0 : 0 ≤ (M ^ t.1) i j
      · linarith
      · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0)] at hv_lt; linarith
    · by_cases h0 : 0 ≤ (M ^ t.1) i j
      · rw [Int.natAbs_of_nonneg h0] at hv_lt; exact hv_lt
      · linarith
  refine (bitsToInt_congr rfl _
    (fun bit => powTVec ⟨(i.1 * n + j.1) * bMat + bit.1, mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩)
    fun bit h1 _ => congrFun hbatch_eq ⟨bit, h1⟩).trans ?_
  exact int_eq_of_bounds_of_emod_eq (by positivity : (0 : ℤ) < 2 ^ (bMat - 1)) hbd_lhs.1 hbd_lhs.2
    hbd_rhs.1 hbd_rhs.2 (by rw [← pow_succ', show bMat - 1 + 1 = bMat by omega]; exact heq_mod)

private lemma pow2ChainCircuit_congr_eq {init₁ init₂ sq₁ sq₂ : BoolCircuit} (w L : ℕ)
    {hi₁ : init₁.numOutputs = w} {hsi₁ : sq₁.numInputs = 2 * w} {hso₁ : sq₁.numOutputs = w}
    {hi₂ : init₂.numOutputs = w} {hsi₂ : sq₂.numInputs = 2 * w} {hso₂ : sq₂.numOutputs = w}
    (hinit : init₁ = init₂) (hsq : sq₁ = sq₂) :
    pow2ChainCircuit init₁ sq₁ w hi₁ hsi₁ hso₁ L =
      pow2ChainCircuit init₂ sq₂ w hi₂ hsi₂ hso₂ L := by
  subst hinit; subst hsq; rfl

private lemma binaryTreeCombineCircuit_congr_eq (m w : ℕ) {c₁ c₂ : BoolCircuit}
    {hIn₁ : c₁.numInputs = 2 * w} {hOut₁ : c₁.numOutputs = w}
    {hIn₂ : c₂.numInputs = 2 * w} {hOut₂ : c₂.numOutputs = w}
    {id₁ id₂ : Fin w → Bool}
    (hc : c₁ = c₂) (hid : id₁ = id₂) :
    binaryTreeCombineCircuit m w c₁ hIn₁ hOut₁ id₁ =
      binaryTreeCombineCircuit m w c₂ hIn₂ hOut₂ id₂ := by
  subst hc; subst hid; rfl

def impbBMat (n b : ℕ) : ℕ := n * (b + Nat.log 2 (n + 1) + 3) + 2

def impbMatBits (n b : ℕ) : ℕ := n * n * impbBMat n b

def impbInitM (n b : ℕ) : BoolCircuit :=
  let bMat := impbBMat n b
  let matBits := impbMatBits n b
  if hb0 : b = 0 then
    constCircuit (n * n * b) matBits (fun _ => false)
  else
    wirePermCircuit (n * n * b) matBits fun i =>
      let cell := i.1 / bMat
      let bit := i.1 % bMat
      have hcell : cell < n * n := div_lt_of_lt_mul_left i.2
      if hbit : bit < b then
        ⟨cell * b + bit, mul_add_lt_mul_left hcell hbit⟩
      else
        ⟨cell * b + (b - 1), mul_add_lt_mul_left hcell (Nat.sub_lt (Nat.pos_of_ne_zero hb0) Nat.zero_lt_one)⟩

lemma impbInitM_numInputs (n b : ℕ) : (impbInitM n b).numInputs = n * n * b := by
  dsimp only [impbInitM]; split_ifs <;> simp

lemma impbInitM_numOutputs (n b : ℕ) : (impbInitM n b).numOutputs = impbMatBits n b := by
  dsimp only [impbInitM]; split_ifs <;> simp

def impbMulTrunc (n b : ℕ) : BoolCircuit :=
  let bMat := impbBMat n b
  let matBits := impbMatBits n b
  let raw := intMatMulCircuit n n n bMat
  composeCircuit raw
    (wirePermCircuit raw.numOutputs matBits fun i =>
      let cell := i.1 / bMat
      let bit := i.1 % bMat
      have hcell : cell < n * n := div_lt_of_lt_mul_left i.2
      have hbit : bit < bMat := Nat.mod_lt _ (by dsimp only [bMat, impbBMat]; omega)
      let wOut := 2 * bMat + Nat.log 2 (n + 1) + 2
      have hw : bit < wOut := by omega
      ⟨cell * wOut + bit, by
        rw [intMatMulCircuit_numOutputs]
        exact mul_add_lt_mul_left hcell hw⟩)
    (fun i => Sum.inr ⟨i.1, Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)⟩)

lemma impbMulTrunc_numInputs (n b : ℕ) : (impbMulTrunc n b).numInputs = 2 * impbMatBits n b := by
  dsimp only [impbMulTrunc]; rw [composeCircuit_numInputs, intMatMulCircuit_numInputs]
  dsimp only [impbMatBits]; ring

lemma impbMulTrunc_numOutputs (n b : ℕ) : (impbMulTrunc n b).numOutputs = impbMatBits n b := by
  dsimp only [impbMulTrunc]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]

def impbAllWithId (n b : ℕ) : BoolCircuit :=
  let bMat := impbBMat n b
  let matBits := impbMatBits n b
  let L := Nat.log 2 (n + 1)
  let initM := impbInitM n b
  let mulTruncMat := impbMulTrunc n b
  let chain := pow2ChainCircuit initM mulTruncMat matBits
    (impbInitM_numOutputs n b) (impbMulTrunc_numInputs n b) (impbMulTrunc_numOutputs n b) L
  let idConst : BoolCircuit := constCircuit (n * n * b) matBits fun i =>
    let cell := i.1 / bMat
    let bit := i.1 % bMat
    decide (cell / n = cell % n ∧ bit = 0)
  have hchainIn : chain.numInputs = idConst.numInputs := by
    dsimp only [chain, idConst]
    rw [pow2ChainCircuit_numInputs, constCircuit_numInputs, impbInitM_numInputs]
  shareParCircuit chain idConst hchainIn

def impbPowT (n b t : ℕ) : BoolCircuit :=
  let bMat := impbBMat n b
  let matBits := impbMatBits n b
  let L := Nat.log 2 (n + 1)
  let selectK := shareParArrayCircuit ((L + 1) * matBits + matBits) matBits (L + 1)
    (fun k =>
      let bitOn := (t / 2 ^ k.1) % 2 = 1
      wirePermCircuit ((L + 1) * matBits + matBits) matBits fun bit =>
        if bitOn then
          ⟨k.1 * matBits + bit.1,
            Nat.lt_of_lt_of_le (mul_add_lt_mul_left k.2 bit.2) (Nat.le_add_right _ _)⟩
        else
          ⟨(L + 1) * matBits + bit.1, Nat.add_lt_add_left bit.2 _⟩)
    (fun _ => wirePermCircuit_numInputs _ _ _)
    (fun _ => wirePermCircuit_numOutputs _ _ _)
  let tree := binaryTreeCombineCircuit (L + 1) matBits (impbMulTrunc n b)
    (impbMulTrunc_numInputs n b) (impbMulTrunc_numOutputs n b) fun i =>
      let cell := i.1 / bMat
      let bit := i.1 % bMat
      decide (cell / n = cell % n ∧ bit = 0)
  composeCircuit selectK tree (fun i => Sum.inr ⟨i.1, by
    have hi : i.1 < (L + 1) * matBits :=
      Nat.lt_of_lt_of_eq i.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)
    dsimp only [selectK]; rw [shareParArrayCircuit_numOutputs]; exact hi⟩)

def impbBatch (n b : ℕ) : BoolCircuit :=
  let matBits := impbMatBits n b
  let L := Nat.log 2 (n + 1)
  shareParArrayCircuit ((L + 1) * matBits + matBits) matBits n
    (fun t => impbPowT n b t.1)
    (fun _ => by dsimp only [impbPowT]; rw [composeCircuit_numInputs, shareParArrayCircuit_numInputs])
    (fun _ => by dsimp only [impbPowT]; rw [composeCircuit_numOutputs, binaryTreeCombineCircuit_numOutputs])

private lemma impbInitM_gen :
    HasParamDirectCircuitGen 1 (fun n a => impbInitM n (a 0)) := by
  let cl := isLogspaceComputableFn_closure
  let bFn : ℕ → (Fin 1 → ℕ) → ℕ := fun _ a => a 0
  let nFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n _ => n
  let LFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n _ => Nat.log 2 (n + 1)
  let bMatFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => impbBMat n (a 0)
  let matBitsFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => impbMatBits n (a 0)
  let inBitsFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => n * n * a 0
  have hbFn : IsLogspaceComputableFn 1 bFn := cl.2.1 1 0
  have hnFn : IsLogspaceComputableFn 1 nFn := cl.2.2.1 1
  have hLFn : IsLogspaceComputableFn 1 LFn :=
    cl.2.2.2.2.2.2.2.2.1 1 _ (cl.2.2.2.1 1 _ _ hnFn (cl.1 1 1))
  have hbMatFn : IsLogspaceComputableFn 1 bMatFn :=
    cl.2.2.2.1 1 _ _
      (cl.2.2.2.2.2.1 1 _ _ hnFn
        (cl.2.2.2.1 1 _ _ (cl.2.2.2.1 1 _ _ hbFn hLFn) (cl.1 1 3)))
      (cl.1 1 2)
  have hmatBitsFn : IsLogspaceComputableFn 1 matBitsFn :=
    cl.2.2.2.2.2.1 1 _ _ (cl.2.2.2.2.2.1 1 _ _ hnFn hnFn) hbMatFn
  have hinBitsFn : IsLogspaceComputableFn 1 inBitsFn :=
    cl.2.2.2.2.2.1 1 _ _ (cl.2.2.2.2.2.1 1 _ _ hnFn hnFn) hbFn
  let init0 : ℕ → (Fin 1 → ℕ) → BoolCircuit := fun n a =>
    constCircuit (inBitsFn n a) (matBitsFn n a) (fun _ => false)
  have hinit0 : HasParamDirectCircuitGen 1 init0 :=
    constCircuit_hasParamDirectGen inBitsFn matBitsFn (fun _ _ _ => false) hinBitsFn hmatBitsFn
      (isLogspaceComputableFn_congr (fun n a => by simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_ite, ite_self]) (cl.1 2 0))
  let bNZ : ℕ → (Fin 1 → ℕ) → ℕ := fun _ a => if a 0 = 0 then 1 else a 0
  have hbNZ : IsLogspaceComputableFn 1 bNZ := ifEqI_loc hbFn (cl.1 1 0) (cl.1 1 1) hbFn
  have hbNZ_pos : ∀ n a, 0 < bNZ n a := fun n a => by dsimp only [bNZ]; split_ifs <;> omega
  let inBitsNZ : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => n * n * bNZ n a
  have hinBitsNZ : IsLogspaceComputableFn 1 inBitsNZ :=
    cl.2.2.2.2.2.1 1 _ _ (cl.2.2.2.2.2.1 1 _ _ hnFn hnFn) hbNZ
  let initNZWire (n : ℕ) (a : Fin 1 → ℕ) (idx : Fin (matBitsFn n a)) : Fin (inBitsNZ n a) :=
    let cell := idx.1 / bMatFn n a
    let bit := idx.1 % bMatFn n a
    have hcell : cell < n * n := div_lt_of_lt_mul_left idx.2
    if hbit : bit < bNZ n a then ⟨cell * bNZ n a + bit, mul_add_lt_mul_left hcell hbit⟩
    else ⟨cell * bNZ n a + (bNZ n a - 1), mul_add_lt_mul_left hcell (Nat.sub_lt (hbNZ_pos n a) Nat.zero_lt_one)⟩
  let initNZ : ℕ → (Fin 1 → ℕ) → BoolCircuit := fun n a =>
    wirePermCircuit (inBitsNZ n a) (matBitsFn n a) (initNZWire n a)
  have hinitNZ : HasParamDirectCircuitGen 1 initNZ := by
    refine wirePermCircuit_hasParamDirectGen inBitsNZ matBitsFn initNZWire hinBitsNZ hmatBitsFn ?_
    let bNZ2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => bNZ n fun i => a i.castSucc
    let bMat2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => bMatFn n fun i => a i.castSucc
    let matBits2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => matBitsFn n fun i => a i.castSucc
    have hbNZ2 := isLogspaceComputableFn_weakenLast hbNZ
    have hbMat2 := isLogspaceComputableFn_weakenLast hbMatFn
    have hmatBits2 := isLogspaceComputableFn_weakenLast hmatBitsFn
    let idx' : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a (Fin.last 1)
    have hidx' : IsLogspaceComputableFn 2 idx' := cl.2.1 2 (Fin.last 1)
    have hbMat'_ne : ∀ n a, bMat2 n a ≠ 0 := fun n a => by dsimp only [bMat2, bMatFn, impbBMat]; omega
    let cell' : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => if bMat2 n a = 0 then 0 else idx' n a / bMat2 n a
    let bit' : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => if bMat2 n a = 0 then 0 else idx' n a % bMat2 n a
    have hcell' : IsLogspaceComputableFn 2 cell' := cl.2.2.2.2.2.2.1 2 _ _ hidx' hbMat2
    have hbit' : IsLogspaceComputableFn 2 bit' := cl.2.2.2.2.2.2.2.1 2 _ _ hidx' hbMat2
    have hbr1 : IsLogspaceComputableFn 2 fun n a => cell' n a * bNZ2 n a + bit' n a :=
      cl.2.2.2.1 2 _ _ (cl.2.2.2.2.2.1 2 _ _ hcell' hbNZ2) hbit'
    have hbr2 : IsLogspaceComputableFn 2 fun n a => cell' n a * bNZ2 n a + (bNZ2 n a - 1) :=
      cl.2.2.2.1 2 _ _ (cl.2.2.2.2.2.1 2 _ _ hcell' hbNZ2) (cl.2.2.2.2.1 2 _ _ hbNZ2 (cl.1 2 1))
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtI_loc hidx' hmatBits2 (ifLtI_loc hbit' hbNZ2 hbr1 hbr2) (cl.1 2 0))
    dsimp only [initNZWire, idx', cell', bit', bNZ2, bMat2, matBits2]
    have hne := hbMat'_ne n a
    dsimp only [bMat2] at hne
    by_cases hlt : a (Fin.last 1) < matBitsFn n fun i => a i.castSucc
    · rw [dif_pos hlt, if_pos hlt]; simp only [hne, ↓reduceIte]
      by_cases hbit_lt : a (Fin.last 1) % bMatFn n (fun i => a i.castSucc) < bNZ n fun i => a i.castSucc
      · rw [dif_pos hbit_lt, if_pos hbit_lt]
      · rw [dif_neg hbit_lt, if_neg hbit_lt]
    · rw [dif_neg hlt, if_neg hlt]
  have hite := hasParamDirectCircuitGen_ite bFn init0 initNZ hbFn hinit0 hinitNZ
  refine hasParamDirectCircuitGen_congr_loc (fun n a => ?_) hite
  dsimp only [impbInitM]
  by_cases ha0 : a 0 = 0
  · rw [if_pos ha0, dif_pos ha0]
  · rw [if_neg ha0, dif_neg ha0]
    dsimp only [initNZ]
    refine wirePermCircuit_congr_all (by dsimp only [inBitsNZ, bNZ]; rw [if_neg ha0]) rfl fun idx _ _ => ?_
    dsimp only [initNZWire, bNZ, bMatFn]; simp only [if_neg ha0]
    split_ifs <;> rfl

private lemma impbMulTrunc_gen :
    HasParamDirectCircuitGen 1 (fun n a => impbMulTrunc n (a 0)) := by
  let cl := isLogspaceComputableFn_closure
  let bFn : ℕ → (Fin 1 → ℕ) → ℕ := fun _ a => a 0
  let nFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n _ => n
  let LFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n _ => Nat.log 2 (n + 1)
  let bMatFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => impbBMat n (a 0)
  let matBitsFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => impbMatBits n (a 0)
  have hbFn : IsLogspaceComputableFn 1 bFn := cl.2.1 1 0
  have hnFn : IsLogspaceComputableFn 1 nFn := cl.2.2.1 1
  have hLFn : IsLogspaceComputableFn 1 LFn :=
    cl.2.2.2.2.2.2.2.2.1 1 _ (cl.2.2.2.1 1 _ _ hnFn (cl.1 1 1))
  have hbMatFn : IsLogspaceComputableFn 1 bMatFn :=
    cl.2.2.2.1 1 _ _
      (cl.2.2.2.2.2.1 1 _ _ hnFn
        (cl.2.2.2.1 1 _ _ (cl.2.2.2.1 1 _ _ hbFn hLFn) (cl.1 1 3)))
      (cl.1 1 2)
  have hbMat_ge2 : ∀ n a, 2 ≤ bMatFn n a := fun n a => by dsimp only [bMatFn, impbBMat]; omega
  have hmatBitsFn : IsLogspaceComputableFn 1 matBitsFn :=
    cl.2.2.2.2.2.1 1 _ _ (cl.2.2.2.2.2.1 1 _ _ hnFn hnFn) hbMatFn
  let rawFn : ℕ → (Fin 1 → ℕ) → BoolCircuit := fun n a => intMatMulCircuit n n n (bMatFn n a)
  have hrawFn : HasParamDirectCircuitGen 1 rawFn :=
    intMatMulCircuit_hasParamDirectGen_param nFn nFn nFn bMatFn hnFn hnFn hnFn hbMatFn
  let wOutFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => 2 * bMatFn n a + Nat.log 2 (n + 1) + 2
  let rawOutFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => n * n * wOutFn n a
  have hwOutFn : IsLogspaceComputableFn 1 wOutFn :=
    cl.2.2.2.1 1 _ _ (cl.2.2.2.1 1 _ _ (cl.2.2.2.2.2.1 1 _ _ (cl.1 1 2) hbMatFn) hLFn) (cl.1 1 2)
  have hrawOutFn : IsLogspaceComputableFn 1 rawOutFn :=
    cl.2.2.2.2.2.1 1 _ _ (cl.2.2.2.2.2.1 1 _ _ hnFn hnFn) hwOutFn
  let truncWire (n : ℕ) (a : Fin 1 → ℕ) (idx : Fin (matBitsFn n a)) : Fin (rawOutFn n a) :=
    let cell := idx.1 / bMatFn n a
    let bit := idx.1 % bMatFn n a
    have hcell : cell < n * n := div_lt_of_lt_mul_left idx.2
    have hbit : bit < bMatFn n a := Nat.mod_lt _ (by have := hbMat_ge2 n a; omega)
    ⟨cell * wOutFn n a + bit, mul_add_lt_mul_left hcell (lt_of_lt_of_le hbit (by dsimp only [wOutFn]; omega))⟩
  let truncWireC : ℕ → (Fin 1 → ℕ) → BoolCircuit := fun n a =>
    wirePermCircuit (rawOutFn n a) (matBitsFn n a) (truncWire n a)
  have htruncWireC : HasParamDirectCircuitGen 1 truncWireC := by
    refine wirePermCircuit_hasParamDirectGen rawOutFn matBitsFn truncWire hrawOutFn hmatBitsFn ?_
    let bMat2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => bMatFn n fun i => a i.castSucc
    let wOut2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => wOutFn n fun i => a i.castSucc
    let matBits2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => matBitsFn n fun i => a i.castSucc
    have hbMat2 := isLogspaceComputableFn_weakenLast hbMatFn
    have hwOut2 := isLogspaceComputableFn_weakenLast hwOutFn
    have hmatBits2 := isLogspaceComputableFn_weakenLast hmatBitsFn
    let idx' : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a (Fin.last 1)
    have hidx' : IsLogspaceComputableFn 2 idx' := cl.2.1 2 (Fin.last 1)
    have hne : ∀ n a, bMat2 n a ≠ 0 := fun n a => by dsimp only [bMat2, bMatFn, impbBMat]; omega
    let cell' : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => if bMat2 n a = 0 then 0 else idx' n a / bMat2 n a
    let bit' : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => if bMat2 n a = 0 then 0 else idx' n a % bMat2 n a
    have hcell' : IsLogspaceComputableFn 2 cell' := cl.2.2.2.2.2.2.1 2 _ _ hidx' hbMat2
    have hbit' : IsLogspaceComputableFn 2 bit' := cl.2.2.2.2.2.2.2.1 2 _ _ hidx' hbMat2
    have hval : IsLogspaceComputableFn 2 fun n a => cell' n a * wOut2 n a + bit' n a :=
      cl.2.2.2.1 2 _ _ (cl.2.2.2.2.2.1 2 _ _ hcell' hwOut2) hbit'
    refine isLogspaceComputableFn_congr (fun n a => ?_) (ifLtI_loc hidx' hmatBits2 hval (cl.1 2 0))
    dsimp only [truncWire, idx', cell', bit', bMat2, wOut2, matBits2]
    have hne0 := hne n a
    dsimp only [bMat2] at hne0
    by_cases hlt : a (Fin.last 1) < matBitsFn n fun i => a i.castSucc
    · rw [dif_pos hlt, if_pos hlt]; simp only [hne0, ↓reduceIte]
    · rw [dif_neg hlt, if_neg hlt]
  have hcomp := composeCircuit_inr_id_loc rawFn truncWireC hrawFn htruncWireC (fun n a idx => by
    have hi : idx.1 < rawOutFn n a := Nat.lt_of_lt_of_eq idx.2 (wirePermCircuit_numInputs _ _ _)
    dsimp only [rawFn]; rw [intMatMulCircuit_numOutputs]; exact hi)
  refine hasParamDirectCircuitGen_congr_loc (fun n a => ?_) hcomp
  dsimp only [impbMulTrunc, rawFn, truncWireC]
  refine composeArithmeticCircuit_congr_eq rfl ?_ (fun _ => rfl)
  refine wirePermArithmeticCircuit_congr rfl fun idx _ _ => ?_
  dsimp only [truncWire]; rfl

private lemma impbIdConst_gen :
    HasParamDirectCircuitGen 1 (fun n a =>
      constCircuit (n * n * a 0) (impbMatBits n (a 0)) (fun idx =>
        let cell := idx.1 / impbBMat n (a 0)
        let bit := idx.1 % impbBMat n (a 0)
        decide (cell / n = cell % n ∧ bit = 0))) := by
  let cl := isLogspaceComputableFn_closure
  let bFn : ℕ → (Fin 1 → ℕ) → ℕ := fun _ a => a 0
  let nFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n _ => n
  let LFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n _ => Nat.log 2 (n + 1)
  let bMatFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => impbBMat n (a 0)
  let matBitsFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => impbMatBits n (a 0)
  let inBitsFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => n * n * a 0
  have hbFn : IsLogspaceComputableFn 1 bFn := cl.2.1 1 0
  have hnFn : IsLogspaceComputableFn 1 nFn := cl.2.2.1 1
  have hLFn : IsLogspaceComputableFn 1 LFn :=
    cl.2.2.2.2.2.2.2.2.1 1 _ (cl.2.2.2.1 1 _ _ hnFn (cl.1 1 1))
  have hbMatFn : IsLogspaceComputableFn 1 bMatFn :=
    cl.2.2.2.1 1 _ _
      (cl.2.2.2.2.2.1 1 _ _ hnFn
        (cl.2.2.2.1 1 _ _ (cl.2.2.2.1 1 _ _ hbFn hLFn) (cl.1 1 3)))
      (cl.1 1 2)
  have hmatBitsFn : IsLogspaceComputableFn 1 matBitsFn :=
    cl.2.2.2.2.2.1 1 _ _ (cl.2.2.2.2.2.1 1 _ _ hnFn hnFn) hbMatFn
  have hinBitsFn : IsLogspaceComputableFn 1 inBitsFn :=
    cl.2.2.2.2.2.1 1 _ _ (cl.2.2.2.2.2.1 1 _ _ hnFn hnFn) hbFn
  let idMatBits (n : ℕ) (a : Fin 1 → ℕ) (idx : Fin (matBitsFn n a)) : Bool :=
    let cell := idx.1 / bMatFn n a
    let bit := idx.1 % bMatFn n a
    decide (cell / n = cell % n ∧ bit = 0)
  refine constCircuit_hasParamDirectGen inBitsFn matBitsFn idMatBits hinBitsFn hmatBitsFn ?_
  let bMat2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => bMatFn n fun i => a i.castSucc
  let matBits2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => matBitsFn n fun i => a i.castSucc
  let n2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n _ => n
  have hbMat2 := isLogspaceComputableFn_weakenLast hbMatFn
  have hmatBits2 := isLogspaceComputableFn_weakenLast hmatBitsFn
  have hn2 : IsLogspaceComputableFn 2 n2 := cl.2.2.1 2
  let idx' : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a (Fin.last 1)
  have hidx' : IsLogspaceComputableFn 2 idx' := cl.2.1 2 (Fin.last 1)
  let cell' : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => if bMat2 n a = 0 then 0 else idx' n a / bMat2 n a
  let bit' : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => if bMat2 n a = 0 then 0 else idx' n a % bMat2 n a
  have hcell' : IsLogspaceComputableFn 2 cell' := cl.2.2.2.2.2.2.1 2 _ _ hidx' hbMat2
  have hbit' : IsLogspaceComputableFn 2 bit' := cl.2.2.2.2.2.2.2.1 2 _ _ hidx' hbMat2
  let r' : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => if n2 n a = 0 then 0 else cell' n a / n2 n a
  let c' : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => if n2 n a = 0 then 0 else cell' n a % n2 n a
  have hr' : IsLogspaceComputableFn 2 r' := cl.2.2.2.2.2.2.1 2 _ _ hcell' hn2
  have hc' : IsLogspaceComputableFn 2 c' := cl.2.2.2.2.2.2.2.1 2 _ _ hcell' hn2
  refine isLogspaceComputableFn_congr (fun n a => ?_)
    (ifLtI_loc hidx' hmatBits2
      (ifEqI_loc hr' hc' (ifEqI_loc hbit' (cl.1 2 0) (cl.1 2 1) (cl.1 2 0)) (cl.1 2 0))
      (cl.1 2 0))
  dsimp only [idMatBits, idx', cell', bit', r', c', bMat2, matBits2, bMatFn, matBitsFn, n2]
  simp only [Fin.castSucc_zero]
  have hbMat_ne : impbBMat n (a 0) ≠ 0 := by dsimp only [impbBMat]; omega
  by_cases hlt : a (Fin.last 1) < impbMatBits n (a 0)
  · have hn_ne : n ≠ 0 := by
      intro hn0; dsimp only [impbMatBits] at hlt
      rw [hn0, zero_mul, zero_mul] at hlt; exact Nat.not_lt_zero _ hlt
    rw [dif_pos hlt, if_pos hlt]
    simp only [hbMat_ne, hn_ne, ↓reduceIte]
    by_cases hrc : (a (Fin.last 1) / impbBMat n (a 0)) / n = (a (Fin.last 1) / impbBMat n (a 0)) % n
    · rw [if_pos hrc]
      by_cases hb0 : a (Fin.last 1) % impbBMat n (a 0) = 0
      · rw [if_pos hb0]; exact if_pos (decide_eq_true ⟨hrc, hb0⟩)
      · rw [if_neg hb0]; exact if_neg (by rw [decide_eq_false (fun h => hb0 h.2)]; decide)
    · rw [if_neg hrc]; exact if_neg (by rw [decide_eq_false (fun h => hrc h.1)]; decide)
  · rw [dif_neg hlt, if_neg hlt]

private lemma impbChain_gen :
    HasParamDirectCircuitGen 1 (fun n a =>
      pow2ChainCircuit (impbInitM n (a 0)) (impbMulTrunc n (a 0)) (impbMatBits n (a 0))
        (impbInitM_numOutputs n (a 0)) (impbMulTrunc_numInputs n (a 0))
        (impbMulTrunc_numOutputs n (a 0)) (Nat.log 2 (n + 1))) := by
  let cl := isLogspaceComputableFn_closure
  let bFn : ℕ → (Fin 1 → ℕ) → ℕ := fun _ a => a 0
  let nFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n _ => n
  let LFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n _ => Nat.log 2 (n + 1)
  let bMatFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => impbBMat n (a 0)
  let matBitsFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => impbMatBits n (a 0)
  have hbFn : IsLogspaceComputableFn 1 bFn := cl.2.1 1 0
  have hnFn : IsLogspaceComputableFn 1 nFn := cl.2.2.1 1
  have hLFn : IsLogspaceComputableFn 1 LFn :=
    cl.2.2.2.2.2.2.2.2.1 1 _ (cl.2.2.2.1 1 _ _ hnFn (cl.1 1 1))
  have hbMatFn : IsLogspaceComputableFn 1 bMatFn :=
    cl.2.2.2.1 1 _ _
      (cl.2.2.2.2.2.1 1 _ _ hnFn
        (cl.2.2.2.1 1 _ _ (cl.2.2.2.1 1 _ _ hbFn hLFn) (cl.1 1 3)))
      (cl.1 1 2)
  have hmatBitsFn : IsLogspaceComputableFn 1 matBitsFn :=
    cl.2.2.2.2.2.1 1 _ _ (cl.2.2.2.2.2.1 1 _ _ hnFn hnFn) hbMatFn
  refine pow2ChainCircuit_preserve_paramDirectGen
    (fun n a => impbInitM n (a 0)) (fun n a => impbMulTrunc n (a 0)) matBitsFn
    (fun n a => impbInitM_numOutputs n (a 0)) (fun n a => impbMulTrunc_numInputs n (a 0))
    (fun n a => impbMulTrunc_numOutputs n (a 0)) LFn impbInitM_gen impbMulTrunc_gen
    hmatBitsFn hLFn fun K => ?_
  refine ⟨1, fun n a _ => ?_⟩
  rw [pow_one]
  exact lt_of_le_of_lt (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)) (Nat.lt_succ_self (n + 1))

private lemma impbAllWithId_gen :
    HasParamDirectCircuitGen 1 (fun n a => impbAllWithId n (a 0)) := by
  have hchainIn : ∀ n (a : Fin 1 → ℕ),
      (pow2ChainCircuit (impbInitM n (a 0)) (impbMulTrunc n (a 0)) (impbMatBits n (a 0))
        (impbInitM_numOutputs n (a 0)) (impbMulTrunc_numInputs n (a 0))
        (impbMulTrunc_numOutputs n (a 0)) (Nat.log 2 (n + 1))).numInputs = n * n * a 0 := by
    intro n a
    rw [pow2ChainCircuit_numInputs, impbInitM_numInputs]
  have hgen := shareParCircuit_preserve_paramDirectGen
    (fun n a => pow2ChainCircuit (impbInitM n (a 0)) (impbMulTrunc n (a 0)) (impbMatBits n (a 0))
      (impbInitM_numOutputs n (a 0)) (impbMulTrunc_numInputs n (a 0))
      (impbMulTrunc_numOutputs n (a 0)) (Nat.log 2 (n + 1)))
    (fun n a => constCircuit (n * n * a 0) (impbMatBits n (a 0)) fun idx =>
      let cell := idx.1 / impbBMat n (a 0)
      let bit := idx.1 % impbBMat n (a 0)
      decide (cell / n = cell % n ∧ bit = 0))
    hchainIn impbChain_gen impbIdConst_gen
  exact hgen

private lemma impbPowT_gen :
    HasParamDirectCircuitGen 2 (fun n a => impbPowT n (a 0) (a 1)) := by
  let cl := isLogspaceComputableFn_closure
  let bFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a 0
  let tFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a 1
  let nFn : ℕ → (Fin 2 → ℕ) → ℕ := fun n _ => n
  let L2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n _ => Nat.log 2 (n + 1)
  let bMat2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => impbBMat n (a 0)
  let matBits2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => impbMatBits n (a 0)
  let niSel2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => (L2 n a + 1) * matBits2 n a + matBits2 n a
  have hbFn : IsLogspaceComputableFn 2 bFn := cl.2.1 2 0
  have hnFn : IsLogspaceComputableFn 2 nFn := cl.2.2.1 2
  have hL2 : IsLogspaceComputableFn 2 L2 :=
    cl.2.2.2.2.2.2.2.2.1 2 _ (cl.2.2.2.1 2 _ _ hnFn (cl.1 2 1))
  have hbMat2 : IsLogspaceComputableFn 2 bMat2 :=
    cl.2.2.2.1 2 _ _
      (cl.2.2.2.2.2.1 2 _ _ hnFn
        (cl.2.2.2.1 2 _ _ (cl.2.2.2.1 2 _ _ hbFn hL2) (cl.1 2 3)))
      (cl.1 2 2)
  have hmatBits2 : IsLogspaceComputableFn 2 matBits2 :=
    cl.2.2.2.2.2.1 2 _ _ (cl.2.2.2.2.2.1 2 _ _ hnFn hnFn) hbMat2
  have hniSel2 : IsLogspaceComputableFn 2 niSel2 :=
    cl.2.2.2.1 2 _ _ (cl.2.2.2.2.2.1 2 _ _ (cl.2.2.2.1 2 _ _ hL2 (cl.1 2 1)) hmatBits2) hmatBits2
  let niSel3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => niSel2 n fun i => a i.castSucc
  let matBits3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => matBits2 n fun i => a i.castSucc
  let L3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => L2 n fun i => a i.castSucc
  have hniSel3 := isLogspaceComputableFn_weakenLast hniSel2
  have hmatBits3 := isLogspaceComputableFn_weakenLast hmatBits2
  have hL3 := isLogspaceComputableFn_weakenLast hL2
  let selectWire (n : ℕ) (a : Fin 3 → ℕ) (bit : Fin (matBits3 n a)) : Fin (niSel3 n a) :=
    let t := a 1
    let k := a (Fin.last 2)
    if hk : k < L3 n a + 1 then
      if (t / 2 ^ k) % 2 = 1 then
        ⟨k * matBits3 n a + bit.1,
          Nat.lt_of_lt_of_le (mul_add_lt_mul_left hk bit.2) (Nat.le_add_right _ _)⟩
      else ⟨(L3 n a + 1) * matBits3 n a + bit.1, Nat.add_lt_add_left bit.2 _⟩
    else ⟨(L3 n a + 1) * matBits3 n a + bit.1, Nat.add_lt_add_left bit.2 _⟩
  let selectElem : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    wirePermCircuit (niSel3 n a) (matBits3 n a) (selectWire n a)
  have hselectElem : HasParamDirectCircuitGen 3 selectElem := by
    refine wirePermCircuit_hasParamDirectGen niSel3 matBits3 selectWire hniSel3 hmatBits3 ?_
    let t4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ a => a 1
    let k4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ a => a (Fin.last 2).castSucc
    let bit4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ a => a (Fin.last 3)
    let L4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n a => L3 n (fun i => a i.castSucc)
    let matBits4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n a => matBits3 n (fun i => a i.castSucc)
    have hL4 := isLogspaceComputableFn_weakenLast hL3
    have hmatBits4 := isLogspaceComputableFn_weakenLast hmatBits3
    have ht4 : IsLogspaceComputableFn 4 t4 := cl.2.1 4 1
    have hk4 : IsLogspaceComputableFn 4 k4 := cl.2.1 4 (Fin.last 2).castSucc
    have hbit4 : IsLogspaceComputableFn 4 bit4 := cl.2.1 4 (Fin.last 3)
    have hbtest4 : IsLogspaceComputableFn 4 fun n a => (t4 n a / 2 ^ k4 n a) % 2 :=
      isLogspaceComputableFn_bitTest t4 k4 ht4 hk4 fun K => ⟨K, fun n a ha => le_of_lt (ha 1)⟩
    have hbrT : IsLogspaceComputableFn 4 fun n a => k4 n a * matBits4 n a + bit4 n a :=
      cl.2.2.2.1 4 _ _ (cl.2.2.2.2.2.1 4 _ _ hk4 hmatBits4) hbit4
    have hbrF : IsLogspaceComputableFn 4 fun n a => (L4 n a + 1) * matBits4 n a + bit4 n a :=
      cl.2.2.2.1 4 _ _ (cl.2.2.2.2.2.1 4 _ _ (cl.2.2.2.1 4 _ _ hL4 (cl.1 4 1)) hmatBits4) hbit4
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtI_loc hbit4 hmatBits4
        (ifLtI_loc hk4 (cl.2.2.2.1 4 _ _ hL4 (cl.1 4 1))
          (ifEqI_loc hbtest4 (cl.1 4 1) hbrT hbrF) hbrF)
        (cl.1 4 0))
    dsimp only [selectWire, t4, k4, bit4, matBits4, L4, matBits3, L3, matBits2, L2]
    simp only [Fin.castSucc_zero]
    by_cases hbit_lt : a (Fin.last 3) < impbMatBits n (a 0)
    · rw [dif_pos hbit_lt, if_pos hbit_lt]
      by_cases hk_lt : a (Fin.last 2).castSucc < Nat.log 2 (n + 1) + 1
      · rw [dif_pos hk_lt, if_pos hk_lt]
        have ha1 : a (Fin.castSucc (1 : Fin 3)) = a (1 : Fin 4) := rfl
        rw [ha1]
        by_cases hb1 : (a 1 / 2 ^ a (Fin.last 2).castSucc) % 2 = 1
        · rw [if_pos hb1, if_pos hb1]
        · rw [if_neg hb1, if_neg hb1]
      · rw [dif_neg hk_lt, if_neg hk_lt]
    · rw [dif_neg hbit_lt, if_neg hbit_lt]
  let selectK : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    shareParArrayCircuit (niSel2 n a) (matBits2 n a) (L2 n a + 1)
      (fun k => selectElem n (Fin.snoc a k.1))
      (fun k => by
        dsimp only [selectElem]; rw [wirePermCircuit_numInputs]
        dsimp only [niSel3, niSel2, L2, matBits2, impbMatBits, impbBMat]
        have h0 : (Fin.snoc (α := fun _ => ℕ) a k.1) (Fin.castSucc (0 : Fin 2)) = a 0 := by simp
        rw [h0])
      (fun k => by
        dsimp only [selectElem]; rw [wirePermCircuit_numOutputs]
        dsimp only [matBits3, matBits2, impbMatBits, impbBMat]
        have h0 : (Fin.snoc (α := fun _ => ℕ) a k.1) (Fin.castSucc (0 : Fin 2)) = a 0 := by simp
        rw [h0])
  have hselectK : HasParamDirectCircuitGen 2 selectK :=
    shareParArrayCircuit_preserve_paramDirectGen niSel2 matBits2 (fun n a => L2 n a + 1) selectElem
      hniSel2 hmatBits2 (cl.2.2.2.1 2 _ _ hL2 (cl.1 2 1)) hselectElem
      (fun n a k => by
        dsimp only [selectElem]; rw [wirePermCircuit_numInputs]
        dsimp only [niSel3, niSel2, L2, matBits2, impbMatBits, impbBMat]
        have h0 : (Fin.snoc (α := fun _ => ℕ) a k.1) (Fin.castSucc (0 : Fin 2)) = a 0 := by simp
        rw [h0])
      (fun n a k => by
        dsimp only [selectElem]; rw [wirePermCircuit_numOutputs]
        dsimp only [matBits3, matBits2, impbMatBits, impbBMat]
        have h0 : (Fin.snoc (α := fun _ => ℕ) a k.1) (Fin.castSucc (0 : Fin 2)) = a 0 := by simp
        rw [h0])
  let mulTrunc2 : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a => impbMulTrunc n (a 0)
  have hmulTrunc2 : HasParamDirectCircuitGen 2 mulTrunc2 :=
    hasParamDirectCircuitGen_compVec (fun n p => impbMulTrunc n (p 0)) impbMulTrunc_gen
      (fun _ _ a => a 0) (fun _ => cl.2.1 2 0)
  let idMatBits2 (n : ℕ) (a : Fin 2 → ℕ) (idx : Fin (matBits2 n a)) : Bool :=
    let cell := idx.1 / bMat2 n a
    let bit := idx.1 % bMat2 n a
    decide (cell / n = cell % n ∧ bit = 0)
  let tree2 : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    binaryTreeCombineCircuit (L2 n a + 1) (matBits2 n a) (mulTrunc2 n a)
      (impbMulTrunc_numInputs n (a 0)) (impbMulTrunc_numOutputs n (a 0)) (idMatBits2 n a)
  have htree2 : HasParamDirectCircuitGen 2 tree2 := by
    refine binaryTreeCombineCircuit_preserve_paramDirectGen 2 (fun n a => L2 n a + 1) matBits2 mulTrunc2
      (fun n a => impbMulTrunc_numInputs n (a 0)) (fun n a => impbMulTrunc_numOutputs n (a 0))
      idMatBits2 (cl.2.2.2.1 2 _ _ hL2 (cl.1 2 1)) hmatBits2 hmulTrunc2 ?_
    let bMat3 := isLogspaceComputableFn_weakenLast hbMat2
    let matBits3' := isLogspaceComputableFn_weakenLast hmatBits2
    let n3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n _ => n
    have hn3 : IsLogspaceComputableFn 3 n3 := cl.2.2.1 3
    let idx' : ℕ → (Fin 3 → ℕ) → ℕ := fun _ a => a (Fin.last 2)
    have hidx' : IsLogspaceComputableFn 3 idx' := cl.2.1 3 (Fin.last 2)
    let bMat3Fn : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => bMat2 n fun i => a i.castSucc
    let matBits3Fn : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => matBits2 n fun i => a i.castSucc
    let cell' : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => if bMat3Fn n a = 0 then 0 else idx' n a / bMat3Fn n a
    let bit' : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => if bMat3Fn n a = 0 then 0 else idx' n a % bMat3Fn n a
    have hcell' : IsLogspaceComputableFn 3 cell' := cl.2.2.2.2.2.2.1 3 _ _ hidx' bMat3
    have hbit' : IsLogspaceComputableFn 3 bit' := cl.2.2.2.2.2.2.2.1 3 _ _ hidx' bMat3
    let r' : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => if n3 n a = 0 then 0 else cell' n a / n3 n a
    let c' : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => if n3 n a = 0 then 0 else cell' n a % n3 n a
    have hr' : IsLogspaceComputableFn 3 r' := cl.2.2.2.2.2.2.1 3 _ _ hcell' hn3
    have hc' : IsLogspaceComputableFn 3 c' := cl.2.2.2.2.2.2.2.1 3 _ _ hcell' hn3
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtI_loc hidx' matBits3'
        (ifEqI_loc hr' hc' (ifEqI_loc hbit' (cl.1 3 0) (cl.1 3 1) (cl.1 3 0)) (cl.1 3 0))
        (cl.1 3 0))
    dsimp only [idMatBits2, idx', cell', bit', r', c', bMat3Fn, matBits3Fn, bMat2, matBits2, n3]
    simp only [Fin.castSucc_zero]
    have hbMat_ne : impbBMat n (a 0) ≠ 0 := by dsimp only [impbBMat]; omega
    by_cases hlt : a (Fin.last 2) < impbMatBits n (a 0)
    · have hn_ne : n ≠ 0 := by
        intro hn0; dsimp only [impbMatBits] at hlt
        rw [hn0, zero_mul, zero_mul] at hlt; exact Nat.not_lt_zero _ hlt
      rw [dif_pos hlt, if_pos hlt]
      simp only [hbMat_ne, hn_ne, ↓reduceIte]
      by_cases hrc : (a (Fin.last 2) / impbBMat n (a 0)) / n = (a (Fin.last 2) / impbBMat n (a 0)) % n
      · rw [if_pos hrc]
        by_cases hb0 : a (Fin.last 2) % impbBMat n (a 0) = 0
        · rw [if_pos hb0]; exact if_pos (decide_eq_true ⟨hrc, hb0⟩)
        · rw [if_neg hb0]; exact if_neg (by rw [decide_eq_false (fun h => hb0 h.2)]; decide)
      · rw [if_neg hrc]; exact if_neg (by rw [decide_eq_false (fun h => hrc h.1)]; decide)
    · rw [dif_neg hlt, if_neg hlt]
  have hcomp := composeCircuit_inr_id_loc selectK tree2 hselectK htree2 (fun n a idx => by
    have hi : idx.1 < (L2 n a + 1) * matBits2 n a :=
      Nat.lt_of_lt_of_eq idx.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)
    dsimp only [selectK]; rw [shareParArrayCircuit_numOutputs]; exact hi)
  refine hasParamDirectCircuitGen_congr_loc (fun n a => ?_) hcomp
  dsimp only [impbPowT]
  refine composeArithmeticCircuit_congr_eq ?_ rfl (fun _ => rfl)
  dsimp only [selectK]
  refine shareParArrayArithmeticCircuit_congr _ _ _ _ _ _ _ _ _ fun k => ?_
  dsimp only [selectElem, niSel3, niSel2, matBits3, matBits2, L3, L2]
  refine wirePermArithmeticCircuit_congr rfl fun bit _ _ => ?_
  dsimp only [selectWire, L3, L2, matBits3, matBits2]
  have h1 : (Fin.snoc (α := fun _ => ℕ) a k.1) 1 = a 1 := by
    rw [show (1 : Fin 3) = Fin.castSucc (1 : Fin 2) from rfl, Fin.snoc_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, h1]
  split_ifs with hk <;> first | rfl | exact absurd k.isLt hk

private lemma impbBatch_gen :
    HasParamDirectCircuitGen 1 (fun n a => impbBatch n (a 0)) := by
  let cl := isLogspaceComputableFn_closure
  let bFn : ℕ → (Fin 1 → ℕ) → ℕ := fun _ a => a 0
  let nFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n _ => n
  let LFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n _ => Nat.log 2 (n + 1)
  let bMatFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => impbBMat n (a 0)
  let matBitsFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => impbMatBits n (a 0)
  have hbFn : IsLogspaceComputableFn 1 bFn := cl.2.1 1 0
  have hnFn : IsLogspaceComputableFn 1 nFn := cl.2.2.1 1
  have hLFn : IsLogspaceComputableFn 1 LFn :=
    cl.2.2.2.2.2.2.2.2.1 1 _ (cl.2.2.2.1 1 _ _ hnFn (cl.1 1 1))
  have hbMatFn : IsLogspaceComputableFn 1 bMatFn :=
    cl.2.2.2.1 1 _ _
      (cl.2.2.2.2.2.1 1 _ _ hnFn
        (cl.2.2.2.1 1 _ _ (cl.2.2.2.1 1 _ _ hbFn hLFn) (cl.1 1 3)))
      (cl.1 1 2)
  have hmatBitsFn : IsLogspaceComputableFn 1 matBitsFn :=
    cl.2.2.2.2.2.1 1 _ _ (cl.2.2.2.2.2.1 1 _ _ hnFn hnFn) hbMatFn
  have hgen := shareParArrayCircuit_preserve_paramDirectGen
    (fun n a => (LFn n a + 1) * matBitsFn n a + matBitsFn n a) matBitsFn nFn
    (fun n p => impbPowT n (p 0) (p 1))
    (cl.2.2.2.1 1 _ _ (cl.2.2.2.2.2.1 1 _ _ (cl.2.2.2.1 1 _ _ hLFn (cl.1 1 1)) hmatBitsFn) hmatBitsFn)
    hmatBitsFn hnFn impbPowT_gen
    (fun n a k => by dsimp only [impbPowT]; rw [composeCircuit_numInputs, shareParArrayCircuit_numInputs]; rfl)
    (fun n a k => by dsimp only [impbPowT]; rw [composeCircuit_numOutputs, binaryTreeCombineCircuit_numOutputs]; rfl)
  refine hasParamDirectCircuitGen_congr_loc (fun n a => ?_) hgen
  dsimp only [impbBatch]
  refine shareParArrayArithmeticCircuit_congr _ _ n _ _ _ _ _ _ fun t => ?_
  have h0 : (Fin.snoc (α := fun _ => ℕ) a t.1) 0 = a 0 := by
    rw [show (0 : Fin 2) = Fin.castSucc (0 : Fin 1) from rfl, Fin.snoc_castSucc]
  have h1 : (Fin.snoc (α := fun _ => ℕ) a t.1) 1 = t.1 := by
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  rw [h0, h1]

lemma intMatPowBatchCircuit_hasParamDirectGen :
    HasParamDirectCircuitGen 1 (fun n a => intMatPowBatchCircuit n (a 0)) := by
  have hfull := composeCircuit_inr_id_loc
    (fun n a => impbAllWithId n (a 0)) (fun n a => impbBatch n (a 0))
    impbAllWithId_gen impbBatch_gen (fun n a idx => by
      have hi : idx.1 < (Nat.log 2 (n + 1) + 1) * impbMatBits n (a 0) + impbMatBits n (a 0) := by
        dsimp only [impbBatch] at idx
        exact Nat.lt_of_lt_of_eq idx.2 (shareParArrayCircuit_numInputs _ _ _ _ _ _)
      dsimp only [impbAllWithId]
      rw [shareParCircuit_numOutputs, pow2ChainCircuit_numOutputs, constCircuit_numOutputs]; exact hi)
  refine hasParamDirectCircuitGen_congr_loc (fun n a => ?_) hfull
  have hmul : impbMulTrunc n (a 0) =
      composeCircuit (intMatMulCircuit n n n (impbBMat n (a 0)))
        (wirePermCircuit (intMatMulCircuit n n n (impbBMat n (a 0))).numOutputs (impbMatBits n (a 0)) fun i =>
          ⟨i.1 / impbBMat n (a 0) * (2 * impbBMat n (a 0) + Nat.log 2 (n + 1) + 2) + i.1 % impbBMat n (a 0), by
            have hi := i.2
            dsimp only [impbMatBits] at hi
            have hcell : i.1 / impbBMat n (a 0) < n * n := div_lt_of_lt_mul_left hi
            have hbit : i.1 % impbBMat n (a 0) < impbBMat n (a 0) := Nat.mod_lt _ (by dsimp only [impbBMat]; omega)
            have hw : i.1 % impbBMat n (a 0) < 2 * impbBMat n (a 0) + Nat.log 2 (n + 1) + 2 := by omega
            exact Nat.lt_of_lt_of_eq (mul_add_lt_mul_left hcell hw) (intMatMulCircuit_numOutputs n n n (impbBMat n (a 0))).symm⟩)
        (fun i => Sum.inr ⟨i.1, by
          have hi : i.1 < n * n * (2 * impbBMat n (a 0) + Nat.log 2 (n + 1) + 2) :=
            Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
          exact Nat.lt_of_lt_of_eq hi (intMatMulCircuit_numOutputs n n n (impbBMat n (a 0))).symm⟩) := rfl
  dsimp only [intMatPowBatchCircuit]
  refine composeArithmeticCircuit_congr_eq ?_ ?_ (fun _ => rfl)
  · dsimp only [impbAllWithId]
    refine shareParArithmeticCircuit_congr_eq ?_ rfl
    refine pow2ChainCircuit_congr_eq (impbMatBits n (a 0)) (Nat.log 2 (n + 1)) ?_ hmul
    dsimp only [impbInitM]; rfl
  · dsimp only [impbBatch]
    refine shareParArrayArithmeticCircuit_congr _ _ n _ _ _ _ _ _ fun t => ?_
    dsimp only [impbPowT]
    refine composeArithmeticCircuit_congr_eq ?_ ?_ (fun _ => rfl)
    · refine shareParArrayArithmeticCircuit_congr _ _ (Nat.log 2 (n + 1) + 1) _ _ _ _ _ _ fun k => ?_
      exact wirePermArithmeticCircuit_congr rfl fun _ _ _ => by split_ifs <;> rfl
    · exact binaryTreeCombineCircuit_congr_eq (Nat.log 2 (n + 1) + 1) (impbMatBits n (a 0)) hmul rfl

lemma intMatPowBatchCircuit_size :
    ∃ p : Polynomial ℕ, ∀ n b, (intMatPowBatchCircuit n b).size ≤ p.eval (n + b) := by
  obtain ⟨pmm, hpmm⟩ := intMatMulCircuit_size
  let B : Polynomial ℕ := (Polynomial.X + Polynomial.C 4) ^ 2
  let M : Polynomial ℕ := (Polynomial.X ^ 2) * B
  let R : Polynomial ℕ := pmm.comp (Polynomial.C 3 * Polynomial.X + B) + M
  let P : Polynomial ℕ :=
    (Polynomial.X + 1) * (M + R) + M +
      Polynomial.X * ((Polynomial.X + 1) * (M + 1) + (Polynomial.C 2 * (Polynomial.X + 1) * (R + 1) + Polynomial.C 2 * M) + 1)
  refine ⟨P, fun n b => ?_⟩
  let S := n + b
  have hnS : n ≤ S := by omega
  have hbS : b ≤ S := by omega
  let bMat := n * (b + Nat.log 2 (n + 1) + 3) + 2
  let matBits := n * n * bMat
  let L := Nat.log 2 (n + 1)
  have hlog_le : L ≤ n := by
    by_cases hn0 : n = 0
    · simp [L, hn0]
    · have hpow : n + 1 ≤ 2 ^ n := by
        clear P B M R hpmm
        induction n with
        | zero => omega
        | succ m ih =>
          cases m with
          | zero => simp
          | succ m' =>
            have ih' := ih (by omega)
            rw [pow_succ']
            omega
      have hlog : Nat.log 2 (n + 1) ≤ Nat.log 2 (2 ^ n) := Nat.log_mono_right hpow
      rw [Nat.log_pow (by norm_num)] at hlog
      exact hlog
  have hbMat_le : bMat ≤ B.eval S := by
    dsimp only [bMat, B]
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    have h1 : b + L + 3 ≤ S + 4 := by omega
    have h2 : n * (b + L + 3) ≤ S * (S + 4) := Nat.mul_le_mul hnS h1
    nlinarith
  have hmatBits_le : matBits ≤ M.eval S := by
    dsimp only [matBits, M]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    exact Nat.mul_le_mul (by nlinarith) hbMat_le
  have hraw_le : (intMatMulCircuit n n n bMat).size ≤ pmm.eval (3 * S + B.eval S) :=
    le_trans (hpmm n n n bMat) (nat_poly_eval_mono pmm (by omega))
  have hmulTrunc_le : (intMatMulCircuit n n n bMat).size + matBits ≤ R.eval S := by
    dsimp only [R]
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact Nat.add_le_add hraw_le hmatBits_le
  have h2L : 2 ^ L ≤ S + 1 :=
    le_trans (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)) (by omega)
  dsimp only [intMatPowBatchCircuit]
  rw [composeCircuit_size, shareParCircuit_size, constCircuit_size]
  dsimp only [P]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  refine Nat.add_le_add (Nat.add_le_add ?_ hmatBits_le) ?_
  · refine le_trans (pow2ChainCircuit_size _ _ matBits _ _ _ L) ?_
    refine Nat.mul_le_mul h2L (Nat.add_le_add ?_ ?_)
    · by_cases hb0 : b = 0
      · rw [dif_pos hb0, constCircuit_size]; exact hmatBits_le
      · rw [dif_neg hb0, wirePermCircuit_size]; exact hmatBits_le
    · rw [composeCircuit_size, wirePermCircuit_size]; exact hmulTrunc_le
  · refine le_trans (shareParArrayCircuit_size_le _ matBits n _ _ _
      ((S + 1) * (M.eval S + 1) + (2 * (S + 1) * (R.eval S + 1) + 2 * M.eval S)) fun t => ?_)
      (Nat.mul_le_mul_right _ hnS)
    rw [composeCircuit_size]
    refine Nat.add_le_add ?_ ?_
    · refine le_trans (shareParArrayCircuit_size_le _ matBits (L + 1) _ _ _ (M.eval S) fun k => ?_) ?_
      · rw [wirePermCircuit_size]; exact hmatBits_le
      · exact Nat.mul_le_mul_right _ (by omega)
    · refine le_trans (binaryTreeCombineCircuit_size (L + 1) matBits _ _ _ _) ?_
      rw [composeCircuit_size, wirePermCircuit_size]
      have hmax : max ((intMatMulCircuit n n n bMat).size + matBits) 1 ≤ R.eval S + 1 :=
        max_le (le_trans hmulTrunc_le (Nat.le_add_right _ 1)) (Nat.le_add_left 1 _)
      exact Nat.add_le_add
        (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) hmax)
        (Nat.mul_le_mul_left 2 hmatBits_le)

lemma intMatPowBatchCircuit_circuitDepth :
    ∃ c : ℕ, ∀ n b, (intMatPowBatchCircuit n b).circuitDepth ≤
      c * Nat.log 2 (n + 2) * Nat.log 2 (n * b + n + 2) := by
  obtain ⟨dmm, hdmm⟩ := intMatMulCircuit_circuitDepth
  refine ⟨16 * dmm + 16, fun n b => ?_⟩
  let bMat := n * (b + Nat.log 2 (n + 1) + 3) + 2
  let matBits := n * n * bMat
  let L := Nat.log 2 (n + 1)
  have hmul_d : ∀ (f : Fin matBits → Fin (intMatMulCircuit n n n bMat).numOutputs)
      (w : Fin (wirePermCircuit (intMatMulCircuit n n n bMat).numOutputs matBits f).numInputs →
        Fin (intMatMulCircuit n n n bMat).numInputs ⊕ Fin (intMatMulCircuit n n n bMat).numOutputs),
      (composeCircuit (intMatMulCircuit n n n bMat)
        (wirePermCircuit (intMatMulCircuit n n n bMat).numOutputs matBits f) w).circuitDepth ≤
      dmm * Nat.log 2 (n + bMat + 2) + 1 := by
    intro f w
    refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    rw [wirePermCircuit_circuitDepth]
    exact Nat.add_le_add_right (Nat.add_le_add_right (hdmm n n n bMat) 1) 0
  have hall_d : ∀ (initC sqC : BoolCircuit) (hi : initC.numOutputs = matBits)
      (hsi : sqC.numInputs = 2 * matBits) (hso : sqC.numOutputs = matBits)
      (idC : BoolCircuit) (hid : (pow2ChainCircuit initC sqC matBits hi hsi hso L).numInputs = idC.numInputs),
      initC.circuitDepth = 0 →
      sqC.circuitDepth ≤ dmm * Nat.log 2 (n + bMat + 2) + 1 →
      idC.circuitDepth = 0 →
      (shareParCircuit (pow2ChainCircuit initC sqC matBits hi hsi hso L) idC hid).circuitDepth ≤
      L * (dmm * Nat.log 2 (n + bMat + 2) + 2) := by
    intro initC sqC hi hsi hso idC hid hinit_d hsq_d hid_d
    refine le_trans (shareParCircuit_circuitDepth _ _ _) ?_
    rw [hid_d]
    refine max_le ?_ (Nat.zero_le _)
    rw [pow2ChainCircuit_circuitDepth, hinit_d, zero_add]
    refine Nat.mul_le_mul_left L ?_
    split_ifs <;> omega
  dsimp only [intMatPowBatchCircuit]
  refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
  by_cases hn0 : n = 0
  · subst hn0
    have hL0 : L = 0 := by simp [L]
    have hlog2 : Nat.log 2 2 = 1 := by decide
    simp only [zero_mul, zero_add, hlog2, mul_one]
    refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right ?_ 1)
      (shareParArrayCircuit_circuitDepth_le _ _ 0 _ _ _ 0 fun i => Fin.elim0 i))
      (show 0 + 1 + 0 ≤ 16 * dmm + 16 by omega)
    · refine le_trans (shareParCircuit_circuitDepth _ _ _) ?_
      rw [constCircuit_circuitDepth, pow2ChainCircuit_circuitDepth]
      refine max_le ?_ (Nat.zero_le _)
      refine le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_eq (Nat.log_one_right 2))) (Nat.le_of_eq (zero_mul _))) _) ?_
      rw [add_zero]
      by_cases hb0 : b = 0
      · rw [dif_pos hb0, constCircuit_circuitDepth]
      · rw [dif_neg hb0, wirePermCircuit_circuitDepth]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hlog_n : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by norm_num) (by omega)
    have hlog_nb : 1 ≤ Nat.log 2 (n * b + n + 2) := Nat.log_pos (by norm_num) (by omega)
    have hL_le : L ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
    have hlog_n1_le : Nat.log 2 (n + 1) ≤ n := by
      have hpow : ∀ m : ℕ, 1 ≤ m → m + 1 ≤ 2 ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero => simp
          | succ k' =>
            have hk' := ih (by omega)
            rw [pow_succ']
            omega
      have h1 := @Nat.log_mono_right 2 _ _ (hpow n hn1)
      rwa [Nat.log_pow (by norm_num)] at h1
    have hL2_le : Nat.log 2 (L + 2) + 1 ≤ 2 * Nat.log 2 (n + 2) := by
      have h1 : Nat.log 2 (L + 2) ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by dsimp only [L]; omega)
      omega
    have harg_le : n + bMat + 2 ≤ (n * b + n + 2) ^ 2 := by
      dsimp only [bMat]
      have h1 : n + (n * (b + Nat.log 2 (n + 1) + 3) + 2) + 2 ≤ n * b + n * n + 4 * n + 4 := by
        have := Nat.mul_le_mul_left n hlog_n1_le
        nlinarith
      have h2 : n * b + n * n + 4 * n + 4 ≤ (n * b + n + 2) ^ 2 :=
        calc n * b + n * n + 4 * n + 4
            ≤ n * b + n * n + 4 * n + 4 + ((n * b) ^ 2 + 2 * (n * b) * n + 3 * (n * b)) := Nat.le_add_right _ _
          _ = (n * b + n + 2) ^ 2 := by ring
      exact le_trans h1 h2
    have hlog_bMat : Nat.log 2 (n + bMat + 2) ≤ 4 * Nat.log 2 (n * b + n + 2) := by
      have hpow_x := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n * b + n + 2)
      have hsq : (n * b + n + 2) ^ 2 ≤ 2 ^ (2 * (Nat.log 2 (n * b + n + 2) + 1)) := by
        calc (n * b + n + 2) ^ 2 ≤ (2 ^ (Nat.log 2 (n * b + n + 2) + 1)) ^ 2 :=
              Nat.pow_le_pow_left (le_of_lt hpow_x) 2
          _ = 2 ^ (2 * (Nat.log 2 (n * b + n + 2) + 1)) := by rw [← pow_mul, mul_comm]
      have hmono := @Nat.log_mono_right 2 _ _ (le_trans harg_le hsq)
      rw [Nat.log_pow (by norm_num)] at hmono
      omega
    let B1 := Nat.log 2 (n + 2) * (4 * dmm * Nat.log 2 (n * b + n + 2) + 2)
    let B2 := 2 * Nat.log 2 (n + 2) * (4 * dmm * Nat.log 2 (n * b + n + 2) + 2) + 2
    have hadd : ∀ {x y : ℕ}, x ≤ B1 → y ≤ B2 →
        x + 1 + y ≤ (16 * dmm + 16) * Nat.log 2 (n + 2) * Nat.log 2 (n * b + n + 2) := by
      intro x y hx hy; dsimp only [B1, B2] at hx hy; nlinarith [hlog_n, hlog_nb]
    refine hadd ?_ ?_
    · refine le_trans (hall_d _ _ _ _ _ _ _ ?_ (hmul_d _ _) (constCircuit_circuitDepth _ _ _))
        (Nat.mul_le_mul hL_le (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left dmm hlog_bMat) 2) (le_of_eq (by ring))))
      by_cases hb0 : b = 0
      · rw [dif_pos hb0, constCircuit_circuitDepth]
      · rw [dif_neg hb0, wirePermCircuit_circuitDepth]
    · refine shareParArrayCircuit_circuitDepth_le _ _ n _ _ _ B2 fun t => ?_
      refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
      have hmul_tree := Nat.mul_le_mul hL2_le
        (Nat.add_le_add_right (Nat.mul_le_mul_left dmm hlog_bMat) 2)
      refine le_trans (Nat.add_le_add
        (Nat.add_le_add_right
          (shareParArrayCircuit_circuitDepth_le _ _ _ _ _ _ 0 fun _ => by rw [wirePermCircuit_circuitDepth]) 1)
        (le_trans (binaryTreeCombineCircuit_circuitDepth (L + 1) matBits _ _ _ _)
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hmul_d _ _) 1)) 1))) ?_
      dsimp only [B2]
      nlinarith [hmul_tree, hlog_n, hlog_nb]



/- **Samuelson–Berkowitz Theorem** (elementary algebraic proof over any `CommRing R`):
for any `(n + 1) × (n + 1)` matrix `A`, `charpolyCoeffVec A = berkowitzToeplitz A *ᵥ charpolyCoeffVec (tailMinor A)`.
*Proof hint*: Let `M = tailMinor A` and `q(X) = M.charpoly`. Define
`H(X) = ∑_{i=0}^{n-1} (∑_{j=0}^i q_{n-1-j} M^{i-j}) X^{n-1-i}` over `Matrix (Fin n) (Fin n) R[X]`.
Verify `(X • 1 - M) * H(X) = q(X) • 1 - eval M q = q(X) • 1` by telescoping + `Matrix.aeval_self_charpoly`.
Since `q(X)` is monic (`Matrix.charpoly_monic`), multiplying by `adjugate(X • 1 - M)` cancels `q(X)`
and gives `adjugate(X • 1 - M) = H(X)`. Expand `det(X • 1 - A)` along row `0` (`Matrix.det_succ_row_zero`)
and match coefficients of `X^{n + 1 - i}`! -/
section BerkowitzProofs
open Polynomial

private lemma bkz_poly_coeff_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (k : ℕ) :
    (∑ j ∈ s, f j).coeff k = ∑ j ∈ s, (f j).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

private lemma bkz_charmatrix_apply_eq {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    M.charmatrix a b = (if a = b then X else 0) - C (M a b) := by
  simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply]

theorem berkowitz_samuelson_identity {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    charpolyCoeffVec A = berkowitzToeplitz A *ᵥ charpolyCoeffVec (tailMinor A) := by
  rcases subsingleton_or_nontrivial R with _ | hnt
  · exact Subsingleton.elim _ _
  let M : Matrix (Fin n) (Fin n) R := tailMinor A
  let q : R[X] := M.charpoly
  have hq_monic : q.Monic := Matrix.charpoly_monic M
  have hq_deg : q.natDegree = n := by
    change M.charpoly.natDegree = n
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let L : Matrix (Fin n) (Fin n) R[X] := M.charmatrix
  let B : ℕ → Matrix (Fin n) (Fin n) R := fun k =>
    if k < n then ∑ j ∈ Finset.Ico (k + 1) (n + 1), q.coeff j • M ^ (j - 1 - k)
    else 0
  let H : Matrix (Fin n) (Fin n) R[X] := fun u v =>
    ∑ k ∈ Finset.range n, C (B k u v) * X ^ k
  have hLH : L * H = q • (1 : Matrix (Fin n) (Fin n) R[X]) := by
    refine Matrix.ext fun u v => ?_
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, L]
    simp_rw [bkz_charmatrix_apply_eq M, sub_mul, Finset.sum_sub_distrib]
    have h1 : (∑ x : Fin n, (if u = x then X else 0) * H x v) = X * H u v := by
      simp [ite_mul]
    have h2 : (∑ x : Fin n, C (M u x) * H x v) =
        ∑ k ∈ Finset.range n, C ((M * B k) u v) * X ^ k := by
      simp_rw [H, Finset.mul_sum, ← mul_assoc, ← map_mul, Finset.sum_comm (s := Finset.univ)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [← Finset.sum_mul, ← map_sum, Matrix.mul_apply]
    rw [h1, h2]
    have hX_H : X * H u v = ∑ k ∈ Finset.range n, C (B k u v) * X ^ (k + 1) := by
      dsimp only [H]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, mul_comm X (C (B k u v)), mul_assoc, ← pow_succ']
    rw [hX_H]
    refine Polynomial.ext fun d => ?_
    rw [coeff_sub, bkz_poly_coeff_sum, bkz_poly_coeff_sum]
    simp_rw [coeff_C_mul_X_pow]
    have hq_sum : q = ∑ j ∈ Finset.range (n + 1), C (q.coeff j) * X ^ j := by
      have := Polynomial.as_sum_range_C_mul_X_pow q
      rwa [hq_deg] at this
    have hq_d : (q * if u = v then 1 else 0).coeff d =
        if d ≤ n then (if u = v then q.coeff d else 0) else 0 := by
      split_ifs with huv hdn
      · simp
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < d)]
      · simp
      · simp
    rw [hq_d]
    cases d with
    | zero =>
      simp only [Nat.zero_ne_add_one, ↓reduceIte, Finset.sum_const_zero, zero_sub, zero_le]
      have h0 : (∑ x ∈ Finset.range n, if 0 = x then (M * B x) u v else 0) =
          if 0 < n then (M * B 0) u v else 0 := by
        rw [Finset.sum_ite_eq]
        simp
      rw [h0]
      by_cases hn0 : 0 < n
      · rw [if_pos hn0]
        have hMB0 : M * B 0 = - (q.coeff 0 • (1 : Matrix (Fin n) (Fin n) R)) := by
          have hch := Matrix.aeval_self_charpoly M
          change Polynomial.aeval M q = 0 at hch
          rw [hq_sum, map_sum, Finset.sum_range_succ', pow_zero, mul_one] at hch
          simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            Algebra.algebraMap_eq_smul_one] at hch
          have hB0 : M * B 0 = ∑ j ∈ Finset.Ico 1 (n + 1), q.coeff j • M ^ j := by
            dsimp only [B]; rw [if_pos hn0, Matrix.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_Ico] at hj
            rw [Matrix.mul_smul, ← pow_succ', Nat.sub_zero, Nat.sub_add_cancel hj.1]
          have hsum_shift : (∑ x ∈ Finset.range n, (q.coeff (x + 1) • (1 : Matrix (Fin n) (Fin n) R)) * M ^ (x + 1)) =
              ∑ j ∈ Finset.Ico 1 (n + 1), q.coeff j • M ^ j := by
            rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [smul_mul_assoc, one_mul, add_comm 1 x]
          rw [add_comm, hsum_shift] at hch
          rw [hB0]
          exact eq_neg_of_add_eq_zero_right hch
        rw [hMB0]
        simp [Matrix.one_apply]
      · rw [if_neg hn0]
        have hn_eq : n = 0 := by omega
        subst hn_eq
        exact Fin.elim0 u
    | succ m =>
      have hx1 : (∑ x ∈ Finset.range n, if m + 1 = x + 1 then B x u v else 0) =
          if m < n then B m u v else 0 := by
        have hcongr : (∑ x ∈ Finset.range n, if m + 1 = x + 1 then B x u v else 0) =
            ∑ x ∈ Finset.range n, if m = x then B x u v else 0 :=
          Finset.sum_congr rfl fun x _ => by simp
        rw [hcongr, Finset.sum_ite_eq]
        simp
      have hx2 : (∑ x ∈ Finset.range n, if m + 1 = x then (M * B x) u v else 0) =
          if m + 1 < n then (M * B (m + 1)) u v else 0 := by
        rw [Finset.sum_ite_eq]
        simp
      rw [hx1, hx2]
      by_cases hm_lt : m < n
      · rw [if_pos hm_lt, if_pos (by omega : m + 1 ≤ n)]
        by_cases hm1_lt : m + 1 < n
        · rw [if_pos hm1_lt]
          have hsub : B m - M * B (m + 1) = q.coeff (m + 1) • (1 : Matrix (Fin n) (Fin n) R) := by
            dsimp only [B]
            rw [if_pos hm_lt, if_pos hm1_lt, Matrix.mul_sum]
            have hIco : Finset.Ico (m + 1) (n + 1) = insert (m + 1) (Finset.Ico (m + 2) (n + 1)) := by
              ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hIco, Finset.sum_insert (by simp)]
            have htail : (∑ j ∈ Finset.Ico (m + 2) (n + 1), M * (q.coeff j • M ^ (j - 1 - (m + 1)))) =
                ∑ j ∈ Finset.Ico (m + 2) (n + 1), q.coeff j • M ^ (j - 1 - m) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finset.mem_Ico] at hj
              rw [Matrix.mul_smul, ← pow_succ', show j - 1 - (m + 1) + 1 = j - 1 - m by omega]
            rw [htail, add_sub_cancel_right, Nat.sub_sub, Nat.add_comm 1 m, Nat.sub_self, pow_zero]
          have hent := congrArg (fun (X : Matrix (Fin n) (Fin n) R) => X u v) hsub
          simpa [Matrix.one_apply] using hent
        · have hm_eq : m + 1 = n := by omega
          rw [if_neg hm1_lt, sub_zero]
          dsimp only [B]
          rw [if_pos hm_lt, hm_eq]
          have hIco : Finset.Ico n (n + 1) = {n} := by ext j; simp
          rw [hIco, Finset.sum_singleton]
          have hqn : q.coeff n = 1 := by rw [← hq_deg]; exact hq_monic.leadingCoeff
          rw [show n - 1 - m = 0 by omega, pow_zero, hqn]
          simp [Matrix.one_apply]
      · rw [if_neg hm_lt, if_neg (by omega : ¬ m + 1 < n), sub_zero, if_neg (by omega : ¬ m + 1 ≤ n)]
  have hadj : L.adjugate = H := by
    have h1 : L.adjugate * (L * H) = L.adjugate * (q • (1 : Matrix (Fin n) (Fin n) R[X])) := by
      rw [hLH]
    rw [← Matrix.mul_assoc, Matrix.adjugate_mul] at h1
    have hLdet : L.det = q := rfl
    rw [hLdet, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h1
    refine Matrix.ext fun u v => ?_
    have hent := congrArg (fun (X : Matrix (Fin n) (Fin n) R[X]) => X u v) h1
    simp only [Matrix.smul_apply, smul_eq_mul] at hent
    exact (hq_monic.isRegular.left hent).symm
  have hcharA : A.charpoly =
      (X - C (A 0 0)) * q -
      ∑ u : Fin n, ∑ v : Fin n, C (headRowTail A u) * H u v * C (headColTail A v) := by
    change A.charmatrix.det = _
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have h0 : (-1 : R[X]) ^ (0 : Fin (n + 1)).1 * A.charmatrix 0 0 *
        (A.charmatrix.submatrix Fin.succ (0 : Fin (n + 1)).succAbove).det = (X - C (A 0 0)) * q := by
      have h00 : A.charmatrix 0 0 = X - C (A 0 0) := by
        rw [bkz_charmatrix_apply_eq]; simp
      have hsub0 : A.charmatrix.submatrix Fin.succ (0 : Fin (n + 1)).succAbove = L := by
        refine Matrix.ext fun i j => ?_
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, L, M]
        rw [bkz_charmatrix_apply_eq, bkz_charmatrix_apply_eq]
        simp [Fin.succ_inj, tailMinor]
      rw [h00, hsub0]; simp [q, Matrix.charpoly, L]
    rw [h0]
    cases n with
    | zero =>
      simp
    | succ m =>
      have hrest : (∑ u : Fin (m + 1), (-1 : R[X]) ^ (u.succ : Fin (m + 2)).1 *
          A.charmatrix 0 u.succ * (A.charmatrix.submatrix Fin.succ u.succ.succAbove).det) =
          -(∑ u : Fin (m + 1), ∑ v : Fin (m + 1), C (headRowTail A u) * H u v * C (headColTail A v)) := by
        have hterm : ∀ u : Fin (m + 1),
            (-1 : R[X]) ^ (u.succ : Fin (m + 2)).1 * A.charmatrix 0 u.succ *
              (A.charmatrix.submatrix Fin.succ u.succ.succAbove).det =
            -(∑ v : Fin (m + 1), C (headRowTail A u) * H u v * C (headColTail A v)) := by
          intro u
          have hau : A.charmatrix 0 u.succ = -C (headRowTail A u) := by
            rw [bkz_charmatrix_apply_eq]
            simp [headRowTail, (Fin.succ_ne_zero u).symm]
          rw [hau]
          rw [Matrix.det_succ_column_zero]
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hcolv : (A.charmatrix.submatrix Fin.succ u.succ.succAbove) v 0 = -C (headColTail A v) := by
            simp only [Matrix.submatrix_apply]
            have hsu : u.succ.succAbove 0 = 0 := by simp [Fin.succAbove]
            rw [hsu, bkz_charmatrix_apply_eq]
            simp [headColTail, Fin.succ_ne_zero]
          have hsub_eq : (A.charmatrix.submatrix Fin.succ u.succ.succAbove).submatrix v.succAbove Fin.succ =
              L.submatrix v.succAbove u.succAbove := by
            refine Matrix.ext fun a b => ?_
            simp only [Matrix.submatrix_apply, Fin.succ_succAbove_succ, L, M]
            rw [bkz_charmatrix_apply_eq, bkz_charmatrix_apply_eq]
            simp [Fin.succ_inj, tailMinor]
          rw [hcolv, hsub_eq]
          have hadj_vu : L.adjugate u v =
              (-1 : R[X]) ^ (v.1 + u.1) * (L.submatrix v.succAbove u.succAbove).det :=
            Matrix.adjugate_fin_succ_eq_det_submatrix L u v
          rw [hadj] at hadj_vu
          have hpow : (-1 : R[X]) ^ (u.succ : Fin (m + 2)).1 * (-1 : R[X]) ^ v.1 =
              - ((-1 : R[X]) ^ (v.1 + u.1)) := by
            rw [Fin.val_succ, pow_add, pow_add, pow_one]
            ring
          calc (-1 : R[X]) ^ (u.succ : Fin (m + 2)).1 * (-C (headRowTail A u)) *
                  ((-1 : R[X]) ^ v.1 * (-C (headColTail A v)) * (L.submatrix v.succAbove u.succAbove).det)
              = ((-1 : R[X]) ^ (u.succ : Fin (m + 2)).1 * (-1 : R[X]) ^ v.1) *
                  (C (headRowTail A u) * (L.submatrix v.succAbove u.succAbove).det * C (headColTail A v)) := by ring
            _ = (-((-1 : R[X]) ^ (v.1 + u.1))) *
                  (C (headRowTail A u) * (L.submatrix v.succAbove u.succAbove).det * C (headColTail A v)) := by rw [hpow]
            _ = -(C (headRowTail A u) * ((-1 : R[X]) ^ (v.1 + u.1) * (L.submatrix v.succAbove u.succAbove).det) * C (headColTail A v)) := by ring
            _ = -(C (headRowTail A u) * H u v * C (headColTail A v)) := by rw [hadj_vu]
        simp_rw [hterm, Finset.sum_neg_distrib]
      rw [hrest, ← sub_eq_add_neg]
  funext i
  dsimp only [charpolyCoeffVec, Matrix.mulVec, dotProduct]
  rw [hcharA, coeff_sub, sub_mul, coeff_sub]
  have h1 : (X * q).coeff (n + 1 - i.1) =
      if i.1 = n + 1 then 0 else q.coeff (n - i.1) := by
    by_cases hi : i.1 = n + 1
    · rw [if_pos hi, hi, Nat.sub_self, coeff_X_mul_zero]
    · have hsub : n + 1 - i.1 = (n - i.1) + 1 := by omega
      rw [if_neg hi, hsub, coeff_X_mul]
  have h2 : (C (A 0 0) * q).coeff (n + 1 - i.1) = A 0 0 * q.coeff (n + 1 - i.1) := coeff_C_mul q
  have h3 : (∑ u : Fin n, ∑ v : Fin n, C (headRowTail A u) * H u v * C (headColTail A v)).coeff (n + 1 - i.1) =
      ∑ j ∈ Finset.Ico 0 (i.1 - 1),
        (∑ u : Fin n, ∑ v : Fin n, headRowTail A u * (M ^ (i.1 - j - 2)) u v * headColTail A v) *
          q.coeff (n - j) := by
    rw [bkz_poly_coeff_sum]
    simp_rw [bkz_poly_coeff_sum, mul_assoc, coeff_C_mul, ← mul_assoc, coeff_mul_C]
    dsimp only [H]
    simp_rw [bkz_poly_coeff_sum, coeff_C_mul_X_pow]
    by_cases hi2 : i.1 < 2
    · have hIco : Finset.Ico 0 (i.1 - 1) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hIco, Finset.sum_empty]
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      have hnot : ∀ k ∈ Finset.range n, ¬ (n + 1 - i.1 = k) := by
        intro k hk; rw [Finset.mem_range] at hk; omega
      simp [Finset.sum_eq_zero fun k hk => if_neg (hnot k hk)]
    · have hr_lt : n + 1 - i.1 < n := by omega
      have hk_eq : ∀ u v : Fin n, (∑ k ∈ Finset.range n,
          if n + 1 - i.1 = k then B k u v else 0) = B (n + 1 - i.1) u v := fun u v => by
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hr_lt)]
      simp_rw [hk_eq]
      dsimp only [B]
      rw [if_pos hr_lt]
      simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hre : (∑ u : Fin n, ∑ v : Fin n,
          headRowTail A u * ((∑ j ∈ Finset.Ico (n + 1 - i.1 + 1) (n + 1),
            q.coeff j * (M ^ (j - 1 - (n + 1 - i.1))) u v) * headColTail A v)) =
          ∑ j ∈ Finset.Ico (n + 1 - i.1 + 1) (n + 1),
            (∑ u : Fin n, ∑ v : Fin n, headRowTail A u * (M ^ (j - 1 - (n + 1 - i.1))) u v * headColTail A v) *
              q.coeff j := by
        have hstep : ∀ u v : Fin n,
            headRowTail A u * ((∑ j ∈ Finset.Ico (n + 1 - i.1 + 1) (n + 1),
              q.coeff j * (M ^ (j - 1 - (n + 1 - i.1))) u v) * headColTail A v) =
            ∑ j ∈ Finset.Ico (n + 1 - i.1 + 1) (n + 1),
              (headRowTail A u * (M ^ (j - 1 - (n + 1 - i.1))) u v * headColTail A v) * q.coeff j := by
          intro u v
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        simp_rw [hstep]
        have hstep2 : ∀ u : Fin n,
            (∑ v : Fin n, ∑ j ∈ Finset.Ico (n + 1 - i.1 + 1) (n + 1),
              (headRowTail A u * (M ^ (j - 1 - (n + 1 - i.1))) u v * headColTail A v) * q.coeff j) =
            ∑ j ∈ Finset.Ico (n + 1 - i.1 + 1) (n + 1),
              (∑ v : Fin n, headRowTail A u * (M ^ (j - 1 - (n + 1 - i.1))) u v * headColTail A v) * q.coeff j := by
          intro u
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
        simp_rw [hstep2]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
      rw [hre]
      refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 h; rw [Finset.mem_Ico] at hj1 hj2; omega
      · intro s hs; rw [Finset.mem_Ico] at hs
        refine ⟨n - s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Ico] at hj
        rw [show n - (n - j) = j by omega, show i.1 - (n - j) - 2 = j - 1 - (n + 1 - i.1) by omega]
  rw [h1, h2, h3]
  have hRHS : (∑ j : Fin (n + 1), berkowitzToeplitz A i j * q.coeff (n - j.1)) =
      (if i.1 = n + 1 then 0 else q.coeff (n - i.1)) -
      A 0 0 * q.coeff (n + 1 - i.1) -
      ∑ j ∈ Finset.Ico 0 (i.1 - 1),
        (∑ u : Fin n, ∑ v : Fin n, headRowTail A u * (M ^ (i.1 - j - 2)) u v * headColTail A v) *
          q.coeff (n - j) := by
    let f : ℕ → R := fun j =>
      if h : j < n + 1 then berkowitzToeplitz A i ⟨j, h⟩ * q.coeff (n - j) else 0
    have hsum_fin : (∑ j : Fin (n + 1), berkowitzToeplitz A i j * q.coeff (n - j.1)) =
        ∑ j ∈ Finset.range (n + 1), f j := by
      rw [← Fin.sum_univ_eq_sum_range f (n + 1)]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [f]; rw [dif_pos j.isLt]
    rw [hsum_fin]
    have hf_val : ∀ j ∈ Finset.range (n + 1), f j =
        (if i.1 < j then 0
         else if i.1 = j then q.coeff (n - j)
         else if i.1 = j + 1 then -(A 0 0 * q.coeff (n - j))
         else -((∑ u : Fin n, ∑ v : Fin n, headRowTail A u * (M ^ (i.1 - j - 2)) u v * headColTail A v) *
           q.coeff (n - j))) := by
      intro j hj
      rw [Finset.mem_range] at hj
      dsimp only [f, berkowitzToeplitz]
      rw [dif_pos hj]
      split_ifs <;> simp [M, mul_comm, neg_mul]
    have hf_split : ∀ j ∈ Finset.range (n + 1), f j =
        (if i.1 = j then q.coeff (n - j) else 0) +
        (if i.1 = j + 1 then -(A 0 0 * q.coeff (n - j)) else 0) +
        (if j < i.1 - 1 then -((∑ u : Fin n, ∑ v : Fin n,
          headRowTail A u * (M ^ (i.1 - j - 2)) u v * headColTail A v) * q.coeff (n - j)) else 0) := by
      intro j hj
      rw [hf_val j hj]
      by_cases h1 : i.1 < j
      · have h2 : i.1 ≠ j := by omega
        have h3 : i.1 ≠ j + 1 := by omega
        have h4 : ¬ j < i.1 - 1 := by omega
        simp [h1, h2, h3, h4]
      · by_cases h2 : i.1 = j
        · simp [h2]
        · by_cases h3 : i.1 = j + 1
          · simp [h3]
          · have h4 : j < i.1 - 1 := by omega
            simp [h1, h2, h3, h4]
    rw [Finset.sum_congr rfl hf_split, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have ha : (∑ j ∈ Finset.range (n + 1), if i.1 = j then q.coeff (n - j) else 0) =
        if i.1 = n + 1 then 0 else q.coeff (n - i.1) := by
      by_cases hi : i.1 = n + 1
      · rw [if_pos hi]; refine Finset.sum_eq_zero fun j hj => ?_; rw [Finset.mem_range] at hj; rw [if_neg (by omega)]
      · rw [if_neg hi]
        have heq : (∑ j ∈ Finset.range (n + 1), if i.1 = j then q.coeff (n - j) else 0) =
            ∑ j ∈ Finset.range (n + 1), if i.1 = j then q.coeff (n - i.1) else 0 :=
          Finset.sum_congr rfl fun j _ => by split_ifs with h <;> simp [h]
        rw [heq, Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]
    have hb : (∑ j ∈ Finset.range (n + 1), if i.1 = j + 1 then -(A 0 0 * q.coeff (n - j)) else 0) =
        -(A 0 0 * q.coeff (n + 1 - i.1)) := by
      by_cases hi0 : i.1 = 0
      · have hq_hi : q.coeff (n + 1 - i.1) = 0 := by
          rw [hi0, Nat.sub_zero]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hq_hi, mul_zero, neg_zero]
        exact Finset.sum_eq_zero fun j _ => if_neg (by omega)
      · have hcongr : (∑ j ∈ Finset.range (n + 1), if i.1 = j + 1 then -(A 0 0 * q.coeff (n - j)) else 0) =
            ∑ j ∈ Finset.range (n + 1), if i.1 - 1 = j then -(A 0 0 * q.coeff (n + 1 - i.1)) else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : i.1 = j + 1
          · rw [if_pos h, if_pos (by omega), show n - j = n + 1 - i.1 by omega]
          · rw [if_neg h, if_neg (by omega)]
        rw [hcongr, Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (by omega))]
    have hc : (∑ j ∈ Finset.range (n + 1), if j < i.1 - 1 then -((∑ u : Fin n, ∑ v : Fin n,
          headRowTail A u * (M ^ (i.1 - j - 2)) u v * headColTail A v) * q.coeff (n - j)) else 0) =
        -(∑ j ∈ Finset.Ico 0 (i.1 - 1), (∑ u : Fin n, ∑ v : Fin n,
          headRowTail A u * (M ^ (i.1 - j - 2)) u v * headColTail A v) * q.coeff (n - j)) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [ha, hb, hc]
    ring
  exact hRHS.symm

private lemma bkz_matrix_pow_fin_cast {R : Type*} [CommRing R] {a b : ℕ} (h : a = b)
    (M : Matrix (Fin a) (Fin a) R) (N : Matrix (Fin b) (Fin b) R)
    (hMN : ∀ i j, M i j = N (i.cast h) (j.cast h)) (k : ℕ) (x y : Fin a) :
    (M ^ k) x y = (N ^ k) (x.cast h) (y.cast h) := by
  subst h
  have heq : M = N := Matrix.ext fun i j => hMN i j
  rw [heq]; rfl

private lemma bkz_sum_fin_cast {α : Type*} [AddCommMonoid α] {a b : ℕ} (h : a = b) (f : Fin b → α) :
    (∑ i : Fin a, f (i.cast h)) = ∑ i : Fin b, f i := by
  subst h; rfl

/-- **Berkowitz determinant formula**: for any `m × m` matrix `A` over a commutative ring `R`,
`berkowitzPolyVec A (Fin.last m) = (-1) ^ m * A.det`.
*Proof hint*: Induct on `m` using `berkowitz_samuelson_identity` (identifying `berkowitzStepPadded A k`
with `berkowitzToeplitz (subA_k)` padded by `0`), and `Matrix.det_eq_sign_charpoly_coeff`! -/
theorem berkowitz_det_correct {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) :
    berkowitzPolyVec A (Fin.last m) = (-1) ^ m * A.det := by
  have hvec : ∀ k (B : Matrix (Fin k) (Fin k) R), berkowitzPolyVec B = charpolyCoeffVec B := by
    intro k
    induction k with
    | zero =>
      intro B
      funext i
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      simp [berkowitzPolyVec, charpolyCoeffVec, Matrix.charpoly, Matrix.charmatrix]
    | succ m ih =>
      intro B
      let padZero : Matrix (Fin (m + 1)) (Fin (m + 1)) R → Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
        fun X i j => if hi : i.1 < m + 1 then if hj : j.1 < m + 1 then X ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0
      let embedVec : (Fin (m + 1) → R) → (Fin (m + 2) → R) :=
        fun v i => if hi : i.1 < m + 1 then v ⟨i.1, hi⟩ else 0
      have hpad_mul : ∀ X (v : Fin (m + 1) → R), padZero X *ᵥ embedVec v = embedVec (X *ᵥ v) := by
        intro X v
        funext i
        dsimp only [Matrix.mulVec, dotProduct, embedVec, padZero]
        by_cases hi : i.1 < m + 1
        · simp only [dif_pos hi]
          rw [Fin.sum_univ_castSucc]
          have hlast : ¬ (Fin.last (m + 1)).1 < m + 1 := by simp
          simp only [Fin.val_castSucc, dif_neg hlast, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [dif_pos j.isLt]
        · simp only [dif_neg hi, zero_mul, Finset.sum_const_zero]
      have hlist_prod : ∀ l : List (Matrix (Fin (m + 1)) (Fin (m + 1)) R),
          ∀ v : Fin (m + 1) → R, (l.map padZero).prod *ᵥ embedVec v = embedVec (l.prod *ᵥ v) := by
        intro l v
        induction l with
        | nil => simp [Matrix.one_mulVec]
        | cons X xs ihxs =>
          rw [List.map_cons, List.prod_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            ihxs, hpad_mul]
      have hstep_succ : ∀ j : Fin m,
          berkowitzStepPadded B j.succ = padZero (berkowitzStepPadded (tailMinor B) j) := by
        intro j
        have hjs : j.succ.1 = j.1 + 1 := Fin.val_succ j
        have hjlt := j.isLt
        refine Matrix.ext fun a b => ?_
        dsimp only [berkowitzStepPadded, padZero]
        by_cases ha : a.1 < m + 1
        · rw [dif_pos ha]
          by_cases hb : b.1 < m + 1
          · rw [dif_pos hb]
            have hdim : m + 1 - j.succ.1 = m - j.1 := by simp [Fin.val_succ]
            by_cases ha1 : a.1 ≤ m + 1 - j.succ.1
            · have ha2 : a.1 ≤ m - j.1 := by omega
              rw [dif_pos ha1, dif_pos ha2]
              by_cases hb1 : b.1 < m + 1 - j.succ.1
              · have hb2 : b.1 < m - j.1 := by omega
                rw [dif_pos hb1, dif_pos hb2]
                by_cases hlt : a.1 < b.1
                · simp [hlt]
                · by_cases heq : a.1 = b.1
                  · simp [heq]
                  · by_cases hsuc : a.1 = b.1 + 1
                    · simp only [hsuc, ↓reduceIte, tailMinor, Fin.val_succ]
                      congr 2
                    · simp only [hlt, heq, hsuc, ↓reduceIte]
                      congr 1
                      have hsub_len : m + 1 - j.succ.1 - 1 = m - j.1 - 1 := by omega
                      let subM1 : Matrix (Fin (m + 1 - j.succ.1 - 1)) (Fin (m + 1 - j.succ.1 - 1)) R :=
                        fun a b => B ⟨j.succ.1 + (a.1 + 1), by omega⟩ ⟨j.succ.1 + (b.1 + 1), by omega⟩
                      let subM2 : Matrix (Fin (m - j.1 - 1)) (Fin (m - j.1 - 1)) R :=
                        fun a b => (tailMinor B) ⟨j.1 + (a.1 + 1), by omega⟩ ⟨j.1 + (b.1 + 1), by omega⟩
                      have hM_eq : ∀ (x y : Fin (m + 1 - j.succ.1 - 1)),
                          (subM1 ^ (a.1 - b.1 - 2)) x y =
                          (subM2 ^ (a.1 - b.1 - 2)) (x.cast hsub_len) (y.cast hsub_len) := by
                        intro x y
                        refine bkz_matrix_pow_fin_cast hsub_len subM1 subM2 (fun p q => ?_) _ x y
                        dsimp only [subM1, subM2, tailMinor]
                        congr 1 <;> exact Fin.ext (by simp [Fin.val_succ]; omega)
                      change (∑ u : Fin (m + 1 - j.succ.1 - 1), ∑ v : Fin (m + 1 - j.succ.1 - 1),
                          B ⟨j.succ.1 + 0, by omega⟩ ⟨j.succ.1 + (u.1 + 1), by omega⟩ *
                            (subM1 ^ (a.1 - b.1 - 2)) u v *
                            B ⟨j.succ.1 + (v.1 + 1), by omega⟩ ⟨j.succ.1 + 0, by omega⟩) =
                        ∑ u : Fin (m - j.1 - 1), ∑ v : Fin (m - j.1 - 1),
                          (tailMinor B) ⟨j.1 + 0, by omega⟩ ⟨j.1 + (u.1 + 1), by omega⟩ *
                            (subM2 ^ (a.1 - b.1 - 2)) u v *
                            (tailMinor B) ⟨j.1 + (v.1 + 1), by omega⟩ ⟨j.1 + 0, by omega⟩
                      rw [← bkz_sum_fin_cast hsub_len]
                      refine Finset.sum_congr rfl fun u _ => ?_
                      rw [← bkz_sum_fin_cast hsub_len]
                      refine Finset.sum_congr rfl fun v _ => ?_
                      rw [hM_eq u v]
                      dsimp only [tailMinor]
                      congr 1; congr 1
                      · congr 1; exact Fin.ext (by simp [Fin.val_succ]; omega)
                      · congr 1; exact Fin.ext (by simp [Fin.val_succ]; omega)
              · rw [dif_neg hb1, dif_neg (by omega : ¬ b.1 < m - j.1)]
            · rw [dif_neg ha1, dif_neg (by omega : ¬ a.1 ≤ m - j.1)]
          · rw [dif_neg hb, dif_neg (by omega : ¬ b.1 < m + 1 - j.succ.1)]
            split_ifs <;> rfl
        · rw [dif_neg ha, dif_neg (by omega : ¬ a.1 ≤ m + 1 - j.succ.1)]
      have hsingle : (Pi.single 0 (1 : R) : Fin (m + 2) → R) = embedVec (Pi.single 0 1) := by
        funext i
        dsimp only [embedVec]
        by_cases hi : i.1 < m + 1
        · rw [dif_pos hi]
          by_cases hi0 : i.1 = 0
          · have : i = 0 := Fin.ext hi0
            subst this; simp
          · have h1 : i ≠ 0 := Fin.ne_of_val_ne (by simpa using hi0)
            have h2 : (⟨i.1, hi⟩ : Fin (m + 1)) ≠ 0 := Fin.ne_of_val_ne (by simpa using hi0)
            simp [h1, h2]
        · rw [dif_neg hi]
          have h1 : i ≠ 0 := fun h => by rw [h, Fin.val_zero] at hi; omega
          simp [h1]
      have hstep0 : ∀ (v : Fin (m + 1) → R),
          berkowitzStepPadded B 0 *ᵥ embedVec v = berkowitzToeplitz B *ᵥ v := by
        intro v
        funext i
        simp only [Matrix.mulVec, dotProduct]
        rw [Fin.sum_univ_castSucc]
        have hlast : berkowitzStepPadded B 0 i (Fin.last (m + 1)) * embedVec v (Fin.last (m + 1)) = 0 := by
          dsimp only [embedVec]; rw [dif_neg (by simp), mul_zero]
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hemb : embedVec v j.castSucc = v j := by
          dsimp only [embedVec]
          rw [dif_pos (by rw [Fin.val_castSucc]; exact j.isLt)]
          rfl
        rw [hemb]
        congr 1
        dsimp only [berkowitzStepPadded, berkowitzToeplitz]
        have hi0 : i.1 ≤ m + 1 - (0 : Fin (m + 1)).1 := by simp; omega
        have hj0 : j.castSucc.1 < m + 1 - (0 : Fin (m + 1)).1 := by
          rw [Fin.val_castSucc, Fin.val_zero, Nat.sub_zero]; exact j.isLt
        rw [dif_pos hi0, dif_pos hj0]
        simp only [Fin.val_castSucc, Fin.val_zero, Nat.zero_add]
        split_ifs
        · rfl
        · rfl
        · rfl
        · congr 1
      dsimp only [berkowitzPolyVec]
      have hfinR : List.finRange (m + 1) = 0 :: (List.finRange m).map Fin.succ := by
        apply List.ext_getElem
        · simp
        · intro idx h1 h2
          cases idx with
          | zero => simp
          | succ idx' => simp
      rw [hfinR, List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
      have hmap_eq : ((List.finRange m).map Fin.succ).map (berkowitzStepPadded B) =
          ((List.finRange m).map (berkowitzStepPadded (tailMinor B))).map padZero := by
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun j _ => hstep_succ j
      rw [hmap_eq, hsingle, hlist_prod, hstep0]
      change berkowitzToeplitz B *ᵥ berkowitzPolyVec (tailMinor B) = _
      rw [ih (tailMinor B)]
      exact (berkowitz_samuelson_identity B).symm
  rw [hvec m A]
  dsimp only [charpolyCoeffVec]
  rw [Fin.val_last, Nat.sub_self]
  have hdet := Matrix.det_eq_sign_charpoly_coeff A
  rw [Fintype.card_fin] at hdet
  have hsq : ((-1 : R) ^ m) * ((-1 : R) ^ m) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc A.charpoly.coeff 0 = 1 * A.charpoly.coeff 0 := (one_mul _).symm
    _ = (((-1 : R) ^ m) * ((-1 : R) ^ m)) * A.charpoly.coeff 0 := by rw [hsq]
    _ = (-1) ^ m * ((-1) ^ m * A.charpoly.coeff 0) := by ring
    _ = (-1) ^ m * A.det := by rw [← hdet]

end BerkowitzProofs

lemma bitsToInt_eq_zero_iff {b : ℕ} (hb : 0 < b) (v : Fin b → Bool) :
    bitsToInt v = 0 ↔ ∀ i : Fin b, v i = false := by
  constructor
  · intro h i
    have hmod := bitsToInt_emod_eq_bitsToNat hb v
    rw [h, Int.zero_emod] at hmod
    have hnat0 : bitsToNat v = 0 := Int.ofNat.inj hmod.symm
    rw [bitsToNat, Finset.sum_eq_zero_iff] at hnat0
    by_contra hne
    have htrue : v i = true := Bool.eq_true_of_not_eq_false hne
    have hi0 := hnat0 i (Finset.mem_univ i)
    rw [if_pos htrue] at hi0
    exact (pow_ne_zero i.1 (by norm_num : (2 : ℕ) ≠ 0)) hi0
  · intro h
    have hmsb : v ⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩ = false := h _
    rw [bitsToInt_msb_false hb v hmsb, bitsToNat]
    simp [h]

private lemma bkz_abs_le_two_pow {b : ℕ} (hb : 1 ≤ b) (v : Fin b → Bool) :
    (bitsToInt v).natAbs ≤ 2 ^ (b - 1) := by
  have hbd := bitsToInt_bounds hb v
  have h1 : ((bitsToInt v).natAbs : ℤ) ≤ (2 ^ (b - 1) : ℤ) := by
    by_cases h0 : 0 ≤ bitsToInt v
    · rw [Int.natAbs_of_nonneg h0]; exact le_of_lt hbd.2
    · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0)]; linarith [hbd.1]
  exact Int.ofNat_le.mp (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h1)

private lemma bkz_det_natAbs_le {n b : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, (A i j).natAbs ≤ 2 ^ (b - 1)) :
    A.det.natAbs ≤ n.factorial * (2 ^ (b - 1)) ^ n := by
  rw [Matrix.det_apply]
  have hsum_abs : ∀ (s : Finset (Equiv.Perm (Fin n))) (f : Equiv.Perm (Fin n) → ℤ),
      (∑ x ∈ s, f x).natAbs ≤ ∑ x ∈ s, (f x).natAbs := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i).natAbs ≤ (2 ^ (b - 1)) ^ n := by
    intro σ
    have hs : Equiv.Perm.sign σ = 1 ∨ Equiv.Perm.sign σ = -1 :=
      Int.units_eq_one_or (Equiv.Perm.sign σ)
    have hsign : (Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i).natAbs =
        (∏ i : Fin n, A (σ i) i).natAbs := by
      rcases hs with h | h <;> simp [h]
    rw [hsign]
    have hprod : ∀ (s : Finset (Fin n)),
        (∏ i ∈ s, A (σ i) i).natAbs ≤ (2 ^ (b - 1)) ^ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Int.natAbs_mul, Finset.card_insert_of_notMem ha, pow_succ']
        exact Nat.mul_le_mul (hA (σ a) a) ih
    simpa using hprod Finset.univ
  calc (∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i).natAbs :=
        hsum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (2 ^ (b - 1)) ^ n := Finset.sum_le_sum fun σ _ => hterm σ
    _ = Fintype.card (Equiv.Perm (Fin n)) * (2 ^ (b - 1)) ^ n := by simp
    _ = n.factorial * (2 ^ (b - 1)) ^ n := by rw [Fintype.card_perm, Fintype.card_fin]

private lemma bkz_factorial_le_pow (m : ℕ) : m.factorial ≤ m ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ]
    calc (k + 1) * k.factorial ≤ (k + 1) * k ^ k := Nat.mul_le_mul_left _ ih
      _ ≤ (k + 1) * (k + 1) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ k) k)
      _ = (k + 1) ^ (k + 1) := by rw [pow_succ']

private lemma bkz_log_n1_le (n : ℕ) : Nat.log 2 (n + 1) ≤ n := by
  have hpow : ∀ m : ℕ, m + 1 ≤ 2 ^ m := by
    intro m; induction m with
    | zero => simp
    | succ k ih => cases k with | zero => simp | succ k' => rw [pow_succ']; omega
  have h1 := @Nat.log_mono_right 2 _ _ (hpow n)
  rwa [Nat.log_pow (by norm_num)] at h1

private lemma bkz_log_n2_le (n : ℕ) : Nat.log 2 (n + 2) ≤ n + 1 :=
  bkz_log_n1_le (n + 1)

private lemma bkz_BMat_le_poly (n b : ℕ) : bkzBMat n b ≤ (n + b + 4) ^ 2 := by
  have h1 := bkz_log_n1_le n
  dsimp only [bkzBMat]
  have h2 : n * (b + Nat.log 2 (n + 1) + 3) + 2 ≤ n * (b + n + 3) + 2 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left n (by omega)) 2
  nlinarith

private lemma bkz_BProd_le_poly (n b : ℕ) : bkzBProd n b ≤ (n + b + 4) ^ 4 := by
  have hmat := bkz_BMat_le_poly n b
  have h2 := bkz_log_n2_le n
  dsimp only [bkzBProd]
  have hn1 : n + 1 ≤ n + b + 4 := by omega
  have hmul : (n + 1) * bkzBMat n b ≤ (n + b + 4) * (n + b + 4) ^ 2 :=
    Nat.mul_le_mul hn1 hmat
  have htail : n * (Nat.log 2 (n + 2) + 2) + 4 ≤ (n + b + 4) ^ 2 := by
    have h3 : n * (Nat.log 2 (n + 2) + 2) ≤ n * (n + 3) := Nat.mul_le_mul_left n (by omega)
    nlinarith
  have h3 : (n + b + 4) ^ 3 + (n + b + 4) ^ 2 ≤ (n + b + 4) ^ 4 := by
    have hge4 : 4 ≤ n + b + 4 := by omega
    calc (n + b + 4) ^ 3 + (n + b + 4) ^ 2
        ≤ (n + b + 4) ^ 3 + (n + b + 4) ^ 3 := Nat.add_le_add_left (by nlinarith) _
      _ = 2 * (n + b + 4) ^ 3 := by ring
      _ ≤ (n + b + 4) * (n + b + 4) ^ 3 := Nat.mul_le_mul_right ((n + b + 4) ^ 3) (by omega)
      _ = (n + b + 4) ^ 4 := by ring
  calc (n + 1) * bkzBMat n b + n * (Nat.log 2 (n + 2) + 2) + 4
      ≤ (n + b + 4) * (n + b + 4) ^ 2 + (n + b + 4) ^ 2 := by omega
    _ = (n + b + 4) ^ 3 + (n + b + 4) ^ 2 := by ring
    _ ≤ (n + b + 4) ^ 4 := h3

private lemma bkz_arg_BMat_le {n : ℕ} (_hn1 : 1 ≤ n) (b : ℕ) :
    n + bkzBMat n b + 2 ≤ (n * b + n + 2) ^ 2 := by
  have h1 := bkz_log_n1_le n
  dsimp only [bkzBMat]
  have h2 : n * (b + Nat.log 2 (n + 1) + 3) ≤ n * b + n * n + 3 * n := by
    have := Nat.mul_le_mul_left n h1; nlinarith
  have hnb : n * b ≤ n * b * (n * b + 2 * n + 4) := Nat.le_mul_of_pos_right (n * b) (by omega)
  have hsq : (n * b + n + 2) ^ 2 = n * b * (n * b + 2 * n + 4) + n * n + 4 * n + 4 := by ring
  omega

private lemma bkz_arg_BProd_le {n : ℕ} (hn1 : 1 ≤ n) (b : ℕ) :
    n + 1 + bkzBProd n b + 2 ≤ (n * b + n + 2) ^ 4 := by
  have hmat := bkz_arg_BMat_le hn1 b
  have h2 := bkz_log_n2_le n
  let M := n * b + n + 2
  have hM3 : 3 ≤ M := by dsimp only [M]; nlinarith
  have hmat_le : bkzBMat n b ≤ M ^ 2 := by dsimp only [M] at *; omega
  have hn1_le : n + 1 ≤ M := by dsimp only [M]; nlinarith
  have htail : n + 1 + n * (Nat.log 2 (n + 2) + 2) + 6 ≤ 2 * M ^ 2 := by
    have : n * (Nat.log 2 (n + 2) + 2) ≤ n * (n + 3) := Nat.mul_le_mul_left n (by omega)
    have hnp2 : n + 2 ≤ M := by dsimp only [M]; nlinarith
    have hnp2_sq : (n + 2) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hnp2 2
    nlinarith [hM3, hnp2_sq]
  dsimp only [bkzBProd]
  have hmul : (n + 1) * bkzBMat n b ≤ M * M ^ 2 := Nat.mul_le_mul hn1_le hmat_le
  have hM4 : (M + 2) * M ^ 2 ≤ M ^ 4 := by
    have : M + 2 ≤ M ^ 2 := by nlinarith [hM3]
    calc (M + 2) * M ^ 2 ≤ M ^ 2 * M ^ 2 := Nat.mul_le_mul_right _ this
      _ = M ^ 4 := by ring
  have hMpow : M * M ^ 2 + 2 * M ^ 2 = (M + 2) * M ^ 2 := by ring
  dsimp only [M] at hmul htail hM4 hMpow
  omega

private lemma bkz_log_BMat_le {n : ℕ} (hn1 : 1 ≤ n) (b : ℕ) :
    Nat.log 2 (n + bkzBMat n b + 2) ≤ 4 * Nat.log 2 (n * b + n + 2) := by
  have hpow := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n * b + n + 2)
  have hsq : (n * b + n + 2) ^ 2 ≤ 2 ^ (2 * (Nat.log 2 (n * b + n + 2) + 1)) := by
    calc (n * b + n + 2) ^ 2 ≤ (2 ^ (Nat.log 2 (n * b + n + 2) + 1)) ^ 2 :=
          Nat.pow_le_pow_left (le_of_lt hpow) 2
      _ = 2 ^ (2 * (Nat.log 2 (n * b + n + 2) + 1)) := by rw [← pow_mul, mul_comm]
  have hmono := @Nat.log_mono_right 2 _ _ (le_trans (bkz_arg_BMat_le hn1 b) hsq)
  rw [Nat.log_pow (by norm_num)] at hmono
  have hpos : 1 ≤ Nat.log 2 (n * b + n + 2) := Nat.log_pos (by norm_num) (by omega)
  omega

private lemma bkz_log_BProd_le {n : ℕ} (hn1 : 1 ≤ n) (b : ℕ) :
    Nat.log 2 (n + 1 + bkzBProd n b + 2) ≤ 8 * Nat.log 2 (n * b + n + 2) := by
  have hpow := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n * b + n + 2)
  have h4 : (n * b + n + 2) ^ 4 ≤ 2 ^ (4 * (Nat.log 2 (n * b + n + 2) + 1)) := by
    calc (n * b + n + 2) ^ 4 ≤ (2 ^ (Nat.log 2 (n * b + n + 2) + 1)) ^ 4 :=
          Nat.pow_le_pow_left (le_of_lt hpow) 4
      _ = 2 ^ (4 * (Nat.log 2 (n * b + n + 2) + 1)) := by rw [← pow_mul, mul_comm]
  have hmono := @Nat.log_mono_right 2 _ _ (le_trans (bkz_arg_BProd_le hn1 b) h4)
  rw [Nat.log_pow (by norm_num)] at hmono
  have hpos : 1 ≤ Nat.log 2 (n * b + n + 2) := Nat.log_pos (by norm_num) (by omega)
  omega

lemma isZeroCircuit_eval (b : ℕ) (x : Fin b → Bool) :
    (isZeroCircuit b).eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (isZeroCircuit_numInputs b)⟩)
      ⟨0, by simp⟩ = true ↔ ∀ i : Fin b, x i = false := by
  let bt := balancedBoolTreeCircuit b true
  let outBt : Fin 1 → Bool := fun o => bt.eval
    (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (balancedBoolTreeCircuit_numInputs b true)⟩)
    ⟨o.1, Nat.lt_of_lt_of_eq o.2 (balancedBoolTreeCircuit_numOutputs b true).symm⟩
  have h1 : (isZeroCircuit b).eval
      (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (isZeroCircuit_numInputs b)⟩) ⟨0, by simp⟩ =
      (bitwiseNotCircuit 1).eval (fun i => outBt ⟨i.1, Nat.lt_of_lt_of_eq i.2 (bitwiseNotCircuit_numInputs 1)⟩) ⟨0, by simp⟩ := by
    dsimp only [isZeroCircuit]
    refine (composeCircuit_eval bt (bitwiseNotCircuit 1) _ _ _).trans ?_
    refine arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => ?_) _ _ rfl
    dsimp only [outBt]
    exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
  rw [h1, bitwiseNotCircuit_eval 1 _ ⟨0, by simp⟩]
  simp only [Bool.not_eq_true']
  have hbt := balancedBoolTreeCircuit_eval b true
    (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (balancedBoolTreeCircuit_numInputs b true)⟩)
    ⟨0, by rw [balancedBoolTreeCircuit_numOutputs]; exact Nat.zero_lt_one⟩
  simp only [↓reduceIte] at hbt
  constructor
  · intro hfalse i
    by_contra hne
    have htrue : x i = true := Bool.eq_true_of_not_eq_false hne
    have hres : outBt ⟨0, by norm_num⟩ = true :=
      hbt.mpr ⟨⟨i.1, by rw [balancedBoolTreeCircuit_numInputs]; exact i.2⟩, htrue⟩
    rw [hfalse] at hres
    exact Bool.false_ne_true hres
  · intro hall
    by_contra hne
    have htrue : outBt ⟨0, by norm_num⟩ = true := Bool.eq_true_of_not_eq_false hne
    obtain ⟨j, hj⟩ := hbt.mp htrue
    have hjf := hall ⟨j.1, Nat.lt_of_lt_of_eq j.2 (balancedBoolTreeCircuit_numInputs b true)⟩
    rw [hjf] at hj
    exact Bool.false_ne_true hj

lemma isZeroCircuit_size (b : ℕ) : (isZeroCircuit b).size ≤ 4 * (b + 1) + 2 := by
  dsimp only [isZeroCircuit]
  rw [composeCircuit_size, bitwiseNotCircuit_size]
  exact Nat.add_le_add_right (balancedBoolTreeCircuit_size b true) 2

lemma isZeroCircuit_circuitDepth (b : ℕ) :
    (isZeroCircuit b).circuitDepth ≤ Nat.log 2 (b + 1) + 4 := by
  dsimp only [isZeroCircuit]
  refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
  have h1 := balancedBoolTreeCircuit_circuitDepth b true
  have h2 := bitwiseNotCircuit_circuitDepth 1
  omega

lemma isZeroCircuit_hasParamDirectGen_param {k : ℕ}
    (w : ℕ → (Fin k → ℕ) → ℕ) (hw : IsLogspaceComputableFn k w) :
    HasParamDirectCircuitGen k (fun n p => isZeroCircuit (w n p)) := by
  let cl := isLogspaceComputableFn_closure
  have hnot : HasParamDirectCircuitGen k (fun _ _ => bitwiseNotCircuit 1) :=
    bitwiseNotCircuit_hasParamDirectGen (fun _ _ => 1) (cl.1 k 1)
  exact composeCircuit_inr_id_loc (fun n p => balancedBoolTreeCircuit (w n p) true)
    (fun _ _ => bitwiseNotCircuit 1)
    (balancedBoolTreeCircuit_hasParamDirectGen w true hw) hnot
    (fun n p i => by
      rw [balancedBoolTreeCircuit_numOutputs]
      exact Nat.lt_of_lt_of_eq i.2 (bitwiseNotCircuit_numInputs 1))

private lemma intMatMulTrunc_eval_zmod (r c k bIn bOut : ℕ)
    (A : Matrix (Fin r) (Fin k) ℤ) (B : Matrix (Fin k) (Fin c) ℤ)
    (x : Fin ((r * k + k * c) * bIn) → Bool) (hbIn : 2 ≤ bIn) (hbOut : 1 ≤ bOut)
    (hA : ∀ i j, bitsToInt (fun bit : Fin bIn => x ⟨(i.1 * k + j.1) * bIn + bit.1,
      lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2)
        (Nat.mul_le_mul_right bIn (Nat.le_add_right _ _))⟩) = A i j)
    (hB : ∀ i j, bitsToInt (fun bit : Fin bIn => x ⟨r * k * bIn + (i.1 * c + j.1) * bIn + bit.1, by
      have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2
      calc r * k * bIn + (i.1 * c + j.1) * bIn + bit.1
          = r * k * bIn + ((i.1 * c + j.1) * bIn + bit.1) := by ring
        _ < r * k * bIn + (k * c) * bIn := Nat.add_lt_add_left h1 _
        _ = (r * k + k * c) * bIn := by ring⟩) = B i j) :
    ∀ i j, ((bitsToInt (fun bit : Fin bOut =>
      (intMatMulTrunc r c k bIn bOut).eval
        (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (intMatMulTrunc_numInputs r c k bIn bOut)⟩)
        ⟨(i.1 * c + j.1) * bOut + bit.1, by
          simp only [intMatMulTrunc_numOutputs]
          exact mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩) : ℤ) : ZMod (2 ^ bOut)) =
      (((A * B) i j : ℤ) : ZMod (2 ^ bOut)) := by
  intro i j
  have hbOut0 : bOut ≠ 0 := Nat.ne_of_gt hbOut
  let wRaw := 2 * bIn + Nat.log 2 (k + 1) + 2
  let raw := intMatMulCircuit r c k bIn
  let rawCell : Fin wRaw → Bool := fun bit =>
    raw.eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (intMatMulCircuit_numInputs r c k bIn)⟩)
      ⟨(i.1 * c + j.1) * wRaw + bit.1, by
        simp only [raw, intMatMulCircuit_numOutputs]
        exact mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩
  let rawOut : Fin raw.numOutputs → Bool := fun u =>
    raw.eval (fun u0 => x ⟨u0.1, Nat.lt_of_lt_of_eq u0.2 (intMatMulCircuit_numInputs r c k bIn)⟩) u
  have hraw_eq : bitsToInt rawCell = (A * B) i j :=
    intMatMulCircuit_eval r c k bIn A B x hbIn hA hB i j
  let truncCell : Fin bOut → Bool := fun bit =>
    (intMatMulTrunc r c k bIn bOut).eval
      (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (intMatMulTrunc_numInputs r c k bIn bOut)⟩)
      ⟨(i.1 * c + j.1) * bOut + bit.1, by
        simp only [intMatMulTrunc_numOutputs]
        exact mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩
  change ((bitsToInt truncCell : ℤ) : ZMod (2 ^ bOut)) = _
  have hdiv : ∀ bit : Fin bOut, ((i.1 * c + j.1) * bOut + bit.1) / bOut = i.1 * c + j.1 := by
    intro bit; rw [mul_comm (i.1 * c + j.1) bOut, Nat.mul_add_div hbOut, Nat.div_eq_of_lt bit.2, add_zero]
  have hmod : ∀ bit : Fin bOut, ((i.1 * c + j.1) * bOut + bit.1) % bOut = bit.1 := by
    intro bit; rw [mul_comm (i.1 * c + j.1) bOut, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.2]
  by_cases hle : bOut ≤ wRaw
  · let truncMap : Fin (r * c * bOut) → Fin raw.numOutputs := fun idx =>
      let cell := idx.1 / bOut
      let bit := idx.1 % bOut
      if hb0 : bOut = 0 then ⟨0, by have hi0 := idx.2; subst hb0; simp at hi0⟩
      else
        have hcell : cell < r * c := div_lt_of_lt_mul_left idx.2
        have hbit : bit < bOut := Nat.mod_lt _ (Nat.pos_of_ne_zero hb0)
        ⟨cell * wRaw + bit, by
          have hbound := mul_add_lt_mul_left hcell (lt_of_lt_of_le hbit hle)
          exact Nat.lt_of_lt_of_eq hbound (intMatMulCircuit_numOutputs r c k bIn).symm⟩
    have htrunc_eq : truncCell = fun bit : Fin bOut => rawCell ⟨bit.1, lt_of_lt_of_le bit.2 hle⟩ := by
      funext bit
      have hidx_eq : truncCell bit =
          (composeCircuit raw (wirePermCircuit raw.numOutputs (r * c * bOut) truncMap)
            (fun u => Sum.inr ⟨u.1, Nat.lt_of_lt_of_eq u.2 (wirePermCircuit_numInputs _ _ _)⟩)).eval
          (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by rw [composeCircuit_numInputs, intMatMulCircuit_numInputs])⟩)
          ⟨(i.1 * c + j.1) * bOut + bit.1, by
            rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]
            exact mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩ := by
        dsimp only [truncCell]
        have hC : intMatMulTrunc r c k bIn bOut =
            composeCircuit raw (wirePermCircuit raw.numOutputs (r * c * bOut) truncMap)
              (fun u => Sum.inr ⟨u.1, Nat.lt_of_lt_of_eq u.2 (wirePermCircuit_numInputs _ _ _)⟩) := by
          dsimp only [intMatMulTrunc]; rw [dif_pos hle]
        exact arithmeticCircuit_eval_congr hC _ _ (fun _ _ _ => rfl) _ _ rfl
      rw [hidx_eq]
      refine (composeCircuit_eval raw _ _ _ _).trans ?_
      refine (arithmeticCircuit_eval_congr rfl _ (fun u => rawOut ⟨u.1, Nat.lt_of_lt_of_eq u.2 (wirePermCircuit_numInputs _ _ _)⟩)
        (fun _ _ _ => by dsimp only [rawOut]; exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl)
        _ ⟨(i.1 * c + j.1) * bOut + bit.1,
          Nat.lt_of_lt_of_eq (mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2)
            (wirePermCircuit_numOutputs _ _ _).symm⟩ rfl).trans ?_
      refine (wirePermCircuit_eval_fin raw.numOutputs (r * c * bOut) truncMap rawOut
        ⟨(i.1 * c + j.1) * bOut + bit.1, mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩).trans ?_
      dsimp only [truncMap]
      rw [dif_neg hbOut0]
      exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ (by dsimp only [wRaw]; rw [hdiv bit, hmod bit])
    have hmod_trunc := bitsToInt_emod_eq_bitsToNat hbOut truncCell
    have hz_trunc : ((bitsToInt truncCell : ℤ) : ZMod (2 ^ bOut)) = (bitsToNat truncCell : ZMod (2 ^ bOut)) := by
      rw [← Int.cast_natCast (bitsToNat truncCell)]
      exact (ZMod.intCast_eq_intCast_iff (bitsToInt truncCell) (bitsToNat truncCell : ℤ) (2 ^ bOut)).mpr
        (by push_cast [Int.ModEq]; rw [hmod_trunc, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast bitsToNat_lt_two_pow truncCell)])
    have hnat_trunc : bitsToNat truncCell = bitsToNat rawCell % 2 ^ bOut := by
      rw [htrunc_eq]; exact bitsToNat_trunc hle rawCell
    have hz_mod : ((bitsToNat rawCell % 2 ^ bOut : ℕ) : ZMod (2 ^ bOut)) = (bitsToNat rawCell : ZMod (2 ^ bOut)) :=
      (ZMod.natCast_eq_natCast_iff _ _ (2 ^ bOut)).mpr (Nat.mod_modEq (bitsToNat rawCell) (2 ^ bOut))
    have hz_raw : (bitsToNat rawCell : ZMod (2 ^ bOut)) = ((bitsToInt rawCell : ℤ) : ZMod (2 ^ bOut)) := by
      have hmod2 := bitsToInt_emod_eq_bitsToNat (by omega : 0 < wRaw) rawCell
      have hdvd : (2 ^ bOut : ℤ) ∣ (2 ^ wRaw : ℤ) :=
        ⟨2 ^ (wRaw - bOut), by rw [← pow_add, Nat.add_sub_cancel' hle]⟩
      have hmod' := congrArg (· % (2 ^ bOut : ℤ)) hmod2
      rw [Int.emod_emod_of_dvd _ hdvd] at hmod'
      rw [← Int.cast_natCast (bitsToNat rawCell)]
      exact (ZMod.intCast_eq_intCast_iff (bitsToNat rawCell : ℤ) (bitsToInt rawCell) (2 ^ bOut)).mpr hmod'.symm
    rw [hz_trunc, hnat_trunc, hz_mod, hz_raw, hraw_eq]
  · have hlt : wRaw < bOut := Nat.lt_of_not_le hle
    let extMap : Fin (r * c * bOut) → Fin raw.numOutputs := fun idx =>
      let cell := idx.1 / bOut
      let bit := idx.1 % bOut
      if hb0 : bOut = 0 then ⟨0, by have hi0 := idx.2; subst hb0; simp at hi0⟩
      else
        have hcell : cell < r * c := div_lt_of_lt_mul_left idx.2
        if hbit : bit < wRaw then
          ⟨cell * wRaw + bit, by
            have hbound := mul_add_lt_mul_left hcell hbit
            exact Nat.lt_of_lt_of_eq hbound (intMatMulCircuit_numOutputs r c k bIn).symm⟩
        else
          ⟨cell * wRaw + (wRaw - 1), by
            have hw : 0 < wRaw := by omega
            have hbound := mul_add_lt_mul_left hcell (Nat.sub_lt hw Nat.zero_lt_one)
            exact Nat.lt_of_lt_of_eq hbound (intMatMulCircuit_numOutputs r c k bIn).symm⟩
    have htrunc_eq : truncCell = fun bit : Fin bOut =>
        if hbit : bit.1 < wRaw then rawCell ⟨bit.1, hbit⟩
        else rawCell ⟨wRaw - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := by
      funext bit
      have hidx_eq : truncCell bit =
          (composeCircuit raw (wirePermCircuit raw.numOutputs (r * c * bOut) extMap)
            (fun u => Sum.inr ⟨u.1, Nat.lt_of_lt_of_eq u.2 (wirePermCircuit_numInputs _ _ _)⟩)).eval
          (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by rw [composeCircuit_numInputs, intMatMulCircuit_numInputs])⟩)
          ⟨(i.1 * c + j.1) * bOut + bit.1, by
            rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]
            exact mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩ := by
        dsimp only [truncCell]
        have hC : intMatMulTrunc r c k bIn bOut =
            composeCircuit raw (wirePermCircuit raw.numOutputs (r * c * bOut) extMap)
              (fun u => Sum.inr ⟨u.1, Nat.lt_of_lt_of_eq u.2 (wirePermCircuit_numInputs _ _ _)⟩) := by
          dsimp only [intMatMulTrunc]; rw [dif_neg hle]
        exact arithmeticCircuit_eval_congr hC _ _ (fun _ _ _ => rfl) _ _ rfl
      rw [hidx_eq]
      refine (composeCircuit_eval raw _ _ _ _).trans ?_
      refine (arithmeticCircuit_eval_congr rfl _ (fun u => rawOut ⟨u.1, Nat.lt_of_lt_of_eq u.2 (wirePermCircuit_numInputs _ _ _)⟩)
        (fun _ _ _ => by dsimp only [rawOut]; exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl)
        _ ⟨(i.1 * c + j.1) * bOut + bit.1,
          Nat.lt_of_lt_of_eq (mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2)
            (wirePermCircuit_numOutputs _ _ _).symm⟩ rfl).trans ?_
      refine (wirePermCircuit_eval_fin raw.numOutputs (r * c * bOut) extMap rawOut
        ⟨(i.1 * c + j.1) * bOut + bit.1, mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩).trans ?_
      by_cases hbit : bit.1 < wRaw
      · rw [dif_pos hbit]
        refine arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ ?_
        dsimp only [extMap]; rw [dif_neg hbOut0, dif_pos (by rw [hmod bit]; exact hbit)]
        dsimp only; rw [hdiv bit, hmod bit]
      · rw [dif_neg hbit]
        refine arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ ?_
        dsimp only [extMap]; rw [dif_neg hbOut0, dif_neg (by rw [hmod bit]; exact hbit)]
        exact congrArg (fun z => z * wRaw + (wRaw - 1)) (hdiv bit)
    rw [htrunc_eq, signExt_bitsToInt_eq (by omega : 1 ≤ wRaw) (le_of_lt hlt) rawCell, hraw_eq]

private lemma intMatMulTrunc_size :
    ∃ p : Polynomial ℕ, ∀ r c k bIn bOut, (intMatMulTrunc r c k bIn bOut).size ≤ p.eval (r + c + k + bIn + bOut) := by
  obtain ⟨pmm, hpmm⟩ := intMatMulCircuit_size
  refine ⟨pmm + Polynomial.X ^ 3, fun r c k bIn bOut => ?_⟩
  let S := r + c + k + bIn + bOut
  have h1 : (intMatMulCircuit r c k bIn).size ≤ pmm.eval (r + c + k + bIn + bOut) :=
    le_trans (hpmm r c k bIn) (nat_poly_eval_mono pmm (by omega))
  have hrcb : r * c * bOut ≤ (r + c + k + bIn + bOut) ^ 3 := by
    have hr : r ≤ S := by omega
    have hc : c ≤ S := by omega
    have hbo : bOut ≤ S := by omega
    have hrc : r * c ≤ S * S := Nat.mul_le_mul hr hc
    have h3 : r * c * bOut ≤ S ^ 3 := calc
      r * c * bOut ≤ S * S * bOut := Nat.mul_le_mul_right bOut hrc
      _ ≤ S * S * S := Nat.mul_le_mul_left _ hbo
      _ = S ^ 3 := by ring
    exact h3
  dsimp only [intMatMulTrunc]
  by_cases hle : bOut ≤ 2 * bIn + Nat.log 2 (k + 1) + 2
  · rw [dif_pos hle, composeCircuit_size, wirePermCircuit_size]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]; omega
  · rw [dif_neg hle, composeCircuit_size, wirePermCircuit_size]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]; omega

private lemma intMatMulTrunc_circuitDepth :
    ∃ c0 : ℕ, ∀ r c k bIn bOut, (intMatMulTrunc r c k bIn bOut).circuitDepth ≤ c0 * Nat.log 2 (k + bIn + 2) := by
  obtain ⟨d, hd⟩ := intMatMulCircuit_circuitDepth
  refine ⟨d + 1, fun r c k bIn bOut => ?_⟩
  have hlog : 1 ≤ Nat.log 2 (k + bIn + 2) := Nat.log_pos (by norm_num) (by omega)
  have hraw := hd r c k bIn
  dsimp only [intMatMulTrunc]
  by_cases hle : bOut ≤ 2 * bIn + Nat.log 2 (k + 1) + 2
  · rw [dif_pos hle]
    refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    rw [wirePermCircuit_circuitDepth]; nlinarith
  · rw [dif_neg hle]
    refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    rw [wirePermCircuit_circuitDepth]; nlinarith

lemma intMatMulTrunc_hasParamDirectGen_param {m : ℕ}
    (r c k bIn bOut : ℕ → (Fin m → ℕ) → ℕ)
    (hr : IsLogspaceComputableFn m r) (hc : IsLogspaceComputableFn m c)
    (hk : IsLogspaceComputableFn m k) (hbIn : IsLogspaceComputableFn m bIn)
    (hbOut : IsLogspaceComputableFn m bOut) :
    HasParamDirectCircuitGen m (fun n p => intMatMulTrunc (r n p) (c n p) (k n p) (bIn n p) (bOut n p)) := by
  let cl := isLogspaceComputableFn_closure
  let wRaw : ℕ → (Fin m → ℕ) → ℕ := fun n p => 2 * bIn n p + Nat.log 2 (k n p + 1) + 2
  let rawNo : ℕ → (Fin m → ℕ) → ℕ := fun n p => r n p * c n p * wRaw n p
  let truncNo : ℕ → (Fin m → ℕ) → ℕ := fun n p => r n p * c n p * bOut n p
  have hwRaw : IsLogspaceComputableFn m wRaw :=
    cl.2.2.2.1 m _ _ (cl.2.2.2.1 m _ _ (cl.2.2.2.2.2.1 m _ _ (cl.1 m 2) hbIn)
      (cl.2.2.2.2.2.2.2.2.1 m _ (cl.2.2.2.1 m _ _ hk (cl.1 m 1)))) (cl.1 m 2)
  have hrawNo : IsLogspaceComputableFn m rawNo :=
    cl.2.2.2.2.2.1 m _ _ (cl.2.2.2.2.2.1 m _ _ hr hc) hwRaw
  have htruncNo : IsLogspaceComputableFn m truncNo :=
    cl.2.2.2.2.2.1 m _ _ (cl.2.2.2.2.2.1 m _ _ hr hc) hbOut
  have hrawGen := intMatMulCircuit_hasParamDirectGen_param r c k bIn hr hc hk hbIn
  let bOut1 : ℕ → (Fin (m + 1) → ℕ) → ℕ := fun n q => bOut n (fun i => q i.castSucc)
  let wRaw1 : ℕ → (Fin (m + 1) → ℕ) → ℕ := fun n q => wRaw n (fun i => q i.castSucc)
  have hbOut1 : IsLogspaceComputableFn (m + 1) bOut1 := isLogspaceComputableFn_weakenLast hbOut
  have hwRaw1 : IsLogspaceComputableFn (m + 1) wRaw1 := isLogspaceComputableFn_weakenLast hwRaw
  let i1 : ℕ → (Fin (m + 1) → ℕ) → ℕ := fun _ q => q (Fin.last m)
  have hi1 : IsLogspaceComputableFn (m + 1) i1 := cl.2.1 (m + 1) (Fin.last m)
  let cell1 : ℕ → (Fin (m + 1) → ℕ) → ℕ := fun n q => if bOut1 n q = 0 then 0 else i1 n q / bOut1 n q
  let bit1 : ℕ → (Fin (m + 1) → ℕ) → ℕ := fun n q => if bOut1 n q = 0 then 0 else i1 n q % bOut1 n q
  have hcell1 : IsLogspaceComputableFn (m + 1) cell1 := cl.2.2.2.2.2.2.1 (m + 1) _ _ hi1 hbOut1
  have hbit1 : IsLogspaceComputableFn (m + 1) bit1 := cl.2.2.2.2.2.2.2.1 (m + 1) _ _ hi1 hbOut1
  let mapTrunc : (n : ℕ) → (p : Fin m → ℕ) → Fin (truncNo n p) → Fin (rawNo n p) := fun n p i =>
    if hb0 : bOut n p = 0 then ⟨0, by
      have hzero : truncNo n p = 0 := by dsimp only [truncNo]; rw [hb0, mul_zero]
      exact absurd (Nat.lt_of_lt_of_eq i.2 hzero) (Nat.not_lt_zero _)⟩
    else if hle : bOut n p ≤ wRaw n p then
      ⟨(i.1 / bOut n p) * wRaw n p + (i.1 % bOut n p), by
        have hc := div_lt_of_lt_mul_left i.2
        have hbit := Nat.mod_lt i.1 (Nat.pos_of_ne_zero hb0)
        exact mul_add_lt_mul_left hc (lt_of_lt_of_le hbit hle)⟩
    else ⟨0, by
      have hc := div_lt_of_lt_mul_left i.2
      dsimp only [rawNo]
      exact Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hc) (by dsimp only [wRaw]; omega)⟩
  let mapExt : (n : ℕ) → (p : Fin m → ℕ) → Fin (truncNo n p) → Fin (rawNo n p) := fun n p i =>
    if hb0 : bOut n p = 0 then ⟨0, by
      have hzero : truncNo n p = 0 := by dsimp only [truncNo]; rw [hb0, mul_zero]
      exact absurd (Nat.lt_of_lt_of_eq i.2 hzero) (Nat.not_lt_zero _)⟩
    else
      have hc := div_lt_of_lt_mul_left i.2
      if hbit : i.1 % bOut n p < wRaw n p then
        ⟨(i.1 / bOut n p) * wRaw n p + (i.1 % bOut n p), mul_add_lt_mul_left hc hbit⟩
      else ⟨(i.1 / bOut n p) * wRaw n p + (wRaw n p - 1),
        mul_add_lt_mul_left hc (Nat.sub_lt (by dsimp only [wRaw]; omega : 0 < wRaw n p) Nat.zero_lt_one)⟩
  have htruncMapGen : HasParamDirectCircuitGen m (fun n p => wirePermCircuit (rawNo n p) (truncNo n p) (mapTrunc n p)) := by
    refine wirePermCircuit_hasParamDirectGen rawNo truncNo mapTrunc hrawNo htruncNo ?_
    have hbr : IsLogspaceComputableFn (m + 1) fun n q => cell1 n q * wRaw1 n q + bit1 n q :=
      cl.2.2.2.1 (m + 1) _ _ (cl.2.2.2.2.2.1 (m + 1) _ _ hcell1 hwRaw1) hbit1
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (ifLtI_loc hi1 (isLogspaceComputableFn_weakenLast htruncNo)
        (ifEqI_loc hbOut1 (cl.1 (m + 1) 0) (cl.1 (m + 1) 0)
          (ifLeI_loc hbOut1 hwRaw1 hbr (cl.1 (m + 1) 0)))
        (cl.1 (m + 1) 0))
    dsimp only [mapTrunc, bOut1, wRaw1, i1, cell1, bit1]
    by_cases hlt : q (Fin.last m) < r n (fun i => q i.castSucc) * c n (fun i => q i.castSucc) * bOut n (fun i => q i.castSucc)
    · rw [dif_pos hlt, if_pos hlt]
      have hb0 : bOut n (fun i => q i.castSucc) ≠ 0 := by intro h0; rw [h0, mul_zero] at hlt; exact Nat.not_lt_zero _ hlt
      rw [dif_neg hb0, if_neg hb0]
      by_cases hle : bOut n (fun i => q i.castSucc) ≤ wRaw n (fun i => q i.castSucc)
      · rw [dif_pos hle, if_pos hle]; simp only [hb0, ↓reduceIte]
      · rw [dif_neg hle, if_neg hle]
    · rw [dif_neg hlt, if_neg hlt]
  have hextMapGen : HasParamDirectCircuitGen m (fun n p => wirePermCircuit (rawNo n p) (truncNo n p) (mapExt n p)) := by
    refine wirePermCircuit_hasParamDirectGen rawNo truncNo mapExt hrawNo htruncNo ?_
    have hbr1 : IsLogspaceComputableFn (m + 1) fun n q => cell1 n q * wRaw1 n q + bit1 n q :=
      cl.2.2.2.1 (m + 1) _ _ (cl.2.2.2.2.2.1 (m + 1) _ _ hcell1 hwRaw1) hbit1
    have hbr2 : IsLogspaceComputableFn (m + 1) fun n q => cell1 n q * wRaw1 n q + (wRaw1 n q - 1) :=
      cl.2.2.2.1 (m + 1) _ _ (cl.2.2.2.2.2.1 (m + 1) _ _ hcell1 hwRaw1) (cl.2.2.2.2.1 (m + 1) _ _ hwRaw1 (cl.1 (m + 1) 1))
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (ifLtI_loc hi1 (isLogspaceComputableFn_weakenLast htruncNo)
        (ifEqI_loc hbOut1 (cl.1 (m + 1) 0) (cl.1 (m + 1) 0)
          (ifLtI_loc hbit1 hwRaw1 hbr1 hbr2))
        (cl.1 (m + 1) 0))
    dsimp only [mapExt, bOut1, wRaw1, i1, cell1, bit1]
    by_cases hlt : q (Fin.last m) < r n (fun i => q i.castSucc) * c n (fun i => q i.castSucc) * bOut n (fun i => q i.castSucc)
    · rw [dif_pos hlt, if_pos hlt]
      have hb0 : bOut n (fun i => q i.castSucc) ≠ 0 := by intro h0; rw [h0, mul_zero] at hlt; exact Nat.not_lt_zero _ hlt
      rw [dif_neg hb0, if_neg hb0]
      simp only [hb0, ↓reduceIte]
      split_ifs <;> rfl
    · rw [dif_neg hlt, if_neg hlt]
  let cTrunc : ℕ → (Fin m → ℕ) → BoolCircuit := fun n p =>
    composeCircuit (intMatMulCircuit (r n p) (c n p) (k n p) (bIn n p))
      (wirePermCircuit (rawNo n p) (truncNo n p) (mapTrunc n p))
      (fun i => Sum.inr ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _))
        (intMatMulCircuit_numOutputs _ _ _ _).symm⟩)
  let cExt : ℕ → (Fin m → ℕ) → BoolCircuit := fun n p =>
    composeCircuit (intMatMulCircuit (r n p) (c n p) (k n p) (bIn n p))
      (wirePermCircuit (rawNo n p) (truncNo n p) (mapExt n p))
      (fun i => Sum.inr ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _))
        (intMatMulCircuit_numOutputs _ _ _ _).symm⟩)
  have hcTrunc : HasParamDirectCircuitGen m cTrunc :=
    composeCircuit_inr_id_loc _ _ hrawGen htruncMapGen (fun n p i => by
      rw [intMatMulCircuit_numOutputs]
      exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _))
  have hcExt : HasParamDirectCircuitGen m cExt :=
    composeCircuit_inr_id_loc _ _ hrawGen hextMapGen (fun n p i => by
      rw [intMatMulCircuit_numOutputs]
      exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _))
  have hite := hasParamDirectCircuitGen_ite (fun n p => bOut n p - wRaw n p) cTrunc cExt
    (cl.2.2.2.2.1 m _ _ hbOut hwRaw) hcTrunc hcExt
  refine hasParamDirectCircuitGen_congr_loc (fun n p => ?_) hite
  dsimp only [intMatMulTrunc]
  by_cases hle : bOut n p ≤ wRaw n p
  · have hsub : bOut n p - wRaw n p = 0 := Nat.sub_eq_zero_of_le hle
    rw [if_pos hsub, dif_pos hle]
    dsimp only [cTrunc]
    refine composeArithmeticCircuit_congr_eq rfl (wirePermCircuit_congr_all (intMatMulCircuit_numOutputs _ _ _ _).symm rfl fun _ _ _ => ?_) (fun _ => rfl)
    dsimp only [mapTrunc]
    by_cases hb0 : bOut n p = 0
    · rw [dif_pos hb0, dif_pos hb0]
    · rw [dif_neg hb0, dif_neg hb0, dif_pos hle]
  · have hsub : ¬ bOut n p - wRaw n p = 0 := by omega
    rw [if_neg hsub, dif_neg hle]
    dsimp only [cExt]
    refine composeArithmeticCircuit_congr_eq rfl (wirePermCircuit_congr_all (intMatMulCircuit_numOutputs _ _ _ _).symm rfl fun _ _ _ => ?_) (fun _ => rfl)
    dsimp only [mapExt]
    split_ifs with hb0 hbit <;> rfl

private lemma composeCircuit_inr_wire_loc {k : ℕ}
    (C₁ C₂ : ℕ → (Fin k → ℕ) → BoolCircuit)
    (wire : ∀ n p, Fin (C₂ n p).numInputs → Fin (C₁ n p).numOutputs)
    (hC₁ : HasParamDirectCircuitGen k C₁)
    (hC₂ : HasParamDirectCircuitGen k C₂)
    (hwire : IsLogspaceComputableFn (k + 1) (fun n a =>
      let p : Fin k → ℕ := fun i => a i.castSucc
      let idx := a (Fin.last k)
      if h : idx < (C₂ n p).numInputs then (wire n p ⟨idx, h⟩).1 else 0)) :
    HasParamDirectCircuitGen k (fun n p =>
      composeCircuit (C₁ n p) (C₂ n p) (fun i => Sum.inr (wire n p i))) := by
  let cl := isLogspaceComputableFn_closure
  refine composeCircuit_preserve_paramDirectGen C₁ C₂ (fun n p i => Sum.inr (wire n p i))
    hC₁ hC₂ ?_ hwire
  refine isLogspaceComputableFn_congr (fun n a => ?_)
    (ifLtI_loc (cl.2.1 (k + 1) (Fin.last k)) (isLogspaceComputableFn_weakenLast hC₂.numInputs_comp)
      (cl.1 (k + 1) 1) (cl.1 (k + 1) 0))
  dsimp only
  split_ifs <;> rfl

private lemma berkowitzAPowsCircuit_eval (n b : ℕ) (hn : n ≠ 0) (k : Fin n)
    (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin (n * n * b) → Bool) (hb : 2 ≤ b)
    (hA : ∀ i j, bitsToInt (fun bit : Fin b => x ⟨(i.1 * n + j.1) * b + bit.1,
      mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩) = A i j) :
    let bMat := bkzBMat n b
    let xIn : Fin (berkowitzAPowsCircuit n b hn k).numInputs → Bool :=
      fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (berkowitzAPowsCircuit_numInputs n b hn k)⟩
    let Mk : Matrix (Fin n) (Fin n) ℤ := fun r0 c0 =>
      if hrc : r0.1 < n - k.1 - 1 ∧ c0.1 < n - k.1 - 1 then
        A ⟨k.1 + 1 + r0.1, by omega⟩ ⟨k.1 + 1 + c0.1, by omega⟩
      else 0
    (∀ i j : Fin n, bitsToInt (fun bit : Fin bMat =>
      (berkowitzAPowsCircuit n b hn k).eval xIn ⟨(i.1 * n + j.1) * bMat + bit.1, by
        rw [berkowitzAPowsCircuit_numOutputs]
        exact lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2)
          (Nat.le_add_right _ _)⟩) = A i j) ∧
    (∀ (t i j : Fin n), bitsToInt (fun bit : Fin bMat =>
      (berkowitzAPowsCircuit n b hn k).eval xIn ⟨n * n * bMat + t.1 * (n * n * bMat) + (i.1 * n + j.1) * bMat + bit.1, by
        rw [berkowitzAPowsCircuit_numOutputs]
        have h1 := mul_add_lt_mul_left t.2 (mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2)
        dsimp only [bMat] at *; omega⟩) = (Mk ^ t.1) i j) := by
  intro bMat xIn Mk
  have hb0 : b ≠ 0 := by omega
  have hb_pos : 0 < b := by omega
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hbbMat : b ≤ bMat := by
    dsimp only [bMat, bkzBMat]
    have h1 : b ≤ n * (b + Nat.log 2 (n + 1) + 3) :=
      le_trans (by omega : b ≤ 1 * (b + Nat.log 2 (n + 1) + 3)) (Nat.mul_le_mul_right _ hn_pos)
    omega
  let zeroAndIn := shareParCircuit (constCircuit (n * n * b) 1 (fun _ => false))
    (wirePermCircuit (n * n * b) (n * n * b) id)
    (by rw [constCircuit_numInputs, wirePermCircuit_numInputs])
  let extractMk := composeCircuit zeroAndIn
    (wirePermCircuit (1 + n * n * b) (n * n * b) fun idx =>
      if hb0' : b = 0 then ⟨0, by omega⟩
      else
        let bit := idx.1 % b
        let c := idx.1 / b
        let r0 := c / n
        let c0 := c % n
        if hrc : r0 < n - k.1 - 1 ∧ c0 < n - k.1 - 1 then
          ⟨1 + ((k.1 + 1 + r0) * n + (k.1 + 1 + c0)) * b + bit, by
            have hnr : k.1 + 1 + r0 < n := by omega
            have hnc : k.1 + 1 + c0 < n := by omega
            have hbit : bit < b := Nat.mod_lt _ (Nat.pos_of_ne_zero hb0')
            have hbound := mul_add_lt_mul_left (mul_add_lt_mul_left hnr hnc) hbit
            omega⟩
        else ⟨0, by omega⟩)
    (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < 1 + n * n * b := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
      dsimp only [zeroAndIn]
      rw [shareParCircuit_numOutputs, constCircuit_numOutputs, wirePermCircuit_numOutputs]
      exact hi⟩)
  let pows := composeCircuit extractMk (intMatPowBatchCircuit n b)
    (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < n * n * b := Nat.lt_of_lt_of_eq i.2 (intMatPowBatchCircuit_numInputs n b)
      dsimp only [extractMk]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]; exact hi⟩)
  let extA := if hb0' : b = 0 then constCircuit (n * n * b) (n * n * bMat) (fun _ => false)
    else wirePermCircuit (n * n * b) (n * n * bMat) fun idx =>
      let cell := idx.1 / bMat
      let bit := idx.1 % bMat
      have hcell : cell < n * n := div_lt_of_lt_mul_left idx.2
      if hbit : bit < b then ⟨cell * b + bit, mul_add_lt_mul_left hcell hbit⟩
      else ⟨cell * b + (b - 1),
        mul_add_lt_mul_left hcell (Nat.sub_lt (Nat.pos_of_ne_zero hb0') Nat.zero_lt_one)⟩
  have hext_in : extA.numInputs = n * n * b := by
    dsimp only [extA]; rw [dif_neg hb0, wirePermCircuit_numInputs]
  have hext_out : extA.numOutputs = n * n * bMat := by
    dsimp only [extA]; rw [dif_neg hb0, wirePermCircuit_numOutputs]
  have hpows_in : pows.numInputs = n * n * b := by
    dsimp only [pows, extractMk, zeroAndIn]
    rw [composeCircuit_numInputs, composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs]
  have hpows_out : pows.numOutputs = n * (n * n * bMat) := by
    dsimp only [pows]; rw [composeCircuit_numOutputs, intMatPowBatchCircuit_numOutputs]
  have hextA_eval : ∀ i j : Fin n, bitsToInt (fun bit : Fin bMat =>
      (berkowitzAPowsCircuit n b hn k).eval xIn ⟨(i.1 * n + j.1) * bMat + bit.1, by
        rw [berkowitzAPowsCircuit_numOutputs]
        exact lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2)
          (Nat.le_add_right _ _)⟩) = A i j := by
    intro i j
    have hcell_lt : (i.1 * n + j.1) * bMat < n * n * bMat :=
      Nat.mul_lt_mul_of_pos_right (mul_add_lt_mul_left i.2 j.2) (by dsimp only [bMat, bkzBMat]; omega)
    have hbit_lt : ∀ bit : Fin bMat, (i.1 * n + j.1) * bMat + bit.1 < n * n * bMat :=
      fun bit => mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2
    have hslice : (fun bit : Fin bMat => (berkowitzAPowsCircuit n b hn k).eval xIn ⟨(i.1 * n + j.1) * bMat + bit.1, by
        rw [berkowitzAPowsCircuit_numOutputs]
        exact lt_of_lt_of_le (hbit_lt bit) (Nat.le_add_right _ _)⟩) =
        fun bit : Fin bMat => if hbit : bit.1 < b then
          x ⟨(i.1 * n + j.1) * b + bit.1, mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) hbit⟩
        else x ⟨(i.1 * n + j.1) * b + (b - 1), mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) (Nat.sub_lt hb_pos Nat.zero_lt_one)⟩ := by
      funext bit
      dsimp only [berkowitzAPowsCircuit]
      refine (shareParCircuit_eval extA pows _ _ _).trans ?_
      rw [dif_pos (by rw [hext_out]; exact hbit_lt bit)]
      obtain ⟨fext, hfext, hfext_eq⟩ : ∃ f, extA = wirePermCircuit (n * n * b) (n * n * bMat) f ∧
          ∀ idx : Fin (n * n * bMat), (f idx).1 =
            if idx.1 % bMat < b then (idx.1 / bMat) * b + idx.1 % bMat else (idx.1 / bMat) * b + (b - 1) :=
        ⟨_, by dsimp only [extA]; exact dif_neg hb0, fun idx => by split_ifs <;> rfl⟩
      refine (arithmeticCircuit_eval_congr hfext _ (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (wirePermCircuit_numInputs _ _ _)⟩)
        (fun _ _ _ => rfl) _ ⟨(i.1 * n + j.1) * bMat + bit.1, Nat.lt_of_lt_of_eq (hbit_lt bit) (wirePermCircuit_numOutputs _ _ _).symm⟩ rfl).trans ?_
      refine (wirePermCircuit_eval_fin (n * n * b) (n * n * bMat) fext _ ⟨(i.1 * n + j.1) * bMat + bit.1, hbit_lt bit⟩).trans ?_
      have hdiv : ((i.1 * n + j.1) * bMat + bit.1) / bMat = i.1 * n + j.1 := by
        rw [mul_comm (i.1 * n + j.1) bMat, Nat.mul_add_div (by dsimp only [bMat, bkzBMat]; omega), Nat.div_eq_of_lt bit.2, add_zero]
      have hmod : ((i.1 * n + j.1) * bMat + bit.1) % bMat = bit.1 := by
        rw [mul_comm (i.1 * n + j.1) bMat, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.2]
      have hval := hfext_eq ⟨(i.1 * n + j.1) * bMat + bit.1, hbit_lt bit⟩
      dsimp only at hval
      rw [hdiv, hmod] at hval
      by_cases hbit : bit.1 < b
      · rw [dif_pos hbit]; rw [if_pos hbit] at hval; congr 1; exact Fin.ext hval
      · rw [dif_neg hbit]; rw [if_neg hbit] at hval; congr 1; exact Fin.ext hval
    have hsig := signExt_bitsToInt_eq (by omega : 1 ≤ b) hbbMat
      (fun bit : Fin b => x ⟨(i.1 * n + j.1) * b + bit.1, mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩)
    have hcon : (fun bit : Fin bMat => (berkowitzAPowsCircuit n b hn k).eval xIn ⟨(i.1 * n + j.1) * bMat + bit.1, by
        rw [berkowitzAPowsCircuit_numOutputs]
        exact lt_of_lt_of_le (hbit_lt bit) (Nat.le_add_right _ _)⟩) =
        fun bit : Fin bMat => if hbit : bit.1 < b then
          x ⟨(i.1 * n + j.1) * b + (⟨bit.1, hbit⟩ : Fin b).1, mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) (⟨bit.1, hbit⟩ : Fin b).2⟩
        else x ⟨(i.1 * n + j.1) * b + (⟨b - 1, Nat.sub_lt hb_pos Nat.zero_lt_one⟩ : Fin b).1,
          mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) (⟨b - 1, Nat.sub_lt hb_pos Nat.zero_lt_one⟩ : Fin b).2⟩ := hslice
    rw [hcon, hsig]
    exact hA i j
  refine ⟨hextA_eval, ?_⟩
  let mkIn : Fin (n * n * b) → Bool := fun idx =>
    extractMk.eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by
      dsimp only [extractMk, zeroAndIn]; rw [composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs])⟩)
      ⟨idx.1, Nat.lt_of_lt_of_eq idx.2 (by dsimp only [extractMk]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs])⟩
  have hmkIn : ∀ r0 c0 : Fin n, bitsToInt (fun bit : Fin b => mkIn ⟨(r0.1 * n + c0.1) * b + bit.1,
      mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2⟩) = Mk r0 c0 := by
    intro r0 c0
    have hslice : (fun bit : Fin b => mkIn ⟨(r0.1 * n + c0.1) * b + bit.1,
        mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2⟩) =
        fun bit : Fin b => if hrc : r0.1 < n - k.1 - 1 ∧ c0.1 < n - k.1 - 1 then
          x ⟨((k.1 + 1 + r0.1) * n + (k.1 + 1 + c0.1)) * b + bit.1,
            mul_add_lt_mul_left (mul_add_lt_mul_left (by omega) (by omega)) bit.2⟩
        else false := by
      funext bit
      dsimp only [mkIn, extractMk]
      let zOut : Fin (1 + n * n * b) → Bool := fun u =>
        zeroAndIn.eval (fun v => x ⟨v.1, Nat.lt_of_lt_of_eq v.2 (by
          dsimp only [zeroAndIn]; rw [shareParCircuit_numInputs, constCircuit_numInputs])⟩)
          ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by
            dsimp only [zeroAndIn]; rw [shareParCircuit_numOutputs, constCircuit_numOutputs, wirePermCircuit_numOutputs])⟩
      have hz0 : zOut ⟨0, by omega⟩ = false := by
        dsimp only [zOut, zeroAndIn]
        refine (shareParCircuit_eval _ _ _ _ _).trans ?_
        rw [dif_pos (Nat.lt_of_lt_of_eq Nat.zero_lt_one (constCircuit_numOutputs _ _ _).symm)]
        exact constCircuit_eval (n * n * b) 1 (fun _ => false) _ ⟨0, by rw [constCircuit_numOutputs]; exact Nat.zero_lt_one⟩
      have hzS : ∀ u : Fin (n * n * b), zOut ⟨1 + u.1, by omega⟩ = x u := by
        intro u
        dsimp only [zOut, zeroAndIn]
        refine (shareParCircuit_eval _ _ _ _ _).trans ?_
        have hnot : ¬ 1 + u.1 < (constCircuit (n * n * b) 1 fun _ => false).numOutputs := by
          rw [constCircuit_numOutputs]; omega
        rw [dif_neg hnot]
        have hsub : 1 + u.1 - (constCircuit (n * n * b) 1 fun _ => false).numOutputs = u.1 := by
          rw [constCircuit_numOutputs]; omega
        refine (arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _
          ⟨u.1, by rw [wirePermCircuit_numOutputs]; exact u.2⟩ hsub).trans ?_
        exact wirePermCircuit_eval_fin (n * n * b) (n * n * b) id _ u
      refine (composeCircuit_eval zeroAndIn _ _ _ _).trans ?_
      refine (arithmeticCircuit_eval_congr rfl _ (fun u => zOut ⟨u.1, Nat.lt_of_lt_of_eq u.2 (wirePermCircuit_numInputs _ _ _)⟩)
        (fun _ _ _ => by dsimp only [zOut]; exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl)
        _ ⟨(r0.1 * n + c0.1) * b + bit.1, by rw [wirePermCircuit_numOutputs]; exact mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2⟩ rfl).trans ?_
      refine (wirePermCircuit_eval_fin (1 + n * n * b) (n * n * b) _ zOut
        ⟨(r0.1 * n + c0.1) * b + bit.1, mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2⟩).trans ?_
      rw [dif_neg hb0]
      have hdivb : ((r0.1 * n + c0.1) * b + bit.1) / b = r0.1 * n + c0.1 := by
        rw [mul_comm (r0.1 * n + c0.1) b, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt bit.2, add_zero]
      have hmodb : ((r0.1 * n + c0.1) * b + bit.1) % b = bit.1 := by
        rw [mul_comm (r0.1 * n + c0.1) b, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.2]
      have hdivn : (r0.1 * n + c0.1) / n = r0.1 := by
        rw [mul_comm r0.1 n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt c0.2, add_zero]
      have hmodn : (r0.1 * n + c0.1) % n = c0.1 := by
        rw [mul_comm r0.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt c0.2]
      simp only [hdivb, hmodb, hdivn, hmodn]
      by_cases hrc : r0.1 < n - k.1 - 1 ∧ c0.1 < n - k.1 - 1
      · rw [dif_pos hrc, dif_pos hrc]
        refine Eq.trans (congrArg zOut (Fin.ext (by ring))) (hzS ⟨((k.1 + 1 + r0.1) * n + (k.1 + 1 + c0.1)) * b + bit.1,
          mul_add_lt_mul_left (mul_add_lt_mul_left (by omega) (by omega)) bit.2⟩)
      · rw [dif_neg hrc, dif_neg hrc]
        exact hz0
    rw [hslice]
    dsimp only [Mk]
    by_cases hrc : r0.1 < n - k.1 - 1 ∧ c0.1 < n - k.1 - 1
    · simp only [dif_pos hrc]
      exact hA ⟨k.1 + 1 + r0.1, by omega⟩ ⟨k.1 + 1 + c0.1, by omega⟩
    · simp only [dif_neg hrc]
      exact (bitsToInt_eq_zero_iff hb_pos _).mpr (fun _ => rfl)
  have hpows_ev := intMatPowBatchCircuit_eval n b Mk mkIn hb hmkIn
  intro t i j
  have hbit_eq : (fun bit : Fin bMat => (berkowitzAPowsCircuit n b hn k).eval xIn
      ⟨n * n * bMat + t.1 * (n * n * bMat) + (i.1 * n + j.1) * bMat + bit.1, by
        rw [berkowitzAPowsCircuit_numOutputs]
        have h1 := mul_add_lt_mul_left t.2 (mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2)
        dsimp only [bMat] at *; omega⟩) =
      fun bit : Fin bMat => (intMatPowBatchCircuit n b).eval
        (fun u => mkIn ⟨u.1, Nat.lt_of_lt_of_eq u.2 (intMatPowBatchCircuit_numInputs n b)⟩)
        ⟨t.1 * (n * n * bMat) + (i.1 * n + j.1) * bMat + bit.1, by
          simp only [intMatPowBatchCircuit_numOutputs]
          have h1 := mul_add_lt_mul_left t.2 (mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2)
          dsimp only [bMat, bkzBMat] at *; omega⟩ := by
    funext bit
    dsimp only [berkowitzAPowsCircuit]
    refine (shareParCircuit_eval extA pows _ _ _).trans ?_
    have hnot : ¬ n * n * bMat + t.1 * (n * n * bMat) + (i.1 * n + j.1) * bMat + bit.1 < extA.numOutputs := by
      rw [hext_out]; omega
    rw [dif_neg hnot]
    have hsub : n * n * bMat + t.1 * (n * n * bMat) + (i.1 * n + j.1) * bMat + bit.1 - extA.numOutputs =
        t.1 * (n * n * bMat) + (i.1 * n + j.1) * bMat + bit.1 := by
      rw [hext_out]; omega
    refine (arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _
      ⟨t.1 * (n * n * bMat) + (i.1 * n + j.1) * bMat + bit.1, by
        rw [hpows_out]
        have h1 := mul_add_lt_mul_left t.2 (mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2)
        dsimp only [bMat] at *; omega⟩ hsub).trans ?_
    refine (composeCircuit_eval extractMk (intMatPowBatchCircuit n b) _ _ _).trans ?_
    exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => by
      dsimp only [mkIn]
      exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl) _ _ rfl
  rw [hbit_eq]
  exact hpows_ev t i j

private lemma berkowitzAPowsCircuit_size :
    ∃ p : Polynomial ℕ, ∀ n b (hn : n ≠ 0) (k : Fin n),
      (berkowitzAPowsCircuit n b hn k).size ≤ p.eval (n + b) := by
  obtain ⟨pip, hpip⟩ := intMatPowBatchCircuit_size
  let S : Polynomial ℕ := Polynomial.X
  let B : Polynomial ℕ := (S + Polynomial.C 4) ^ 2
  refine ⟨pip + Polynomial.C 4 * S ^ 2 * B + 1, fun n b hn k => ?_⟩
  have hmat : n * n * bkzBMat n b ≤ (n + b) ^ 2 * (n + b + 4) ^ 2 :=
    Nat.mul_le_mul (le_trans (Nat.mul_le_mul (Nat.le_add_right n b) (Nat.le_add_right n b))
      (le_of_eq (sq (n + b)).symm)) (bkz_BMat_le_poly n b)
  have h1 : n * n * b ≤ n * n * bkzBMat n b := by
    refine Nat.mul_le_mul_left _ ?_
    dsimp only [bkzBMat]
    by_cases hn0 : n = 0
    · exact absurd hn0 hn
    · have := Nat.pos_of_ne_zero hn0
      calc b ≤ 1 * (b + Nat.log 2 (n + 1) + 3) := by omega
        _ ≤ n * (b + Nat.log 2 (n + 1) + 3) := Nat.mul_le_mul_right _ this
        _ ≤ _ := Nat.le_add_right _ _
  have hpow := pip.eval (n + b)
  have hpip_n := hpip n b
  dsimp only [berkowitzAPowsCircuit]
  rw [shareParCircuit_size, composeCircuit_size, composeCircuit_size, shareParCircuit_size,
    constCircuit_size, wirePermCircuit_size, wirePermCircuit_size]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, S, B]
  have h4 : 4 * (n + b) ^ 2 * (n + b + 4) ^ 2 = 4 * ((n + b) ^ 2 * (n + b + 4) ^ 2) := by ring
  rw [h4]
  by_cases hb0 : b = 0
  · rw [dif_pos hb0, constCircuit_size]; omega
  · rw [dif_neg hb0, wirePermCircuit_size]; omega

private lemma berkowitzAPowsCircuit_circuitDepth :
    ∃ c : ℕ, ∀ n b (hn : n ≠ 0) (k : Fin n),
      (berkowitzAPowsCircuit n b hn k).circuitDepth ≤
        c * Nat.log 2 (n + 2) * Nat.log 2 (n * b + n + 2) := by
  obtain ⟨cp, hcp⟩ := intMatPowBatchCircuit_circuitDepth
  refine ⟨cp + 4, fun n b hn k => ?_⟩
  have hlog1 : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by norm_num) (by omega)
  have hlog2 : 1 ≤ Nat.log 2 (n * b + n + 2) := Nat.log_pos (by norm_num) (by omega)
  dsimp only [berkowitzAPowsCircuit]
  refine le_trans (shareParCircuit_circuitDepth _ _ _) (max_le ?_ ?_)
  · by_cases hb0 : b = 0
    · rw [dif_pos hb0, constCircuit_circuitDepth]; exact Nat.zero_le _
    · rw [dif_neg hb0, wirePermCircuit_circuitDepth]; exact Nat.zero_le _
  · refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    have hzero_d : (shareParCircuit (constCircuit (n * n * b) 1 (fun _ => false))
        (wirePermCircuit (n * n * b) (n * n * b) id)
        (by rw [constCircuit_numInputs, wirePermCircuit_numInputs])).circuitDepth ≤ 0 :=
      le_trans (shareParCircuit_circuitDepth _ _ _)
        (by rw [constCircuit_circuitDepth, wirePermCircuit_circuitDepth, max_self])
    refine le_trans (Nat.add_le_add (Nat.add_le_add_right
      ((composeCircuit_circuitDepth_le _ _ _).trans
        (Nat.add_le_add (Nat.add_le_add_right hzero_d 1) (Nat.le_of_eq (wirePermCircuit_circuitDepth _ _ _))))
      1) (hcp n b)) ?_
    nlinarith [hlog1, hlog2]

def bkzAPowsWrap (n b k : ℕ) : BoolCircuit :=
  if hn : n = 0 then constCircuit (n * n * b) (n * n * bkzBMat n b + n * (n * n * bkzBMat n b)) (fun _ => false)
  else
    let k' : Fin n := ⟨min k (n - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.zero_lt_one)⟩
    berkowitzAPowsCircuit n b hn k'

lemma bkzAPowsWrap_eq {n b : ℕ} (hn : n ≠ 0) (k : Fin n) :
    bkzAPowsWrap n b k.1 = berkowitzAPowsCircuit n b hn k := by
  dsimp only [bkzAPowsWrap]
  rw [dif_neg hn]
  have hk : min k.1 (n - 1) = k.1 := min_eq_left (by omega)
  congr 1; exact Fin.ext hk

private lemma bkzAPowsWrap_hasParamDirectGen :
    HasParamDirectCircuitGen 2 (fun n a => bkzAPowsWrap n (a 0) (a 1)) := by
  let cl := isLogspaceComputableFn_closure
  let nFn : ℕ → (Fin 2 → ℕ) → ℕ := fun n _ => n
  let bFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a 0
  let kFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a 1
  have hnFn : IsLogspaceComputableFn 2 nFn := cl.2.2.1 2
  have hbFn : IsLogspaceComputableFn 2 bFn := cl.2.1 2 0
  have hkFn : IsLogspaceComputableFn 2 kFn := cl.2.1 2 1
  let kCapped : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => kFn n a - (kFn n a - (nFn n a - 1))
  have hkCapped : IsLogspaceComputableFn 2 kCapped :=
    cl.2.2.2.2.1 2 _ _ hkFn (cl.2.2.2.2.1 2 _ _ hkFn (cl.2.2.2.2.1 2 _ _ hnFn (cl.1 2 1)))
  have hkCapped_eq : ∀ n a, kCapped n a = min (a 1) (n - 1) := by
    intro n a; dsimp only [kCapped, kFn, nFn]; omega
  let bMatFn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => bkzBMat n (bFn n a)
  have hbMatFn : IsLogspaceComputableFn 2 bMatFn :=
    cl.2.2.2.1 2 _ _ (cl.2.2.2.2.2.1 2 _ _ hnFn
      (cl.2.2.2.1 2 _ _ (cl.2.2.2.1 2 _ _ hbFn
        (cl.2.2.2.2.2.2.2.2.1 2 _ (cl.2.2.2.1 2 _ _ hnFn (cl.1 2 1)))) (cl.1 2 3))) (cl.1 2 2)
  let inBits : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => n * n * bFn n a
  let matBits : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => n * n * bMatFn n a
  have hinBits : IsLogspaceComputableFn 2 inBits :=
    cl.2.2.2.2.2.1 2 _ _ (cl.2.2.2.2.2.1 2 _ _ hnFn hnFn) hbFn
  have hmatBits : IsLogspaceComputableFn 2 matBits :=
    cl.2.2.2.2.2.1 2 _ _ (cl.2.2.2.2.2.1 2 _ _ hnFn hnFn) hbMatFn
  let zeroAndInC : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    shareParCircuit (constCircuit (inBits n a) 1 (fun _ => false))
      (wirePermCircuit (inBits n a) (inBits n a) id)
      (by rw [constCircuit_numInputs, wirePermCircuit_numInputs])
  have hzeroAndIn : HasParamDirectCircuitGen 2 zeroAndInC := by
    refine shareParCircuit_preserve_paramDirectGen _ _ (fun n a => by
      rw [constCircuit_numInputs, wirePermCircuit_numInputs]) ?_ ?_
    · exact constCircuit_hasParamDirectGen inBits (fun _ _ => 1) _ hinBits (cl.1 2 1)
        (isLogspaceComputableFn_congr (fun _ _ => by simp) (cl.1 3 0))
    · refine wirePermCircuit_hasParamDirectGen inBits inBits (fun _ _ i => i) hinBits hinBits ?_
      refine isLogspaceComputableFn_congr (fun n a => ?_)
        (ifLtI_loc (cl.2.1 3 (Fin.last 2)) (isLogspaceComputableFn_weakenLast hinBits)
          (cl.2.1 3 (Fin.last 2)) (cl.1 3 0))
      dsimp only; split_ifs <;> rfl
  let extPermMap : (n : ℕ) → (a : Fin 2 → ℕ) → Fin (inBits n a) → Fin (1 + inBits n a) := fun n a idx =>
    if hb0 : a 0 = 0 then ⟨0, Nat.zero_lt_one.trans_le (Nat.le_add_right _ _)⟩
    else
      let bit := idx.1 % a 0
      let c := idx.1 / a 0
      let r0 := c / n
      let c0 := c % n
      if hrc : r0 < n - kCapped n a - 1 ∧ c0 < n - kCapped n a - 1 then
        ⟨1 + ((kCapped n a + 1 + r0) * n + (kCapped n a + 1 + c0)) * a 0 + bit, by
          dsimp only [kCapped, kFn, nFn] at hrc
          have hnr : kCapped n a + 1 + r0 < n := by dsimp only [kCapped, kFn, nFn]; omega
          have hnc : kCapped n a + 1 + c0 < n := by dsimp only [kCapped, kFn, nFn]; omega
          have hbit : bit < a 0 := Nat.mod_lt _ (Nat.pos_of_ne_zero hb0)
          have hbound := mul_add_lt_mul_left (mul_add_lt_mul_left hnr hnc) hbit
          dsimp only [inBits, bFn]; omega⟩
      else ⟨0, Nat.zero_lt_one.trans_le (Nat.le_add_right _ _)⟩
  have hextPerm : HasParamDirectCircuitGen 2 (fun n a => wirePermCircuit (1 + inBits n a) (inBits n a) (extPermMap n a)) := by
    refine wirePermCircuit_hasParamDirectGen (fun n a => 1 + inBits n a) inBits extPermMap
      (cl.2.2.2.1 2 _ _ (cl.1 2 1) hinBits) hinBits ?_
    let n3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n _ => n
    let b3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ q => q (Fin.castSucc 0)
    let k3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => kCapped n (fun i => q i.castSucc)
    have hk3 : IsLogspaceComputableFn 3 k3 := isLogspaceComputableFn_weakenLast hkCapped
    let i3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ q => q (Fin.last 2)
    have hn3 : IsLogspaceComputableFn 3 n3 := cl.2.2.1 3
    have hb3 : IsLogspaceComputableFn 3 b3 := cl.2.1 3 (Fin.castSucc 0)
    have hi3 : IsLogspaceComputableFn 3 i3 := cl.2.1 3 (Fin.last 2)
    let bit3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => if b3 n q = 0 then 0 else i3 n q % b3 n q
    let c3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => if b3 n q = 0 then 0 else i3 n q / b3 n q
    let r03 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => if n3 n q = 0 then 0 else c3 n q / n3 n q
    let c03 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => if n3 n q = 0 then 0 else c3 n q % n3 n q
    have hbit3 : IsLogspaceComputableFn 3 bit3 := cl.2.2.2.2.2.2.2.1 3 _ _ hi3 hb3
    have hc3 : IsLogspaceComputableFn 3 c3 := cl.2.2.2.2.2.2.1 3 _ _ hi3 hb3
    have hr03 : IsLogspaceComputableFn 3 r03 := cl.2.2.2.2.2.2.1 3 _ _ hc3 hn3
    have hc03 : IsLogspaceComputableFn 3 c03 := cl.2.2.2.2.2.2.2.1 3 _ _ hc3 hn3
    let rLim3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => n3 n q - k3 n q - 1
    have hrLim3 : IsLogspaceComputableFn 3 rLim3 :=
      cl.2.2.2.2.1 3 _ _ (cl.2.2.2.2.1 3 _ _ hn3 hk3) (cl.1 3 1)
    have hbr : IsLogspaceComputableFn 3 fun n q =>
        1 + ((k3 n q + 1 + r03 n q) * n3 n q + (k3 n q + 1 + c03 n q)) * b3 n q + bit3 n q :=
      cl.2.2.2.1 3 _ _ (cl.2.2.2.1 3 _ _ (cl.1 3 1)
        (cl.2.2.2.2.2.1 3 _ _ (cl.2.2.2.1 3 _ _
          (cl.2.2.2.2.2.1 3 _ _ (cl.2.2.2.1 3 _ _ (cl.2.2.2.1 3 _ _ hk3 (cl.1 3 1)) hr03) hn3)
          (cl.2.2.2.1 3 _ _ (cl.2.2.2.1 3 _ _ hk3 (cl.1 3 1)) hc03)) hb3)) hbit3
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (ifLtI_loc hi3 (isLogspaceComputableFn_weakenLast hinBits)
        (ifEqI_loc hb3 (cl.1 3 0) (cl.1 3 0)
          (ifLtI_loc hr03 hrLim3 (ifLtI_loc hc03 hrLim3 hbr (cl.1 3 0)) (cl.1 3 0)))
        (cl.1 3 0))
    dsimp only [extPermMap, inBits, bFn, n3, b3, k3, i3, bit3, c3, r03, c03, rLim3]
    by_cases hlt : q (Fin.last 2) < n * n * (fun i : Fin 2 => q i.castSucc) 0
    · rw [dif_pos hlt, if_pos hlt]
      have hb0 : (fun i : Fin 2 => q i.castSucc) 0 ≠ 0 := by intro h0; rw [h0, mul_zero] at hlt; exact Nat.not_lt_zero _ hlt
      have hn0 : n ≠ 0 := by intro h0; rw [h0, zero_mul, zero_mul] at hlt; exact Nat.not_lt_zero _ hlt
      have hb0' : q (Fin.castSucc 0) ≠ 0 := hb0
      rw [dif_neg hb0, if_neg hb0']
      simp only [hb0', ↓reduceIte, hn0]
      dsimp only [kCapped, kFn, nFn]
      by_cases hrc1 : q (Fin.last 2) / q (Fin.castSucc 0) / n <
          n - (q (Fin.castSucc 1) - (q (Fin.castSucc 1) - (n - 1))) - 1
      · by_cases hrc2 : q (Fin.last 2) / q (Fin.castSucc 0) % n <
            n - (q (Fin.castSucc 1) - (q (Fin.castSucc 1) - (n - 1))) - 1
        · rw [dif_pos ⟨hrc1, hrc2⟩]; dsimp only; rw [if_pos hrc1, if_pos hrc2]
        · rw [dif_neg (fun h => hrc2 h.2)]; dsimp only; rw [if_pos hrc1, if_neg hrc2]
      · rw [dif_neg (fun h => hrc1 h.1)]; dsimp only; rw [if_neg hrc1]
    · rw [dif_neg hlt, if_neg hlt]
  let extractMkC : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (zeroAndInC n a) (wirePermCircuit (1 + inBits n a) (inBits n a) (extPermMap n a))
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < 1 + inBits n a := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
        dsimp only [zeroAndInC]
        rw [shareParCircuit_numOutputs, constCircuit_numOutputs, wirePermCircuit_numOutputs]
        exact hi⟩)
  have hextractMk : HasParamDirectCircuitGen 2 extractMkC :=
    composeCircuit_inr_id_loc _ _ hzeroAndIn hextPerm (fun n a i => by
      dsimp only [zeroAndInC]
      rw [shareParCircuit_numOutputs, constCircuit_numOutputs, wirePermCircuit_numOutputs]
      exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _))
  have hpows0 : HasParamDirectCircuitGen 2 (fun n a => intMatPowBatchCircuit n (a 0)) :=
    hasParamDirectCircuitGen_compVec (fun n v => intMatPowBatchCircuit n (v 0))
      intMatPowBatchCircuit_hasParamDirectGen (fun _ => bFn) (fun _ => hbFn)
  let powsC : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (extractMkC n a) (intMatPowBatchCircuit n (a 0))
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < inBits n a := Nat.lt_of_lt_of_eq i.2 (intMatPowBatchCircuit_numInputs n (a 0))
        dsimp only [extractMkC]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]; exact hi⟩)
  have hpowsC : HasParamDirectCircuitGen 2 powsC :=
    composeCircuit_inr_id_loc extractMkC (fun n a => intMatPowBatchCircuit n (a 0)) hextractMk hpows0 (fun n a i => by
      dsimp only [extractMkC, inBits, bFn]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]
      exact Nat.lt_of_lt_of_eq i.2 (intMatPowBatchCircuit_numInputs n (a 0)))
  let extA0 : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a => constCircuit (inBits n a) (matBits n a) (fun _ => false)
  have hextA0 : HasParamDirectCircuitGen 2 extA0 :=
    constCircuit_hasParamDirectGen inBits matBits _ hinBits hmatBits
      (isLogspaceComputableFn_congr (fun _ _ => by simp) (cl.1 3 0))
  let inSafe : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => if a 0 = 0 then 1 else inBits n a
  have hinSafe : IsLogspaceComputableFn 2 inSafe :=
    ifEqI_loc hbFn (cl.1 2 0) (cl.1 2 1) hinBits
  let extA1Map : (n : ℕ) → (a : Fin 2 → ℕ) → Fin (matBits n a) → Fin (inSafe n a) := fun n a idx =>
    if hb0 : a 0 = 0 then ⟨0, by dsimp only [inSafe]; rw [if_pos hb0]; exact Nat.zero_lt_one⟩
    else
      let cell := idx.1 / bMatFn n a
      let bit := idx.1 % bMatFn n a
      have hcell : cell < n * n := div_lt_of_lt_mul_left idx.2
      have hinEq : inSafe n a = n * n * a 0 := by dsimp only [inSafe, inBits, bFn]; rw [if_neg hb0]
      if hbit : bit < a 0 then ⟨cell * a 0 + bit, Nat.lt_of_lt_of_eq (mul_add_lt_mul_left hcell hbit) hinEq.symm⟩
      else ⟨cell * a 0 + (a 0 - 1), Nat.lt_of_lt_of_eq (mul_add_lt_mul_left hcell (Nat.sub_lt (Nat.pos_of_ne_zero hb0) Nat.zero_lt_one)) hinEq.symm⟩
  let extA1 : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    wirePermCircuit (inSafe n a) (matBits n a) (extA1Map n a)
  have hextA1 : HasParamDirectCircuitGen 2 extA1 := by
    refine wirePermCircuit_hasParamDirectGen inSafe matBits extA1Map hinSafe hmatBits ?_
    let b3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ q => q (Fin.castSucc 0)
    let bMat3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => bMatFn n (fun i => q i.castSucc)
    have hbMat3 : IsLogspaceComputableFn 3 bMat3 := isLogspaceComputableFn_weakenLast hbMatFn
    let i3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ q => q (Fin.last 2)
    have hb3 : IsLogspaceComputableFn 3 b3 := cl.2.1 3 (Fin.castSucc 0)
    have hi3 : IsLogspaceComputableFn 3 i3 := cl.2.1 3 (Fin.last 2)
    let cell3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => if bMat3 n q = 0 then 0 else i3 n q / bMat3 n q
    let bit3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => if bMat3 n q = 0 then 0 else i3 n q % bMat3 n q
    have hcell3 : IsLogspaceComputableFn 3 cell3 := cl.2.2.2.2.2.2.1 3 _ _ hi3 hbMat3
    have hbit3 : IsLogspaceComputableFn 3 bit3 := cl.2.2.2.2.2.2.2.1 3 _ _ hi3 hbMat3
    have hbr1 : IsLogspaceComputableFn 3 fun n q => cell3 n q * b3 n q + bit3 n q :=
      cl.2.2.2.1 3 _ _ (cl.2.2.2.2.2.1 3 _ _ hcell3 hb3) hbit3
    have hbr2 : IsLogspaceComputableFn 3 fun n q => cell3 n q * b3 n q + (b3 n q - 1) :=
      cl.2.2.2.1 3 _ _ (cl.2.2.2.2.2.1 3 _ _ hcell3 hb3) (cl.2.2.2.2.1 3 _ _ hb3 (cl.1 3 1))
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (ifLtI_loc hi3 (isLogspaceComputableFn_weakenLast hmatBits)
        (ifEqI_loc hb3 (cl.1 3 0) (cl.1 3 0) (ifLtI_loc hbit3 hb3 hbr1 hbr2)) (cl.1 3 0))
    dsimp only [extA1Map, matBits, bMatFn, bFn, b3, bMat3, i3, cell3, bit3]
    by_cases hlt : q (Fin.last 2) < n * n * bkzBMat n ((fun i : Fin 2 => q i.castSucc) 0)
    · rw [dif_pos hlt, if_pos hlt]
      have hbMat_pos : bkzBMat n ((fun i : Fin 2 => q i.castSucc) 0) ≠ 0 := by dsimp only [bkzBMat]; omega
      by_cases hb0 : q (Fin.castSucc 0) = 0
      · have hb0' : (fun i : Fin 2 => q i.castSucc) 0 = 0 := hb0
        rw [dif_pos hb0']; dsimp only; rw [if_pos hb0]
      · have hb0' : (fun i : Fin 2 => q i.castSucc) 0 ≠ 0 := hb0
        rw [dif_neg hb0']
        refine Eq.trans ?_ (if_neg hb0).symm
        simp only [hbMat_pos, ↓reduceIte]
        split_ifs <;> rfl
    · rw [dif_neg hlt, if_neg hlt]
  let extAC : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    if a 0 = 0 then extA0 n a else extA1 n a
  have hextAC : HasParamDirectCircuitGen 2 extAC :=
    hasParamDirectCircuitGen_ite bFn extA0 extA1 hbFn hextA0 hextA1
  let bodyC : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    shareParCircuit (extAC n a) (powsC n a) (by
      dsimp only [extAC, extA0, extA1, inSafe, powsC, extractMkC, zeroAndInC, inBits, bFn]
      rw [composeCircuit_numInputs, composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs]
      by_cases hb0 : a 0 = 0
      · rw [if_pos hb0, constCircuit_numInputs]
      · rw [if_neg hb0, wirePermCircuit_numInputs, if_neg hb0])
  have hbodyC : HasParamDirectCircuitGen 2 bodyC :=
    shareParCircuit_preserve_paramDirectGen extAC powsC (fun n a => by
      dsimp only [extAC, extA0, extA1, inSafe, powsC, extractMkC, zeroAndInC, inBits, bFn]
      rw [composeCircuit_numInputs, composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs]
      by_cases hb0 : a 0 = 0
      · rw [if_pos hb0, constCircuit_numInputs]
      · rw [if_neg hb0, wirePermCircuit_numInputs, if_neg hb0]) hextAC hpowsC
  let dummyC : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    constCircuit (inBits n a) (matBits n a + n * matBits n a) (fun _ => false)
  have hdummyC : HasParamDirectCircuitGen 2 dummyC :=
    constCircuit_hasParamDirectGen inBits (fun n a => matBits n a + n * matBits n a) _
      hinBits (cl.2.2.2.1 2 _ _ hmatBits (cl.2.2.2.2.2.1 2 _ _ hnFn hmatBits))
      (isLogspaceComputableFn_congr (fun _ _ => by simp) (cl.1 3 0))
  have hite := hasParamDirectCircuitGen_ite nFn dummyC bodyC hnFn hdummyC hbodyC
  refine hasParamDirectCircuitGen_congr_loc (fun n a => ?_) hite
  dsimp only [bkzAPowsWrap]
  by_cases hn0 : n = 0
  · rw [if_pos hn0, dif_pos hn0]
  · rw [if_neg hn0, dif_neg hn0]
    dsimp only [berkowitzAPowsCircuit, bodyC, powsC, extractMkC, zeroAndInC]
    refine shareParArithmeticCircuit_congr_eq ?_ ?_
    · dsimp only [extAC, extA0, extA1]
      by_cases hb0 : a 0 = 0
      · rw [if_pos hb0, dif_pos hb0]
      · rw [if_neg hb0, dif_neg hb0]
        refine wirePermCircuit_congr_all (by dsimp only [inSafe, inBits, bFn]; rw [if_neg hb0]) rfl fun idx _ _ => ?_
        dsimp only [extA1Map]; rw [dif_neg hb0]
        split_ifs <;> rfl
    · refine composeArithmeticCircuit_congr_eq ?_ rfl (fun _ => rfl)
      refine composeArithmeticCircuit_congr_eq rfl ?_ (fun _ => rfl)
      refine wirePermArithmeticCircuit_congr rfl fun idx _ _ => ?_
      dsimp only [extPermMap]
      simp only [hkCapped_eq]

private lemma bkz_Mk_pow_subM_eq {n : ℕ} (k : Fin n) (A : Matrix (Fin n) (Fin n) ℤ) :
    let rLen := n - k.1 - 1
    let Mk : Matrix (Fin n) (Fin n) ℤ := fun r0 c0 =>
      if hrc : r0.1 < rLen ∧ c0.1 < rLen then
        A ⟨k.1 + 1 + r0.1, by omega⟩ ⟨k.1 + 1 + c0.1, by omega⟩
      else 0
    let subM : Matrix (Fin rLen) (Fin rLen) ℤ := fun a b =>
      A ⟨k.1 + 1 + a.1, by omega⟩ ⟨k.1 + 1 + b.1, by omega⟩
    ∀ (m : ℕ) (u v : Fin n) (hu : u.1 < rLen) (hv : v.1 < rLen),
      (Mk ^ m) u v = (subM ^ m) ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
  intro rLen Mk subM m
  induction m with
  | zero =>
    intro u v hu hv
    simp only [pow_zero, Matrix.one_apply]
    have heq : (u = v) ↔ ((⟨u.1, hu⟩ : Fin rLen) = ⟨v.1, hv⟩) := by
      simp [Fin.ext_iff]
    by_cases huv : u = v
    · rw [if_pos huv, if_pos (heq.mp huv)]
    · rw [if_neg huv, if_neg (fun h => huv (heq.mpr h))]
  | succ m ih =>
    intro u v hu hv
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    have hsum_split : (∑ w : Fin n, (Mk ^ m) u w * Mk w v) =
        ∑ w ∈ Finset.univ.filter (fun w : Fin n => w.1 < rLen), (Mk ^ m) u w * Mk w v := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hw_not => ?_
      have hnw : ¬ w.1 < rLen := by simpa using hw_not
      have h0 : Mk w v = 0 := by dsimp only [Mk]; rw [dif_neg (fun h => hnw h.1)]
      rw [h0, mul_zero]
    rw [hsum_split]
    refine Finset.sum_bij' (fun (w : Fin n) hw => ⟨w.1, (Finset.mem_filter.mp hw).2⟩)
      (fun (w : Fin rLen) _ => ⟨w.1, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro w _; exact Finset.mem_univ _
    · intro w _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩
    · intro w _; ext; rfl
    · intro w _; ext; rfl
    · intro w hw
      have hwr : w.1 < rLen := (Finset.mem_filter.mp hw).2
      rw [ih u w hu hwr]
      congr 1
      dsimp only [Mk]
      rw [dif_pos ⟨hwr, hv⟩]

private lemma berkowitzDotTCircuit_eval_zmod (n b : ℕ) (hn : n ≠ 0) (k t : Fin n)
    (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin (n * n * b) → Bool) (hb : 2 ≤ b)
    (hA : ∀ i j, bitsToInt (fun bit : Fin b => x ⟨(i.1 * n + j.1) * b + bit.1,
      mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩) = A i j) :
    let bProd := bkzBProd n b
    let rLen := n - k.1 - 1
    let subM : Matrix (Fin rLen) (Fin rLen) ℤ := fun a b =>
      A ⟨k.1 + 1 + a.1, by omega⟩ ⟨k.1 + 1 + b.1, by omega⟩
    let xIn : Fin (berkowitzDotTCircuit n b hn k t).numInputs → Bool :=
      fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (berkowitzDotTCircuit_numInputs n b hn k t)⟩
    ((bitsToInt (fun bit : Fin bProd =>
      (berkowitzDotTCircuit n b hn k t).eval xIn
        ⟨bit.1, Nat.lt_of_lt_of_eq bit.2 (berkowitzDotTCircuit_numOutputs n b hn k t).symm⟩) : ℤ) :
      ZMod (2 ^ bProd)) =
    -((∑ u : Fin rLen, ∑ v : Fin rLen,
        A k ⟨k.1 + 1 + u.1, by omega⟩ * (subM ^ t.1) u v *
          A ⟨k.1 + 1 + v.1, by omega⟩ k : ℤ) : ZMod (2 ^ bProd)) := by
  intro bProd rLen subM xIn
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let bMat := bkzBMat n b
  have hbMat2 : 2 ≤ bMat := by dsimp only [bMat, bkzBMat]; omega
  have hbProd1 : 1 ≤ bProd := by dsimp only [bProd, bkzBProd]; omega
  let aAndPows := berkowitzAPowsCircuit n b hn k
  have haAndPows_in : aAndPows.numInputs = n * n * b := berkowitzAPowsCircuit_numInputs n b hn k
  have haAndPows_out : aAndPows.numOutputs = n * n * bMat + n * (n * n * bMat) :=
    berkowitzAPowsCircuit_numOutputs n b hn k
  let xAP : Fin aAndPows.numInputs → Bool := fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 haAndPows_in⟩
  have hAP := berkowitzAPowsCircuit_eval n b hn k A x hb hA
  let Mk : Matrix (Fin n) (Fin n) ℤ := fun r0 c0 =>
    if hrc : r0.1 < rLen ∧ c0.1 < rLen then
      A ⟨k.1 + 1 + r0.1, by omega⟩ ⟨k.1 + 1 + c0.1, by omega⟩
    else 0
  let zeroMask := shareParCircuit (constCircuit aAndPows.numOutputs 1 (fun _ => false))
    (wirePermCircuit aAndPows.numOutputs aAndPows.numOutputs id)
    (by rw [constCircuit_numInputs, wirePermCircuit_numInputs])
  have hzeroMask_out : zeroMask.numOutputs = 1 + (n * n * bMat + n * (n * n * bMat)) :=
    ((shareParCircuit_numOutputs _ _ _).trans (by rw [constCircuit_numOutputs, wirePermCircuit_numOutputs])).trans
      (congrArg (1 + ·) haAndPows_out)
  have hzeroMask_out1 : zeroMask.numOutputs = 1 + aAndPows.numOutputs :=
    (shareParCircuit_numOutputs _ _ _).trans (by rw [constCircuit_numOutputs, wirePermCircuit_numOutputs])
  let apOut : Fin aAndPows.numOutputs → Bool := fun u => aAndPows.eval xAP u
  have hzm0 : zeroMask.eval (fun u => apOut ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by
      dsimp only [zeroMask]; rw [shareParCircuit_numInputs, constCircuit_numInputs])⟩)
      ⟨0, by rw [hzeroMask_out1]; exact Nat.add_pos_left Nat.zero_lt_one _⟩ = false := by
    dsimp only [zeroMask]
    refine (shareParCircuit_eval _ _ _ _ _).trans ?_
    rw [dif_pos (Nat.lt_of_lt_of_eq Nat.zero_lt_one (constCircuit_numOutputs _ _ _).symm)]
    exact constCircuit_eval _ 1 (fun _ => false) _ ⟨0, by rw [constCircuit_numOutputs]; exact Nat.zero_lt_one⟩
  have hzmS : ∀ u : Fin aAndPows.numOutputs,
      zeroMask.eval (fun v => apOut ⟨v.1, Nat.lt_of_lt_of_eq v.2 (by
        dsimp only [zeroMask]; rw [shareParCircuit_numInputs, constCircuit_numInputs])⟩)
        ⟨1 + u.1, by rw [hzeroMask_out1]; omega⟩ = apOut u := by
    intro u
    dsimp only [zeroMask]
    refine (shareParCircuit_eval _ _ _ _ _).trans ?_
    have hnot : ¬ 1 + u.1 < (constCircuit aAndPows.numOutputs 1 fun _ => false).numOutputs := by
      rw [constCircuit_numOutputs]; omega
    rw [dif_neg hnot]
    have hsub : 1 + u.1 - (constCircuit aAndPows.numOutputs 1 fun _ => false).numOutputs = u.1 := by
      rw [constCircuit_numOutputs]; omega
    refine (arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _
      ⟨u.1, by rw [wirePermCircuit_numOutputs]; exact u.2⟩ hsub).trans ?_
    exact wirePermCircuit_eval_fin aAndPows.numOutputs aAndPows.numOutputs id _ u
  let matColClean := composeCircuit zeroMask (intMatMulTrunc n 1 n bMat bMat) fun idx =>
    have hidx_lt : idx.1 < (n * n + n * 1) * bMat :=
      Nat.lt_of_lt_of_eq idx.2 (intMatMulTrunc_numInputs n 1 n bMat bMat)
    if hidx : idx.1 < n * n * bMat then
      let cell := idx.1 / bMat
      let bit := idx.1 % bMat
      let row := cell / n
      let col := cell % n
      if hrc : row < rLen ∧ col < rLen then
        Sum.inr ⟨1 + n * n * bMat + t.1 * (n * n * bMat) + (row * n + col) * bMat + bit, by
          have hbit : bit < bMat := Nat.mod_lt _ (Nat.succ_pos _)
          have hrow_n : row < n := lt_of_lt_of_le hrc.1 (by omega)
          have hcol_n : col < n := lt_of_lt_of_le hrc.2 (by omega)
          have hmat : n * n * bMat + (t.1 * (n * n * bMat) + ((row * n + col) * bMat + bit)) <
              n * n * bMat + n * (n * n * bMat) :=
            Nat.add_lt_add_left
              (mul_add_lt_mul_left t.2 (mul_add_lt_mul_left (mul_add_lt_mul_left hrow_n hcol_n) hbit))
              (n * n * bMat)
          have hbound : 1 + n * n * bMat + t.1 * (n * n * bMat) + (row * n + col) * bMat + bit <
              1 + (n * n * bMat + n * (n * n * bMat)) := by omega
          exact Nat.lt_of_lt_of_eq hbound hzeroMask_out.symm⟩
      else Sum.inr ⟨0, Nat.lt_of_lt_of_eq (Nat.add_pos_left Nat.zero_lt_one _) hzeroMask_out1.symm⟩
    else
      let rest := idx.1 - n * n * bMat
      let u := rest / bMat
      let bit := rest % bMat
      if hu : u < rLen then
        Sum.inr ⟨1 + ((k.1 + 1 + u) * n + k.1) * bMat + bit, by
          have hbit : bit < bMat := Nat.mod_lt _ (Nat.succ_pos _)
          have hrow : k.1 + 1 + u < n := by omega
          have hcell : ((k.1 + 1 + u) * n + k.1) * bMat + bit < n * n * bMat + n * (n * n * bMat) :=
            Nat.lt_of_lt_of_le
              (mul_add_lt_mul_left (mul_add_lt_mul_left hrow k.2) hbit)
              (Nat.le_add_right (n * n * bMat) (n * (n * n * bMat)))
          have hbound : 1 + ((k.1 + 1 + u) * n + k.1) * bMat + bit <
              1 + (n * n * bMat + n * (n * n * bMat)) := by omega
          exact Nat.lt_of_lt_of_eq hbound hzeroMask_out.symm⟩
      else Sum.inr ⟨0, Nat.lt_of_lt_of_eq (Nat.add_pos_left Nat.zero_lt_one _) hzeroMask_out1.symm⟩
  have hmatColClean_in : matColClean.numInputs = aAndPows.numOutputs :=
    (composeCircuit_numInputs _ _ _).trans ((shareParCircuit_numInputs _ _ _).trans (constCircuit_numInputs _ _ _))
  let mVec := composeCircuit aAndPows matColClean (fun i =>
    Sum.inr ⟨i.1, Nat.lt_of_lt_of_eq i.2 hmatColClean_in⟩)
  have hmVec_in : mVec.numInputs = n * n * b := (composeCircuit_numInputs _ _ _).trans haAndPows_in
  have hmVec_out : mVec.numOutputs = n * bMat :=
    (composeCircuit_numOutputs _ _ _).trans ((composeCircuit_numOutputs _ _ _).trans
      ((intMatMulTrunc_numOutputs n 1 n bMat bMat).trans (congrArg (· * bMat) (mul_one n))))
  let rAndVec := shareParCircuit aAndPows mVec (haAndPows_in.trans hmVec_in.symm)
  have hrAndVec_out : rAndVec.numOutputs = aAndPows.numOutputs + n * bMat :=
    (shareParCircuit_numOutputs _ _ _).trans (congrArg (aAndPows.numOutputs + ·) hmVec_out)
  let Mclean : Matrix (Fin n) (Fin n) ℤ := fun row col =>
    if hrc : row.1 < rLen ∧ col.1 < rLen then (Mk ^ t.1) row col else 0
  let colClean : Matrix (Fin n) (Fin 1) ℤ := fun u _ =>
    if hu : u.1 < rLen then A ⟨k.1 + 1 + u.1, by omega⟩ k else 0
  let mulCleanIn : Fin ((n * n + n * 1) * bMat) → Bool := fun idx =>
    zeroMask.eval (fun v => apOut ⟨v.1, Nat.lt_of_lt_of_eq v.2 (by
      dsimp only [zeroMask]; rw [shareParCircuit_numInputs, constCircuit_numInputs])⟩)
      (if hidx : idx.1 < n * n * bMat then
        let cell := idx.1 / bMat; let bit := idx.1 % bMat; let row := cell / n; let col := cell % n
        if hrc : row < rLen ∧ col < rLen then
          ⟨1 + n * n * bMat + t.1 * (n * n * bMat) + (row * n + col) * bMat + bit, by
            have hbit : bit < bMat := Nat.mod_lt _ (Nat.succ_pos _)
            have hrow_n : row < n := lt_of_lt_of_le hrc.1 (by omega)
            have hcol_n : col < n := lt_of_lt_of_le hrc.2 (by omega)
            have hmat : n * n * bMat + (t.1 * (n * n * bMat) + ((row * n + col) * bMat + bit)) <
                n * n * bMat + n * (n * n * bMat) :=
              Nat.add_lt_add_left (mul_add_lt_mul_left t.2 (mul_add_lt_mul_left (mul_add_lt_mul_left hrow_n hcol_n) hbit)) _
            exact Nat.lt_of_lt_of_eq (by omega) hzeroMask_out.symm⟩
        else ⟨0, Nat.lt_of_lt_of_eq (Nat.add_pos_left Nat.zero_lt_one _) hzeroMask_out1.symm⟩
      else
        let rest := idx.1 - n * n * bMat; let u := rest / bMat; let bit := rest % bMat
        if hu : u < rLen then
          ⟨1 + ((k.1 + 1 + u) * n + k.1) * bMat + bit, by
            have hbit : bit < bMat := Nat.mod_lt _ (Nat.succ_pos _)
            have hrow : k.1 + 1 + u < n := by omega
            have hcell := Nat.lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left hrow k.2) hbit)
              (Nat.le_add_right (n * n * bMat) (n * (n * n * bMat)))
            exact Nat.lt_of_lt_of_eq (by omega) hzeroMask_out.symm⟩
        else ⟨0, Nat.lt_of_lt_of_eq (Nat.add_pos_left Nat.zero_lt_one _) hzeroMask_out1.symm⟩)
  have hmClean_A : ∀ row col : Fin n, bitsToInt (fun bit : Fin bMat => mulCleanIn ⟨(row.1 * n + col.1) * bMat + bit.1,
      lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left row.2 col.2) bit.2)
        (Nat.mul_le_mul_right bMat (Nat.le_add_right _ _))⟩) = Mclean row col := by
    intro row col
    have hlt_in : ∀ bit : Fin bMat, (row.1 * n + col.1) * bMat + bit.1 < n * n * bMat :=
      fun bit => mul_add_lt_mul_left (mul_add_lt_mul_left row.2 col.2) bit.2
    have hdivb : ∀ bit : Fin bMat, ((row.1 * n + col.1) * bMat + bit.1) / bMat = row.1 * n + col.1 := by
      intro bit; rw [mul_comm (row.1 * n + col.1) bMat, Nat.mul_add_div (by dsimp only [bMat, bkzBMat]; omega), Nat.div_eq_of_lt bit.2, add_zero]
    have hmodb : ∀ bit : Fin bMat, ((row.1 * n + col.1) * bMat + bit.1) % bMat = bit.1 := by
      intro bit; rw [mul_comm (row.1 * n + col.1) bMat, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.2]
    have hdivn : (row.1 * n + col.1) / n = row.1 := by
      rw [mul_comm row.1 n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt col.2, add_zero]
    have hmodn : (row.1 * n + col.1) % n = col.1 := by
      rw [mul_comm row.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt col.2]
    dsimp only [Mclean]
    by_cases hrc : row.1 < rLen ∧ col.1 < rLen
    · rw [dif_pos hrc]
      have hslice : (fun bit : Fin bMat => mulCleanIn ⟨(row.1 * n + col.1) * bMat + bit.1,
          lt_of_lt_of_le (hlt_in bit) (Nat.mul_le_mul_right bMat (Nat.le_add_right _ _))⟩) =
          fun bit : Fin bMat => apOut ⟨n * n * bMat + t.1 * (n * n * bMat) + (row.1 * n + col.1) * bMat + bit.1, by
            have h1 := mul_add_lt_mul_left t.2 (mul_add_lt_mul_left (mul_add_lt_mul_left row.2 col.2) bit.2)
            rw [haAndPows_out]; omega⟩ := by
        funext bit
        dsimp only [mulCleanIn]
        rw [dif_pos (hlt_in bit)]
        simp only [hdivb bit, hmodb bit, hdivn, hmodn, dif_pos hrc]
        refine (arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ ⟨1 + (n * n * bMat + t.1 * (n * n * bMat) + (row.1 * n + col.1) * bMat + bit.1), by
          rw [hzeroMask_out1, haAndPows_out]; have := mul_add_lt_mul_left t.2 (mul_add_lt_mul_left (mul_add_lt_mul_left row.2 col.2) bit.2); omega⟩ (by dsimp only; omega)).trans ?_
        exact hzmS ⟨n * n * bMat + t.1 * (n * n * bMat) + (row.1 * n + col.1) * bMat + bit.1, by
          rw [haAndPows_out]; have := mul_add_lt_mul_left t.2 (mul_add_lt_mul_left (mul_add_lt_mul_left row.2 col.2) bit.2); omega⟩
      rw [hslice]
      exact hAP.2 t row col
    · rw [dif_neg hrc]
      have hslice : (fun bit : Fin bMat => mulCleanIn ⟨(row.1 * n + col.1) * bMat + bit.1,
          lt_of_lt_of_le (hlt_in bit) (Nat.mul_le_mul_right bMat (Nat.le_add_right _ _))⟩) = fun _ => false := by
        funext bit
        dsimp only [mulCleanIn]
        rw [dif_pos (hlt_in bit)]
        simp only [hdivb bit, hmodb bit, hdivn, hmodn, dif_neg hrc]
        exact hzm0
      rw [hslice]
      exact (bitsToInt_eq_zero_iff (by omega) _).mpr fun _ => rfl
  have hmClean_B : ∀ (u : Fin n) (c0 : Fin 1), bitsToInt (fun bit : Fin bMat => mulCleanIn ⟨n * n * bMat + (u.1 * 1 + c0.1) * bMat + bit.1, by
      have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left u.2 c0.2) bit.2
      calc n * n * bMat + (u.1 * 1 + c0.1) * bMat + bit.1
          = n * n * bMat + ((u.1 * 1 + c0.1) * bMat + bit.1) := by ring
        _ < n * n * bMat + (n * 1) * bMat := Nat.add_lt_add_left h1 _
        _ = (n * n + n * 1) * bMat := by ring⟩) = colClean u c0 := by
    intro u c0
    have hc0 : c0.1 = 0 := by omega
    have hnot : ∀ bit : Fin bMat, ¬ n * n * bMat + (u.1 * 1 + c0.1) * bMat + bit.1 < n * n * bMat := fun bit => by omega
    have hsub : ∀ bit : Fin bMat, n * n * bMat + (u.1 * 1 + c0.1) * bMat + bit.1 - n * n * bMat = u.1 * bMat + bit.1 := by
      intro bit; rw [hc0, mul_one, add_zero]; omega
    have hdivb : ∀ bit : Fin bMat, (u.1 * bMat + bit.1) / bMat = u.1 := by
      intro bit; rw [mul_comm u.1 bMat, Nat.mul_add_div (by dsimp only [bMat, bkzBMat]; omega), Nat.div_eq_of_lt bit.2, add_zero]
    have hmodb : ∀ bit : Fin bMat, (u.1 * bMat + bit.1) % bMat = bit.1 := by
      intro bit; rw [mul_comm u.1 bMat, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.2]
    dsimp only [colClean]
    by_cases hu : u.1 < rLen
    · rw [dif_pos hu]
      have hslice : (fun bit : Fin bMat => mulCleanIn ⟨n * n * bMat + (u.1 * 1 + c0.1) * bMat + bit.1,
          by have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left u.2 c0.2) bit.2; simp only [add_mul, mul_one] at h1 ⊢; omega⟩) =
          fun bit : Fin bMat => apOut ⟨((k.1 + 1 + u.1) * n + k.1) * bMat + bit.1, by
            rw [haAndPows_out]
            exact lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left (by omega) k.2) bit.2) (Nat.le_add_right _ _)⟩ := by
        funext bit
        dsimp only [mulCleanIn]
        rw [dif_neg (hnot bit)]
        simp only [hsub bit, hdivb bit, hmodb bit, dif_pos hu]
        refine (arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ ⟨1 + (((k.1 + 1 + u.1) * n + k.1) * bMat + bit.1), by
          rw [hzeroMask_out1, haAndPows_out]
          have hlt : ((k.1 + 1 + u.1) * n + k.1) * bMat + bit.1 < n * n * bMat :=
            mul_add_lt_mul_left (mul_add_lt_mul_left (by omega) k.2) bit.2
          omega⟩ (by dsimp only; omega)).trans ?_
        exact hzmS ⟨((k.1 + 1 + u.1) * n + k.1) * bMat + bit.1, by
          rw [haAndPows_out]
          exact lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left (by omega) k.2) bit.2) (Nat.le_add_right _ _)⟩
      rw [hslice]
      exact hAP.1 ⟨k.1 + 1 + u.1, by omega⟩ k
    · rw [dif_neg hu]
      have hslice : (fun bit : Fin bMat => mulCleanIn ⟨n * n * bMat + (u.1 * 1 + c0.1) * bMat + bit.1,
          by have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left u.2 c0.2) bit.2; simp only [add_mul, mul_one] at h1 ⊢; omega⟩) = fun _ => false := by
        funext bit
        dsimp only [mulCleanIn]
        rw [dif_neg (hnot bit)]
        simp only [hsub bit, hdivb bit, hmodb bit, dif_neg hu]
        exact hzm0
      rw [hslice]
      exact (bitsToInt_eq_zero_iff (by omega) _).mpr fun _ => rfl
  have hmVec_zmod := intMatMulTrunc_eval_zmod n 1 n bMat bMat Mclean colClean mulCleanIn hbMat2 (by omega) hmClean_A hmClean_B
  have hmVec_exact : ∀ u : Fin n, bitsToInt (fun bit : Fin bMat =>
      mVec.eval (fun v => x ⟨v.1, Nat.lt_of_lt_of_eq v.2 hmVec_in⟩)
        ⟨u.1 * bMat + bit.1, by rw [hmVec_out]; exact mul_add_lt_mul_left u.2 bit.2⟩) =
      (Mclean * colClean) u ⟨0, Nat.zero_lt_one⟩ := by
    intro u
    have hev_cell : (fun bit : Fin bMat => mVec.eval (fun v => x ⟨v.1, Nat.lt_of_lt_of_eq v.2 hmVec_in⟩)
        ⟨u.1 * bMat + bit.1, by rw [hmVec_out]; exact mul_add_lt_mul_left u.2 bit.2⟩) =
        fun bit : Fin bMat => (intMatMulTrunc n 1 n bMat bMat).eval
          (fun v => mulCleanIn ⟨v.1, Nat.lt_of_lt_of_eq v.2 (intMatMulTrunc_numInputs n 1 n bMat bMat)⟩)
          ⟨(u.1 * 1 + (0 : Fin 1).1) * bMat + bit.1, by
            simp only [intMatMulTrunc_numOutputs]; exact mul_add_lt_mul_left (mul_add_lt_mul_left u.2 Nat.zero_lt_one) bit.2⟩ := by
      funext bit
      dsimp only [mVec]
      refine (composeCircuit_eval aAndPows matColClean _ _ _).trans ?_
      refine (composeCircuit_eval zeroMask (intMatMulTrunc n 1 n bMat bMat) _ _ _).trans ?_
      refine arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => ?_) _ _ (by simp)
      dsimp only [mulCleanIn]
      split_ifs <;>
      · refine arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => ?_) _ _ rfl
        dsimp only [apOut]
        exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
    rw [hev_cell]
    have hz_u := hmVec_zmod u ⟨0, Nat.zero_lt_one⟩
    have hbd_lhs := bitsToInt_bounds (by omega : 0 < bMat) (fun bit : Fin bMat =>
      (intMatMulTrunc n 1 n bMat bMat).eval
        (fun v => mulCleanIn ⟨v.1, Nat.lt_of_lt_of_eq v.2 (intMatMulTrunc_numInputs n 1 n bMat bMat)⟩)
        ⟨(u.1 * 1 + (0 : Fin 1).1) * bMat + bit.1, by
          simp only [intMatMulTrunc_numOutputs]; exact mul_add_lt_mul_left (mul_add_lt_mul_left u.2 Nat.zero_lt_one) bit.2⟩)
    have hA_abs : ∀ r0 c0, (A r0 c0).natAbs ≤ 2 ^ (b - 1) := fun r0 c0 => by
      rw [← hA r0 c0]; exact bkz_abs_le_two_pow (by omega) _
    have hsubM_abs : ∀ x0 y0, (subM x0 y0).natAbs ≤ 2 ^ (b - 1) := fun x0 y0 => hA_abs _ _
    have hpow_abs := matrix_pow_entry_natAbs_le subM (2 ^ (b - 1)) hsubM_abs t.1
    have hMk_eq := bkz_Mk_pow_subM_eq k A
    have hval_abs : ((Mclean * colClean) u ⟨0, Nat.zero_lt_one⟩).natAbs < 2 ^ (bMat - 1) := by
      rw [Matrix.mul_apply]
      by_cases hu : u.1 < rLen
      · have hprod_val : (∑ w : Fin n, Mclean u w * colClean w ⟨0, Nat.zero_lt_one⟩) =
            ∑ w : Fin rLen, (subM ^ t.1) ⟨u.1, hu⟩ w * A ⟨k.1 + 1 + w.1, by omega⟩ k := by
          have hsub : (∑ w : Fin n, Mclean u w * colClean w ⟨0, Nat.zero_lt_one⟩) =
              ∑ w ∈ Finset.univ.filter (fun w : Fin n => w.1 < rLen), Mclean u w * colClean w ⟨0, Nat.zero_lt_one⟩ := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hw_not => ?_
            have hnw : ¬ w.1 < rLen := by simpa using hw_not
            have h0 : Mclean u w = 0 := by dsimp only [Mclean]; rw [dif_neg (fun h => hnw h.2)]
            rw [h0, zero_mul]
          rw [hsub]
          refine Finset.sum_bij' (fun (w : Fin n) hw => ⟨w.1, (Finset.mem_filter.mp hw).2⟩)
            (fun (w : Fin rLen) _ => ⟨w.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
            (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩)
            (fun _ _ => Fin.ext rfl) (fun _ _ => Fin.ext rfl) fun w hw => ?_
          have hwr : w.1 < rLen := (Finset.mem_filter.mp hw).2
          dsimp only [Mclean, colClean]
          rw [dif_pos ⟨hu, hwr⟩, dif_pos hwr, hMk_eq t.1 u w hu hwr]
        rw [hprod_val]
        have hsum_abs : ∀ (s : Finset (Fin rLen)) (f : Fin rLen → ℤ),
            (∑ x ∈ s, f x).natAbs ≤ ∑ x ∈ s, (f x).natAbs := by
          intro s f; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
        have hterm_le : ∀ w : Fin rLen,
            ((subM ^ t.1) ⟨u.1, hu⟩ w * A ⟨k.1 + 1 + w.1, by omega⟩ k).natAbs ≤
              (if t.1 = 0 then 1 else n ^ (t.1 - 1) * (2 ^ (b - 1)) ^ t.1) * 2 ^ (b - 1) := by
          intro w
          rw [Int.natAbs_mul]
          refine Nat.mul_le_mul ?_ (hA_abs _ _)
          have hp := hpow_abs ⟨u.1, hu⟩ w
          split_ifs with ht0
          · rw [if_pos ht0] at hp; exact hp
          · rw [if_neg ht0] at hp; exact le_trans hp (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : rLen ≤ n) _))
        have hsum_le : (∑ w : Fin rLen, (subM ^ t.1) ⟨u.1, hu⟩ w * A ⟨k.1 + 1 + w.1, by omega⟩ k).natAbs ≤
            n * ((if t.1 = 0 then 1 else n ^ (t.1 - 1) * (2 ^ (b - 1)) ^ t.1) * 2 ^ (b - 1)) := by
          refine le_trans (hsum_abs _ _) (le_trans (Finset.sum_le_sum fun w _ => hterm_le w) ?_)
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (by omega)
        have hn_lt : n < 2 ^ (Nat.log 2 (n + 1) + 1) :=
          lt_trans (Nat.lt_succ_self n) (Nat.lt_pow_succ_log_self (by norm_num) (n + 1))
        have hexp_lt : n * (b + Nat.log 2 (n + 1)) < bMat - 1 := by
          dsimp only [bMat, bkzBMat]
          have : n * (b + Nat.log 2 (n + 1)) ≤ n * (b + Nat.log 2 (n + 1) + 3) :=
            Nat.mul_le_mul_left n (by omega)
          omega
        by_cases ht0 : t.1 = 0
        · rw [if_pos ht0] at hsum_le
          have hbound : n * (1 * 2 ^ (b - 1)) ≤ 2 ^ (n * (b + Nat.log 2 (n + 1))) := by
            calc n * (1 * 2 ^ (b - 1)) = n * 2 ^ (b - 1) := by ring
              _ ≤ 2 ^ (Nat.log 2 (n + 1) + 1) * 2 ^ (b - 1) := Nat.mul_le_mul_right _ (le_of_lt hn_lt)
              _ = 2 ^ (b + Nat.log 2 (n + 1)) := by rw [← pow_add]; congr 1; omega
              _ ≤ 2 ^ (n * (b + Nat.log 2 (n + 1))) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ hn_pos)
          exact lt_of_le_of_lt (le_trans hsum_le hbound) (Nat.pow_lt_pow_right (by norm_num) hexp_lt)
        · rw [if_neg ht0] at hsum_le
          have h1 : n * (n ^ (t.1 - 1) * (2 ^ (b - 1)) ^ t.1 * 2 ^ (b - 1)) =
              n ^ t.1 * (2 ^ (b - 1)) ^ (t.1 + 1) := by
            calc n * (n ^ (t.1 - 1) * (2 ^ (b - 1)) ^ t.1 * 2 ^ (b - 1))
                = (n * n ^ (t.1 - 1)) * ((2 ^ (b - 1)) ^ t.1 * 2 ^ (b - 1)) := by ring
              _ = n ^ t.1 * (2 ^ (b - 1)) ^ (t.1 + 1) := by
                rw [← pow_succ' n (t.1 - 1), ← pow_succ (2 ^ (b - 1)) t.1, Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)]
          have h2 : n ^ t.1 * (2 ^ (b - 1)) ^ (t.1 + 1) ≤ (2 ^ (Nat.log 2 (n + 1) + 1)) ^ n * (2 ^ (b - 1)) ^ n :=
            Nat.mul_le_mul
              (le_trans (Nat.pow_le_pow_right hn_pos (le_of_lt t.2)) (Nat.pow_le_pow_left (le_of_lt hn_lt) n))
              (Nat.pow_le_pow_right Nat.one_le_two_pow t.2)
          have h3 : (2 ^ (Nat.log 2 (n + 1) + 1)) ^ n * (2 ^ (b - 1)) ^ n = 2 ^ (n * (b + Nat.log 2 (n + 1))) := by
            rw [← pow_mul, ← pow_mul, ← pow_add, ← add_mul, mul_comm _ n]
            congr 2; omega
          exact lt_of_le_of_lt (le_trans hsum_le (h1 ▸ (h3 ▸ h2))) (Nat.pow_lt_pow_right (by norm_num) hexp_lt)
      · have hzero : (∑ w : Fin n, Mclean u w * colClean w ⟨0, Nat.zero_lt_one⟩) = 0 := by
          refine Finset.sum_eq_zero fun w _ => ?_
          have h0 : Mclean u w = 0 := by dsimp only [Mclean]; rw [dif_neg (fun h => hu h.1)]
          rw [h0, zero_mul]
        rw [hzero, Int.natAbs_zero]
        exact pow_pos (by norm_num) _
    have hbd_rhs : -(2 ^ (bMat - 1) : ℤ) ≤ (Mclean * colClean) u ⟨0, Nat.zero_lt_one⟩ ∧
        (Mclean * colClean) u ⟨0, Nat.zero_lt_one⟩ < (2 ^ (bMat - 1) : ℤ) := by
      have hv : (((Mclean * colClean) u ⟨0, Nat.zero_lt_one⟩).natAbs : ℤ) < (2 ^ (bMat - 1) : ℤ) := by exact_mod_cast hval_abs
      constructor
      · by_cases h0 : 0 ≤ (Mclean * colClean) u ⟨0, Nat.zero_lt_one⟩
        · linarith
        · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0)] at hv; linarith
      · by_cases h0 : 0 ≤ (Mclean * colClean) u ⟨0, Nat.zero_lt_one⟩
        · rw [Int.natAbs_of_nonneg h0] at hv; exact hv
        · linarith
    have heq_mod := (ZMod.intCast_eq_intCast_iff _ _ (2 ^ bMat)).mp hz_u
    exact int_eq_of_bounds_of_emod_eq (by positivity : (0 : ℤ) < 2 ^ (bMat - 1)) hbd_lhs.1 hbd_lhs.2
      hbd_rhs.1 hbd_rhs.2 (by rw [← pow_succ', show bMat - 1 + 1 = bMat by omega]; exact heq_mod)
  have hmVec_tail0 : (Mclean * colClean) ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    have hnot : ¬ n - 1 < rLen := by dsimp only [rLen]; omega
    have h0 : Mclean ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩ w = 0 := by
      dsimp only [Mclean]; rw [dif_neg (fun h => hnot h.1)]
    rw [h0, zero_mul]
  let rowVec : Matrix (Fin 1) (Fin n) ℤ := fun _ v =>
    if hv : v.1 < rLen then A k ⟨k.1 + 1 + v.1, by omega⟩ else 0
  let colVec : Matrix (Fin n) (Fin 1) ℤ := fun u c0 => (Mclean * colClean) u c0
  let rAndOut : Fin rAndVec.numOutputs → Bool := fun u =>
    rAndVec.eval (fun v => x ⟨v.1, Nat.lt_of_lt_of_eq v.2 ((shareParCircuit_numInputs _ _ _).trans haAndPows_in)⟩) u
  let dotIn : Fin ((1 * n + n * 1) * bMat) → Bool := fun idx =>
    rAndOut ⟨(if hidx : idx.1 < n * bMat then
      let v := idx.1 / bMat; let bit := idx.1 % bMat
      if hv : v < rLen then (k.1 * n + (k.1 + 1 + v)) * bMat + bit
      else aAndPows.numOutputs + (n - 1) * bMat + bit
    else aAndPows.numOutputs + (idx.1 - n * bMat)), by
      by_cases hidx : idx.1 < n * bMat
      · rw [dif_pos hidx]
        dsimp only
        have hbit : idx.1 % bMat < bMat := Nat.mod_lt _ (Nat.succ_pos _)
        split_ifs with hv
        · have hcell := lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left k.2 (by omega : k.1 + 1 + idx.1 / bMat < n)) hbit)
            (Nat.le_add_right (n * n * bMat) (n * (n * n * bMat)))
          exact Nat.lt_of_lt_of_eq (lt_of_lt_of_le hcell (Nat.le_add_right _ (n * bMat)))
            ((congrArg (· + n * bMat) haAndPows_out).symm.trans hrAndVec_out.symm)
        · have htail := mul_add_lt_mul_left (Nat.sub_lt hn_pos Nat.zero_lt_one) hbit
          exact Nat.lt_of_lt_of_eq (by rw [add_assoc]; exact Nat.add_lt_add_left htail aAndPows.numOutputs) hrAndVec_out.symm
      · rw [dif_neg hidx]
        have hidx_lt : idx.1 < n * bMat + n * bMat := by simpa [add_mul] using idx.2
        exact Nat.lt_of_lt_of_eq (Nat.add_lt_add_left (by omega : idx.1 - n * bMat < n * bMat) aAndPows.numOutputs) hrAndVec_out.symm⟩
  have hdotIn_row : ∀ (i0 : Fin 1) (v : Fin n), bitsToInt (fun bit : Fin bMat => dotIn ⟨(i0.1 * n + v.1) * bMat + bit.1,
      lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left i0.2 v.2) bit.2)
        (Nat.mul_le_mul_right bMat (Nat.le_add_right _ _))⟩) = rowVec i0 v := by
    intro i0 v
    have hi0 : i0.1 = 0 := by omega
    have hlt_in : ∀ bit : Fin bMat, (i0.1 * n + v.1) * bMat + bit.1 < n * bMat := fun bit => by
      rw [hi0, zero_mul, zero_add]; exact mul_add_lt_mul_left v.2 bit.2
    have hdivb : ∀ bit : Fin bMat, ((i0.1 * n + v.1) * bMat + bit.1) / bMat = v.1 := by
      intro bit; rw [hi0, zero_mul, zero_add]
      rw [mul_comm v.1 bMat, Nat.mul_add_div (by dsimp only [bMat, bkzBMat]; omega), Nat.div_eq_of_lt bit.2, add_zero]
    have hmodb : ∀ bit : Fin bMat, ((i0.1 * n + v.1) * bMat + bit.1) % bMat = bit.1 := by
      intro bit; rw [hi0, zero_mul, zero_add]
      rw [mul_comm v.1 bMat, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.2]
    dsimp only [rowVec]
    by_cases hv : v.1 < rLen
    · rw [dif_pos hv]
      have hslice : (fun bit : Fin bMat => dotIn ⟨(i0.1 * n + v.1) * bMat + bit.1,
          by calc (i0.1 * n + v.1) * bMat + bit.1 < n * bMat := hlt_in bit
            _ ≤ n * bMat + n * bMat := Nat.le_add_right _ _
            _ = (1 * n + n * 1) * bMat := by ring⟩) =
          fun bit : Fin bMat => aAndPows.eval xAP ⟨(k.1 * n + (k.1 + 1 + v.1)) * bMat + bit.1, by
            rw [haAndPows_out]
            exact lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left k.2 (by omega)) bit.2) (Nat.le_add_right _ _)⟩ := by
        funext bit
        dsimp only [dotIn, rAndOut, rAndVec]
        simp only [dif_pos (hlt_in bit), hdivb bit, hmodb bit, dif_pos hv]
        refine (shareParCircuit_eval aAndPows mVec _ _ _).trans ?_
        have hlt_ap : (k.1 * n + (k.1 + 1 + v.1)) * bMat + bit.1 < aAndPows.numOutputs := by
          rw [haAndPows_out]
          exact lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left k.2 (by omega)) bit.2) (Nat.le_add_right _ _)
        rw [dif_pos hlt_ap]
        exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
      rw [hslice]
      exact hAP.1 k ⟨k.1 + 1 + v.1, by omega⟩
    · rw [dif_neg hv]
      have hslice : (fun bit : Fin bMat => dotIn ⟨(i0.1 * n + v.1) * bMat + bit.1,
          by calc (i0.1 * n + v.1) * bMat + bit.1 < n * bMat := hlt_in bit
            _ ≤ n * bMat + n * bMat := Nat.le_add_right _ _
            _ = (1 * n + n * 1) * bMat := by ring⟩) =
          fun bit : Fin bMat => mVec.eval (fun w => x ⟨w.1, Nat.lt_of_lt_of_eq w.2 hmVec_in⟩)
            ⟨(n - 1) * bMat + bit.1, by rw [hmVec_out]; exact mul_add_lt_mul_left (Nat.sub_lt hn_pos Nat.zero_lt_one) bit.2⟩ := by
        funext bit
        dsimp only [dotIn, rAndOut, rAndVec]
        simp only [dif_pos (hlt_in bit), hdivb bit, hmodb bit, dif_neg hv]
        refine (shareParCircuit_eval aAndPows mVec _ _ _).trans ?_
        rw [dif_neg (by dsimp only; omega)]
        refine arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ (by dsimp only; omega)
      rw [hslice, hmVec_exact ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩, hmVec_tail0]
  have hdotIn_col : ∀ (u : Fin n) (c0 : Fin 1), bitsToInt (fun bit : Fin bMat => dotIn ⟨1 * n * bMat + (u.1 * 1 + c0.1) * bMat + bit.1, by
      have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left u.2 c0.2) bit.2
      calc 1 * n * bMat + (u.1 * 1 + c0.1) * bMat + bit.1
          = n * bMat + ((u.1 * 1 + c0.1) * bMat + bit.1) := by ring
        _ < n * bMat + (n * 1) * bMat := Nat.add_lt_add_left h1 _
        _ = (1 * n + n * 1) * bMat := by ring⟩) = colVec u c0 := by
    intro u c0
    have hc0 : c0.1 = 0 := by omega
    have hnot : ∀ bit : Fin bMat, ¬ 1 * n * bMat + (u.1 * 1 + c0.1) * bMat + bit.1 < n * bMat := fun bit => by
      simp only [one_mul]; omega
    have hslice : (fun bit : Fin bMat => dotIn ⟨1 * n * bMat + (u.1 * 1 + c0.1) * bMat + bit.1,
        by have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left u.2 c0.2) bit.2; simp only [add_mul, mul_one, one_mul] at h1 ⊢; omega⟩) =
        fun bit : Fin bMat => mVec.eval (fun w => x ⟨w.1, Nat.lt_of_lt_of_eq w.2 hmVec_in⟩)
          ⟨u.1 * bMat + bit.1, by rw [hmVec_out]; exact mul_add_lt_mul_left u.2 bit.2⟩ := by
      funext bit
      dsimp only [dotIn, rAndOut, rAndVec]
      simp only [dif_neg (hnot bit)]
      refine (shareParCircuit_eval aAndPows mVec _ _ _).trans ?_
      rw [dif_neg (by dsimp only; omega)]
      refine arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ (by simp only [one_mul, mul_one, hc0, add_zero]; omega)
    rw [hslice]
    exact hmVec_exact u
  have hdotPos_zmod := intMatMulTrunc_eval_zmod 1 1 n bMat bProd rowVec colVec dotIn hbMat2 hbProd1 hdotIn_row hdotIn_col ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
  have hprod_sum : (rowVec * colVec) ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ =
      ∑ u : Fin rLen, ∑ v : Fin rLen,
        A k ⟨k.1 + 1 + u.1, by omega⟩ * (subM ^ t.1) u v * A ⟨k.1 + 1 + v.1, by omega⟩ k := by
    rw [Matrix.mul_apply]
    have hsub : (∑ u : Fin n, rowVec ⟨0, Nat.zero_lt_one⟩ u * colVec u ⟨0, Nat.zero_lt_one⟩) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin n => u.1 < rLen), rowVec ⟨0, Nat.zero_lt_one⟩ u * colVec u ⟨0, Nat.zero_lt_one⟩ := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu_not => ?_
      have hnu : ¬ u.1 < rLen := by simpa using hu_not
      have h0 : rowVec ⟨0, Nat.zero_lt_one⟩ u = 0 := by dsimp only [rowVec]; rw [dif_neg hnu]
      rw [h0, zero_mul]
    rw [hsub]
    refine Finset.sum_bij' (fun (u : Fin n) hu => ⟨u.1, (Finset.mem_filter.mp hu).2⟩)
      (fun (u : Fin rLen) _ => ⟨u.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
      (fun _ _ => Fin.ext rfl) (fun _ _ => Fin.ext rfl) fun u hu => ?_
    have hur : u.1 < rLen := (Finset.mem_filter.mp hu).2
    dsimp only [rowVec, colVec]
    rw [dif_pos hur, Matrix.mul_apply]
    have hsub2 : (∑ w : Fin n, Mclean u w * colClean w ⟨0, Nat.zero_lt_one⟩) =
        ∑ w : Fin rLen, (subM ^ t.1) ⟨u.1, hur⟩ w * A ⟨k.1 + 1 + w.1, by omega⟩ k := by
      have hf : (∑ w : Fin n, Mclean u w * colClean w ⟨0, Nat.zero_lt_one⟩) =
          ∑ w ∈ Finset.univ.filter (fun w : Fin n => w.1 < rLen), Mclean u w * colClean w ⟨0, Nat.zero_lt_one⟩ := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hw_not => ?_
        have hnw : ¬ w.1 < rLen := by simpa using hw_not
        have h0 : Mclean u w = 0 := by dsimp only [Mclean]; rw [dif_neg (fun h => hnw h.2)]
        rw [h0, zero_mul]
      rw [hf]
      refine Finset.sum_bij' (fun (w : Fin n) hw => ⟨w.1, (Finset.mem_filter.mp hw).2⟩)
        (fun (w : Fin rLen) _ => ⟨w.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun w _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩)
        (fun _ _ => Fin.ext rfl) (fun _ _ => Fin.ext rfl) fun w hw => ?_
      have hwr : w.1 < rLen := (Finset.mem_filter.mp hw).2
      dsimp only [Mclean, colClean]
      rw [dif_pos ⟨hur, hwr⟩, dif_pos hwr, bkz_Mk_pow_subM_eq k A t.1 u w hur hwr]
    rw [hsub2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  let dotPos := composeCircuit rAndVec (intMatMulTrunc 1 1 n bMat bProd) fun idx =>
    have hidx_lt : idx.1 < (1 * n + n * 1) * bMat :=
      Nat.lt_of_lt_of_eq idx.2 (intMatMulTrunc_numInputs 1 1 n bMat bProd)
    if hidx : idx.1 < n * bMat then
      let v := idx.1 / bMat; let bit := idx.1 % bMat
      if hv : v < rLen then
        Sum.inr ⟨(k.1 * n + (k.1 + 1 + v)) * bMat + bit, by
          have hbit : bit < bMat := Nat.mod_lt _ (Nat.succ_pos _)
          have hcol : k.1 + 1 + v < n := by omega
          have hcell : (k.1 * n + (k.1 + 1 + v)) * bMat + bit < n * n * bMat + n * (n * n * bMat) :=
            Nat.lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left k.2 hcol) hbit) (Nat.le_add_right _ _)
          have h1 : (k.1 * n + (k.1 + 1 + v)) * bMat + bit < aAndPows.numOutputs :=
            Nat.lt_of_lt_of_eq hcell haAndPows_out.symm
          exact Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)) hrAndVec_out.symm⟩
      else
        Sum.inr ⟨aAndPows.numOutputs + (n - 1) * bMat + bit, by
          have hbit : bit < bMat := Nat.mod_lt _ (Nat.succ_pos _)
          have htail : (n - 1) * bMat + bit < n * bMat := mul_add_lt_mul_left (Nat.sub_lt hn_pos Nat.zero_lt_one) hbit
          exact Nat.lt_of_lt_of_eq (by omega) hrAndVec_out.symm⟩
    else Sum.inr ⟨aAndPows.numOutputs + (idx.1 - n * bMat), by
      have hidx_lt2 : idx.1 < n * bMat + n * bMat := by simpa [add_mul] using hidx_lt
      exact Nat.lt_of_lt_of_eq (Nat.add_lt_add_left (by omega) aAndPows.numOutputs) hrAndVec_out.symm⟩
  let dotPosVec : Fin bProd → Bool := fun bit =>
    dotPos.eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by
      dsimp only [dotPos]; rw [composeCircuit_numInputs, shareParCircuit_numInputs, haAndPows_in])⟩)
      ⟨bit.1, Nat.lt_of_lt_of_eq bit.2 ((composeCircuit_numOutputs _ _ _).trans (by
        rw [intMatMulTrunc_numOutputs]; simp)).symm⟩
  have hdotPos_eq : dotPosVec = fun bit : Fin bProd => (intMatMulTrunc 1 1 n bMat bProd).eval
      (fun u => dotIn ⟨u.1, Nat.lt_of_lt_of_eq u.2 (intMatMulTrunc_numInputs 1 1 n bMat bProd)⟩)
      ⟨((⟨0, Nat.zero_lt_one⟩ : Fin 1).1 * 1 + (⟨0, Nat.zero_lt_one⟩ : Fin 1).1) * bProd + bit.1, by
        simp only [intMatMulTrunc_numOutputs]; exact mul_add_lt_mul_left (mul_add_lt_mul_left Nat.zero_lt_one Nat.zero_lt_one) bit.2⟩ := by
    funext bit
    dsimp only [dotPosVec, dotPos]
    refine (composeCircuit_eval rAndVec (intMatMulTrunc 1 1 n bMat bProd) _ _ _).trans ?_
    refine arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => ?_) _ _ (by simp)
    dsimp only [dotIn, rAndOut]
    split_ifs <;> exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
  let negVec : Fin bProd → Bool := fun bit =>
    (berkowitzDotTCircuit n b hn k t).eval xIn
      ⟨bit.1, Nat.lt_of_lt_of_eq bit.2 (berkowitzDotTCircuit_numOutputs n b hn k t).symm⟩
  have hnegVec_eq : negVec = fun bit : Fin bProd => (negTwosCircuit bProd).eval
      (fun u => dotPosVec ⟨u.1, Nat.lt_of_lt_of_eq u.2 (negTwosCircuit_numInputs bProd)⟩)
      ⟨bit.1, Nat.lt_of_lt_of_eq bit.2 (negTwosCircuit_numOutputs bProd).symm⟩ := by
    funext bit
    dsimp only [negVec, berkowitzDotTCircuit]
    refine (composeCircuit_eval _ (negTwosCircuit bProd) _ _ _).trans ?_
    refine arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => ?_) _ _ rfl
    dsimp only [dotPosVec]
    exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
  have hmod_neg := bitsToInt_emod_eq_bitsToNat hbProd1 negVec
  have hz_neg : ((bitsToInt negVec : ℤ) : ZMod (2 ^ bProd)) = (bitsToNat negVec : ZMod (2 ^ bProd)) := by
    rw [← Int.cast_natCast (bitsToNat negVec)]
    exact (ZMod.intCast_eq_intCast_iff (bitsToInt negVec) (bitsToNat negVec : ℤ) (2 ^ bProd)).mpr
      (by push_cast [Int.ModEq]; rw [hmod_neg, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast bitsToNat_lt_two_pow negVec)])
  change ((bitsToInt negVec : ℤ) : ZMod (2 ^ bProd)) = _
  rw [hz_neg, hnegVec_eq, negTwosCircuit_eval_zmod bProd hbProd1 dotPosVec, hdotPos_eq, hdotPos_zmod, hprod_sum]

private lemma berkowitzDotTCircuit_size :
    ∃ p : Polynomial ℕ, ∀ n b (hn : n ≠ 0) (k t : Fin n),
      (berkowitzDotTCircuit n b hn k t).size ≤ p.eval (n + b) := by
  obtain ⟨pap, hpap⟩ := berkowitzAPowsCircuit_size
  obtain ⟨pmm, hpmm⟩ := intMatMulTrunc_size
  obtain ⟨pneg, hpneg⟩ := negTwosCircuit_size
  let S : Polynomial ℕ := Polynomial.X
  let BM : Polynomial ℕ := (S + Polynomial.C 4) ^ 2
  let BP : Polynomial ℕ := (S + Polynomial.C 4) ^ 4
  refine ⟨Polynomial.C 2 * pap + (S ^ 2 * BM + S ^ 3 * BM) +
      Polynomial.C 2 * pmm.comp (Polynomial.C 4 * S + Polynomial.C 2 * BM + BP) + pneg.comp BP + Polynomial.C 8,
    fun n b hn k t => ?_⟩
  have hbMat : bkzBMat n b ≤ BM.eval (n + b) := by
    simp only [BM, S, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact bkz_BMat_le_poly n b
  have hbProd : bkzBProd n b ≤ BP.eval (n + b) := by
    simp only [BP, S, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact bkz_BProd_le_poly n b
  have hS1 : n + 1 + n + bkzBMat n b + bkzBMat n b ≤ (Polynomial.C 4 * S + Polynomial.C 2 * BM + BP).eval (n + b) := by
    have hbm := bkz_BMat_le_poly n b
    have hbp1 : 1 ≤ (n + b + 4) ^ 4 := Nat.one_le_pow 4 _ (by omega)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, S, BM, BP]
    omega
  have hS2 : 1 + 1 + n + bkzBMat n b + bkzBProd n b ≤ (Polynomial.C 4 * S + Polynomial.C 2 * BM + BP).eval (n + b) := by
    have hbm := bkz_BMat_le_poly n b
    have hbp := bkz_BProd_le_poly n b
    have hbm16 : 16 ≤ (n + b + 4) ^ 2 := by nlinarith
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, S, BM, BP]
    omega
  have hpap_n := hpap n b hn k
  have hneg_n := le_trans (hpneg (bkzBProd n b)) (nat_poly_eval_mono pneg hbProd)
  have hmm1 := le_trans (hpmm n 1 n (bkzBMat n b) (bkzBMat n b)) (nat_poly_eval_mono pmm hS1)
  have hmm2 := le_trans (hpmm 1 1 n (bkzBMat n b) (bkzBProd n b)) (nat_poly_eval_mono pmm hS2)
  have hapOut : (berkowitzAPowsCircuit n b hn k).numOutputs ≤ n * n * bkzBMat n b + n * n * n * bkzBMat n b := by
    rw [berkowitzAPowsCircuit_numOutputs]; exact le_of_eq (by ring)
  have h2bm : n * n * bkzBMat n b + n * n * n * bkzBMat n b ≤ (S ^ 2 * BM + S ^ 3 * BM).eval (n + b) := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, S, BM]
    have hnn : n * n ≤ (n + b) ^ 2 := by nlinarith
    have hnnn : n * n * n ≤ (n + b) ^ 3 := by nlinarith
    exact Nat.add_le_add (Nat.mul_le_mul hnn (bkz_BMat_le_poly n b)) (Nat.mul_le_mul hnnn (bkz_BMat_le_poly n b))
  have hapOut_le := le_trans hapOut h2bm
  dsimp only [berkowitzDotTCircuit]
  rw [composeCircuit_size, composeCircuit_size, shareParCircuit_size, composeCircuit_size,
    composeCircuit_size, shareParCircuit_size, constCircuit_size, wirePermCircuit_size]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow, S, BM, BP] at *
  omega

private lemma berkowitzDotTCircuit_circuitDepth :
    ∃ c : ℕ, ∀ n b (hn : n ≠ 0) (k t : Fin n),
      (berkowitzDotTCircuit n b hn k t).circuitDepth ≤
        c * Nat.log 2 (n + 2) * Nat.log 2 (n * b + n + 2) := by
  obtain ⟨cap, hcap⟩ := berkowitzAPowsCircuit_circuitDepth
  obtain ⟨cmm, hcmm⟩ := intMatMulTrunc_circuitDepth
  obtain ⟨cneg, hcneg⟩ := negTwosCircuit_circuitDepth
  refine ⟨cap + 8 * cmm + 8 * cneg + 8, fun n b hn k t => ?_⟩
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
  have hlog1 : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by norm_num) (by omega)
  have hlog2 : 1 ≤ Nat.log 2 (n * b + n + 2) := Nat.log_pos (by norm_num) (by omega)
  have hlog_bm : Nat.log 2 (n + bkzBMat n b + 2) ≤ 4 * Nat.log 2 (n * b + n + 2) := bkz_log_BMat_le hn1 b
  have hlog_bp : Nat.log 2 (bkzBProd n b + 2) ≤ 8 * Nat.log 2 (n * b + n + 2) :=
    le_trans (Nat.log_mono_right (by omega)) (bkz_log_BProd_le hn1 b)
  let B1 := cap * Nat.log 2 (n + 2) * Nat.log 2 (n * b + n + 2) + 2 + cmm * (4 * Nat.log 2 (n * b + n + 2))
  have hmm2 : (intMatMulTrunc 1 1 n (bkzBMat n b) (bkzBProd n b)).circuitDepth ≤
      cmm * (4 * Nat.log 2 (n * b + n + 2)) :=
    le_trans (hcmm 1 1 n _ _) (Nat.mul_le_mul_left _ hlog_bm)
  have hwrap : ∀ x : ℕ, x ≤ B1 →
      x + 1 + (intMatMulTrunc 1 1 n (bkzBMat n b) (bkzBProd n b)).circuitDepth + 1 +
        (negTwosCircuit (bkzBProd n b)).circuitDepth ≤
      (cap + 8 * cmm + 8 * cneg + 8) * Nat.log 2 (n + 2) * Nat.log 2 (n * b + n + 2) := by
    intro x hx
    have hneg : (negTwosCircuit (bkzBProd n b)).circuitDepth ≤ 8 * cneg * Nat.log 2 (n * b + n + 2) :=
      le_trans (hcneg (bkzBProd n b)) (le_trans (Nat.mul_le_mul_left cneg hlog_bp) (le_of_eq (by ring)))
    have hmul1 : 4 * cmm * Nat.log 2 (n * b + n + 2) ≤ 4 * cmm * Nat.log 2 (n + 2) * Nat.log 2 (n * b + n + 2) := by
      nlinarith [hlog1, hlog2]
    have hmul2 : 8 * cneg * Nat.log 2 (n * b + n + 2) ≤ 8 * cneg * Nat.log 2 (n + 2) * Nat.log 2 (n * b + n + 2) := by
      nlinarith [hlog1, hlog2]
    have hconst : 4 ≤ 8 * Nat.log 2 (n + 2) * Nat.log 2 (n * b + n + 2) := by nlinarith [hlog1, hlog2]
    have hmm_prod : cmm * (4 * Nat.log 2 (n * b + n + 2)) ≤ 4 * cmm * Nat.log 2 (n + 2) * Nat.log 2 (n * b + n + 2) :=
      le_trans (le_of_eq (by ring)) hmul1
    dsimp only [B1] at hx
    calc x + 1 + (intMatMulTrunc 1 1 n (bkzBMat n b) (bkzBProd n b)).circuitDepth + 1 +
          (negTwosCircuit (bkzBProd n b)).circuitDepth
        ≤ (cap * Nat.log 2 (n + 2) * Nat.log 2 (n * b + n + 2) + 2 + 4 * cmm * Nat.log 2 (n + 2) * Nat.log 2 (n * b + n + 2)) +
          1 + 4 * cmm * Nat.log 2 (n + 2) * Nat.log 2 (n * b + n + 2) + 1 + 8 * cneg * Nat.log 2 (n + 2) * Nat.log 2 (n * b + n + 2) := by
          linarith [hx, hmm2, hneg, hmm_prod, hmul2]
      _ ≤ (cap + 8 * cmm + 8 * cneg + 8) * Nat.log 2 (n + 2) * Nat.log 2 (n * b + n + 2) := by
          linarith [hconst]
  dsimp only [berkowitzDotTCircuit]
  refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (composeCircuit_circuitDepth_le _ _ _) 1) _) ?_
  refine hwrap _ ?_
  refine le_trans (shareParCircuit_circuitDepth _ _ _) (max_le ?_ ?_)
  · exact le_trans (hcap n b hn k) (by dsimp only [B1]; omega)
  · refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    have hzm_d : (shareParCircuit
        (constCircuit (berkowitzAPowsCircuit n b hn k).numOutputs 1 (fun _ => false))
        (wirePermCircuit (berkowitzAPowsCircuit n b hn k).numOutputs (berkowitzAPowsCircuit n b hn k).numOutputs id)
        (by rw [constCircuit_numInputs, wirePermCircuit_numInputs])).circuitDepth ≤ 0 :=
      le_trans (shareParCircuit_circuitDepth _ _ _)
        (by rw [constCircuit_circuitDepth, wirePermCircuit_circuitDepth, max_self])
    have hmm1 := le_trans (hcmm n 1 n (bkzBMat n b) (bkzBMat n b)) (Nat.mul_le_mul_left _ hlog_bm)
    refine le_trans (Nat.add_le_add (Nat.add_le_add_right (hcap n b hn k) 1) (composeCircuit_circuitDepth_le _ _ _)) ?_
    dsimp only [B1]
    omega

def bkzDotTWrap (n b k t : ℕ) : BoolCircuit :=
  if hn : n = 0 then constCircuit (n * n * b) (bkzBProd n b) (fun _ => false)
  else
    let k' : Fin n := ⟨min k (n - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.zero_lt_one)⟩
    let t' : Fin n := ⟨min t (n - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.zero_lt_one)⟩
    berkowitzDotTCircuit n b hn k' t'

lemma bkzDotTWrap_eq {n b : ℕ} (hn : n ≠ 0) (k t : Fin n) :
    bkzDotTWrap n b k.1 t.1 = berkowitzDotTCircuit n b hn k t := by
  dsimp only [bkzDotTWrap]
  rw [dif_neg hn]
  have hk : min k.1 (n - 1) = k.1 := min_eq_left (by omega)
  have ht : min t.1 (n - 1) = t.1 := min_eq_left (by omega)
  congr 1 <;> exact Fin.ext (by assumption)

private lemma bkzDotTWrap_hasParamDirectGen :
    HasParamDirectCircuitGen 3 (fun n a => bkzDotTWrap n (a 0) (a 1) (a 2)) := by
  let cl := isLogspaceComputableFn_closure
  let nFn : ℕ → (Fin 3 → ℕ) → ℕ := fun n _ => n
  let bFn : ℕ → (Fin 3 → ℕ) → ℕ := fun _ a => a 0
  let kFn : ℕ → (Fin 3 → ℕ) → ℕ := fun _ a => a 1
  let tFn : ℕ → (Fin 3 → ℕ) → ℕ := fun _ a => a 2
  have hnFn : IsLogspaceComputableFn 3 nFn := cl.2.2.1 3
  have hbFn : IsLogspaceComputableFn 3 bFn := cl.2.1 3 0
  have hkFn : IsLogspaceComputableFn 3 kFn := cl.2.1 3 1
  have htFn : IsLogspaceComputableFn 3 tFn := cl.2.1 3 2
  let kCapped : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => kFn n a - (kFn n a - (nFn n a - 1))
  let tCapped : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => tFn n a - (tFn n a - (nFn n a - 1))
  have hkCapped : IsLogspaceComputableFn 3 kCapped :=
    cl.2.2.2.2.1 3 _ _ hkFn (cl.2.2.2.2.1 3 _ _ hkFn (cl.2.2.2.2.1 3 _ _ hnFn (cl.1 3 1)))
  have htCapped : IsLogspaceComputableFn 3 tCapped :=
    cl.2.2.2.2.1 3 _ _ htFn (cl.2.2.2.2.1 3 _ _ htFn (cl.2.2.2.2.1 3 _ _ hnFn (cl.1 3 1)))
  let bMatFn : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => bkzBMat n (a 0)
  let bProdFn : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => bkzBProd n (a 0)
  have hbMatFn : IsLogspaceComputableFn 3 bMatFn :=
    cl.2.2.2.1 3 _ _ (cl.2.2.2.2.2.1 3 _ _ hnFn
      (cl.2.2.2.1 3 _ _ (cl.2.2.2.1 3 _ _ hbFn
        (cl.2.2.2.2.2.2.2.2.1 3 _ (cl.2.2.2.1 3 _ _ hnFn (cl.1 3 1)))) (cl.1 3 3))) (cl.1 3 2)
  have hbProdFn : IsLogspaceComputableFn 3 bProdFn :=
    cl.2.2.2.1 3 _ _ (cl.2.2.2.1 3 _ _ (cl.2.2.2.2.2.1 3 _ _ (cl.2.2.2.1 3 _ _ hnFn (cl.1 3 1)) hbMatFn)
      (cl.2.2.2.2.2.1 3 _ _ hnFn (cl.2.2.2.1 3 _ _
        (cl.2.2.2.2.2.2.2.2.1 3 _ (cl.2.2.2.1 3 _ _ hnFn (cl.1 3 2))) (cl.1 3 2)))) (cl.1 3 4)
  let apC : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a => bkzAPowsWrap n (a 0) (a 1)
  have hapC : HasParamDirectCircuitGen 3 apC :=
    hasParamDirectCircuitGen_compVec (fun n v => bkzAPowsWrap n (v 0) (v 1))
      bkzAPowsWrap_hasParamDirectGen
      (fun j => match j with | ⟨0, _⟩ => bFn | ⟨1, _⟩ => kFn)
      (fun j => match j with | ⟨0, _⟩ => hbFn | ⟨1, _⟩ => hkFn)
  let apOutFn : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => n * n * bMatFn n a + n * (n * n * bMatFn n a)
  have hapOutFn : IsLogspaceComputableFn 3 apOutFn :=
    cl.2.2.2.1 3 _ _ (cl.2.2.2.2.2.1 3 _ _ (cl.2.2.2.2.2.1 3 _ _ hnFn hnFn) hbMatFn)
      (cl.2.2.2.2.2.1 3 _ _ hnFn (cl.2.2.2.2.2.1 3 _ _ (cl.2.2.2.2.2.1 3 _ _ hnFn hnFn) hbMatFn))
  let zeroMaskC : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    shareParCircuit (constCircuit (apOutFn n a) 1 (fun _ => false))
      (wirePermCircuit (apOutFn n a) (apOutFn n a) id)
      (by rw [constCircuit_numInputs, wirePermCircuit_numInputs])
  have hzeroMaskC : HasParamDirectCircuitGen 3 zeroMaskC := by
    refine shareParCircuit_preserve_paramDirectGen _ _ (fun n a => by
      rw [constCircuit_numInputs, wirePermCircuit_numInputs]) ?_ ?_
    · exact constCircuit_hasParamDirectGen apOutFn (fun _ _ => 1) _ hapOutFn (cl.1 3 1)
        (isLogspaceComputableFn_congr (fun _ _ => by simp) (cl.1 4 0))
    · refine wirePermCircuit_hasParamDirectGen apOutFn apOutFn (fun _ _ i => i) hapOutFn hapOutFn ?_
      refine isLogspaceComputableFn_congr (fun n q => ?_)
        (ifLtI_loc (cl.2.1 4 (Fin.last 3)) (isLogspaceComputableFn_weakenLast hapOutFn)
          (cl.2.1 4 (Fin.last 3)) (cl.1 4 0))
      dsimp only; split_ifs <;> rfl
  let mm1 : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a => intMatMulTrunc n 1 n (bMatFn n a) (bMatFn n a)
  have hmm1 : HasParamDirectCircuitGen 3 mm1 :=
    intMatMulTrunc_hasParamDirectGen_param nFn (fun _ _ => 1) nFn bMatFn bMatFn
      hnFn (cl.1 3 1) hnFn hbMatFn hbMatFn
  let mm1Wire : ∀ n (a : Fin 3 → ℕ), Fin (mm1 n a).numInputs → Fin (zeroMaskC n a).numOutputs := fun n a idx =>
    have hidx_lt : idx.1 < (n * n + n * 1) * bMatFn n a :=
      Nat.lt_of_lt_of_eq idx.2 (intMatMulTrunc_numInputs n 1 n (bMatFn n a) (bMatFn n a))
    have hn0 : n ≠ 0 := fun h0 =>
      absurd (Nat.lt_of_lt_of_eq hidx_lt (by rw [h0]; simp)) (Nat.not_lt_zero _)
    have hk_lt : kCapped n a < n := by dsimp only [kCapped, kFn, nFn]; omega
    have ht_lt : tCapped n a < n := by dsimp only [tCapped, tFn, nFn]; omega
    have hzm_out : (zeroMaskC n a).numOutputs = 1 + apOutFn n a :=
      (shareParCircuit_numOutputs _ _ _).trans (by rw [constCircuit_numOutputs, wirePermCircuit_numOutputs])
    if hidx : idx.1 < n * n * bMatFn n a then
      let cell := idx.1 / bMatFn n a; let bit := idx.1 % bMatFn n a
      let row := cell / n; let col := cell % n
      if hrc : row < n - kCapped n a - 1 ∧ col < n - kCapped n a - 1 then
        ⟨1 + n * n * bMatFn n a + tCapped n a * (n * n * bMatFn n a) + (row * n + col) * bMatFn n a + bit, by
          have hbit : bit < bMatFn n a := Nat.mod_lt _ (by dsimp only [bMatFn, bkzBMat]; omega)
          have hrow_n : row < n := lt_of_lt_of_le hrc.1 (by omega)
          have hcol_n : col < n := lt_of_lt_of_le hrc.2 (by omega)
          have hmat := Nat.add_lt_add_left (mul_add_lt_mul_left ht_lt (mul_add_lt_mul_left (mul_add_lt_mul_left hrow_n hcol_n) hbit)) (n * n * bMatFn n a)
          rw [hzm_out]; dsimp only [apOutFn]; omega⟩
      else ⟨0, Nat.lt_of_lt_of_eq (Nat.add_pos_left Nat.zero_lt_one _) hzm_out.symm⟩
    else
      let rest := idx.1 - n * n * bMatFn n a; let u := rest / bMatFn n a; let bit := rest % bMatFn n a
      if hu : u < n - kCapped n a - 1 then
        ⟨1 + ((kCapped n a + 1 + u) * n + kCapped n a) * bMatFn n a + bit, by
          dsimp only [kCapped, kFn, nFn] at hu
          have hbit : bit < bMatFn n a := Nat.mod_lt _ (by dsimp only [bMatFn, bkzBMat]; omega)
          have hrow : kCapped n a + 1 + u < n := by dsimp only [kCapped, kFn, nFn]; omega
          have hcell := Nat.lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left hrow hk_lt) hbit)
            (Nat.le_add_right (n * n * bMatFn n a) (n * (n * n * bMatFn n a)))
          rw [hzm_out]; dsimp only [apOutFn]; omega⟩
      else ⟨0, Nat.lt_of_lt_of_eq (Nat.add_pos_left Nat.zero_lt_one _) hzm_out.symm⟩
  let matColCleanC : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (zeroMaskC n a) (mm1 n a) (fun i => Sum.inr (mm1Wire n a i))
  have hmatColCleanC : HasParamDirectCircuitGen 3 matColCleanC := by
    refine composeCircuit_inr_wire_loc zeroMaskC mm1 mm1Wire hzeroMaskC hmm1 ?_
    let n4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n _ => n
    let k4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => kCapped n (fun i => q i.castSucc)
    let t4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => tCapped n (fun i => q i.castSucc)
    let bMat4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => bMatFn n (fun i => q i.castSucc)
    have hk4 : IsLogspaceComputableFn 4 k4 := isLogspaceComputableFn_weakenLast hkCapped
    have ht4 : IsLogspaceComputableFn 4 t4 := isLogspaceComputableFn_weakenLast htCapped
    have hbMat4 : IsLogspaceComputableFn 4 bMat4 := isLogspaceComputableFn_weakenLast hbMatFn
    let idx4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => q (Fin.last 3)
    have hn4 : IsLogspaceComputableFn 4 n4 := cl.2.2.1 4
    have hidx4 : IsLogspaceComputableFn 4 idx4 := cl.2.1 4 (Fin.last 3)
    let nn4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => n4 n q * n4 n q
    let nnb4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => nn4 n q * bMat4 n q
    let rLim4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => n4 n q - k4 n q - 1
    have hnn4 : IsLogspaceComputableFn 4 nn4 := cl.2.2.2.2.2.1 4 _ _ hn4 hn4
    have hnnb4 : IsLogspaceComputableFn 4 nnb4 := cl.2.2.2.2.2.1 4 _ _ hnn4 hbMat4
    have hrLim4 : IsLogspaceComputableFn 4 rLim4 := cl.2.2.2.2.1 4 _ _ (cl.2.2.2.2.1 4 _ _ hn4 hk4) (cl.1 4 1)
    let cell4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => if bMat4 n q = 0 then 0 else idx4 n q / bMat4 n q
    let bit4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => if bMat4 n q = 0 then 0 else idx4 n q % bMat4 n q
    let row4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => if n4 n q = 0 then 0 else cell4 n q / n4 n q
    let col4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => if n4 n q = 0 then 0 else cell4 n q % n4 n q
    let rest4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => idx4 n q - (n4 n q * n4 n q * bMat4 n q)
    let u4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => if bMat4 n q = 0 then 0 else rest4 n q / bMat4 n q
    let bitR4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => if bMat4 n q = 0 then 0 else rest4 n q % bMat4 n q
    have hcell4 : IsLogspaceComputableFn 4 cell4 := cl.2.2.2.2.2.2.1 4 _ _ hidx4 hbMat4
    have hbit4 : IsLogspaceComputableFn 4 bit4 := cl.2.2.2.2.2.2.2.1 4 _ _ hidx4 hbMat4
    have hrow4 : IsLogspaceComputableFn 4 row4 := cl.2.2.2.2.2.2.1 4 _ _ hcell4 hn4
    have hcol4 : IsLogspaceComputableFn 4 col4 := cl.2.2.2.2.2.2.2.1 4 _ _ hcell4 hn4
    have hrest4 : IsLogspaceComputableFn 4 rest4 := cl.2.2.2.2.1 4 _ _ hidx4 hnnb4
    have hu4 : IsLogspaceComputableFn 4 u4 := cl.2.2.2.2.2.2.1 4 _ _ hrest4 hbMat4
    have hbitR4 : IsLogspaceComputableFn 4 bitR4 := cl.2.2.2.2.2.2.2.1 4 _ _ hrest4 hbMat4
    have hbr1 : IsLogspaceComputableFn 4 fun n q =>
        1 + n4 n q * n4 n q * bMat4 n q + t4 n q * (n4 n q * n4 n q * bMat4 n q) +
          (row4 n q * n4 n q + col4 n q) * bMat4 n q + bit4 n q :=
      cl.2.2.2.1 4 _ _ (cl.2.2.2.1 4 _ _ (cl.2.2.2.1 4 _ _ (cl.2.2.2.1 4 _ _ (cl.1 4 1) hnnb4)
        (cl.2.2.2.2.2.1 4 _ _ ht4 hnnb4)) (cl.2.2.2.2.2.1 4 _ _ (cl.2.2.2.1 4 _ _ (cl.2.2.2.2.2.1 4 _ _ hrow4 hn4) hcol4) hbMat4)) hbit4
    have hbr2 : IsLogspaceComputableFn 4 fun n q =>
        1 + ((k4 n q + 1 + u4 n q) * n4 n q + k4 n q) * bMat4 n q + bitR4 n q :=
      cl.2.2.2.1 4 _ _ (cl.2.2.2.1 4 _ _ (cl.1 4 1)
        (cl.2.2.2.2.2.1 4 _ _ (cl.2.2.2.1 4 _ _ (cl.2.2.2.2.2.1 4 _ _
          (cl.2.2.2.1 4 _ _ (cl.2.2.2.1 4 _ _ hk4 (cl.1 4 1)) hu4) hn4) hk4) hbMat4)) hbitR4
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (ifLtI_loc hidx4 (isLogspaceComputableFn_weakenLast hmm1.numInputs_comp)
        (ifLtI_loc hidx4 hnnb4 (ifLtI_loc hrow4 hrLim4 (ifLtI_loc hcol4 hrLim4 hbr1 (cl.1 4 0)) (cl.1 4 0))
          (ifLtI_loc hu4 hrLim4 hbr2 (cl.1 4 0)))
        (cl.1 4 0))
    dsimp only [mm1Wire, mm1, n4, k4, t4, bMat4, idx4, nn4, nnb4, rLim4, cell4, bit4, row4, col4, rest4, u4, bitR4, bMatFn, kCapped, kFn, nFn, tCapped, tFn]
    by_cases hlt : q (Fin.last 3) < (intMatMulTrunc n 1 n (bkzBMat n ((fun i : Fin 3 => q i.castSucc) 0))
        (bkzBMat n ((fun i : Fin 3 => q i.castSucc) 0))).numInputs
    · rw [dif_pos hlt, if_pos hlt]
      have hidx_lt : q (Fin.last 3) < (n * n + n * 1) * bkzBMat n ((fun i : Fin 3 => q i.castSucc) 0) :=
        Nat.lt_of_lt_of_eq hlt (intMatMulTrunc_numInputs _ _ _ _ _)
      have hn0 : n ≠ 0 := by intro h0; rw [h0] at hidx_lt; simp at hidx_lt
      have hbMat0 : bkzBMat n ((fun i : Fin 3 => q i.castSucc) 0) ≠ 0 := by dsimp only [bkzBMat]; omega
      simp only [hbMat0, ↓reduceIte, hn0]
      by_cases hfirst : q (Fin.last 3) < n * n * bkzBMat n ((fun i : Fin 3 => q i.castSucc) 0)
      · rw [dif_pos hfirst, if_pos hfirst]
        by_cases hrc1 : q (Fin.last 3) / bkzBMat n (q (Fin.castSucc 0)) / n <
            n - (q (Fin.castSucc 1) - (q (Fin.castSucc 1) - (n - 1))) - 1
        · by_cases hrc2 : q (Fin.last 3) / bkzBMat n (q (Fin.castSucc 0)) % n <
              n - (q (Fin.castSucc 1) - (q (Fin.castSucc 1) - (n - 1))) - 1
          · rw [dif_pos ⟨hrc1, hrc2⟩]; dsimp only; rw [if_pos hrc1, if_pos hrc2]
          · rw [dif_neg (fun h => hrc2 h.2)]; dsimp only; rw [if_pos hrc1, if_neg hrc2]
        · rw [dif_neg (fun h => hrc1 h.1)]; dsimp only; rw [if_neg hrc1]
      · rw [dif_neg hfirst, if_neg hfirst]
        split_ifs <;> rfl
    · rw [dif_neg hlt, if_neg hlt]
  let mVecC : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (apC n a) (matColCleanC n a) (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < apOutFn n a := Nat.lt_of_lt_of_eq i.2 (by
        dsimp only [matColCleanC, zeroMaskC]; rw [composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs])
      dsimp only [apC, bkzAPowsWrap]; by_cases hn0 : n = 0
      · rw [dif_pos hn0, constCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq hi (by subst hn0; simp [apOutFn])
      · rw [dif_neg hn0, berkowitzAPowsCircuit_numOutputs]; exact hi⟩)
  have hmVecC : HasParamDirectCircuitGen 3 mVecC :=
    composeCircuit_inr_id_loc apC matColCleanC hapC hmatColCleanC (fun n a i => by
      have hi : i.1 < apOutFn n a := Nat.lt_of_lt_of_eq i.2 (by
        dsimp only [matColCleanC, zeroMaskC]; rw [composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs])
      dsimp only [apC, bkzAPowsWrap]; by_cases hn0 : n = 0
      · rw [dif_pos hn0, constCircuit_numOutputs]; exact Nat.lt_of_lt_of_eq hi (by subst hn0; simp [apOutFn])
      · rw [dif_neg hn0, berkowitzAPowsCircuit_numOutputs]; exact hi)
  let rAndVecC : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    shareParCircuit (apC n a) (mVecC n a) (by
      dsimp only [mVecC]; rw [composeCircuit_numInputs])
  have hrAndVecC : HasParamDirectCircuitGen 3 rAndVecC :=
    shareParCircuit_preserve_paramDirectGen apC mVecC (fun n a => by
      dsimp only [mVecC]; rw [composeCircuit_numInputs]) hapC hmVecC
  let mm2 : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a => intMatMulTrunc 1 1 n (bMatFn n a) (bProdFn n a)
  have hmm2 : HasParamDirectCircuitGen 3 mm2 :=
    intMatMulTrunc_hasParamDirectGen_param (fun _ _ => 1) (fun _ _ => 1) nFn bMatFn bProdFn
      (cl.1 3 1) (cl.1 3 1) hnFn hbMatFn hbProdFn
  let mm2Wire : ∀ n (a : Fin 3 → ℕ), Fin (mm2 n a).numInputs → Fin (rAndVecC n a).numOutputs := fun n a idx =>
    have hidx_lt : idx.1 < (1 * n + n * 1) * bMatFn n a :=
      Nat.lt_of_lt_of_eq idx.2 (intMatMulTrunc_numInputs 1 1 n (bMatFn n a) (bProdFn n a))
    have hn0 : n ≠ 0 := fun h0 =>
      absurd (Nat.lt_of_lt_of_eq hidx_lt (by rw [h0]; simp)) (Nat.not_lt_zero _)
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have hk_lt : kCapped n a < n := by dsimp only [kCapped, kFn, nFn]; omega
    have hr_out : (rAndVecC n a).numOutputs = apOutFn n a + n * bMatFn n a := by
      have hap_out : (apC n a).numOutputs = apOutFn n a := by
        dsimp only [apC, bkzAPowsWrap, apOutFn]; rw [dif_neg hn0, berkowitzAPowsCircuit_numOutputs]
      have hm_out : (mVecC n a).numOutputs = n * bMatFn n a := by
        dsimp only [mVecC, matColCleanC, mm1]
        rw [composeCircuit_numOutputs, composeCircuit_numOutputs, intMatMulTrunc_numOutputs, mul_one]
      dsimp only [rAndVecC]
      exact (shareParCircuit_numOutputs _ _ _).trans (congrArg₂ (· + ·) hap_out hm_out)
    if hidx : idx.1 < n * bMatFn n a then
      let v := idx.1 / bMatFn n a; let bit := idx.1 % bMatFn n a
      if hv : v < n - kCapped n a - 1 then
        ⟨(kCapped n a * n + (kCapped n a + 1 + v)) * bMatFn n a + bit, by
          dsimp only [kCapped, kFn, nFn] at hv
          have hbit : bit < bMatFn n a := Nat.mod_lt _ (by dsimp only [bMatFn, bkzBMat]; omega)
          have hcol : kCapped n a + 1 + v < n := by dsimp only [kCapped, kFn, nFn]; omega
          have h1 := lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left hk_lt hcol) hbit)
            (Nat.le_add_right (n * n * bMatFn n a) (n * (n * n * bMatFn n a)))
          rw [hr_out]; dsimp only [apOutFn]; omega⟩
      else
        ⟨apOutFn n a + (n - 1) * bMatFn n a + bit, by
          have hbit : bit < bMatFn n a := Nat.mod_lt _ (by dsimp only [bMatFn, bkzBMat]; omega)
          have htail : (n - 1) * bMatFn n a + bit < n * bMatFn n a :=
            mul_add_lt_mul_left (Nat.sub_lt hn_pos Nat.zero_lt_one) hbit
          rw [hr_out]; omega⟩
    else ⟨apOutFn n a + (idx.1 - n * bMatFn n a), by
      have hidx_lt2 : idx.1 < n * bMatFn n a + n * bMatFn n a := by simpa [add_mul] using hidx_lt
      rw [hr_out]; omega⟩
  let dotPosC : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (rAndVecC n a) (mm2 n a) (fun i => Sum.inr (mm2Wire n a i))
  have hdotPosC : HasParamDirectCircuitGen 3 dotPosC := by
    refine composeCircuit_inr_wire_loc rAndVecC mm2 mm2Wire hrAndVecC hmm2 ?_
    let n4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n _ => n
    let k4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => kCapped n (fun i => q i.castSucc)
    let bMat4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => bMatFn n (fun i => q i.castSucc)
    let apOut4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => apOutFn n (fun i => q i.castSucc)
    have hk4 : IsLogspaceComputableFn 4 k4 := isLogspaceComputableFn_weakenLast hkCapped
    have hbMat4 : IsLogspaceComputableFn 4 bMat4 := isLogspaceComputableFn_weakenLast hbMatFn
    have hapOut4 : IsLogspaceComputableFn 4 apOut4 := isLogspaceComputableFn_weakenLast hapOutFn
    let idx4 : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q => q (Fin.last 3)
    have hn4 : IsLogspaceComputableFn 4 n4 := cl.2.2.1 4
    have hidx4 : IsLogspaceComputableFn 4 idx4 := cl.2.1 4 (Fin.last 3)
    let nb4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => n4 n q * bMat4 n q
    let rLim4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => n4 n q - k4 n q - 1
    have hnb4 : IsLogspaceComputableFn 4 nb4 := cl.2.2.2.2.2.1 4 _ _ hn4 hbMat4
    have hrLim4 : IsLogspaceComputableFn 4 rLim4 := cl.2.2.2.2.1 4 _ _ (cl.2.2.2.2.1 4 _ _ hn4 hk4) (cl.1 4 1)
    let v4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => if bMat4 n q = 0 then 0 else idx4 n q / bMat4 n q
    let bit4 : ℕ → (Fin 4 → ℕ) → ℕ := fun n q => if bMat4 n q = 0 then 0 else idx4 n q % bMat4 n q
    have hv4 : IsLogspaceComputableFn 4 v4 := cl.2.2.2.2.2.2.1 4 _ _ hidx4 hbMat4
    have hbit4 : IsLogspaceComputableFn 4 bit4 := cl.2.2.2.2.2.2.2.1 4 _ _ hidx4 hbMat4
    have hbr1 : IsLogspaceComputableFn 4 fun n q =>
        (k4 n q * n4 n q + (k4 n q + 1 + v4 n q)) * bMat4 n q + bit4 n q :=
      cl.2.2.2.1 4 _ _ (cl.2.2.2.2.2.1 4 _ _
        (cl.2.2.2.1 4 _ _ (cl.2.2.2.2.2.1 4 _ _ hk4 hn4)
          (cl.2.2.2.1 4 _ _ (cl.2.2.2.1 4 _ _ hk4 (cl.1 4 1)) hv4)) hbMat4) hbit4
    have hbr2 : IsLogspaceComputableFn 4 fun n q =>
        apOut4 n q + (n4 n q - 1) * bMat4 n q + bit4 n q :=
      cl.2.2.2.1 4 _ _ (cl.2.2.2.1 4 _ _ hapOut4
        (cl.2.2.2.2.2.1 4 _ _ (cl.2.2.2.2.1 4 _ _ hn4 (cl.1 4 1)) hbMat4)) hbit4
    have hbr3 : IsLogspaceComputableFn 4 fun n q =>
        apOut4 n q + (idx4 n q - n4 n q * bMat4 n q) :=
      cl.2.2.2.1 4 _ _ hapOut4 (cl.2.2.2.2.1 4 _ _ hidx4 hnb4)
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (ifLtI_loc hidx4 (isLogspaceComputableFn_weakenLast hmm2.numInputs_comp)
        (ifLtI_loc hidx4 hnb4 (ifLtI_loc hv4 hrLim4 hbr1 hbr2) hbr3) (cl.1 4 0))
    dsimp only [mm2, n4, k4, bMat4, apOut4, idx4, nb4, rLim4, v4, bit4]
    by_cases hlt : q (Fin.last 3) < (intMatMulTrunc 1 1 n (bkzBMat n ((fun i : Fin 3 => q i.castSucc) 0))
        (bkzBProd n ((fun i : Fin 3 => q i.castSucc) 0))).numInputs
    · rw [dif_pos hlt, if_pos hlt]
      have hmm2_val : (mm2Wire n (fun i => q i.castSucc) ⟨q (Fin.last 3), hlt⟩).1 =
          if q (Fin.last 3) < n * bMatFn n (fun i => q i.castSucc) then
            if q (Fin.last 3) / bMatFn n (fun i => q i.castSucc) < n - kCapped n (fun i => q i.castSucc) - 1 then
              (kCapped n (fun i => q i.castSucc) * n +
                (kCapped n (fun i => q i.castSucc) + 1 + q (Fin.last 3) / bMatFn n (fun i => q i.castSucc))) *
                bMatFn n (fun i => q i.castSucc) + q (Fin.last 3) % bMatFn n (fun i => q i.castSucc)
            else
              apOutFn n (fun i => q i.castSucc) + (n - 1) * bMatFn n (fun i => q i.castSucc) +
                q (Fin.last 3) % bMatFn n (fun i => q i.castSucc)
          else apOutFn n (fun i => q i.castSucc) + (q (Fin.last 3) - n * bMatFn n (fun i => q i.castSucc)) := by
        dsimp only [mm2Wire]; split_ifs <;> rfl
      rw [hmm2_val]
      dsimp only [bMatFn]
      have hbMat0 : bkzBMat n ((fun i : Fin 3 => q i.castSucc) 0) ≠ 0 := by dsimp only [bkzBMat]; omega
      simp only [hbMat0, ↓reduceIte]
    · rw [dif_neg hlt, if_neg hlt]
  let negC : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (dotPosC n a) (negTwosCircuit (bProdFn n a))
      (fun i => Sum.inr ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 (negTwosCircuit_numInputs _))
        (by dsimp only [dotPosC, mm2]; rw [composeCircuit_numOutputs, intMatMulTrunc_numOutputs]; simp)⟩)
  have hnegC : HasParamDirectCircuitGen 3 negC :=
    composeCircuit_inr_id_loc dotPosC (fun n a => negTwosCircuit (bProdFn n a)) hdotPosC
      (negTwosCircuit_hasParamDirectGen_param bProdFn hbProdFn)
      (fun n a i => by
        dsimp only [dotPosC, mm2]; rw [composeCircuit_numOutputs, intMatMulTrunc_numOutputs]
        simpa [negTwosCircuit_numInputs] using i.2)
  let dummyC : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun n a =>
    constCircuit (n * n * a 0) (bkzBProd n (a 0)) (fun _ => false)
  have hdummyC : HasParamDirectCircuitGen 3 dummyC :=
    constCircuit_hasParamDirectGen (fun n a => n * n * a 0) bProdFn _
      (cl.2.2.2.2.2.1 3 _ _ (cl.2.2.2.2.2.1 3 _ _ hnFn hnFn) hbFn) hbProdFn
      (isLogspaceComputableFn_congr (fun _ _ => by simp) (cl.1 4 0))
  have hite := hasParamDirectCircuitGen_ite nFn dummyC negC hnFn hdummyC hnegC
  refine hasParamDirectCircuitGen_congr_loc (fun n a => ?_) hite
  dsimp only [bkzDotTWrap]
  by_cases hn0 : n = 0
  · rw [if_pos hn0, dif_pos hn0]
  · rw [if_neg hn0, dif_neg hn0]
    have hk' : kCapped n a = min (a 1) (n - 1) := by dsimp only [kCapped, kFn, nFn]; omega
    have ht' : tCapped n a = min (a 2) (n - 1) := by dsimp only [tCapped, tFn, nFn]; omega
    have hap_eq : apC n a = berkowitzAPowsCircuit n (a 0) hn0
        ⟨min (a 1) (n - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.zero_lt_one)⟩ := by
      dsimp only [apC, bkzAPowsWrap]; rw [dif_neg hn0]
    have hapOut_eq : apOutFn n a = (berkowitzAPowsCircuit n (a 0) hn0
        ⟨min (a 1) (n - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.zero_lt_one)⟩).numOutputs :=
      (berkowitzAPowsCircuit_numOutputs n (a 0) hn0 _).symm
    have hzm_eq : zeroMaskC n a = shareParCircuit
        (constCircuit (berkowitzAPowsCircuit n (a 0) hn0
          ⟨min (a 1) (n - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.zero_lt_one)⟩).numOutputs 1 (fun _ => false))
        (wirePermCircuit (berkowitzAPowsCircuit n (a 0) hn0
          ⟨min (a 1) (n - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.zero_lt_one)⟩).numOutputs
          (berkowitzAPowsCircuit n (a 0) hn0
            ⟨min (a 1) (n - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.zero_lt_one)⟩).numOutputs id)
        (by rw [constCircuit_numInputs, wirePermCircuit_numInputs]) := by
      dsimp only [zeroMaskC]
      exact shareParArithmeticCircuit_congr_eq (by rw [hapOut_eq]) (by rw [hapOut_eq])
    dsimp only [berkowitzDotTCircuit, negC, dotPosC, rAndVecC, mVecC, matColCleanC, mm2, mm1]
    refine composeArithmeticCircuit_congr_eq (composeArithmeticCircuit_congr_eq (shareParArithmeticCircuit_congr_eq hap_eq ?_) rfl ?_) rfl (fun _ => rfl)
    · refine composeArithmeticCircuit_congr_eq hap_eq (composeArithmeticCircuit_congr_eq hzm_eq rfl ?_) (fun _ => rfl)
      intro idx
      dsimp only [mm1Wire, bMatFn]
      simp only [hk', ht']
      split_ifs <;> rfl
    · intro idx
      dsimp only [mm2Wire, bMatFn]
      simp only [hk']
      by_cases hidx : idx.1 < n * bkzBMat n (a 0)
      · by_cases hv : idx.1 / bkzBMat n (a 0) < n - min (a 1) (n - 1) - 1
        · conv_rhs => rw [dif_pos hidx, dif_pos hv]
          refine congrArg Sum.inr (Fin.ext ?_)
          simp only [apply_dite Fin.val]
          rw [dif_pos hidx, dif_pos hv]; try rfl
        · conv_rhs => rw [dif_pos hidx, dif_neg hv]
          refine congrArg Sum.inr (Fin.ext ?_)
          simp only [apply_dite Fin.val]
          rw [dif_pos hidx, dif_neg hv, hapOut_eq]; try rfl
      · conv_rhs => rw [dif_neg hidx]
        refine congrArg Sum.inr (Fin.ext ?_)
        simp only [apply_dite Fin.val]
        rw [dif_neg hidx, hapOut_eq]; try rfl

private lemma berkowitzStepMatCircuit_eval_zmod (n b : ℕ) (hn : n ≠ 0) (k : Fin n)
    (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin (n * n * b) → Bool) (hb : 2 ≤ b)
    (hA : ∀ i j, bitsToInt (fun bit : Fin b => x ⟨(i.1 * n + j.1) * b + bit.1,
      mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩) = A i j) :
    let bProd := bkzBProd n b
    let xIn : Fin (berkowitzStepMatCircuit n b hn k).numInputs → Bool :=
      fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (berkowitzStepMatCircuit_numInputs n b hn k)⟩
    ∀ i j : Fin (n + 1), ((bitsToInt (fun bit : Fin bProd =>
      (berkowitzStepMatCircuit n b hn k).eval xIn
        ⟨(i.1 * (n + 1) + j.1) * bProd + bit.1, by
          rw [berkowitzStepMatCircuit_numOutputs]
          exact mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩) : ℤ) : ZMod (2 ^ bProd)) =
      ((berkowitzStepPadded A k i j : ℤ) : ZMod (2 ^ bProd)) := by
  intro bProd xIn i j
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let bMat := bkzBMat n b
  have hbMat1 : 1 ≤ bMat := by dsimp only [bMat, bkzBMat]; omega
  have hbProd1 : 1 ≤ bProd := by dsimp only [bProd, bkzBProd]; omega
  have hbbMat : b < bMat := by
    dsimp only [bMat, bkzBMat]
    have : b ≤ n * (b + Nat.log 2 (n + 1) + 3) :=
      le_trans (by omega : b ≤ 1 * (b + Nat.log 2 (n + 1) + 3)) (Nat.mul_le_mul_right _ hn_pos)
    omega
  have hbMat_le_bProd : bMat ≤ bProd := by
    dsimp only [bMat, bProd, bkzBProd]
    have : bkzBMat n b ≤ (n + 1) * bkzBMat n b :=
      le_trans (by omega : bkzBMat n b ≤ 1 * bkzBMat n b) (Nat.mul_le_mul_right _ (by omega))
    omega
  let aAndPows := berkowitzAPowsCircuit n b hn k
  have haAndPows_in : aAndPows.numInputs = n * n * b := berkowitzAPowsCircuit_numInputs n b hn k
  have haAndPows_out : aAndPows.numOutputs = n * n * bMat + n * (n * n * bMat) :=
    berkowitzAPowsCircuit_numOutputs n b hn k
  let xAP : Fin aAndPows.numInputs → Bool := fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 haAndPows_in⟩
  have hAP := berkowitzAPowsCircuit_eval n b hn k A x hb hA
  let negDiag := composeCircuit aAndPows (negTwosCircuit bMat) fun bit =>
    Sum.inr ⟨(k.1 * n + k.1) * bMat + bit.1, by
      have hbit : bit.1 < bMat := Nat.lt_of_lt_of_eq bit.2 (negTwosCircuit_numInputs bMat)
      have h1 : (k.1 * n + k.1) * bMat + bit.1 < n * n * bMat + n * (n * n * bMat) :=
        Nat.lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left k.2 k.2) hbit) (Nat.le_add_right _ _)
      exact Nat.lt_of_lt_of_eq h1 haAndPows_out.symm⟩
  have hnegDiag_in : negDiag.numInputs = n * n * b :=
    (composeCircuit_numInputs _ _ _).trans haAndPows_in
  have hnegDiag_out : negDiag.numOutputs = bMat :=
    (composeCircuit_numOutputs _ _ _).trans (negTwosCircuit_numOutputs bMat)
  let negDiagVec : Fin bMat → Bool := fun bit =>
    negDiag.eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 hnegDiag_in⟩)
      ⟨bit.1, Nat.lt_of_lt_of_eq bit.2 hnegDiag_out.symm⟩
  have hnegDiag_int : bitsToInt negDiagVec = -(A k k) := by
    let kkVec : Fin bMat → Bool := fun bit =>
      aAndPows.eval xAP ⟨(k.1 * n + k.1) * bMat + bit.1, by
        rw [haAndPows_out]; exact lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left k.2 k.2) bit.2) (Nat.le_add_right _ _)⟩
    have hslice : negDiagVec = fun bit => (negTwosCircuit bMat).eval
        (fun u => kkVec ⟨u.1, Nat.lt_of_lt_of_eq u.2 (negTwosCircuit_numInputs bMat)⟩)
        ⟨bit.1, Nat.lt_of_lt_of_eq bit.2 (negTwosCircuit_numOutputs bMat).symm⟩ := by
      funext bit
      dsimp only [negDiagVec, negDiag]
      refine (composeCircuit_eval aAndPows (negTwosCircuit bMat) _ _ _).trans ?_
      refine arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => ?_) _ _ rfl
      dsimp only [kkVec]; exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
    have hmod_neg := bitsToInt_emod_eq_bitsToNat hbMat1 negDiagVec
    have hz_neg : ((bitsToInt negDiagVec : ℤ) : ZMod (2 ^ bMat)) = (bitsToNat negDiagVec : ZMod (2 ^ bMat)) := by
      rw [← Int.cast_natCast (bitsToNat negDiagVec)]
      exact (ZMod.intCast_eq_intCast_iff (bitsToInt negDiagVec) (bitsToNat negDiagVec : ℤ) (2 ^ bMat)).mpr
        (by push_cast [Int.ModEq]; rw [hmod_neg, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast bitsToNat_lt_two_pow negDiagVec)])
    have hz_kk : ((bitsToInt negDiagVec : ℤ) : ZMod (2 ^ bMat)) = ((-(A k k) : ℤ) : ZMod (2 ^ bMat)) := by
      rw [hz_neg, hslice, negTwosCircuit_eval_zmod bMat hbMat1 kkVec, hAP.1 k k, Int.cast_neg]
    have heq_mod := (ZMod.intCast_eq_intCast_iff _ _ (2 ^ bMat)).mp hz_kk
    have hbd_lhs := bitsToInt_bounds hbMat1 negDiagVec
    have hAkk_abs : (A k k).natAbs ≤ 2 ^ (b - 1) := by
      rw [← hA k k]; exact bkz_abs_le_two_pow (by omega) _
    have hpow_lt : (2 ^ (b - 1) : ℤ) < (2 ^ (bMat - 1) : ℤ) := by
      exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hneg_abs : (-(A k k)).natAbs ≤ 2 ^ (b - 1) := by simpa using hAkk_abs
    have hbd_rhs : -(2 ^ (bMat - 1) : ℤ) ≤ -(A k k) ∧ -(A k k) < (2 ^ (bMat - 1) : ℤ) := by
      have hv : ((-(A k k)).natAbs : ℤ) ≤ (2 ^ (b - 1) : ℤ) := by exact_mod_cast hneg_abs
      constructor
      · by_cases h0 : 0 ≤ -(A k k)
        · linarith
        · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0)] at hv; linarith
      · by_cases h0 : 0 ≤ -(A k k)
        · rw [Int.natAbs_of_nonneg h0] at hv; exact lt_of_le_of_lt hv hpow_lt
        · linarith
    exact int_eq_of_bounds_of_emod_eq (by positivity : (0 : ℤ) < 2 ^ (bMat - 1)) hbd_lhs.1 hbd_lhs.2
      hbd_rhs.1 hbd_rhs.2 (by rw [← pow_succ', show bMat - 1 + 1 = bMat by omega]; exact heq_mod)
  let negDiagExt := composeCircuit negDiag (wirePermCircuit bMat bProd fun bit =>
    if hbit : bit.1 < bMat then ⟨bit.1, hbit⟩ else ⟨bMat - 1, Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩)
    (fun u => Sum.inr ⟨u.1, by
      have hi : u.1 < bMat := Nat.lt_of_lt_of_eq u.2 (wirePermCircuit_numInputs _ _ _)
      exact Nat.lt_of_lt_of_eq hi hnegDiag_out.symm⟩)
  have hnegDiagExt_in : negDiagExt.numInputs = n * n * b :=
    (composeCircuit_numInputs _ _ _).trans hnegDiag_in
  have hnegDiagExt_out : negDiagExt.numOutputs = bProd :=
    (composeCircuit_numOutputs _ _ _).trans (wirePermCircuit_numOutputs _ _ _)
  let negDiagExtVec : Fin bProd → Bool := fun bit =>
    negDiagExt.eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 hnegDiagExt_in⟩)
      ⟨bit.1, Nat.lt_of_lt_of_eq bit.2 hnegDiagExt_out.symm⟩
  have hnegDiagExt_int : bitsToInt negDiagExtVec = -(A k k) := by
    have hslice : negDiagExtVec = fun bit : Fin bProd =>
        if hbit : bit.1 < bMat then negDiagVec ⟨bit.1, hbit⟩
        else negDiagVec ⟨bMat - 1, Nat.sub_lt hbMat1 Nat.zero_lt_one⟩ := by
      funext bit
      dsimp only [negDiagExtVec, negDiagExt]
      refine (composeCircuit_eval negDiag _ _ _ _).trans ?_
      refine (arithmeticCircuit_eval_congr rfl _ (fun u => negDiagVec ⟨u.1, Nat.lt_of_lt_of_eq u.2 (wirePermCircuit_numInputs _ _ _)⟩)
        (fun _ _ _ => by dsimp only [negDiagVec]; exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl)
        _ ⟨bit.1, Nat.lt_of_lt_of_eq bit.2 (wirePermCircuit_numOutputs _ _ _).symm⟩ rfl).trans ?_
      refine (wirePermCircuit_eval_fin bMat bProd _ negDiagVec bit).trans ?_
      split_ifs <;> rfl
    rw [hslice, signExt_bitsToInt_eq hbMat1 hbMat_le_bProd, hnegDiag_int]
  let allDots := shareParArrayCircuit (n * n * b) bProd n (berkowitzDotTCircuit n b hn k)
    (fun t => berkowitzDotTCircuit_numInputs n b hn k t)
    (fun t => berkowitzDotTCircuit_numOutputs n b hn k t)
  have hallDots_in : allDots.numInputs = n * n * b := shareParArrayCircuit_numInputs _ _ _ _ _ _
  have hallDots_out : allDots.numOutputs = n * bProd := shareParArrayCircuit_numOutputs _ _ _ _ _ _
  let bundle := shareParCircuit negDiagExt allDots (hnegDiagExt_in.trans hallDots_in.symm)
  have hbundle_in : bundle.numInputs = n * n * b :=
    (shareParCircuit_numInputs _ _ _).trans hnegDiagExt_in
  have hbundle_out : bundle.numOutputs = bProd + n * bProd :=
    (shareParCircuit_numOutputs _ _ _).trans (by rw [hnegDiagExt_out, hallDots_out])
  let zeroConst := constCircuit bundle.numInputs bProd (fun _ => false)
  let oneConst := constCircuit bundle.numInputs bProd (fun bit => decide (bit.1 = 0))
  let constPair := shareParCircuit zeroConst oneConst (by rw [constCircuit_numInputs, constCircuit_numInputs])
  let withConsts := shareParCircuit bundle constPair
    ((shareParCircuit_numInputs _ _ _).trans (constCircuit_numInputs _ _ _) |>.symm)
  have hwithConsts_in : withConsts.numInputs = n * n * b :=
    (shareParCircuit_numInputs _ _ _).trans hbundle_in
  have hwithConsts_out : withConsts.numOutputs = bProd + n * bProd + (bProd + bProd) := by
    have hcp : constPair.numOutputs = bProd + bProd :=
      (shareParCircuit_numOutputs _ _ _).trans (by rw [constCircuit_numOutputs, constCircuit_numOutputs])
    exact (shareParCircuit_numOutputs _ _ _).trans (by rw [hbundle_out, hcp])
  let wcVec : Fin (bProd + n * bProd + (bProd + bProd)) → Bool := fun idx =>
    withConsts.eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 hwithConsts_in⟩)
      ⟨idx.1, Nat.lt_of_lt_of_eq idx.2 hwithConsts_out.symm⟩
  have hwc_neg : ∀ bit : Fin bProd, wcVec ⟨bit.1, by omega⟩ = negDiagExtVec bit := by
    intro bit
    dsimp only [wcVec, withConsts, bundle]
    refine (shareParCircuit_eval bundle constPair _ _ _).trans ?_
    have hlt_b1 : bit.1 < bundle.numOutputs :=
      Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le bit.2 (Nat.le_add_right bProd (n * bProd))) hbundle_out.symm
    rw [dif_pos hlt_b1]
    refine (arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ ⟨bit.1, hlt_b1⟩ rfl).trans ?_
    refine (shareParCircuit_eval negDiagExt allDots _ _ _).trans ?_
    rw [dif_pos (Nat.lt_of_lt_of_eq bit.2 hnegDiagExt_out.symm)]
    exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
  have hwc_dot : ∀ (t : Fin n) (bit : Fin bProd),
      wcVec ⟨bProd + t.1 * bProd + bit.1, by have := mul_add_lt_mul_left t.2 bit.2; omega⟩ =
        (berkowitzDotTCircuit n b hn k t).eval
          (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (berkowitzDotTCircuit_numInputs n b hn k t)⟩)
          ⟨bit.1, Nat.lt_of_lt_of_eq bit.2 (berkowitzDotTCircuit_numOutputs n b hn k t).symm⟩ := by
    intro t bit
    dsimp only [wcVec, withConsts, bundle]
    refine (shareParCircuit_eval bundle constPair _ _ _).trans ?_
    have hlt_b : bProd + t.1 * bProd + bit.1 < bundle.numOutputs :=
      Nat.lt_of_lt_of_eq (by have := mul_add_lt_mul_left t.2 bit.2; omega) hbundle_out.symm
    rw [dif_pos hlt_b]
    refine (arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ ⟨bProd + t.1 * bProd + bit.1, hlt_b⟩ rfl).trans ?_
    refine (shareParCircuit_eval negDiagExt allDots _ _ _).trans ?_
    have hnot_neg : ¬ bProd + t.1 * bProd + bit.1 < negDiagExt.numOutputs := fun h => by
      have := Nat.lt_of_lt_of_eq h hnegDiagExt_out; omega
    rw [dif_neg hnot_neg]
    have hsub : bProd + t.1 * bProd + bit.1 - negDiagExt.numOutputs = t.1 * bProd + bit.1 := by
      rw [hnegDiagExt_out]; omega
    let xDots : Fin allDots.numInputs → Bool := fun u =>
      x ⟨u.1, Nat.lt_of_lt_of_eq u.2 hallDots_in⟩
    refine (arithmeticCircuit_eval_congr rfl _ xDots (fun _ _ _ => rfl) _ ⟨t.1 * bProd + bit.1, by
      rw [hallDots_out]; exact mul_add_lt_mul_left t.2 bit.2⟩ hsub).trans ?_
    refine (shareParArrayCircuit_eval (n * n * b) bProd n (berkowitzDotTCircuit n b hn k)
      (fun t => berkowitzDotTCircuit_numInputs n b hn k t)
      (fun t => berkowitzDotTCircuit_numOutputs n b hn k t)
      x ⟨t.1 * bProd + bit.1, mul_add_lt_mul_left t.2 bit.2⟩).trans ?_
    have hdiv : (t.1 * bProd + bit.1) / bProd = t.1 := by
      rw [mul_comm t.1 bProd, Nat.mul_add_div hbProd1, Nat.div_eq_of_lt bit.2, add_zero]
    have hmod : (t.1 * bProd + bit.1) % bProd = bit.1 := by
      rw [mul_comm t.1 bProd, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.2]
    let tDiv : Fin n := ⟨(t.1 * bProd + bit.1) / bProd, Nat.div_lt_of_lt_mul (by
      rw [mul_comm bProd n]; exact mul_add_lt_mul_left t.2 bit.2)⟩
    have hcon_c : berkowitzDotTCircuit n b hn k tDiv = berkowitzDotTCircuit n b hn k t :=
      congrArg (berkowitzDotTCircuit n b hn k) (Fin.ext hdiv)
    exact arithmeticCircuit_eval_congr hcon_c
      (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (berkowitzDotTCircuit_numInputs n b hn k tDiv)⟩)
      (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (berkowitzDotTCircuit_numInputs n b hn k t)⟩)
      (fun _ _ _ => rfl) _ _ hmod
  have hwc_zero : ∀ bit : Fin bProd, wcVec ⟨bProd + n * bProd + bit.1, by omega⟩ = false := by
    intro bit
    dsimp only [wcVec, withConsts]
    refine (shareParCircuit_eval bundle constPair _ _ _).trans ?_
    have hnot_zero : ¬ bProd + n * bProd + bit.1 < bundle.numOutputs := fun h => by
      have := Nat.lt_of_lt_of_eq h hbundle_out; omega
    rw [dif_neg hnot_zero]
    have hsub1 : bProd + n * bProd + bit.1 - bundle.numOutputs = bit.1 := by rw [hbundle_out]; omega
    refine (arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ ⟨bit.1, by
      dsimp only [constPair]; rw [shareParCircuit_numOutputs, constCircuit_numOutputs, constCircuit_numOutputs]; omega⟩ hsub1).trans ?_
    refine (shareParCircuit_eval zeroConst oneConst _ _ _).trans ?_
    rw [dif_pos (by dsimp only [zeroConst]; rw [constCircuit_numOutputs]; exact bit.2)]
    exact constCircuit_eval _ bProd (fun _ => false) _ _
  have hwc_one : ∀ bit : Fin bProd, wcVec ⟨bProd + n * bProd + bProd + bit.1, by omega⟩ = decide (bit.1 = 0) := by
    intro bit
    dsimp only [wcVec, withConsts]
    refine (shareParCircuit_eval bundle constPair _ _ _).trans ?_
    have hnot_one : ¬ bProd + n * bProd + bProd + bit.1 < bundle.numOutputs := fun h => by
      have := Nat.lt_of_lt_of_eq h hbundle_out; omega
    rw [dif_neg hnot_one]
    have hsub1 : bProd + n * bProd + bProd + bit.1 - bundle.numOutputs = bProd + bit.1 := by rw [hbundle_out]; omega
    refine (arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ ⟨bProd + bit.1, by
      dsimp only [constPair]; rw [shareParCircuit_numOutputs, constCircuit_numOutputs, constCircuit_numOutputs]; omega⟩ hsub1).trans ?_
    refine (shareParCircuit_eval zeroConst oneConst _ _ _).trans ?_
    rw [dif_neg (by dsimp only [zeroConst]; rw [constCircuit_numOutputs]; omega)]
    have hsub2 : bProd + bit.1 - zeroConst.numOutputs = bit.1 := by
      dsimp only [zeroConst]; rw [constCircuit_numOutputs]; omega
    refine (arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ ⟨bit.1, by
      dsimp only [oneConst]; rw [constCircuit_numOutputs]; exact bit.2⟩ hsub2).trans ?_
    exact constCircuit_eval _ bProd (fun u => decide (u.1 = 0)) _ _
  let outCell : Fin bProd → Bool := fun bit =>
    (berkowitzStepMatCircuit n b hn k).eval xIn
      ⟨(i.1 * (n + 1) + j.1) * bProd + bit.1, by
        rw [berkowitzStepMatCircuit_numOutputs]
        exact mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩
  change ((bitsToInt outCell : ℤ) : ZMod (2 ^ bProd)) = _
  have hout_eval : ∀ bit : Fin bProd, outCell bit =
      if i.1 ≤ n - k.1 ∧ j.1 < n - k.1 ∧ j.1 ≤ i.1 then
        if i.1 = j.1 then decide (bit.1 = 0)
        else if i.1 = j.1 + 1 then negDiagExtVec bit
        else
          let tVal := min (i.1 - j.1 - 2) (n - 1)
          have ht : tVal < n := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn_pos Nat.zero_lt_one)
          (berkowitzDotTCircuit n b hn k ⟨tVal, ht⟩).eval
            (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (berkowitzDotTCircuit_numInputs n b hn k ⟨tVal, ht⟩)⟩)
            ⟨bit.1, Nat.lt_of_lt_of_eq bit.2 (berkowitzDotTCircuit_numOutputs n b hn k ⟨tVal, ht⟩).symm⟩
      else false := by
    intro bit
    dsimp only [outCell, berkowitzStepMatCircuit]
    let wcPermIn : Fin withConsts.numOutputs → Bool := fun u => wcVec ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by
      dsimp only [withConsts]
      rw [shareParCircuit_numOutputs, hbundle_out,
        shareParCircuit_numOutputs, constCircuit_numOutputs, constCircuit_numOutputs])⟩
    refine (composeCircuit_eval _ _ _ _ _).trans ?_
    refine (arithmeticCircuit_eval_congr rfl _
      (fun u => wcPermIn ⟨u.1, Nat.lt_of_lt_of_eq u.2 (wirePermCircuit_numInputs _ _ _)⟩)
      (fun _ _ _ => by dsimp only [wcPermIn, wcVec]; exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl)
      _ _ rfl).trans ?_
    refine (wirePermCircuit_eval_fin withConsts.numOutputs ((n + 1) * (n + 1) * bProd) _ wcPermIn
      ⟨(i.1 * (n + 1) + j.1) * bProd + bit.1, mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩).trans ?_
    dsimp only [wcPermIn, bProd]
    have hdivb : ((i.1 * (n + 1) + j.1) * bProd + bit.1) / bProd = i.1 * (n + 1) + j.1 := by
      rw [mul_comm (i.1 * (n + 1) + j.1) bProd, Nat.mul_add_div hbProd1, Nat.div_eq_of_lt bit.2, add_zero]
    have hmodb : ((i.1 * (n + 1) + j.1) * bProd + bit.1) % bProd = bit.1 := by
      rw [mul_comm (i.1 * (n + 1) + j.1) bProd, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.2]
    have hdivn : (i.1 * (n + 1) + j.1) / (n + 1) = i.1 := by
      rw [mul_comm i.1 (n + 1), Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt j.2, add_zero]
    have hmodn : (i.1 * (n + 1) + j.1) % (n + 1) = j.1 := by
      rw [mul_comm i.1 (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    dsimp only [bProd] at hdivb hmodb
    simp only [hdivb, hmodb, hdivn, hmodn]
    split_ifs with hcond hEq hSucc
    · exact hwc_one bit
    · exact hwc_neg bit
    · exact hwc_dot ⟨min (i.1 - j.1 - 2) (n - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn_pos Nat.zero_lt_one)⟩ bit
    · exact hwc_zero bit
  dsimp only [berkowitzStepPadded]
  by_cases hi : i.1 ≤ n - k.1
  · rw [dif_pos hi]
    by_cases hj : j.1 < n - k.1
    · rw [dif_pos hj]
      have hji : j.1 ≤ i.1 ∨ i.1 < j.1 := le_or_gt j.1 i.1
      rcases hji with hle | hlt
      · have hcond : i.1 ≤ n - k.1 ∧ j.1 < n - k.1 ∧ j.1 ≤ i.1 := ⟨hi, hj, hle⟩
        have hnotlt : ¬ i.1 < j.1 := by omega
        rw [if_neg hnotlt]
        by_cases hij : i.1 = j.1
        · rw [if_pos hij]
          have hvec : outCell = fun bit : Fin bProd => decide (bit.1 = 0) := by
            funext bit; rw [hout_eval bit, if_pos hcond, if_pos hij]
          have hmsb : outCell ⟨bProd - 1, Nat.sub_lt hbProd1 Nat.zero_lt_one⟩ = false := by
            rw [hvec]; dsimp only [bProd, bkzBProd]; simp
          have hnat : bitsToNat outCell = 1 := by
            rw [hvec]; unfold bitsToNat
            rw [Finset.sum_eq_single ⟨0, hbProd1⟩]
            · simp
            · intro u _ hu; have hu0 : u.1 ≠ 0 := fun h => hu (Fin.ext h); simp [hu0]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [bitsToInt_msb_false hbProd1 outCell hmsb, hnat]; simp
        · rw [if_neg hij]
          by_cases hsucc : i.1 = j.1 + 1
          · rw [if_pos hsucc]
            have hvec : outCell = negDiagExtVec := by
              funext bit; rw [hout_eval bit, if_pos hcond, if_neg hij, if_pos hsucc]
            rw [hvec, hnegDiagExt_int]
            change ((-A k k : ℤ) : ZMod (2 ^ bProd)) = _
            congr 1
          · rw [if_neg hsucc]
            have ht_eq : min (i.1 - j.1 - 2) (n - 1) = i.1 - j.1 - 2 := min_eq_left (by omega)
            have ht_lt : i.1 - j.1 - 2 < n := by omega
            have ht_circ : berkowitzDotTCircuit n b hn k
                ⟨min (i.1 - j.1 - 2) (n - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn_pos Nat.zero_lt_one)⟩ =
                berkowitzDotTCircuit n b hn k ⟨i.1 - j.1 - 2, ht_lt⟩ :=
              congrArg (berkowitzDotTCircuit n b hn k) (Fin.ext ht_eq)
            have hvec : outCell = fun bit : Fin bProd =>
                (berkowitzDotTCircuit n b hn k ⟨i.1 - j.1 - 2, ht_lt⟩).eval
                  (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (berkowitzDotTCircuit_numInputs n b hn k ⟨i.1 - j.1 - 2, ht_lt⟩)⟩)
                  ⟨bit.1, Nat.lt_of_lt_of_eq bit.2 (berkowitzDotTCircuit_numOutputs n b hn k ⟨i.1 - j.1 - 2, ht_lt⟩).symm⟩ := by
              funext bit
              rw [hout_eval bit, if_pos hcond, if_neg hij, if_neg hsucc]
              refine arithmeticCircuit_eval_congr ht_circ _ _ ?_ _ _ rfl
              intro _ _ _
              dsimp only
              try (first | exact congrArg _ (Fin.ext rfl) | rfl)
            rw [hvec, berkowitzDotTCircuit_eval_zmod n b hn k ⟨i.1 - j.1 - 2, ht_lt⟩ A x hb hA, Int.cast_neg]
            apply congrArg Neg.neg
            apply congrArg (Int.cast : ℤ → ZMod (2 ^ bProd))
            apply Finset.sum_congr rfl; intro u _
            apply Finset.sum_congr rfl; intro v _
            have hsubM_eq : (fun a b : Fin (n - k.1 - 1) => A ⟨k.1 + 1 + a.1, by omega⟩ ⟨k.1 + 1 + b.1, by omega⟩) =
                (fun a b : Fin (n - k.1 - 1) => A ⟨k.1 + (a.1 + 1), by omega⟩ ⟨k.1 + (b.1 + 1), by omega⟩) := by
              funext a b; congr 1 <;> exact Fin.ext (by dsimp only; omega)
            refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
            · congr 1; exact Fin.ext (by dsimp only; omega)
            · exact congrArg (fun M : Matrix (Fin (n - k.1 - 1)) (Fin (n - k.1 - 1)) ℤ => (M ^ (i.1 - j.1 - 2)) u v) hsubM_eq
            · congr 1; exact Fin.ext (by dsimp only; omega)
      · have hnot : ¬ (i.1 ≤ n - k.1 ∧ j.1 < n - k.1 ∧ j.1 ≤ i.1) := by omega
        rw [if_pos hlt]
        have hvec : outCell = fun _ => false := by funext bit; rw [hout_eval bit, if_neg hnot]
        rw [hvec, (bitsToInt_eq_zero_iff hbProd1 _).mpr fun _ => rfl]
    · have hnot : ¬ (i.1 ≤ n - k.1 ∧ j.1 < n - k.1 ∧ j.1 ≤ i.1) := fun h => hj h.2.1
      rw [dif_neg hj]
      have hvec : outCell = fun _ => false := by funext bit; rw [hout_eval bit, if_neg hnot]
      rw [hvec, (bitsToInt_eq_zero_iff hbProd1 _).mpr fun _ => rfl]
  · have hnot : ¬ (i.1 ≤ n - k.1 ∧ j.1 < n - k.1 ∧ j.1 ≤ i.1) := fun h => hi h.1
    rw [dif_neg hi]
    have hvec : outCell = fun _ => false := by funext bit; rw [hout_eval bit, if_neg hnot]
    rw [hvec, (bitsToInt_eq_zero_iff hbProd1 _).mpr fun _ => rfl]

private lemma berkowitzStepMatCircuit_size :
    ∃ p : Polynomial ℕ, ∀ n b (hn : n ≠ 0) (k : Fin n),
      (berkowitzStepMatCircuit n b hn k).size ≤ p.eval (n + b) := by
  obtain ⟨pap, hpap⟩ := berkowitzAPowsCircuit_size
  obtain ⟨pdot, hpdot⟩ := berkowitzDotTCircuit_size
  obtain ⟨pneg, hpneg⟩ := negTwosCircuit_size
  let S : Polynomial ℕ := Polynomial.X
  let BM : Polynomial ℕ := (S + Polynomial.C 4) ^ 2
  let BP : Polynomial ℕ := (S + Polynomial.C 4) ^ 4
  refine ⟨pap + pneg.comp BM + BP + S * (pdot + 1) + Polynomial.C 4 * BP + (S + 1) ^ 2 * BP + Polynomial.C 4,
    fun n b hn k => ?_⟩
  have hbMat : bkzBMat n b ≤ BM.eval (n + b) := by
    simp only [BM, S, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact bkz_BMat_le_poly n b
  have hbProd : bkzBProd n b ≤ BP.eval (n + b) := by
    simp only [BP, S, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact bkz_BProd_le_poly n b
  have hpap_n := hpap n b hn k
  have hneg_n := le_trans (hpneg (bkzBMat n b)) (nat_poly_eval_mono pneg hbMat)
  have hdots : (shareParArrayCircuit (n * n * b) (bkzBProd n b) n (berkowitzDotTCircuit n b hn k)
      (fun t => berkowitzDotTCircuit_numInputs n b hn k t)
      (fun t => berkowitzDotTCircuit_numOutputs n b hn k t)).size ≤ n * (pdot.eval (n + b) + 1) :=
    shareParArrayCircuit_size_le _ _ n _ _ _ (pdot.eval (n + b)) fun t => hpdot n b hn k t
  have hgrid : (n + 1) * (n + 1) * bkzBProd n b ≤ ((S + 1) ^ 2 * BP).eval (n + b) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, S, BP, Polynomial.eval_C]
    exact Nat.mul_le_mul (by nlinarith) (bkz_BProd_le_poly n b)
  dsimp only [berkowitzStepMatCircuit]
  rw [composeCircuit_size, shareParCircuit_size, shareParCircuit_size, shareParCircuit_size,
    constCircuit_size, constCircuit_size, composeCircuit_size, composeCircuit_size,
    wirePermCircuit_size, wirePermCircuit_size]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one, S, BM, BP] at *
  have hdots' := le_trans hdots (Nat.mul_le_mul_right (pdot.eval (n + b) + 1) (Nat.le_add_right n b))
  omega

private lemma berkowitzStepMatCircuit_circuitDepth :
    ∃ c : ℕ, ∀ n b (hn : n ≠ 0) (k : Fin n),
      (berkowitzStepMatCircuit n b hn k).circuitDepth ≤
        c * Nat.log 2 (n + 2) * Nat.log 2 (n * b + n + 2) := by
  obtain ⟨cap, hcap⟩ := berkowitzAPowsCircuit_circuitDepth
  obtain ⟨cdot, hcdot⟩ := berkowitzDotTCircuit_circuitDepth
  obtain ⟨cneg, hcneg⟩ := negTwosCircuit_circuitDepth
  refine ⟨cap + cdot + 8 * cneg + 16, fun n b hn k => ?_⟩
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
  have hlog1 : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by norm_num) (by omega)
  have hlog2 : 1 ≤ Nat.log 2 (n * b + n + 2) := Nat.log_pos (by norm_num) (by omega)
  have hlog_bm : Nat.log 2 (bkzBMat n b + 2) ≤ 4 * Nat.log 2 (n * b + n + 2) :=
    le_trans (Nat.log_mono_right (by omega)) (bkz_log_BMat_le hn1 b)
  let Bneg := cap * Nat.log 2 (n + 2) * Nat.log 2 (n * b + n + 2) + 4 * cneg * Nat.log 2 (n * b + n + 2) + 2
  let Bdots := cdot * Nat.log 2 (n + 2) * Nat.log 2 (n * b + n + 2)
  have hmax0 : max (max Bneg Bdots) 0 = max Bneg Bdots := Nat.max_zero _
  have hxy : max Bneg Bdots ≤ Bneg + Bdots := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hc1 : 4 * cneg * Nat.log 2 (n * b + n + 2) ≤ 8 * cneg * Nat.log 2 (n + 2) * Nat.log 2 (n * b + n + 2) := by
    calc 4 * cneg * Nat.log 2 (n * b + n + 2)
        = (4 * cneg * 1) * Nat.log 2 (n * b + n + 2) := by ring
      _ ≤ (4 * cneg * Nat.log 2 (n + 2)) * Nat.log 2 (n * b + n + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlog1)
      _ ≤ (8 * cneg * Nat.log 2 (n + 2)) * Nat.log 2 (n * b + n + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = 8 * cneg * Nat.log 2 (n + 2) * Nat.log 2 (n * b + n + 2) := by ring
  have hc2 : 3 ≤ 16 * Nat.log 2 (n + 2) * Nat.log 2 (n * b + n + 2) := by
    nlinarith [hlog1, hlog2]
  have htotal : max (max Bneg Bdots) 0 + 1 ≤
      (cap + cdot + 8 * cneg + 16) * Nat.log 2 (n + 2) * Nat.log 2 (n * b + n + 2) := by
    rw [hmax0]; dsimp only [Bneg, Bdots] at hxy ⊢; linarith
  dsimp only [berkowitzStepMatCircuit]
  refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
  rw [wirePermCircuit_circuitDepth, add_zero]
  refine le_trans (Nat.add_le_add_right
    (le_trans (shareParCircuit_circuitDepth _ _ _)
      (max_le
        (le_trans (shareParCircuit_circuitDepth _ _ _) (max_le ?_ ?_))
        (le_trans (shareParCircuit_circuitDepth _ _ _)
          (by rw [constCircuit_circuitDepth, constCircuit_circuitDepth, max_self]; exact Nat.zero_le _)))) 1) htotal
  · refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    rw [wirePermCircuit_circuitDepth]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (composeCircuit_circuitDepth_le _ _ _) 1) 0) ?_
    have h1 := hcap n b hn k
    have h2 := le_trans (hcneg (bkzBMat n b)) (Nat.mul_le_mul_left cneg hlog_bm)
    refine le_trans ?_ (le_trans (le_max_left Bneg Bdots) (le_max_left _ 0))
    dsimp only [Bneg]; linarith
  · refine shareParArrayCircuit_circuitDepth_le _ _ n _ _ _ _ fun t =>
      le_trans (hcdot n b hn k t) (le_trans (le_max_right Bneg Bdots) (le_max_left _ 0))

def bkzStepMatWrap (n b k : ℕ) : BoolCircuit :=
  if hn : n = 0 then constCircuit (n * n * b) ((n + 1) * (n + 1) * bkzBProd n b) (fun _ => false)
  else
    let k' : Fin n := ⟨min k (n - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.zero_lt_one)⟩
    berkowitzStepMatCircuit n b hn k'

lemma bkzStepMatWrap_eq {n b : ℕ} (hn : n ≠ 0) (k : Fin n) :
    bkzStepMatWrap n b k.1 = berkowitzStepMatCircuit n b hn k := by
  dsimp only [bkzStepMatWrap]
  rw [dif_neg hn]
  have hk : min k.1 (n - 1) = k.1 := min_eq_left (by omega)
  congr 1; exact Fin.ext hk

lemma berkowitzDetNeZeroCircuit_eval :
    ∀ n b (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin (n * n * b) → Bool),
      2 ≤ b →
      (∀ i j, bitsToInt (fun bit : Fin b => x ⟨(i.1 * n + j.1) * b + bit.1,
        mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩) = A i j) →
      ((berkowitzDetNeZeroCircuit n b).eval
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (berkowitzDetNeZeroCircuit_numInputs n b)⟩)
        ⟨0, by simp⟩ = true ↔ A.det ≠ 0) := by
  intro n b A x hb hA
  by_cases hn0 : n = 0
  · subst hn0
    have hdet1 : A.det = 1 := Matrix.det_fin_zero
    have hev : (berkowitzDetNeZeroCircuit 0 b).eval
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (berkowitzDetNeZeroCircuit_numInputs 0 b)⟩) ⟨0, by simp⟩ = true := by
      have hC : berkowitzDetNeZeroCircuit 0 b = constCircuit 0 1 (fun _ => true) := by
        dsimp only [berkowitzDetNeZeroCircuit]; exact dif_pos rfl
      refine (arithmeticCircuit_eval_congr hC _ _ (fun _ _ _ => rfl) _ ⟨0, by rw [constCircuit_numOutputs]; exact Nat.zero_lt_one⟩ rfl).trans ?_
      exact constCircuit_eval 0 1 (fun _ => true) _ ⟨0, by rw [constCircuit_numOutputs]; exact Nat.zero_lt_one⟩
    rw [hev, hdet1]; simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    let bProd := bkzBProd n b
    let prodMatBits := (n + 1) * (n + 1) * bProd
    have hbProd1 : 1 ≤ bProd := by dsimp only [bProd, bkzBProd]; omega
    have hmat_pos : 0 < prodMatBits := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)) hbProd1
    let mulTruncProd := intMatMulTrunc (n + 1) (n + 1) (n + 1) bProd bProd
    let idProdBits : Fin prodMatBits → Bool := fun idx =>
      let cell := idx.1 / bProd; let bit := idx.1 % bProd
      decide (cell / (n + 1) = cell % (n + 1) ∧ bit = 0)
    let inv : (Fin prodMatBits → Bool) → Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod (2 ^ bProd)) := fun v r0 c0 =>
      ((bitsToInt (fun bit : Fin bProd =>
        v ⟨(r0.1 * (n + 1) + c0.1) * bProd + bit.1,
          mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2⟩) : ℤ) : ZMod (2 ^ bProd))
    have h_id : inv idProdBits = 1 := by
      ext r0 c0
      let cellVec : Fin bProd → Bool := fun bit =>
        idProdBits ⟨(r0.1 * (n + 1) + c0.1) * bProd + bit.1,
          mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2⟩
      have hdivb : ∀ bit : Fin bProd, ((r0.1 * (n + 1) + c0.1) * bProd + bit.1) / bProd = r0.1 * (n + 1) + c0.1 := by
        intro bit; rw [mul_comm (r0.1 * (n + 1) + c0.1) bProd, Nat.mul_add_div hbProd1, Nat.div_eq_of_lt bit.2, add_zero]
      have hmodb : ∀ bit : Fin bProd, ((r0.1 * (n + 1) + c0.1) * bProd + bit.1) % bProd = bit.1 := by
        intro bit; rw [mul_comm (r0.1 * (n + 1) + c0.1) bProd, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.2]
      have hdivn : (r0.1 * (n + 1) + c0.1) / (n + 1) = r0.1 := by
        rw [mul_comm r0.1 (n + 1), Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt c0.2, add_zero]
      have hmodn : (r0.1 * (n + 1) + c0.1) % (n + 1) = c0.1 := by
        rw [mul_comm r0.1 (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt c0.2]
      dsimp only [inv]
      change ((bitsToInt cellVec : ℤ) : ZMod (2 ^ bProd)) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod (2 ^ bProd))) r0 c0
      by_cases hrc : r0 = c0
      · subst hrc
        have hvec : cellVec = fun bit => decide (bit.1 = 0) := by
          funext bit; dsimp only [cellVec, idProdBits]; rw [hdivb bit, hmodb bit, hdivn, hmodn]; simp
        have hmsb : cellVec ⟨bProd - 1, Nat.sub_lt hbProd1 Nat.zero_lt_one⟩ = false := by
          rw [hvec]; dsimp only [bProd, bkzBProd]; simp
        have hnat : bitsToNat cellVec = 1 := by
          rw [hvec]; unfold bitsToNat
          rw [Finset.sum_eq_single ⟨0, hbProd1⟩]
          · simp
          · intro u _ hu; have hu0 : u.1 ≠ 0 := fun h => hu (Fin.ext h); simp [hu0]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [bitsToInt_msb_false hbProd1 cellVec hmsb, hnat]; simp
      · have hrc_ne : r0.1 ≠ c0.1 := fun h => hrc (Fin.ext h)
        have hvec : cellVec = fun _ => false := by
          funext bit; dsimp only [cellVec, idProdBits]; rw [hdivb bit, hmodb bit, hdivn, hmodn]; simp [hrc_ne]
        rw [hvec, (bitsToInt_eq_zero_iff hbProd1 _).mpr fun _ => rfl]; simp [hrc]
    have hmulIn : mulTruncProd.numInputs = 2 * prodMatBits := by
      dsimp only [mulTruncProd, prodMatBits]; rw [intMatMulTrunc_numInputs]; ring
    have hmulOut : mulTruncProd.numOutputs = prodMatBits := by
      dsimp only [mulTruncProd, prodMatBits]; rw [intMatMulTrunc_numOutputs]
    have h_mul : ∀ v : Fin (2 * prodMatBits) → Bool,
        inv (fun o => mulTruncProd.eval (fun u => v ⟨u.1, Nat.lt_of_lt_of_eq u.2 hmulIn⟩)
          ⟨o.1, Nat.lt_of_lt_of_eq o.2 hmulOut.symm⟩) =
        inv (fun i => v ⟨i.1, by omega⟩) * inv (fun i => v ⟨prodMatBits + i.1, by omega⟩) := by
      intro v
      let vA : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := fun r0 c0 =>
        bitsToInt (fun bit : Fin bProd => v ⟨(r0.1 * (n + 1) + c0.1) * bProd + bit.1, by
          have := mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2; dsimp only [prodMatBits]; omega⟩)
      let vB : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := fun r0 c0 =>
        bitsToInt (fun bit : Fin bProd => v ⟨prodMatBits + (r0.1 * (n + 1) + c0.1) * bProd + bit.1, by
          have := mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2; dsimp only [prodMatBits]; omega⟩)
      have hvA : ∀ r0 c0, bitsToInt (fun bit : Fin bProd => v ⟨(r0.1 * (n + 1) + c0.1) * bProd + bit.1,
          lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2)
            (by dsimp only [prodMatBits]; exact Nat.le_mul_of_pos_left _ (by decide : 0 < 2))⟩) = vA r0 c0 := fun _ _ => rfl
      have hvB : ∀ r0 c0, bitsToInt (fun bit : Fin bProd => v ⟨(n + 1) * (n + 1) * bProd + (r0.1 * (n + 1) + c0.1) * bProd + bit.1, by
          have h1 := mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2
          have h2 : (n + 1) * (n + 1) * bProd + ((r0.1 * (n + 1) + c0.1) * bProd + bit.1) < 2 * prodMatBits := by
            dsimp only [prodMatBits]; omega
          simpa only [add_assoc] using h2⟩) = vB r0 c0 := fun _ _ => rfl
      have hev := intMatMulTrunc_eval_zmod (n + 1) (n + 1) (n + 1) bProd bProd vA vB
        (fun u => v ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by dsimp only [prodMatBits]; ring)⟩)
        (by dsimp only [bProd, bkzBProd]; omega) hbProd1 hvA hvB
      ext r0 c0
      dsimp only [inv]
      have hz := hev r0 c0
      have hcell : (fun bit : Fin bProd => mulTruncProd.eval (fun u => v ⟨u.1, Nat.lt_of_lt_of_eq u.2 hmulIn⟩)
          ⟨(r0.1 * (n + 1) + c0.1) * bProd + bit.1, Nat.lt_of_lt_of_eq (mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2) hmulOut.symm⟩) =
          fun bit : Fin bProd => mulTruncProd.eval
            (fun u => v ⟨u.1, Nat.lt_of_lt_of_eq u.2 hmulIn⟩)
            ⟨(r0.1 * (n + 1) + c0.1) * bProd + bit.1, by
              simp only [mulTruncProd, intMatMulTrunc_numOutputs]; exact mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2⟩ := by
        funext bit; exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
      rw [hcell, hz]; erw [Matrix.mul_apply, Matrix.mul_apply]
      push_cast
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [vA, vB, prodMatBits]
      congr 1; congr 1
      refine bitsToInt_congr rfl _ _ fun bit _ _ => ?_
      congr 1; ext; dsimp only; omega
    let allSteps := shareParArrayCircuit (n * n * b) prodMatBits n (berkowitzStepMatCircuit n b hn0)
      (fun k => berkowitzStepMatCircuit_numInputs n b hn0 k)
      (fun k => berkowitzStepMatCircuit_numOutputs n b hn0 k)
    let tree := binaryTreeCombineCircuit n prodMatBits mulTruncProd hmulIn hmulOut idProdBits
    let prodAll := composeCircuit allSteps tree (fun u => Sum.inr ⟨u.1, by
      have hi : u.1 < n * prodMatBits := Nat.lt_of_lt_of_eq u.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)
      have hallOut : allSteps.numOutputs = n * prodMatBits := shareParArrayCircuit_numOutputs _ _ _ _ _ _
      exact Nat.lt_of_lt_of_eq hi hallOut.symm⟩)
    let entryN0 := composeCircuit prodAll
      (wirePermCircuit prodMatBits bProd fun bit =>
        ⟨(n * (n + 1) + 0) * bProd + bit.1, by
          have hn_lt : n * (n + 1) + 0 < (n + 1) * (n + 1) := by nlinarith
          exact mul_add_lt_mul_left hn_lt bit.2⟩)
      (fun u => Sum.inr ⟨u.1, by
        have hi : u.1 < prodMatBits := Nat.lt_of_lt_of_eq u.2 (wirePermCircuit_numInputs _ _ _)
        have hprodOut : prodAll.numOutputs = prodMatBits :=
          (composeCircuit_numOutputs _ _ _).trans (binaryTreeCombineCircuit_numOutputs _ _ _ _ _ _)
        exact Nat.lt_of_lt_of_eq hi hprodOut.symm⟩)
    have hprodAll_in : prodAll.numInputs = n * n * b :=
      (composeCircuit_numInputs _ _ _).trans (shareParArrayCircuit_numInputs _ _ _ _ _ _)
    have hprodAll_out : prodAll.numOutputs = prodMatBits :=
      (composeCircuit_numOutputs _ _ _).trans (binaryTreeCombineCircuit_numOutputs _ _ _ _ _ _)
    have hentryN0_in : entryN0.numInputs = n * n * b :=
      (composeCircuit_numInputs _ _ _).trans hprodAll_in
    have hentryN0_out : entryN0.numOutputs = bProd :=
      (composeCircuit_numOutputs _ _ _).trans (wirePermCircuit_numOutputs _ _ _)
    let stepsOut : Fin (n * prodMatBits) → Bool := fun idx =>
      allSteps.eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (shareParArrayCircuit_numInputs _ _ _ _ _ _)⟩)
        ⟨idx.1, Nat.lt_of_lt_of_eq idx.2 (shareParArrayCircuit_numOutputs _ _ _ _ _ _).symm⟩
    have hprodAll_inv : inv (fun o => prodAll.eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 hprodAll_in⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq o.2 hprodAll_out.symm⟩) =
        (List.ofFn fun k : Fin n => (berkowitzStepPadded A k).map (Int.castRingHom (ZMod (2 ^ bProd)))).prod := by
      have htree_eq : (fun o : Fin prodMatBits => prodAll.eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 hprodAll_in⟩)
          ⟨o.1, Nat.lt_of_lt_of_eq o.2 hprodAll_out.symm⟩) =
          fun o : Fin prodMatBits => tree.eval (fun u => stepsOut ⟨u.1, Nat.lt_of_lt_of_eq u.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)⟩)
            ⟨o.1, Nat.lt_of_lt_of_eq o.2 (binaryTreeCombineCircuit_numOutputs _ _ _ _ _ _).symm⟩ := by
        funext o; dsimp only [prodAll]
        refine (composeCircuit_eval allSteps tree _ _ _).trans ?_
        refine arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => ?_) _ _ rfl
        dsimp only [stepsOut]; exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
      rw [htree_eq]
      refine (binaryTreeCombineCircuit_eval_hom n prodMatBits mulTruncProd hmulIn hmulOut idProdBits
        inv h_id h_mul _).trans ?_
      refine congrArg List.prod (congrArg List.ofFn (funext fun k => ?_))
      dsimp only
      ext r0 c0
      dsimp only [inv, stepsOut, allSteps]
      have hstep : (fun bit : Fin bProd =>
          (shareParArrayCircuit (n * n * b) prodMatBits n (berkowitzStepMatCircuit n b hn0)
            (fun t => berkowitzStepMatCircuit_numInputs n b hn0 t)
            (fun t => berkowitzStepMatCircuit_numOutputs n b hn0 t)).eval
            (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (shareParArrayCircuit_numInputs (n * n * b) prodMatBits n
              (berkowitzStepMatCircuit n b hn0)
              (fun t => berkowitzStepMatCircuit_numInputs n b hn0 t)
              (fun t => berkowitzStepMatCircuit_numOutputs n b hn0 t))⟩)
            ⟨k.1 * prodMatBits + ((r0.1 * (n + 1) + c0.1) * bProd + bit.1), by
              rw [shareParArrayCircuit_numOutputs]; exact mul_add_lt_mul_left k.2 (mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2)⟩) =
          fun bit : Fin bProd => (berkowitzStepMatCircuit n b hn0 k).eval
            (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (berkowitzStepMatCircuit_numInputs n b hn0 k)⟩)
            ⟨(r0.1 * (n + 1) + c0.1) * bProd + bit.1, by
              rw [berkowitzStepMatCircuit_numOutputs]; exact mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2⟩ := by
        funext bit
        refine (shareParArrayCircuit_eval (n * n * b) prodMatBits n (berkowitzStepMatCircuit n b hn0)
          (fun t => berkowitzStepMatCircuit_numInputs n b hn0 t)
          (fun t => berkowitzStepMatCircuit_numOutputs n b hn0 t)
          (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (shareParArrayCircuit_numInputs (n * n * b) prodMatBits n
            (berkowitzStepMatCircuit n b hn0)
            (fun t => berkowitzStepMatCircuit_numInputs n b hn0 t)
            (fun t => berkowitzStepMatCircuit_numOutputs n b hn0 t))⟩)
          ⟨k.1 * prodMatBits + ((r0.1 * (n + 1) + c0.1) * bProd + bit.1), by
            rw [shareParArrayCircuit_numOutputs]; exact mul_add_lt_mul_left k.2 (mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2)⟩).trans ?_
        have hrem : (r0.1 * (n + 1) + c0.1) * bProd + bit.1 < prodMatBits :=
          mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2
        have hdiv : (k.1 * prodMatBits + ((r0.1 * (n + 1) + c0.1) * bProd + bit.1)) / prodMatBits = k.1 := by
          rw [mul_comm k.1 prodMatBits, Nat.mul_add_div hmat_pos, Nat.div_eq_of_lt hrem, add_zero]
        have hmod : (k.1 * prodMatBits + ((r0.1 * (n + 1) + c0.1) * bProd + bit.1)) % prodMatBits =
            (r0.1 * (n + 1) + c0.1) * bProd + bit.1 := by
          rw [mul_comm k.1 prodMatBits, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
        have hkeq : (⟨(k.1 * prodMatBits + ((r0.1 * (n + 1) + c0.1) * bProd + bit.1)) / prodMatBits,
            Nat.div_lt_of_lt_mul (by rw [mul_comm prodMatBits n]; exact mul_add_lt_mul_left k.2 hrem)⟩ : Fin n) = k := Fin.ext hdiv
        have hcirc_k : berkowitzStepMatCircuit n b hn0 ⟨(k.1 * prodMatBits + ((r0.1 * (n + 1) + c0.1) * bProd + bit.1)) / prodMatBits,
            Nat.div_lt_of_lt_mul (by rw [mul_comm prodMatBits n]; exact mul_add_lt_mul_left k.2 hrem)⟩ =
            berkowitzStepMatCircuit n b hn0 k :=
          congrArg (berkowitzStepMatCircuit n b hn0) hkeq
        refine arithmeticCircuit_eval_congr hcirc_k _ _ ?_ _ _ hmod
        intro _ _ _
        dsimp only
        try (first | exact congrArg _ (Fin.ext rfl) | rfl)
      have hcon : (fun bit : Fin bProd => stepsOut ⟨k.1 * prodMatBits + ((r0.1 * (n + 1) + c0.1) * bProd + bit.1),
          mul_add_lt_mul_left k.2 (mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2)⟩) =
          fun bit : Fin bProd => (berkowitzStepMatCircuit n b hn0 k).eval
            (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (berkowitzStepMatCircuit_numInputs n b hn0 k)⟩)
            ⟨(r0.1 * (n + 1) + c0.1) * bProd + bit.1, by
              rw [berkowitzStepMatCircuit_numOutputs]; exact mul_add_lt_mul_left (mul_add_lt_mul_left r0.2 c0.2) bit.2⟩ := by
        funext bit
        exact (arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl).trans (congrFun hstep bit)
      rw [hcon]
      exact berkowitzStepMatCircuit_eval_zmod n b hn0 k A x hb hA r0 c0
    have hlist_map : (List.ofFn fun k : Fin n => (berkowitzStepPadded A k).map (Int.castRingHom (ZMod (2 ^ bProd)))) =
        ((List.finRange n).map (berkowitzStepPadded A)).map (Matrix.map · (Int.castRingHom (ZMod (2 ^ bProd)))) := by
      rw [List.map_map]
      apply List.ext_getElem
      · simp
      · intro idx h1 h2; simp
    have hmap_prod : ∀ L : List (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ),
        (L.map (Matrix.map · (Int.castRingHom (ZMod (2 ^ bProd))))).prod =
          L.prod.map (Int.castRingHom (ZMod (2 ^ bProd))) := by
      intro L; induction L with
      | nil =>
        simp only [List.map_nil, List.prod_nil]
        ext r0 c0; simp [Matrix.one_apply]
      | cons M Ms ih =>
        rw [List.map_cons, List.prod_cons, List.prod_cons, ih]
        ext r0 c0; simp only [Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom]; push_cast; rfl
    let entryVec : Fin bProd → Bool := fun bit =>
      entryN0.eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 hentryN0_in⟩)
        ⟨bit.1, Nat.lt_of_lt_of_eq bit.2 hentryN0_out.symm⟩
    have hentry_zmod : ((bitsToInt entryVec : ℤ) : ZMod (2 ^ bProd)) = (((-1) ^ n * A.det : ℤ) : ZMod (2 ^ bProd)) := by
      have hslice : entryVec = fun bit : Fin bProd =>
          prodAll.eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 hprodAll_in⟩)
            ⟨(n * (n + 1) + 0) * bProd + bit.1, by
              rw [hprodAll_out]; exact mul_add_lt_mul_left (by nlinarith) bit.2⟩ := by
        funext bit
        dsimp only [entryVec, entryN0]
        let allProdVec : Fin prodMatBits → Bool := fun u =>
          prodAll.eval (fun v => x ⟨v.1, Nat.lt_of_lt_of_eq v.2 hprodAll_in⟩)
            ⟨u.1, Nat.lt_of_lt_of_eq u.2 hprodAll_out.symm⟩
        refine (composeCircuit_eval prodAll _ _ _ _).trans ?_
        refine (arithmeticCircuit_eval_congr rfl _ (fun u => allProdVec ⟨u.1, Nat.lt_of_lt_of_eq u.2 (wirePermCircuit_numInputs _ _ _)⟩)
          (fun _ _ _ => arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl) _
          ⟨bit.1, Nat.lt_of_lt_of_eq bit.2 (wirePermCircuit_numOutputs _ _ _).symm⟩ rfl).trans ?_
        refine (wirePermCircuit_eval_fin prodMatBits bProd _ allProdVec bit).trans ?_
        exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
      have hinv := congrFun (congrFun hprodAll_inv (Fin.last n)) ⟨0, Nat.succ_pos n⟩
      rw [hlist_map, hmap_prod] at hinv
      have hpoly : ((List.finRange n).map (berkowitzStepPadded A)).prod (Fin.last n) ⟨0, Nat.succ_pos n⟩ =
          berkowitzPolyVec A (Fin.last n) := by
        dsimp only [berkowitzPolyVec, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · simp
        · intro u _ hu; simp [hu]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hdet := berkowitz_det_correct A
      dsimp only [inv] at hinv
      simp only [Fin.val_last] at hinv
      rw [← hslice] at hinv
      rw [hinv, Matrix.map_apply, Int.coe_castRingHom, hpoly, hdet]
    have hA_abs : ∀ r0 c0, (A r0 c0).natAbs ≤ 2 ^ (b - 1) := fun r0 c0 => by
      rw [← hA r0 c0]; exact bkz_abs_le_two_pow (by omega) _
    have hdet_abs := bkz_det_natAbs_le A hA_abs
    have hsign_abs : ((-1 : ℤ) ^ n * A.det).natAbs = A.det.natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
    have hn_lt : n < 2 ^ (Nat.log 2 (n + 1) + 1) :=
      lt_trans (Nat.lt_succ_self n) (Nat.lt_pow_succ_log_self (by norm_num) (n + 1))
    have hexp_lt : n * (b + Nat.log 2 (n + 1)) < bProd - 1 := by
      dsimp only [bProd, bkzBProd, bkzBMat]
      have h1 : n * (b + Nat.log 2 (n + 1)) ≤ n * (b + Nat.log 2 (n + 1) + 3) :=
        Nat.mul_le_mul_left n (by omega)
      have h2 : bkzBMat n b ≤ (n + 1) * bkzBMat n b :=
        le_trans (by omega : bkzBMat n b ≤ 1 * bkzBMat n b) (Nat.mul_le_mul_right _ (by omega))
      dsimp only [bkzBMat] at h2; omega
    have hpow_bound : n.factorial * (2 ^ (b - 1)) ^ n ≤ 2 ^ (n * (b + Nat.log 2 (n + 1))) := by
      calc n.factorial * (2 ^ (b - 1)) ^ n
          ≤ n ^ n * (2 ^ (b - 1)) ^ n := Nat.mul_le_mul_right _ (bkz_factorial_le_pow n)
        _ ≤ (2 ^ (Nat.log 2 (n + 1) + 1)) ^ n * (2 ^ (b - 1)) ^ n :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_of_lt hn_lt) n)
        _ = 2 ^ (n * (b + Nat.log 2 (n + 1))) := by
            rw [← pow_mul, ← pow_mul, ← pow_add, ← add_mul, mul_comm _ n]; congr 2; omega
    have hdet_lt : ((-1 : ℤ) ^ n * A.det).natAbs < 2 ^ (bProd - 1) := by
      rw [hsign_abs]
      exact lt_of_le_of_lt (le_trans hdet_abs hpow_bound) (Nat.pow_lt_pow_right (by norm_num) hexp_lt)
    have hbd_lhs := bitsToInt_bounds hbProd1 entryVec
    have hbd_rhs : -(2 ^ (bProd - 1) : ℤ) ≤ (-1) ^ n * A.det ∧ (-1) ^ n * A.det < (2 ^ (bProd - 1) : ℤ) := by
      have hv : (((-1 : ℤ) ^ n * A.det).natAbs : ℤ) < (2 ^ (bProd - 1) : ℤ) := by exact_mod_cast hdet_lt
      constructor
      · by_cases h0 : 0 ≤ (-1 : ℤ) ^ n * A.det
        · linarith
        · rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0)] at hv; linarith
      · by_cases h0 : 0 ≤ (-1 : ℤ) ^ n * A.det
        · rw [Int.natAbs_of_nonneg h0] at hv; exact hv
        · linarith
    have hentry_eq : bitsToInt entryVec = (-1) ^ n * A.det :=
      int_eq_of_bounds_of_emod_eq (by positivity : (0 : ℤ) < 2 ^ (bProd - 1)) hbd_lhs.1 hbd_lhs.2
        hbd_rhs.1 hbd_rhs.2 (by rw [← pow_succ', show bProd - 1 + 1 = bProd by omega]; exact (ZMod.intCast_eq_intCast_iff _ _ (2 ^ bProd)).mp hentry_zmod)
    let isZeroCheck := composeCircuit entryN0 (isZeroCircuit bProd)
      (fun u => Sum.inr ⟨u.1, by
        have hi : u.1 < bProd := Nat.lt_of_lt_of_eq u.2 (isZeroCircuit_numInputs bProd)
        exact Nat.lt_of_lt_of_eq hi hentryN0_out.symm⟩)
    have hiz_out : isZeroCheck.numOutputs = 1 :=
      (composeCircuit_numOutputs _ _ _).trans (isZeroCircuit_numOutputs bProd)
    have hiz_eval : isZeroCheck.eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by
        dsimp only [isZeroCheck]; rw [composeCircuit_numInputs, hentryN0_in])⟩)
        ⟨0, by rw [hiz_out]; exact Nat.zero_lt_one⟩ = true ↔ A.det = 0 := by
      have h1 : isZeroCheck.eval
          (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by dsimp only [isZeroCheck]; rw [composeCircuit_numInputs, hentryN0_in])⟩)
          ⟨0, by rw [hiz_out]; exact Nat.zero_lt_one⟩ =
          (isZeroCircuit bProd).eval (fun u => entryVec ⟨u.1, Nat.lt_of_lt_of_eq u.2 (isZeroCircuit_numInputs bProd)⟩) ⟨0, by simp⟩ := by
        dsimp only [isZeroCheck]
        refine (composeCircuit_eval entryN0 (isZeroCircuit bProd) _ _ _).trans ?_
        refine arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => ?_) _ _ rfl
        dsimp only [entryVec]; exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
      rw [h1, isZeroCircuit_eval, ← bitsToInt_eq_zero_iff hbProd1 entryVec, hentry_eq]
      have hsign_nz : ((-1 : ℤ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      simp [mul_eq_zero, hsign_nz]
    have hfin_eval : (berkowitzDetNeZeroCircuit n b).eval
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (berkowitzDetNeZeroCircuit_numInputs n b)⟩)
        ⟨0, by simp⟩ =
        (bitwiseNotCircuit 1).eval (fun u => isZeroCheck.eval
          (fun v => x ⟨v.1, Nat.lt_of_lt_of_eq v.2 (by dsimp only [isZeroCheck]; rw [composeCircuit_numInputs, hentryN0_in])⟩)
          ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by rw [bitwiseNotCircuit_numInputs]; exact hiz_out.symm)⟩)
          ⟨0, by simp⟩ := by
      have hC : berkowitzDetNeZeroCircuit n b = composeCircuit isZeroCheck (bitwiseNotCircuit 1)
          (fun u => Sum.inr ⟨u.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq u.2 (bitwiseNotCircuit_numInputs 1)) hiz_out.symm⟩) := by
        dsimp only [berkowitzDetNeZeroCircuit]; exact dif_neg hn0
      refine (arithmeticCircuit_eval_congr hC _ _ (fun _ _ _ => rfl) _ ⟨0, by rw [composeCircuit_numOutputs, bitwiseNotCircuit_numOutputs]; decide⟩ rfl).trans ?_
      refine (composeCircuit_eval isZeroCheck (bitwiseNotCircuit 1) _ _ _).trans ?_
      exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ =>
        arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl) _ _ rfl
    rw [hfin_eval, bitwiseNotCircuit_eval 1 _ ⟨0, by simp⟩]
    simp only [Bool.not_eq_true', ne_eq]
    constructor
    · intro hf h0; have ht := hiz_eval.mpr h0; rw [hf] at ht; contradiction
    · intro hne; cases hz : isZeroCheck.eval _ _ with
      | false => rfl
      | true => exact absurd (hiz_eval.mp hz) hne

lemma berkowitzDetNeZeroCircuit_size :
    ∃ p : Polynomial ℕ, ∀ n b, (berkowitzDetNeZeroCircuit n b).size ≤ p.eval (n + b) := by
  obtain ⟨pstep, hpstep⟩ := berkowitzStepMatCircuit_size
  obtain ⟨pmm, hpmm⟩ := intMatMulTrunc_size
  let S : Polynomial ℕ := Polynomial.X
  let BP : Polynomial ℕ := (S + Polynomial.C 4) ^ 4
  let PM : Polynomial ℕ := (S + 1) ^ 2 * BP
  refine ⟨S * (pstep + 1) + (Polynomial.C 2 * S * (pmm.comp (Polynomial.C 5 * S + Polynomial.C 2 * BP + Polynomial.C 3) + 1) + Polynomial.C 2 * PM) +
      PM + (Polynomial.C 4 * (BP + 1) + Polynomial.C 2) + Polynomial.C 4, fun n b => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0; dsimp only [berkowitzDetNeZeroCircuit]; rw [dif_pos rfl, constCircuit_size]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_comp,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, S, BP, PM]
    omega
  · have hbProd : bkzBProd n b ≤ BP.eval (n + b) := by
      simp only [BP, S, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      exact bkz_BProd_le_poly n b
    have hPM : (n + 1) * (n + 1) * bkzBProd n b ≤ PM.eval (n + b) := by
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, PM, BP, S, Polynomial.eval_C]
      exact Nat.mul_le_mul (by nlinarith) (bkz_BProd_le_poly n b)
    have hS : n + 1 + (n + 1) + (n + 1) + bkzBProd n b + bkzBProd n b ≤
        (Polynomial.C 5 * S + Polynomial.C 2 * BP + Polynomial.C 3).eval (n + b) := by
      have hbp := bkz_BProd_le_poly n b
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, S, BP]
      omega
    have hmm := le_trans (hpmm (n + 1) (n + 1) (n + 1) (bkzBProd n b) (bkzBProd n b)) (nat_poly_eval_mono pmm hS)
    have hsteps := shareParArrayCircuit_size_le (n * n * b) ((n + 1) * (n + 1) * bkzBProd n b) n
      (berkowitzStepMatCircuit n b hn0)
      (fun k => berkowitzStepMatCircuit_numInputs n b hn0 k)
      (fun k => berkowitzStepMatCircuit_numOutputs n b hn0 k)
      (pstep.eval (n + b)) (fun k => hpstep n b hn0 k)
    have htree := binaryTreeCombineCircuit_size n ((n + 1) * (n + 1) * bkzBProd n b)
      (intMatMulTrunc (n + 1) (n + 1) (n + 1) (bkzBProd n b) (bkzBProd n b))
      (by rw [intMatMulTrunc_numInputs]; ring)
      (intMatMulTrunc_numOutputs (n + 1) (n + 1) (n + 1) (bkzBProd n b) (bkzBProd n b))
      (fun idx => decide (idx.1 / bkzBProd n b / (n + 1) = idx.1 / bkzBProd n b % (n + 1) ∧ idx.1 % bkzBProd n b = 0))
    have hisZ := isZeroCircuit_size (bkzBProd n b)
    dsimp only [berkowitzDetNeZeroCircuit]
    rw [dif_neg hn0, composeCircuit_size, composeCircuit_size, composeCircuit_size,
      composeCircuit_size, wirePermCircuit_size, bitwiseNotCircuit_size]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_comp,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, S, BP, PM] at *
    have hmax : max (intMatMulTrunc (n + 1) (n + 1) (n + 1) (bkzBProd n b) (bkzBProd n b)).size 1 ≤
        pmm.eval (5 * (n + b) + 2 * (n + b + 4) ^ 4 + 3) + 1 := max_le (Nat.le_succ_of_le hmm) (by omega)
    have htree2 : 2 * n * max (intMatMulTrunc (n + 1) (n + 1) (n + 1) (bkzBProd n b) (bkzBProd n b)).size 1 ≤
        2 * (n + b) * (pmm.eval (5 * (n + b) + 2 * (n + b + 4) ^ 4 + 3) + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) hmax
    have hsteps2 : n * (pstep.eval (n + b) + 1) ≤ (n + b) * (pstep.eval (n + b) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hg_le_e : bkzBProd n b ≤ (n + 1) * (n + 1) * bkzBProd n b := Nat.le_mul_of_pos_left _ (by positivity)
    omega

lemma berkowitzDetNeZeroCircuit_circuitDepth :
    ∃ c : ℕ, ∀ n b, (berkowitzDetNeZeroCircuit n b).circuitDepth ≤
      c * (Nat.log 2 (n * b + n + 2)) ^ 2 := by
  obtain ⟨cstep, hcstep⟩ := berkowitzStepMatCircuit_circuitDepth
  obtain ⟨cmm, hcmm⟩ := intMatMulTrunc_circuitDepth
  refine ⟨cstep + 32 * cmm + 64, fun n b => ?_⟩
  by_cases hn0 : n = 0
  · subst hn0; dsimp only [berkowitzDetNeZeroCircuit]; rw [dif_pos rfl, constCircuit_circuitDepth]; exact Nat.zero_le _
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hlog1 : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by norm_num) (by omega)
    have hlog2 : 1 ≤ Nat.log 2 (n * b + n + 2) := Nat.log_pos (by norm_num) (by omega)
    have hlog_n : Nat.log 2 (n + 2) ≤ Nat.log 2 (n * b + n + 2) := Nat.log_mono_right (by omega)
    have hlog_n1 : Nat.log 2 (n + 1) + 1 ≤ 2 * Nat.log 2 (n * b + n + 2) := by
      have : Nat.log 2 (n + 1) ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
      omega
    have hlog_bp : Nat.log 2 (n + 1 + bkzBProd n b + 2) ≤ 8 * Nat.log 2 (n * b + n + 2) := bkz_log_BProd_le hn1 b
    have hlog_bp1 : Nat.log 2 (bkzBProd n b + 1) ≤ 8 * Nat.log 2 (n * b + n + 2) :=
      le_trans (Nat.log_mono_right (by omega)) hlog_bp
    have hsteps : (shareParArrayCircuit (n * n * b) ((n + 1) * (n + 1) * bkzBProd n b) n
        (berkowitzStepMatCircuit n b hn0)
        (fun k => berkowitzStepMatCircuit_numInputs n b hn0 k)
        (fun k => berkowitzStepMatCircuit_numOutputs n b hn0 k)).circuitDepth ≤
        cstep * (Nat.log 2 (n * b + n + 2)) ^ 2 :=
      shareParArrayCircuit_circuitDepth_le _ _ n _ _ _ _ fun k =>
        le_trans (le_trans (hcstep n b hn0 k) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlog_n)))
          (le_of_eq (by ring))
    have htree : (binaryTreeCombineCircuit n ((n + 1) * (n + 1) * bkzBProd n b)
        (intMatMulTrunc (n + 1) (n + 1) (n + 1) (bkzBProd n b) (bkzBProd n b))
        (by rw [intMatMulTrunc_numInputs]; ring)
        (intMatMulTrunc_numOutputs (n + 1) (n + 1) (n + 1) (bkzBProd n b) (bkzBProd n b))
        (fun idx => decide (idx.1 / bkzBProd n b / (n + 1) = idx.1 / bkzBProd n b % (n + 1) ∧ idx.1 % bkzBProd n b = 0))).circuitDepth ≤
        2 * Nat.log 2 (n * b + n + 2) * (8 * cmm * Nat.log 2 (n * b + n + 2) + 1) + 1 := by
      refine le_trans (binaryTreeCombineCircuit_circuitDepth _ _ _ _ _ _) ?_
      refine Nat.add_le_add_right (Nat.mul_le_mul hlog_n1 ?_) 1
      have hmm := hcmm (n + 1) (n + 1) (n + 1) (bkzBProd n b) (bkzBProd n b)
      have hmm2 : (intMatMulTrunc (n + 1) (n + 1) (n + 1) (bkzBProd n b) (bkzBProd n b)).circuitDepth ≤
          8 * cmm * Nat.log 2 (n * b + n + 2) :=
        le_trans hmm (by nlinarith [hlog_bp])
      omega
    have hisZ := isZeroCircuit_circuitDepth (bkzBProd n b)
    have hnot := bitwiseNotCircuit_circuitDepth 1
    dsimp only [berkowitzDetNeZeroCircuit]
    rw [dif_neg hn0]
    refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    refine le_trans (Nat.add_le_add (Nat.add_le_add_right (composeCircuit_circuitDepth_le _ _ _) 1) hnot) ?_
    refine le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (composeCircuit_circuitDepth_le _ _ _) 1) hisZ) 1) (le_refl _)) ?_
    rw [wirePermCircuit_circuitDepth]
    have hprod_d : ∀ w, (composeCircuit
        (shareParArrayCircuit (n * n * b) ((n + 1) * (n + 1) * bkzBProd n b) n
          (berkowitzStepMatCircuit n b hn0)
          (fun k => berkowitzStepMatCircuit_numInputs n b hn0 k)
          (fun k => berkowitzStepMatCircuit_numOutputs n b hn0 k))
        (binaryTreeCombineCircuit n ((n + 1) * (n + 1) * bkzBProd n b)
          (intMatMulTrunc (n + 1) (n + 1) (n + 1) (bkzBProd n b) (bkzBProd n b))
          (by rw [intMatMulTrunc_numInputs]; ring)
          (intMatMulTrunc_numOutputs (n + 1) (n + 1) (n + 1) (bkzBProd n b) (bkzBProd n b))
          (fun idx => decide (idx.1 / bkzBProd n b / (n + 1) = idx.1 / bkzBProd n b % (n + 1) ∧ idx.1 % bkzBProd n b = 0)))
        w).circuitDepth ≤
        cstep * (Nat.log 2 (n * b + n + 2)) ^ 2 + 1 +
          (2 * Nat.log 2 (n * b + n + 2) * (8 * cmm * Nat.log 2 (n * b + n + 2) + 1) + 1) :=
      fun w => le_trans (composeCircuit_circuitDepth_le _ _ w) (Nat.add_le_add (Nat.add_le_add_right hsteps 1) htree)
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (hprod_d _) 1) 0) 1) (Nat.log 2 (bkzBProd n b + 1) + 4)) 1) 1) ?_
    have hlsq : Nat.log 2 (n * b + n + 2) ≤ (Nat.log 2 (n * b + n + 2)) ^ 2 := by
      calc Nat.log 2 (n * b + n + 2) = Nat.log 2 (n * b + n + 2) * 1 := by ring
        _ ≤ Nat.log 2 (n * b + n + 2) * Nat.log 2 (n * b + n + 2) := Nat.mul_le_mul_left _ hlog2
        _ = (Nat.log 2 (n * b + n + 2)) ^ 2 := by ring
    have h1sq : 1 ≤ (Nat.log 2 (n * b + n + 2)) ^ 2 := Nat.pow_le_pow_left hlog2 2
    have hcmm_sq : 0 ≤ cmm * (Nat.log 2 (n * b + n + 2)) ^ 2 := Nat.zero_le _
    have hexp : (cstep + 32 * cmm + 64) * (Nat.log 2 (n * b + n + 2)) ^ 2 =
        cstep * (Nat.log 2 (n * b + n + 2)) ^ 2 + 32 * (cmm * (Nat.log 2 (n * b + n + 2)) ^ 2) +
          64 * (Nat.log 2 (n * b + n + 2)) ^ 2 := by ring
    have htree_sq : 2 * Nat.log 2 (n * b + n + 2) * (8 * cmm * Nat.log 2 (n * b + n + 2) + 1) + 1 =
        16 * (cmm * (Nat.log 2 (n * b + n + 2)) ^ 2) + 2 * Nat.log 2 (n * b + n + 2) + 1 := by ring
    rw [hexp, htree_sq]
    linarith only [hlog_bp1, hlsq, h1sq, hcmm_sq]

private lemma bkzStepMatWrap_hasParamDirectGen_aux :
    HasParamDirectCircuitGen 2 (fun n a => bkzStepMatWrap n (a 0) (a 1)) := by
  let cl := isLogspaceComputableFn_closure
  let nFn : ℕ → (Fin 2 → ℕ) → ℕ := fun n _ => n
  let bFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a 0
  let kFn : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a 1
  have hnFn : IsLogspaceComputableFn 2 nFn := cl.2.2.1 2
  have hbFn : IsLogspaceComputableFn 2 bFn := cl.2.1 2 0
  have hkFn : IsLogspaceComputableFn 2 kFn := cl.2.1 2 1
  let kCapped : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => kFn n a - (kFn n a - (nFn n a - 1))
  have hkCapped : IsLogspaceComputableFn 2 kCapped :=
    cl.2.2.2.2.1 2 _ _ hkFn (cl.2.2.2.2.1 2 _ _ hkFn (cl.2.2.2.2.1 2 _ _ hnFn (cl.1 2 1)))
  let bMatFn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => bkzBMat n (a 0)
  let bProdFn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => bkzBProd n (a 0)
  have hbMatFn : IsLogspaceComputableFn 2 bMatFn :=
    cl.2.2.2.1 2 _ _ (cl.2.2.2.2.2.1 2 _ _ hnFn
      (cl.2.2.2.1 2 _ _ (cl.2.2.2.1 2 _ _ hbFn
        (cl.2.2.2.2.2.2.2.2.1 2 _ (cl.2.2.2.1 2 _ _ hnFn (cl.1 2 1)))) (cl.1 2 3))) (cl.1 2 2)
  have hbProdFn : IsLogspaceComputableFn 2 bProdFn :=
    cl.2.2.2.1 2 _ _ (cl.2.2.2.1 2 _ _ (cl.2.2.2.2.2.1 2 _ _ (cl.2.2.2.1 2 _ _ hnFn (cl.1 2 1)) hbMatFn)
      (cl.2.2.2.2.2.1 2 _ _ hnFn (cl.2.2.2.1 2 _ _
        (cl.2.2.2.2.2.2.2.2.1 2 _ (cl.2.2.2.1 2 _ _ hnFn (cl.1 2 2))) (cl.1 2 2)))) (cl.1 2 4)
  let inBits : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => n * n * a 0
  let prodMatBits : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => (n + 1) * (n + 1) * bProdFn n a
  have hinBits : IsLogspaceComputableFn 2 inBits :=
    cl.2.2.2.2.2.1 2 _ _ (cl.2.2.2.2.2.1 2 _ _ hnFn hnFn) hbFn
  have hprodMatBits : IsLogspaceComputableFn 2 prodMatBits :=
    cl.2.2.2.2.2.1 2 _ _ (cl.2.2.2.2.2.1 2 _ _ (cl.2.2.2.1 2 _ _ hnFn (cl.1 2 1))
      (cl.2.2.2.1 2 _ _ hnFn (cl.1 2 1))) hbProdFn
  let apC : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a => bkzAPowsWrap n (a 0) (a 1)
  have hapC : HasParamDirectCircuitGen 2 apC := bkzAPowsWrap_hasParamDirectGen
  let apOutSafe : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => if n = 0 then 1 else (apC n a).numOutputs
  let apSafe : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    if n = 0 then constCircuit (inBits n a) 1 (fun _ => false) else apC n a
  have hapSafe : HasParamDirectCircuitGen 2 apSafe :=
    hasParamDirectCircuitGen_ite nFn (fun n a => constCircuit (inBits n a) 1 (fun _ => false)) apC
      hnFn (constCircuit_hasParamDirectGen inBits (fun _ _ => 1) _ hinBits (cl.1 2 1)
        (isLogspaceComputableFn_congr (fun _ _ => by simp) (cl.1 3 0))) hapC
  let negWire : ∀ n (a : Fin 2 → ℕ), Fin (negTwosCircuit (bMatFn n a)).numInputs → Fin (apSafe n a).numOutputs := fun n a bit =>
    have hbit : bit.1 < bMatFn n a := Nat.lt_of_lt_of_eq bit.2 (negTwosCircuit_numInputs _)
    if hn0 : n = 0 then ⟨0, by dsimp only [apSafe]; rw [if_pos hn0, constCircuit_numOutputs]; exact Nat.zero_lt_one⟩
    else
      let k' : Fin n := ⟨kCapped n a, by dsimp only [kCapped, kFn, nFn]; omega⟩
      ⟨(k'.1 * n + k'.1) * bMatFn n a + bit.1, by
        have h1 : (k'.1 * n + k'.1) * bMatFn n a + bit.1 < n * n * bMatFn n a + n * (n * n * bMatFn n a) :=
          Nat.lt_of_lt_of_le (mul_add_lt_mul_left (mul_add_lt_mul_left k'.2 k'.2) hbit) (Nat.le_add_right _ _)
        dsimp only [apSafe, apC, bkzAPowsWrap]; rw [if_neg hn0, dif_neg hn0, berkowitzAPowsCircuit_numOutputs]; exact h1⟩
  let negDiagC : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (apSafe n a) (negTwosCircuit (bMatFn n a)) (fun i => Sum.inr (negWire n a i))
  have hnegDiagC : HasParamDirectCircuitGen 2 negDiagC := by
    refine composeCircuit_inr_wire_loc apSafe (fun n a => negTwosCircuit (bMatFn n a)) negWire
      hapSafe (negTwosCircuit_hasParamDirectGen_param bMatFn hbMatFn) ?_
    let n3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n _ => n
    let k3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => kCapped n (fun i => q i.castSucc)
    let bMat3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => bMatFn n (fun i => q i.castSucc)
    have hk3 : IsLogspaceComputableFn 3 k3 := isLogspaceComputableFn_weakenLast hkCapped
    have hbMat3 : IsLogspaceComputableFn 3 bMat3 := isLogspaceComputableFn_weakenLast hbMatFn
    let bit3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ q => q (Fin.last 2)
    have hn3 : IsLogspaceComputableFn 3 n3 := cl.2.2.1 3
    have hbit3 : IsLogspaceComputableFn 3 bit3 := cl.2.1 3 (Fin.last 2)
    have hbr : IsLogspaceComputableFn 3 fun n q => (k3 n q * n3 n q + k3 n q) * bMat3 n q + bit3 n q :=
      cl.2.2.2.1 3 _ _ (cl.2.2.2.2.2.1 3 _ _
        (cl.2.2.2.1 3 _ _ (cl.2.2.2.2.2.1 3 _ _ hk3 hn3) hk3) hbMat3) hbit3
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (ifLtI_loc hbit3 hbMat3 (ifEqI_loc hn3 (cl.1 3 0) (cl.1 3 0) hbr) (cl.1 3 0))
    dsimp only [negWire, n3, k3, bMat3, bit3, bMatFn]
    by_cases hlt : q (Fin.last 2) < bkzBMat n ((fun i : Fin 2 => q i.castSucc) 0)
    · have hlt' : q (Fin.last 2) < (negTwosCircuit (bkzBMat n ((fun i : Fin 2 => q i.castSucc) 0))).numInputs := hlt
      rw [dif_pos hlt', if_pos hlt]
      by_cases hn0 : n = 0
      · rw [dif_pos hn0]; dsimp only; rw [if_pos hn0]
      · rw [dif_neg hn0]; dsimp only; rw [if_neg hn0]
    · have hlt' : ¬ q (Fin.last 2) < (negTwosCircuit (bkzBMat n ((fun i : Fin 2 => q i.castSucc) 0))).numInputs := hlt
      rw [dif_neg hlt', if_neg hlt]
  let negExtPerm : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    wirePermCircuit (bMatFn n a) (bProdFn n a) fun bit =>
      if hbit : bit.1 < bMatFn n a then ⟨bit.1, hbit⟩ else ⟨bMatFn n a - 1, Nat.sub_lt (by dsimp only [bMatFn, bkzBMat]; omega) Nat.zero_lt_one⟩
  have hnegExtPerm : HasParamDirectCircuitGen 2 negExtPerm := by
    refine wirePermCircuit_hasParamDirectGen bMatFn bProdFn _ hbMatFn hbProdFn ?_
    let bMat3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => bMatFn n (fun i => q i.castSucc)
    let bProd3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => bProdFn n (fun i => q i.castSucc)
    have hbMat3 : IsLogspaceComputableFn 3 bMat3 := isLogspaceComputableFn_weakenLast hbMatFn
    have hbProd3 : IsLogspaceComputableFn 3 bProd3 := isLogspaceComputableFn_weakenLast hbProdFn
    let bit3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ q => q (Fin.last 2)
    have hbit3 : IsLogspaceComputableFn 3 bit3 := cl.2.1 3 (Fin.last 2)
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (ifLtI_loc hbit3 hbProd3
        (ifLtI_loc hbit3 hbMat3 hbit3 (cl.2.2.2.2.1 3 _ _ hbMat3 (cl.1 3 1)))
        (cl.1 3 0))
    dsimp only [bMat3, bProd3, bit3, bMatFn, bProdFn]
    split_ifs <;> rfl
  let negDiagExtC : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (negDiagC n a) (negExtPerm n a) (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < bMatFn n a := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
      dsimp only [negDiagC]; rw [composeCircuit_numOutputs, negTwosCircuit_numOutputs]; exact hi⟩)
  have hnegDiagExtC : HasParamDirectCircuitGen 2 negDiagExtC :=
    composeCircuit_inr_id_loc negDiagC negExtPerm hnegDiagC hnegExtPerm (fun n a i => by
      dsimp only [negDiagC]; rw [composeCircuit_numOutputs, negTwosCircuit_numOutputs]
      exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _))
  let allDotsC : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    shareParArrayCircuit (inBits n a) (bProdFn n a) n (fun t => bkzDotTWrap n (a 0) (a 1) t.1)
      (fun t => by dsimp only [bkzDotTWrap]; split_ifs <;> simp [inBits])
      (fun t => by dsimp only [bkzDotTWrap]; split_ifs <;> simp [bProdFn])
  have hallDotsC : HasParamDirectCircuitGen 2 allDotsC :=
    shareParArrayCircuit_preserve_paramDirectGen inBits bProdFn nFn (fun n q => bkzDotTWrap n (q 0) (q 1) (q 2))
      hinBits hbProdFn hnFn bkzDotTWrap_hasParamDirectGen
      (fun n a t => by dsimp only [bkzDotTWrap]; split_ifs <;> simp [inBits])
      (fun n a t => by dsimp only [bkzDotTWrap]; split_ifs <;> simp [bProdFn])
  let bundleC : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    shareParCircuit (negDiagExtC n a) (allDotsC n a) (by
      dsimp only [negDiagExtC, negDiagC, apSafe, apC, bkzAPowsWrap, allDotsC]
      rw [composeCircuit_numInputs, composeCircuit_numInputs, shareParArrayCircuit_numInputs]
      split_ifs <;> simp [inBits])
  have hbundleC : HasParamDirectCircuitGen 2 bundleC :=
    shareParCircuit_preserve_paramDirectGen negDiagExtC allDotsC (fun n a => by
      dsimp only [negDiagExtC, negDiagC, apSafe, apC, bkzAPowsWrap, allDotsC]
      rw [composeCircuit_numInputs, composeCircuit_numInputs, shareParArrayCircuit_numInputs]
      split_ifs <;> simp [inBits]) hnegDiagExtC hallDotsC
  let constPairC : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    shareParCircuit (constCircuit (inBits n a) (bProdFn n a) (fun _ => false))
      (constCircuit (inBits n a) (bProdFn n a) (fun bit => decide (bit.1 = 0)))
      (by rw [constCircuit_numInputs, constCircuit_numInputs])
  have hconstPairC : HasParamDirectCircuitGen 2 constPairC :=
    shareParCircuit_preserve_paramDirectGen _ _ (fun _ _ => by rw [constCircuit_numInputs, constCircuit_numInputs])
      (constCircuit_hasParamDirectGen inBits bProdFn _ hinBits hbProdFn
        (isLogspaceComputableFn_congr (fun _ _ => by simp) (cl.1 3 0)))
      (constCircuit_hasParamDirectGen inBits bProdFn _ hinBits hbProdFn (by
        refine isLogspaceComputableFn_congr (fun n q => ?_)
          (ifLtI_loc (cl.2.1 3 (Fin.last 2)) (isLogspaceComputableFn_weakenLast hbProdFn)
            (ifEqI_loc (cl.2.1 3 (Fin.last 2)) (cl.1 3 0) (cl.1 3 1) (cl.1 3 0)) (cl.1 3 0))
        dsimp only
        by_cases hlt : q (Fin.last 2) < bProdFn n fun i => q i.castSucc
        · rw [dif_pos hlt, if_pos hlt]; simp
        · rw [dif_neg hlt, if_neg hlt]))
  let withConstsC : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    shareParCircuit (bundleC n a) (constPairC n a) (by
      dsimp only [bundleC, negDiagExtC, negDiagC, constPairC]
      rw [shareParCircuit_numInputs, composeCircuit_numInputs, composeCircuit_numInputs,
        shareParCircuit_numInputs, constCircuit_numInputs]
      dsimp only [apSafe, apC, bkzAPowsWrap]
      split_ifs <;> simp [inBits])
  have hwithConstsC : HasParamDirectCircuitGen 2 withConstsC :=
    shareParCircuit_preserve_paramDirectGen bundleC constPairC (fun n a => by
      dsimp only [bundleC, negDiagExtC, negDiagC, constPairC]
      rw [shareParCircuit_numInputs, composeCircuit_numInputs, composeCircuit_numInputs,
        shareParCircuit_numInputs, constCircuit_numInputs]
      dsimp only [apSafe, apC, bkzAPowsWrap]
      split_ifs <;> simp [inBits]) hbundleC hconstPairC
  let wcOutFn : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => bProdFn n a + n * bProdFn n a + (bProdFn n a + bProdFn n a)
  have hwcOutFn : IsLogspaceComputableFn 2 wcOutFn :=
    cl.2.2.2.1 2 _ _ (cl.2.2.2.1 2 _ _ hbProdFn (cl.2.2.2.2.2.1 2 _ _ hnFn hbProdFn))
      (cl.2.2.2.1 2 _ _ hbProdFn hbProdFn)
  let outPermMap : (n : ℕ) → (a : Fin 2 → ℕ) → Fin (prodMatBits n a) → Fin (wcOutFn n a) := fun n a idx =>
    let bp := bProdFn n a
    let cell := idx.1 / bp; let bit := idx.1 % bp
    have hbit : bit < bp := Nat.mod_lt _ (by dsimp only [bp, bProdFn, bkzBProd]; omega)
    let i := cell / (n + 1); let j := cell % (n + 1)
    if hn0 : n = 0 then ⟨bp + n * bp + bit, by dsimp only [wcOutFn, bp]; omega⟩
    else if i ≤ n - kCapped n a ∧ j < n - kCapped n a ∧ j ≤ i then
      if i = j then ⟨bp + n * bp + bp + bit, by dsimp only [wcOutFn, bp]; omega⟩
      else if i = j + 1 then ⟨bit, by dsimp only [wcOutFn, bp]; omega⟩
      else
        let t := min (i - j - 2) (n - 1)
        have ht : t < n := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.zero_lt_one)
        ⟨bp + t * bp + bit, by have htb := mul_add_lt_mul_left ht hbit; dsimp only [wcOutFn, bp] at htb ⊢; omega⟩
    else ⟨bp + n * bp + bit, by dsimp only [wcOutFn, bp]; omega⟩
  have houtPerm : HasParamDirectCircuitGen 2 (fun n a => wirePermCircuit (wcOutFn n a) (prodMatBits n a) (outPermMap n a)) := by
    refine wirePermCircuit_hasParamDirectGen wcOutFn prodMatBits outPermMap hwcOutFn hprodMatBits ?_
    let n3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n _ => n
    let k3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => kCapped n (fun i => q i.castSucc)
    let bp3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => bProdFn n (fun i => q i.castSucc)
    have hk3 : IsLogspaceComputableFn 3 k3 := isLogspaceComputableFn_weakenLast hkCapped
    have hbp3 : IsLogspaceComputableFn 3 bp3 := isLogspaceComputableFn_weakenLast hbProdFn
    let idx3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ q => q (Fin.last 2)
    have hn3 : IsLogspaceComputableFn 3 n3 := cl.2.2.1 3
    have hidx3 : IsLogspaceComputableFn 3 idx3 := cl.2.1 3 (Fin.last 2)
    let cell3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => if bp3 n q = 0 then 0 else idx3 n q / bp3 n q
    let bit3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => if bp3 n q = 0 then 0 else idx3 n q % bp3 n q
    let np1_3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => n3 n q + 1
    let i3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => cell3 n q / np1_3 n q
    let j3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => cell3 n q % np1_3 n q
    have hcell3 : IsLogspaceComputableFn 3 cell3 := cl.2.2.2.2.2.2.1 3 _ _ hidx3 hbp3
    have hbit3 : IsLogspaceComputableFn 3 bit3 := cl.2.2.2.2.2.2.2.1 3 _ _ hidx3 hbp3
    have hnp1_3 : IsLogspaceComputableFn 3 np1_3 := cl.2.2.2.1 3 _ _ hn3 (cl.1 3 1)
    have hi3 : IsLogspaceComputableFn 3 i3 := cl.2.2.2.2.2.2.1 3 _ _ hcell3 hnp1_3
    have hj3 : IsLogspaceComputableFn 3 j3 := cl.2.2.2.2.2.2.2.1 3 _ _ hcell3 hnp1_3
    let diffIJ2 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => i3 n q - j3 n q - 2
    let nm1_3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => n3 n q - 1
    let t3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => diffIJ2 n q - (diffIJ2 n q - nm1_3 n q)
    have ht3 : IsLogspaceComputableFn 3 t3 :=
      cl.2.2.2.2.1 3 _ _ (cl.2.2.2.2.1 3 _ _ (cl.2.2.2.2.1 3 _ _ hi3 hj3) (cl.1 3 2))
        (cl.2.2.2.2.1 3 _ _ (cl.2.2.2.2.1 3 _ _ (cl.2.2.2.2.1 3 _ _ hi3 hj3) (cl.1 3 2))
          (cl.2.2.2.2.1 3 _ _ hn3 (cl.1 3 1)))
    have hbrOne : IsLogspaceComputableFn 3 fun n q => bp3 n q + n3 n q * bp3 n q + bp3 n q + bit3 n q :=
      cl.2.2.2.1 3 _ _ (cl.2.2.2.1 3 _ _ (cl.2.2.2.1 3 _ _ hbp3 (cl.2.2.2.2.2.1 3 _ _ hn3 hbp3)) hbp3) hbit3
    have hbrDot : IsLogspaceComputableFn 3 fun n q => bp3 n q + t3 n q * bp3 n q + bit3 n q :=
      cl.2.2.2.1 3 _ _ (cl.2.2.2.1 3 _ _ hbp3 (cl.2.2.2.2.2.1 3 _ _ ht3 hbp3)) hbit3
    have hbrZero : IsLogspaceComputableFn 3 fun n q => bp3 n q + n3 n q * bp3 n q + bit3 n q :=
      cl.2.2.2.1 3 _ _ (cl.2.2.2.1 3 _ _ hbp3 (cl.2.2.2.2.2.1 3 _ _ hn3 hbp3)) hbit3
    let lim3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n q => n3 n q - k3 n q
    have hlim3 : IsLogspaceComputableFn 3 lim3 := cl.2.2.2.2.1 3 _ _ hn3 hk3
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (ifLtI_loc hidx3 (isLogspaceComputableFn_weakenLast hprodMatBits)
        (ifEqI_loc hn3 (cl.1 3 0) hbrZero
          (ifLeI_loc hi3 hlim3
            (ifLtI_loc hj3 hlim3
              (ifLeI_loc hj3 hi3
                (ifEqI_loc hi3 hj3 hbrOne (ifEqI_loc hi3 (cl.2.2.2.1 3 _ _ hj3 (cl.1 3 1)) hbit3 hbrDot))
                hbrZero)
              hbrZero)
            hbrZero))
        (cl.1 3 0))
    dsimp only [outPermMap, prodMatBits, bp3, bProdFn, n3, k3, idx3, cell3, bit3, np1_3, i3, j3, t3, diffIJ2, nm1_3, lim3]
    by_cases hlt : q (Fin.last 2) < (n + 1) * (n + 1) * bkzBProd n ((fun i : Fin 2 => q i.castSucc) 0)
    · rw [dif_pos hlt, if_pos hlt]
      have hbp0 : bkzBProd n ((fun i : Fin 2 => q i.castSucc) 0) ≠ 0 := by dsimp only [bkzBProd]; omega
      simp only [hbp0, ↓reduceIte]
      by_cases hn0 : n = 0
      · rw [dif_pos hn0, if_pos hn0]
      · rw [dif_neg hn0, if_neg hn0]
        have ht_eq : (q (Fin.last 2) / bkzBProd n (q (Fin.castSucc 0)) / (n + 1) -
            q (Fin.last 2) / bkzBProd n (q (Fin.castSucc 0)) % (n + 1) - 2) -
            ((q (Fin.last 2) / bkzBProd n (q (Fin.castSucc 0)) / (n + 1) -
              q (Fin.last 2) / bkzBProd n (q (Fin.castSucc 0)) % (n + 1) - 2) - (n - 1)) =
            min (q (Fin.last 2) / bkzBProd n (q (Fin.castSucc 0)) / (n + 1) -
              q (Fin.last 2) / bkzBProd n (q (Fin.castSucc 0)) % (n + 1) - 2) (n - 1) := by omega
        simp only [apply_ite Fin.val]
        by_cases h1 : q (Fin.last 2) / bkzBProd n (q (Fin.castSucc 0)) / (n + 1) ≤
            n - kCapped n (fun i => q i.castSucc)
        · by_cases h2 : q (Fin.last 2) / bkzBProd n (q (Fin.castSucc 0)) % (n + 1) <
              n - kCapped n (fun i => q i.castSucc)
          · by_cases h3 : q (Fin.last 2) / bkzBProd n (q (Fin.castSucc 0)) % (n + 1) ≤
                q (Fin.last 2) / bkzBProd n (q (Fin.castSucc 0)) / (n + 1)
            · simp only [h1, h2, h3, and_self, ↓reduceIte]
              split_ifs <;> simp_all
            · simp only [h1, h2, h3, and_false, ↓reduceIte]
          · simp only [h1, h2, false_and, and_false, ↓reduceIte]
        · simp only [h1, false_and, ↓reduceIte]
    · rw [dif_neg hlt, if_neg hlt]
  let bodyC : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (withConstsC n a) (wirePermCircuit (wcOutFn n a) (prodMatBits n a) (outPermMap n a))
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < wcOutFn n a := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
        dsimp only [withConstsC, bundleC, constPairC, negDiagExtC, negDiagC, allDotsC, wcOutFn]
        rw [shareParCircuit_numOutputs, shareParCircuit_numOutputs, shareParCircuit_numOutputs,
          composeCircuit_numOutputs, wirePermCircuit_numOutputs, shareParArrayCircuit_numOutputs,
          constCircuit_numOutputs, constCircuit_numOutputs]
        exact hi⟩)
  have hbodyC : HasParamDirectCircuitGen 2 bodyC :=
    composeCircuit_inr_id_loc withConstsC _ hwithConstsC houtPerm (fun n a i => by
      dsimp only [withConstsC, bundleC, constPairC, negDiagExtC, negDiagC, allDotsC, wcOutFn]
      rw [shareParCircuit_numOutputs, shareParCircuit_numOutputs, shareParCircuit_numOutputs,
        composeCircuit_numOutputs, wirePermCircuit_numOutputs, shareParArrayCircuit_numOutputs,
        constCircuit_numOutputs, constCircuit_numOutputs]
      exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _))
  let dummyC : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    constCircuit (inBits n a) (prodMatBits n a) (fun _ => false)
  have hdummyC : HasParamDirectCircuitGen 2 dummyC :=
    constCircuit_hasParamDirectGen inBits prodMatBits _ hinBits hprodMatBits
      (isLogspaceComputableFn_congr (fun _ _ => by simp) (cl.1 3 0))
  have hite := hasParamDirectCircuitGen_ite nFn dummyC bodyC hnFn hdummyC hbodyC
  refine hasParamDirectCircuitGen_congr_loc (fun n a => ?_) hite
  dsimp only [bkzStepMatWrap]
  by_cases hn0 : n = 0
  · rw [if_pos hn0, dif_pos hn0]
  · rw [if_neg hn0, dif_neg hn0]
    dsimp only [berkowitzStepMatCircuit, bodyC, withConstsC, constPairC, bundleC, allDotsC,
      negDiagExtC, negExtPerm, negDiagC, apSafe, apC]
    have hap_eq : bkzAPowsWrap n (a 0) (a 1) = berkowitzAPowsCircuit n (a 0) hn0
        ⟨min (a 1) (n - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.zero_lt_one)⟩ := by
      dsimp only [bkzAPowsWrap]; rw [dif_neg hn0]
    have hk' : kCapped n a = min (a 1) (n - 1) := by dsimp only [kCapped, kFn, nFn]; omega
    have hdots_eq : shareParArrayCircuit (inBits n a) (bProdFn n a) n (fun t => bkzDotTWrap n (a 0) (a 1) t.1)
          (fun t => by dsimp only [bkzDotTWrap]; split_ifs; simp [inBits])
          (fun t => by dsimp only [bkzDotTWrap]; split_ifs; simp [bProdFn]) =
        shareParArrayCircuit (n * n * a 0) (bkzBProd n (a 0)) n
          (berkowitzDotTCircuit n (a 0) hn0 ⟨min (a 1) (n - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.zero_lt_one)⟩)
          (fun t => berkowitzDotTCircuit_numInputs n (a 0) hn0 _ t)
          (fun t => berkowitzDotTCircuit_numOutputs n (a 0) hn0 _ t) :=
      shareParArrayArithmeticCircuit_congr (n * n * a 0) (bkzBProd n (a 0)) n _ _ _ _ _ _ fun t => by
        dsimp only [bkzDotTWrap]; rw [dif_neg hn0]; congr 1; exact Fin.ext (min_eq_left (by omega))
    refine composeArithmeticCircuit_congr_eq ?_ (wirePermCircuit_congr_all ?_ rfl fun idx _ _ => ?_) (fun _ => rfl)
    · refine shareParArithmeticCircuit_congr_eq (shareParArithmeticCircuit_congr_eq ?_ hdots_eq) ?_
      · refine composeArithmeticCircuit_congr_eq ?_ (wirePermArithmeticCircuit_congr rfl fun _ _ _ => rfl) (fun _ => rfl)
        have hapSafe_eq : apSafe n a = berkowitzAPowsCircuit n (a 0) hn0 ⟨min (a 1) (n - 1),
            lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hn0) Nat.zero_lt_one)⟩ := by
          dsimp only [apSafe]; rw [if_neg hn0]; exact hap_eq
        refine composeArithmeticCircuit_congr_eq hapSafe_eq rfl fun bit => ?_
        dsimp only [negWire]; rw [dif_neg hn0]; simp only [hk']; rfl
      · refine shareParArithmeticCircuit_congr_eq ?_ ?_ <;>
          rw [shareParCircuit_numInputs, composeCircuit_numInputs, composeCircuit_numInputs,
            berkowitzAPowsCircuit_numInputs]
    · dsimp only [wcOutFn, bProdFn]
      rw [shareParCircuit_numOutputs, shareParCircuit_numOutputs, composeCircuit_numOutputs,
        wirePermCircuit_numOutputs, shareParArrayCircuit_numOutputs, shareParCircuit_numOutputs,
        constCircuit_numOutputs, constCircuit_numOutputs]
    · dsimp only [outPermMap, bProdFn]; rw [dif_neg hn0]; simp only [hk']; split_ifs <;> rfl

lemma berkowitzDetNeZeroCircuit_hasParamDirectGen :
    HasParamDirectCircuitGen 1 (fun n a => berkowitzDetNeZeroCircuit n (a 0)) := by
  let cl := isLogspaceComputableFn_closure
  let nFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n _ => n
  let bFn : ℕ → (Fin 1 → ℕ) → ℕ := fun _ a => a 0
  have hnFn : IsLogspaceComputableFn 1 nFn := cl.2.2.1 1
  have hbFn : IsLogspaceComputableFn 1 bFn := cl.2.1 1 0
  let bMatFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => bkzBMat n (a 0)
  let bProdFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => bkzBProd n (a 0)
  have hbMatFn : IsLogspaceComputableFn 1 bMatFn :=
    cl.2.2.2.1 1 _ _ (cl.2.2.2.2.2.1 1 _ _ hnFn
      (cl.2.2.2.1 1 _ _ (cl.2.2.2.1 1 _ _ hbFn
        (cl.2.2.2.2.2.2.2.2.1 1 _ (cl.2.2.2.1 1 _ _ hnFn (cl.1 1 1)))) (cl.1 1 3))) (cl.1 1 2)
  have hbProdFn : IsLogspaceComputableFn 1 bProdFn :=
    cl.2.2.2.1 1 _ _ (cl.2.2.2.1 1 _ _ (cl.2.2.2.2.2.1 1 _ _ (cl.2.2.2.1 1 _ _ hnFn (cl.1 1 1)) hbMatFn)
      (cl.2.2.2.2.2.1 1 _ _ hnFn (cl.2.2.2.1 1 _ _
        (cl.2.2.2.2.2.2.2.2.1 1 _ (cl.2.2.2.1 1 _ _ hnFn (cl.1 1 2))) (cl.1 1 2)))) (cl.1 1 4)
  let inBits : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => n * n * a 0
  let prodMatBits : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => (n + 1) * (n + 1) * bProdFn n a
  have hinBits : IsLogspaceComputableFn 1 inBits :=
    cl.2.2.2.2.2.1 1 _ _ (cl.2.2.2.2.2.1 1 _ _ hnFn hnFn) hbFn
  have hprodMatBits : IsLogspaceComputableFn 1 prodMatBits :=
    cl.2.2.2.2.2.1 1 _ _ (cl.2.2.2.2.2.1 1 _ _ (cl.2.2.2.1 1 _ _ hnFn (cl.1 1 1))
      (cl.2.2.2.1 1 _ _ hnFn (cl.1 1 1))) hbProdFn
  let allStepsC : ℕ → (Fin 1 → ℕ) → BoolCircuit := fun n a =>
    shareParArrayCircuit (inBits n a) (prodMatBits n a) n (fun k => bkzStepMatWrap n (a 0) k.1)
      (fun k => by dsimp only [bkzStepMatWrap]; split_ifs <;> simp [inBits])
      (fun k => by dsimp only [bkzStepMatWrap]; split_ifs <;> simp [prodMatBits, bProdFn])
  have hallStepsC : HasParamDirectCircuitGen 1 allStepsC :=
    shareParArrayCircuit_preserve_paramDirectGen inBits prodMatBits nFn (fun n q => bkzStepMatWrap n (q 0) (q 1))
      hinBits hprodMatBits hnFn bkzStepMatWrap_hasParamDirectGen_aux
      (fun n a k => by dsimp only [bkzStepMatWrap]; split_ifs <;> simp [inBits])
      (fun n a k => by dsimp only [bkzStepMatWrap]; split_ifs <;> simp [prodMatBits, bProdFn])
  let mulTruncProdC : ℕ → (Fin 1 → ℕ) → BoolCircuit := fun n a =>
    intMatMulTrunc (n + 1) (n + 1) (n + 1) (bProdFn n a) (bProdFn n a)
  have hmulTruncProdC : HasParamDirectCircuitGen 1 mulTruncProdC :=
    intMatMulTrunc_hasParamDirectGen_param
      (fun n _ => n + 1) (fun n _ => n + 1) (fun n _ => n + 1) bProdFn bProdFn
      (cl.2.2.2.1 1 _ _ hnFn (cl.1 1 1))
      (cl.2.2.2.1 1 _ _ hnFn (cl.1 1 1)) (cl.2.2.2.1 1 _ _ hnFn (cl.1 1 1)) hbProdFn hbProdFn
  let idProdBitsFn : ∀ n (a : Fin 1 → ℕ), Fin (prodMatBits n a) → Bool := fun n a idx =>
    let cell := idx.1 / bProdFn n a; let bit := idx.1 % bProdFn n a
    decide (cell / (n + 1) = cell % (n + 1) ∧ bit = 0)
  let treeC : ℕ → (Fin 1 → ℕ) → BoolCircuit := fun n a =>
    binaryTreeCombineCircuit n (prodMatBits n a) (mulTruncProdC n a)
      (by dsimp only [mulTruncProdC, prodMatBits]; rw [intMatMulTrunc_numInputs]; ring)
      (by dsimp only [mulTruncProdC, prodMatBits]; rw [intMatMulTrunc_numOutputs])
      (idProdBitsFn n a)
  have htreeC : HasParamDirectCircuitGen 1 treeC := by
    refine binaryTreeCombineCircuit_preserve_paramDirectGen 1 nFn prodMatBits mulTruncProdC _ _ idProdBitsFn
      hnFn hprodMatBits hmulTruncProdC ?_
    let n2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n _ => n
    let bp2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n q => bProdFn n (fun i => q i.castSucc)
    have hbp2 : IsLogspaceComputableFn 2 bp2 := isLogspaceComputableFn_weakenLast hbProdFn
    let idx2 : ℕ → (Fin 2 → ℕ) → ℕ := fun _ q => q (Fin.last 1)
    have hn2 : IsLogspaceComputableFn 2 n2 := cl.2.2.1 2
    have hidx2 : IsLogspaceComputableFn 2 idx2 := cl.2.1 2 (Fin.last 1)
    let cell2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n q => if bp2 n q = 0 then 0 else idx2 n q / bp2 n q
    let bit2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n q => if bp2 n q = 0 then 0 else idx2 n q % bp2 n q
    let np1_2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n q => n2 n q + 1
    let r2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n q => cell2 n q / np1_2 n q
    let c2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n q => cell2 n q % np1_2 n q
    have hcell2 : IsLogspaceComputableFn 2 cell2 := cl.2.2.2.2.2.2.1 2 _ _ hidx2 hbp2
    have hbit2 : IsLogspaceComputableFn 2 bit2 := cl.2.2.2.2.2.2.2.1 2 _ _ hidx2 hbp2
    have hnp1_2 : IsLogspaceComputableFn 2 np1_2 := cl.2.2.2.1 2 _ _ hn2 (cl.1 2 1)
    have hr2 : IsLogspaceComputableFn 2 r2 := cl.2.2.2.2.2.2.1 2 _ _ hcell2 hnp1_2
    have hc2 : IsLogspaceComputableFn 2 c2 := cl.2.2.2.2.2.2.2.1 2 _ _ hcell2 hnp1_2
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (ifLtI_loc hidx2 (isLogspaceComputableFn_weakenLast hprodMatBits)
        (ifEqI_loc hr2 hc2 (ifEqI_loc hbit2 (cl.1 2 0) (cl.1 2 1) (cl.1 2 0)) (cl.1 2 0)) (cl.1 2 0))
    dsimp only [idProdBitsFn, prodMatBits, bp2, bProdFn, n2, idx2, cell2, bit2, np1_2, r2, c2]
    by_cases hlt : q (Fin.last 1) < (n + 1) * (n + 1) * bkzBProd n ((fun i : Fin 1 => q i.castSucc) 0)
    · rw [dif_pos hlt, if_pos hlt]
      have hbp0 : bkzBProd n ((fun i : Fin 1 => q i.castSucc) 0) ≠ 0 := by dsimp only [bkzBProd]; omega
      have hnp1 : n + 1 ≠ 0 := Nat.succ_ne_zero n
      simp only [hbp0, ↓reduceIte]
      by_cases hrc : q (Fin.last 1) / bkzBProd n (q (Fin.castSucc 0)) / (n + 1) =
          q (Fin.last 1) / bkzBProd n (q (Fin.castSucc 0)) % (n + 1)
      · rw [if_pos hrc]
        by_cases h0 : q (Fin.last 1) % bkzBProd n (q (Fin.castSucc 0)) = 0
        · rw [if_pos h0]; simp only [hrc, h0, and_self, decide_true, ↓reduceIte]
        · rw [if_neg h0]; simp only [h0, and_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      · rw [if_neg hrc]; simp only [hrc, false_and, decide_false, Bool.false_eq_true, ↓reduceIte]
    · rw [dif_neg hlt, if_neg hlt]
  let prodAllC : ℕ → (Fin 1 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (allStepsC n a) (treeC n a) (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < n * prodMatBits n a := Nat.lt_of_lt_of_eq i.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)
      dsimp only [allStepsC]; rw [shareParArrayCircuit_numOutputs]; exact hi⟩)
  have hprodAllC : HasParamDirectCircuitGen 1 prodAllC :=
    composeCircuit_inr_id_loc allStepsC treeC hallStepsC htreeC (fun n a i => by
      dsimp only [allStepsC, treeC]; rw [shareParArrayCircuit_numOutputs]
      exact Nat.lt_of_lt_of_eq i.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _))
  let entryPerm : ℕ → (Fin 1 → ℕ) → BoolCircuit := fun n a =>
    wirePermCircuit (prodMatBits n a) (bProdFn n a) fun bit =>
      ⟨(n * (n + 1) + 0) * bProdFn n a + bit.1, mul_add_lt_mul_left (by nlinarith) bit.2⟩
  have hentryPerm : HasParamDirectCircuitGen 1 entryPerm := by
    refine wirePermCircuit_hasParamDirectGen prodMatBits bProdFn _ hprodMatBits hbProdFn ?_
    let n2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n _ => n
    let bp2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n q => bProdFn n (fun i => q i.castSucc)
    have hbp2 : IsLogspaceComputableFn 2 bp2 := isLogspaceComputableFn_weakenLast hbProdFn
    let bit2 : ℕ → (Fin 2 → ℕ) → ℕ := fun _ q => q (Fin.last 1)
    have hn2 : IsLogspaceComputableFn 2 n2 := cl.2.2.1 2
    have hbit2 : IsLogspaceComputableFn 2 bit2 := cl.2.1 2 (Fin.last 1)
    have hbr : IsLogspaceComputableFn 2 fun n q => (n2 n q * (n2 n q + 1) + 0) * bp2 n q + bit2 n q :=
      cl.2.2.2.1 2 _ _ (cl.2.2.2.2.2.1 2 _ _ (cl.2.2.2.1 2 _ _
        (cl.2.2.2.2.2.1 2 _ _ hn2 (cl.2.2.2.1 2 _ _ hn2 (cl.1 2 1))) (cl.1 2 0)) hbp2) hbit2
    refine isLogspaceComputableFn_congr (fun n q => ?_)
      (ifLtI_loc hbit2 hbp2 hbr (cl.1 2 0))
    dsimp only [n2, bp2, bProdFn, bit2]; split_ifs <;> rfl
  let entryN0C : ℕ → (Fin 1 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (prodAllC n a) (entryPerm n a) (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < prodMatBits n a := Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _)
      dsimp only [prodAllC, treeC]; rw [composeCircuit_numOutputs, binaryTreeCombineCircuit_numOutputs]; exact hi⟩)
  have hentryN0C : HasParamDirectCircuitGen 1 entryN0C :=
    composeCircuit_inr_id_loc prodAllC entryPerm hprodAllC hentryPerm (fun n a i => by
      dsimp only [prodAllC, treeC, entryPerm]
      rw [composeCircuit_numOutputs, binaryTreeCombineCircuit_numOutputs]
      exact Nat.lt_of_lt_of_eq i.2 (wirePermCircuit_numInputs _ _ _))
  let isZeroC : ℕ → (Fin 1 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (entryN0C n a) (isZeroCircuit (bProdFn n a)) (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < bProdFn n a := Nat.lt_of_lt_of_eq i.2 (isZeroCircuit_numInputs _)
      dsimp only [entryN0C, entryPerm]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]; exact hi⟩)
  have hisZeroC : HasParamDirectCircuitGen 1 isZeroC :=
    composeCircuit_inr_id_loc entryN0C (fun n a => isZeroCircuit (bProdFn n a)) hentryN0C
      (isZeroCircuit_hasParamDirectGen_param bProdFn hbProdFn) (fun n a i => by
        dsimp only [entryN0C, entryPerm]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]
        exact Nat.lt_of_lt_of_eq i.2 (isZeroCircuit_numInputs _))
  let notC : ℕ → (Fin 1 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (isZeroC n a) (bitwiseNotCircuit 1) (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < 1 := Nat.lt_of_lt_of_eq i.2 (bitwiseNotCircuit_numInputs 1)
      dsimp only [isZeroC]; rw [composeCircuit_numOutputs, isZeroCircuit_numOutputs]; exact hi⟩)
  have hnotC : HasParamDirectCircuitGen 1 notC :=
    composeCircuit_inr_id_loc isZeroC (fun _ _ => bitwiseNotCircuit 1) hisZeroC
      (bitwiseNotCircuit_hasParamDirectGen (fun _ _ => 1) (cl.1 1 1)) (fun n a i => by
        dsimp only [isZeroC]; rw [composeCircuit_numOutputs, isZeroCircuit_numOutputs]
        exact Nat.lt_of_lt_of_eq i.2 (bitwiseNotCircuit_numInputs 1))
  let zeroBaseC : ℕ → (Fin 1 → ℕ) → BoolCircuit := fun _ _ => constCircuit 0 1 (fun _ => true)
  have hzeroBaseC : HasParamDirectCircuitGen 1 zeroBaseC :=
    constCircuit_hasParamDirectGen (fun _ _ => 0) (fun _ _ => 1) _ (cl.1 1 0) (cl.1 1 1)
      (isLogspaceComputableFn_congr (fun _ q => by
          by_cases hlt : q (Fin.last 1) < 1 <;> simp)
        (ifLtI_loc (cl.2.1 2 (Fin.last 1)) (cl.1 2 1) (cl.1 2 1) (cl.1 2 0)))
  have hite := hasParamDirectCircuitGen_ite nFn zeroBaseC notC hnFn hzeroBaseC hnotC
  refine hasParamDirectCircuitGen_congr_loc (fun n a => ?_) hite
  dsimp only [berkowitzDetNeZeroCircuit]
  by_cases hn0 : n = 0
  · rw [if_pos hn0, dif_pos hn0]
  · rw [if_neg hn0, dif_neg hn0]
    dsimp only [notC, isZeroC, entryN0C, entryPerm, prodAllC, treeC, allStepsC, mulTruncProdC, idProdBitsFn, prodMatBits, bProdFn]
    refine composeArithmeticCircuit_congr_eq (composeArithmeticCircuit_congr_eq (composeArithmeticCircuit_congr_eq (composeArithmeticCircuit_congr_eq ?_ rfl (fun _ => rfl)) rfl (fun _ => rfl)) rfl (fun _ => rfl)) rfl (fun _ => rfl)
    exact shareParArrayArithmeticCircuit_congr (n * n * a 0) ((n + 1) * (n + 1) * bkzBProd n (a 0)) n _ _ _ _ _ _ fun k =>
      bkzStepMatWrap_eq hn0 k

lemma berkowitzDetNeZeroCircuit_correct_and_uniform :
    (∀ n b (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin (n * n * b) → Bool),
      2 ≤ b →
      (∀ i j, bitsToInt (fun bit : Fin b => x ⟨(i.1 * n + j.1) * b + bit.1,
        mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) bit.2⟩) = A i j) →
      ((berkowitzDetNeZeroCircuit n b).eval
        (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 (berkowitzDetNeZeroCircuit_numInputs n b)⟩)
        ⟨0, by simp⟩ = true ↔ A.det ≠ 0)) ∧
    HasParamDirectCircuitGen 1 (fun n a => berkowitzDetNeZeroCircuit n (a 0)) ∧
    (∃ p : Polynomial ℕ, ∀ n b, (berkowitzDetNeZeroCircuit n b).size ≤ p.eval (n + b)) ∧
    (∃ c : ℕ, ∀ n b, (berkowitzDetNeZeroCircuit n b).circuitDepth ≤
      c * (Nat.log 2 (n * b + n + 2)) ^ 2) :=
  ⟨berkowitzDetNeZeroCircuit_eval, berkowitzDetNeZeroCircuit_hasParamDirectGen,
   berkowitzDetNeZeroCircuit_size, berkowitzDetNeZeroCircuit_circuitDepth⟩

private lemma boolMatMul_eq_true_iff {n : ℕ} (A B : Fin n → Fin n → Bool) (i j : Fin n) :
    boolMatMul A B i j = true ↔ ∃ k : Fin n, A i k = true ∧ B k j = true := by
  simp [boolMatMul]

@[ext] private structure BoolMat (n : ℕ) where
  mat : Fin n → Fin n → Bool

private lemma boolMatMul_one_left {n : ℕ} (A : Fin n → Fin n → Bool) :
    boolMatMul (fun a b => decide (a = b)) A = A := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [boolMatMul_eq_true_iff]
  constructor
  · rintro ⟨k, hk, hkj⟩
    have hik : i = k := by simpa using hk
    subst hik; exact hkj
  · intro hij
    exact ⟨i, by simp, hij⟩

private lemma boolMatMul_one_right {n : ℕ} (A : Fin n → Fin n → Bool) :
    boolMatMul A (fun a b => decide (a = b)) = A := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [boolMatMul_eq_true_iff]
  constructor
  · rintro ⟨k, hik, hkj⟩
    have hkj' : k = j := by simpa using hkj
    subst hkj'; exact hik
  · intro hij
    exact ⟨j, hij, by simp⟩

private lemma boolMatMul_assoc {n : ℕ} (A B C : Fin n → Fin n → Bool) :
    boolMatMul (boolMatMul A B) C = boolMatMul A (boolMatMul B C) := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp only [boolMatMul_eq_true_iff]
  constructor
  · rintro ⟨l, ⟨k, hik, hkl⟩, hlj⟩
    exact ⟨k, hik, l, hkl, hlj⟩
  · rintro ⟨k, hik, l, hkl, hlj⟩
    exact ⟨l, ⟨k, hik, hkl⟩, hlj⟩

private instance (n : ℕ) : Monoid (BoolMat n) where
  one := ⟨fun a b => decide (a = b)⟩
  mul A B := ⟨boolMatMul A.mat B.mat⟩
  one_mul A := by ext i j; exact congrFun (congrFun (boolMatMul_one_left A.mat) i) j
  mul_one A := by ext i j; exact congrFun (congrFun (boolMatMul_one_right A.mat) i) j
  mul_assoc A B C := by ext i j; exact congrFun (congrFun (boolMatMul_assoc A.mat B.mat C.mat) i) j

private lemma boolMat_pow_eq {n : ℕ} (A : Fin n → Fin n → Bool) (t : ℕ) :
    ((⟨A⟩ : BoolMat n) ^ t).mat = boolMatPow A t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    change boolMatMul A ((⟨A⟩ : BoolMat n) ^ k).mat = boolMatMul A (boolMatPow A k)
    rw [ih]

lemma boolMatPow_refl_eq_of_ge {n : ℕ} (A : Fin n → Fin n → Bool) {s : ℕ} (hs : n ≤ s) :
    boolMatPow (fun a b => decide (a = b) || A a b) s =
      boolMatPow (fun a b => decide (a = b) || A a b) n := by
  let B : Fin n → Fin n → Bool := fun a b => decide (a = b) || A a b
  have hB_diag : ∀ a, B a a = true := fun a => by simp [B]
  have h_mono : ∀ {a b : ℕ}, a ≤ b → ∀ x y, boolMatPow B a x y = true → boolMatPow B b x y = true := by
    intro a b hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction k with
    | zero => intro _ _ h; simpa using h
    | succ k ih =>
      intro x y hx
      rw [← add_assoc]
      have hx' := ih (Nat.le_add_right a k) x y hx
      rw [show a + k + 1 = (a + k) + 1 from rfl, boolMatPow]
      exact (boolMatMul_eq_true_iff _ _ _ _).mpr ⟨x, hB_diag x, hx'⟩
  have h_to_reach : ∀ t x y, boolMatPow B t x y = true → Relation.ReflTransGen (fun u v => A u v = true) x y := by
    intro t
    induction t with
    | zero =>
      intro x y h
      have hxy : x = y := by simpa [boolMatPow] using h
      subst hxy; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro x y h
      rw [boolMatPow] at h
      obtain ⟨z, hxz, hzy⟩ := (boolMatMul_eq_true_iff _ _ _ _).mp h
      have hreach := ih z y hzy
      dsimp only [B] at hxz
      rcases Bool.or_eq_true_iff.mp hxz with heq | hedge
      · have hxz' : x = z := by simpa using heq
        subst hxz'; exact hreach
      · exact Relation.ReflTransGen.head hedge hreach
  funext x y
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    exact (boolMatPow_reach_iff_diReach A x y).mpr (h_to_reach s x y h)
  · exact h_mono hs x y

private lemma boolMatMulCircuit_eval (n : ℕ) (A B : Fin n → Fin n → Bool)
    (x : Fin (2 * n * n) → Bool)
    (hA : ∀ i j : Fin n, x ⟨i.1 * n + j.1, by
      have h := mul_add_lt_mul_left i.2 j.2
      calc i.1 * n + j.1 < n * n := h
        _ ≤ 2 * n * n := by
          calc n * n = 1 * (n * n) := by ring
            _ ≤ 2 * (n * n) := Nat.mul_le_mul_right _ (by decide)
            _ = 2 * n * n := by ring⟩ = A i j)
    (hB : ∀ i j : Fin n, x ⟨n * n + (i.1 * n + j.1), by
      have h := mul_add_lt_mul_left i.2 j.2
      calc n * n + (i.1 * n + j.1) < n * n + n * n := Nat.add_lt_add_left h _
        _ = 2 * n * n := by ring⟩ = B i j)
    (i j : Fin n) :
    (boolMatMulCircuit n).eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (boolMatMulCircuit_numInputs n)⟩)
      ⟨i.1 * n + j.1, by rw [boolMatMulCircuit_numOutputs]; exact mul_add_lt_mul_left i.2 j.2⟩ =
      boolMatMul A B i j := by
  have hn0 : n ≠ 0 := fun h0 => by subst h0; exact Fin.elim0 i
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hij_lt : i.1 * n + j.1 < n * n := mul_add_lt_mul_left i.2 j.2
  have hdiv : (i.1 * n + j.1) / n = i.1 := by
    rw [mul_comm i.1 n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt j.2, add_zero]
  have hmod : (i.1 * n + j.1) % n = j.1 := by
    rw [mul_comm i.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  dsimp only [boolMatMulCircuit]
  refine (arithmeticCircuit_eval_congr rfl _ (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (shareParArrayCircuit_numInputs _ _ _ _ _ _)⟩)
    (fun _ _ _ => rfl) _ _ rfl).trans ?_
  refine (shareParArrayCircuit_eval (2 * n * n) 1 (n * n) _ _ _ x ⟨i.1 * n + j.1, by rw [shareParArrayCircuit_numOutputs, mul_one]; exact hij_lt⟩).trans ?_
  dsimp only
  have hdiv1 : (i.1 * n + j.1) / 1 = i.1 * n + j.1 := Nat.div_one _
  have hmod1 : (i.1 * n + j.1) % 1 = 0 := Nat.mod_one _
  let ij : Fin (n * n) := ⟨i.1 * n + j.1, hij_lt⟩
  let wireIJ : BoolCircuit := wirePermCircuit (2 * n * n) (2 * n) fun z =>
    if hz : z.1 < n then ⟨ij.1 / n * n + z.1, by
      have h1 : ij.1 / n * n + z.1 < n * n := mul_add_lt_mul_left (div_lt_of_lt_mul_left ij.2) hz
      calc ij.1 / n * n + z.1 < n * n := h1
        _ ≤ 2 * n * n := by
          calc n * n = 1 * (n * n) := by ring
            _ ≤ 2 * (n * n) := Nat.mul_le_mul_right _ (by decide)
            _ = 2 * n * n := by ring⟩
    else ⟨n * n + ((z.1 - n) * n + ij.1 % n), by
      have hz2 : z.1 < 2 * n := z.2
      have h1 : (z.1 - n) * n + ij.1 % n < n * n :=
        mul_add_lt_mul_left (by omega) (Nat.mod_lt _ hn_pos)
      calc n * n + ((z.1 - n) * n + ij.1 % n) < n * n + n * n := Nat.add_lt_add_left h1 _
        _ = 2 * n * n := by ring⟩
  let andK : BoolCircuit := composeCircuit wireIJ (bitwiseOpCircuit n true) fun z =>
    Sum.inr ⟨z.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq z.2 (bitwiseOpCircuit_numInputs n true))
      (wirePermCircuit_numOutputs _ _ _).symm⟩
  let tree : BoolCircuit := composeCircuit andK (balancedBoolTreeCircuit n true) fun z =>
    Sum.inr ⟨z.1, by
      have hz : z.1 < n := Nat.lt_of_lt_of_eq z.2 (balancedBoolTreeCircuit_numInputs n true)
      dsimp only [andK]; rw [composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]; exact hz⟩
  trans tree.eval
      (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by
        dsimp only [tree, andK, wireIJ]; rw [composeCircuit_numInputs, composeCircuit_numInputs, wirePermCircuit_numInputs])⟩)
      ⟨0, by dsimp only [tree]; rw [composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs]; decide⟩
  · refine arithmeticCircuit_eval_congr ?_ _ _ ?_ _ _ hmod1
    · rw [dif_neg hn0]
      dsimp only [tree, andK, wireIJ]
      refine composeArithmeticCircuit_congr_eq (composeArithmeticCircuit_congr_eq (wirePermArithmeticCircuit_congr rfl fun z _ _ => ?_) rfl (fun _ => rfl))
        rfl (fun _ => rfl)
      simp only [ij, hdiv1]
    · intro _ _ _
      exact congrArg x (Fin.ext rfl)
  let andOut : Fin andK.numOutputs → Bool := fun u =>
    andK.eval (fun v => x ⟨v.1, Nat.lt_of_lt_of_eq v.2 (by
      dsimp only [andK, wireIJ]; rw [composeCircuit_numInputs, wirePermCircuit_numInputs])⟩) u
  trans (balancedBoolTreeCircuit n true).eval (fun u => andOut ⟨u.1, by
      have hu : u.1 < n := Nat.lt_of_lt_of_eq u.2 (balancedBoolTreeCircuit_numInputs n true)
      have h : andK.numOutputs = n := by dsimp only [andK]; rw [composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]
      exact Nat.lt_of_lt_of_eq hu h.symm⟩)
      ⟨0, by rw [balancedBoolTreeCircuit_numOutputs]; decide⟩
  · dsimp only [tree]
    erw [composeCircuit_eval]
    dsimp only
    refine arithmeticCircuit_eval_congr rfl _ _ ?_ _ _ rfl
    intro _ _ _
    dsimp only [andOut]
    exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
  apply Bool.eq_iff_iff.mpr
  rw [balancedBoolTreeCircuit_eval n true]
  simp only [↓reduceIte, boolMatMul_eq_true_iff]
  have hand_k : ∀ k : Fin n,
      andOut ⟨k.1, by dsimp only [andK]; rw [composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]; exact k.2⟩ =
        (A i k && B k j) := by
    intro k
    dsimp only [andOut, andK]
    erw [composeCircuit_eval]
    refine (arithmeticCircuit_eval_congr rfl _ (fun v => wireIJ.eval
      (fun w => x ⟨w.1, Nat.lt_of_lt_of_eq w.2 (wirePermCircuit_numInputs _ _ _)⟩) ⟨v.1, by
        have hv : v.1 < 2 * n := Nat.lt_of_lt_of_eq v.2 (bitwiseOpCircuit_numInputs n true)
        dsimp only [wireIJ]; rw [wirePermCircuit_numOutputs]; exact hv⟩)
      (fun _ _ _ => arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl)
      _ ⟨k.1, by rw [bitwiseOpCircuit_numOutputs]; exact k.2⟩ rfl).trans ?_
    rw [bitwiseOpCircuit_eval n true]
    simp only [↓reduceIte]
    have h1 : wireIJ.eval (fun v => x ⟨v.1, Nat.lt_of_lt_of_eq v.2 (wirePermCircuit_numInputs _ _ _)⟩)
        ⟨k.1, by rw [wirePermCircuit_numOutputs]; omega⟩ = A i k := by
      refine (wirePermCircuit_eval_fin (2 * n * n) (2 * n) _ _ ⟨k.1, by omega⟩).trans ?_
      simp only [dif_pos k.2, ij, hdiv]
      exact hA i k
    have h2 : wireIJ.eval (fun v => x ⟨v.1, Nat.lt_of_lt_of_eq v.2 (wirePermCircuit_numInputs _ _ _)⟩)
        ⟨n + k.1, by rw [wirePermCircuit_numOutputs]; omega⟩ = B k j := by
      refine (wirePermCircuit_eval_fin (2 * n * n) (2 * n) _ _ ⟨n + k.1, by omega⟩).trans ?_
      have hnot : ¬ n + k.1 < n := by omega
      simp only [dif_neg hnot, Nat.add_sub_cancel_left, ij, hmod]
      exact hB k j
    rw [h1, h2]
  constructor
  · rintro ⟨k, hk⟩
    have hk_n : k.1 < n := Nat.lt_of_lt_of_eq k.2 (balancedBoolTreeCircuit_numInputs n true)
    have hand_t : andOut ⟨k.1, by dsimp only [andK]; rw [composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]; exact hk_n⟩ = true := by
      simpa using hk
    rw [hand_k ⟨k.1, hk_n⟩, Bool.and_eq_true] at hand_t
    exact ⟨⟨k.1, hk_n⟩, hand_t⟩
  · rintro ⟨k, hik, hkj⟩
    refine ⟨⟨k.1, Nat.lt_of_lt_of_eq k.2 (balancedBoolTreeCircuit_numInputs n true).symm⟩, ?_⟩
    have hand_t := hand_k k
    rw [hik, hkj, Bool.and_true] at hand_t
    simpa using hand_t

private lemma boolMatMulCircuit_size :
    ∃ p : Polynomial ℕ, ∀ n, (boolMatMulCircuit n).size ≤ p.eval n := by
  let P : Polynomial ℕ := Polynomial.X ^ 2 * (Polynomial.C 9 * Polynomial.X + Polynomial.C 5)
  refine ⟨P, fun n => ?_⟩
  dsimp only [boolMatMulCircuit]
  refine le_trans (shareParArrayCircuit_size_le _ 1 (n * n) _ _ _ (9 * n + 4) fun _ => ?_) ?_
  · by_cases hn0 : n = 0
    · rw [dif_pos hn0, constCircuit_size]; omega
    · rw [dif_neg hn0, composeCircuit_size, composeCircuit_size, wirePermCircuit_size, bitwiseOpCircuit_size]
      have htr := balancedBoolTreeCircuit_size n true
      omega
  · simp [P]; ring_nf; omega

private lemma boolMatMulCircuit_circuitDepth :
    ∃ c : ℕ, ∀ n, (boolMatMulCircuit n).circuitDepth ≤ c * Nat.log 2 (n + 2) := by
  refine ⟨6, fun n => ?_⟩
  dsimp only [boolMatMulCircuit]
  by_cases hn0 : n = 0
  · subst hn0
    exact le_trans (shareParArrayCircuit_circuitDepth_le _ 1 0 _ _ _ 0 fun i => Fin.elim0 i) (Nat.zero_le _)
  · have hlog_pos : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by norm_num) (by omega)
    have hlog_mono : Nat.log 2 (n + 1) ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
    refine le_trans (shareParArrayCircuit_circuitDepth_le _ 1 (n * n) _ _ _ (6 * Nat.log 2 (n + 2)) fun _ => ?_) (le_refl _)
    rw [dif_neg hn0]
    refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    refine le_trans (Nat.add_le_add (Nat.add_le_add_right (composeCircuit_circuitDepth_le _ _ _) 1)
      (balancedBoolTreeCircuit_circuitDepth n true)) ?_
    rw [wirePermCircuit_circuitDepth, zero_add]
    have hbw := bitwiseOpCircuit_circuitDepth n true
    omega

private lemma boolMatMulCircuit_hasParamDirectGen :
    HasParamDirectCircuitGen 0 (fun n _ => boolMatMulCircuit n) := by
  let cl := isLogspaceComputableFn_closure
  let nFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n _ => n
  let niFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n _ => 2 * n * n
  let cntFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n _ => 2 * n
  have hnFn : IsLogspaceComputableFn 1 nFn := cl.2.2.1 1
  have hniFn : IsLogspaceComputableFn 1 niFn :=
    cl.2.2.2.2.2.1 1 _ _ (cl.2.2.2.2.2.1 1 _ _ (cl.1 1 2) hnFn) hnFn
  have hcntFn : IsLogspaceComputableFn 1 cntFn := cl.2.2.2.2.2.1 1 _ _ (cl.1 1 2) hnFn
  let wireFn (n : ℕ) (a : Fin 1 → ℕ) (x : Fin (2 * n)) : Fin (2 * n * n) :=
    if hn0 : n = 0 then Fin.elim0 ⟨x.1, by omega⟩
    else if hij : a 0 < n * n then
      let i := a 0 / n
      let j := a 0 % n
      have hi : i < n := div_lt_of_lt_mul_left hij
      have hj : j < n := Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)
      if hx : x.1 < n then ⟨i * n + x.1, by
        have h1 : i * n + x.1 < n * n := mul_add_lt_mul_left hi hx
        calc i * n + x.1 < n * n := h1
          _ ≤ 2 * n * n := by
            calc n * n = 1 * (n * n) := by ring
              _ ≤ 2 * (n * n) := Nat.mul_le_mul_right _ (by decide)
              _ = 2 * n * n := by ring⟩
      else ⟨n * n + ((x.1 - n) * n + j), by
        have hx2 : x.1 < 2 * n := x.2
        have h1 : (x.1 - n) * n + j < n * n := mul_add_lt_mul_left (by omega) hj
        calc n * n + ((x.1 - n) * n + j) < n * n + n * n := Nat.add_lt_add_left h1 _
          _ = 2 * n * n := by ring⟩
    else ⟨0, by
      have hp := Nat.pos_of_ne_zero hn0
      exact Nat.mul_pos (Nat.mul_pos (by decide) hp) hp⟩
  let permC : ℕ → (Fin 1 → ℕ) → BoolCircuit := fun n a => wirePermCircuit (2 * n * n) (2 * n) (wireFn n a)
  have hpermC : HasParamDirectCircuitGen 1 permC := by
    refine wirePermCircuit_hasParamDirectGen niFn cntFn wireFn hniFn hcntFn ?_
    let n2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n _ => n
    let ij2 : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a (Fin.castSucc (0 : Fin 1))
    let x2 : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a (Fin.last 1)
    have hn2 : IsLogspaceComputableFn 2 n2 := cl.2.2.1 2
    have hij2 : IsLogspaceComputableFn 2 ij2 := cl.2.1 2 (Fin.castSucc (0 : Fin 1))
    have hx2 : IsLogspaceComputableFn 2 x2 := cl.2.1 2 (Fin.last 1)
    let i2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => if n2 n a = 0 then 0 else ij2 n a / n2 n a
    let j2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => if n2 n a = 0 then 0 else ij2 n a % n2 n a
    have hi2 : IsLogspaceComputableFn 2 i2 := cl.2.2.2.2.2.2.1 2 _ _ hij2 hn2
    have hj2 : IsLogspaceComputableFn 2 j2 := cl.2.2.2.2.2.2.2.1 2 _ _ hij2 hn2
    have hbr1 : IsLogspaceComputableFn 2 fun n a => i2 n a * n2 n a + x2 n a :=
      cl.2.2.2.1 2 _ _ (cl.2.2.2.2.2.1 2 _ _ hi2 hn2) hx2
    have hbr2 : IsLogspaceComputableFn 2 fun n a => n2 n a * n2 n a + ((x2 n a - n2 n a) * n2 n a + j2 n a) :=
      cl.2.2.2.1 2 _ _ (cl.2.2.2.2.2.1 2 _ _ hn2 hn2)
        (cl.2.2.2.1 2 _ _ (cl.2.2.2.2.2.1 2 _ _ (cl.2.2.2.2.1 2 _ _ hx2 hn2) hn2) hj2)
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtI_loc hx2 (cl.2.2.2.2.2.1 2 _ _ (cl.1 2 2) hn2)
        (ifLtI_loc hij2 (cl.2.2.2.2.2.1 2 _ _ hn2 hn2)
          (ifLtI_loc hx2 hn2 hbr1 hbr2)
          (cl.1 2 0))
        (cl.1 2 0))
    dsimp only [wireFn, n2, ij2, x2, i2, j2]
    have ha0 : (fun i : Fin 1 => a i.castSucc) 0 = a (Fin.castSucc (0 : Fin 1)) := rfl
    by_cases hlt : a (Fin.last 1) < 2 * n
    · have hn0 : n ≠ 0 := by intro h0; subst h0; omega
      rw [dif_pos hlt, if_pos hlt, dif_neg hn0]
      by_cases hij : (fun i : Fin 1 => a i.castSucc) 0 < n * n
      · have hij' : a (Fin.castSucc (0 : Fin 1)) < n * n := by simpa [ha0] using hij
        rw [dif_pos hij, if_pos hij']
        by_cases hx : a (Fin.last 1) < n
        · rw [dif_pos hx, if_pos hx]; simp only [hn0, ↓reduceIte]
        · rw [dif_neg hx, if_neg hx]; simp only [hn0, ↓reduceIte]
      · have hij' : ¬ a (Fin.castSucc (0 : Fin 1)) < n * n := by simpa [ha0] using hij
        rw [dif_neg hij, if_neg hij']
    · rw [dif_neg hlt, if_neg hlt]
  let andC : ℕ → (Fin 1 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (permC n a) (bitwiseOpCircuit n true) fun z => Sum.inr ⟨z.1, by
      have hz : z.1 < 2 * n := Nat.lt_of_lt_of_eq z.2 (bitwiseOpCircuit_numInputs n true)
      dsimp only [permC]; rw [wirePermCircuit_numOutputs]; exact hz⟩
  have handC : HasParamDirectCircuitGen 1 andC :=
    composeCircuit_inr_id_loc permC (fun n _ => bitwiseOpCircuit n true) hpermC
      (bitwiseOpCircuit_hasParamDirectGen nFn true hnFn) _
  let treeC : ℕ → (Fin 1 → ℕ) → BoolCircuit := fun n a =>
    composeCircuit (andC n a) (balancedBoolTreeCircuit n true) fun z => Sum.inr ⟨z.1, by
      have hz : z.1 < n := Nat.lt_of_lt_of_eq z.2 (balancedBoolTreeCircuit_numInputs n true)
      dsimp only [andC]; rw [composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]; exact hz⟩
  have htreeC : HasParamDirectCircuitGen 1 treeC :=
    composeCircuit_inr_id_loc andC (fun n _ => balancedBoolTreeCircuit n true) handC
      (balancedBoolTreeCircuit_hasParamDirectGen nFn true hnFn) _
  let dummyC : ℕ → (Fin 1 → ℕ) → BoolCircuit := fun _ _ => constCircuit 0 1 (fun _ => false)
  have hdummyC : HasParamDirectCircuitGen 1 dummyC :=
    constCircuit_hasParamDirectGen (fun _ _ => 0) (fun _ _ => 1) (fun _ _ _ => false)
      (cl.1 1 0) (cl.1 1 1)
      (isLogspaceComputableFn_congr (fun _ _ => by simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_ite, ite_self]) (cl.1 2 0))
  let bodyC : ℕ → (Fin 1 → ℕ) → BoolCircuit := fun n a => if n = 0 then dummyC n a else treeC n a
  have hbodyC : HasParamDirectCircuitGen 1 bodyC :=
    hasParamDirectCircuitGen_ite nFn dummyC treeC hnFn hdummyC htreeC
  have hgen := shareParArrayCircuit_preserve_paramDirectGen
    (fun n _ => 2 * n * n) (fun _ _ => 1) (fun n _ => n * n) bodyC
    (cl.2.2.2.2.2.1 0 _ _ (cl.2.2.2.2.2.1 0 _ _ (cl.1 0 2) (cl.2.2.1 0)) (cl.2.2.1 0))
    (cl.1 0 1) (cl.2.2.2.2.2.1 0 _ _ (cl.2.2.1 0) (cl.2.2.1 0)) hbodyC
    (fun n _ ij => by
      dsimp only [bodyC]
      by_cases hn0 : n = 0
      · rw [if_pos hn0]; dsimp only [dummyC]; rw [constCircuit_numInputs, hn0]
      · rw [if_neg hn0]; dsimp only [treeC, andC, permC]
        rw [composeCircuit_numInputs, composeCircuit_numInputs, wirePermCircuit_numInputs])
    (fun n _ ij => by
      dsimp only [bodyC]
      by_cases hn0 : n = 0
      · rw [if_pos hn0]; dsimp only [dummyC]; rw [constCircuit_numOutputs]
      · rw [if_neg hn0]; dsimp only [treeC]
        rw [composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs])
  refine hasParamDirectCircuitGen_congr_loc (fun n _ => ?_) hgen
  dsimp only [boolMatMulCircuit]
  refine shareParArrayArithmeticCircuit_congr (2 * n * n) 1 (n * n) _ _ _ _ _ _ fun ij => ?_
  dsimp only [bodyC]
  by_cases hn0 : n = 0
  · rw [if_pos hn0, dif_pos hn0]
  · rw [if_neg hn0, dif_neg hn0]
    dsimp only [treeC, andC, permC]
    refine composeArithmeticCircuit_congr_eq (composeArithmeticCircuit_congr_eq ?_ rfl (fun _ => rfl)) rfl (fun _ => rfl)
    refine wirePermArithmeticCircuit_congr rfl fun x _ _ => ?_
    dsimp only [wireFn]
    have hij0 : ∀ (p : Fin 0 → ℕ), (Fin.snoc p ij.1 : Fin 1 → ℕ) 0 = ij.1 := fun p => by simp [Fin.snoc]
    have hij_lt' : ∀ (p : Fin 0 → ℕ), (Fin.snoc p ij.1 : Fin 1 → ℕ) 0 < n * n := fun p => by
      rw [hij0]; exact ij.2
    rw [dif_neg hn0, dif_pos (hij_lt' _)]
    split_ifs <;> simp [hij0]

def bmpIdBoolBits (n : ℕ) (idx : Fin (n * n)) : Bool :=
  if n = 0 then false else decide (idx.1 / n = idx.1 % n)

private lemma bmpIdConst_gen :
    HasParamDirectCircuitGen 0 (fun n _ => constCircuit (n * n) (n * n) (bmpIdBoolBits n)) := by
  let cl := isLogspaceComputableFn_closure
  let nFn : ℕ → (Fin 0 → ℕ) → ℕ := fun n _ => n
  let matBitsFn : ℕ → (Fin 0 → ℕ) → ℕ := fun n _ => n * n
  have hnFn : IsLogspaceComputableFn 0 nFn := cl.2.2.1 0
  have hmatBitsFn : IsLogspaceComputableFn 0 matBitsFn := cl.2.2.2.2.2.1 0 _ _ hnFn hnFn
  refine constCircuit_hasParamDirectGen matBitsFn matBitsFn (fun n _ => bmpIdBoolBits n) hmatBitsFn hmatBitsFn ?_
  let n1 : ℕ → (Fin 1 → ℕ) → ℕ := fun n _ => n
  let idx1 : ℕ → (Fin 1 → ℕ) → ℕ := fun _ a => a (Fin.last 0)
  let matBits1 : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => matBitsFn n fun i => a i.castSucc
  have hmatBits1 := isLogspaceComputableFn_weakenLast hmatBitsFn
  have hn1 : IsLogspaceComputableFn 1 n1 := cl.2.2.1 1
  have hidx1 : IsLogspaceComputableFn 1 idx1 := cl.2.1 1 (Fin.last 0)
  let r1 : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => if n1 n a = 0 then 0 else idx1 n a / n1 n a
  let c1 : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => if n1 n a = 0 then 0 else idx1 n a % n1 n a
  have hr1 : IsLogspaceComputableFn 1 r1 := cl.2.2.2.2.2.2.1 1 _ _ hidx1 hn1
  have hc1 : IsLogspaceComputableFn 1 c1 := cl.2.2.2.2.2.2.2.1 1 _ _ hidx1 hn1
  refine isLogspaceComputableFn_congr (fun n a => ?_)
    (ifLtI_loc hidx1 hmatBits1 (ifEqI_loc hr1 hc1 (cl.1 1 1) (cl.1 1 0)) (cl.1 1 0))
  dsimp only [idx1, r1, c1, n1, matBits1, matBitsFn]
  by_cases hlt : a (Fin.last 0) < n * n
  · have hn0 : n ≠ 0 := by intro h0; subst h0; simp at hlt
    rw [dif_pos hlt, if_pos hlt]
    simp only [hn0, ↓reduceIte]
    by_cases hrc : a (Fin.last 0) / n = a (Fin.last 0) % n
    · have hd : bmpIdBoolBits n ⟨a (Fin.last 0), hlt⟩ = true := by
        dsimp only [bmpIdBoolBits]; rw [if_neg hn0]; exact decide_eq_true hrc
      rw [if_pos hrc]; exact if_pos hd
    · have hd : bmpIdBoolBits n ⟨a (Fin.last 0), hlt⟩ = false := by
        dsimp only [bmpIdBoolBits]; rw [if_neg hn0]; exact decide_eq_false hrc
      rw [if_neg hrc]; exact if_neg (by rw [hd]; decide)
  · rw [dif_neg hlt, if_neg hlt]

private lemma bmpIdPerm_gen :
    HasParamDirectCircuitGen 0 (fun n _ => wirePermCircuit (n * n) (n * n) id) := by
  let cl := isLogspaceComputableFn_closure
  let matBitsFn : ℕ → (Fin 0 → ℕ) → ℕ := fun n _ => n * n
  have hmatBitsFn : IsLogspaceComputableFn 0 matBitsFn :=
    cl.2.2.2.2.2.1 0 _ _ (cl.2.2.1 0) (cl.2.2.1 0)
  refine wirePermCircuit_hasParamDirectGen matBitsFn matBitsFn (fun _ _ => id) hmatBitsFn hmatBitsFn ?_
  let matBits1 := isLogspaceComputableFn_weakenLast hmatBitsFn
  refine isLogspaceComputableFn_congr (fun n a => ?_)
    (ifLtI_loc (cl.2.1 1 (Fin.last 0)) matBits1 (cl.2.1 1 (Fin.last 0)) (cl.1 1 0))
  dsimp only [matBitsFn]
  by_cases hlt : a (Fin.last 0) < n * n
  · rw [dif_pos hlt, if_pos hlt]; rfl
  · rw [dif_neg hlt, if_neg hlt]

def bmpReflOrA (n : ℕ) : BoolCircuit :=
  let matBits := n * n
  composeCircuit
    (shareParCircuit (constCircuit matBits matBits (bmpIdBoolBits n)) (wirePermCircuit matBits matBits id)
      (by rw [constCircuit_numInputs, wirePermCircuit_numInputs]))
    (bitwiseOpCircuit matBits false)
    (fun i => Sum.inr ⟨i.1, by
      have hi : i.1 < 2 * matBits := Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs matBits false)
      rw [shareParCircuit_numOutputs, constCircuit_numOutputs, wirePermCircuit_numOutputs, ← two_mul]
      exact hi⟩)

private lemma bmpReflOrA_gen : HasParamDirectCircuitGen 0 (fun n _ => bmpReflOrA n) := by
  let cl := isLogspaceComputableFn_closure
  let matBitsFn : ℕ → (Fin 0 → ℕ) → ℕ := fun n _ => n * n
  have hmatBitsFn : IsLogspaceComputableFn 0 matBitsFn :=
    cl.2.2.2.2.2.1 0 _ _ (cl.2.2.1 0) (cl.2.2.1 0)
  have hpar : HasParamDirectCircuitGen 0 (fun n _ =>
      shareParCircuit (constCircuit (n * n) (n * n) (bmpIdBoolBits n)) (wirePermCircuit (n * n) (n * n) id)
        (by rw [constCircuit_numInputs, wirePermCircuit_numInputs])) :=
    shareParCircuit_preserve_paramDirectGen _ _
      (fun n _ => by rw [constCircuit_numInputs, wirePermCircuit_numInputs])
      bmpIdConst_gen bmpIdPerm_gen
  have hbw : HasParamDirectCircuitGen 0 (fun n _ => bitwiseOpCircuit (n * n) false) :=
    bitwiseOpCircuit_hasParamDirectGen matBitsFn false hmatBitsFn
  exact composeCircuit_inr_id_loc _ _ hpar hbw _

private lemma bmpChainA_gen :
    HasParamDirectCircuitGen 0 (fun n _ =>
      pow2ChainCircuit (wirePermCircuit (n * n) (n * n) id) (boolMatMulCircuit n) (n * n)
        wirePermCircuit_numOutputs_eq
        (by rw [boolMatMulCircuit_numInputs]; ring)
        (boolMatMulCircuit_numOutputs n) (Nat.log 2 (n + 1) + 1)) := by
  let cl := isLogspaceComputableFn_closure
  let nFn : ℕ → (Fin 0 → ℕ) → ℕ := fun n _ => n
  let LFn : ℕ → (Fin 0 → ℕ) → ℕ := fun n _ => Nat.log 2 (n + 1) + 1
  let matBitsFn : ℕ → (Fin 0 → ℕ) → ℕ := fun n _ => n * n
  have hnFn : IsLogspaceComputableFn 0 nFn := cl.2.2.1 0
  have hLFn : IsLogspaceComputableFn 0 LFn :=
    cl.2.2.2.1 0 _ _ (cl.2.2.2.2.2.2.2.2.1 0 _ (cl.2.2.2.1 0 _ _ hnFn (cl.1 0 1))) (cl.1 0 1)
  have hmatBitsFn : IsLogspaceComputableFn 0 matBitsFn := cl.2.2.2.2.2.1 0 _ _ hnFn hnFn
  refine pow2ChainCircuit_preserve_paramDirectGen
    (fun n _ => wirePermCircuit (n * n) (n * n) id) (fun n _ => boolMatMulCircuit n) matBitsFn _ _ _ LFn
    bmpIdPerm_gen boolMatMulCircuit_hasParamDirectGen hmatBitsFn hLFn fun K => ?_
  refine ⟨2, fun n _ _ => ?_⟩
  dsimp only [LFn]
  rw [pow_succ']
  have h1 : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  nlinarith

private lemma bmpChainRefl_gen :
    HasParamDirectCircuitGen 0 (fun n _ =>
      pow2ChainCircuit (bmpReflOrA n) (boolMatMulCircuit n) (n * n)
        (by dsimp only [bmpReflOrA]; rw [composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs])
        (by rw [boolMatMulCircuit_numInputs]; ring)
        (boolMatMulCircuit_numOutputs n) (Nat.log 2 (n + 1) + 1)) := by
  let cl := isLogspaceComputableFn_closure
  let nFn : ℕ → (Fin 0 → ℕ) → ℕ := fun n _ => n
  let LFn : ℕ → (Fin 0 → ℕ) → ℕ := fun n _ => Nat.log 2 (n + 1) + 1
  let matBitsFn : ℕ → (Fin 0 → ℕ) → ℕ := fun n _ => n * n
  have hnFn : IsLogspaceComputableFn 0 nFn := cl.2.2.1 0
  have hLFn : IsLogspaceComputableFn 0 LFn :=
    cl.2.2.2.1 0 _ _ (cl.2.2.2.2.2.2.2.2.1 0 _ (cl.2.2.2.1 0 _ _ hnFn (cl.1 0 1))) (cl.1 0 1)
  have hmatBitsFn : IsLogspaceComputableFn 0 matBitsFn := cl.2.2.2.2.2.1 0 _ _ hnFn hnFn
  refine pow2ChainCircuit_preserve_paramDirectGen
    (fun n _ => bmpReflOrA n) (fun n _ => boolMatMulCircuit n) matBitsFn _ _ _ LFn
    bmpReflOrA_gen boolMatMulCircuit_hasParamDirectGen hmatBitsFn hLFn fun K => ?_
  refine ⟨2, fun n _ _ => ?_⟩
  dsimp only [LFn]
  rw [pow_succ']
  have h1 : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  nlinarith

def bmpAllChain (n : ℕ) : BoolCircuit :=
  let L := Nat.log 2 (n + 1) + 1
  let matBits := n * n
  let chainA := pow2ChainCircuit (wirePermCircuit matBits matBits id) (boolMatMulCircuit n) matBits
    wirePermCircuit_numOutputs_eq (by rw [boolMatMulCircuit_numInputs]; ring) (boolMatMulCircuit_numOutputs n) L
  let chainRefl := pow2ChainCircuit (bmpReflOrA n) (boolMatMulCircuit n) matBits
    (by dsimp only [bmpReflOrA]; rw [composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs])
    (by rw [boolMatMulCircuit_numInputs]; ring) (boolMatMulCircuit_numOutputs n) L
  let idConst := constCircuit matBits matBits (bmpIdBoolBits n)
  let reflId := shareParCircuit chainRefl idConst (by
    dsimp only [chainRefl, idConst]
    rw [pow2ChainCircuit_numInputs]
    dsimp only [bmpReflOrA]
    rw [composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs])
  shareParCircuit chainA reflId (by
    dsimp only [chainA, reflId, chainRefl]
    rw [pow2ChainCircuit_numInputs, wirePermCircuit_numInputs, shareParCircuit_numInputs,
      pow2ChainCircuit_numInputs]
    dsimp only [bmpReflOrA]
    rw [composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs])

private lemma bmpAllChain_gen : HasParamDirectCircuitGen 0 (fun n _ => bmpAllChain n) := by
  have hreflId : HasParamDirectCircuitGen 0 (fun n _ =>
      let L := Nat.log 2 (n + 1) + 1
      let matBits := n * n
      let chainRefl := pow2ChainCircuit (bmpReflOrA n) (boolMatMulCircuit n) matBits
        (by dsimp only [bmpReflOrA]; rw [composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs])
        (by rw [boolMatMulCircuit_numInputs]; ring) (boolMatMulCircuit_numOutputs n) L
      let idConst := constCircuit matBits matBits (bmpIdBoolBits n)
      shareParCircuit chainRefl idConst (by
        dsimp only [chainRefl, idConst]
        rw [pow2ChainCircuit_numInputs]
        dsimp only [bmpReflOrA]
        rw [composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs])) :=
    shareParCircuit_preserve_paramDirectGen _ _
      (fun n _ => by
        rw [pow2ChainCircuit_numInputs]
        dsimp only [bmpReflOrA]
        rw [composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs])
      bmpChainRefl_gen bmpIdConst_gen
  exact shareParCircuit_preserve_paramDirectGen _ _
    (fun n _ => by
      rw [pow2ChainCircuit_numInputs, wirePermCircuit_numInputs, shareParCircuit_numInputs,
        pow2ChainCircuit_numInputs]
      dsimp only [bmpReflOrA]
      rw [composeCircuit_numInputs, shareParCircuit_numInputs, constCircuit_numInputs])
    bmpChainA_gen hreflId

def bmpBuildPow (n t : ℕ) : BoolCircuit :=
  let L := Nat.log 2 (n + 1) + 1
  let matBits := n * n
  let ni := (L + 1) * matBits + (L + 1) * matBits + matBits
  let selectK := shareParArrayCircuit ni matBits (L + 1)
    (fun k =>
      let bitOn := (t / 2 ^ k.1) % 2 = 1
      wirePermCircuit ni matBits fun bit =>
        if bitOn then
          ⟨k.1 * matBits + bit.1, by
            dsimp only [ni]
            exact Nat.lt_of_lt_of_le (mul_add_lt_mul_left k.2 bit.2)
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩
        else ⟨(L + 1) * matBits + (L + 1) * matBits + bit.1, Nat.add_lt_add_left bit.2 _⟩)
    (fun _ => wirePermCircuit_numInputs_eq) (fun _ => wirePermCircuit_numOutputs_eq)
  let tree := binaryTreeCombineCircuit (L + 1) matBits (boolMatMulCircuit n)
    (by rw [boolMatMulCircuit_numInputs]; dsimp only [matBits]; ring)
    (boolMatMulCircuit_numOutputs n) (bmpIdBoolBits n)
  composeCircuit selectK tree fun i => Sum.inr ⟨i.1, by
    have hi : i.1 < (L + 1) * matBits :=
      Nat.lt_of_lt_of_eq i.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)
    dsimp only [selectK]; rw [shareParArrayCircuit_numOutputs]; exact hi⟩

private lemma bmpBuildPow_gen : HasParamDirectCircuitGen 1 (fun n a => bmpBuildPow n (a 0)) := by
  let cl := isLogspaceComputableFn_closure
  let nFn : ℕ → (Fin 1 → ℕ) → ℕ := fun n _ => n
  let L1 : ℕ → (Fin 1 → ℕ) → ℕ := fun n _ => Nat.log 2 (n + 1) + 1
  let matBits1 : ℕ → (Fin 1 → ℕ) → ℕ := fun n _ => n * n
  let ni1 : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => (L1 n a + 1) * matBits1 n a + (L1 n a + 1) * matBits1 n a + matBits1 n a
  have hnFn : IsLogspaceComputableFn 1 nFn := cl.2.2.1 1
  have hL1 : IsLogspaceComputableFn 1 L1 :=
    cl.2.2.2.1 1 _ _ (cl.2.2.2.2.2.2.2.2.1 1 _ (cl.2.2.2.1 1 _ _ hnFn (cl.1 1 1))) (cl.1 1 1)
  have hmatBits1 : IsLogspaceComputableFn 1 matBits1 := cl.2.2.2.2.2.1 1 _ _ hnFn hnFn
  have hni1 : IsLogspaceComputableFn 1 ni1 :=
    cl.2.2.2.1 1 _ _
      (cl.2.2.2.1 1 _ _ (cl.2.2.2.2.2.1 1 _ _ (cl.2.2.2.1 1 _ _ hL1 (cl.1 1 1)) hmatBits1)
        (cl.2.2.2.2.2.1 1 _ _ (cl.2.2.2.1 1 _ _ hL1 (cl.1 1 1)) hmatBits1))
      hmatBits1
  let L2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => L1 n fun i => a i.castSucc
  let matBits2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => matBits1 n fun i => a i.castSucc
  let ni2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => ni1 n fun i => a i.castSucc
  have hL2 := isLogspaceComputableFn_weakenLast hL1
  have hmatBits2 := isLogspaceComputableFn_weakenLast hmatBits1
  have hni2 := isLogspaceComputableFn_weakenLast hni1
  let selectWire (n : ℕ) (a : Fin 2 → ℕ) (bit : Fin (n * n)) :
      Fin ((Nat.log 2 (n + 1) + 1 + 1) * (n * n) + (Nat.log 2 (n + 1) + 1 + 1) * (n * n) + n * n) :=
    let t := a 0
    let k := a (Fin.last 1)
    if hk : k < Nat.log 2 (n + 1) + 2 then
      if (t / 2 ^ k) % 2 = 1 then
        ⟨k * (n * n) + bit.1, Nat.lt_of_lt_of_le (mul_add_lt_mul_left hk bit.2)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩
      else ⟨(Nat.log 2 (n + 1) + 2) * (n * n) + (Nat.log 2 (n + 1) + 2) * (n * n) + bit.1, Nat.add_lt_add_left bit.2 _⟩
    else ⟨(Nat.log 2 (n + 1) + 2) * (n * n) + (Nat.log 2 (n + 1) + 2) * (n * n) + bit.1, Nat.add_lt_add_left bit.2 _⟩
  let selectElem : ℕ → (Fin 2 → ℕ) → BoolCircuit := fun n a =>
    wirePermCircuit ((Nat.log 2 (n + 1) + 2) * (n * n) + (Nat.log 2 (n + 1) + 2) * (n * n) + n * n) (n * n)
      (selectWire n a)
  have hselectElem : HasParamDirectCircuitGen 2 selectElem := by
    refine wirePermCircuit_hasParamDirectGen ni2 matBits2 selectWire hni2 hmatBits2 ?_
    let t3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ a => a (Fin.castSucc (0 : Fin 2))
    let k3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ a => a (Fin.castSucc (Fin.last 1))
    let bit3 : ℕ → (Fin 3 → ℕ) → ℕ := fun _ a => a (Fin.last 2)
    let L3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => L2 n fun i => a i.castSucc
    let matBits3 : ℕ → (Fin 3 → ℕ) → ℕ := fun n a => matBits2 n fun i => a i.castSucc
    have hL3 := isLogspaceComputableFn_weakenLast hL2
    have hmatBits3 := isLogspaceComputableFn_weakenLast hmatBits2
    have ht3 : IsLogspaceComputableFn 3 t3 := cl.2.1 3 (Fin.castSucc (0 : Fin 2))
    have hk3 : IsLogspaceComputableFn 3 k3 := cl.2.1 3 (Fin.castSucc (Fin.last 1))
    have hbit3 : IsLogspaceComputableFn 3 bit3 := cl.2.1 3 (Fin.last 2)
    have hbtest3 : IsLogspaceComputableFn 3 fun n a => (t3 n a / 2 ^ k3 n a) % 2 :=
      isLogspaceComputableFn_bitTest t3 k3 ht3 hk3 fun K => ⟨K, fun n a ha => le_of_lt (ha _)⟩
    have hbrT : IsLogspaceComputableFn 3 fun n a => k3 n a * matBits3 n a + bit3 n a :=
      cl.2.2.2.1 3 _ _ (cl.2.2.2.2.2.1 3 _ _ hk3 hmatBits3) hbit3
    have hbrF : IsLogspaceComputableFn 3 fun n a =>
        (L3 n a + 1) * matBits3 n a + (L3 n a + 1) * matBits3 n a + bit3 n a :=
      cl.2.2.2.1 3 _ _
        (cl.2.2.2.1 3 _ _ (cl.2.2.2.2.2.1 3 _ _ (cl.2.2.2.1 3 _ _ hL3 (cl.1 3 1)) hmatBits3)
          (cl.2.2.2.2.2.1 3 _ _ (cl.2.2.2.1 3 _ _ hL3 (cl.1 3 1)) hmatBits3))
        hbit3
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtI_loc hbit3 hmatBits3
        (ifLtI_loc hk3 (cl.2.2.2.1 3 _ _ hL3 (cl.1 3 1))
          (ifEqI_loc hbtest3 (cl.1 3 1) hbrT hbrF) hbrF)
        (cl.1 3 0))
    dsimp only [selectWire, t3, k3, bit3, matBits3, L3, matBits2, L2, matBits1, L1]
    by_cases hbit_lt : a (Fin.last 2) < n * n
    · rw [dif_pos hbit_lt, if_pos hbit_lt]
      by_cases hk_lt : a (Fin.castSucc (Fin.last 1)) < Nat.log 2 (n + 1) + 2
      · have hk_lt' : (fun i : Fin 2 => a i.castSucc) (Fin.last 1) < Nat.log 2 (n + 1) + 2 := hk_lt
        rw [dif_pos hk_lt', if_pos hk_lt]
        by_cases hb1 : (a (Fin.castSucc (0 : Fin 2)) / 2 ^ a (Fin.castSucc (Fin.last 1))) % 2 = 1
        · have hb1' : ((fun i : Fin 2 => a i.castSucc) 0 / 2 ^ (fun i : Fin 2 => a i.castSucc) (Fin.last 1)) % 2 = 1 := hb1
          rw [if_pos hb1', if_pos hb1]
        · have hb1' : ¬ ((fun i : Fin 2 => a i.castSucc) 0 / 2 ^ (fun i : Fin 2 => a i.castSucc) (Fin.last 1)) % 2 = 1 := hb1
          rw [if_neg hb1', if_neg hb1]
      · have hk_lt' : ¬ (fun i : Fin 2 => a i.castSucc) (Fin.last 1) < Nat.log 2 (n + 1) + 2 := hk_lt
        rw [dif_neg hk_lt', if_neg hk_lt]
    · rw [dif_neg hbit_lt, if_neg hbit_lt]
  let selectK : ℕ → (Fin 1 → ℕ) → BoolCircuit := fun n a =>
    shareParArrayCircuit (ni1 n a) (matBits1 n a) (L1 n a + 1)
      (fun k => selectElem n (Fin.snoc a k.1))
      (fun _ => wirePermCircuit_numInputs _ _ _)
      (fun _ => wirePermCircuit_numOutputs _ _ _)
  have hselectK : HasParamDirectCircuitGen 1 selectK :=
    shareParArrayCircuit_preserve_paramDirectGen ni1 matBits1 (fun n a => L1 n a + 1) selectElem
      hni1 hmatBits1 (cl.2.2.2.1 1 _ _ hL1 (cl.1 1 1)) hselectElem
      (fun _ _ _ => wirePermCircuit_numInputs _ _ _)
      (fun _ _ _ => wirePermCircuit_numOutputs _ _ _)
  have hmul1 : HasParamDirectCircuitGen 1 (fun n _ => boolMatMulCircuit n) :=
    hasParamDirectCircuitGen_compVec (fun n (_ : Fin 0 → ℕ) => boolMatMulCircuit n)
      boolMatMulCircuit_hasParamDirectGen (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
  let tree1 : ℕ → (Fin 1 → ℕ) → BoolCircuit := fun n _ =>
    binaryTreeCombineCircuit (Nat.log 2 (n + 1) + 2) (n * n) (boolMatMulCircuit n)
      (by rw [boolMatMulCircuit_numInputs]; ring) (boolMatMulCircuit_numOutputs n) (bmpIdBoolBits n)
  have htree1 : HasParamDirectCircuitGen 1 tree1 := by
    refine binaryTreeCombineCircuit_preserve_paramDirectGen 1 (fun n a => L1 n a + 1) matBits1
      (fun n _ => boolMatMulCircuit n) _ _ (fun n _ => bmpIdBoolBits n)
      (cl.2.2.2.1 1 _ _ hL1 (cl.1 1 1)) hmatBits1 hmul1 ?_
    let n2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n _ => n
    let idx2 : ℕ → (Fin 2 → ℕ) → ℕ := fun _ a => a (Fin.last 1)
    have hn2 : IsLogspaceComputableFn 2 n2 := cl.2.2.1 2
    have hidx2 : IsLogspaceComputableFn 2 idx2 := cl.2.1 2 (Fin.last 1)
    let r2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => if n2 n a = 0 then 0 else idx2 n a / n2 n a
    let c2 : ℕ → (Fin 2 → ℕ) → ℕ := fun n a => if n2 n a = 0 then 0 else idx2 n a % n2 n a
    have hr2 : IsLogspaceComputableFn 2 r2 := cl.2.2.2.2.2.2.1 2 _ _ hidx2 hn2
    have hc2 : IsLogspaceComputableFn 2 c2 := cl.2.2.2.2.2.2.2.1 2 _ _ hidx2 hn2
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtI_loc hidx2 (isLogspaceComputableFn_weakenLast hmatBits1)
        (ifEqI_loc hr2 hc2 (cl.1 2 1) (cl.1 2 0)) (cl.1 2 0))
    dsimp only [idx2, r2, c2, n2, matBits1]
    by_cases hlt : a (Fin.last 1) < n * n
    · have hn0 : n ≠ 0 := by intro h0; subst h0; simp at hlt
      rw [dif_pos hlt, if_pos hlt]
      simp only [hn0, ↓reduceIte]
      by_cases hrc : a (Fin.last 1) / n = a (Fin.last 1) % n
      · have hd : bmpIdBoolBits n ⟨a (Fin.last 1), hlt⟩ = true := by
          dsimp only [bmpIdBoolBits]; rw [if_neg hn0]; exact decide_eq_true hrc
        rw [if_pos hrc]; exact if_pos hd
      · have hd : bmpIdBoolBits n ⟨a (Fin.last 1), hlt⟩ = false := by
          dsimp only [bmpIdBoolBits]; rw [if_neg hn0]; exact decide_eq_false hrc
        rw [if_neg hrc]; exact if_neg (by rw [hd]; decide)
    · rw [dif_neg hlt, if_neg hlt]
  have hcomp := composeCircuit_inr_id_loc selectK tree1 hselectK htree1 (fun n a idx => by
    have hi : idx.1 < (Nat.log 2 (n + 1) + 2) * (n * n) :=
      Nat.lt_of_lt_of_eq idx.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)
    dsimp only [selectK, L1, matBits1]; rw [shareParArrayCircuit_numOutputs]; exact hi)
  refine hasParamDirectCircuitGen_congr_loc (fun n a => ?_) hcomp
  dsimp only [bmpBuildPow]
  refine composeArithmeticCircuit_congr_eq ?_ rfl (fun _ => rfl)
  dsimp only [selectK]
  refine shareParArrayArithmeticCircuit_congr _ _ (Nat.log 2 (n + 1) + 2) _ _ _ _ _ _ fun k => ?_
  refine wirePermArithmeticCircuit_congr rfl fun bit _ _ => ?_
  dsimp only [selectWire]
  have h0 : (Fin.snoc (α := fun _ => ℕ) a k.1) 0 = a 0 := by
    rw [show (0 : Fin 2) = Fin.castSucc (0 : Fin 1) from rfl, Fin.snoc_castSucc]
  simp only [Fin.snoc_last, h0]
  split_ifs with hk <;> first | rfl | exact absurd k.isLt hk

def bmpOutBatch (n : ℕ) : BoolCircuit :=
  let L := Nat.log 2 (n + 1) + 1
  let matBits := n * n
  let ni := (L + 1) * matBits + (L + 1) * matBits + matBits
  let powsBatch := shareParArrayCircuit ni matBits n (fun t : Fin n => bmpBuildPow n t.1)
    (fun _ => by dsimp only [bmpBuildPow]; rw [composeCircuit_numInputs, shareParArrayCircuit_numInputs])
    (fun _ => by dsimp only [bmpBuildPow]; rw [composeCircuit_numOutputs, binaryTreeCombineCircuit_numOutputs])
  let reachMat := wirePermCircuit ni matBits fun bit =>
    ⟨(L + 1) * matBits + L * matBits + bit.1, by
      have h1 := mul_add_lt_mul_left (Nat.lt_succ_self L) bit.2
      calc (L + 1) * matBits + L * matBits + bit.1
          = (L + 1) * matBits + (L * matBits + bit.1) := by ring
        _ < (L + 1) * matBits + (L + 1) * matBits := Nat.add_lt_add_left h1 _
        _ ≤ (L + 1) * matBits + (L + 1) * matBits + matBits := Nat.le_add_right _ _⟩
  shareParCircuit powsBatch reachMat (by
    dsimp only [powsBatch, reachMat]
    rw [shareParArrayCircuit_numInputs, wirePermCircuit_numInputs])

private lemma bmpOutBatch_gen : HasParamDirectCircuitGen 0 (fun n _ => bmpOutBatch n) := by
  let cl := isLogspaceComputableFn_closure
  let nFn : ℕ → (Fin 0 → ℕ) → ℕ := fun n _ => n
  let L0 : ℕ → (Fin 0 → ℕ) → ℕ := fun n _ => Nat.log 2 (n + 1) + 1
  let matBits0 : ℕ → (Fin 0 → ℕ) → ℕ := fun n _ => n * n
  let ni0 : ℕ → (Fin 0 → ℕ) → ℕ := fun n a => (L0 n a + 1) * matBits0 n a + (L0 n a + 1) * matBits0 n a + matBits0 n a
  have hnFn : IsLogspaceComputableFn 0 nFn := cl.2.2.1 0
  have hL0 : IsLogspaceComputableFn 0 L0 :=
    cl.2.2.2.1 0 _ _ (cl.2.2.2.2.2.2.2.2.1 0 _ (cl.2.2.2.1 0 _ _ hnFn (cl.1 0 1))) (cl.1 0 1)
  have hmatBits0 : IsLogspaceComputableFn 0 matBits0 := cl.2.2.2.2.2.1 0 _ _ hnFn hnFn
  have hni0 : IsLogspaceComputableFn 0 ni0 :=
    cl.2.2.2.1 0 _ _
      (cl.2.2.2.1 0 _ _ (cl.2.2.2.2.2.1 0 _ _ (cl.2.2.2.1 0 _ _ hL0 (cl.1 0 1)) hmatBits0)
        (cl.2.2.2.2.2.1 0 _ _ (cl.2.2.2.1 0 _ _ hL0 (cl.1 0 1)) hmatBits0))
      hmatBits0
  have hpows : HasParamDirectCircuitGen 0 (fun n _ =>
      shareParArrayCircuit (ni0 n Fin.elim0) (matBits0 n Fin.elim0) (nFn n Fin.elim0)
        (fun t => bmpBuildPow n (Fin.snoc (α := fun _ => ℕ) Fin.elim0 t.1 0))
        (fun _ => by dsimp only [bmpBuildPow]; rw [composeCircuit_numInputs, shareParArrayCircuit_numInputs])
        (fun _ => by dsimp only [bmpBuildPow]; rw [composeCircuit_numOutputs, binaryTreeCombineCircuit_numOutputs])) :=
    shareParArrayCircuit_preserve_paramDirectGen ni0 matBits0 nFn (fun n a => bmpBuildPow n (a 0))
      hni0 hmatBits0 hnFn bmpBuildPow_gen
      (fun _ _ _ => by dsimp only [bmpBuildPow]; rw [composeCircuit_numInputs, shareParArrayCircuit_numInputs])
      (fun _ _ _ => by dsimp only [bmpBuildPow]; rw [composeCircuit_numOutputs, binaryTreeCombineCircuit_numOutputs])
  have hpows' : HasParamDirectCircuitGen 0 (fun n _ =>
      shareParArrayCircuit ((Nat.log 2 (n + 1) + 2) * (n * n) + (Nat.log 2 (n + 1) + 2) * (n * n) + n * n)
        (n * n) n (fun t : Fin n => bmpBuildPow n t.1)
        (fun _ => by dsimp only [bmpBuildPow]; rw [composeCircuit_numInputs, shareParArrayCircuit_numInputs])
        (fun _ => by dsimp only [bmpBuildPow]; rw [composeCircuit_numOutputs, binaryTreeCombineCircuit_numOutputs])) := by
    refine hasParamDirectCircuitGen_congr_loc (fun n _ => ?_) hpows
    refine shareParArrayArithmeticCircuit_congr _ _ n _ _ _ _ _ _ fun t => ?_
    have h0 : (Fin.snoc (α := fun _ => ℕ) (Fin.elim0 : Fin 0 → ℕ) t.1) 0 = t.1 := by
      rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
    rw [h0]
  have hreach : HasParamDirectCircuitGen 0 (fun n _ =>
      wirePermCircuit ((Nat.log 2 (n + 1) + 2) * (n * n) + (Nat.log 2 (n + 1) + 2) * (n * n) + n * n) (n * n)
        fun bit => ⟨(Nat.log 2 (n + 1) + 2) * (n * n) + (Nat.log 2 (n + 1) + 1) * (n * n) + bit.1, by
          have h1 := mul_add_lt_mul_left (Nat.lt_succ_self (Nat.log 2 (n + 1) + 1)) bit.2
          calc (Nat.log 2 (n + 1) + 2) * (n * n) + (Nat.log 2 (n + 1) + 1) * (n * n) + bit.1
              = (Nat.log 2 (n + 1) + 2) * (n * n) + ((Nat.log 2 (n + 1) + 1) * (n * n) + bit.1) := by ring
            _ < (Nat.log 2 (n + 1) + 2) * (n * n) + (Nat.log 2 (n + 1) + 2) * (n * n) := Nat.add_lt_add_left h1 _
            _ ≤ (Nat.log 2 (n + 1) + 2) * (n * n) + (Nat.log 2 (n + 1) + 2) * (n * n) + n * n := Nat.le_add_right _ _⟩) := by
    refine wirePermCircuit_hasParamDirectGen ni0 matBits0 _ hni0 hmatBits0 ?_
    let L1 : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => L0 n fun i => a i.castSucc
    let matBits1 : ℕ → (Fin 1 → ℕ) → ℕ := fun n a => matBits0 n fun i => a i.castSucc
    have hL1 := isLogspaceComputableFn_weakenLast hL0
    have hmatBits1 := isLogspaceComputableFn_weakenLast hmatBits0
    let bit1 : ℕ → (Fin 1 → ℕ) → ℕ := fun _ a => a (Fin.last 0)
    have hbr : IsLogspaceComputableFn 1 fun n a =>
        (L1 n a + 1) * matBits1 n a + L1 n a * matBits1 n a + bit1 n a :=
      cl.2.2.2.1 1 _ _
        (cl.2.2.2.1 1 _ _ (cl.2.2.2.2.2.1 1 _ _ (cl.2.2.2.1 1 _ _ hL1 (cl.1 1 1)) hmatBits1)
          (cl.2.2.2.2.2.1 1 _ _ hL1 hmatBits1))
        (cl.2.1 1 (Fin.last 0))
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (ifLtI_loc (cl.2.1 1 (Fin.last 0)) hmatBits1 hbr (cl.1 1 0))
    dsimp only [L1, L0, matBits1, matBits0, bit1]
    by_cases hlt : a (Fin.last 0) < n * n
    · rw [dif_pos hlt, if_pos hlt]
    · rw [dif_neg hlt, if_neg hlt]
  have hcomb := shareParCircuit_preserve_paramDirectGen _ _ (fun n _ => by
    rw [shareParArrayCircuit_numInputs, wirePermCircuit_numInputs]) hpows' hreach
  exact hasParamDirectCircuitGen_congr_loc (fun n _ => rfl) hcomb

lemma boolMatPowBatchCircuit_hasParamDirectGen :
    HasParamDirectCircuitGen 0 (fun n _ => boolMatPowBatchCircuit n) := by
  have hcomp := composeCircuit_inr_id_loc (fun n _ => bmpAllChain n) (fun n _ => bmpOutBatch n)
    bmpAllChain_gen bmpOutBatch_gen (fun n _ idx => by
      dsimp only [bmpOutBatch, bmpAllChain] at idx ⊢
      have hi : idx.1 < (Nat.log 2 (n + 1) + 2) * (n * n) + (Nat.log 2 (n + 1) + 2) * (n * n) + n * n := by
        have hlt : idx.1 < (Nat.log 2 (n + 1) + 1 + 1) * (n * n) + (Nat.log 2 (n + 1) + 1 + 1) * (n * n) + n * n :=
          Nat.lt_of_lt_of_eq idx.2 ((shareParCircuit_numInputs _ _ _).trans (shareParArrayCircuit_numInputs _ _ _ _ _ _))
        exact Nat.lt_of_lt_of_eq hlt (by ring)
      rw [shareParCircuit_numOutputs, pow2ChainCircuit_numOutputs, shareParCircuit_numOutputs,
        pow2ChainCircuit_numOutputs, constCircuit_numOutputs]
      exact Nat.lt_of_lt_of_eq hi (by ring))
  refine hasParamDirectCircuitGen_congr_loc (fun n _ => ?_) hcomp
  dsimp only [boolMatPowBatchCircuit, bmpAllChain, bmpOutBatch]
  refine composeArithmeticCircuit_congr_eq ?_ ?_ (fun _ => rfl)
  · refine shareParArithmeticCircuit_congr_eq (pow2ChainCircuit_congr_eq _ _ rfl rfl) (shareParArithmeticCircuit_congr_eq ?_ rfl)
    exact pow2ChainCircuit_congr_eq _ _ (by dsimp only [bmpReflOrA]; rfl) rfl
  · refine shareParArithmeticCircuit_congr_eq (shareParArrayArithmeticCircuit_congr _ _ n _ _ _ _ _ _ fun t => ?_) rfl
    dsimp only [bmpBuildPow]
    refine composeArithmeticCircuit_congr_eq (shareParArrayArithmeticCircuit_congr _ _ (Nat.log 2 (n + 1) + 2) _ _ _ _ _ _ fun k => ?_)
      (binaryTreeCombineCircuit_congr_eq _ _ rfl rfl) (fun _ => rfl)
    exact wirePermArithmeticCircuit_congr rfl fun bit _ _ => by split_ifs <;> rfl

/-- `boolMatPowBatchCircuit n` computes `A^0, ..., A^{n-1}` and `(I ∨ A)^n` in polynomial size,
`O(log² n)` depth, and `HasParamDirectCircuitGen 0`. -/
lemma boolMatPowBatchCircuit_correct_and_uniform :
    (∀ n (A : Fin n → Fin n → Bool) (x : Fin (n * n) → Bool),
      (∀ i j : Fin n, x ⟨i.1 * n + j.1, mul_add_lt_mul_left i.2 j.2⟩ = A i j) →
      (∀ (t : Fin n) (i j : Fin n),
        (boolMatPowBatchCircuit n).eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (boolMatPowBatchCircuit_numInputs n)⟩)
          ⟨t.1 * (n * n) + i.1 * n + j.1, by
            simp only [boolMatPowBatchCircuit_numOutputs]
            have h := mul_add_lt_mul_left t.2 (mul_add_lt_mul_left i.2 j.2)
            have hle : n * (n * n) ≤ (n + 1) * (n * n) := Nat.mul_le_mul_right _ (Nat.le_succ n)
            exact lt_of_lt_of_le (by simpa [add_assoc] using h) hle⟩ = boolMatPow A t.1 i j) ∧
      (∀ i j : Fin n,
        (boolMatPowBatchCircuit n).eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (boolMatPowBatchCircuit_numInputs n)⟩)
          ⟨n * (n * n) + i.1 * n + j.1, by
            simp only [boolMatPowBatchCircuit_numOutputs]
            have h1 := mul_add_lt_mul_left i.2 j.2
            calc n * (n * n) + i.1 * n + j.1
                = n * (n * n) + (i.1 * n + j.1) := by ring
              _ < n * (n * n) + n * n := Nat.add_lt_add_left h1 _
              _ = (n + 1) * (n * n) := by ring⟩ = boolMatPow (fun a b => decide (a = b) || A a b) n i j)) ∧
    HasParamDirectCircuitGen 0 (fun n _ => boolMatPowBatchCircuit n) ∧
    (∃ p : Polynomial ℕ, ∀ n, (boolMatPowBatchCircuit n).size ≤ p.eval n) ∧
    (∃ c : ℕ, ∀ n, (boolMatPowBatchCircuit n).circuitDepth ≤ c * (Nat.log 2 (n + 2)) ^ 2) := by
  refine ⟨?_, boolMatPowBatchCircuit_hasParamDirectGen, ?_, ?_⟩
  · intro n A x hx
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨fun t _ _ => Fin.elim0 t, fun i _ => Fin.elim0 i⟩
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    let L := Nat.log 2 (n + 1) + 1
    let matBits := n * n
    have hmat_pos : 0 < matBits := Nat.mul_pos hn_pos hn_pos
    have hn_lt_powL : n < 2 ^ L :=
      lt_of_lt_of_le (Nat.lt_succ_self n) (le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 1)))
    let idBoolBits : Fin matBits → Bool := fun idx =>
      if hn0' : n = 0 then false else decide (idx.1 / n = idx.1 % n)
    let inv : (Fin matBits → Bool) → BoolMat n := fun v =>
      ⟨fun i j => v ⟨i.1 * n + j.1, mul_add_lt_mul_left i.2 j.2⟩⟩
    have h_id : inv idBoolBits = 1 := by
      ext i j
      dsimp only [inv, idBoolBits]
      rw [dif_neg hn0]
      have hdiv : (i.1 * n + j.1) / n = i.1 := by
        rw [mul_comm i.1 n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt j.2, add_zero]
      have hmod : (i.1 * n + j.1) % n = j.1 := by
        rw [mul_comm i.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      rw [hdiv, hmod]
      change decide (i.1 = j.1) = decide (i = j)
      simp [Fin.ext_iff]
    have h_mul : ∀ v : Fin (2 * matBits) → Bool,
        inv (fun o => (boolMatMulCircuit n).eval
          (fun u => v ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by rw [boolMatMulCircuit_numInputs]; dsimp only [matBits]; ring)⟩)
          ⟨o.1, Nat.lt_of_lt_of_eq o.2 (boolMatMulCircuit_numOutputs n).symm⟩) =
        inv (fun i => v ⟨i.1, by omega⟩) * inv (fun i => v ⟨matBits + i.1, by omega⟩) := by
      intro v
      ext r0 c0
      exact boolMatMulCircuit_eval n _ _ (fun u => v ⟨u.1, by
        have := u.2
        dsimp only [matBits]
        rw [show 2 * (n * n) = 2 * n * n by ring]
        exact this⟩) (fun _ _ => rfl) (fun _ _ => rfl) r0 c0
    let idPerm := wirePermCircuit matBits matBits id
    let reflOrA := composeCircuit
      (shareParCircuit (constCircuit matBits matBits idBoolBits) idPerm
        (by rw [constCircuit_numInputs, wirePermCircuit_numInputs]))
      (bitwiseOpCircuit matBits false)
      (fun i => Sum.inr ⟨i.1, by
        have hi : i.1 < 2 * matBits := Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs matBits false)
        rw [shareParCircuit_numOutputs, constCircuit_numOutputs, wirePermCircuit_numOutputs, ← two_mul]
        exact hi⟩)
    have hmulIn : (boolMatMulCircuit n).numInputs = 2 * matBits := by rw [boolMatMulCircuit_numInputs]; ring
    have hmulOut : (boolMatMulCircuit n).numOutputs = matBits := boolMatMulCircuit_numOutputs n
    have hreflOrA_out : reflOrA.numOutputs = matBits :=
      composeCircuit_numOutputs_eq (bitwiseOpCircuit_numOutputs matBits false)
    let chainA := pow2ChainCircuit idPerm (boolMatMulCircuit n) matBits
      wirePermCircuit_numOutputs_eq hmulIn hmulOut L
    let chainRefl := pow2ChainCircuit reflOrA (boolMatMulCircuit n) matBits
      hreflOrA_out hmulIn hmulOut L
    let idConst := constCircuit matBits matBits idBoolBits
    have hchainA_in : chainA.numInputs = matBits :=
      (pow2ChainCircuit_numInputs idPerm (boolMatMulCircuit n) matBits
        wirePermCircuit_numOutputs_eq hmulIn hmulOut L).trans wirePermCircuit_numInputs_eq
    have hreflOrA_in : reflOrA.numInputs = matBits :=
      composeCircuit_numInputs_eq (shareParCircuit_numInputs_eq constCircuit_numInputs_eq)
    have hchainRefl_in : chainRefl.numInputs = matBits :=
      (pow2ChainCircuit_numInputs reflOrA (boolMatMulCircuit n) matBits
        hreflOrA_out hmulIn hmulOut L).trans hreflOrA_in
    let reflId := shareParCircuit chainRefl idConst (hchainRefl_in.trans constCircuit_numInputs_eq.symm)
    have hreflId_in : reflId.numInputs = matBits := shareParCircuit_numInputs_eq hchainRefl_in
    let allChain := shareParCircuit chainA reflId (hchainA_in.trans hreflId_in.symm)
    have hallChain_in : allChain.numInputs = matBits := shareParCircuit_numInputs_eq hchainA_in
    have hallChain_out : allChain.numOutputs = (L + 1) * matBits + ((L + 1) * matBits + matBits) :=
      shareParCircuit_numOutputs_eq (pow2ChainCircuit_numOutputs _ _ _ _ _ _ _)
        (shareParCircuit_numOutputs_eq (pow2ChainCircuit_numOutputs _ _ _ _ _ _ _) constCircuit_numOutputs_eq)
    let xInA : Fin chainA.numInputs → Bool := fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 hchainA_in⟩
    let xInR : Fin chainRefl.numInputs → Bool := fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 hchainRefl_in⟩
    have hid_inv : inv (fun bit => idPerm.eval (fun u => xInA ⟨u.1, Nat.lt_of_lt_of_eq u.2 (pow2ChainCircuit_numInputs _ _ _ _ _ _ _).symm⟩)
        ⟨bit.1, Nat.lt_of_lt_of_eq bit.2 wirePermCircuit_numOutputs_eq.symm⟩) = ⟨A⟩ := by
      ext r0 c0; dsimp only [inv, idPerm]
      let fA : Fin matBits → Bool := fun u => xInA ⟨u.1, Nat.lt_of_lt_of_eq u.2 hchainA_in.symm⟩
      refine (arithmeticCircuit_eval_congr rfl _ (fun u => fA ⟨u.1, Nat.lt_of_lt_of_eq u.2 wirePermCircuit_numInputs_eq⟩)
        (fun _ _ _ => rfl) _ ⟨r0.1 * n + c0.1, by rw [wirePermCircuit_numOutputs]; exact mul_add_lt_mul_left r0.2 c0.2⟩ rfl).trans ?_
      exact (wirePermCircuit_eval_fin matBits matBits id fA ⟨r0.1 * n + c0.1, mul_add_lt_mul_left r0.2 c0.2⟩).trans (hx r0 c0)
    let reflA : Fin n → Fin n → Bool := fun a b => decide (a = b) || A a b
    have hrefl_inv : inv (fun bit => reflOrA.eval (fun u => xInR ⟨u.1, Nat.lt_of_lt_of_eq u.2 (pow2ChainCircuit_numInputs _ _ _ _ _ _ _).symm⟩)
        ⟨bit.1, Nat.lt_of_lt_of_eq bit.2 hreflOrA_out.symm⟩) = ⟨reflA⟩ := by
      ext r0 c0; dsimp only [inv, reflOrA]
      let sp := shareParCircuit idConst idPerm (by rw [constCircuit_numInputs, wirePermCircuit_numInputs])
      have hsp_in : sp.numInputs = matBits := shareParCircuit_numInputs_eq constCircuit_numInputs_eq
      have hsp_out : sp.numOutputs = matBits + matBits :=
        shareParCircuit_numOutputs_eq constCircuit_numOutputs_eq wirePermCircuit_numOutputs_eq
      let midIn : Fin sp.numInputs → Bool :=
        fun u => xInR ⟨u.1, Nat.lt_of_lt_of_eq u.2 ((pow2ChainCircuit_numInputs reflOrA (boolMatMulCircuit n) matBits
          hreflOrA_out hmulIn hmulOut L).trans (composeCircuit_numInputs _ _ _)).symm⟩
      refine (composeCircuit_eval _ _ _ _ _).trans ?_
      refine (arithmeticCircuit_eval_congr rfl _ (fun i =>
        sp.eval midIn ⟨i.1, Nat.lt_of_lt_of_eq i.2 (by rw [bitwiseOpCircuit_numInputs, hsp_out, ← two_mul])⟩)
        (fun _ _ _ => rfl) _ ⟨r0.1 * n + c0.1, by rw [bitwiseOpCircuit_numOutputs]; exact mul_add_lt_mul_left r0.2 c0.2⟩ rfl).trans ?_
      rw [bitwiseOpCircuit_eval matBits false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : sp.eval midIn ⟨r0.1 * n + c0.1, by
          rw [hsp_out]; exact lt_trans (mul_add_lt_mul_left r0.2 c0.2) (by omega)⟩ =
          idBoolBits ⟨r0.1 * n + c0.1, mul_add_lt_mul_left r0.2 c0.2⟩ := by
        refine (shareParCircuit_eval idConst idPerm _ _ _).trans ?_
        rw [dif_pos (by rw [constCircuit_numOutputs]; exact mul_add_lt_mul_left r0.2 c0.2)]
        exact constCircuit_eval matBits matBits idBoolBits _ _
      have h2 : sp.eval midIn ⟨matBits + (r0.1 * n + c0.1), by
          rw [hsp_out]; have := mul_add_lt_mul_left r0.2 c0.2; omega⟩ = A r0 c0 := by
        refine (shareParCircuit_eval idConst idPerm _ _ _).trans ?_
        have hnot : ¬ matBits + (r0.1 * n + c0.1) < idConst.numOutputs := by
          rw [constCircuit_numOutputs]; omega
        rw [dif_neg hnot]
        have hsub : matBits + (r0.1 * n + c0.1) - idConst.numOutputs = r0.1 * n + c0.1 := by
          rw [constCircuit_numOutputs]; omega
        let fR : Fin matBits → Bool := fun u => midIn ⟨u.1, Nat.lt_of_lt_of_eq u.2 hsp_in.symm⟩
        refine (arithmeticCircuit_eval_congr rfl _ (fun u => fR ⟨u.1, Nat.lt_of_lt_of_eq u.2 wirePermCircuit_numInputs_eq⟩)
          (fun _ _ _ => rfl) _ ⟨r0.1 * n + c0.1, by rw [wirePermCircuit_numOutputs]; exact mul_add_lt_mul_left r0.2 c0.2⟩ hsub).trans ?_
        exact (wirePermCircuit_eval_fin matBits matBits id fR ⟨r0.1 * n + c0.1, mul_add_lt_mul_left r0.2 c0.2⟩).trans (hx r0 c0)
      have hdiv : (r0.1 * n + c0.1) / n = r0.1 := by
        rw [mul_comm r0.1 n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt c0.2, add_zero]
      have hmod : (r0.1 * n + c0.1) % n = c0.1 := by
        rw [mul_comm r0.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt c0.2]
      have hid_eq : idBoolBits ⟨r0.1 * n + c0.1, mul_add_lt_mul_left r0.2 c0.2⟩ = decide (r0 = c0) := by
        dsimp only [idBoolBits]; rw [dif_neg hn0]; simp [hdiv, hmod, Fin.ext_iff]
      dsimp only [reflA]
      rw [h1, h2, hid_eq]
    have hmul_pow2A : ∀ v : Fin (2 * matBits) → Bool,
        inv (fun o => (boolMatMulCircuit n).eval (fun i => v ⟨i.1, Nat.lt_of_lt_of_eq i.2 hmulIn⟩)
          ⟨o.1, Nat.lt_of_lt_of_eq o.2 hmulOut.symm⟩) =
        inv (fun i => v ⟨i.1, by omega⟩) * inv (fun i => v ⟨matBits + i.1, by omega⟩) :=
      fun v => by simpa using h_mul v
    let allVec : Fin ((L + 1) * matBits + ((L + 1) * matBits + matBits)) → Bool := fun idx =>
      allChain.eval (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 hallChain_in⟩)
        ⟨idx.1, Nat.lt_of_lt_of_eq idx.2 hallChain_out.symm⟩
    have hslotA : ∀ k : Fin (L + 1),
        inv (fun bit => allVec ⟨k.1 * matBits + bit.1, by
          have := mul_add_lt_mul_left k.2 bit.2; omega⟩) = (⟨A⟩ : BoolMat n) ^ 2 ^ k.1 := by
      intro k
      have hslice : (fun bit : Fin matBits => allVec ⟨k.1 * matBits + bit.1, by
          have := mul_add_lt_mul_left k.2 bit.2; omega⟩) =
          (fun bit : Fin matBits => chainA.eval xInA ⟨k.1 * matBits + bit.1, by
            rw [pow2ChainCircuit_numOutputs]; exact mul_add_lt_mul_left k.2 bit.2⟩) := by
        funext bit
        dsimp only [allVec, allChain]
        refine (shareParCircuit_eval chainA reflId _ _ _).trans ?_
        rw [dif_pos (by rw [pow2ChainCircuit_numOutputs]; exact mul_add_lt_mul_left k.2 bit.2)]
        exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
      rw [hslice]
      have hpow := pow2ChainCircuit_eval_hom (M := BoolMat n) idPerm (boolMatMulCircuit n) matBits
        wirePermCircuit_numOutputs_eq hmulIn hmulOut inv hmul_pow2A L k xInA
      rw [hid_inv] at hpow
      exact hpow
    have hslotRefl : ∀ k : Fin (L + 1),
        inv (fun bit => allVec ⟨(L + 1) * matBits + k.1 * matBits + bit.1, by
          have := mul_add_lt_mul_left k.2 bit.2; omega⟩) = (⟨reflA⟩ : BoolMat n) ^ 2 ^ k.1 := by
      intro k
      have hslice : (fun bit : Fin matBits => allVec ⟨(L + 1) * matBits + k.1 * matBits + bit.1, by
          have := mul_add_lt_mul_left k.2 bit.2; omega⟩) =
          (fun bit : Fin matBits => chainRefl.eval xInR ⟨k.1 * matBits + bit.1, by
            rw [pow2ChainCircuit_numOutputs]; exact mul_add_lt_mul_left k.2 bit.2⟩) := by
        funext bit
        dsimp only [allVec, allChain]
        refine (shareParCircuit_eval chainA reflId _ _ _).trans ?_
        have hnot1 : ¬ (L + 1) * matBits + k.1 * matBits + bit.1 < chainA.numOutputs := by
          rw [pow2ChainCircuit_numOutputs]; omega
        rw [dif_neg hnot1]
        have hsub1 : (L + 1) * matBits + k.1 * matBits + bit.1 - chainA.numOutputs = k.1 * matBits + bit.1 := by
          rw [pow2ChainCircuit_numOutputs]; omega
        have hlt_reflId : k.1 * matBits + bit.1 < reflId.numOutputs := by
          have h1 := mul_add_lt_mul_left k.2 bit.2
          dsimp only [reflId]
          rw [shareParCircuit_numOutputs, pow2ChainCircuit_numOutputs, constCircuit_numOutputs]
          omega
        refine (arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ ⟨k.1 * matBits + bit.1, hlt_reflId⟩ hsub1).trans ?_
        refine (shareParCircuit_eval chainRefl idConst _ _ _).trans ?_
        rw [dif_pos (by rw [pow2ChainCircuit_numOutputs]; exact mul_add_lt_mul_left k.2 bit.2)]
        exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl
      rw [hslice]
      have hpow := pow2ChainCircuit_eval_hom (M := BoolMat n) reflOrA (boolMatMulCircuit n) matBits
        hreflOrA_out hmulIn hmulOut inv hmul_pow2A L k xInR
      rw [hrefl_inv] at hpow
      exact hpow
    have hslot_id : (fun bit : Fin matBits => allVec ⟨(L + 1) * matBits + (L + 1) * matBits + bit.1, by
        have := bit.2; omega⟩) = idBoolBits := by
      funext bit
      dsimp only [allVec, allChain]
      refine (shareParCircuit_eval chainA reflId _ _ _).trans ?_
      have hnot1 : ¬ (L + 1) * matBits + (L + 1) * matBits + bit.1 < chainA.numOutputs := by
        rw [pow2ChainCircuit_numOutputs]; omega
      rw [dif_neg hnot1]
      have hsub1 : (L + 1) * matBits + (L + 1) * matBits + bit.1 - chainA.numOutputs =
          (L + 1) * matBits + bit.1 := by
        rw [pow2ChainCircuit_numOutputs]; omega
      have hlt_reflId : (L + 1) * matBits + bit.1 < reflId.numOutputs := by
        have := bit.2
        dsimp only [reflId]
        rw [shareParCircuit_numOutputs, pow2ChainCircuit_numOutputs, constCircuit_numOutputs]
        omega
      refine (arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ ⟨(L + 1) * matBits + bit.1, hlt_reflId⟩ hsub1).trans ?_
      refine (shareParCircuit_eval chainRefl idConst _ _ _).trans ?_
      have hnot2 : ¬ (L + 1) * matBits + bit.1 < chainRefl.numOutputs := by
        rw [pow2ChainCircuit_numOutputs]; omega
      rw [dif_neg hnot2]
      have hsub2 : (L + 1) * matBits + bit.1 - chainRefl.numOutputs = bit.1 := by
        rw [pow2ChainCircuit_numOutputs]; omega
      refine (arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ ⟨bit.1, by
        dsimp only [idConst]; rw [constCircuit_numOutputs]; exact bit.2⟩ hsub2).trans ?_
      exact constCircuit_eval matBits matBits idBoolBits _ _
    constructor
    · intro t i j
      let ni := (L + 1) * matBits + (L + 1) * matBits + matBits
      let selectK := shareParArrayCircuit ni matBits (L + 1)
        (fun k =>
          let bitOn := (t.1 / 2 ^ k.1) % 2 = 1
          wirePermCircuit ni matBits fun bit =>
            if bitOn then
              ⟨k.1 * matBits + bit.1, Nat.lt_of_lt_of_le (mul_add_lt_mul_left k.2 bit.2)
                (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩
            else ⟨(L + 1) * matBits + (L + 1) * matBits + bit.1, Nat.add_lt_add_left bit.2 _⟩)
        (fun _ => wirePermCircuit_numInputs_eq) (fun _ => wirePermCircuit_numOutputs_eq)
      let tree := binaryTreeCombineCircuit (L + 1) matBits (boolMatMulCircuit n)
        hmulIn hmulOut idBoolBits
      let powT := composeCircuit selectK tree fun i_1 => Sum.inr ⟨i_1.1, by
        have hi : i_1.1 < (L + 1) * matBits :=
          Nat.lt_of_lt_of_eq i_1.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)
        dsimp only [selectK]; rw [shareParArrayCircuit_numOutputs]; exact hi⟩
      let powTVec : Fin matBits → Bool := fun bit =>
        powT.eval (fun u => allVec ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by
          dsimp only [powT, selectK]; rw [composeCircuit_numInputs, shareParArrayCircuit_numInputs]; dsimp only [ni]; omega)⟩)
          ⟨bit.1, Nat.lt_of_lt_of_eq bit.2 (by
            dsimp only [powT]; rw [composeCircuit_numOutputs, binaryTreeCombineCircuit_numOutputs])⟩
      have hbatch_eq : (boolMatPowBatchCircuit n).eval
          (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (boolMatPowBatchCircuit_numInputs n)⟩)
          ⟨t.1 * (n * n) + i.1 * n + j.1, by
            simp only [boolMatPowBatchCircuit_numOutputs]
            have h := mul_add_lt_mul_left t.2 (mul_add_lt_mul_left i.2 j.2)
            have hle : n * (n * n) ≤ (n + 1) * (n * n) := Nat.mul_le_mul_right _ (Nat.le_succ n)
            exact lt_of_lt_of_le (by simpa [add_assoc] using h) hle⟩ =
          powTVec ⟨i.1 * n + j.1, mul_add_lt_mul_left i.2 j.2⟩ := by
        dsimp only [boolMatPowBatchCircuit]
        refine (composeCircuit_eval _ _ _ _ _).trans ?_
        refine (shareParCircuit_eval _ _ _ _ _).trans ?_
        have hlt_pow : t.1 * (n * n) + i.1 * n + j.1 < n * matBits := by
          have := mul_add_lt_mul_left t.2 (mul_add_lt_mul_left i.2 j.2)
          simpa [matBits, add_assoc] using this
        rw [dif_pos (by rw [shareParArrayCircuit_numOutputs]; exact hlt_pow)]
        refine (shareParArrayCircuit_eval _ matBits n _ _ _ _ _).trans ?_
        have hidx_nat : t.1 * (n * n) + i.1 * n + j.1 = t.1 * matBits + (i.1 * n + j.1) := by
          dsimp only [matBits]; ring
        have hrem : i.1 * n + j.1 < matBits := mul_add_lt_mul_left i.2 j.2
        have hdiv : (t.1 * (n * n) + i.1 * n + j.1) / matBits = t.1 := by
          rw [hidx_nat, mul_comm t.1 matBits, Nat.mul_add_div hmat_pos, Nat.div_eq_of_lt hrem, add_zero]
        have hmod : (t.1 * (n * n) + i.1 * n + j.1) % matBits = i.1 * n + j.1 := by
          rw [hidx_nat, mul_comm t.1 matBits, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
        dsimp only [powTVec]
        refine arithmeticCircuit_eval_congr ?_ _ _ (fun _ _ _ => by
          dsimp only [allVec]; exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl) _ _ hmod
        dsimp only [powT, selectK, tree]
        refine composeArithmeticCircuit_congr_eq (shareParArrayArithmeticCircuit_congr _ _ (L + 1) _ _ _ _ _ _ fun k =>
          wirePermArithmeticCircuit_congr rfl fun _ _ _ => by simp only [hdiv]; split_ifs <;> rfl)
          rfl (fun _ => rfl)
      have htree_pow : inv powTVec = (⟨A⟩ : BoolMat n) ^ t.1 := by
        let selectOut : Fin ((L + 1) * matBits) → Bool := fun idx =>
          selectK.eval (fun u => allVec ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by
            dsimp only [selectK, ni]; rw [shareParArrayCircuit_numInputs]; omega)⟩)
            ⟨idx.1, Nat.lt_of_lt_of_eq idx.2 (by dsimp only [selectK]; rw [shareParArrayCircuit_numOutputs])⟩
        have hpowT_tree : powTVec = fun bit : Fin matBits =>
            tree.eval (fun u => selectOut ⟨u.1, Nat.lt_of_lt_of_eq u.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)⟩)
              ⟨bit.1, Nat.lt_of_lt_of_eq bit.2 (binaryTreeCombineCircuit_numOutputs _ _ _ _ _ _).symm⟩ := by
          funext bit; dsimp only [powTVec, powT]
          refine (composeCircuit_eval selectK tree _ _ _).trans ?_
          exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => by
            dsimp only [selectOut]; exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ rfl) _ _ rfl
        have htree_prod := binaryTreeCombineCircuit_eval_hom (M := BoolMat n) (L + 1) matBits (boolMatMulCircuit n)
          hmulIn hmulOut idBoolBits inv h_id hmul_pow2A
          (fun u => selectOut ⟨u.1, Nat.lt_of_lt_of_eq u.2 (binaryTreeCombineCircuit_numInputs _ _ _ _ _ _)⟩)
        rw [← hpowT_tree] at htree_prod
        rw [htree_prod]
        have hfact : ∀ k : Fin (L + 1),
            inv (fun j0 : Fin matBits => selectOut ⟨k.1 * matBits + j0.1, by
              have hk := k.isLt; have hj := j0.isLt; nlinarith⟩) =
            if (t.1 / 2 ^ k.1) % 2 = 1 then (⟨A⟩ : BoolMat n) ^ 2 ^ k.1 else 1 := by
          intro k
          have hsel : (fun j0 : Fin matBits => selectOut ⟨k.1 * matBits + j0.1, by
              have hk := k.isLt; have hj := j0.isLt; nlinarith⟩) =
              fun j0 : Fin matBits => if (t.1 / 2 ^ k.1) % 2 = 1 then
                allVec ⟨k.1 * matBits + j0.1,
                  lt_of_lt_of_le (mul_add_lt_mul_left k.2 j0.2) (Nat.le_add_right _ _)⟩
              else allVec ⟨(L + 1) * matBits + (L + 1) * matBits + j0.1, by
                  rw [add_assoc]; exact Nat.add_lt_add_left (Nat.add_lt_add_left j0.2 _) _⟩ := by
            funext j0
            dsimp only [selectOut, selectK]
            refine (shareParArrayCircuit_eval ni matBits (L + 1) _ _ _ _ _).trans ?_
            have hdivk : (k.1 * matBits + j0.1) / matBits = k.1 := by
              rw [mul_comm k.1 matBits, Nat.mul_add_div hmat_pos, Nat.div_eq_of_lt j0.2, add_zero]
            have hmodk : (k.1 * matBits + j0.1) % matBits = j0.1 := by
              rw [mul_comm k.1 matBits, Nat.mul_add_mod, Nat.mod_eq_of_lt j0.2]
            have hkeq : (⟨(k.1 * matBits + j0.1) / matBits, Nat.div_lt_of_lt_mul (by
                rw [mul_comm matBits (L + 1)]; exact mul_add_lt_mul_left k.2 j0.2)⟩ : Fin (L + 1)) = k := Fin.ext hdivk
            let allVecNi : Fin ni → Bool := fun u => allVec ⟨u.1, Nat.lt_of_lt_of_eq u.2 (by dsimp only [ni]; ring)⟩
            refine (arithmeticCircuit_eval_congr (by rw [hkeq]) _ (fun u => allVecNi ⟨u.1, Nat.lt_of_lt_of_eq u.2 (wirePermCircuit_numInputs _ _ _)⟩)
              (fun _ _ _ => rfl) _ ⟨j0.1, Nat.lt_of_lt_of_eq j0.2 wirePermCircuit_numOutputs_eq.symm⟩ hmodk).trans ?_
            refine (wirePermCircuit_eval_fin ni matBits _ allVecNi j0).trans ?_
            dsimp only [allVecNi]
            by_cases hb : t.1 / 2 ^ k.1 % 2 = 1
            · rw [if_pos (by rw [hdivk]; exact hb), if_pos hb]
              congr 1; ext; dsimp only; rw [hdivk]
            · rw [if_neg (by rw [hdivk]; exact hb), if_neg hb]
          rw [hsel]
          by_cases hb : (t.1 / 2 ^ k.1) % 2 = 1
          · simp only [hb, ↓reduceIte]; exact hslotA k
          · simp only [hb, ↓reduceIte]; rw [show inv _ = inv idBoolBits from congrArg inv hslot_id, h_id]
        have hlist : (List.ofFn fun k : Fin (L + 1) =>
              inv (fun j0 : Fin matBits => selectOut ⟨k.1 * matBits + j0.1, mul_add_lt_mul_left k.2 j0.2⟩)) =
            List.ofFn (fun k : Fin (L + 1) => (⟨A⟩ : BoolMat n) ^ (if (t.1 / 2 ^ k.1) % 2 = 1 then 2 ^ k.1 else 0)) := by
          congr 1; funext k
          simpa using (by
            have h := hfact k
            split_ifs with hb
            · simp only [hb, ↓reduceIte] at h ⊢; exact h
            · simp only [hb, ↓reduceIte] at h ⊢; exact h)
        have hpow_sum : ∀ m (f : Fin m → ℕ),
            (List.ofFn fun k : Fin m => (⟨A⟩ : BoolMat n) ^ (f k)).prod = (⟨A⟩ : BoolMat n) ^ (∑ k : Fin m, f k) := by
          intro m f
          induction m with
          | zero => simp
          | succ m ih =>
            rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, ih (fun k => f k.succ), pow_add]
        rw [hlist, hpow_sum, binary_nat_sum L t.1 (lt_trans (lt_trans t.2 hn_lt_powL)
          (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self L)))]
      rw [hbatch_eq]
      have hentry := congrArg (fun M : BoolMat n => M.mat i j) htree_pow
      rw [boolMat_pow_eq] at hentry
      exact hentry
    · intro i j
      have hbatch_eq : (boolMatPowBatchCircuit n).eval
          (fun u => x ⟨u.1, Nat.lt_of_lt_of_eq u.2 (boolMatPowBatchCircuit_numInputs n)⟩)
          ⟨n * (n * n) + i.1 * n + j.1, by
            simp only [boolMatPowBatchCircuit_numOutputs]
            have h1 := mul_add_lt_mul_left i.2 j.2
            calc n * (n * n) + i.1 * n + j.1
                = n * (n * n) + (i.1 * n + j.1) := by ring
              _ < n * (n * n) + n * n := Nat.add_lt_add_left h1 _
              _ = (n + 1) * (n * n) := by ring⟩ =
          allVec ⟨(L + 1) * matBits + L * matBits + (i.1 * n + j.1), by
            have h1 := mul_add_lt_mul_left (Nat.lt_succ_self L) (mul_add_lt_mul_left i.2 j.2)
            rw [add_assoc]
            exact Nat.add_lt_add_left (lt_of_lt_of_le h1 (Nat.le_add_right _ _)) _⟩ := by
        dsimp only [boolMatPowBatchCircuit]
        refine (composeCircuit_eval _ _ _ _ _).trans ?_
        refine (shareParCircuit_eval _ _ _ _ _).trans ?_
        rw [dif_neg (by rw [shareParArrayCircuit_numOutputs]; dsimp only [matBits]; omega)]
        have hreach_lhs :
            (wirePermCircuit ((L + 1) * matBits + (L + 1) * matBits + matBits) matBits fun bit =>
              ⟨(L + 1) * matBits + L * matBits + bit.1, by
                have h1 := mul_add_lt_mul_left (Nat.lt_succ_self L) bit.2
                calc (L + 1) * matBits + L * matBits + bit.1
                    = (L + 1) * matBits + (L * matBits + bit.1) := by ring
                  _ < (L + 1) * matBits + (L + 1) * matBits := Nat.add_lt_add_left h1 _
                  _ ≤ (L + 1) * matBits + (L + 1) * matBits + matBits := Nat.le_add_right _ _⟩).eval
              (fun u => allVec ⟨u.1, Nat.lt_of_lt_of_eq u.2 (wirePermCircuit_numInputs_eq.trans (add_assoc _ _ _))⟩)
              ⟨i.1 * n + j.1, Nat.lt_of_lt_of_eq (mul_add_lt_mul_left i.2 j.2) wirePermCircuit_numOutputs_eq.symm⟩ =
            allVec ⟨(L + 1) * matBits + L * matBits + (i.1 * n + j.1), by
              have h1 := mul_add_lt_mul_left (Nat.lt_succ_self L) (mul_add_lt_mul_left i.2 j.2)
              rw [add_assoc]
              exact Nat.add_lt_add_left (lt_of_lt_of_le h1 (Nat.le_add_right _ _)) _⟩ := by
          refine (wirePermCircuit_eval_fin _ matBits _
            (fun u => allVec ⟨u.1, Nat.lt_of_lt_of_eq u.2 (add_assoc _ _ _)⟩)
            ⟨i.1 * n + j.1, mul_add_lt_mul_left i.2 j.2⟩).trans ?_
          dsimp only
        refine (arithmeticCircuit_eval_congr rfl _ _ ?_ _ _ ?_).trans hreach_lhs
        · intro u1 u2 hu
          dsimp only [allVec, allChain]
          exact arithmeticCircuit_eval_congr rfl _ _ (fun _ _ _ => rfl) _ _ (by dsimp only)
        · dsimp only; rw [shareParArrayCircuit_numOutputs]; omega
      rw [hbatch_eq]
      have hslot := congrArg (fun M : BoolMat n => M.mat i j) (hslotRefl ⟨L, Nat.lt_succ_self L⟩)
      rw [boolMat_pow_eq, boolMatPow_refl_eq_of_ge A (le_of_lt hn_lt_powL)] at hslot
      simpa [inv, add_assoc] using hslot
  · obtain ⟨pmm, hpmm⟩ := boolMatMulCircuit_size
    let M : Polynomial ℕ := Polynomial.X ^ 2
    let B : Polynomial ℕ := Polynomial.C 2 * (Polynomial.X + Polynomial.C 2)
    let R : Polynomial ℕ := B * (M * Polynomial.C 5 + pmm)
    let P : Polynomial ℕ :=
      R + (R + M) + (Polynomial.X * (B * (M + 1) + (Polynomial.C 2 * B * (pmm + 1) + Polynomial.C 2 * M) + 1) + M)
    have hpow_le_n : ∀ m : ℕ, m + 1 ≤ 2 ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        cases k with
        | zero => simp
        | succ k' => rw [pow_succ']; omega
    refine ⟨P, fun n => ?_⟩
    let L := Nat.log 2 (n + 1) + 1
    let matBits := n * n
    have hpowL : 2 ^ L ≤ 2 * (n + 1) := by
      dsimp only [L]; rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n))
    have hL_le : L ≤ n + 1 := by
      have h2 := @Nat.log_mono_right 2 _ _ (hpow_le_n n)
      rw [Nat.log_pow (by norm_num)] at h2
      dsimp only [L]; omega
    have hmat_le : matBits ≤ M.eval n := by simp [M, matBits, pow_two]
    have hB_le : 2 ^ L ≤ B.eval n := by
      refine le_trans hpowL ?_; simp [B]
    have hL1_le : L + 1 ≤ B.eval n := by
      refine le_trans (by omega : L + 1 ≤ 2 * (n + 2)) ?_; simp [B]
    have hmul_le := hpmm n
    have hP_eq : P.eval n = R.eval n + (R.eval n + M.eval n) +
        (n * (B.eval n * (M.eval n + 1) + (2 * B.eval n * (pmm.eval n + 1) + 2 * M.eval n) + 1) + M.eval n) := by
      simp [P, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one]
    rw [hP_eq]
    dsimp only [boolMatPowBatchCircuit]
    rw [composeCircuit_size, shareParCircuit_size, shareParCircuit_size, constCircuit_size,
      shareParCircuit_size, wirePermCircuit_size]
    refine Nat.add_le_add (Nat.add_le_add ?_ (Nat.add_le_add ?_ hmat_le)) (Nat.add_le_add ?_ hmat_le)
    · refine le_trans (pow2ChainCircuit_size _ _ _ _ _ _ _) ?_
      rw [wirePermCircuit_size]
      have h1 := Nat.mul_le_mul hB_le (Nat.add_le_add (le_trans hmat_le (by omega : M.eval n ≤ M.eval n * 5)) hmul_le)
      simpa [R, Polynomial.eval_mul, Polynomial.eval_add] using h1
    · refine le_trans (pow2ChainCircuit_size _ _ _ _ _ _ _) ?_
      have hreflOrA_le : ∀ (v : Fin matBits → Bool) h1 h2, (composeCircuit
          (shareParCircuit (constCircuit matBits matBits v) (wirePermCircuit matBits matBits id) h1)
          (bitwiseOpCircuit matBits false) h2).size ≤ 5 * M.eval n := by
        intro v h1 h2
        rw [composeCircuit_size, shareParCircuit_size, constCircuit_size, wirePermCircuit_size, bitwiseOpCircuit_size]
        omega
      refine le_trans (Nat.mul_le_mul hB_le (Nat.add_le_add (hreflOrA_le _ _ _) hmul_le)) ?_
      exact le_of_eq (by simp only [R, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]; ring)
    · refine le_trans (shareParArrayCircuit_size_le _ _ _ _ _ _ _ fun t => ?_) (le_refl _)
      rw [composeCircuit_size]
      refine Nat.add_le_add ?_ ?_
      · refine le_trans (shareParArrayCircuit_size_le _ _ (L + 1) _ _ _ (M.eval n) fun k => ?_) ?_
        · rw [wirePermCircuit_size]; exact hmat_le
        · exact Nat.mul_le_mul_right _ hL1_le
      · refine le_trans (binaryTreeCombineCircuit_size _ _ _ _ _ _) ?_
        have hmax : max (boolMatMulCircuit n).size 1 ≤ pmm.eval n + 1 := max_le (by omega) (by omega)
        have h3 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hL1_le) hmax
        have h4 := Nat.mul_le_mul_left 2 hmat_le
        simpa [mul_assoc] using Nat.add_le_add h3 h4
  · obtain ⟨cmm, hcmm⟩ := boolMatMulCircuit_circuitDepth
    have hpow_le_n : ∀ m : ℕ, m + 1 ≤ 2 ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        cases k with
        | zero => simp
        | succ k' => rw [pow_succ']; omega
    refine ⟨10 * cmm + 16, fun n => ?_⟩
    let L := Nat.log 2 (n + 1) + 1
    let matBits := n * n
    have hlog_pos : 1 ≤ Nat.log 2 (n + 2) := Nat.log_pos (by norm_num) (by omega)
    have hL_le : L ≤ 2 * Nat.log 2 (n + 2) := by
      have h1 : Nat.log 2 (n + 1) ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
      dsimp only [L]; omega
    have hL2_le : Nat.log 2 (L + 2) + 1 ≤ 3 * Nat.log 2 (n + 2) := by
      have hpow : Nat.log 2 (n + 1) ≤ n := by
        have h2 := @Nat.log_mono_right 2 _ _ (hpow_le_n n)
        rwa [Nat.log_pow (by norm_num)] at h2
      have hlt : L + 2 < 2 ^ (Nat.log 2 (n + 2) + 2) := by
        have h2 := Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 2)) (by norm_num : 0 < 2)
        calc L + 2 = Nat.log 2 (n + 1) + 3 := by simp [L]
          _ ≤ 2 * (n + 2) := by omega
          _ < 2 * 2 ^ (Nat.log 2 (n + 2) + 1) := h2
          _ = 2 ^ (Nat.log 2 (n + 2) + 2) := by rw [mul_comm, ← pow_succ]
      have hmono : Nat.log 2 (L + 2) ≤ Nat.log 2 (n + 2) + 1 := by
        by_contra hgt
        have h1 : Nat.log 2 (n + 2) + 2 ≤ Nat.log 2 (L + 2) := by omega
        have h2 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h1
        have h3 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero (L + 1))
        exact absurd (lt_of_le_of_lt (le_trans h2 h3) hlt) (lt_irrefl _)
      omega
    have hmul_d := hcmm n
    have hall_le : 2 + L * (cmm * Nat.log 2 (n + 2) + 1) ≤ (2 * Nat.log 2 (n + 2)) * (cmm * Nat.log 2 (n + 2) + 1) + 2 :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right (cmm * Nat.log 2 (n + 2) + 1) hL_le) 2).trans (Nat.le_of_eq (add_comm _ _))
    dsimp only [boolMatPowBatchCircuit]
    refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    trans ((2 * Nat.log 2 (n + 2)) * (cmm * Nat.log 2 (n + 2) + 1) + 2 + 1 +
        ((3 * Nat.log 2 (n + 2)) * (cmm * Nat.log 2 (n + 2) + 1) + 2))
    · refine Nat.add_le_add (Nat.add_le_add_right (le_trans ?_ hall_le) 1) ?_
      · have hrefl_d : ∀ (v : Fin matBits → Bool) h1 h2, (composeCircuit
            (shareParCircuit (constCircuit matBits matBits v) (wirePermCircuit matBits matBits id) h1)
            (bitwiseOpCircuit matBits false) h2).circuitDepth ≤ 2 := by
          intro v h1 h2
          refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
          have hsp : (shareParCircuit (constCircuit matBits matBits v) (wirePermCircuit matBits matBits id) h1).circuitDepth ≤ 0 := by
            refine le_trans (shareParCircuit_circuitDepth _ _ _) (max_le ?_ ?_)
            · rw [constCircuit_circuitDepth]
            · rw [wirePermCircuit_circuitDepth]
          have hbw := bitwiseOpCircuit_circuitDepth matBits false
          omega
        have hchain_body : (if (boolMatMulCircuit n).numGates = 0 then 0 else 1 + (boolMatMulCircuit n).circuitDepth) ≤
            cmm * Nat.log 2 (n + 2) + 1 := by split_ifs <;> omega
        have h1 : L * (if (boolMatMulCircuit n).numGates = 0 then 0 else 1 + (boolMatMulCircuit n).circuitDepth) ≤
            L * (cmm * Nat.log 2 (n + 2) + 1) := Nat.mul_le_mul_left L hchain_body
        refine le_trans (shareParCircuit_circuitDepth _ _ _) (max_le ?_ ?_)
        · rw [pow2ChainCircuit_circuitDepth, wirePermCircuit_circuitDepth, zero_add]
          exact le_trans h1 (Nat.le_add_left _ 2)
        · refine le_trans (shareParCircuit_circuitDepth _ _ _) (max_le ?_ ?_)
          · rw [pow2ChainCircuit_circuitDepth]
            exact Nat.add_le_add (hrefl_d _ _ _) h1
          · rw [constCircuit_circuitDepth]; omega
      · refine le_trans (shareParCircuit_circuitDepth _ _ _) (max_le ?_ ?_)
        · refine shareParArrayCircuit_circuitDepth_le _ matBits n _ _ _
            ((3 * Nat.log 2 (n + 2)) * (cmm * Nat.log 2 (n + 2) + 1) + 2) fun t => ?_
          refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
          have hstep : (boolMatMulCircuit n).circuitDepth + 1 ≤ cmm * Nat.log 2 (n + 2) + 1 :=
            Nat.add_le_add_right hmul_d 1
          have htree_mul : (Nat.log 2 (L + 1 + 1) + 1) * ((boolMatMulCircuit n).circuitDepth + 1) ≤
              (3 * Nat.log 2 (n + 2)) * (cmm * Nat.log 2 (n + 2) + 1) :=
            Nat.mul_le_mul hL2_le hstep
          have htree := binaryTreeCombineCircuit_circuitDepth (L + 1) matBits (boolMatMulCircuit n)
            (boolMatPowBatchCircuit._proof_3 n) (boolMatMulCircuit_numOutputs n)
            (fun idx => if hn0 : n = 0 then false else decide (idx.1 / n = idx.1 % n))
          have hright : (binaryTreeCombineCircuit (L + 1) matBits (boolMatMulCircuit n)
              (boolMatPowBatchCircuit._proof_3 n) (boolMatMulCircuit_numOutputs n)
              (fun idx => if hn0 : n = 0 then false else decide (idx.1 / n = idx.1 % n))).circuitDepth ≤
              (3 * Nat.log 2 (n + 2)) * (cmm * Nat.log 2 (n + 2) + 1) + 1 :=
            le_trans htree (Nat.add_le_add_right htree_mul 1)
          refine le_trans (Nat.add_le_add (Nat.add_le_add_right
            (shareParArrayCircuit_circuitDepth_le _ matBits (L + 1) _ _ _ 0 fun _ =>
              le_of_eq (wirePermCircuit_circuitDepth _ _ _)) 1) hright) ?_
          omega
        · rw [wirePermCircuit_circuitDepth]; exact Nat.zero_le _
    · have hl_sq : Nat.log 2 (n + 2) ≤ (Nat.log 2 (n + 2)) ^ 2 := by
        calc Nat.log 2 (n + 2) = Nat.log 2 (n + 2) * 1 := by ring
          _ ≤ Nat.log 2 (n + 2) * Nat.log 2 (n + 2) := Nat.mul_le_mul_left _ hlog_pos
          _ = (Nat.log 2 (n + 2)) ^ 2 := by ring
      have h1_sq : 1 ≤ (Nat.log 2 (n + 2)) ^ 2 := Nat.pow_le_pow_left hlog_pos 2
      have hcmm_sq : 0 ≤ cmm * (Nat.log 2 (n + 2)) ^ 2 := Nat.zero_le _
      have hexp_lhs : 2 * Nat.log 2 (n + 2) * (cmm * Nat.log 2 (n + 2) + 1) + 2 + 1 +
          (3 * Nat.log 2 (n + 2) * (cmm * Nat.log 2 (n + 2) + 1) + 2) =
          5 * (cmm * (Nat.log 2 (n + 2)) ^ 2) + 5 * Nat.log 2 (n + 2) + 5 := by ring
      have hexp_rhs : (10 * cmm + 16) * (Nat.log 2 (n + 2)) ^ 2 =
          10 * (cmm * (Nat.log 2 (n + 2)) ^ 2) + 16 * (Nat.log 2 (n + 2)) ^ 2 := by ring
      rw [hexp_lhs, hexp_rhs]
      linarith only [hl_sq, h1_sq, hcmm_sq]

end NC2ArithmeticMatrixAndGraphPrimitives

end RealCorankOneMonoids
