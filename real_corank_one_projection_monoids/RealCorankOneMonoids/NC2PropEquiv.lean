module

public import RealCorankOneMonoids.NC2ParamGen

@[expose] public section


set_option autoImplicit false

open scoped Matrix

namespace RealCorankOneMonoids

/-- Row/column proportionality equivalence matrix inside subset `inC`:
inputs `(inC : m, T : m * m * wT)`, outputs `rowProp : m * m` checking
`inC[i] && inC[i'] && ∀ j₁ j₂, !(inC[j₁] && inC[j₂]) || T[i,j₁]*T[i',j₂] == T[i,j₂]*T[i',j₁]`. -/
def propEquivPairSC (m wT : ℕ) (hm0 : m ≠ 0) (_hw0 : wT ≠ 0)
    (ii : Fin (m * m)) : SC (m + m * m * wT) 1 :=
  let ni := m + m * m * wT
  let i := ii.1 / m
  let i' := ii.1 % m
  have hi : i < m := div_lt_of_lt_mul_left ii.2
  have hi' : i' < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)
  let mulSC := scOf (mulCircuit wT) (mulCircuit_numInputs wT) (mulCircuit_numOutputs wT)
  let eqSC := scOf (eqBitsCircuit (2 * wT))
    (eqBitsCircuit_numInputs (2 * wT)) (eqBitsCircuit_numOutputs (2 * wT))
  let and1SC := scOf (bitwiseOpCircuit 1 true)
    (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true)
  let or1SC := scOf (bitwiseOpCircuit 1 false)
    (bitwiseOpCircuit_numInputs 1 false) (bitwiseOpCircuit_numOutputs 1 false)
  let not1SC := scOf (bitwiseNotCircuit 1)
    (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1)
  let treeSC := scOf (balancedBoolTreeCircuit (m * m) false)
    (balancedBoolTreeCircuit_numInputs (m * m) false)
    (balancedBoolTreeCircuit_numOutputs (m * m) false)
  let allJ := scArray ni 1 (m * m) fun jj =>
    let j1 := jj.1 / m
    let j2 := jj.1 % m
    have hj1 : j1 < m := div_lt_of_lt_mul_left jj.2
    have hj2 : j2 < m := Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)
    let p1 := scPipeDirect
      (scWire ni (2 * wT) fun k =>
        if hk : k.1 < wT then
          ⟨m + (i * m + j1) * wT + k.1,
            lt_of_eq_of_lt (Nat.add_assoc _ _ _)
              (Nat.add_lt_add_left (mul_add_lt_mul_left (mul_add_lt_mul_left hi hj1) hk) m)⟩
        else
          have hkSub : k.1 - wT < wT := by omega
          ⟨m + (i' * m + j2) * wT + (k.1 - wT),
            lt_of_eq_of_lt (Nat.add_assoc _ _ _)
              (Nat.add_lt_add_left (mul_add_lt_mul_left (mul_add_lt_mul_left hi' hj2) hkSub) m)⟩)
      mulSC
    let p2 := scPipeDirect
      (scWire ni (2 * wT) fun k =>
        if hk : k.1 < wT then
          ⟨m + (i * m + j2) * wT + k.1,
            lt_of_eq_of_lt (Nat.add_assoc _ _ _)
              (Nat.add_lt_add_left (mul_add_lt_mul_left (mul_add_lt_mul_left hi hj2) hk) m)⟩
        else
          have hkSub : k.1 - wT < wT := by omega
          ⟨m + (i' * m + j1) * wT + (k.1 - wT),
            lt_of_eq_of_lt (Nat.add_assoc _ _ _)
              (Nat.add_lt_add_left (mul_add_lt_mul_left (mul_add_lt_mul_left hi' hj1) hkSub) m)⟩)
      mulSC
    let eqP := scPipeDirect (scCastOut (two_mul (2 * wT)).symm (scShare p1 p2)) eqSC
    let bothJ := scPipeDirect
      (scCastOut (by decide : 2 = 2 * 1)
        (scWire ni 2 fun k =>
          if k.1 = 0 then ⟨j1, Nat.lt_of_lt_of_le hj1 (Nat.le_add_right _ _)⟩
          else ⟨j2, Nat.lt_of_lt_of_le hj2 (Nat.le_add_right _ _)⟩))
      and1SC
    let notBothJ := scPipeDirect bothJ not1SC
    scPipeDirect (scCastOut (by decide : 1 + 1 = 2 * 1) (scShare notBothJ eqP)) or1SC
  let allJOk := scPipeDirect (scCastOut (mul_one (m * m)) allJ) treeSC
  let bothI := scPipeDirect
    (scCastOut (by decide : 2 = 2 * 1)
      (scWire ni 2 fun k =>
        if k.1 = 0 then ⟨i, Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)⟩
        else ⟨i', Nat.lt_of_lt_of_le hi' (Nat.le_add_right _ _)⟩))
    and1SC
  scPipeDirect (scCastOut (by decide : 1 + 1 = 2 * 1) (scShare bothI allJOk)) and1SC

private def propEquivPairCircuit (m wT : ℕ) (hm0 : m ≠ 0) (hw0 : wT ≠ 0)
    (ii : Fin (m * m)) : BoolCircuit :=
  (propEquivPairSC m wT hm0 hw0 ii).c

@[simp] private lemma propEquivPairCircuit_numInputs (m wT : ℕ) (hm0 : m ≠ 0) (hw0 : wT ≠ 0)
    (ii : Fin (m * m)) :
    (propEquivPairCircuit m wT hm0 hw0 ii).numInputs = m + m * m * wT :=
  (propEquivPairSC m wT hm0 hw0 ii).hIn

@[simp] private lemma propEquivPairCircuit_numOutputs (m wT : ℕ) (hm0 : m ≠ 0) (hw0 : wT ≠ 0)
    (ii : Fin (m * m)) :
    (propEquivPairCircuit m wT hm0 hw0 ii).numOutputs = 1 :=
  (propEquivPairSC m wT hm0 hw0 ii).hOut

def propEquivSC (m wT : ℕ) : SC (m + m * m * wT) (m * m) :=
  let ni := m + m * m * wT
  if hm0 : m = 0 then
    ⟨constCircuit 0 0 Fin.elim0, by subst hm0; simp, by subst hm0; simp⟩
  else if hw0 : wT = 0 then scConst ni (m * m) (fun _ => true)
  else scCastOut (mul_one (m * m)) (scArray ni 1 (m * m) (propEquivPairSC m wT hm0 hw0))

def propEquivCircuit (m wT : ℕ) : BoolCircuit :=
  (propEquivSC m wT).c

@[simp] lemma propEquivCircuit_numInputs (m wT : ℕ) :
    (propEquivCircuit m wT).numInputs = m + m * m * wT :=
  (propEquivSC m wT).hIn

@[simp] lemma propEquivCircuit_numOutputs (m wT : ℕ) :
    (propEquivCircuit m wT).numOutputs = m * m :=
  (propEquivSC m wT).hOut

lemma propEquivCircuit_size :
    ∃ p : Polynomial ℕ, ∀ m wT, (propEquivCircuit m wT).size ≤ p.eval (m + wT) := by
  obtain ⟨pm, hpm⟩ := mulCircuit_correct_and_uniform.2.2.1
  let B : Polynomial ℕ :=
    (Polynomial.X ^ 2) * (Polynomial.C 2 * pm + Polynomial.C 40 * Polynomial.X + Polynomial.C 40) +
    Polynomial.C 8 * Polynomial.X ^ 2 + Polynomial.C 40
  refine ⟨(Polynomial.X ^ 2) * (B + Polynomial.C 1) + Polynomial.X ^ 2 + Polynomial.C 1, fun m wT => ?_⟩
  by_cases hm0 : m = 0
  · subst hm0; dsimp only [propEquivCircuit, propEquivSC]; rw [dif_pos rfl]
    simp only [constCircuit_size]; exact Nat.zero_le _
  · by_cases hw0 : wT = 0
    · subst hw0; dsimp only [propEquivCircuit, propEquivSC]; rw [dif_neg hm0, dif_pos rfl]
      rw [scConst_size]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, add_zero]
      nlinarith
    · dsimp only [propEquivCircuit, propEquivSC]; rw [dif_neg hm0, dif_neg hw0, scCastOut_size]
      have hpm_le : (mulCircuit wT).size ≤ pm.eval (m + wT) :=
        le_trans (hpm wT) (nat_poly_eval_mono pm (by omega))
      have hpair : ∀ ii : Fin (m * m), (propEquivPairSC m wT hm0 hw0 ii).c.size ≤ B.eval (m + wT) := by
        intro ii
        dsimp only [propEquivPairSC]
        rw [scPipeDirect_size, scCastOut_size, scShare_size, scPipeDirect_size, scCastOut_size, scWire_size,
          scPipeDirect_size, scCastOut_size]
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
          (scArray_size_le _ _ _ _ (2 * (mulCircuit wT).size + 36 * wT + 19) fun jj => ?_) _) _) _) ?_
        · rw [scPipeDirect_size, scCastOut_size, scShare_size, scPipeDirect_size, scPipeDirect_size,
            scCastOut_size, scWire_size, scPipeDirect_size, scCastOut_size, scShare_size,
            scPipeDirect_size, scWire_size, scPipeDirect_size, scWire_size]
          have heq := eqBitsCircuit_size (2 * wT)
          have h1 : (bitwiseOpCircuit 1 true).size = 3 := rfl
          have h2 : (bitwiseOpCircuit 1 false).size = 3 := rfl
          have h3 : (bitwiseNotCircuit 1).size = 2 := rfl
          dsimp only [scOf]
          omega
        · have htree := balancedBoolTreeCircuit_size (m * m) false
          have h1 : (bitwiseOpCircuit 1 true).size = 3 := rfl
          have hsq : m * m ≤ (m + wT) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
          have hmul1 : (m * m) * (2 * (mulCircuit wT).size + 36 * wT + 19 + 1) ≤
              (m + wT) ^ 2 * (2 * pm.eval (m + wT) + 40 * (m + wT) + 40) :=
            Nat.mul_le_mul hsq (by omega)
          dsimp only [scOf]
          simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_C]
          omega
      have hsh := scArray_size_le (m + m * m * wT) 1 (m * m) (propEquivPairSC m wT hm0 hw0) (B.eval (m + wT)) hpair
      have hsq : m * m ≤ (m + wT) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C]
      calc (scArray _ _ _ _).c.size ≤ (m * m) * (B.eval (m + wT) + 1) := hsh
        _ ≤ (m + wT) ^ 2 * (B.eval (m + wT) + 1) := Nat.mul_le_mul_right _ hsq
        _ ≤ _ := by omega

lemma propEquivCircuit_circuitDepth :
    ∃ c : ℕ, ∀ m wT, (propEquivCircuit m wT).circuitDepth ≤ c * Nat.log 2 (m + wT + 2) := by
  obtain ⟨cm, hcm⟩ := mulCircuit_correct_and_uniform.2.2.2
  refine ⟨cm + 30, fun m wT => ?_⟩
  by_cases hm0 : m = 0
  · subst hm0; dsimp only [propEquivCircuit, propEquivSC]; rw [dif_pos rfl]
    rw [constCircuit_circuitDepth]; exact Nat.zero_le _
  · by_cases hw0 : wT = 0
    · subst hw0; dsimp only [propEquivCircuit, propEquivSC]; rw [dif_neg hm0, dif_pos rfl]
      rw [scConst_depth]; exact Nat.zero_le _
    · dsimp only [propEquivCircuit, propEquivSC]; rw [dif_neg hm0, dif_neg hw0, scCastOut_depth]
      have hlog1 : 1 ≤ Nat.log 2 (m + wT + 2) := Nat.le_log_of_pow_le (by decide) (by omega)
      have hlog_wT : Nat.log 2 (wT + 2) ≤ Nat.log 2 (m + wT + 2) := Nat.log_mono_right (by omega)
      have hlog_2wT : Nat.log 2 (2 * wT + 1) ≤ 2 * Nat.log 2 (m + wT + 2) := by
        have hlt : m + wT + 2 < 2 ^ (Nat.log 2 (m + wT + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) _
        have hle : 2 ^ (Nat.log 2 (m + wT + 2) + 1) ≤ 2 ^ (2 * Nat.log 2 (m + wT + 2)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 * wT + 1 < 2 ^ (2 * Nat.log 2 (m + wT + 2) + 1) := by
          rw [pow_succ, mul_comm]; omega
        have := (Nat.log_lt_iff_lt_pow (by decide) (by omega : 2 * wT + 1 ≠ 0)).mpr h2
        omega
      have hlog_m2 : Nat.log 2 (m * m + 1) ≤ 2 * Nat.log 2 (m + wT + 2) + 1 := by
        have hlt : m + wT + 2 < 2 ^ (Nat.log 2 (m + wT + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) _
        have hsq : m * m + 1 < (m + wT + 2) * (m + wT + 2) := by nlinarith
        have hpow : (m + wT + 2) * (m + wT + 2) < 2 ^ (2 * Nat.log 2 (m + wT + 2) + 2) := by
          have : 2 ^ (2 * Nat.log 2 (m + wT + 2) + 2) = 2 ^ (Nat.log 2 (m + wT + 2) + 1) * 2 ^ (Nat.log 2 (m + wT + 2) + 1) := by
            rw [← pow_add]; congr 1; omega
          rw [this]; exact Nat.mul_lt_mul'' hlt hlt
        have := (Nat.log_lt_iff_lt_pow (by decide) (by omega : m * m + 1 ≠ 0)).mpr (lt_trans hsq hpow)
        omega
      refine scArray_depth_le _ _ _ _ ((cm + 30) * Nat.log 2 (m + wT + 2)) fun ii => ?_
      dsimp only [propEquivPairSC]
      have hd_and := bitwiseOpCircuit_circuitDepth 1 true
      have hd_or := bitwiseOpCircuit_circuitDepth 1 false
      have hd_not := bitwiseNotCircuit_circuitDepth 1
      have hd_mul := hcm wT
      have hd_eq := eqBitsCircuit_circuitDepth (2 * wT)
      have hd_tree := balancedBoolTreeCircuit_circuitDepth (m * m) false
      refine le_trans (scPipeDirect_depth _ _) ?_
      rw [scCastOut_depth]
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) 1) _) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
        (max_le (c := cm * Nat.log 2 (wT + 2) + Nat.log 2 (2 * wT + 1) + Nat.log 2 (m * m + 1) + 19) ?_ ?_) 1) _) ?_
      · refine le_trans (scPipeDirect_depth _ _) ?_
        rw [scCastOut_depth, scWire_depth]
        dsimp only [scOf]; omega
      · refine le_trans (scPipeDirect_depth _ _) ?_
        rw [scCastOut_depth]
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
          (scArray_depth_le _ _ _ _ (cm * Nat.log 2 (wT + 2) + Nat.log 2 (2 * wT + 1) + 16) fun jj => ?_) 1) _) ?_
        · refine le_trans (scPipeDirect_depth _ _) ?_
          rw [scCastOut_depth]
          refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) 1) _) ?_
          refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
            (max_le (c := cm * Nat.log 2 (wT + 2) + Nat.log 2 (2 * wT + 1) + 14) ?_ ?_) 1) _) ?_
          · refine le_trans (scPipeDirect_depth _ _) ?_
            refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scPipeDirect_depth _ _) 1) _) ?_
            rw [scCastOut_depth, scWire_depth]
            dsimp only [scOf]; omega
          · refine le_trans (scPipeDirect_depth _ _) ?_
            rw [scCastOut_depth]
            refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (scShare_depth _ _) 1) _) ?_
            refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
              (max_le (c := cm * Nat.log 2 (wT + 2) + 1) ?_ ?_) 1) _) ?_
            · refine le_trans (scPipeDirect_depth _ _) ?_; rw [scWire_depth]; dsimp only [scOf]; omega
            · refine le_trans (scPipeDirect_depth _ _) ?_; rw [scWire_depth]; dsimp only [scOf]; omega
            · dsimp only [scOf]; omega
          · dsimp only [scOf]; omega
        · dsimp only [scOf]; omega
      · dsimp only [scOf]
        nlinarith

private def scEval {ni no : ℕ} (s : SC ni no) (x : Fin ni → Bool) (o : Fin no) : Bool :=
  s.c.eval (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 s.hIn⟩) ⟨o.1, Nat.lt_of_lt_of_eq o.2 s.hOut.symm⟩

private lemma scEval_scCastOut {ni no no' : ℕ} (ho : no = no') (a : SC ni no)
    (x : Fin ni → Bool) (o : Fin no') :
    scEval (scCastOut ho a) x o = scEval a x ⟨o.1, Nat.lt_of_lt_of_eq o.2 ho.symm⟩ := rfl

private lemma scEval_scWire {ni no : ℕ} (w : Fin no → Fin ni) (x : Fin ni → Bool) (o : Fin no) :
    scEval (scWire ni no w) x o = x (w o) := by
  dsimp only [scEval]
  rw [scWire_eval]

private lemma scEval_scShare {ni no₁ no₂ : ℕ} (a : SC ni no₁) (b : SC ni no₂)
    (x : Fin ni → Bool) (o : Fin (no₁ + no₂)) :
    scEval (scShare a b) x o =
      if ho : o.1 < no₁ then scEval a x ⟨o.1, ho⟩
      else scEval b x ⟨o.1 - no₁, by omega⟩ := by
  dsimp only [scEval]
  rw [scShare_eval]

private lemma scEval_scPipeDirect {ni no₁ no₂ : ℕ} (a : SC ni no₁) (b : SC no₁ no₂)
    (x : Fin ni → Bool) (o : Fin no₂) :
    scEval (scPipeDirect a b) x o = scEval b (fun i => scEval a x i) o := by
  dsimp only [scEval]
  rw [scPipeDirect_eval]
  rfl

private lemma scEval_scArray_one {ni k : ℕ} (f : Fin k → SC ni 1)
    (x : Fin ni → Bool) (o : Fin (k * 1)) :
    scEval (scArray ni 1 k f) x o = scEval (f ⟨o.1, by omega⟩) x ⟨0, by decide⟩ := by
  dsimp only [scEval]
  refine (scArray_eval ni 1 k f _ _).trans ?_
  dsimp only
  have hidx : (⟨o.1 / 1, div_lt_of_lt_mul_left (Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq o.2 (scArray ni 1 k f).hOut.symm) (scArray ni 1 k f).hOut)⟩ : Fin k) = ⟨o.1, by omega⟩ := by
    ext; dsimp only; exact Nat.div_one _
  exact boolCircuit_eval_congr (congrArg SC.c (congrArg f hidx)) _ _ (fun _ _ _ => rfl) _ _ (Nat.mod_one _)

private lemma scEval_and1 (x : Fin (2 * 1) → Bool) :
    scEval (scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true)) x ⟨0, by decide⟩ =
      (x ⟨0, by decide⟩ && x ⟨1, by decide⟩) := by
  dsimp only [scEval, scOf]; rw [bitwiseOpCircuit_eval]; rfl

private lemma scEval_or1 (x : Fin (2 * 1) → Bool) :
    scEval (scOf (bitwiseOpCircuit 1 false) (bitwiseOpCircuit_numInputs 1 false) (bitwiseOpCircuit_numOutputs 1 false)) x ⟨0, by decide⟩ =
      (x ⟨0, by decide⟩ || x ⟨1, by decide⟩) := by
  dsimp only [scEval, scOf]; rw [bitwiseOpCircuit_eval]; rfl

private lemma scEval_not1 (x : Fin 1 → Bool) :
    scEval (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1)) x ⟨0, by decide⟩ =
      !(x ⟨0, by decide⟩) := by
  dsimp only [scEval, scOf]; rw [bitwiseNotCircuit_eval]

private lemma scEval_treeAnd (k : ℕ) (x : Fin k → Bool) :
    scEval (scOf (balancedBoolTreeCircuit k false)
      (balancedBoolTreeCircuit_numInputs k false) (balancedBoolTreeCircuit_numOutputs k false)) x ⟨0, by decide⟩ = true ↔
      ∀ j : Fin k, x j = true := by
  dsimp only [scEval, scOf]; rw [balancedBoolTreeCircuit_eval]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨fun h j => h ⟨j.1, by rw [balancedBoolTreeCircuit_numInputs]; exact j.2⟩,
         fun h j => h ⟨j.1, Nat.lt_of_lt_of_eq j.2 (balancedBoolTreeCircuit_numInputs k false)⟩⟩

private lemma scEval_eqBits (b : ℕ) (hb : 1 ≤ b) (x : Fin (2 * b) → Bool) :
    scEval (scOf (eqBitsCircuit b) (eqBitsCircuit_numInputs b) (eqBitsCircuit_numOutputs b)) x ⟨0, by decide⟩ = true ↔
      bitsToInt (fun k : Fin b => x ⟨k.1, by omega⟩) = bitsToInt (fun k : Fin b => x ⟨b + k.1, by omega⟩) := by
  dsimp only [scEval, scOf]
  refine Iff.trans (eqBitsCircuit_eval b x) ?_
  constructor
  · intro h; congr 1; funext k; exact h k
  · intro h
    have hmod_eq : bitsToInt (fun k : Fin b => x ⟨k.1, by omega⟩) % (2 ^ b : ℤ) =
        bitsToInt (fun k : Fin b => x ⟨b + k.1, by omega⟩) % (2 ^ b : ℤ) := by rw [h]
    rw [bitsToInt_emod_eq_bitsToNat hb, bitsToInt_emod_eq_bitsToNat hb] at hmod_eq
    have heq := (bitsToNat_eq_iff _ _).mp (Int.ofNat.inj hmod_eq)
    intro k; exact congrFun heq k

private lemma scEval_mul (wT : ℕ) (hw : 2 ≤ wT) (x : Fin (2 * wT) → Bool) :
    bitsToInt (fun k : Fin (2 * wT) =>
      scEval (scOf (mulCircuit wT) (mulCircuit_numInputs wT) (mulCircuit_numOutputs wT)) x k) =
      bitsToInt (fun k : Fin wT => x ⟨k.1, by omega⟩) * bitsToInt (fun k : Fin wT => x ⟨wT + k.1, by omega⟩) := by
  have hp := mulCircuit_correct_and_uniform.1 wT x hw
  refine Eq.trans (bitsToInt_congr (mulCircuit_numOutputs wT).symm _ _ fun k hk1 hk2 => ?_) hp
  dsimp only [scEval, scOf]

lemma propEquivCircuit_eval (m wT : ℕ) (hw : 2 ≤ wT)
    (inC : Fin m → Bool) (T : Fin m → Fin m → ℤ)
    (x : Fin (m + m * m * wT) → Bool)
    (hinC : ∀ i : Fin m, x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩ = inC i)
    (hT : ∀ i j : Fin m, bitsToInt (fun b : Fin wT =>
      x ⟨m + (i.1 * m + j.1) * wT + b.1,
        lt_of_eq_of_lt (Nat.add_assoc _ _ _)
          (Nat.add_lt_add_left (mul_add_lt_mul_left (mul_add_lt_mul_left i.2 j.2) b.2) m)⟩) = T i j)
    (i i' : Fin m) :
    (propEquivCircuit m wT).eval
      (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 (propEquivCircuit_numInputs m wT)⟩)
      ⟨i.1 * m + i'.1, by rw [propEquivCircuit_numOutputs]; exact mul_add_lt_mul_left i.2 i'.2⟩ = true ↔
      inC i = true ∧ inC i' = true ∧
      ∀ j1 j2 : Fin m, inC j1 = true → inC j2 = true → T i j1 * T i' j2 = T i j2 * T i' j1 := by
  have hm0 : m ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i.2)
  have hw0 : wT ≠ 0 := by omega
  have hdiv : (i.1 * m + i'.1) / m = i.1 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hm0),
      Nat.div_eq_of_lt i'.2, zero_add]
  have hmod : (i.1 * m + i'.1) % m = i'.1 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i'.2]
  have h0 : (propEquivCircuit m wT).eval
      (fun k => x ⟨k.1, Nat.lt_of_lt_of_eq k.2 (propEquivCircuit_numInputs m wT)⟩)
      ⟨i.1 * m + i'.1, by rw [propEquivCircuit_numOutputs]; exact mul_add_lt_mul_left i.2 i'.2⟩ =
      scEval (propEquivSC m wT) x ⟨i.1 * m + i'.1, mul_add_lt_mul_left i.2 i'.2⟩ := rfl
  refine Iff.trans (Eq.congr_left h0) ?_
  have hsc : propEquivSC m wT =
      scCastOut (mul_one (m * m)) (scArray (m + m * m * wT) 1 (m * m) (propEquivPairSC m wT hm0 hw0)) := by
    dsimp only [propEquivSC]; rw [dif_neg hm0, dif_neg hw0]
  rw [hsc, scEval_scCastOut, scEval_scArray_one]
  dsimp only [propEquivPairSC]
  rw [scEval_scPipeDirect, scEval_and1, Bool.and_eq_true]
  simp only [scEval_scCastOut, scEval_scShare, show (0 : ℕ) < 1 by decide, ↓reduceDIte,
    show ¬ (1 : ℕ) < 1 by decide, Nat.sub_self]
  refine Iff.trans (and_congr ?_ ?_) and_assoc
  · rw [scEval_scPipeDirect, scEval_and1, Bool.and_eq_true]
    simp only [scEval_scCastOut, scEval_scWire, ↓reduceIte, show ¬ (1 : ℕ) = 0 by decide]
    have h1 : ∀ h, x ⟨(i.1 * m + i'.1) / m, h⟩ = inC i := fun _ => by convert hinC i using 2; ext; exact hdiv
    have h2 : ∀ h, x ⟨(i.1 * m + i'.1) % m, h⟩ = inC i' := fun _ => by convert hinC i' using 2; ext; exact hmod
    rw [h1, h2]
  · rw [scEval_scPipeDirect, scEval_treeAnd]
    have hT_entry : ∀ (r c : Fin m) (a b : ℕ) (ha : a = r.1) (hb : b = c.1)
        (hbound : ∀ k : Fin wT, m + (a * m + b) * wT + k.1 < m + m * m * wT),
        bitsToInt (fun k : Fin wT => x ⟨m + (a * m + b) * wT + k.1, hbound k⟩) = T r c := by
      intro r c a b ha hb hbound; subst ha; subst hb; exact hT r c
    constructor
    · intro h j1 j2 hj1 hj2
      have hjj := h ⟨j1.1 * m + j2.1, mul_add_lt_mul_left j1.2 j2.2⟩
      rw [scEval_scCastOut, scEval_scArray_one] at hjj
      dsimp only at hjj
      have hdj : (j1.1 * m + j2.1) / m = j1.1 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hm0),
          Nat.div_eq_of_lt j2.2, zero_add]
      have hmj : (j1.1 * m + j2.1) % m = j2.1 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j2.2]
      rw [scEval_scPipeDirect, scEval_or1, Bool.or_eq_true] at hjj
      simp only [scEval_scCastOut, scEval_scShare, show (0 : ℕ) < 1 by decide, ↓reduceDIte,
        show ¬ (1 : ℕ) < 1 by decide, Nat.sub_self] at hjj
      rcases hjj with hnot | heqP
      · rw [scEval_scPipeDirect, scEval_not1, scEval_scPipeDirect, scEval_and1] at hnot
        simp only [scEval_scCastOut, scEval_scWire, ↓reduceIte, show ¬ (1 : ℕ) = 0 by decide] at hnot
        have hb1 : ∀ h, x ⟨(j1.1 * m + j2.1) / m, h⟩ = true := fun _ => by convert hj1 using 1; rw [← hinC j1]; congr 1; ext; exact hdj
        have hb2 : ∀ h, x ⟨(j1.1 * m + j2.1) % m, h⟩ = true := fun _ => by convert hj2 using 1; rw [← hinC j2]; congr 1; ext; exact hmj
        rw [hb1, hb2] at hnot; simp at hnot
      · rw [scEval_scPipeDirect, scEval_eqBits (2 * wT) (by omega)] at heqP
        simp only [scEval_scCastOut, scEval_scShare, Fin.is_lt, ↓reduceDIte,
          show ∀ k : Fin (2 * wT), ¬ (2 * wT + k.1 < 2 * wT) from fun _ => by omega,
          Nat.add_sub_cancel_left, scEval_scPipeDirect] at heqP
        rw [scEval_mul wT hw, scEval_mul wT hw] at heqP
        simp only [scEval_scWire, Fin.is_lt, ↓reduceDIte,
          show ∀ k : Fin wT, ¬ (wT + k.1 < wT) from fun _ => by omega,
          Nat.add_sub_cancel_left] at heqP
        rw [hT_entry i j1 _ _ hdiv hdj, hT_entry i' j2 _ _ hmod hmj,
            hT_entry i j2 _ _ hdiv hmj, hT_entry i' j1 _ _ hmod hdj] at heqP
        exact heqP
    · intro h jj
      let j1 : Fin m := ⟨jj.1 / m, div_lt_of_lt_mul_left jj.2⟩
      let j2 : Fin m := ⟨jj.1 % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)⟩
      rw [scEval_scCastOut, scEval_scArray_one]
      dsimp only
      rw [scEval_scPipeDirect, scEval_or1, Bool.or_eq_true]
      simp only [scEval_scCastOut, scEval_scShare, show (0 : ℕ) < 1 by decide, ↓reduceDIte,
        show ¬ (1 : ℕ) < 1 by decide, Nat.sub_self]
      by_cases hboth : inC j1 = true ∧ inC j2 = true
      · right
        rw [scEval_scPipeDirect, scEval_eqBits (2 * wT) (by omega)]
        simp only [scEval_scCastOut, scEval_scShare, Fin.is_lt, ↓reduceDIte,
          show ∀ k : Fin (2 * wT), ¬ (2 * wT + k.1 < 2 * wT) from fun _ => by omega,
          Nat.add_sub_cancel_left, scEval_scPipeDirect]
        rw [scEval_mul wT hw, scEval_mul wT hw]
        simp only [scEval_scWire, Fin.is_lt, ↓reduceDIte,
          show ∀ k : Fin wT, ¬ (wT + k.1 < wT) from fun _ => by omega,
          Nat.add_sub_cancel_left]
        rw [hT_entry i j1 _ _ hdiv rfl, hT_entry i' j2 _ _ hmod rfl,
            hT_entry i j2 _ _ hdiv rfl, hT_entry i' j1 _ _ hmod rfl]
        exact h j1 j2 hboth.1 hboth.2
      · left
        rw [scEval_scPipeDirect, scEval_not1, scEval_scPipeDirect, scEval_and1]
        simp only [scEval_scCastOut, scEval_scWire, ↓reduceIte, show ¬ (1 : ℕ) = 0 by decide,
          Bool.not_eq_true', Bool.and_eq_false_iff]
        have hb1 : x ⟨jj.1 / m, _⟩ = inC j1 := hinC j1
        have hb2 : x ⟨jj.1 % m, _⟩ = inC j2 := hinC j2
        rw [hb1, hb2]
        cases h1 : inC j1 <;> cases h2 : inC j2 <;> simp_all

private lemma ls_ifLt {k : ℕ} {a b f g : ℕ → (Fin k → ℕ) → ℕ}
    (ha : IsLogspaceComputableFn k a) (hb : IsLogspaceComputableFn k b)
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k (fun n p => if a n p < b n p then f n p else g n p) :=
  isLogspaceComputableFn_ifLt a b f g ha hb hf hg

private lemma ls_ifEq {k : ℕ} {a b f g : ℕ → (Fin k → ℕ) → ℕ}
    (ha : IsLogspaceComputableFn k a) (hb : IsLogspaceComputableFn k b)
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k (fun n p => if a n p = b n p then f n p else g n p) :=
  isLogspaceComputableFn_ifEq a b f g ha hb hf hg

lemma propEquivCircuit_hasParamDirectGen {k : ℕ}
    (m wT : ℕ → (Fin k → ℕ) → ℕ)
    (hm : IsLogspaceComputableFn k m) (hw : IsLogspaceComputableFn k wT) :
    HasParamDirectCircuitGen k (fun N p => propEquivCircuit (m N p) (wT N p)) := by
  have hniFn : IsLogspaceComputableFn k (fun N p => m N p + m N p * m N p * wT N p) :=
    ls_add hm (ls_mul (ls_mul hm hm) hw)
  have hzeroM : HasParamDirectCircuitGen k (fun _ _ => constCircuit 0 0 Fin.elim0) :=
    constCircuit_hasParamDirectGen (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => Fin.elim0)
      (ls_const 0) (ls_const 0)
      (isLogspaceComputableFn_congr (fun _ _ => by dsimp only; split_ifs <;> first | rfl | omega) (ls_const 0))
  have hzeroW : HasParamDirectCircuitGen k (fun N p => constCircuit (m N p + m N p * m N p * wT N p) (m N p * m N p) (fun _ => true)) :=
    constCircuit_hasParamDirectGen (fun N p => m N p + m N p * m N p * wT N p) (fun N p => m N p * m N p)
      (fun _ _ _ => true) hniFn (ls_mul hm hm)
      (isLogspaceComputableFn_congr (fun N a => by dsimp only; split_ifs <;> simp_all)
        (ls_ifLt (ls_proj (Fin.last k)) (isLogspaceComputableFn_weakenLast (ls_mul hm hm)) (ls_const 1) (ls_const 0)))
  let mNZ : ℕ → (Fin k → ℕ) → ℕ := fun N p => if m N p = 0 then 1 else m N p
  let wNZ : ℕ → (Fin k → ℕ) → ℕ := fun N p => if wT N p = 0 then 1 else wT N p
  have hmNZ : IsLogspaceComputableFn k mNZ := ls_ite0 hm hm (ls_const 1)
  have hwNZ : IsLogspaceComputableFn k wNZ := ls_ite0 hw hw (ls_const 1)
  have hmNZ_ne : ∀ N p, mNZ N p ≠ 0 := fun N p => by dsimp only [mNZ]; split_ifs <;> omega
  have hwNZ_ne : ∀ N p, wNZ N p ≠ 0 := fun N p => by dsimp only [wNZ]; split_ifs <;> omega
  let niNZ : ℕ → (Fin k → ℕ) → ℕ := fun N p => mNZ N p + mNZ N p * mNZ N p * wNZ N p
  have hniNZ : IsLogspaceComputableFn k niNZ := ls_add hmNZ (ls_mul (ls_mul hmNZ hmNZ) hwNZ)
  -- Level k+1: q = snoc p ii
  let m1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun N q => mNZ N fun i => q i.castSucc
  let w1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun N q => wNZ N fun i => q i.castSucc
  let ni1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun N q => m1 N q + m1 N q * m1 N q * w1 N q
  let ii1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun N q => if q (Fin.last k) < m1 N q * m1 N q then q (Fin.last k) else 0
  have hm1 : IsLogspaceComputableFn (k + 1) m1 := isLogspaceComputableFn_weakenLast hmNZ
  have hw1 : IsLogspaceComputableFn (k + 1) w1 := isLogspaceComputableFn_weakenLast hwNZ
  have hni1 : IsLogspaceComputableFn (k + 1) ni1 := ls_add hm1 (ls_mul (ls_mul hm1 hm1) hw1)
  have hii1 : IsLogspaceComputableFn (k + 1) ii1 :=
    ls_ifLt (ls_proj (Fin.last k)) (ls_mul hm1 hm1) (ls_proj (Fin.last k)) (ls_const 0)
  have hm1_ne : ∀ N q, m1 N q ≠ 0 := fun N q => hmNZ_ne N (fun i => q i.castSucc)
  have hw1_ne : ∀ N q, w1 N q ≠ 0 := fun N q => hwNZ_ne N (fun i => q i.castSucc)
  have hii1_lt : ∀ N q, ii1 N q < m1 N q * m1 N q := fun N q => by
    dsimp only [ii1]; split_ifs with h
    · exact h
    · exact Nat.mul_pos (Nat.pos_of_ne_zero (hm1_ne N q)) (Nat.pos_of_ne_zero (hm1_ne N q))
  -- Level k+2: r = snoc q jj
  let m2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun N r => m1 N fun i => r i.castSucc
  let w2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun N r => w1 N fun i => r i.castSucc
  let ni2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun N r => m2 N r + m2 N r * m2 N r * w2 N r
  let ii2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun N r => ii1 N fun i => r i.castSucc
  let jj2 : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun N r => if r (Fin.last (k + 1)) < m2 N r * m2 N r then r (Fin.last (k + 1)) else 0
  have hm2 : IsLogspaceComputableFn (k + 2) m2 := isLogspaceComputableFn_weakenLast hm1
  have hw2 : IsLogspaceComputableFn (k + 2) w2 := isLogspaceComputableFn_weakenLast hw1
  have hni2 : IsLogspaceComputableFn (k + 2) ni2 := ls_add hm2 (ls_mul (ls_mul hm2 hm2) hw2)
  have hii2 : IsLogspaceComputableFn (k + 2) ii2 := isLogspaceComputableFn_weakenLast hii1
  have hjj2 : IsLogspaceComputableFn (k + 2) jj2 :=
    ls_ifLt (ls_proj (Fin.last (k + 1))) (ls_mul hm2 hm2) (ls_proj (Fin.last (k + 1))) (ls_const 0)
  have hm2_pos : ∀ N r, 0 < m2 N r := fun N r => Nat.pos_of_ne_zero (hm1_ne N (fun i => r i.castSucc))
  have hii2_lt : ∀ N r, ii2 N r < m2 N r * m2 N r := fun N r => hii1_lt N (fun i => r i.castSucc)
  have hjj2_lt : ∀ N r, jj2 N r < m2 N r * m2 N r := fun N r => by
    dsimp only [jj2]; split_ifs with h
    · exact h
    · exact Nat.mul_pos (hm2_pos N r) (hm2_pos N r)
  let mkMulPair : Bool → ∀ N r, SC (ni2 N r) (2 * w2 N r) := fun swap N r =>
    let i := ii2 N r / m2 N r; let i' := ii2 N r % m2 N r
    let j1 := jj2 N r / m2 N r; let j2 := jj2 N r % m2 N r
    have hi : i < m2 N r := div_lt_of_lt_mul_left (hii2_lt N r)
    have hi' : i' < m2 N r := Nat.mod_lt _ (hm2_pos N r)
    have hj1 : j1 < m2 N r := div_lt_of_lt_mul_left (hjj2_lt N r)
    have hj2 : j2 < m2 N r := Nat.mod_lt _ (hm2_pos N r)
    scPipeDirect (scWire (ni2 N r) (2 * w2 N r) fun u =>
      if hu : u.1 < w2 N r then
        let ja := if swap then j2 else j1
        have hja : ja < m2 N r := by dsimp only [ja]; split_ifs <;> assumption
        ⟨m2 N r + (i * m2 N r + ja) * w2 N r + u.1,
          lt_of_eq_of_lt (Nat.add_assoc _ _ _)
            (Nat.add_lt_add_left (mul_add_lt_mul_left (mul_add_lt_mul_left hi hja) hu) (m2 N r))⟩
      else
        let jb := if swap then j1 else j2
        have hjb : jb < m2 N r := by dsimp only [jb]; split_ifs <;> assumption
        have huSub : u.1 - w2 N r < w2 N r := by omega
        ⟨m2 N r + (i' * m2 N r + jb) * w2 N r + (u.1 - w2 N r),
          lt_of_eq_of_lt (Nat.add_assoc _ _ _)
            (Nat.add_lt_add_left (mul_add_lt_mul_left (mul_add_lt_mul_left hi' hjb) huSub) (m2 N r))⟩)
      (scOf (mulCircuit (w2 N r)) (mulCircuit_numInputs _) (mulCircuit_numOutputs _))
  have hmkMul : ∀ swap, HasParamDirectCircuitGen (k + 2) (fun N r => (mkMulPair swap N r).c) := by
    intro swap
    refine scPipeDirect_hasParamDirectGen _ _ ?_ (mulCircuit_hasParamDirectGen_param w2 hw2)
    refine wirePermCircuit_hasParamDirectGen ni2 (fun N r => 2 * w2 N r) _ hni2 (ls_mul (ls_const 2) hw2) ?_
    have hm3 := isLogspaceComputableFn_weakenLast hm2
    have hw3 := isLogspaceComputableFn_weakenLast hw2
    have hii3 := isLogspaceComputableFn_weakenLast hii2
    have hjj3 := isLogspaceComputableFn_weakenLast hjj2
    have hu3 : IsLogspaceComputableFn (k + 3) (fun _ a => a (Fin.last (k + 2))) := ls_proj (Fin.last (k + 2))
    have hi3 := ls_div hii3 hm3; have hi3' := ls_mod hii3 hm3
    have hj1_3 := ls_div hjj3 hm3; have hj2_3 := ls_mod hjj3 hm3
    cases swap
    · refine isLogspaceComputableFn_congr (fun N a => ?_)
        (ls_ifLt hu3 (ls_mul (ls_const 2) hw3)
          (ls_ifLt hu3 hw3
            (ls_add (ls_add hm3 (ls_mul (ls_add (ls_mul hi3 hm3) hj1_3) hw3)) hu3)
            (ls_add (ls_add hm3 (ls_mul (ls_add (ls_mul hi3' hm3) hj2_3) hw3)) (ls_sub hu3 hw3)))
          (ls_const 0))
      dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl
    · refine isLogspaceComputableFn_congr (fun N a => ?_)
        (ls_ifLt hu3 (ls_mul (ls_const 2) hw3)
          (ls_ifLt hu3 hw3
            (ls_add (ls_add hm3 (ls_mul (ls_add (ls_mul hi3 hm3) hj2_3) hw3)) hu3)
            (ls_add (ls_add hm3 (ls_mul (ls_add (ls_mul hi3' hm3) hj1_3) hw3)) (ls_sub hu3 hw3)))
          (ls_const 0))
      dsimp only; simp only [↓reduceIte]; split_ifs <;> rfl
  let innerSC : ∀ N r, SC (ni2 N r) 1 := fun N r =>
    let eqP := scPipeDirect (scCastOut (two_mul (2 * w2 N r)).symm (scShare (mkMulPair false N r) (mkMulPair true N r)))
      (scOf (eqBitsCircuit (2 * w2 N r)) (eqBitsCircuit_numInputs _) (eqBitsCircuit_numOutputs _))
    let bothJ := scPipeDirect (scCastOut (by decide : 2 = 2 * 1) (scWire (ni2 N r) 2 fun u =>
      if u.1 = 0 then ⟨jj2 N r / m2 N r, Nat.lt_of_lt_of_le (div_lt_of_lt_mul_left (hjj2_lt N r)) (Nat.le_add_right _ _)⟩
      else ⟨jj2 N r % m2 N r, Nat.lt_of_lt_of_le (Nat.mod_lt _ (hm2_pos N r)) (Nat.le_add_right _ _)⟩))
      (scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true))
    let notBothJ := scPipeDirect bothJ
      (scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
    scPipeDirect (scCastOut (by decide : 1 + 1 = 2 * 1) (scShare notBothJ eqP))
      (scOf (bitwiseOpCircuit 1 false) (bitwiseOpCircuit_numInputs 1 false) (bitwiseOpCircuit_numOutputs 1 false))
  have hinner : HasParamDirectCircuitGen (k + 2) (fun N r => (innerSC N r).c) := by
    have heqP := scPipeDirect_hasParamDirectGen
      (fun N r => scCastOut (two_mul (2 * w2 N r)).symm (scShare (mkMulPair false N r) (mkMulPair true N r)))
      (fun N r => scOf (eqBitsCircuit (2 * w2 N r)) (eqBitsCircuit_numInputs _) (eqBitsCircuit_numOutputs _))
      (scShare_hasParamDirectGen _ _ (hmkMul false) (hmkMul true))
      (eqBitsCircuit_hasParamDirectGen (fun N r => 2 * w2 N r) (ls_mul (ls_const 2) hw2))
    have hwireJ : HasParamDirectCircuitGen (k + 2) (fun N r => (scWire (ni2 N r) 2 fun u =>
        if u.1 = 0 then ⟨jj2 N r / m2 N r, Nat.lt_of_lt_of_le (div_lt_of_lt_mul_left (hjj2_lt N r)) (Nat.le_add_right _ _)⟩
        else ⟨jj2 N r % m2 N r, Nat.lt_of_lt_of_le (Nat.mod_lt _ (hm2_pos N r)) (Nat.le_add_right _ _)⟩).c) := by
      refine wirePermCircuit_hasParamDirectGen ni2 (fun _ _ => 2) _ hni2 (ls_const 2) ?_
      have hm3 := isLogspaceComputableFn_weakenLast hm2
      have hjj3 := isLogspaceComputableFn_weakenLast hjj2
      have hu3 : IsLogspaceComputableFn (k + 3) (fun _ a => a (Fin.last (k + 2))) := ls_proj (Fin.last (k + 2))
      refine isLogspaceComputableFn_congr (fun N a => ?_)
        (ls_ifLt hu3 (ls_const 2)
          (ls_ifEq hu3 (ls_const 0) (ls_div hjj3 hm3) (ls_mod hjj3 hm3)) (ls_const 0))
      dsimp only; split_ifs <;> rfl
    have hbothJ := scPipeDirect_hasParamDirectGen
      (fun N r => scCastOut (by decide : 2 = 2 * 1) (scWire (ni2 N r) 2 fun u =>
        if u.1 = 0 then ⟨jj2 N r / m2 N r, Nat.lt_of_lt_of_le (div_lt_of_lt_mul_left (hjj2_lt N r)) (Nat.le_add_right _ _)⟩
        else ⟨jj2 N r % m2 N r, Nat.lt_of_lt_of_le (Nat.mod_lt _ (hm2_pos N r)) (Nat.le_add_right _ _)⟩))
      (fun _ _ => scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true))
      hwireJ (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1))
    have hnotBothJ := scPipeDirect_hasParamDirectGen _
      (fun _ _ => scOf (bitwiseNotCircuit 1) (bitwiseNotCircuit_numInputs 1) (bitwiseNotCircuit_numOutputs 1))
      hbothJ (bitwiseNotCircuit_hasParamDirectGen (fun _ _ => 1) (ls_const 1))
    exact scPipeDirect_hasParamDirectGen
      (fun N r => scCastOut (by decide : 1 + 1 = 2 * 1) (scShare _ _))
      (fun _ _ => scOf (bitwiseOpCircuit 1 false) (bitwiseOpCircuit_numInputs 1 false) (bitwiseOpCircuit_numOutputs 1 false))
      (scShare_hasParamDirectGen _ _ hnotBothJ heqP)
      (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) false (ls_const 1))
  have hpair : HasParamDirectCircuitGen (k + 1) (fun N q =>
      (propEquivPairSC (m1 N q) (w1 N q) (hm1_ne N q) (hw1_ne N q) ⟨ii1 N q, hii1_lt N q⟩).c) := by
    let innerCast : ∀ N q, Fin (m1 N q * m1 N q) → SC (ni1 N q) 1 := fun N q jj =>
      have hni_eq : ni2 N (Fin.snoc q jj.1) = ni1 N q := by
        have hsc : (fun i : Fin (k + 1) => Fin.snoc (α := fun _ => ℕ) q jj.1 i.castSucc) = q := by
          funext i; simp only [Fin.snoc_castSucc]
        dsimp only [ni2, ni1, m2, w2]; rw [hsc]
      ⟨(innerSC N (Fin.snoc q jj.1)).c, (innerSC N (Fin.snoc q jj.1)).hIn.trans hni_eq, (innerSC N (Fin.snoc q jj.1)).hOut⟩
    have hallJ : HasParamDirectCircuitGen (k + 1) (fun N q =>
        (scArray (ni1 N q) 1 (m1 N q * m1 N q) (innerCast N q)).c) :=
      scArray_hasParamDirectGen ni1 (fun _ _ => 1) (fun N q => m1 N q * m1 N q)
        innerCast (fun N r => (innerSC N r).c) hni1 (ls_const 1) (ls_mul hm1 hm1) hinner (fun _ _ _ => rfl)
    have hallJOk := scPipeDirect_hasParamDirectGen
      (fun N q => scCastOut (mul_one (m1 N q * m1 N q)) (scArray (ni1 N q) 1 (m1 N q * m1 N q) (innerCast N q)))
      (fun N q => scOf (balancedBoolTreeCircuit (m1 N q * m1 N q) false)
        (balancedBoolTreeCircuit_numInputs _ false) (balancedBoolTreeCircuit_numOutputs _ false))
      hallJ (balancedBoolTreeCircuit_hasParamDirectGen (fun N q => m1 N q * m1 N q) false (ls_mul hm1 hm1))
    have hwireI : HasParamDirectCircuitGen (k + 1) (fun N q => (scWire (ni1 N q) 2 fun u =>
        if u.1 = 0 then ⟨ii1 N q / m1 N q, Nat.lt_of_lt_of_le (div_lt_of_lt_mul_left (hii1_lt N q)) (Nat.le_add_right _ _)⟩
        else ⟨ii1 N q % m1 N q, Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero (hm1_ne N q))) (Nat.le_add_right _ _)⟩).c) := by
      refine wirePermCircuit_hasParamDirectGen ni1 (fun _ _ => 2) _ hni1 (ls_const 2) ?_
      have hm2' := isLogspaceComputableFn_weakenLast hm1
      have hii2' := isLogspaceComputableFn_weakenLast hii1
      have hu2 : IsLogspaceComputableFn (k + 2) (fun _ a => a (Fin.last (k + 1))) := ls_proj (Fin.last (k + 1))
      refine isLogspaceComputableFn_congr (fun N a => ?_)
        (ls_ifLt hu2 (ls_const 2)
          (ls_ifEq hu2 (ls_const 0) (ls_div hii2' hm2') (ls_mod hii2' hm2')) (ls_const 0))
      dsimp only; split_ifs <;> rfl
    have hbothI := scPipeDirect_hasParamDirectGen
      (fun N q => scCastOut (by decide : 2 = 2 * 1) (scWire (ni1 N q) 2 fun u =>
        if u.1 = 0 then ⟨ii1 N q / m1 N q, Nat.lt_of_lt_of_le (div_lt_of_lt_mul_left (hii1_lt N q)) (Nat.le_add_right _ _)⟩
        else ⟨ii1 N q % m1 N q, Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero (hm1_ne N q))) (Nat.le_add_right _ _)⟩))
      (fun _ _ => scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true))
      hwireI (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1))
    have hres := scPipeDirect_hasParamDirectGen
      (fun N q => scCastOut (by decide : 1 + 1 = 2 * 1) (scShare _ _))
      (fun _ _ => scOf (bitwiseOpCircuit 1 true) (bitwiseOpCircuit_numInputs 1 true) (bitwiseOpCircuit_numOutputs 1 true))
      (scShare_hasParamDirectGen _ _ hbothI hallJOk)
      (bitwiseOpCircuit_hasParamDirectGen (fun _ _ => 1) true (ls_const 1))
    refine hasParamDirectCircuitGen_congr (fun N q => ?_) hres
    dsimp only [propEquivPairSC, scPipeDirect, scPipe, scCastOut, scShare, scArray, scOf, scWire]
    refine composeCircuit_congr_eq (shareParCircuit_congr_eq rfl (composeCircuit_congr_eq ?_ rfl (fun _ _ h => by simp [h]))) rfl (fun _ _ h => by simp [h])
    refine shareParArrayCircuit_congr _ _ _ _ _ _ _ _ _ fun jj => ?_
    dsimp only [innerCast, innerSC, mkMulPair, scPipeDirect, scPipe, scCastOut, scShare, scOf, scWire, m2, w2, ni2, ii2, jj2]
    have hsc : (fun i : Fin (k + 1) => Fin.snoc (α := fun _ => ℕ) q jj.1 i.castSucc) = q := by
      funext i; simp only [Fin.snoc_castSucc]
    have hsl : Fin.snoc (α := fun _ => ℕ) q jj.1 (Fin.last (k + 1)) = jj.1 := by simp only [Fin.snoc_last]
    have hcongr_wire : ∀ {niA niB noA noB : ℕ} (hni : niA = niB) (hno : noA = noB)
        (fA : Fin noA → Fin niA) (fB : Fin noB → Fin niB),
        (∀ u h1 h2, (fA ⟨u, h1⟩).1 = (fB ⟨u, h2⟩).1) →
        wirePermCircuit niA noA fA = wirePermCircuit niB noB fB := by
      intro _ _ _ _ hni hno fA fB hf; subst hni; subst hno; congr 1; funext ⟨u, hu⟩; exact Fin.ext (hf u hu hu)
    refine composeCircuit_congr_eq (shareParCircuit_congr_eq
      (composeCircuit_congr_eq (composeCircuit_congr_eq ?_ rfl (fun _ _ h => by simp [h])) rfl (fun _ _ h => by simp [h]))
      (composeCircuit_congr_eq (shareParCircuit_congr_eq
        (composeCircuit_congr_eq ?_ (by simp only [hsc]) (fun _ _ h => by simp [h]))
        (composeCircuit_congr_eq ?_ (by simp only [hsc]) (fun _ _ h => by simp [h])))
        (by simp only [hsc]) (fun _ _ h => by simp [h]))) rfl (fun _ _ h => by simp [h])
    · refine hcongr_wire (by simp only [hsc]) rfl _ _ fun u hu1 hu2 => ?_
      dsimp only; simp only [hsc, hsl, jj.2, ↓reduceIte]; split_ifs <;> rfl
    · refine hcongr_wire (by simp only [hsc]) (by simp only [hsc]) _ _ fun u hu1 hu2 => ?_
      dsimp only; simp only [hsc, hsl, jj.2, ↓reduceIte, Bool.false_eq_true]
      split_ifs <;> rfl
    · refine hcongr_wire (by simp only [hsc]) (by simp only [hsc]) _ _ fun u hu1 hu2 => ?_
      dsimp only; simp only [hsc, hsl, jj.2, ↓reduceIte]
      split_ifs <;> rfl
  have hnz : HasParamDirectCircuitGen k (fun N p =>
      (scCastOut (mul_one (mNZ N p * mNZ N p))
        (scArray (niNZ N p) 1 (mNZ N p * mNZ N p) (propEquivPairSC (mNZ N p) (wNZ N p) (hmNZ_ne N p) (hwNZ_ne N p)))).c) := by
    refine scArray_hasParamDirectGen niNZ (fun _ _ => 1) (fun N p => mNZ N p * mNZ N p)
      (fun N p => propEquivPairSC (mNZ N p) (wNZ N p) (hmNZ_ne N p) (hwNZ_ne N p))
      (fun N q => (propEquivPairSC (m1 N q) (w1 N q) (hm1_ne N q) (hw1_ne N q) ⟨ii1 N q, hii1_lt N q⟩).c)
      hniNZ (ls_const 1) (ls_mul hmNZ hmNZ) hpair fun N p ii => ?_
    have hsc : (fun i : Fin k => Fin.snoc (α := fun _ => ℕ) p ii.1 i.castSucc) = p := by
      funext i; simp only [Fin.snoc_castSucc]
    have hsl : Fin.snoc (α := fun _ => ℕ) p ii.1 (Fin.last k) = ii.1 := by simp only [Fin.snoc_last]
    have hcongr_pair : ∀ {mA mB wA wB : ℕ} (hm : mA = mB) (hw : wA = wB)
        (h1 : mA ≠ 0) (h2 : wA ≠ 0) (h3 : mB ≠ 0) (h4 : wB ≠ 0)
        (a : Fin (mA * mA)) (b : Fin (mB * mB)), a.1 = b.1 →
        (propEquivPairSC mA wA h1 h2 a).c = (propEquivPairSC mB wB h3 h4 b).c := by
      intro _ _ _ _ hm hw _ _ _ _ a b hab
      subst hm; subst hw; cases Fin.ext hab; rfl
    refine hcongr_pair (by dsimp only [m1]; simp only [hsc]) (by dsimp only [w1]; simp only [hsc]) _ _ _ _ _ _ ?_
    dsimp only [m1, ii1]; simp only [hsc, hsl, ii.2, ↓reduceIte]
  refine hasParamDirectCircuitGen_congr (fun N p => ?_)
    (hasParamDirectCircuitGen_ite m _ _ hm hzeroM (hasParamDirectCircuitGen_ite wT _ _ hw hzeroW hnz))
  by_cases hm0 : m N p = 0
  · rw [if_pos hm0]; dsimp only [propEquivCircuit, propEquivSC]; rw [dif_pos hm0]
  · rw [if_neg hm0]
    by_cases hw0 : wT N p = 0
    · rw [if_pos hw0]; dsimp only [propEquivCircuit, propEquivSC]; rw [dif_neg hm0, dif_pos hw0]; rfl
    · rw [if_neg hw0]; dsimp only [propEquivCircuit, propEquivSC]; rw [dif_neg hm0, dif_neg hw0]
      have hm_eq : mNZ N p = m N p := if_neg hm0
      have hw_eq : wNZ N p = wT N p := if_neg hw0
      have hcongr : ∀ {m1 m2 w1 w2 : ℕ} (hm : m1 = m2) (hw : w1 = w2)
          (h1 : m1 ≠ 0) (h2 : w1 ≠ 0) (h3 : m2 ≠ 0) (h4 : w2 ≠ 0),
          (scCastOut (mul_one (m1 * m1)) (scArray (m1 + m1 * m1 * w1) 1 (m1 * m1) (propEquivPairSC m1 w1 h1 h2))).c =
          (scCastOut (mul_one (m2 * m2)) (scArray (m2 + m2 * m2 * w2) 1 (m2 * m2) (propEquivPairSC m2 w2 h3 h4))).c := by
        intro m1 m2 w1 w2 hm hw _ _ _ _; subst hm; subst hw; rfl
      exact hcongr hm_eq hw_eq (hmNZ_ne N p) (hwNZ_ne N p) hm0 hw0

end RealCorankOneMonoids
