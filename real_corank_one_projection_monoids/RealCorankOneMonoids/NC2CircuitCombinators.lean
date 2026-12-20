module

public import RealCorankOneMonoids.NC2MachineModel

@[expose] public section

set_option autoImplicit false

open scoped Matrix

namespace RealCorankOneMonoids

section LogspaceProgAndCombinators

def GateOp.tag {ni ng : ℕ} : GateOp ni ng → ℕ
  | .const _ => 0
  | .input _ => 1
  | .not _ => 2
  | .and _ _ => 3
  | .or _ _ => 4

def GateOp.arg1 {ni ng : ℕ} : GateOp ni ng → ℕ
  | .const b => if b then 1 else 0
  | .input i => i.1
  | .not g => g.1
  | .and g₁ _ => g₁.1
  | .or g₁ _ => g₁.1

def GateOp.arg2 {ni ng : ℕ} : GateOp ni ng → ℕ
  | .const _ => 0
  | .input _ => 0
  | .not _ => 0
  | .and _ g₂ => g₂.1
  | .or _ g₂ => g₂.1

/-- Direct logspace circuit-description specification for a `ℕ`-indexed circuit family `C`. -/
structure HasDirectCircuitGen (C : ℕ → BoolCircuit) : Prop where
  numInputs_comp : IsLogspaceComputableFn 0 (fun n _ => (C n).numInputs)
  numGates_comp : IsLogspaceComputableFn 0 (fun n _ => (C n).numGates)
  numOutputs_comp : IsLogspaceComputableFn 0 (fun n _ => (C n).numOutputs)
  gateTag_comp : IsLogspaceComputableFn 1 (fun n a =>
    if h : a 0 < (C n).numGates then ((C n).gate ⟨a 0, h⟩).tag else 0)
  gateArg1_comp : IsLogspaceComputableFn 1 (fun n a =>
    if h : a 0 < (C n).numGates then ((C n).gate ⟨a 0, h⟩).arg1 else 0)
  gateArg2_comp : IsLogspaceComputableFn 1 (fun n a =>
    if h : a 0 < (C n).numGates then ((C n).gate ⟨a 0, h⟩).arg2 else 0)
  depth_comp : IsLogspaceComputableFn 1 (fun n a =>
    if h : a 0 < (C n).numGates then (C n).depth ⟨a 0, h⟩ else 0)
  outputGate_comp : IsLogspaceComputableFn 1 (fun n a =>
    if h : a 0 < (C n).numOutputs then ((C n).outputGate ⟨a 0, h⟩).1 else 0)

/-- Parameterized direct circuit-description specification for `k`-parameter schema families. -/
structure HasParamDirectCircuitGen (k : ℕ) (S : ℕ → (Fin k → ℕ) → BoolCircuit) : Prop where
  numInputs_comp : IsLogspaceComputableFn k (fun n p => (S n p).numInputs)
  numGates_comp : IsLogspaceComputableFn k (fun n p => (S n p).numGates)
  numOutputs_comp : IsLogspaceComputableFn k (fun n p => (S n p).numOutputs)
  gateTag_comp : IsLogspaceComputableFn (k + 1) (fun n a =>
    let p : Fin k → ℕ := fun i => a i.castSucc
    let g := a (Fin.last k)
    if h : g < (S n p).numGates then ((S n p).gate ⟨g, h⟩).tag else 0)
  gateArg1_comp : IsLogspaceComputableFn (k + 1) (fun n a =>
    let p : Fin k → ℕ := fun i => a i.castSucc
    let g := a (Fin.last k)
    if h : g < (S n p).numGates then ((S n p).gate ⟨g, h⟩).arg1 else 0)
  gateArg2_comp : IsLogspaceComputableFn (k + 1) (fun n a =>
    let p : Fin k → ℕ := fun i => a i.castSucc
    let g := a (Fin.last k)
    if h : g < (S n p).numGates then ((S n p).gate ⟨g, h⟩).arg2 else 0)
  depth_comp : IsLogspaceComputableFn (k + 1) (fun n a =>
    let p : Fin k → ℕ := fun i => a i.castSucc
    let g := a (Fin.last k)
    if h : g < (S n p).numGates then (S n p).depth ⟨g, h⟩ else 0)
  outputGate_comp : IsLogspaceComputableFn (k + 1) (fun n a =>
    let p : Fin k → ℕ := fun i => a i.castSucc
    let o := a (Fin.last k)
    if h : o < (S n p).numOutputs then ((S n p).outputGate ⟨o, h⟩).1 else 0)

private lemma dgGetElem_mid {α : Type*} (L A B C : List α) (hL : L = (A ++ B) ++ C)
    {base i : ℕ} (hb : base = A.length) (hi : i < B.length)
    (hc : base + i < L.length) :
    L[base + i]'hc = B[i]'hi := by
  subst hL hb
  have hAB : A.length + i < (A ++ B).length := by simp [hi]
  refine (List.getElem_append_left hAB).trans ?_
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]

private def seqUInstrs {R : ℕ} (basePC : ℕ) (ops : List (SeqOp R)) : List (UInstr R) :=
  List.ofFn fun i : Fin ops.length => ops[i.1].toUInstr (basePC + i.1 + 1)

@[simp] private lemma seqUInstrs_length {R : ℕ} (basePC : ℕ) (ops : List (SeqOp R)) :
    (seqUInstrs basePC ops).length = ops.length := by
  simp [seqUInstrs]

private lemma seqUInstrs_getElem {R : ℕ} (basePC : ℕ) (ops : List (SeqOp R))
    {i : ℕ} (hi : i < ops.length)
    (h : i < (seqUInstrs basePC ops).length := by simp [hi]) :
    (seqUInstrs basePC ops)[i]'h = ops[i].toUInstr (basePC + i + 1) := by
  simp [seqUInstrs]

private def lpEmitNatPFCode {R : ℕ} (rVal : Fin R) (basePC retPC : ℕ) : List (UInstr R) :=
  [ .zeroBranch rVal (basePC + 1) (basePC + 2),
    .emit true retPC,
    .emit false (basePC + 3),
    .lsbBranch rVal (basePC + 4) (basePC + 5),
    .emit true (basePC + 6),
    .emit false (basePC + 6),
    .shr1 rVal basePC ]

@[simp] private lemma lpEmitNatPFCode_length {R : ℕ} (rVal : Fin R) (basePC retPC : ℕ) :
    (lpEmitNatPFCode rVal basePC retPC).length = 7 := rfl

private lemma lpEmitNatPF {R : ℕ} (hR : 0 < R) (code : List (UInstr R)) (hS : 0 < code.length)
    (basePC retPC : ℕ) (rVal : Fin R)
    (hbase : basePC + 7 ≤ code.length) (hret : retPC < code.length)
    (hslice : ∀ j (hj : j < 7),
      code[basePC + j]'(by omega) = (lpEmitNatPFCode rVal basePC retPC)[j]'(by simp [hj]))
    (x : ℕ) (regs : Fin R → ℕ) (hregs : regs rVal = x) (out : List Bool) :
    let P := compileUProg R hR code hS
    ∃ Δ : ℕ,
      let cfg0 : ProgConfig P.numRegs P.numStates := ⟨⟨basePC, by dsimp [P, compileUProg]; omega⟩, regs, out⟩
      (Nat.iterate P.stepConfig Δ cfg0).pc = ⟨retPC, by dsimp [P, compileUProg]; omega⟩ ∧
      (Nat.iterate P.stepConfig Δ cfg0).out = out ++ encodeNatPF x ∧
      (∀ r : Fin R, r ≠ rVal → (Nat.iterate P.stepConfig Δ cfg0).regs r = regs r) ∧
      ∀ t ≤ Δ,
        (∀ r : Fin R, r ≠ rVal → (Nat.iterate P.stepConfig t cfg0).regs r = regs r) ∧
        (Nat.iterate P.stepConfig t cfg0).regs rVal ≤ x := by
  intro P
  induction x using Nat.strong_induction_on generalizing regs out with
  | ind x ih =>
    let cfg0 : ProgConfig P.numRegs P.numStates := ⟨⟨basePC, by dsimp [P, compileUProg]; omega⟩, regs, out⟩
    have hi0 : P.instr ⟨basePC, by dsimp [P, compileUProg]; omega⟩ =
        .zeroBranch rVal ⟨basePC + 1, by dsimp [P, compileUProg]; omega⟩
          ⟨basePC + 2, by dsimp [P, compileUProg]; omega⟩ := by
      have hm : code[basePC]'(by omega) = (lpEmitNatPFCode rVal basePC retPC)[0] := hslice 0 (by decide)
      change (code[basePC]'(by omega)).toRegInstr code.length hS = _
      rw [hm]; exact toRegInstr_zeroBranch hS rfl rfl rfl
    have hi1 : P.instr ⟨basePC + 1, by dsimp [P, compileUProg]; omega⟩ =
        .emit true ⟨retPC, by dsimp [P, compileUProg]; omega⟩ := by
      have hm : code[basePC + 1]'(by omega) = (lpEmitNatPFCode rVal basePC retPC)[1] := hslice 1 (by decide)
      change (code[basePC + 1]'(by omega)).toRegInstr code.length hS = _
      rw [hm]; exact toRegInstr_emit hS rfl
    have hi2 : P.instr ⟨basePC + 2, by dsimp [P, compileUProg]; omega⟩ =
        .emit false ⟨basePC + 3, by dsimp [P, compileUProg]; omega⟩ := by
      have hm : code[basePC + 2]'(by omega) = (lpEmitNatPFCode rVal basePC retPC)[2] := hslice 2 (by decide)
      change (code[basePC + 2]'(by omega)).toRegInstr code.length hS = _
      rw [hm]; exact toRegInstr_emit hS rfl
    have hi3 : P.instr ⟨basePC + 3, by dsimp [P, compileUProg]; omega⟩ =
        .lsbBranch rVal ⟨basePC + 4, by dsimp [P, compileUProg]; omega⟩
          ⟨basePC + 5, by dsimp [P, compileUProg]; omega⟩ := by
      have hm : code[basePC + 3]'(by omega) = (lpEmitNatPFCode rVal basePC retPC)[3] := hslice 3 (by decide)
      change (code[basePC + 3]'(by omega)).toRegInstr code.length hS = _
      rw [hm]; exact toRegInstr_lsbBranch hS rfl rfl rfl
    have hi4 : P.instr ⟨basePC + 4, by dsimp [P, compileUProg]; omega⟩ =
        .emit true ⟨basePC + 6, by dsimp [P, compileUProg]; omega⟩ := by
      have hm : code[basePC + 4]'(by omega) = (lpEmitNatPFCode rVal basePC retPC)[4] := hslice 4 (by decide)
      change (code[basePC + 4]'(by omega)).toRegInstr code.length hS = _
      rw [hm]; exact toRegInstr_emit hS rfl
    have hi5 : P.instr ⟨basePC + 5, by dsimp [P, compileUProg]; omega⟩ =
        .emit false ⟨basePC + 6, by dsimp [P, compileUProg]; omega⟩ := by
      have hm : code[basePC + 5]'(by omega) = (lpEmitNatPFCode rVal basePC retPC)[5] := hslice 5 (by decide)
      change (code[basePC + 5]'(by omega)).toRegInstr code.length hS = _
      rw [hm]; exact toRegInstr_emit hS rfl
    have hi6 : P.instr ⟨basePC + 6, by dsimp [P, compileUProg]; omega⟩ =
        .shr1 rVal ⟨basePC, by dsimp [P, compileUProg]; omega⟩ := by
      have hm : code[basePC + 6]'(by omega) = (lpEmitNatPFCode rVal basePC retPC)[6] := hslice 6 (by decide)
      change (code[basePC + 6]'(by omega)).toRegInstr code.length hS = _
      rw [hm]; exact toRegInstr_shr1 hS rfl rfl
    cases x with
    | zero =>
      have hs1 : P.stepConfig cfg0 = ⟨⟨basePC + 1, by dsimp [P, compileUProg]; omega⟩, regs, out⟩ := by
        dsimp [LogspaceProg.stepConfig, cfg0]; rw [hi0]; dsimp; rw [if_pos hregs]
      have hs2 : P.stepConfig (P.stepConfig cfg0) =
          ⟨⟨retPC, by dsimp [P, compileUProg]; omega⟩, regs, out ++ [true]⟩ := by
        rw [hs1]; dsimp [LogspaceProg.stepConfig]; rw [hi1]
      refine ⟨2, ?_, ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', Function.iterate_one, hs2]
      · rw [Function.iterate_succ_apply', Function.iterate_one, hs2]; simp [encodeNatPF]
      · intro r _; rw [Function.iterate_succ_apply', Function.iterate_one, hs2]
      · intro t ht
        rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
        · exact ⟨fun _ _ => rfl, le_of_eq hregs⟩
        · rw [Function.iterate_one, hs1]; exact ⟨fun _ _ => rfl, le_of_eq hregs⟩
        · rw [Function.iterate_succ_apply', Function.iterate_one, hs2]
          exact ⟨fun _ _ => rfl, le_of_eq hregs⟩
    | succ x' =>
      have hne0 : regs rVal ≠ 0 := by omega
      have hs1 : P.stepConfig cfg0 = ⟨⟨basePC + 2, by dsimp [P, compileUProg]; omega⟩, regs, out⟩ := by
        dsimp [LogspaceProg.stepConfig, cfg0]; rw [hi0]; dsimp; rw [if_neg hne0]
      have hs2 : P.stepConfig (P.stepConfig cfg0) =
          ⟨⟨basePC + 3, by dsimp [P, compileUProg]; omega⟩, regs, out ++ [false]⟩ := by
        rw [hs1]; dsimp [LogspaceProg.stepConfig]; rw [hi2]
      let cfg2 := P.stepConfig (P.stepConfig cfg0)
      have hs3 : P.stepConfig cfg2 =
          ⟨⟨if regs rVal % 2 = 1 then basePC + 4 else basePC + 5,
            by dsimp [P, compileUProg]; split_ifs <;> omega⟩,
            regs, out ++ [false]⟩ := by
        dsimp [cfg2]; rw [hs2]; dsimp [LogspaceProg.stepConfig]; rw [hi3]; dsimp only
        split_ifs <;> rfl
      let b := decide ((x' + 1) % 2 = 1)
      have hs4 : P.stepConfig (P.stepConfig cfg2) =
          ⟨⟨basePC + 6, by dsimp [P, compileUProg]; omega⟩, regs, out ++ [false, b]⟩ := by
        rw [hs3]; dsimp [LogspaceProg.stepConfig]
        by_cases hmod : (x' + 1) % 2 = 1
        · have hrm : regs rVal % 2 = 1 := by omega
          have hb : b = true := by dsimp [b]; simp [hmod]
          simp only [hrm, ↓reduceIte, hi4, hb, List.append_assoc, List.cons_append, List.nil_append]
        · have hrm : regs rVal % 2 ≠ 1 := by omega
          have hb : b = false := by dsimp [b]; simp [hmod]
          simp only [hrm, ↓reduceIte, hi5, hb, List.append_assoc, List.cons_append, List.nil_append]
      let cfg4 := P.stepConfig (P.stepConfig cfg2)
      let regs' : Fin R → ℕ := fun r => if r = rVal then regs rVal / 2 else regs r
      have hs5 : P.stepConfig cfg4 =
          ⟨⟨basePC, by dsimp [P, compileUProg]; omega⟩, regs', out ++ [false, b]⟩ := by
        dsimp [cfg4]; rw [hs4]; dsimp [LogspaceProg.stepConfig]; rw [hi6]; rfl
      have hdiv_lt : (x' + 1) / 2 < x' + 1 := Nat.div_lt_self (Nat.succ_pos x') (by decide)
      have hregs'_val : regs' rVal = (x' + 1) / 2 := by dsimp [regs']; rw [if_pos rfl, hregs]
      have hregs'_pres : ∀ r : Fin R, r ≠ rVal → regs' r = regs r := fun r hr => by
        dsimp [regs']; rw [if_neg hr]
      obtain ⟨Δ', h_pc, h_out, h_regs, h_steps⟩ :=
        ih ((x' + 1) / 2) hdiv_lt regs' hregs'_val (out ++ [false, b])
      have h5_it : Nat.iterate P.stepConfig 5 cfg0 =
          ⟨⟨basePC, by dsimp [P, compileUProg]; omega⟩, regs', out ++ [false, b]⟩ := by
        change P.stepConfig cfg4 = _; exact hs5
      refine ⟨5 + Δ', ?_, ?_, ?_, ?_⟩
      · rw [lpProg_step_add, h5_it]; exact h_pc
      · rw [lpProg_step_add, h5_it, h_out, encodeNatPF]
        simp only [b, List.append_assoc, List.cons_append, List.nil_append]
      · intro r hr
        rw [lpProg_step_add, h5_it, h_regs r hr, hregs'_pres r hr]
      · intro t ht
        by_cases ht5 : t ≤ 4
        · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl | rfl | rfl
          · exact ⟨fun _ _ => rfl, le_of_eq hregs⟩
          · rw [Function.iterate_one, hs1]; exact ⟨fun _ _ => rfl, le_of_eq hregs⟩
          · change (∀ r, r ≠ rVal → cfg2.regs r = regs r) ∧ cfg2.regs rVal ≤ x' + 1
            dsimp [cfg2]; rw [hs2]; exact ⟨fun _ _ => rfl, le_of_eq hregs⟩
          · change (∀ r, r ≠ rVal → (P.stepConfig cfg2).regs r = regs r) ∧ (P.stepConfig cfg2).regs rVal ≤ x' + 1
            rw [hs3]; exact ⟨fun _ _ => rfl, le_of_eq hregs⟩
          · change (∀ r, r ≠ rVal → cfg4.regs r = regs r) ∧ cfg4.regs rVal ≤ x' + 1
            dsimp [cfg4]; rw [hs4]; exact ⟨fun _ _ => rfl, le_of_eq hregs⟩
        · have hte : t = 5 + (t - 5) := by omega
          rw [hte, lpProg_step_add, h5_it]
          have hst := h_steps (t - 5) (by omega)
          refine ⟨fun r hr => by rw [hst.1 r hr, hregs'_pres r hr], ?_⟩
          exact le_trans hst.2 (by omega)

private def lpSubSrc0 (R : ℕ) (hR : 0 < R) (Q : LogspaceProg) : Fin Q.numRegs → Option (Fin R) :=
  fun rq => if rq.1 = 0 then some ⟨0, hR⟩ else none

private def lpSubSrc1 (R : ℕ) (hR : 0 < R) (Q : LogspaceProg) (rIn : Fin R) :
    Fin Q.numRegs → Option (Fin R) :=
  fun rq => if rq.1 = 0 then some ⟨0, hR⟩ else if rq.1 = 1 then some rIn else none

private def lpSub0Code (R scratchBase : ℕ) (hSb : 1 < scratchBase)
    (Q : LogspaceProg) (hQ : 1 < Q.numRegs) (hR_q : scratchBase + Q.numRegs ≤ R)
    (rDst : Fin R) (basePC : ℕ) : List (UInstr R) :=
  let setup := mkSetupAux R scratchBase Q.numRegs hR_q (lpSubSrc0 R (by omega) Q) Q.numRegs le_rfl
  let regMap : Fin Q.numRegs → Fin R := fun rq => ⟨scratchBase + rq.1, by have := rq.isLt; omega⟩
  let pc_q := basePC + setup.length
  let pc_save := pc_q + Q.numStates
  seqUInstrs basePC setup ++ embedQInstrs Q regMap pc_q pc_save ++
    [.copy rDst ⟨scratchBase + 1, by omega⟩ (pc_save + 1)]

private lemma lpSub0Code_length (R scratchBase : ℕ) (hSb : 1 < scratchBase)
    (Q : LogspaceProg) (hQ : 1 < Q.numRegs) (hR_q : scratchBase + Q.numRegs ≤ R)
    (rDst : Fin R) (basePC : ℕ) :
    (lpSub0Code R scratchBase hSb Q hQ hR_q rDst basePC).length = Q.numRegs + Q.numStates + 1 := by
  simp [lpSub0Code, mkSetupAux_length]; omega

private def lpSub1Code (R scratchBase : ℕ) (hSb : 1 < scratchBase)
    (Q : LogspaceProg) (hQ : 2 < Q.numRegs) (hR_q : scratchBase + Q.numRegs ≤ R)
    (rIn rDst : Fin R) (basePC : ℕ) : List (UInstr R) :=
  let setup := mkSetupAux R scratchBase Q.numRegs hR_q (lpSubSrc1 R (by omega) Q rIn) Q.numRegs le_rfl
  let regMap : Fin Q.numRegs → Fin R := fun rq => ⟨scratchBase + rq.1, by have := rq.isLt; omega⟩
  let pc_q := basePC + setup.length
  let pc_save := pc_q + Q.numStates
  seqUInstrs basePC setup ++ embedQInstrs Q regMap pc_q pc_save ++
    [.copy rDst ⟨scratchBase + 2, by omega⟩ (pc_save + 1)]

private lemma lpSub1Code_length (R scratchBase : ℕ) (hSb : 1 < scratchBase)
    (Q : LogspaceProg) (hQ : 2 < Q.numRegs) (hR_q : scratchBase + Q.numRegs ≤ R)
    (rIn rDst : Fin R) (basePC : ℕ) :
    (lpSub1Code R scratchBase hSb Q hQ hR_q rIn rDst basePC).length = Q.numRegs + Q.numStates + 1 := by
  simp [lpSub1Code, mkSetupAux_length]; omega

private lemma lpRunSub0 {R scratchBase : ℕ} (hSb : 1 < scratchBase)
    (Q : LogspaceProg) (hQ : 1 < Q.numRegs) (hR_q : scratchBase + Q.numRegs ≤ R)
    (code : List (UInstr R)) (hS : 0 < code.length)
    (rDst : Fin R) (_hrDst : rDst.1 < scratchBase)
    (basePC : ℕ) (hEnd : basePC + (Q.numRegs + Q.numStates + 1) < code.length)
    (hslice : ∀ j (hj : j < Q.numRegs + Q.numStates + 1),
      code[basePC + j]'(by omega) =
        (lpSub0Code R scratchBase hSb Q hQ hR_q rDst basePC)[j]'(by rw [lpSub0Code_length]; exact hj))
    (n Kout_q Ktot T : ℕ) (hK_le : Kout_q ≤ Ktot)
    (hq_halt : Q.instr (Q.runWithArgs n Fin.elim0 T).pc = .halt)
    (hq_bnd : ∀ t ≤ T, ∀ r : Fin Q.numRegs, (Q.runWithArgs n Fin.elim0 t).regs r < (n + 2) ^ Kout_q)
    (regs : Fin R → ℕ) (hr0 : regs ⟨0, by omega⟩ = n)
    (hbnd_regs : ∀ r : Fin R, regs r < (n + 2) ^ Ktot) (out : List Bool) :
    let P := compileUProg R (by omega) code hS
    let M := (n + 2) ^ Ktot
    let nextPC := basePC + (Q.numRegs + Q.numStates + 1)
    ∃ Δ : ℕ,
      let cfg0 : ProgConfig P.numRegs P.numStates := ⟨⟨basePC, by dsimp [P, compileUProg]; omega⟩, regs, out⟩
      let cfgEnd := Nat.iterate P.stepConfig Δ cfg0
      cfgEnd.pc = ⟨nextPC, by dsimp [P, compileUProg]; omega⟩ ∧
      cfgEnd.out = out ∧
      cfgEnd.regs rDst = (Q.runWithArgs n Fin.elim0 T).regs ⟨1, hQ⟩ ∧
      (∀ r : Fin R, r.1 < scratchBase → r ≠ rDst → cfgEnd.regs r = regs r) ∧
      (∀ r : Fin R, cfgEnd.regs r < M) ∧
      ∀ s ≤ Δ,
        (Nat.iterate P.stepConfig s cfg0).out = out ∧
        ∀ r : Fin R, (Nat.iterate P.stepConfig s cfg0).regs r < M := by
  intro P M nextPC
  have hP_regs : P.numRegs = R := rfl
  have hP_states : P.numStates = code.length := rfl
  have h0_M : 0 < M := Nat.pow_pos (by omega : 0 < n + 2)
  let src0 := lpSubSrc0 R (by omega) Q
  let setup := mkSetupAux R scratchBase Q.numRegs hR_q src0 Q.numRegs le_rfl
  let regMap : Fin Q.numRegs → Fin R := fun rq => ⟨scratchBase + rq.1, by have := rq.isLt; omega⟩
  have hinj : Function.Injective regMap := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp [regMap] at this; omega)
  have hdisj : ∀ rq src, src0 rq = some src → src.1 < scratchBase ∨ scratchBase + Q.numRegs ≤ src.1 := by
    intro rq src hs; dsimp [src0, lpSubSrc0] at hs
    split_ifs at hs with h0
    · injection hs with h'; subst h'; exact Or.inl (by dsimp; omega)
  have hsetup_len : setup.length = Q.numRegs := mkSetupAux_length _ _ _ _ _ _ _
  let pc_q := basePC + setup.length
  let pc_save := pc_q + Q.numStates
  have hpc_save_lt : pc_save < code.length := by dsimp [pc_save, pc_q]; rw [hsetup_len]; omega
  have hpc_save_P : pc_save < P.numStates := by rw [hP_states]; exact hpc_save_lt
  have hslice_setup : ∀ j (hj : j < setup.length),
      ∃ hc : basePC + j < code.length, code[basePC + j]'hc = setup[j].toUInstr (basePC + j + 1) := fun j hj => by
    have hj' : j < Q.numRegs + Q.numStates + 1 := by rw [hsetup_len] at hj; omega
    have hsetup_eq : mkSetupAux R scratchBase Q.numRegs hR_q (lpSubSrc0 R (by omega) Q) Q.numRegs le_rfl = setup := rfl
    have hl : lpSub0Code R scratchBase hSb Q hQ hR_q rDst basePC =
        ([] ++ seqUInstrs basePC setup) ++
          (embedQInstrs Q (fun rq => ⟨scratchBase + rq.1, by have := rq.isLt; omega⟩)
            (basePC + Q.numRegs) (basePC + Q.numRegs + Q.numStates) ++
          [.copy rDst ⟨scratchBase + 1, by omega⟩ (basePC + Q.numRegs + Q.numStates + 1)]) := by
      dsimp only [lpSub0Code]; rw [hsetup_eq, hsetup_len]; simp [List.append_assoc]
    have hm := dgGetElem_mid (lpSub0Code R scratchBase hSb Q hQ hR_q rDst basePC) []
      (seqUInstrs basePC setup) _ hl (base := 0) (i := j) rfl
      (by simp [seqUInstrs_length, hj]) (by rw [lpSub0Code_length]; omega)
    have hm' : (lpSub0Code R scratchBase hSb Q hQ hR_q rDst basePC)[j]'(by rw [lpSub0Code_length]; exact hj') =
        (seqUInstrs basePC setup)[j]'(by simp [seqUInstrs_length, hj]) := by simpa using hm
    have hsu : (seqUInstrs basePC setup)[j]'(by simp [seqUInstrs_length, hj]) = setup[j].toUInstr (basePC + j + 1) :=
      List.getElem_ofFn (f := fun i : Fin setup.length => setup[i.1].toUInstr (basePC + i.1 + 1)) (h := by simp [hj])
    exact ⟨by omega, (hslice j hj').trans (hm'.trans hsu)⟩
  have hsetup := compileUProg_seqOps (R := R) (by omega) code hS basePC setup
    (by rw [hsetup_len]; omega) hslice_setup regs out
  obtain ⟨hsetup_end, hsetup_steps⟩ := hsetup
  have happly := applyList_mkSetupAux R scratchBase Q.numRegs hR_q src0 hdisj Q.numRegs le_rfl regs
  let cfg0 : ProgConfig P.numRegs P.numStates := ⟨⟨basePC, by dsimp [P, compileUProg]; omega⟩, regs, out⟩
  let cfg1 := Nat.iterate P.stepConfig setup.length cfg0
  have hcfg1_eq : cfg1 = ⟨⟨pc_q, by rw [hP_states]; dsimp [pc_q]; rw [hsetup_len]; omega⟩,
      @SeqOp.applyList R setup regs, out⟩ := by
    rw [show cfg1 = Nat.iterate P.stepConfig setup.length cfg0 from rfl, hsetup_end]
    exact progConfig_eq (Fin.ext rfl) (funext fun r => congrArg (@SeqOp.applyList R setup regs) (Fin.ext rfl)) rfl
  have hcfg1_bnd : ∀ r : Fin R, cfg1.regs r < M := fun r => by
    rw [hcfg1_eq]; exact happly.2.2 M h0_M hbnd_regs r
  have hsub_instr : ∀ s : Fin Q.numStates,
      (compileUProg R (by omega) code hS).instr ⟨pc_q + s.1, by dsimp [compileUProg, pc_q]; rw [hsetup_len]; omega⟩ =
        mapRegInstr regMap (fun q => ⟨pc_q + q.1, by dsimp [compileUProg, pc_q]; rw [hsetup_len]; omega⟩)
          ⟨pc_save, hpc_save_P⟩ (Q.instr s) :=
    compileUProg_embedQInstrs (R := R) (by omega) code hS Q regMap pc_q pc_save
      (by dsimp [pc_q]; rw [hsetup_len]; omega) hpc_save_P
      (fun s => by
        have hs' : setup.length + s.1 < Q.numRegs + Q.numStates + 1 := by rw [hsetup_len]; omega
        refine ⟨by dsimp [pc_q]; rw [hsetup_len]; omega, ?_⟩
        have hm := hslice (setup.length + s.1) hs'
        have hidx : basePC + (setup.length + s.1) = pc_q + s.1 := by dsimp [pc_q]; omega
        simp only [hidx] at hm
        rw [hm]
        dsimp only [lpSub0Code]
        have hl : seqUInstrs basePC setup ++ embedQInstrs Q (fun rq => ⟨scratchBase + rq.1, by have := rq.isLt; omega⟩)
            (basePC + setup.length) (basePC + setup.length + Q.numStates) ++
            [.copy rDst ⟨scratchBase + 1, by omega⟩ (basePC + setup.length + Q.numStates + 1)] =
            (seqUInstrs basePC setup ++ embedQInstrs Q regMap pc_q pc_save) ++
              [.copy rDst ⟨scratchBase + 1, by omega⟩ (pc_save + 1)] := rfl
        exact dgGetElem_mid _ (seqUInstrs basePC setup) (embedQInstrs Q regMap pc_q pc_save) _ hl
          (by simp) (by simp [s.isLt]) (by simp [seqUInstrs_length, hsetup_len]))
  have hregs1_Q : ∀ rq : Fin Q.numRegs, cfg1.regs (regMap rq) = (Q.runWithArgs n Fin.elim0 0).regs rq := by
    intro rq; rw [hcfg1_eq]; dsimp [regMap]; rw [happly.2.1 rq.1 rq.isLt]
    dsimp [src0, lpSubSrc0, LogspaceProg.runWithArgs]
    by_cases h0 : rq.1 = 0
    · rw [if_pos h0, if_pos h0]; exact hr0
    · rw [if_neg h0, if_neg h0]
  have hsub := lpEmbedSubroutine P Q regMap hinj
    (fun q => ⟨pc_q + q.1, by rw [hP_states]; dsimp [pc_q]; rw [hsetup_len]; omega⟩)
    ⟨pc_save, hpc_save_P⟩ hsub_instr n 0 Fin.elim0 Kout_q T hq_halt hq_bnd cfg1
    (by rw [hcfg1_eq]; rfl) hregs1_Q
  obtain ⟨Δq, _, hsub_pc, hsub_out, hsub_regs, hsub_pres, hsub_steps⟩ := hsub
  let cfg2 := Nat.iterate P.stepConfig Δq cfg1
  have hsave_instr : P.instr ⟨pc_save, hpc_save_P⟩ =
      .copy ⟨rDst.1, by rw [hP_regs]; exact rDst.2⟩ ⟨scratchBase + 1, by rw [hP_regs]; omega⟩
        ⟨nextPC, by rw [hP_states]; dsimp [nextPC]; omega⟩ := by
    have hs' : setup.length + Q.numStates < Q.numRegs + Q.numStates + 1 := by rw [hsetup_len]; omega
    have hm := hslice (setup.length + Q.numStates) hs'
    have hpc_eq : basePC + (setup.length + Q.numStates) = pc_save := by dsimp [pc_save, pc_q]; omega
    simp only [hpc_eq] at hm
    have hl : lpSub0Code R scratchBase hSb Q hQ hR_q rDst basePC =
        ((seqUInstrs basePC setup ++ embedQInstrs Q regMap pc_q pc_save) ++
          [.copy rDst ⟨scratchBase + 1, by omega⟩ (pc_save + 1)]) ++ [] := by
      dsimp only [lpSub0Code, pc_save, pc_q, regMap]; rw [hsetup_len]; simp only [List.append_nil]; rfl
    have hmid := dgGetElem_mid (lpSub0Code R scratchBase hSb Q hQ hR_q rDst basePC)
      (seqUInstrs basePC setup ++ embedQInstrs Q regMap pc_q pc_save)
      [.copy rDst ⟨scratchBase + 1, by omega⟩ (pc_save + 1)] [] hl
      (base := setup.length + Q.numStates) (i := 0)
      (by simp [hsetup_len])
      (by simp)
      (by rw [lpSub0Code_length]; omega)
    have hcopy : code[pc_save]'hpc_save_lt = .copy rDst ⟨scratchBase + 1, by omega⟩ (pc_save + 1) := by
      simpa using hm.trans hmid
    change (code[pc_save]'hpc_save_lt).toRegInstr code.length hS = _
    rw [hcopy]
    have hpc_succ : pc_save + 1 = nextPC := by dsimp [pc_save, pc_q, nextPC]; rw [hsetup_len]; omega
    exact toRegInstr_copy hS rfl rfl (by exact hpc_succ)
  have hcfg2_out : cfg2.out = out := by dsimp [cfg2]; rw [hsub_out, hcfg1_eq]
  have hstep_copy : P.stepConfig cfg2 =
      { pc := ⟨nextPC, by dsimp [P, compileUProg]; omega⟩,
        regs := fun r => if r = ⟨rDst.1, by rw [hP_regs]; exact rDst.2⟩ then
          cfg2.regs ⟨scratchBase + 1, by rw [hP_regs]; omega⟩ else cfg2.regs r,
        out := out } := by
    dsimp [LogspaceProg.stepConfig]; rw [hsub_pc, hsave_instr]; dsimp only; rw [hcfg2_out]
  let cfg3 := P.stepConfig cfg2
  have hcfg2_bnd : ∀ r : Fin R, cfg2.regs r < M := fun r => by
    have hs := (hsub_steps Δq le_rfl).2
    by_cases hr : scratchBase ≤ r.1 ∧ r.1 < scratchBase + Q.numRegs
    · have hrm : r = regMap ⟨r.1 - scratchBase, by omega⟩ := Fin.ext (by dsimp [regMap]; omega)
      rw [hrm]; exact lt_of_lt_of_le (hs.2 ⟨r.1 - scratchBase, by omega⟩) (lp_pow_mono_exp n hK_le)
    · have hno : ∀ rq, regMap rq ≠ r := fun rq h => by
        have := congrArg Fin.val h; dsimp [regMap] at this; omega
      rw [hs.1 r hno]; exact hcfg1_bnd r
  have hcfg2_pres : ∀ r : Fin R, r.1 < scratchBase → cfg2.regs r = regs r := fun r hr => by
    have hno : ∀ rq, regMap rq ≠ r := fun rq h => by
      have := congrArg Fin.val h; dsimp [regMap] at this; omega
    rw [hsub_pres r hno, hcfg1_eq]; exact happly.1 r (Or.inl hr)
  refine ⟨setup.length + Δq + 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.iterate_succ_apply', lpProg_step_add]; change (P.stepConfig cfg2).pc = _; rw [hstep_copy]
  · rw [Function.iterate_succ_apply', lpProg_step_add]; change (P.stepConfig cfg2).out = _; rw [hstep_copy]
  · let rDstP : Fin P.numRegs := ⟨rDst.1, by rw [hP_regs]; exact rDst.2⟩
    rw [Function.iterate_succ_apply', lpProg_step_add]; change (P.stepConfig cfg2).regs rDstP = _
    rw [hstep_copy]; dsimp; rw [if_pos rfl]
    have heq : cfg2.regs ⟨scratchBase + 1, by rw [hP_regs]; omega⟩ = cfg2.regs (regMap ⟨1, hQ⟩) :=
      congrArg cfg2.regs (Fin.ext (by dsimp [regMap]))
    rw [heq, hsub_regs ⟨1, hQ⟩]
  · intro r hr hne
    let rP : Fin P.numRegs := ⟨r.1, by rw [hP_regs]; exact r.2⟩
    have hneP : rP ≠ ⟨rDst.1, by rw [hP_regs]; exact rDst.2⟩ :=
      Fin.ne_of_val_ne (by simpa [rP] using Fin.val_ne_of_ne hne)
    rw [Function.iterate_succ_apply', lpProg_step_add]; change (P.stepConfig cfg2).regs rP = regs r
    rw [hstep_copy]; dsimp; rw [if_neg hneP]
    exact (congrArg cfg2.regs (Fin.ext rfl)).trans (hcfg2_pres r hr)
  · intro r
    let rP : Fin P.numRegs := ⟨r.1, by rw [hP_regs]; exact r.2⟩
    rw [Function.iterate_succ_apply', lpProg_step_add]; change (P.stepConfig cfg2).regs rP < M
    rw [hstep_copy]; dsimp; split_ifs
    · exact hcfg2_bnd ⟨scratchBase + 1, by omega⟩
    · exact (congrArg cfg2.regs (Fin.ext rfl)).symm ▸ hcfg2_bnd r
  · intro s hs
    by_cases hs1 : s ≤ setup.length
    · have hst := hsetup_steps s hs1
      refine ⟨hst.1, fun r => ?_⟩
      change (P.stepConfig^[s] cfg0).regs r < M
      rw [hst.2]
      dsimp [setup]; rw [mkSetupAux_take]
      · exact (applyList_mkSetupAux R scratchBase Q.numRegs hR_q src0 hdisj s
          (by rw [hsetup_len] at hs1; exact hs1) regs).2.2 M h0_M hbnd_regs r
      · rw [hsetup_len] at hs1; exact hs1
    · by_cases hs2 : s ≤ setup.length + Δq
      · have hse : s = setup.length + (s - setup.length) := by omega
        rw [hse, lpProg_step_add]
        have hst := hsub_steps (s - setup.length) (by omega)
        refine ⟨hst.1.trans (by rw [hcfg1_eq]), fun r => ?_⟩
        by_cases hr : scratchBase ≤ r.1 ∧ r.1 < scratchBase + Q.numRegs
        · have hrm : r = regMap ⟨r.1 - scratchBase, by omega⟩ := Fin.ext (by dsimp [regMap]; omega)
          rw [hrm]; exact lt_of_lt_of_le (hst.2.2 ⟨r.1 - scratchBase, by omega⟩) (lp_pow_mono_exp n hK_le)
        · have hno : ∀ rq, regMap rq ≠ r := fun rq h => by
            have := congrArg Fin.val h; dsimp [regMap] at this; omega
          rw [hst.2.1 r hno]; exact hcfg1_bnd r
      · have hseq : s = setup.length + Δq + 1 := by omega
        rw [hseq, Function.iterate_succ_apply', lpProg_step_add]
        refine ⟨by change cfg3.out = out; dsimp [cfg3]; rw [hstep_copy], fun r => ?_⟩
        let rP : Fin P.numRegs := ⟨r.1, by rw [hP_regs]; exact r.2⟩
        change cfg3.regs rP < M
        dsimp [cfg3]; rw [hstep_copy]; dsimp; split_ifs
        · exact hcfg2_bnd ⟨scratchBase + 1, by omega⟩
        · exact (congrArg cfg2.regs (Fin.ext rfl)).symm ▸ hcfg2_bnd r

private lemma lpRunSub1 {R scratchBase : ℕ} (hSb : 1 < scratchBase)
    (Q : LogspaceProg) (hQ : 2 < Q.numRegs) (hR_q : scratchBase + Q.numRegs ≤ R)
    (code : List (UInstr R)) (hS : 0 < code.length)
    (rIn rDst : Fin R) (hrIn : rIn.1 < scratchBase) (_hrDst : rDst.1 < scratchBase)
    (basePC : ℕ) (hEnd : basePC + (Q.numRegs + Q.numStates + 1) < code.length)
    (hslice : ∀ j (hj : j < Q.numRegs + Q.numStates + 1),
      code[basePC + j]'(by omega) =
        (lpSub1Code R scratchBase hSb Q hQ hR_q rIn rDst basePC)[j]'(by rw [lpSub1Code_length]; exact hj))
    (n arg Kout_q Ktot T : ℕ) (hK_le : Kout_q ≤ Ktot)
    (hq_halt : Q.instr (Q.runWithArgs n ![arg] T).pc = .halt)
    (hq_bnd : ∀ t ≤ T, ∀ r : Fin Q.numRegs, (Q.runWithArgs n ![arg] t).regs r < (n + 2) ^ Kout_q)
    (regs : Fin R → ℕ) (hr0 : regs ⟨0, by omega⟩ = n) (hrInVal : regs rIn = arg)
    (hbnd_regs : ∀ r : Fin R, regs r < (n + 2) ^ Ktot) (out : List Bool) :
    let P := compileUProg R (by omega) code hS
    let M := (n + 2) ^ Ktot
    let nextPC := basePC + (Q.numRegs + Q.numStates + 1)
    ∃ Δ : ℕ,
      let cfg0 : ProgConfig P.numRegs P.numStates := ⟨⟨basePC, by dsimp [P, compileUProg]; omega⟩, regs, out⟩
      let cfgEnd := Nat.iterate P.stepConfig Δ cfg0
      cfgEnd.pc = ⟨nextPC, by dsimp [P, compileUProg]; omega⟩ ∧
      cfgEnd.out = out ∧
      cfgEnd.regs rDst = (Q.runWithArgs n ![arg] T).regs ⟨2, hQ⟩ ∧
      (∀ r : Fin R, r.1 < scratchBase → r ≠ rDst → cfgEnd.regs r = regs r) ∧
      (∀ r : Fin R, cfgEnd.regs r < M) ∧
      ∀ s ≤ Δ,
        (Nat.iterate P.stepConfig s cfg0).out = out ∧
        ∀ r : Fin R, (Nat.iterate P.stepConfig s cfg0).regs r < M := by
  intro P M nextPC
  have hP_regs : P.numRegs = R := rfl
  have hP_states : P.numStates = code.length := rfl
  have h0_M : 0 < M := Nat.pow_pos (by omega : 0 < n + 2)
  let src1 := lpSubSrc1 R (by omega) Q rIn
  let setup := mkSetupAux R scratchBase Q.numRegs hR_q src1 Q.numRegs le_rfl
  let regMap : Fin Q.numRegs → Fin R := fun rq => ⟨scratchBase + rq.1, by have := rq.isLt; omega⟩
  have hinj : Function.Injective regMap := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp [regMap] at this; omega)
  have hdisj : ∀ rq src, src1 rq = some src → src.1 < scratchBase ∨ scratchBase + Q.numRegs ≤ src.1 := by
    intro rq src hs; dsimp [src1, lpSubSrc1] at hs
    split_ifs at hs with h0 h1
    · injection hs with h'; subst h'; exact Or.inl (by dsimp; omega)
    · injection hs with h'; subst h'; exact Or.inl hrIn
  have hsetup_len : setup.length = Q.numRegs := mkSetupAux_length _ _ _ _ _ _ _
  let pc_q := basePC + setup.length
  let pc_save := pc_q + Q.numStates
  have hpc_save_lt : pc_save < code.length := by dsimp [pc_save, pc_q]; rw [hsetup_len]; omega
  have hpc_save_P : pc_save < P.numStates := by rw [hP_states]; exact hpc_save_lt
  have hslice_setup : ∀ j (hj : j < setup.length),
      ∃ hc : basePC + j < code.length, code[basePC + j]'hc = setup[j].toUInstr (basePC + j + 1) := fun j hj => by
    have hj' : j < Q.numRegs + Q.numStates + 1 := by rw [hsetup_len] at hj; omega
    have hsetup_eq : mkSetupAux R scratchBase Q.numRegs hR_q (lpSubSrc1 R (by omega) Q rIn) Q.numRegs le_rfl = setup := rfl
    have hl : lpSub1Code R scratchBase hSb Q hQ hR_q rIn rDst basePC =
        ([] ++ seqUInstrs basePC setup) ++
          (embedQInstrs Q (fun rq => ⟨scratchBase + rq.1, by have := rq.isLt; omega⟩)
            (basePC + Q.numRegs) (basePC + Q.numRegs + Q.numStates) ++
          [.copy rDst ⟨scratchBase + 2, by omega⟩ (basePC + Q.numRegs + Q.numStates + 1)]) := by
      dsimp only [lpSub1Code]; rw [hsetup_eq, hsetup_len]; simp [List.append_assoc]
    have hm := dgGetElem_mid (lpSub1Code R scratchBase hSb Q hQ hR_q rIn rDst basePC) []
      (seqUInstrs basePC setup) _ hl (base := 0) (i := j) rfl
      (by simp [seqUInstrs_length, hj]) (by rw [lpSub1Code_length]; omega)
    have hm' : (lpSub1Code R scratchBase hSb Q hQ hR_q rIn rDst basePC)[j]'(by rw [lpSub1Code_length]; exact hj') =
        (seqUInstrs basePC setup)[j]'(by simp [seqUInstrs_length, hj]) := by simpa using hm
    have hsu : (seqUInstrs basePC setup)[j]'(by simp [seqUInstrs_length, hj]) = setup[j].toUInstr (basePC + j + 1) :=
      List.getElem_ofFn (f := fun i : Fin setup.length => setup[i.1].toUInstr (basePC + i.1 + 1)) (h := by simp [hj])
    exact ⟨by omega, (hslice j hj').trans (hm'.trans hsu)⟩
  have hsetup := compileUProg_seqOps (R := R) (by omega) code hS basePC setup
    (by rw [hsetup_len]; omega) hslice_setup regs out
  obtain ⟨hsetup_end, hsetup_steps⟩ := hsetup
  have happly := applyList_mkSetupAux R scratchBase Q.numRegs hR_q src1 hdisj Q.numRegs le_rfl regs
  let cfg0 : ProgConfig P.numRegs P.numStates := ⟨⟨basePC, by dsimp [P, compileUProg]; omega⟩, regs, out⟩
  let cfg1 := Nat.iterate P.stepConfig setup.length cfg0
  have hcfg1_eq : cfg1 = ⟨⟨pc_q, by rw [hP_states]; dsimp [pc_q]; rw [hsetup_len]; omega⟩,
      @SeqOp.applyList R setup regs, out⟩ := by
    rw [show cfg1 = Nat.iterate P.stepConfig setup.length cfg0 from rfl, hsetup_end]
    exact progConfig_eq (Fin.ext rfl) (funext fun r => congrArg (@SeqOp.applyList R setup regs) (Fin.ext rfl)) rfl
  have hcfg1_bnd : ∀ r : Fin R, cfg1.regs r < M := fun r => by
    rw [hcfg1_eq]; exact happly.2.2 M h0_M hbnd_regs r
  have hsub_instr : ∀ s : Fin Q.numStates,
      (compileUProg R (by omega) code hS).instr ⟨pc_q + s.1, by dsimp [compileUProg, pc_q]; rw [hsetup_len]; omega⟩ =
        mapRegInstr regMap (fun q => ⟨pc_q + q.1, by dsimp [compileUProg, pc_q]; rw [hsetup_len]; omega⟩)
          ⟨pc_save, hpc_save_P⟩ (Q.instr s) :=
    compileUProg_embedQInstrs (R := R) (by omega) code hS Q regMap pc_q pc_save
      (by dsimp [pc_q]; rw [hsetup_len]; omega) hpc_save_P
      (fun s => by
        have hs' : setup.length + s.1 < Q.numRegs + Q.numStates + 1 := by rw [hsetup_len]; omega
        refine ⟨by dsimp [pc_q]; rw [hsetup_len]; omega, ?_⟩
        have hm := hslice (setup.length + s.1) hs'
        have hidx : basePC + (setup.length + s.1) = pc_q + s.1 := by dsimp [pc_q]; omega
        simp only [hidx] at hm
        rw [hm]
        dsimp only [lpSub1Code]
        have hl : seqUInstrs basePC setup ++ embedQInstrs Q (fun rq => ⟨scratchBase + rq.1, by have := rq.isLt; omega⟩)
            (basePC + setup.length) (basePC + setup.length + Q.numStates) ++
            [.copy rDst ⟨scratchBase + 2, by omega⟩ (basePC + setup.length + Q.numStates + 1)] =
            (seqUInstrs basePC setup ++ embedQInstrs Q regMap pc_q pc_save) ++
              [.copy rDst ⟨scratchBase + 2, by omega⟩ (pc_save + 1)] := rfl
        exact dgGetElem_mid _ (seqUInstrs basePC setup) (embedQInstrs Q regMap pc_q pc_save) _ hl
          (by simp) (by simp [s.isLt]) (by simp [seqUInstrs_length, hsetup_len]))
  have hregs1_Q : ∀ rq : Fin Q.numRegs, cfg1.regs (regMap rq) = (Q.runWithArgs n ![arg] 0).regs rq := by
    intro rq; rw [hcfg1_eq]; dsimp [regMap]; rw [happly.2.1 rq.1 rq.isLt]
    dsimp [src1, lpSubSrc1, LogspaceProg.runWithArgs]
    by_cases h0 : rq.1 = 0
    · rw [if_pos h0, if_pos h0]; exact hr0
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : rq.1 = 1
      · rw [if_pos h1]; dsimp
        have hlt : rq.1 - 1 < 1 := by omega
        simp [hlt, hrInVal]
      · rw [if_neg h1]; dsimp
        have hf : ¬ rq.1 - 1 < 1 := by omega
        simp [hf]
  have hsub := lpEmbedSubroutine P Q regMap hinj
    (fun q => ⟨pc_q + q.1, by rw [hP_states]; dsimp [pc_q]; rw [hsetup_len]; omega⟩)
    ⟨pc_save, hpc_save_P⟩ hsub_instr n 1 ![arg] Kout_q T hq_halt hq_bnd cfg1
    (by rw [hcfg1_eq]; rfl) hregs1_Q
  obtain ⟨Δq, _, hsub_pc, hsub_out, hsub_regs, hsub_pres, hsub_steps⟩ := hsub
  let cfg2 := Nat.iterate P.stepConfig Δq cfg1
  have hsave_instr : P.instr ⟨pc_save, hpc_save_P⟩ =
      .copy ⟨rDst.1, by rw [hP_regs]; exact rDst.2⟩ ⟨scratchBase + 2, by rw [hP_regs]; omega⟩
        ⟨nextPC, by rw [hP_states]; dsimp [nextPC]; omega⟩ := by
    have hs' : setup.length + Q.numStates < Q.numRegs + Q.numStates + 1 := by rw [hsetup_len]; omega
    have hm := hslice (setup.length + Q.numStates) hs'
    have hpc_eq : basePC + (setup.length + Q.numStates) = pc_save := by dsimp [pc_save, pc_q]; omega
    simp only [hpc_eq] at hm
    have hl : lpSub1Code R scratchBase hSb Q hQ hR_q rIn rDst basePC =
        ((seqUInstrs basePC setup ++ embedQInstrs Q regMap pc_q pc_save) ++
          [.copy rDst ⟨scratchBase + 2, by omega⟩ (pc_save + 1)]) ++ [] := by
      dsimp only [lpSub1Code, pc_save, pc_q, regMap]; rw [hsetup_len]; simp only [List.append_nil]; rfl
    have hmid := dgGetElem_mid (lpSub1Code R scratchBase hSb Q hQ hR_q rIn rDst basePC)
      (seqUInstrs basePC setup ++ embedQInstrs Q regMap pc_q pc_save)
      [.copy rDst ⟨scratchBase + 2, by omega⟩ (pc_save + 1)] [] hl
      (base := setup.length + Q.numStates) (i := 0)
      (by simp [hsetup_len])
      (by simp)
      (by rw [lpSub1Code_length]; omega)
    have hcopy : code[pc_save]'hpc_save_lt = .copy rDst ⟨scratchBase + 2, by omega⟩ (pc_save + 1) := by
      simpa using hm.trans hmid
    change (code[pc_save]'hpc_save_lt).toRegInstr code.length hS = _
    rw [hcopy]
    have hpc_succ : pc_save + 1 = nextPC := by dsimp [pc_save, pc_q, nextPC]; rw [hsetup_len]; omega
    exact toRegInstr_copy hS rfl rfl (by exact hpc_succ)
  have hcfg2_out : cfg2.out = out := by dsimp [cfg2]; rw [hsub_out, hcfg1_eq]
  have hstep_copy : P.stepConfig cfg2 =
      { pc := ⟨nextPC, by dsimp [P, compileUProg]; omega⟩,
        regs := fun r => if r = ⟨rDst.1, by rw [hP_regs]; exact rDst.2⟩ then
          cfg2.regs ⟨scratchBase + 2, by rw [hP_regs]; omega⟩ else cfg2.regs r,
        out := out } := by
    dsimp [LogspaceProg.stepConfig]; rw [hsub_pc, hsave_instr]; dsimp only; rw [hcfg2_out]
  let cfg3 := P.stepConfig cfg2
  have hcfg2_bnd : ∀ r : Fin R, cfg2.regs r < M := fun r => by
    have hs := (hsub_steps Δq le_rfl).2
    by_cases hr : scratchBase ≤ r.1 ∧ r.1 < scratchBase + Q.numRegs
    · have hrm : r = regMap ⟨r.1 - scratchBase, by omega⟩ := Fin.ext (by dsimp [regMap]; omega)
      rw [hrm]; exact lt_of_lt_of_le (hs.2 ⟨r.1 - scratchBase, by omega⟩) (lp_pow_mono_exp n hK_le)
    · have hno : ∀ rq, regMap rq ≠ r := fun rq h => by
        have := congrArg Fin.val h; dsimp [regMap] at this; omega
      rw [hs.1 r hno]; exact hcfg1_bnd r
  have hcfg2_pres : ∀ r : Fin R, r.1 < scratchBase → cfg2.regs r = regs r := fun r hr => by
    have hno : ∀ rq, regMap rq ≠ r := fun rq h => by
      have := congrArg Fin.val h; dsimp [regMap] at this; omega
    rw [hsub_pres r hno, hcfg1_eq]; exact happly.1 r (Or.inl hr)
  refine ⟨setup.length + Δq + 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.iterate_succ_apply', lpProg_step_add]; change (P.stepConfig cfg2).pc = _; rw [hstep_copy]
  · rw [Function.iterate_succ_apply', lpProg_step_add]; change (P.stepConfig cfg2).out = _; rw [hstep_copy]
  · let rDstP : Fin P.numRegs := ⟨rDst.1, by rw [hP_regs]; exact rDst.2⟩
    rw [Function.iterate_succ_apply', lpProg_step_add]; change (P.stepConfig cfg2).regs rDstP = _
    rw [hstep_copy]; dsimp; rw [if_pos rfl]
    have heq : cfg2.regs ⟨scratchBase + 2, by rw [hP_regs]; omega⟩ = cfg2.regs (regMap ⟨2, hQ⟩) :=
      congrArg cfg2.regs (Fin.ext (by dsimp [regMap]))
    rw [heq, hsub_regs ⟨2, hQ⟩]
  · intro r hr hne
    let rP : Fin P.numRegs := ⟨r.1, by rw [hP_regs]; exact r.2⟩
    have hneP : rP ≠ ⟨rDst.1, by rw [hP_regs]; exact rDst.2⟩ :=
      Fin.ne_of_val_ne (by simpa [rP] using Fin.val_ne_of_ne hne)
    rw [Function.iterate_succ_apply', lpProg_step_add]; change (P.stepConfig cfg2).regs rP = regs r
    rw [hstep_copy]; dsimp; rw [if_neg hneP]
    exact (congrArg cfg2.regs (Fin.ext rfl)).trans (hcfg2_pres r hr)
  · intro r
    let rP : Fin P.numRegs := ⟨r.1, by rw [hP_regs]; exact r.2⟩
    rw [Function.iterate_succ_apply', lpProg_step_add]; change (P.stepConfig cfg2).regs rP < M
    rw [hstep_copy]; dsimp; split_ifs
    · exact hcfg2_bnd ⟨scratchBase + 2, by omega⟩
    · exact (congrArg cfg2.regs (Fin.ext rfl)).symm ▸ hcfg2_bnd r
  · intro s hs
    by_cases hs1 : s ≤ setup.length
    · have hst := hsetup_steps s hs1
      refine ⟨hst.1, fun r => ?_⟩
      change (P.stepConfig^[s] cfg0).regs r < M
      rw [hst.2]
      dsimp [setup]; rw [mkSetupAux_take]
      · exact (applyList_mkSetupAux R scratchBase Q.numRegs hR_q src1 hdisj s
          (by rw [hsetup_len] at hs1; exact hs1) regs).2.2 M h0_M hbnd_regs r
      · rw [hsetup_len] at hs1; exact hs1
    · by_cases hs2 : s ≤ setup.length + Δq
      · have hse : s = setup.length + (s - setup.length) := by omega
        rw [hse, lpProg_step_add]
        have hst := hsub_steps (s - setup.length) (by omega)
        refine ⟨hst.1.trans (by rw [hcfg1_eq]), fun r => ?_⟩
        by_cases hr : scratchBase ≤ r.1 ∧ r.1 < scratchBase + Q.numRegs
        · have hrm : r = regMap ⟨r.1 - scratchBase, by omega⟩ := Fin.ext (by dsimp [regMap]; omega)
          rw [hrm]; exact lt_of_lt_of_le (hst.2.2 ⟨r.1 - scratchBase, by omega⟩) (lp_pow_mono_exp n hK_le)
        · have hno : ∀ rq, regMap rq ≠ r := fun rq h => by
            have := congrArg Fin.val h; dsimp [regMap] at this; omega
          rw [hst.2.1 r hno]; exact hcfg1_bnd r
      · have hseq : s = setup.length + Δq + 1 := by omega
        rw [hseq, Function.iterate_succ_apply', lpProg_step_add]
        refine ⟨by change cfg3.out = out; dsimp [cfg3]; rw [hstep_copy], fun r => ?_⟩
        let rP : Fin P.numRegs := ⟨r.1, by rw [hP_regs]; exact r.2⟩
        change cfg3.regs rP < M
        dsimp [cfg3]; rw [hstep_copy]; dsimp; split_ifs
        · exact hcfg2_bnd ⟨scratchBase + 2, by omega⟩
        · exact (congrArg cfg2.regs (Fin.ext rfl)).symm ▸ hcfg2_bnd r

private def lpGateDispCode {R : ℕ} (hR : 12 ≤ R) (basePC retPC : ℕ) : List (UInstr R) :=
  let rCmp : Fin R := ⟨5, by omega⟩
  let rOne : Fin R := ⟨6, by omega⟩
  let rVal : Fin R := ⟨7, by omega⟩
  let rTag : Fin R := ⟨8, by omega⟩
  let rArg1 : Fin R := ⟨9, by omega⟩
  let rArg2 : Fin R := ⟨10, by omega⟩
  [ .copy rCmp rTag (basePC + 1),
    .zeroBranch rCmp (basePC + 8) (basePC + 2),
    .sub rCmp rOne (basePC + 3),
    .zeroBranch rCmp (basePC + 13) (basePC + 4),
    .sub rCmp rOne (basePC + 5),
    .zeroBranch rCmp (basePC + 15) (basePC + 6),
    .sub rCmp rOne (basePC + 7),
    .zeroBranch rCmp (basePC + 18) (basePC + 21),
    .emit false (basePC + 9),
    .emit false (basePC + 10),
    .zeroBranch rArg1 (basePC + 11) (basePC + 12),
    .emit false retPC,
    .emit true retPC,
    .emit false (basePC + 14),
    .emit true (basePC + 23),
    .emit true (basePC + 16),
    .emit false (basePC + 17),
    .emit false (basePC + 23),
    .emit true (basePC + 19),
    .emit false (basePC + 20),
    .emit true (basePC + 31),
    .emit true (basePC + 22),
    .emit true (basePC + 31),
    .copy rVal rArg1 (basePC + 24) ] ++
  lpEmitNatPFCode rVal (basePC + 24) retPC ++
  [ .copy rVal rArg1 (basePC + 32) ] ++
  lpEmitNatPFCode rVal (basePC + 32) (basePC + 39) ++
  [ .copy rVal rArg2 (basePC + 40) ] ++
  lpEmitNatPFCode rVal (basePC + 40) retPC

private lemma lpGateDispCode_length {R : ℕ} (hR : 12 ≤ R) (basePC retPC : ℕ) :
    (lpGateDispCode hR basePC retPC).length = 47 := by
  simp [lpGateDispCode]

private lemma lpGateDisp {R : ℕ} (hR : 12 ≤ R) (code : List (UInstr R)) (hS : 0 < code.length)
    (basePC retPC : ℕ) (hbase : basePC + 47 ≤ code.length) (hret : retPC < code.length)
    (hslice : ∀ j (hj : j < 47),
      code[basePC + j]'(by omega) = (lpGateDispCode hR basePC retPC)[j]'(by rw [lpGateDispCode_length]; exact hj))
    {ni ng : ℕ} (op : GateOp ni ng)
    (regs : Fin R → ℕ) (M : ℕ) (h4_M : 4 < M)
    (hrOne : regs ⟨6, by omega⟩ = 1)
    (hrTag : regs ⟨8, by omega⟩ = op.tag)
    (hrArg1 : regs ⟨9, by omega⟩ = op.arg1)
    (hrArg2 : regs ⟨10, by omega⟩ = op.arg2)
    (hbnd : ∀ r : Fin R, regs r < M) (out : List Bool) :
    let P := compileUProg R (by omega) code hS
    ∃ Δ : ℕ,
      let cfg0 : ProgConfig P.numRegs P.numStates := ⟨⟨basePC, by dsimp [P, compileUProg]; omega⟩, regs, out⟩
      let cfgEnd := Nat.iterate P.stepConfig Δ cfg0
      cfgEnd.pc = ⟨retPC, by dsimp [P, compileUProg]; omega⟩ ∧
      cfgEnd.out = out ++ encodeGateOp op ∧
      (∀ r : Fin R, r ≠ ⟨5, by omega⟩ → r ≠ ⟨7, by omega⟩ → cfgEnd.regs r = regs r) ∧
      ∀ s ≤ Δ, ∀ r : Fin R, (Nat.iterate P.stepConfig s cfg0).regs r < M := by
  intro P
  have hP_regs : P.numRegs = R := rfl
  have hP_states : P.numStates = code.length := rfl
  let rCmp : Fin R := ⟨5, by omega⟩
  let rOne : Fin R := ⟨6, by omega⟩
  let rVal : Fin R := ⟨7, by omega⟩
  let rTag : Fin R := ⟨8, by omega⟩
  let rArg1 : Fin R := ⟨9, by omega⟩
  let rArg2 : Fin R := ⟨10, by omega⟩
  let rCmpP : Fin P.numRegs := ⟨5, by rw [hP_regs]; omega⟩
  let rOneP : Fin P.numRegs := ⟨6, by rw [hP_regs]; omega⟩
  let rValP : Fin P.numRegs := ⟨7, by rw [hP_regs]; omega⟩
  let rTagP : Fin P.numRegs := ⟨8, by rw [hP_regs]; omega⟩
  let rArg1P : Fin P.numRegs := ⟨9, by rw [hP_regs]; omega⟩
  let rArg2P : Fin P.numRegs := ⟨10, by rw [hP_regs]; omega⟩
  have hinstr : ∀ j (hj : j < 47), P.instr ⟨basePC + j, by rw [hP_states]; omega⟩ =
      ((lpGateDispCode hR basePC retPC)[j]'(by rw [lpGateDispCode_length]; exact hj)).toRegInstr code.length hS := by
    intro j hj
    have hm := hslice j hj
    change (code[basePC + j]'(by omega)).toRegInstr code.length hS = _
    rw [hm]
  have hRunSingle : ∀ (regsS : Fin P.numRegs → ℕ) (outS : List Bool),
      regsS rArg1P = op.arg1 → (∀ r : Fin P.numRegs, regsS r < M) →
      ∃ Δ : ℕ,
        let c0 : ProgConfig P.numRegs P.numStates := ⟨⟨basePC + 23, by rw [hP_states]; omega⟩, regsS, outS⟩
        (P.stepConfig^[Δ] c0).pc = ⟨retPC, by rw [hP_states]; omega⟩ ∧
        (P.stepConfig^[Δ] c0).out = outS ++ encodeNatPF op.arg1 ∧
        (∀ r : Fin P.numRegs, r ≠ rValP → (P.stepConfig^[Δ] c0).regs r = regsS r) ∧
        ∀ s ≤ Δ, ∀ r : Fin P.numRegs, (P.stepConfig^[s] c0).regs r < M := by
    intro regsS outS hsA1 hsbnd
    let c0 : ProgConfig P.numRegs P.numStates := ⟨⟨basePC + 23, by rw [hP_states]; omega⟩, regsS, outS⟩
    let regs1 : Fin P.numRegs → ℕ := fun r => if r = rValP then op.arg1 else regsS r
    have hi23 : P.instr ⟨basePC + 23, by rw [hP_states]; omega⟩ =
        .copy rValP rArg1P ⟨basePC + 24, by rw [hP_states]; omega⟩ := by
      rw [hinstr 23 (by decide)]; exact toRegInstr_copy hS rfl rfl rfl
    have hstep1 : P.stepConfig c0 = ⟨⟨basePC + 24, by rw [hP_states]; omega⟩, regs1, outS⟩ := by
      dsimp [LogspaceProg.stepConfig, c0]; rw [hi23]; dsimp only
      exact progConfig_eq rfl (funext fun r => by
        by_cases hr : r = rValP
        · subst hr; dsimp [regs1]; exact hsA1
        · dsimp [regs1]; rw [if_neg hr, if_neg hr]) rfl
    have hemit := lpEmitNatPF (R := R) (by omega) code hS (basePC + 24) retPC rVal
      (by omega) hret
      (fun j hj => by
        have hk : basePC + 24 + j = basePC + (24 + j) := by omega
        have hj47 : 24 + j < 47 := by omega
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · have hs := hslice _ hj47
          simp only [hk] at *; rw [hs]; rfl)
      op.arg1 regs1 (by dsimp [regs1]; change (if rValP = rValP then _ else _) = _; rw [if_pos rfl]) outS
    obtain ⟨Δe, he_pc, he_out, he_pres, he_steps⟩ := hemit
    have he_pc' : (P.stepConfig^[Δe] ⟨⟨basePC + 24, by rw [hP_states]; omega⟩, regs1, outS⟩).pc =
        ⟨retPC, by rw [hP_states]; omega⟩ := he_pc
    have he_out' : (P.stepConfig^[Δe] ⟨⟨basePC + 24, by rw [hP_states]; omega⟩, regs1, outS⟩).out =
        outS ++ encodeNatPF op.arg1 := he_out
    have he_pres' : ∀ r : Fin P.numRegs, r ≠ rValP →
        (P.stepConfig^[Δe] ⟨⟨basePC + 24, by rw [hP_states]; omega⟩, regs1, outS⟩).regs r = regs1 r := fun r hr =>
      he_pres ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
        (Fin.ne_of_val_ne (by simpa [rValP, rVal] using Fin.val_ne_of_ne hr))
    have he_steps' : ∀ t ≤ Δe,
        (∀ r : Fin P.numRegs, r ≠ rValP →
          (P.stepConfig^[t] ⟨⟨basePC + 24, by rw [hP_states]; omega⟩, regs1, outS⟩).regs r = regs1 r) ∧
        (P.stepConfig^[t] ⟨⟨basePC + 24, by rw [hP_states]; omega⟩, regs1, outS⟩).regs rValP ≤ op.arg1 := fun t ht =>
      ⟨fun r hr => (he_steps t ht).1 ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
         (Fin.ne_of_val_ne (by simpa [rValP, rVal] using Fin.val_ne_of_ne hr)),
       (he_steps t ht).2⟩
    have hb1 : ∀ r : Fin P.numRegs, regs1 r < M := fun r => by
      dsimp [regs1]; split_ifs
      · rw [← hsA1]; exact hsbnd _
      · exact hsbnd r
    refine ⟨1 + Δe, ?_, ?_, ?_, ?_⟩
    · rw [lpProg_step_add, Function.iterate_one, hstep1]; exact he_pc'
    · rw [lpProg_step_add, Function.iterate_one, hstep1]; exact he_out'
    · intro r hr
      rw [lpProg_step_add, Function.iterate_one, hstep1, he_pres' r hr]
      dsimp [regs1]; rw [if_neg hr]
    · intro s hs r
      cases s with
      | zero => exact hsbnd r
      | succ s' =>
        rw [Function.iterate_succ_apply, hstep1]
        have hst := he_steps' s' (by omega)
        by_cases hr : r = rValP
        · subst hr; exact lt_of_le_of_lt hst.2 (hb1 rValP)
        · rw [hst.1 r hr]; exact hb1 r
  have hRunPair : ∀ (regsS : Fin P.numRegs → ℕ) (outS : List Bool),
      regsS rArg1P = op.arg1 → regsS rArg2P = op.arg2 → (∀ r : Fin P.numRegs, regsS r < M) →
      ∃ Δ : ℕ,
        let c0 : ProgConfig P.numRegs P.numStates := ⟨⟨basePC + 31, by rw [hP_states]; omega⟩, regsS, outS⟩
        (P.stepConfig^[Δ] c0).pc = ⟨retPC, by rw [hP_states]; omega⟩ ∧
        (P.stepConfig^[Δ] c0).out = outS ++ encodeNatPF op.arg1 ++ encodeNatPF op.arg2 ∧
        (∀ r : Fin P.numRegs, r ≠ rValP → (P.stepConfig^[Δ] c0).regs r = regsS r) ∧
        ∀ s ≤ Δ, ∀ r : Fin P.numRegs, (P.stepConfig^[s] c0).regs r < M := by
    intro regsS outS hsA1 hsA2 hsbnd
    let c0 : ProgConfig P.numRegs P.numStates := ⟨⟨basePC + 31, by rw [hP_states]; omega⟩, regsS, outS⟩
    let regs1 : Fin P.numRegs → ℕ := fun r => if r = rValP then op.arg1 else regsS r
    have hi31 : P.instr ⟨basePC + 31, by rw [hP_states]; omega⟩ =
        .copy rValP rArg1P ⟨basePC + 32, by rw [hP_states]; omega⟩ := by
      rw [hinstr 31 (by decide)]; exact toRegInstr_copy hS rfl rfl rfl
    have hstep1 : P.stepConfig c0 = ⟨⟨basePC + 32, by rw [hP_states]; omega⟩, regs1, outS⟩ := by
      dsimp [LogspaceProg.stepConfig, c0]; rw [hi31]; dsimp only
      exact progConfig_eq rfl (funext fun r => by
        by_cases hr : r = rValP
        · subst hr; dsimp [regs1]; exact hsA1
        · dsimp [regs1]; rw [if_neg hr, if_neg hr]) rfl
    have hb1 : ∀ r : Fin P.numRegs, regs1 r < M := fun r => by
      dsimp [regs1]; split_ifs
      · rw [← hsA1]; exact hsbnd _
      · exact hsbnd r
    have hemit1 := lpEmitNatPF (R := R) (by omega) code hS (basePC + 32) (basePC + 39) rVal
      (by omega) (by omega)
      (fun j hj => by
        have hk : basePC + 32 + j = basePC + (32 + j) := by omega
        have hj47 : 32 + j < 47 := by omega
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · have hs := hslice _ hj47
          simp only [hk] at *; rw [hs]; rfl)
      op.arg1 regs1 (by dsimp [regs1]; change (if rValP = rValP then _ else _) = _; rw [if_pos rfl]) outS
    obtain ⟨Δe1, he1_pc, he1_out, he1_pres, he1_steps⟩ := hemit1
    have he1_pc' : (P.stepConfig^[Δe1] ⟨⟨basePC + 32, by rw [hP_states]; omega⟩, regs1, outS⟩).pc =
        ⟨basePC + 39, by rw [hP_states]; omega⟩ := he1_pc
    have he1_out' : (P.stepConfig^[Δe1] ⟨⟨basePC + 32, by rw [hP_states]; omega⟩, regs1, outS⟩).out =
        outS ++ encodeNatPF op.arg1 := he1_out
    have he1_pres' : ∀ r : Fin P.numRegs, r ≠ rValP →
        (P.stepConfig^[Δe1] ⟨⟨basePC + 32, by rw [hP_states]; omega⟩, regs1, outS⟩).regs r = regs1 r := fun r hr =>
      he1_pres ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
        (Fin.ne_of_val_ne (by simpa [rValP, rVal] using Fin.val_ne_of_ne hr))
    have he1_steps' : ∀ t ≤ Δe1,
        (∀ r : Fin P.numRegs, r ≠ rValP →
          (P.stepConfig^[t] ⟨⟨basePC + 32, by rw [hP_states]; omega⟩, regs1, outS⟩).regs r = regs1 r) ∧
        (P.stepConfig^[t] ⟨⟨basePC + 32, by rw [hP_states]; omega⟩, regs1, outS⟩).regs rValP ≤ op.arg1 := fun t ht =>
      ⟨fun r hr => (he1_steps t ht).1 ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
         (Fin.ne_of_val_ne (by simpa [rValP, rVal] using Fin.val_ne_of_ne hr)),
       (he1_steps t ht).2⟩
    let c2 := P.stepConfig^[1 + Δe1] c0
    have hc2_eq : c2 = ⟨⟨basePC + 39, by rw [hP_states]; omega⟩, c2.regs, outS ++ encodeNatPF op.arg1⟩ :=
      progConfig_eq (by dsimp [c2]; rw [lpProg_step_add, Function.iterate_one, hstep1]; exact he1_pc') rfl
        (by dsimp [c2]; rw [lpProg_step_add, Function.iterate_one, hstep1]; exact he1_out')
    have hne_2v : rArg2P ≠ rValP := Fin.ne_of_val_ne (by dsimp [rArg2P, rValP]; omega)
    have hc2_a2 : c2.regs rArg2P = op.arg2 := by
      have heqr : c2.regs rArg2P =
          (P.stepConfig^[Δe1] ⟨⟨basePC + 32, by rw [hP_states]; omega⟩, regs1, outS⟩).regs rArg2P := by
        dsimp [c2]; rw [lpProg_step_add, Function.iterate_one, hstep1]
      rw [heqr, he1_pres' rArg2P hne_2v]
      dsimp [regs1]; rw [if_neg hne_2v, hsA2]
    have hc2_bnd : ∀ r : Fin P.numRegs, c2.regs r < M := fun r => by
      dsimp [c2]; rw [lpProg_step_add, Function.iterate_one, hstep1]
      have hst := he1_steps' Δe1 le_rfl
      by_cases hr : r = rValP
      · subst hr; exact lt_of_le_of_lt hst.2 (hb1 rValP)
      · rw [hst.1 r hr]; exact hb1 r
    have hi39 : P.instr ⟨basePC + 39, by rw [hP_states]; omega⟩ =
        .copy rValP rArg2P ⟨basePC + 40, by rw [hP_states]; omega⟩ := by
      rw [hinstr 39 (by decide)]; exact toRegInstr_copy hS rfl rfl rfl
    let regs3 : Fin P.numRegs → ℕ := fun r => if r = rValP then op.arg2 else c2.regs r
    have hstep3 : P.stepConfig c2 =
        ⟨⟨basePC + 40, by rw [hP_states]; omega⟩, regs3, outS ++ encodeNatPF op.arg1⟩ := by
      conv_lhs => rw [hc2_eq]
      dsimp [LogspaceProg.stepConfig]; rw [hi39]; dsimp only
      exact progConfig_eq rfl (funext fun r => by
        by_cases hr : r = rValP
        · subst hr; dsimp [regs3]; exact hc2_a2
        · dsimp [regs3]; rw [if_neg hr, if_neg hr]) rfl
    have hb3 : ∀ r : Fin P.numRegs, regs3 r < M := fun r => by
      dsimp [regs3]; split_ifs
      · rw [← hc2_a2]; exact hc2_bnd _
      · exact hc2_bnd r
    have hemit2 := lpEmitNatPF (R := R) (by omega) code hS (basePC + 40) retPC rVal
      (by omega) hret
      (fun j hj => by
        have hk : basePC + 40 + j = basePC + (40 + j) := by omega
        have hj47 : 40 + j < 47 := by omega
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · have hs := hslice _ hj47
          simp only [hk] at *; rw [hs]; rfl)
      op.arg2 regs3 (by dsimp [regs3]; change (if rValP = rValP then _ else _) = _; rw [if_pos rfl])
      (outS ++ encodeNatPF op.arg1)
    obtain ⟨Δe2, he2_pc, he2_out, he2_pres, he2_steps⟩ := hemit2
    have he2_pc' : (P.stepConfig^[Δe2] ⟨⟨basePC + 40, by rw [hP_states]; omega⟩, regs3,
        outS ++ encodeNatPF op.arg1⟩).pc = ⟨retPC, by rw [hP_states]; omega⟩ := he2_pc
    have he2_out' : (P.stepConfig^[Δe2] ⟨⟨basePC + 40, by rw [hP_states]; omega⟩, regs3,
        outS ++ encodeNatPF op.arg1⟩).out = outS ++ encodeNatPF op.arg1 ++ encodeNatPF op.arg2 := he2_out
    have he2_pres' : ∀ r : Fin P.numRegs, r ≠ rValP →
        (P.stepConfig^[Δe2] ⟨⟨basePC + 40, by rw [hP_states]; omega⟩, regs3,
          outS ++ encodeNatPF op.arg1⟩).regs r = regs3 r := fun r hr =>
      he2_pres ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
        (Fin.ne_of_val_ne (by simpa [rValP, rVal] using Fin.val_ne_of_ne hr))
    have he2_steps' : ∀ t ≤ Δe2,
        (∀ r : Fin P.numRegs, r ≠ rValP →
          (P.stepConfig^[t] ⟨⟨basePC + 40, by rw [hP_states]; omega⟩, regs3,
            outS ++ encodeNatPF op.arg1⟩).regs r = regs3 r) ∧
        (P.stepConfig^[t] ⟨⟨basePC + 40, by rw [hP_states]; omega⟩, regs3,
            outS ++ encodeNatPF op.arg1⟩).regs rValP ≤ op.arg2 := fun t ht =>
      ⟨fun r hr => (he2_steps t ht).1 ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
         (Fin.ne_of_val_ne (by simpa [rValP, rVal] using Fin.val_ne_of_ne hr)),
       (he2_steps t ht).2⟩
    refine ⟨1 + Δe1 + 1 + Δe2, ?_, ?_, ?_, ?_⟩
    · rw [add_assoc (1 + Δe1) 1 Δe2, lpProg_step_add, lpProg_step_add, Function.iterate_one]
      change (P.stepConfig^[Δe2] (P.stepConfig c2)).pc = _; rw [hstep3]; exact he2_pc'
    · rw [add_assoc (1 + Δe1) 1 Δe2, lpProg_step_add, lpProg_step_add, Function.iterate_one]
      change (P.stepConfig^[Δe2] (P.stepConfig c2)).out = _; rw [hstep3]; exact he2_out'
    · intro r hr
      rw [add_assoc (1 + Δe1) 1 Δe2, lpProg_step_add, lpProg_step_add, Function.iterate_one]
      change (P.stepConfig^[Δe2] (P.stepConfig c2)).regs r = regsS r
      rw [hstep3, he2_pres' r hr]
      dsimp [regs3]; rw [if_neg hr]
      have heqc2 : c2.regs r =
          (P.stepConfig^[Δe1] ⟨⟨basePC + 32, by rw [hP_states]; omega⟩, regs1, outS⟩).regs r := by
        dsimp [c2]; rw [lpProg_step_add, Function.iterate_one, hstep1]
      rw [heqc2, he1_pres' r hr]
      dsimp [regs1]; rw [if_neg hr]
    · intro s hs r
      by_cases hs1 : s ≤ 1 + Δe1
      · cases s with
        | zero => exact hsbnd r
        | succ s' =>
          rw [Function.iterate_succ_apply, hstep1]
          have hst := he1_steps' s' (by omega)
          by_cases hr : r = rValP
          · subst hr; exact lt_of_le_of_lt hst.2 (hb1 rValP)
          · rw [hst.1 r hr]; exact hb1 r
      · have hse : s = (1 + Δe1) + 1 + (s - (1 + Δe1 + 1)) := by omega
        rw [hse, lpProg_step_add, lpProg_step_add, Function.iterate_one]
        change (P.stepConfig^[s - (1 + Δe1 + 1)] (P.stepConfig c2)).regs r < M; rw [hstep3]
        have hst := he2_steps' (s - (1 + Δe1 + 1)) (by omega)
        by_cases hr : r = rValP
        · subst hr; exact lt_of_le_of_lt hst.2 (hb3 rValP)
        · rw [hst.1 r hr]; exact hb3 r
  let regsP : Fin P.numRegs → ℕ := fun r => regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
  let cfg0P : ProgConfig P.numRegs P.numStates := ⟨⟨basePC, by rw [hP_states]; omega⟩, regsP, out⟩
  have hi0 : P.instr ⟨basePC + 0, by rw [hP_states]; omega⟩ =
      .copy rCmpP rTagP ⟨basePC + 1, by rw [hP_states]; omega⟩ := by
    rw [hinstr 0 (by decide)]; exact toRegInstr_copy hS rfl rfl rfl
  have hi1 : P.instr ⟨basePC + 1, by rw [hP_states]; omega⟩ =
      .zeroBranch rCmpP ⟨basePC + 8, by rw [hP_states]; omega⟩
        ⟨basePC + 2, by rw [hP_states]; omega⟩ := by
    rw [hinstr 1 (by decide)]; exact toRegInstr_zeroBranch hS rfl rfl rfl
  have hi2 : P.instr ⟨basePC + 2, by rw [hP_states]; omega⟩ =
      .sub rCmpP rOneP ⟨basePC + 3, by rw [hP_states]; omega⟩ := by
    rw [hinstr 2 (by decide)]; exact toRegInstr_sub hS rfl rfl rfl
  have hi3 : P.instr ⟨basePC + 3, by rw [hP_states]; omega⟩ =
      .zeroBranch rCmpP ⟨basePC + 13, by rw [hP_states]; omega⟩
        ⟨basePC + 4, by rw [hP_states]; omega⟩ := by
    rw [hinstr 3 (by decide)]; exact toRegInstr_zeroBranch hS rfl rfl rfl
  have hi4 : P.instr ⟨basePC + 4, by rw [hP_states]; omega⟩ =
      .sub rCmpP rOneP ⟨basePC + 5, by rw [hP_states]; omega⟩ := by
    rw [hinstr 4 (by decide)]; exact toRegInstr_sub hS rfl rfl rfl
  have hi5 : P.instr ⟨basePC + 5, by rw [hP_states]; omega⟩ =
      .zeroBranch rCmpP ⟨basePC + 15, by rw [hP_states]; omega⟩
        ⟨basePC + 6, by rw [hP_states]; omega⟩ := by
    rw [hinstr 5 (by decide)]; exact toRegInstr_zeroBranch hS rfl rfl rfl
  have hi6 : P.instr ⟨basePC + 6, by rw [hP_states]; omega⟩ =
      .sub rCmpP rOneP ⟨basePC + 7, by rw [hP_states]; omega⟩ := by
    rw [hinstr 6 (by decide)]; exact toRegInstr_sub hS rfl rfl rfl
  have hi7 : P.instr ⟨basePC + 7, by rw [hP_states]; omega⟩ =
      .zeroBranch rCmpP ⟨basePC + 18, by rw [hP_states]; omega⟩
        ⟨basePC + 21, by rw [hP_states]; omega⟩ := by
    rw [hinstr 7 (by decide)]; exact toRegInstr_zeroBranch hS rfl rfl rfl
  have hne_c1 : rOneP ≠ rCmpP := Fin.ne_of_val_ne (by dsimp [rOneP, rCmpP]; omega)
  have hne_cA1 : rArg1P ≠ rCmpP := Fin.ne_of_val_ne (by dsimp [rArg1P, rCmpP]; omega)
  have hne_cA2 : rArg2P ≠ rCmpP := Fin.ne_of_val_ne (by dsimp [rArg2P, rCmpP]; omega)
  have hrOneP : regsP rOneP = 1 := hrOne
  have hrTagP : regsP rTagP = op.tag := hrTag
  have hrArg1P : regsP rArg1P = op.arg1 := hrArg1
  have hrArg2P : regsP rArg2P = op.arg2 := hrArg2
  have hbndP : ∀ r : Fin P.numRegs, regsP r < M := fun r => hbnd ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
  let hs0_fn : ℕ → Fin P.numRegs → ℕ := fun val r => if r = rCmpP then val else regsP r
  have hstep0 : P.stepConfig cfg0P =
      ⟨⟨basePC + 1, by rw [hP_states]; omega⟩, hs0_fn op.tag, out⟩ := by
    dsimp [LogspaceProg.stepConfig, cfg0P]
    rw [show (⟨basePC, by rw [hP_states]; omega⟩ : Fin P.numStates) = ⟨basePC + 0, by rw [hP_states]; omega⟩ from
      Fin.ext (Nat.add_zero basePC).symm, hi0]
    dsimp only
    exact progConfig_eq rfl (funext fun r => by
      by_cases hr : r = rCmpP
      · subst hr; dsimp [hs0_fn]; exact hrTagP
      · dsimp [hs0_fn]; rw [if_neg hr, if_neg hr]) rfl
  have hb_const : ∀ v < M, ∀ r : Fin P.numRegs, hs0_fn v r < M := fun v hv r => by
    dsimp [hs0_fn]; split_ifs; exact hv; exact hbndP r
  have hStepSub : ∀ (v pc' next1 : ℕ) (hpc' : pc' < P.numStates) (hn1 : next1 < P.numStates)
      (out' : List Bool),
      P.instr ⟨pc', hpc'⟩ = .sub rCmpP rOneP ⟨next1, hn1⟩ →
      P.stepConfig ⟨⟨pc', hpc'⟩, hs0_fn v, out'⟩ =
        ⟨⟨next1, hn1⟩, hs0_fn (v - 1), out'⟩ := by
    intro v pc' next1 hpc' hn1 out' hins
    dsimp [LogspaceProg.stepConfig]; rw [hins]; dsimp only
    exact progConfig_eq rfl (funext fun r => by
      by_cases hr : r = rCmpP
      · subst hr; dsimp [hs0_fn]; rw [if_neg hne_c1, hrOneP]
      · dsimp [hs0_fn]; simp only [if_neg hr]) rfl
  have hStepZB : ∀ (v pc' jz jp : ℕ) (hpc' : pc' < P.numStates) (hjz : jz < P.numStates)
      (hjp : jp < P.numStates) (out' : List Bool),
      P.instr ⟨pc', hpc'⟩ = .zeroBranch rCmpP ⟨jz, hjz⟩ ⟨jp, hjp⟩ →
      P.stepConfig ⟨⟨pc', hpc'⟩, hs0_fn v, out'⟩ =
        ⟨⟨if v = 0 then jz else jp, by split_ifs <;> assumption⟩, hs0_fn v, out'⟩ := by
    intro v pc' jz jp hpc' hjz hjp out' hins
    dsimp [LogspaceProg.stepConfig]; rw [hins]; dsimp only
    have hv : hs0_fn v rCmpP = v := by dsimp [hs0_fn]
    simp only [hv]; split_ifs <;> rfl
  cases op with
  | const b =>
    dsimp [GateOp.tag, GateOp.arg1, encodeGateOp] at hrTagP hrArg1P ⊢
    have hi8 : P.instr ⟨basePC + 8, by rw [hP_states]; omega⟩ =
        .emit false ⟨basePC + 9, by rw [hP_states]; omega⟩ := by
      rw [hinstr 8 (by decide)]; exact toRegInstr_emit hS rfl
    have hi9 : P.instr ⟨basePC + 9, by rw [hP_states]; omega⟩ =
        .emit false ⟨basePC + 10, by rw [hP_states]; omega⟩ := by
      rw [hinstr 9 (by decide)]; exact toRegInstr_emit hS rfl
    have hi10 : P.instr ⟨basePC + 10, by rw [hP_states]; omega⟩ =
        .zeroBranch rArg1P ⟨basePC + 11, by rw [hP_states]; omega⟩
          ⟨basePC + 12, by rw [hP_states]; omega⟩ := by
      rw [hinstr 10 (by decide)]; exact toRegInstr_zeroBranch hS rfl rfl rfl
    have hi11 : P.instr ⟨basePC + 11, by rw [hP_states]; omega⟩ =
        .emit false ⟨retPC, by rw [hP_states]; omega⟩ := by
      rw [hinstr 11 (by decide)]; exact toRegInstr_emit hS rfl
    have hi12 : P.instr ⟨basePC + 12, by rw [hP_states]; omega⟩ =
        .emit true ⟨retPC, by rw [hP_states]; omega⟩ := by
      rw [hinstr 12 (by decide)]; exact toRegInstr_emit hS rfl
    let rC := hs0_fn 0
    have h2 : P.stepConfig^[2] cfg0P = ⟨⟨basePC + 8, by rw [hP_states]; omega⟩, rC, out⟩ := by
      rw [Function.iterate_succ_apply', Function.iterate_one, hstep0]
      exact hStepZB 0 (basePC + 1) (basePC + 8) (basePC + 2) _ _ _ out hi1
    have h3 : P.stepConfig^[3] cfg0P = ⟨⟨basePC + 9, by rw [hP_states]; omega⟩, rC, out ++ [false]⟩ := by
      rw [Function.iterate_succ_apply', h2]; dsimp [LogspaceProg.stepConfig]; rw [hi8]
    have h4 : P.stepConfig^[4] cfg0P = ⟨⟨basePC + 10, by rw [hP_states]; omega⟩, rC, out ++ [false, false]⟩ := by
      rw [Function.iterate_succ_apply', h3]; dsimp [LogspaceProg.stepConfig]; rw [hi9]; simp [List.append_assoc]
    have h5a : rC rArg1P = if b then 1 else 0 := by
      dsimp [rC, hs0_fn]; rw [if_neg hne_cA1, hrArg1P]
    have h6 : P.stepConfig^[6] cfg0P = ⟨⟨retPC, by rw [hP_states]; omega⟩, rC, out ++ [false, false, b]⟩ := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h4]
      dsimp [LogspaceProg.stepConfig]; rw [hi10]; simp only [h5a]
      cases b
      · dsimp [LogspaceProg.stepConfig]; rw [hi11]; simp [List.append_assoc]
      · dsimp [LogspaceProg.stepConfig]; rw [hi12]; simp [List.append_assoc]
    refine ⟨6, ?_, ?_, ?_, ?_⟩
    · change (P.stepConfig^[6] cfg0P).pc = _; rw [h6]
    · change (P.stepConfig^[6] cfg0P).out = _; rw [h6]
    · intro r hr_c _
      let rP : Fin P.numRegs := ⟨r.1, by rw [hP_regs]; exact r.2⟩
      have hrcP : rP ≠ rCmpP := Fin.ne_of_val_ne (by simpa [rP, rCmpP] using Fin.val_ne_of_ne hr_c)
      change (P.stepConfig^[6] cfg0P).regs rP = regs r
      rw [h6]; dsimp [rC, hs0_fn]; rw [if_neg hrcP]
    · intro s hs r
      let rP : Fin P.numRegs := ⟨r.1, by rw [hP_regs]; exact r.2⟩
      change (P.stepConfig^[s] cfg0P).regs rP < M
      have hbr := hb_const 0 (by omega) rP
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hbndP rP
      · rw [Function.iterate_one, hstep0]; exact hbr
      · rw [h2]; exact hbr
      · rw [h3]; exact hbr
      · rw [h4]; exact hbr
      · rw [Function.iterate_succ_apply', h4]; dsimp [LogspaceProg.stepConfig]; rw [hi10]; exact hbr
      · rw [h6]; exact hbr
  | input i =>
    dsimp [GateOp.tag, GateOp.arg1, encodeGateOp] at hrTagP hrArg1P ⊢
    have hi13 : P.instr ⟨basePC + 13, by rw [hP_states]; omega⟩ =
        .emit false ⟨basePC + 14, by rw [hP_states]; omega⟩ := by
      rw [hinstr 13 (by decide)]; exact toRegInstr_emit hS rfl
    have hi14 : P.instr ⟨basePC + 14, by rw [hP_states]; omega⟩ =
        .emit true ⟨basePC + 23, by rw [hP_states]; omega⟩ := by
      rw [hinstr 14 (by decide)]; exact toRegInstr_emit hS rfl
    have h1 : P.stepConfig^[1] cfg0P = ⟨⟨basePC + 1, by rw [hP_states]; omega⟩, hs0_fn 1, out⟩ := by
      rw [Function.iterate_one]; exact hstep0
    have h2 : P.stepConfig^[2] cfg0P = ⟨⟨basePC + 2, by rw [hP_states]; omega⟩, hs0_fn 1, out⟩ := by
      rw [Function.iterate_succ_apply', h1]; exact hStepZB 1 _ _ _ _ _ _ out hi1
    have h3 : P.stepConfig^[3] cfg0P = ⟨⟨basePC + 3, by rw [hP_states]; omega⟩, hs0_fn 0, out⟩ := by
      rw [Function.iterate_succ_apply', h2]; exact hStepSub 1 _ _ _ _ out hi2
    have h4 : P.stepConfig^[4] cfg0P = ⟨⟨basePC + 13, by rw [hP_states]; omega⟩, hs0_fn 0, out⟩ := by
      rw [Function.iterate_succ_apply', h3]; exact hStepZB 0 _ _ _ _ _ _ out hi3
    have h5 : P.stepConfig^[5] cfg0P = ⟨⟨basePC + 14, by rw [hP_states]; omega⟩, hs0_fn 0, out ++ [false]⟩ := by
      rw [Function.iterate_succ_apply', h4]; dsimp [LogspaceProg.stepConfig]; rw [hi13]
    have h6 : P.stepConfig^[6] cfg0P =
        ⟨⟨basePC + 23, by rw [hP_states]; omega⟩, hs0_fn 0, out ++ [false, true]⟩ := by
      rw [Function.iterate_succ_apply', h5]; dsimp [LogspaceProg.stepConfig]; rw [hi14]; simp [List.append_assoc]
    obtain ⟨Δs, hs_pc, hs_out, hs_pres, hs_steps⟩ := hRunSingle (hs0_fn 0) (out ++ [false, true])
      (by dsimp [hs0_fn]; rw [if_neg hne_cA1]; exact hrArg1P) (hb_const 0 (by omega))
    refine ⟨6 + Δs, ?_, ?_, ?_, ?_⟩
    · change (P.stepConfig^[6 + Δs] cfg0P).pc = _; rw [lpProg_step_add, h6]; exact hs_pc
    · change (P.stepConfig^[6 + Δs] cfg0P).out = _; rw [lpProg_step_add, h6, hs_out, List.append_assoc]; rfl
    · intro r hr_c hr_v
      let rP : Fin P.numRegs := ⟨r.1, by rw [hP_regs]; exact r.2⟩
      have hrcP : rP ≠ rCmpP := Fin.ne_of_val_ne (by simpa [rP, rCmpP] using Fin.val_ne_of_ne hr_c)
      have hrvP : rP ≠ rValP := Fin.ne_of_val_ne (by simpa [rP, rValP] using Fin.val_ne_of_ne hr_v)
      change (P.stepConfig^[6 + Δs] cfg0P).regs rP = regs r
      rw [lpProg_step_add, h6, hs_pres rP hrvP]; dsimp [hs0_fn]; rw [if_neg hrcP]
    · intro s hs r
      let rP : Fin P.numRegs := ⟨r.1, by rw [hP_regs]; exact r.2⟩
      change (P.stepConfig^[s] cfg0P).regs rP < M
      by_cases hs6 : s ≤ 5
      · rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5) with
          rfl | rfl | rfl | rfl | rfl | rfl
        · exact hbndP rP
        · rw [h1]; exact hb_const 1 (by omega) rP
        · rw [h2]; exact hb_const 1 (by omega) rP
        · rw [h3]; exact hb_const 0 (by omega) rP
        · rw [h4]; exact hb_const 0 (by omega) rP
        · rw [h5]; exact hb_const 0 (by omega) rP
      · have hse : s = 6 + (s - 6) := by omega
        rw [hse, lpProg_step_add, h6]; exact hs_steps (s - 6) (by omega) rP
  | not g =>
    dsimp [GateOp.tag, GateOp.arg1, encodeGateOp] at hrTagP hrArg1P ⊢
    have hi15 : P.instr ⟨basePC + 15, by rw [hP_states]; omega⟩ =
        .emit true ⟨basePC + 16, by rw [hP_states]; omega⟩ := by
      rw [hinstr 15 (by decide)]; exact toRegInstr_emit hS rfl
    have hi16 : P.instr ⟨basePC + 16, by rw [hP_states]; omega⟩ =
        .emit false ⟨basePC + 17, by rw [hP_states]; omega⟩ := by
      rw [hinstr 16 (by decide)]; exact toRegInstr_emit hS rfl
    have hi17 : P.instr ⟨basePC + 17, by rw [hP_states]; omega⟩ =
        .emit false ⟨basePC + 23, by rw [hP_states]; omega⟩ := by
      rw [hinstr 17 (by decide)]; exact toRegInstr_emit hS rfl
    have h1 : P.stepConfig^[1] cfg0P = ⟨⟨basePC + 1, by rw [hP_states]; omega⟩, hs0_fn 2, out⟩ := by
      rw [Function.iterate_one]; exact hstep0
    have h2 : P.stepConfig^[2] cfg0P = ⟨⟨basePC + 2, by rw [hP_states]; omega⟩, hs0_fn 2, out⟩ := by
      rw [Function.iterate_succ_apply', h1]; exact hStepZB 2 _ _ _ _ _ _ out hi1
    have h3 : P.stepConfig^[3] cfg0P = ⟨⟨basePC + 3, by rw [hP_states]; omega⟩, hs0_fn 1, out⟩ := by
      rw [Function.iterate_succ_apply', h2]; exact hStepSub 2 _ _ _ _ out hi2
    have h4 : P.stepConfig^[4] cfg0P = ⟨⟨basePC + 4, by rw [hP_states]; omega⟩, hs0_fn 1, out⟩ := by
      rw [Function.iterate_succ_apply', h3]; exact hStepZB 1 _ _ _ _ _ _ out hi3
    have h5 : P.stepConfig^[5] cfg0P = ⟨⟨basePC + 5, by rw [hP_states]; omega⟩, hs0_fn 0, out⟩ := by
      rw [Function.iterate_succ_apply', h4]; exact hStepSub 1 _ _ _ _ out hi4
    have h6 : P.stepConfig^[6] cfg0P = ⟨⟨basePC + 15, by rw [hP_states]; omega⟩, hs0_fn 0, out⟩ := by
      rw [Function.iterate_succ_apply', h5]; exact hStepZB 0 _ _ _ _ _ _ out hi5
    have h7 : P.stepConfig^[7] cfg0P = ⟨⟨basePC + 16, by rw [hP_states]; omega⟩, hs0_fn 0, out ++ [true]⟩ := by
      rw [Function.iterate_succ_apply', h6]; dsimp [LogspaceProg.stepConfig]; rw [hi15]
    have h8 : P.stepConfig^[8] cfg0P = ⟨⟨basePC + 17, by rw [hP_states]; omega⟩, hs0_fn 0, out ++ [true, false]⟩ := by
      rw [Function.iterate_succ_apply', h7]; dsimp [LogspaceProg.stepConfig]; rw [hi16]; simp [List.append_assoc]
    have h9 : P.stepConfig^[9] cfg0P =
        ⟨⟨basePC + 23, by rw [hP_states]; omega⟩, hs0_fn 0, out ++ [true, false, false]⟩ := by
      rw [Function.iterate_succ_apply', h8]; dsimp [LogspaceProg.stepConfig]; rw [hi17]; simp [List.append_assoc]
    obtain ⟨Δs, hs_pc, hs_out, hs_pres, hs_steps⟩ := hRunSingle (hs0_fn 0) (out ++ [true, false, false])
      (by dsimp [hs0_fn]; rw [if_neg hne_cA1]; exact hrArg1P) (hb_const 0 (by omega))
    refine ⟨9 + Δs, ?_, ?_, ?_, ?_⟩
    · change (P.stepConfig^[9 + Δs] cfg0P).pc = _; rw [lpProg_step_add, h9]; exact hs_pc
    · change (P.stepConfig^[9 + Δs] cfg0P).out = _; rw [lpProg_step_add, h9, hs_out, List.append_assoc]; rfl
    · intro r hr_c hr_v
      let rP : Fin P.numRegs := ⟨r.1, by rw [hP_regs]; exact r.2⟩
      have hrcP : rP ≠ rCmpP := Fin.ne_of_val_ne (by simpa [rP, rCmpP] using Fin.val_ne_of_ne hr_c)
      have hrvP : rP ≠ rValP := Fin.ne_of_val_ne (by simpa [rP, rValP] using Fin.val_ne_of_ne hr_v)
      change (P.stepConfig^[9 + Δs] cfg0P).regs rP = regs r
      rw [lpProg_step_add, h9, hs_pres rP hrvP]; dsimp [hs0_fn]; rw [if_neg hrcP]
    · intro s hs r
      let rP : Fin P.numRegs := ⟨r.1, by rw [hP_regs]; exact r.2⟩
      change (P.stepConfig^[s] cfg0P).regs rP < M
      by_cases hs9 : s ≤ 8
      · rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hbndP rP
        · rw [h1]; exact hb_const 2 (by omega) rP
        · rw [h2]; exact hb_const 2 (by omega) rP
        · rw [h3]; exact hb_const 1 (by omega) rP
        · rw [h4]; exact hb_const 1 (by omega) rP
        · rw [h5]; exact hb_const 0 (by omega) rP
        · rw [h6]; exact hb_const 0 (by omega) rP
        · rw [h7]; exact hb_const 0 (by omega) rP
        · rw [h8]; exact hb_const 0 (by omega) rP
      · have hse : s = 9 + (s - 9) := by omega
        rw [hse, lpProg_step_add, h9]; exact hs_steps (s - 9) (by omega) rP
  | and g1 g2 =>
    dsimp [GateOp.tag, GateOp.arg1, GateOp.arg2, encodeGateOp] at hrTagP hrArg1P hrArg2P ⊢
    have hi18 : P.instr ⟨basePC + 18, by rw [hP_states]; omega⟩ =
        .emit true ⟨basePC + 19, by rw [hP_states]; omega⟩ := by
      rw [hinstr 18 (by decide)]; exact toRegInstr_emit hS rfl
    have hi19 : P.instr ⟨basePC + 19, by rw [hP_states]; omega⟩ =
        .emit false ⟨basePC + 20, by rw [hP_states]; omega⟩ := by
      rw [hinstr 19 (by decide)]; exact toRegInstr_emit hS rfl
    have hi20 : P.instr ⟨basePC + 20, by rw [hP_states]; omega⟩ =
        .emit true ⟨basePC + 31, by rw [hP_states]; omega⟩ := by
      rw [hinstr 20 (by decide)]; exact toRegInstr_emit hS rfl
    have h1 : P.stepConfig^[1] cfg0P = ⟨⟨basePC + 1, by rw [hP_states]; omega⟩, hs0_fn 3, out⟩ := by
      rw [Function.iterate_one]; exact hstep0
    have h2 : P.stepConfig^[2] cfg0P = ⟨⟨basePC + 2, by rw [hP_states]; omega⟩, hs0_fn 3, out⟩ := by
      rw [Function.iterate_succ_apply', h1]; exact hStepZB 3 _ _ _ _ _ _ out hi1
    have h3 : P.stepConfig^[3] cfg0P = ⟨⟨basePC + 3, by rw [hP_states]; omega⟩, hs0_fn 2, out⟩ := by
      rw [Function.iterate_succ_apply', h2]; exact hStepSub 3 _ _ _ _ out hi2
    have h4 : P.stepConfig^[4] cfg0P = ⟨⟨basePC + 4, by rw [hP_states]; omega⟩, hs0_fn 2, out⟩ := by
      rw [Function.iterate_succ_apply', h3]; exact hStepZB 2 _ _ _ _ _ _ out hi3
    have h5 : P.stepConfig^[5] cfg0P = ⟨⟨basePC + 5, by rw [hP_states]; omega⟩, hs0_fn 1, out⟩ := by
      rw [Function.iterate_succ_apply', h4]; exact hStepSub 2 _ _ _ _ out hi4
    have h6 : P.stepConfig^[6] cfg0P = ⟨⟨basePC + 6, by rw [hP_states]; omega⟩, hs0_fn 1, out⟩ := by
      rw [Function.iterate_succ_apply', h5]; exact hStepZB 1 _ _ _ _ _ _ out hi5
    have h7 : P.stepConfig^[7] cfg0P = ⟨⟨basePC + 7, by rw [hP_states]; omega⟩, hs0_fn 0, out⟩ := by
      rw [Function.iterate_succ_apply', h6]; exact hStepSub 1 _ _ _ _ out hi6
    have h8 : P.stepConfig^[8] cfg0P = ⟨⟨basePC + 18, by rw [hP_states]; omega⟩, hs0_fn 0, out⟩ := by
      rw [Function.iterate_succ_apply', h7]; exact hStepZB 0 _ _ _ _ _ _ out hi7
    have h9 : P.stepConfig^[9] cfg0P = ⟨⟨basePC + 19, by rw [hP_states]; omega⟩, hs0_fn 0, out ++ [true]⟩ := by
      rw [Function.iterate_succ_apply', h8]; dsimp [LogspaceProg.stepConfig]; rw [hi18]
    have h10 : P.stepConfig^[10] cfg0P = ⟨⟨basePC + 20, by rw [hP_states]; omega⟩, hs0_fn 0, out ++ [true, false]⟩ := by
      rw [Function.iterate_succ_apply', h9]; dsimp [LogspaceProg.stepConfig]; rw [hi19]; simp [List.append_assoc]
    have h11 : P.stepConfig^[11] cfg0P =
        ⟨⟨basePC + 31, by rw [hP_states]; omega⟩, hs0_fn 0, out ++ [true, false, true]⟩ := by
      rw [Function.iterate_succ_apply', h10]; dsimp [LogspaceProg.stepConfig]; rw [hi20]; simp [List.append_assoc]
    obtain ⟨Δp, hp_pc, hp_out, hp_pres, hp_steps⟩ := hRunPair (hs0_fn 0) (out ++ [true, false, true])
      (by dsimp [hs0_fn]; rw [if_neg hne_cA1]; exact hrArg1P)
      (by dsimp [hs0_fn]; rw [if_neg hne_cA2]; exact hrArg2P) (hb_const 0 (by omega))
    refine ⟨11 + Δp, ?_, ?_, ?_, ?_⟩
    · change (P.stepConfig^[11 + Δp] cfg0P).pc = _; rw [lpProg_step_add, h11]; exact hp_pc
    · change (P.stepConfig^[11 + Δp] cfg0P).out = _; rw [lpProg_step_add, h11, hp_out]; simp [GateOp.arg1, GateOp.arg2, List.append_assoc]
    · intro r hr_c hr_v
      let rP : Fin P.numRegs := ⟨r.1, by rw [hP_regs]; exact r.2⟩
      have hrcP : rP ≠ rCmpP := Fin.ne_of_val_ne (by simpa [rP, rCmpP] using Fin.val_ne_of_ne hr_c)
      have hrvP : rP ≠ rValP := Fin.ne_of_val_ne (by simpa [rP, rValP] using Fin.val_ne_of_ne hr_v)
      change (P.stepConfig^[11 + Δp] cfg0P).regs rP = regs r
      rw [lpProg_step_add, h11, hp_pres rP hrvP]; dsimp [hs0_fn]; rw [if_neg hrcP]
    · intro s hs r
      let rP : Fin P.numRegs := ⟨r.1, by rw [hP_regs]; exact r.2⟩
      change (P.stepConfig^[s] cfg0P).regs rP < M
      by_cases hs11 : s ≤ 10
      · rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hbndP rP
        · rw [h1]; exact hb_const 3 (by omega) rP
        · rw [h2]; exact hb_const 3 (by omega) rP
        · rw [h3]; exact hb_const 2 (by omega) rP
        · rw [h4]; exact hb_const 2 (by omega) rP
        · rw [h5]; exact hb_const 1 (by omega) rP
        · rw [h6]; exact hb_const 1 (by omega) rP
        · rw [h7]; exact hb_const 0 (by omega) rP
        · rw [h8]; exact hb_const 0 (by omega) rP
        · rw [h9]; exact hb_const 0 (by omega) rP
        · rw [h10]; exact hb_const 0 (by omega) rP
      · have hse : s = 11 + (s - 11) := by omega
        rw [hse, lpProg_step_add, h11]; exact hp_steps (s - 11) (by omega) rP
  | or g1 g2 =>
    dsimp [GateOp.tag, GateOp.arg1, GateOp.arg2, encodeGateOp] at hrTagP hrArg1P hrArg2P ⊢
    have hi21 : P.instr ⟨basePC + 21, by rw [hP_states]; omega⟩ =
        .emit true ⟨basePC + 22, by rw [hP_states]; omega⟩ := by
      rw [hinstr 21 (by decide)]; exact toRegInstr_emit hS rfl
    have hi22 : P.instr ⟨basePC + 22, by rw [hP_states]; omega⟩ =
        .emit true ⟨basePC + 31, by rw [hP_states]; omega⟩ := by
      rw [hinstr 22 (by decide)]; exact toRegInstr_emit hS rfl
    have h1 : P.stepConfig^[1] cfg0P = ⟨⟨basePC + 1, by rw [hP_states]; omega⟩, hs0_fn 4, out⟩ := by
      rw [Function.iterate_one]; exact hstep0
    have h2 : P.stepConfig^[2] cfg0P = ⟨⟨basePC + 2, by rw [hP_states]; omega⟩, hs0_fn 4, out⟩ := by
      rw [Function.iterate_succ_apply', h1]; exact hStepZB 4 _ _ _ _ _ _ out hi1
    have h3 : P.stepConfig^[3] cfg0P = ⟨⟨basePC + 3, by rw [hP_states]; omega⟩, hs0_fn 3, out⟩ := by
      rw [Function.iterate_succ_apply', h2]; exact hStepSub 4 _ _ _ _ out hi2
    have h4 : P.stepConfig^[4] cfg0P = ⟨⟨basePC + 4, by rw [hP_states]; omega⟩, hs0_fn 3, out⟩ := by
      rw [Function.iterate_succ_apply', h3]; exact hStepZB 3 _ _ _ _ _ _ out hi3
    have h5 : P.stepConfig^[5] cfg0P = ⟨⟨basePC + 5, by rw [hP_states]; omega⟩, hs0_fn 2, out⟩ := by
      rw [Function.iterate_succ_apply', h4]; exact hStepSub 3 _ _ _ _ out hi4
    have h6 : P.stepConfig^[6] cfg0P = ⟨⟨basePC + 6, by rw [hP_states]; omega⟩, hs0_fn 2, out⟩ := by
      rw [Function.iterate_succ_apply', h5]; exact hStepZB 2 _ _ _ _ _ _ out hi5
    have h7 : P.stepConfig^[7] cfg0P = ⟨⟨basePC + 7, by rw [hP_states]; omega⟩, hs0_fn 1, out⟩ := by
      rw [Function.iterate_succ_apply', h6]; exact hStepSub 2 _ _ _ _ out hi6
    have h8 : P.stepConfig^[8] cfg0P = ⟨⟨basePC + 21, by rw [hP_states]; omega⟩, hs0_fn 1, out⟩ := by
      rw [Function.iterate_succ_apply', h7]; exact hStepZB 1 _ _ _ _ _ _ out hi7
    have h9 : P.stepConfig^[9] cfg0P = ⟨⟨basePC + 22, by rw [hP_states]; omega⟩, hs0_fn 1, out ++ [true]⟩ := by
      rw [Function.iterate_succ_apply', h8]; dsimp [LogspaceProg.stepConfig]; rw [hi21]
    have h10 : P.stepConfig^[10] cfg0P =
        ⟨⟨basePC + 31, by rw [hP_states]; omega⟩, hs0_fn 1, out ++ [true, true]⟩ := by
      rw [Function.iterate_succ_apply', h9]; dsimp [LogspaceProg.stepConfig]; rw [hi22]; simp [List.append_assoc]
    obtain ⟨Δp, hp_pc, hp_out, hp_pres, hp_steps⟩ := hRunPair (hs0_fn 1) (out ++ [true, true])
      (by dsimp [hs0_fn]; rw [if_neg hne_cA1]; exact hrArg1P)
      (by dsimp [hs0_fn]; rw [if_neg hne_cA2]; exact hrArg2P) (hb_const 1 (by omega))
    refine ⟨10 + Δp, ?_, ?_, ?_, ?_⟩
    · change (P.stepConfig^[10 + Δp] cfg0P).pc = _; rw [lpProg_step_add, h10]; exact hp_pc
    · change (P.stepConfig^[10 + Δp] cfg0P).out = _; rw [lpProg_step_add, h10, hp_out]; simp [GateOp.arg1, GateOp.arg2, List.append_assoc]
    · intro r hr_c hr_v
      let rP : Fin P.numRegs := ⟨r.1, by rw [hP_regs]; exact r.2⟩
      have hrcP : rP ≠ rCmpP := Fin.ne_of_val_ne (by simpa [rP, rCmpP] using Fin.val_ne_of_ne hr_c)
      have hrvP : rP ≠ rValP := Fin.ne_of_val_ne (by simpa [rP, rValP] using Fin.val_ne_of_ne hr_v)
      change (P.stepConfig^[10 + Δp] cfg0P).regs rP = regs r
      rw [lpProg_step_add, h10, hp_pres rP hrvP]; dsimp [hs0_fn]; rw [if_neg hrcP]
    · intro s hs r
      let rP : Fin P.numRegs := ⟨r.1, by rw [hP_regs]; exact r.2⟩
      change (P.stepConfig^[s] cfg0P).regs rP < M
      by_cases hs10 : s ≤ 9
      · rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hbndP rP
        · rw [h1]; exact hb_const 4 h4_M rP
        · rw [h2]; exact hb_const 4 h4_M rP
        · rw [h3]; exact hb_const 3 (by omega) rP
        · rw [h4]; exact hb_const 3 (by omega) rP
        · rw [h5]; exact hb_const 2 (by omega) rP
        · rw [h6]; exact hb_const 2 (by omega) rP
        · rw [h7]; exact hb_const 1 (by omega) rP
        · rw [h8]; exact hb_const 1 (by omega) rP
        · rw [h9]; exact hb_const 1 (by omega) rP
      · have hse : s = 10 + (s - 10) := by omega
        rw [hse, lpProg_step_add, h10]; exact hp_steps (s - 10) (by omega) rP

private def directGenCode (R : ℕ) (hR : 12 ≤ R)
    (Qni Qng Qno Qtag Qarg1 Qarg2 Qdep Qog : LogspaceProg)
    (hQni : 1 < Qni.numRegs) (hQng : 1 < Qng.numRegs) (hQno : 1 < Qno.numRegs)
    (hQtag : 2 < Qtag.numRegs) (hQarg1 : 2 < Qarg1.numRegs) (hQarg2 : 2 < Qarg2.numRegs)
    (hQdep : 2 < Qdep.numRegs) (hQog : 2 < Qog.numRegs)
    (hRni : 12 + Qni.numRegs ≤ R) (hRng : 12 + Qng.numRegs ≤ R) (hRno : 12 + Qno.numRegs ≤ R)
    (hRtag : 12 + Qtag.numRegs ≤ R) (hRarg1 : 12 + Qarg1.numRegs ≤ R)
    (hRarg2 : 12 + Qarg2.numRegs ≤ R) (hRdep : 12 + Qdep.numRegs ≤ R)
    (hRog : 12 + Qog.numRegs ≤ R) : List (UInstr R) :=
  let rNI : Fin R := ⟨1, by omega⟩
  let rNG : Fin R := ⟨2, by omega⟩
  let rNO : Fin R := ⟨3, by omega⟩
  let rIdx : Fin R := ⟨4, by omega⟩
  let rCmp : Fin R := ⟨5, by omega⟩
  let rOne : Fin R := ⟨6, by omega⟩
  let rVal : Fin R := ⟨7, by omega⟩
  let rTag : Fin R := ⟨8, by omega⟩
  let rArg1 : Fin R := ⟨9, by omega⟩
  let rArg2 : Fin R := ⟨10, by omega⟩
  let rDepth : Fin R := ⟨11, by omega⟩
  let pc1 := 1
  let pc2 := pc1 + (Qni.numRegs + Qni.numStates + 1)
  let pc3 := pc2 + 8
  let pc4 := pc3 + (Qng.numRegs + Qng.numStates + 1)
  let pc5 := pc4 + 8
  let pc6 := pc5 + (Qno.numRegs + Qno.numStates + 1)
  let pc7 := pc6 + 8
  let pc8 := pc7 + 1
  let pc9 := pc8 + 3
  let pc10 := pc9 + (Qtag.numRegs + Qtag.numStates + 1)
  let pc11 := pc10 + (Qarg1.numRegs + Qarg1.numStates + 1)
  let pc12 := pc11 + (Qarg2.numRegs + Qarg2.numStates + 1)
  let pc13 := pc12 + (Qdep.numRegs + Qdep.numStates + 1)
  let pc14 := pc13 + 47
  let pc15 := pc14 + 9
  let pc16 := pc15 + 1
  let pc17 := pc16 + 3
  let pc18 := pc17 + (Qog.numRegs + Qog.numStates + 1)
  let pc19 := pc18 + 8
  [.loadConst rOne 1 pc1] ++
  lpSub0Code R 12 (by decide) Qni hQni hRni rNI pc1 ++
  ([.copy rVal rNI (pc2 + 1)] ++ lpEmitNatPFCode rVal (pc2 + 1) pc3) ++
  lpSub0Code R 12 (by decide) Qng hQng hRng rNG pc3 ++
  ([.copy rVal rNG (pc4 + 1)] ++ lpEmitNatPFCode rVal (pc4 + 1) pc5) ++
  lpSub0Code R 12 (by decide) Qno hQno hRno rNO pc5 ++
  ([.copy rVal rNO (pc6 + 1)] ++ lpEmitNatPFCode rVal (pc6 + 1) pc7) ++
  [.loadConst rIdx 0 pc8] ++
  [.copy rCmp rNG (pc8 + 1), .sub rCmp rIdx (pc8 + 2), .zeroBranch rCmp pc15 pc9] ++
  lpSub1Code R 12 (by decide) Qtag hQtag hRtag rIdx rTag pc9 ++
  lpSub1Code R 12 (by decide) Qarg1 hQarg1 hRarg1 rIdx rArg1 pc10 ++
  lpSub1Code R 12 (by decide) Qarg2 hQarg2 hRarg2 rIdx rArg2 pc11 ++
  lpSub1Code R 12 (by decide) Qdep hQdep hRdep rIdx rDepth pc12 ++
  lpGateDispCode hR pc13 pc14 ++
  ([.copy rVal rDepth (pc14 + 1)] ++ lpEmitNatPFCode rVal (pc14 + 1) (pc14 + 8) ++ [.add rIdx rOne pc8]) ++
  [.loadConst rIdx 0 pc16] ++
  [.copy rCmp rNO (pc16 + 1), .sub rCmp rIdx (pc16 + 2), .zeroBranch rCmp pc19 pc17] ++
  lpSub1Code R 12 (by decide) Qog hQog hRog rIdx rVal pc17 ++
  (lpEmitNatPFCode rVal pc18 (pc18 + 7) ++ [.add rIdx rOne pc16]) ++
  [.halt]

private lemma directGenCode_length (R : ℕ) (hR : 12 ≤ R)
    (Qni Qng Qno Qtag Qarg1 Qarg2 Qdep Qog : LogspaceProg)
    (hQni : 1 < Qni.numRegs) (hQng : 1 < Qng.numRegs) (hQno : 1 < Qno.numRegs)
    (hQtag : 2 < Qtag.numRegs) (hQarg1 : 2 < Qarg1.numRegs) (hQarg2 : 2 < Qarg2.numRegs)
    (hQdep : 2 < Qdep.numRegs) (hQog : 2 < Qog.numRegs)
    (hRni : 12 + Qni.numRegs ≤ R) (hRng : 12 + Qng.numRegs ≤ R) (hRno : 12 + Qno.numRegs ≤ R)
    (hRtag : 12 + Qtag.numRegs ≤ R) (hRarg1 : 12 + Qarg1.numRegs ≤ R)
    (hRarg2 : 12 + Qarg2.numRegs ≤ R) (hRdep : 12 + Qdep.numRegs ≤ R)
    (hRog : 12 + Qog.numRegs ≤ R) :
    (directGenCode R hR Qni Qng Qno Qtag Qarg1 Qarg2 Qdep Qog hQni hQng hQno hQtag hQarg1 hQarg2 hQdep hQog
      hRni hRng hRno hRtag hRarg1 hRarg2 hRdep hRog).length =
    1 + (Qni.numRegs + Qni.numStates + 1) + 8 +
      (Qng.numRegs + Qng.numStates + 1) + 8 +
      (Qno.numRegs + Qno.numStates + 1) + 8 + 1 + 3 +
      (Qtag.numRegs + Qtag.numStates + 1) +
      (Qarg1.numRegs + Qarg1.numStates + 1) +
      (Qarg2.numRegs + Qarg2.numStates + 1) +
      (Qdep.numRegs + Qdep.numStates + 1) + 47 + 9 + 1 + 3 +
      (Qog.numRegs + Qog.numStates + 1) + 8 + 1 := by
  dsimp only [directGenCode]
  simp only [List.length_append, List.length_cons, List.length_nil,
    lpSub0Code_length, lpSub1Code_length, lpGateDispCode_length, lpEmitNatPFCode_length]

private lemma finRange_flatMap_drop {α : Type*} (m : ℕ) (f : Fin m → List α)
    (i : ℕ) (hi : i < m) :
    ((List.finRange (m - i)).flatMap fun j => f ⟨i + j.1, by omega⟩) =
      f ⟨i, hi⟩ ++ (List.finRange (m - (i + 1))).flatMap fun j => f ⟨(i + 1) + j.1, by omega⟩ := by
  have hmap : (List.finRange (m - i)).map (fun j : Fin (m - i) => (⟨i + j.1, by omega⟩ : Fin m)) =
      ⟨i, hi⟩ :: (List.finRange (m - (i + 1))).map (fun j : Fin (m - (i + 1)) => (⟨(i + 1) + j.1, by omega⟩ : Fin m)) := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      cases k with
      | zero => simp
      | succ k' =>
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_cons_succ]
        ext; dsimp; omega
  have hfm := congrArg (List.flatMap f) hmap
  simpa [List.flatMap_map, Function.comp_def] using hfm

private lemma dgGetElem_slice {α : Type*} (L A B C : List α) (hL : L = A ++ (B ++ C))
    {base i : ℕ} (hb : base = A.length) (hi : i < B.length)
    (hc : base + i < L.length) :
    L[base + i]'hc = B[i]'hi := by
  subst hL hb
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]
  exact List.getElem_append_left hi

private lemma dgEmitCopy {R : ℕ} (hR : 12 ≤ R) (code : List (UInstr R)) (hS : 0 < code.length)
    (basePC nextPC : ℕ) (rSrc : Fin R) (_hne : rSrc.1 ≠ 7)
    (hbn : basePC + 8 ≤ code.length) (hnx : nextPC < code.length)
    (hcopy : code[basePC]'(by omega) = .copy ⟨7, by omega⟩ rSrc (basePC + 1))
    (hslice_e : ∀ j (hj : j < 7),
      code[(basePC + 1) + j]'(by omega) = (lpEmitNatPFCode ⟨7, by omega⟩ (basePC + 1) nextPC)[j]'(by simp [hj]))
    (regsC : Fin R → ℕ) (outC : List Bool) (Mbound : ℕ) (hc_bnd : ∀ r : Fin R, regsC r < Mbound) :
    let P := compileUProg R (by omega) code hS
    ∃ Δ : ℕ,
      let cfgE := P.stepConfig^[Δ] ⟨⟨basePC, by dsimp [P, compileUProg]; omega⟩, regsC, outC⟩
      cfgE.pc = ⟨nextPC, by dsimp [P, compileUProg]; omega⟩ ∧
      cfgE.out = outC ++ encodeNatPF (regsC rSrc) ∧
      (∀ r : Fin R, r.1 ≠ 7 → cfgE.regs r = regsC r) ∧
      ∀ s ≤ Δ, ∀ r : Fin R, (P.stepConfig^[s] ⟨⟨basePC, by dsimp [P, compileUProg]; omega⟩, regsC, outC⟩).regs r < Mbound := by
  intro P
  have hP_regs : P.numRegs = R := rfl
  have hP_states : P.numStates = code.length := rfl
  let rVal : Fin R := ⟨7, by omega⟩
  let rValP : Fin P.numRegs := ⟨7, by rw [hP_regs]; omega⟩
  let rSrcP : Fin P.numRegs := ⟨rSrc.1, Nat.lt_of_lt_of_eq rSrc.2 hP_regs.symm⟩
  let regsP : Fin P.numRegs → ℕ := fun r => regsC ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
  let c0 : ProgConfig P.numRegs P.numStates := ⟨⟨basePC, by rw [hP_states]; omega⟩, regsP, outC⟩
  have hi_c : P.instr ⟨basePC, by rw [hP_states]; omega⟩ =
      .copy rValP rSrcP ⟨basePC + 1, by rw [hP_states]; omega⟩ := by
    change (code[basePC]'(by omega)).toRegInstr code.length hS = _
    rw [hcopy]; exact toRegInstr_copy hS rfl rfl rfl
  let regs1 : Fin P.numRegs → ℕ := fun r => if r = rValP then regsC rSrc else regsP r
  have hs1 : P.stepConfig c0 = ⟨⟨basePC + 1, by rw [hP_states]; omega⟩, regs1, outC⟩ := by
    dsimp [LogspaceProg.stepConfig, c0]; rw [hi_c]
  have hregs1_bnd : ∀ r : Fin P.numRegs, regs1 r < Mbound := fun r => by
    dsimp [regs1]; split_ifs
    · exact hc_bnd rSrc
    · exact hc_bnd ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
  obtain ⟨Δe, he_pc, he_out, he_pres, he_steps⟩ := lpEmitNatPF (R := R) (by omega) code hS
    (basePC + 1) nextPC rVal (by omega) hnx hslice_e (regsC rSrc) regs1
    (by dsimp [regs1]; change (if rValP = rValP then _ else _) = _; rw [if_pos rfl]) outC
  have he_pc' : (P.stepConfig^[Δe] ⟨⟨basePC + 1, by rw [hP_states]; omega⟩, regs1, outC⟩).pc =
      ⟨nextPC, by rw [hP_states]; omega⟩ := he_pc
  have he_out' : (P.stepConfig^[Δe] ⟨⟨basePC + 1, by rw [hP_states]; omega⟩, regs1, outC⟩).out =
      outC ++ encodeNatPF (regsC rSrc) := he_out
  have he_pres' : ∀ r : Fin P.numRegs, r ≠ rValP →
      (P.stepConfig^[Δe] ⟨⟨basePC + 1, by rw [hP_states]; omega⟩, regs1, outC⟩).regs r = regs1 r := fun r hr =>
    he_pres ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
      (Fin.ne_of_val_ne (by simpa [rValP, rVal] using Fin.val_ne_of_ne hr))
  have he_steps' : ∀ t ≤ Δe,
      (∀ r : Fin P.numRegs, r ≠ rValP →
        (P.stepConfig^[t] ⟨⟨basePC + 1, by rw [hP_states]; omega⟩, regs1, outC⟩).regs r = regs1 r) ∧
      (P.stepConfig^[t] ⟨⟨basePC + 1, by rw [hP_states]; omega⟩, regs1, outC⟩).regs rValP ≤ regsC rSrc := fun t ht =>
    ⟨fun r hr => (he_steps t ht).1 ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
       (Fin.ne_of_val_ne (by simpa [rValP, rVal] using Fin.val_ne_of_ne hr)),
     (he_steps t ht).2⟩
  refine ⟨1 + Δe, ?_, ?_, ?_, ?_⟩
  · change (P.stepConfig^[1 + Δe] c0).pc = _; rw [lpProg_step_add, Function.iterate_one, hs1]; exact he_pc'
  · change (P.stepConfig^[1 + Δe] c0).out = _; rw [lpProg_step_add, Function.iterate_one, hs1]; exact he_out'
  · intro r hr7
    let rP : Fin P.numRegs := ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩
    have hrP : rP ≠ rValP := Fin.ne_of_val_ne (by simpa [rP, rValP] using hr7)
    change (P.stepConfig^[1 + Δe] c0).regs rP = regsC r
    rw [lpProg_step_add, Function.iterate_one, hs1, he_pres' rP hrP]
    dsimp [regs1, regsP]; rw [if_neg hrP]
  · intro s hs r
    let rP : Fin P.numRegs := ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩
    change (P.stepConfig^[s] c0).regs rP < Mbound
    cases s with
    | zero => exact hc_bnd r
    | succ s' =>
      rw [Function.iterate_succ_apply, hs1]
      have hst := he_steps' s' (by omega)
      by_cases hr : rP = rValP
      · rw [hr]; exact lt_of_le_of_lt hst.2 (hregs1_bnd rValP)
      · rw [hst.1 rP hr]; exact hregs1_bnd rP

private lemma dgEmitValAdd {R : ℕ} (hR : 12 ≤ R) (code : List (UInstr R)) (hS : 0 < code.length)
    (basePC nextPC : ℕ)
    (hbn : basePC + 8 ≤ code.length) (hnx : nextPC < code.length)
    (hslice_e : ∀ j (hj : j < 7),
      code[basePC + j]'(by omega) = (lpEmitNatPFCode ⟨7, by omega⟩ basePC (basePC + 7))[j]'(by simp [hj]))
    (hadd : code[basePC + 7]'(by omega) = .add ⟨4, by omega⟩ ⟨6, by omega⟩ nextPC)
    (regsC : Fin R → ℕ) (outC : List Bool) (Mbound : ℕ)
    (hrOne : regsC ⟨6, by omega⟩ = 1)
    (hIdx_next : regsC ⟨4, by omega⟩ + 1 < Mbound)
    (hc_bnd : ∀ r : Fin R, regsC r < Mbound) :
    let P := compileUProg R (by omega) code hS
    ∃ Δ : ℕ,
      let cfgE := P.stepConfig^[Δ] ⟨⟨basePC, by dsimp [P, compileUProg]; omega⟩, regsC, outC⟩
      cfgE.pc = ⟨nextPC, by dsimp [P, compileUProg]; omega⟩ ∧
      cfgE.out = outC ++ encodeNatPF (regsC ⟨7, by omega⟩) ∧
      cfgE.regs ⟨4, by dsimp [P, compileUProg]; omega⟩ = regsC ⟨4, by omega⟩ + 1 ∧
      (∀ r : Fin R, r.1 ≠ 4 → r.1 ≠ 7 → cfgE.regs r = regsC r) ∧
      ∀ s ≤ Δ, ∀ r : Fin R, (P.stepConfig^[s] ⟨⟨basePC, by dsimp [P, compileUProg]; omega⟩, regsC, outC⟩).regs r < Mbound := by
  intro P
  have hP_regs : P.numRegs = R := rfl
  have hP_states : P.numStates = code.length := rfl
  let rIdx : Fin R := ⟨4, by omega⟩
  let rOne : Fin R := ⟨6, by omega⟩
  let rVal : Fin R := ⟨7, by omega⟩
  let rIdxP : Fin P.numRegs := ⟨4, by rw [hP_regs]; omega⟩
  let rOneP : Fin P.numRegs := ⟨6, by rw [hP_regs]; omega⟩
  let rValP : Fin P.numRegs := ⟨7, by rw [hP_regs]; omega⟩
  let regsP : Fin P.numRegs → ℕ := fun r => regsC ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
  let c0 : ProgConfig P.numRegs P.numStates := ⟨⟨basePC, by rw [hP_states]; omega⟩, regsP, outC⟩
  obtain ⟨Δe, he_pc, he_out, he_pres, he_steps⟩ := lpEmitNatPF (R := R) (by omega) code hS
    basePC (basePC + 7) rVal (by omega) (by omega) hslice_e (regsC rVal) regsP rfl outC
  have he_pc' : (P.stepConfig^[Δe] c0).pc = ⟨basePC + 7, by rw [hP_states]; omega⟩ := he_pc
  have he_out' : (P.stepConfig^[Δe] c0).out = outC ++ encodeNatPF (regsC rVal) := he_out
  have he_pres' : ∀ r : Fin P.numRegs, r ≠ rValP → (P.stepConfig^[Δe] c0).regs r = regsP r := fun r hr =>
    he_pres ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
      (Fin.ne_of_val_ne (by simpa [rValP, rVal] using Fin.val_ne_of_ne hr))
  have he_steps' : ∀ t ≤ Δe,
      (∀ r : Fin P.numRegs, r ≠ rValP → (P.stepConfig^[t] c0).regs r = regsP r) ∧
      (P.stepConfig^[t] c0).regs rValP ≤ regsC rVal := fun t ht =>
    ⟨fun r hr => (he_steps t ht).1 ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
       (Fin.ne_of_val_ne (by simpa [rValP, rVal] using Fin.val_ne_of_ne hr)),
     (he_steps t ht).2⟩
  let c1 := P.stepConfig^[Δe] c0
  have hc1_eq : c1 = ⟨⟨basePC + 7, by rw [hP_states]; omega⟩, c1.regs, outC ++ encodeNatPF (regsC rVal)⟩ :=
    progConfig_eq he_pc' rfl he_out'
  have hi_add : P.instr ⟨basePC + 7, by rw [hP_states]; omega⟩ =
      .add rIdxP rOneP ⟨nextPC, by rw [hP_states]; omega⟩ := by
    change (code[basePC + 7]'(by omega)).toRegInstr code.length hS = _
    rw [hadd]; exact toRegInstr_add hS rfl rfl rfl
  have hne47 : rIdxP ≠ rValP := Fin.ne_of_val_ne (by dsimp [rIdxP, rValP]; omega)
  have hne67 : rOneP ≠ rValP := Fin.ne_of_val_ne (by dsimp [rOneP, rValP]; omega)
  have hc1_idx : c1.regs rIdxP = regsC rIdx := by
    dsimp [c1]; rw [he_pres' rIdxP hne47]
  have hc1_one : c1.regs rOneP = 1 := by
    dsimp [c1]; rw [he_pres' rOneP hne67]; exact hrOne
  have hstep_add : P.stepConfig c1 =
      ⟨⟨nextPC, by rw [hP_states]; omega⟩,
       fun r => if r = rIdxP then regsC rIdx + 1 else c1.regs r,
       outC ++ encodeNatPF (regsC rVal)⟩ := by
    conv_lhs => rw [hc1_eq]
    dsimp [LogspaceProg.stepConfig]; rw [hi_add]; dsimp only
    exact progConfig_eq rfl (funext fun r => by
      by_cases hr : r = rIdxP
      · subst hr; simp only [↓reduceIte, hc1_idx, hc1_one]
      · simp only [if_neg hr]) rfl
  have hc1_bnd : ∀ r : Fin P.numRegs, c1.regs r < Mbound := fun r => by
    have hst := he_steps' Δe le_rfl
    by_cases hr : r = rValP
    · rw [hr]; exact lt_of_le_of_lt hst.2 (hc_bnd rVal)
    · rw [show c1.regs r = (P.stepConfig^[Δe] c0).regs r from rfl, hst.1 r hr]
      exact hc_bnd ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
  refine ⟨Δe + 1, ?_, ?_, ?_, ?_, ?_⟩
  · change (P.stepConfig^[Δe + 1] c0).pc = _
    rw [Function.iterate_succ_apply', show P.stepConfig^[Δe] c0 = c1 from rfl, hstep_add]
  · change (P.stepConfig^[Δe + 1] c0).out = _
    rw [Function.iterate_succ_apply', show P.stepConfig^[Δe] c0 = c1 from rfl, hstep_add]
  · change (P.stepConfig^[Δe + 1] c0).regs rIdxP = _
    rw [Function.iterate_succ_apply', show P.stepConfig^[Δe] c0 = c1 from rfl, hstep_add]
    simp only [↓reduceIte]
    rfl
  · intro r hr4 hr7
    let rP : Fin P.numRegs := ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩
    have hr4P : rP ≠ rIdxP := Fin.ne_of_val_ne (by simpa [rP, rIdxP] using hr4)
    have hr7P : rP ≠ rValP := Fin.ne_of_val_ne (by simpa [rP, rValP] using hr7)
    change (P.stepConfig^[Δe + 1] c0).regs rP = regsC r
    rw [Function.iterate_succ_apply', show P.stepConfig^[Δe] c0 = c1 from rfl, hstep_add]
    dsimp; rw [if_neg hr4P]; exact he_pres' rP hr7P
  · intro s hs r
    let rP : Fin P.numRegs := ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩
    change (P.stepConfig^[s] c0).regs rP < Mbound
    by_cases hsΔ : s ≤ Δe
    · have hst := he_steps' s hsΔ
      by_cases hr : rP = rValP
      · rw [hr]; exact lt_of_le_of_lt hst.2 (hc_bnd rVal)
      · rw [hst.1 rP hr]; exact hc_bnd r
    · have hseq : s = Δe + 1 := by omega
      rw [hseq, Function.iterate_succ_apply', show P.stepConfig^[Δe] c0 = c1 from rfl, hstep_add]
      dsimp; split_ifs
      · exact hIdx_next
      · exact hc1_bnd rP

private def dgSub1Slice (R scratchBase : ℕ) (hSb : 1 < scratchBase)
    (Q : LogspaceProg) (hQ : 2 < Q.numRegs) (hR_q : scratchBase + Q.numRegs ≤ R)
    (code : List (UInstr R)) (rIn rDst : Fin R) (basePC : ℕ)
    (hEnd : basePC + (Q.numRegs + Q.numStates + 1) ≤ code.length) : Prop :=
  ∀ j (hj : j < Q.numRegs + Q.numStates + 1),
    code[basePC + j]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj basePC) hEnd) =
      (lpSub1Code R scratchBase hSb Q hQ hR_q rIn rDst basePC)[j]'(by rw [lpSub1Code_length]; exact hj)

private lemma dgGateLoop {R : ℕ} (hR : 12 ≤ R) (code : List (UInstr R)) (hS : 0 < code.length)
    (Qtag Qarg1 Qarg2 Qdep : LogspaceProg)
    (hQtag : 2 < Qtag.numRegs) (hQarg1 : 2 < Qarg1.numRegs)
    (hQarg2 : 2 < Qarg2.numRegs) (hQdep : 2 < Qdep.numRegs)
    (hRtag : 12 + Qtag.numRegs ≤ R) (hRarg1 : 12 + Qarg1.numRegs ≤ R)
    (hRarg2 : 12 + Qarg2.numRegs ≤ R) (hRdep : 12 + Qdep.numRegs ≤ R)
    (pc8 pc9 pc10 pc11 pc12 pc13 pc14 pc15 : ℕ)
    (hpc8_9 : pc9 = pc8 + 3)
    (hpc9_10 : pc10 = pc9 + (Qtag.numRegs + Qtag.numStates + 1))
    (hpc10_11 : pc11 = pc10 + (Qarg1.numRegs + Qarg1.numStates + 1))
    (hpc11_12 : pc12 = pc11 + (Qarg2.numRegs + Qarg2.numStates + 1))
    (hpc12_13 : pc13 = pc12 + (Qdep.numRegs + Qdep.numStates + 1))
    (hpc13_14 : pc14 = pc13 + 47)
    (hpc14_len : pc14 + 9 ≤ code.length)
    (hpc15_lt : pc15 < code.length)
    (hb8_0 : code[pc8]'(by omega) = .copy ⟨5, by omega⟩ ⟨2, by omega⟩ (pc8 + 1))
    (hb8_1 : code[pc8 + 1]'(by omega) = .sub ⟨5, by omega⟩ ⟨4, by omega⟩ (pc8 + 2))
    (hb8_2 : code[pc8 + 2]'(by omega) = .zeroBranch ⟨5, by omega⟩ pc15 pc9)
    (hb9 : dgSub1Slice R 12 (by decide) Qtag hQtag hRtag code ⟨4, by omega⟩ ⟨8, by omega⟩ pc9 (by omega))
    (hb10 : dgSub1Slice R 12 (by decide) Qarg1 hQarg1 hRarg1 code ⟨4, by omega⟩ ⟨9, by omega⟩ pc10 (by omega))
    (hb11 : dgSub1Slice R 12 (by decide) Qarg2 hQarg2 hRarg2 code ⟨4, by omega⟩ ⟨10, by omega⟩ pc11 (by omega))
    (hb12 : dgSub1Slice R 12 (by decide) Qdep hQdep hRdep code ⟨4, by omega⟩ ⟨11, by omega⟩ pc12 (by omega))
    (hb13 : ∀ j (hj : j < 47),
      code[pc13 + j]'(by omega) = (lpGateDispCode hR pc13 pc14)[j]'(by rw [lpGateDispCode_length]; exact hj))
    (hb14_c : code[pc14]'(by omega) = .copy ⟨7, by omega⟩ ⟨11, by omega⟩ (pc14 + 1))
    (hb14_e : ∀ j (hj : j < 7),
      code[(pc14 + 1) + j]'(by omega) = (lpEmitNatPFCode ⟨7, by omega⟩ (pc14 + 1) (pc14 + 8))[j]'(by simp [hj]))
    (hb14_a : code[pc14 + 8]'(by omega) = .add ⟨4, by omega⟩ ⟨6, by omega⟩ pc8)
    (n ni ng Mbound : ℕ) (h4_M : 4 < Mbound) (hng_lt : ng < Mbound)
    (gate : Fin ng → GateOp ni ng) (depth : Fin ng → ℕ)
    (Ktot Kout_tag Kout_arg1 Kout_arg2 Kout_dep : ℕ)
    (hK_tag : Kout_tag ≤ Ktot) (hK_arg1 : Kout_arg1 ≤ Ktot)
    (hK_arg2 : Kout_arg2 ≤ Ktot) (hK_dep : Kout_dep ≤ Ktot)
    (hM_eq : Mbound = (n + 2) ^ Ktot)
    (hq_tag : ∀ g : Fin ng, ∃ T,
      Qtag.instr (Qtag.runWithArgs n ![g.1] T).pc = .halt ∧
      (Qtag.runWithArgs n ![g.1] T).regs ⟨2, hQtag⟩ = (gate g).tag ∧
      ∀ t ≤ T, ∀ r : Fin Qtag.numRegs, (Qtag.runWithArgs n ![g.1] t).regs r < (n + 2) ^ Kout_tag)
    (hq_arg1 : ∀ g : Fin ng, ∃ T,
      Qarg1.instr (Qarg1.runWithArgs n ![g.1] T).pc = .halt ∧
      (Qarg1.runWithArgs n ![g.1] T).regs ⟨2, hQarg1⟩ = (gate g).arg1 ∧
      ∀ t ≤ T, ∀ r : Fin Qarg1.numRegs, (Qarg1.runWithArgs n ![g.1] t).regs r < (n + 2) ^ Kout_arg1)
    (hq_arg2 : ∀ g : Fin ng, ∃ T,
      Qarg2.instr (Qarg2.runWithArgs n ![g.1] T).pc = .halt ∧
      (Qarg2.runWithArgs n ![g.1] T).regs ⟨2, hQarg2⟩ = (gate g).arg2 ∧
      ∀ t ≤ T, ∀ r : Fin Qarg2.numRegs, (Qarg2.runWithArgs n ![g.1] t).regs r < (n + 2) ^ Kout_arg2)
    (hq_dep : ∀ g : Fin ng, ∃ T,
      Qdep.instr (Qdep.runWithArgs n ![g.1] T).pc = .halt ∧
      (Qdep.runWithArgs n ![g.1] T).regs ⟨2, hQdep⟩ = depth g ∧
      ∀ t ≤ T, ∀ r : Fin Qdep.numRegs, (Qdep.runWithArgs n ![g.1] t).regs r < (n + 2) ^ Kout_dep) :
    let P := compileUProg R (by omega) code hS
    ∀ (d g : ℕ) (hg : g ≤ ng) (_hd : d = ng - g) (regs : Fin R → ℕ)
      (_hrN : regs ⟨0, by omega⟩ = n)
      (hrNG : regs ⟨2, by omega⟩ = ng)
      (hrIdx : regs ⟨4, by omega⟩ = g)
      (_hrOne : regs ⟨6, by omega⟩ = 1)
      (_hbnd : ∀ r : Fin R, regs r < Mbound)
      (out : List Bool),
      ∃ Δ : ℕ,
        let cfgE := P.stepConfig^[Δ] ⟨⟨pc8, by dsimp [P, compileUProg]; omega⟩, regs, out⟩
        cfgE.pc = ⟨pc15, by dsimp [P, compileUProg]; omega⟩ ∧
        cfgE.out = out ++ ((List.finRange (ng - g)).flatMap fun j =>
          encodeGateOp (gate ⟨g + j.1, by omega⟩) ++ encodeNatPF (depth ⟨g + j.1, by omega⟩)) ∧
        (∀ r : Fin R, r.1 ≤ 3 ∨ r.1 = 6 → cfgE.regs r = regs r) ∧
        ∀ s ≤ Δ, ∀ r : Fin R, (P.stepConfig^[s] ⟨⟨pc8, by dsimp [P, compileUProg]; omega⟩, regs, out⟩).regs r < Mbound := by
  intro P d
  have hP_regs : P.numRegs = R := rfl
  have hP_states : P.numStates = code.length := rfl
  let rNG : Fin P.numRegs := ⟨2, by rw [hP_regs]; omega⟩
  let rIdx : Fin P.numRegs := ⟨4, by rw [hP_regs]; omega⟩
  let rCmp : Fin P.numRegs := ⟨5, by rw [hP_regs]; omega⟩
  have hb8_common : ∀ (gVal : ℕ) (regs : Fin R → ℕ) (out : List Bool)
      (hrNG : regs ⟨2, by omega⟩ = ng) (hrIdx : regs ⟨4, by omega⟩ = gVal)
      (hbnd : ∀ r : Fin R, regs r < Mbound),
      let c0 : ProgConfig P.numRegs P.numStates := ⟨⟨pc8, by rw [hP_states]; omega⟩, fun r => regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩, out⟩
      let regsB : Fin R → ℕ := fun r => if r.1 = 5 then ng - gVal else regs r
      (P.stepConfig^[3] c0).pc = ⟨if ng - gVal = 0 then pc15 else pc9, by split_ifs <;> (rw [hP_states]; omega)⟩ ∧
      (P.stepConfig^[3] c0).out = out ∧
      (∀ r : Fin R, (P.stepConfig^[3] c0).regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩ = regsB r) ∧
      ∀ s ≤ 3, ∀ r : Fin R, (P.stepConfig^[s] c0).regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩ < Mbound := by
    intro gVal regs out hrNG hrIdx hbnd
    let regsP : Fin P.numRegs → ℕ := fun r => regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
    let c0 : ProgConfig P.numRegs P.numStates := ⟨⟨pc8, by rw [hP_states]; omega⟩, regsP, out⟩
    have hi0 : P.instr ⟨pc8, by rw [hP_states]; omega⟩ = .copy rCmp rNG ⟨pc8 + 1, by rw [hP_states]; omega⟩ := by
      change (code[pc8]'(by omega)).toRegInstr code.length hS = _; rw [hb8_0]; exact toRegInstr_copy hS rfl rfl rfl
    have hi1 : P.instr ⟨pc8 + 1, by rw [hP_states]; omega⟩ = .sub rCmp rIdx ⟨pc8 + 2, by rw [hP_states]; omega⟩ := by
      change (code[pc8 + 1]'(by omega)).toRegInstr code.length hS = _; rw [hb8_1]; exact toRegInstr_sub hS rfl rfl rfl
    have hi2 : P.instr ⟨pc8 + 2, by rw [hP_states]; omega⟩ =
        .zeroBranch rCmp ⟨pc15, by rw [hP_states]; omega⟩ ⟨pc9, by rw [hP_states]; omega⟩ := by
      change (code[pc8 + 2]'(by omega)).toRegInstr code.length hS = _; rw [hb8_2]; exact toRegInstr_zeroBranch hS rfl rfl rfl
    let r1fn : Fin P.numRegs → ℕ := fun r => if r = rCmp then ng else regsP r
    let r2fn : Fin P.numRegs → ℕ := fun r => if r = rCmp then ng - gVal else regsP r
    have hne_45 : rIdx ≠ rCmp := Fin.ne_of_val_ne (by dsimp [rIdx, rCmp]; omega)
    have h1 : P.stepConfig^[1] c0 = ⟨⟨pc8 + 1, by rw [hP_states]; omega⟩, r1fn, out⟩ := by
      rw [Function.iterate_one]; dsimp [LogspaceProg.stepConfig, c0]; rw [hi0]; dsimp only
      exact progConfig_eq rfl (funext fun r => by
        by_cases hr : r = rCmp
        · subst hr; dsimp [r1fn, regsP]; exact hrNG
        · dsimp [r1fn]; rw [if_neg hr, if_neg hr]) rfl
    have h2 : P.stepConfig^[2] c0 = ⟨⟨pc8 + 2, by rw [hP_states]; omega⟩, r2fn, out⟩ := by
      rw [Function.iterate_succ_apply', h1]; dsimp [LogspaceProg.stepConfig]; rw [hi1]; dsimp only
      exact progConfig_eq rfl (funext fun r => by
        by_cases hr : r = rCmp
        · subst hr
          have h4 : (⟨rIdx.1, Nat.lt_of_lt_of_eq rIdx.2 hP_regs⟩ : Fin R) = ⟨4, by omega⟩ := rfl
          dsimp [r2fn, r1fn, regsP]; rw [if_neg hne_45, h4, hrIdx]
        · dsimp [r2fn, r1fn]; simp [if_neg hr]) rfl
    have hr2_cmp : r2fn rCmp = ng - gVal := by dsimp [r2fn]
    have h3 : P.stepConfig^[3] c0 =
        ⟨⟨if ng - gVal = 0 then pc15 else pc9, by split_ifs <;> (rw [hP_states]; omega)⟩, r2fn, out⟩ := by
      rw [Function.iterate_succ_apply', h2]; dsimp [LogspaceProg.stepConfig]; rw [hi2]; dsimp only
      simp only [hr2_cmp]; split_ifs <;> rfl
    refine ⟨by rw [h3], by rw [h3], fun r => by
      rw [h3]; dsimp [r2fn, regsP]
      by_cases h5 : r.1 = 5
      · have hP : (⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩ : Fin P.numRegs) = rCmp := Fin.ext h5
        rw [if_pos h5, if_pos hP]
      · have hP : (⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩ : Fin P.numRegs) ≠ rCmp := Fin.ne_of_val_ne h5
        rw [if_neg h5, if_neg hP], ?_⟩
    intro s hs r
    have hbr1 : ∀ x : Fin R, r1fn ⟨x.1, Nat.lt_of_lt_of_eq x.2 hP_regs.symm⟩ < Mbound := fun x => by
      dsimp [r1fn, regsP]; split_ifs; exact hng_lt; exact hbnd x
    have hbr2 : ∀ x : Fin R, r2fn ⟨x.1, Nat.lt_of_lt_of_eq x.2 hP_regs.symm⟩ < Mbound := fun x => by
      dsimp [r2fn, regsP]; split_ifs; exact lt_of_le_of_lt (Nat.sub_le _ _) hng_lt; exact hbnd x
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl
    · exact hbnd r
    · rw [h1]; exact hbr1 r
    · rw [h2]; exact hbr2 r
    · rw [h3]; exact hbr2 r
  induction d with
  | zero =>
    intro g hg hd regs hrN hrNG hrIdx hrOne hbnd out
    have hsub0 : ng - g = 0 := by omega
    let c0 : ProgConfig P.numRegs P.numStates := ⟨⟨pc8, by rw [hP_states]; omega⟩, fun r => regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩, out⟩
    have hb := hb8_common g regs out hrNG hrIdx hbnd
    refine ⟨3, ?_, ?_, ?_, ?_⟩
    · change (P.stepConfig^[3] c0).pc = _; rw [hb.1]; simp [hsub0]
    · change (P.stepConfig^[3] c0).out = _
      rw [hb.2.1, List.flatMap_eq_nil_iff.mpr (fun x _ => absurd x.2 (by omega)), List.append_nil]
    · intro r hr
      change (P.stepConfig^[3] c0).regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩ = regs r
      rw [hb.2.2.1 r]; dsimp; rw [if_neg (by rcases hr with h | h <;> omega)]
    · intro s hs r; exact hb.2.2.2 s hs r
  | succ d' ih =>
    intro g hg hd regs hrN hrNG hrIdx hrOne hbnd out
    have hg_lt : g < ng := by omega
    let gFin : Fin ng := ⟨g, hg_lt⟩
    let c0 : ProgConfig P.numRegs P.numStates := ⟨⟨pc8, by rw [hP_states]; omega⟩, fun r => regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩, out⟩
    have hb8 := hb8_common g regs out hrNG hrIdx hbnd
    let regsB : Fin R → ℕ := fun r => if r.1 = 5 then ng - g else regs r
    have hsub_ne : ng - g ≠ 0 := by omega
    have hb8_pc : (P.stepConfig^[3] c0).pc = ⟨pc9, by rw [hP_states]; omega⟩ := by rw [hb8.1]; simp [hsub_ne]
    have hcfgB : P.stepConfig^[3] c0 = ⟨⟨pc9, by rw [hP_states]; omega⟩, regsB, out⟩ :=
      progConfig_eq hb8_pc (funext fun r => hb8.2.2.1 ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩) hb8.2.1
    have hbB : ∀ r : Fin R, regsB r < Mbound := fun r => by
      dsimp [regsB]; split_ifs; exact lt_of_le_of_lt (Nat.sub_le _ _) hng_lt; exact hbnd r
    -- b9: Qtag
    obtain ⟨Ttag, ht_halt, ht_reg, ht_bnd⟩ := hq_tag gFin
    have hB9 := lpRunSub1 (R := R) (scratchBase := 12) (by decide) Qtag hQtag hRtag code hS
      ⟨4, by omega⟩ ⟨8, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) pc9 (by omega) hb9 n g Kout_tag Ktot Ttag hK_tag
      ht_halt ht_bnd regsB (by dsimp [regsB]; exact hrN)
      (by dsimp [regsB]; exact hrIdx) (hM_eq ▸ hbB) out
    obtain ⟨Δ9, h9_pc, h9_out, h9_dst, h9_pres, h9_bnd, h9_steps⟩ := hB9
    let cfg9 := P.stepConfig^[Δ9] ⟨⟨pc9, by rw [hP_states]; omega⟩, regsB, out⟩
    let regs9 : Fin R → ℕ := fun r => cfg9.regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩
    have hcfg9 : cfg9 = ⟨⟨pc10, by rw [hP_states]; omega⟩, regs9, out⟩ :=
      progConfig_eq (Fin.ext ((congrArg Fin.val h9_pc).trans hpc9_10.symm))
        (funext fun r => congrArg cfg9.regs (Fin.ext rfl)) h9_out
    have h9_pres_lt12 : ∀ r : Fin R, r.1 < 12 → r.1 ≠ 8 → regs9 r = regsB r := fun r hr hne =>
      h9_pres r hr (Fin.ne_of_val_ne (by simpa using hne))
    -- b10: Qarg1
    obtain ⟨Ta1, ha1_halt, ha1_reg, ha1_bnd⟩ := hq_arg1 gFin
    have hB10 := lpRunSub1 (R := R) (scratchBase := 12) (by decide) Qarg1 hQarg1 hRarg1 code hS
      ⟨4, by omega⟩ ⟨9, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) pc10 (by omega) hb10 n g Kout_arg1 Ktot Ta1 hK_arg1
      ha1_halt ha1_bnd regs9
      (by rw [h9_pres_lt12 ⟨0, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]; dsimp [regsB]; exact hrN)
      (by rw [h9_pres_lt12 ⟨4, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]; dsimp [regsB]; exact hrIdx)
      (hM_eq ▸ h9_bnd) out
    obtain ⟨Δ10, h10_pc, h10_out, h10_dst, h10_pres, h10_bnd, h10_steps⟩ := hB10
    let cfg10 := P.stepConfig^[Δ10] ⟨⟨pc10, by rw [hP_states]; omega⟩, regs9, out⟩
    let regs10 : Fin R → ℕ := fun r => cfg10.regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩
    have hcfg10 : cfg10 = ⟨⟨pc11, by rw [hP_states]; omega⟩, regs10, out⟩ :=
      progConfig_eq (Fin.ext ((congrArg Fin.val h10_pc).trans hpc10_11.symm))
        (funext fun r => congrArg cfg10.regs (Fin.ext rfl)) h10_out
    have h10_pres_lt12 : ∀ r : Fin R, r.1 < 12 → r.1 ≠ 9 → regs10 r = regs9 r := fun r hr hne =>
      h10_pres r hr (Fin.ne_of_val_ne (by simpa using hne))
    -- b11: Qarg2
    obtain ⟨Ta2, ha2_halt, ha2_reg, ha2_bnd⟩ := hq_arg2 gFin
    have hB11 := lpRunSub1 (R := R) (scratchBase := 12) (by decide) Qarg2 hQarg2 hRarg2 code hS
      ⟨4, by omega⟩ ⟨10, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) pc11 (by omega) hb11 n g Kout_arg2 Ktot Ta2 hK_arg2
      ha2_halt ha2_bnd regs10
      (by rw [h10_pres_lt12 ⟨0, by omega⟩ (by dsimp only; omega) (by dsimp only; omega),
              h9_pres_lt12 ⟨0, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
          dsimp [regsB]; exact hrN)
      (by rw [h10_pres_lt12 ⟨4, by omega⟩ (by dsimp only; omega) (by dsimp only; omega),
              h9_pres_lt12 ⟨4, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
          dsimp [regsB]; exact hrIdx)
      (hM_eq ▸ h10_bnd) out
    obtain ⟨Δ11, h11_pc, h11_out, h11_dst, h11_pres, h11_bnd, h11_steps⟩ := hB11
    let cfg11 := P.stepConfig^[Δ11] ⟨⟨pc11, by rw [hP_states]; omega⟩, regs10, out⟩
    let regs11 : Fin R → ℕ := fun r => cfg11.regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩
    have hcfg11 : cfg11 = ⟨⟨pc12, by rw [hP_states]; omega⟩, regs11, out⟩ :=
      progConfig_eq (Fin.ext ((congrArg Fin.val h11_pc).trans hpc11_12.symm))
        (funext fun r => congrArg cfg11.regs (Fin.ext rfl)) h11_out
    have h11_pres_lt12 : ∀ r : Fin R, r.1 < 12 → r.1 ≠ 10 → regs11 r = regs10 r := fun r hr hne =>
      h11_pres r hr (Fin.ne_of_val_ne (by simpa using hne))
    -- b12: Qdep
    obtain ⟨Td, hd_halt, hd_reg, hd_bnd⟩ := hq_dep gFin
    have hB12 := lpRunSub1 (R := R) (scratchBase := 12) (by decide) Qdep hQdep hRdep code hS
      ⟨4, by omega⟩ ⟨11, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) pc12 (by omega) hb12 n g Kout_dep Ktot Td hK_dep
      hd_halt hd_bnd regs11
      (by rw [h11_pres_lt12 ⟨0, by omega⟩ (by dsimp only; omega) (by dsimp only; omega),
              h10_pres_lt12 ⟨0, by omega⟩ (by dsimp only; omega) (by dsimp only; omega),
              h9_pres_lt12 ⟨0, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
          dsimp [regsB]; exact hrN)
      (by rw [h11_pres_lt12 ⟨4, by omega⟩ (by dsimp only; omega) (by dsimp only; omega),
              h10_pres_lt12 ⟨4, by omega⟩ (by dsimp only; omega) (by dsimp only; omega),
              h9_pres_lt12 ⟨4, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
          dsimp [regsB]; exact hrIdx)
      (hM_eq ▸ h11_bnd) out
    obtain ⟨Δ12, h12_pc, h12_out, h12_dst, h12_pres, h12_bnd, h12_steps⟩ := hB12
    let cfg12 := P.stepConfig^[Δ12] ⟨⟨pc12, by rw [hP_states]; omega⟩, regs11, out⟩
    let regs12 : Fin R → ℕ := fun r => cfg12.regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩
    have hcfg12 : cfg12 = ⟨⟨pc13, by rw [hP_states]; omega⟩, regs12, out⟩ :=
      progConfig_eq (Fin.ext ((congrArg Fin.val h12_pc).trans hpc12_13.symm))
        (funext fun r => congrArg cfg12.regs (Fin.ext rfl)) h12_out
    have h12_pres_lt12 : ∀ r : Fin R, r.1 < 12 → r.1 ≠ 11 → regs12 r = regs11 r := fun r hr hne =>
      h12_pres r hr (Fin.ne_of_val_ne (by simpa using hne))
    have hr12_pres : ∀ r : Fin R, r.1 ≤ 6 → r.1 ≠ 5 → regs12 r = regs r := fun r hr h5 => by
      rw [h12_pres_lt12 r (by omega) (by omega), h11_pres_lt12 r (by omega) (by omega),
          h10_pres_lt12 r (by omega) (by omega), h9_pres_lt12 r (by omega) (by omega)]
      dsimp [regsB]; rw [if_neg h5]
    -- b13: lpGateDisp
    have hB13 := lpGateDisp hR code hS pc13 pc14 (by omega) (by omega) hb13 (gate gFin) regs12 Mbound h4_M
      (by rw [hr12_pres ⟨6, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]; exact hrOne)
      (by rw [h12_pres_lt12 ⟨8, by omega⟩ (by dsimp only; omega) (by dsimp only; omega),
              h11_pres_lt12 ⟨8, by omega⟩ (by dsimp only; omega) (by dsimp only; omega),
              h10_pres_lt12 ⟨8, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
          exact h9_dst.trans ht_reg)
      (by rw [h12_pres_lt12 ⟨9, by omega⟩ (by dsimp only; omega) (by dsimp only; omega),
              h11_pres_lt12 ⟨9, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
          exact h10_dst.trans ha1_reg)
      (by rw [h12_pres_lt12 ⟨10, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
          exact h11_dst.trans ha2_reg)
      (hM_eq ▸ h12_bnd) out
    obtain ⟨Δ13, h13_pc, h13_out, h13_pres, h13_steps⟩ := hB13
    let cfg13 := P.stepConfig^[Δ13] ⟨⟨pc13, by rw [hP_states]; omega⟩, regs12, out⟩
    let regs13 : Fin R → ℕ := fun r => cfg13.regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩
    have hcfg13 : cfg13 = ⟨⟨pc14, by rw [hP_states]; omega⟩, regs13, out ++ encodeGateOp (gate gFin)⟩ :=
      progConfig_eq h13_pc (funext fun r => congrArg cfg13.regs (Fin.ext rfl)) h13_out
    have hr13_pres : ∀ r : Fin R, r.1 ≠ 5 → r.1 ≠ 7 → regs13 r = regs12 r := fun r h5 h7 =>
      h13_pres r (Fin.ne_of_val_ne h5) (Fin.ne_of_val_ne h7)
    -- b14: emit depth & add rIdx rOne pc8
    have hb13_bnd : ∀ r : Fin R, regs13 r < Mbound := fun r => by
      have := h13_steps Δ13 le_rfl r; exact this
    obtain ⟨Δ14c, h14c_pc, h14c_out, h14c_pres, h14c_steps⟩ :=
      dgEmitCopy hR code hS pc14 (pc14 + 8) ⟨11, by omega⟩ (by dsimp only; omega) (by omega) (by omega)
        hb14_c hb14_e regs13 (out ++ encodeGateOp (gate gFin)) Mbound hb13_bnd
    let cfg14a := P.stepConfig^[Δ14c] ⟨⟨pc14, by rw [hP_states]; omega⟩, regs13, out ++ encodeGateOp (gate gFin)⟩
    let regs14a : Fin R → ℕ := fun r => cfg14a.regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩
    have hr14a_depth : regs13 ⟨11, by omega⟩ = depth gFin := by
      rw [hr13_pres ⟨11, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
      exact h12_dst.trans hd_reg
    have hcfg14a : cfg14a = ⟨⟨pc14 + 8, by rw [hP_states]; omega⟩, regs14a,
        out ++ (encodeGateOp (gate gFin) ++ encodeNatPF (depth gFin))⟩ :=
      progConfig_eq h14c_pc (funext fun r => congrArg cfg14a.regs (Fin.ext rfl))
        (by rw [h14c_out, hr14a_depth, List.append_assoc])
    have hi14_add : P.instr ⟨pc14 + 8, by rw [hP_states]; omega⟩ =
        .add ⟨4, by rw [hP_regs]; omega⟩ ⟨6, by rw [hP_regs]; omega⟩ ⟨pc8, by rw [hP_states]; omega⟩ := by
      change (code[pc14 + 8]'(by omega)).toRegInstr code.length hS = _; rw [hb14_a]; exact toRegInstr_add hS rfl rfl rfl
    let regs14 : Fin R → ℕ := fun r => if r.1 = 4 then g + 1 else regs14a r
    have hr14a_pres : ∀ r : Fin R, r.1 ≠ 7 → regs14a r = regs13 r := fun r h7 => h14c_pres r h7
    have h14a_idx : regs14a ⟨4, by omega⟩ = g := by
      rw [hr14a_pres ⟨4, by omega⟩ (by dsimp only; omega),
          hr13_pres ⟨4, by omega⟩ (by dsimp only; omega) (by dsimp only; omega),
          hr12_pres ⟨4, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
      exact hrIdx
    have h14a_one : regs14a ⟨6, by omega⟩ = 1 := by
      rw [hr14a_pres ⟨6, by omega⟩ (by dsimp only; omega),
          hr13_pres ⟨6, by omega⟩ (by dsimp only; omega) (by dsimp only; omega),
          hr12_pres ⟨6, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
      exact hrOne
    have hstep14 : P.stepConfig cfg14a =
        ⟨⟨pc8, by rw [hP_states]; omega⟩, regs14, out ++ (encodeGateOp (gate gFin) ++ encodeNatPF (depth gFin))⟩ := by
      conv_lhs => rw [hcfg14a]
      dsimp [LogspaceProg.stepConfig]; rw [hi14_add]; dsimp only
      exact progConfig_eq rfl (funext fun r => by
        by_cases hr : r.1 = 4
        · have hrP : r = ⟨4, by rw [hP_regs]; omega⟩ := Fin.ext hr
          rw [hrP]; dsimp [regs14]
          exact congrArg₂ (· + ·) ((congrArg regs14a (Fin.ext rfl)).trans h14a_idx)
            ((congrArg regs14a (Fin.ext rfl)).trans h14a_one)
        · have hrP : r ≠ ⟨4, by rw [hP_regs]; omega⟩ := Fin.ne_of_val_ne hr
          dsimp [regs14]; rw [if_neg hrP, if_neg hr]) rfl
    have hb14_bnd : ∀ r : Fin R, regs14 r < Mbound := fun r => by
      dsimp [regs14]; split_ifs
      · omega
      · exact h14c_steps Δ14c le_rfl r
    have hr14_pres : ∀ r : Fin R, r.1 ≤ 3 ∨ r.1 = 6 → regs14 r = regs r := fun r hr => by
      dsimp [regs14]; rw [if_neg (by rcases hr with h | h <;> omega)]
      rw [hr14a_pres r (by rcases hr with h | h <;> omega)]
      rw [hr13_pres r (by rcases hr with h | h <;> omega) (by rcases hr with h | h <;> omega)]
      exact hr12_pres r (by rcases hr with h | h <;> omega) (by rcases hr with h | h <;> omega)
    -- Apply IH at g + 1
    obtain ⟨Δrest, hr_pc, hr_out, hr_pres, hr_steps⟩ := ih (g + 1) (by omega) (by omega) regs14
      ((hr14_pres ⟨0, by omega⟩ (Or.inl (by dsimp only; omega))).trans hrN)
      ((hr14_pres ⟨2, by omega⟩ (Or.inl (by dsimp only; omega))).trans hrNG)
      (by dsimp [regs14])
      ((hr14_pres ⟨6, by omega⟩ (Or.inr rfl)).trans hrOne)
      hb14_bnd (out ++ (encodeGateOp (gate gFin) ++ encodeNatPF (depth gFin)))
    -- Sum total steps Δ = 3 + Δ9 + Δ10 + Δ11 + Δ12 + Δ13 + Δ14c + 1 + Δrest
    let t9 := 3 + Δ9
    let t10 := t9 + Δ10
    let t11 := t10 + Δ11
    let t12 := t11 + Δ12
    let t13 := t12 + Δ13
    let t14a := t13 + Δ14c
    let Δpre := t14a + 1
    have hm9 : P.stepConfig^[t9] c0 = cfg9 := by dsimp [t9]; rw [lpProg_step_add, hcfgB]
    have hm10 : P.stepConfig^[t10] c0 = cfg10 := by dsimp [t10]; rw [lpProg_step_add, hm9, hcfg9]
    have hm11 : P.stepConfig^[t11] c0 = cfg11 := by dsimp [t11]; rw [lpProg_step_add, hm10, hcfg10]
    have hm12 : P.stepConfig^[t12] c0 = cfg12 := by dsimp [t12]; rw [lpProg_step_add, hm11, hcfg11]
    have hm13 : P.stepConfig^[t13] c0 = cfg13 := by dsimp [t13]; rw [lpProg_step_add, hm12, hcfg12]
    have hm14a : P.stepConfig^[t14a] c0 = cfg14a := by dsimp [t14a]; rw [lpProg_step_add, hm13, hcfg13]
    have hpre_eq : P.stepConfig^[Δpre] c0 =
        ⟨⟨pc8, by rw [hP_states]; omega⟩, regs14, out ++ (encodeGateOp (gate gFin) ++ encodeNatPF (depth gFin))⟩ := by
      change P.stepConfig^[t14a + 1] c0 = _
      rw [lpProg_step_add, hm14a, Function.iterate_one]; exact hstep14
    refine ⟨Δpre + Δrest, ?_, ?_, ?_, ?_⟩
    · change (P.stepConfig^[Δpre + Δrest] c0).pc = _; rw [lpProg_step_add, hpre_eq]; exact hr_pc
    · change (P.stepConfig^[Δpre + Δrest] c0).out = _
      rw [lpProg_step_add, hpre_eq, hr_out, List.append_assoc]
      congr 1
      exact (finRange_flatMap_drop ng (fun x => encodeGateOp (gate x) ++ encodeNatPF (depth x)) g hg_lt).symm
    · intro r hr
      change (P.stepConfig^[Δpre + Δrest] c0).regs r = regs r
      rw [lpProg_step_add, hpre_eq]; exact (hr_pres r hr).trans (hr14_pres r hr)
    · intro s hs r
      change (P.stepConfig^[s] c0).regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩ < Mbound
      by_cases hs3 : s ≤ 3
      · exact hb8.2.2.2 s hs3 r
      · by_cases hs9 : s ≤ t9
        · rw [show s = 3 + (s - 3) from by omega, lpProg_step_add, hcfgB]
          exact hM_eq ▸ (h9_steps (s - 3) (by omega)).2 r
        · by_cases hs10 : s ≤ t10
          · rw [show s = t9 + (s - t9) from by omega, lpProg_step_add, hm9, hcfg9]
            exact hM_eq ▸ (h10_steps (s - t9) (by omega)).2 r
          · by_cases hs11 : s ≤ t11
            · rw [show s = t10 + (s - t10) from by omega, lpProg_step_add, hm10, hcfg10]
              exact hM_eq ▸ (h11_steps (s - t10) (by omega)).2 r
            · by_cases hs12 : s ≤ t12
              · rw [show s = t11 + (s - t11) from by omega, lpProg_step_add, hm11, hcfg11]
                exact hM_eq ▸ (h12_steps (s - t11) (by omega)).2 r
              · by_cases hs13 : s ≤ t13
                · rw [show s = t12 + (s - t12) from by omega, lpProg_step_add, hm12, hcfg12]
                  exact h13_steps (s - t12) (by omega) r
                · by_cases hs14c : s ≤ t14a
                  · rw [show s = t13 + (s - t13) from by omega, lpProg_step_add, hm13, hcfg13]
                    exact h14c_steps (s - t13) (by omega) r
                  · rw [show s = Δpre + (s - Δpre) from by omega, lpProg_step_add, hpre_eq]
                    exact hr_steps (s - Δpre) (by omega) r

private lemma dgOutLoop {R : ℕ} (hR : 12 ≤ R) (code : List (UInstr R)) (hS : 0 < code.length)
    (Qog : LogspaceProg) (hQog : 2 < Qog.numRegs) (hRog : 12 + Qog.numRegs ≤ R)
    (pc16 pc17 pc18 pc19 : ℕ)
    (hpc16_17 : pc17 = pc16 + 3)
    (hpc17_18 : pc18 = pc17 + (Qog.numRegs + Qog.numStates + 1))
    (hpc18_len : pc18 + 8 ≤ code.length)
    (hpc19_lt : pc19 < code.length)
    (hb16_0 : code[pc16]'(by omega) = .copy ⟨5, by omega⟩ ⟨3, by omega⟩ (pc16 + 1))
    (hb16_1 : code[pc16 + 1]'(by omega) = .sub ⟨5, by omega⟩ ⟨4, by omega⟩ (pc16 + 2))
    (hb16_2 : code[pc16 + 2]'(by omega) = .zeroBranch ⟨5, by omega⟩ pc19 pc17)
    (hb17 : ∀ j (hj : j < Qog.numRegs + Qog.numStates + 1),
      code[pc17 + j]'(by omega) = (lpSub1Code R 12 (by decide) Qog hQog hRog ⟨4, by omega⟩ ⟨7, by omega⟩ pc17)[j]'(by rw [lpSub1Code_length]; exact hj))
    (hb18_e : ∀ j (hj : j < 7),
      code[pc18 + j]'(by omega) = (lpEmitNatPFCode ⟨7, by omega⟩ pc18 (pc18 + 7))[j]'(by simp [hj]))
    (hb18_a : code[pc18 + 7]'(by omega) = .add ⟨4, by omega⟩ ⟨6, by omega⟩ pc16)
    (n no Mbound : ℕ) (hno_lt : no < Mbound)
    (og : Fin no → ℕ)
    (Ktot Kout_og : ℕ) (hK_og : Kout_og ≤ Ktot) (hM_eq : Mbound = (n + 2) ^ Ktot)
    (hq_og : ∀ o : Fin no, ∃ T,
      Qog.instr (Qog.runWithArgs n ![o.1] T).pc = .halt ∧
      (Qog.runWithArgs n ![o.1] T).regs ⟨2, hQog⟩ = og o ∧
      ∀ t ≤ T, ∀ r : Fin Qog.numRegs, (Qog.runWithArgs n ![o.1] t).regs r < (n + 2) ^ Kout_og) :
    let P := compileUProg R (by omega) code hS
    ∀ (d o : ℕ) (ho : o ≤ no) (_hd : d = no - o) (regs : Fin R → ℕ)
      (_hrN : regs ⟨0, by omega⟩ = n)
      (hrNO : regs ⟨3, by omega⟩ = no)
      (hrIdx : regs ⟨4, by omega⟩ = o)
      (_hrOne : regs ⟨6, by omega⟩ = 1)
      (_hbnd : ∀ r : Fin R, regs r < Mbound)
      (out : List Bool),
      ∃ Δ : ℕ,
        let cfgE := P.stepConfig^[Δ] ⟨⟨pc16, by dsimp [P, compileUProg]; omega⟩, regs, out⟩
        cfgE.pc = ⟨pc19, by dsimp [P, compileUProg]; omega⟩ ∧
        cfgE.out = out ++ ((List.finRange (no - o)).flatMap fun j => encodeNatPF (og ⟨o + j.1, by omega⟩)) ∧
        ∀ s ≤ Δ, ∀ r : Fin R, (P.stepConfig^[s] ⟨⟨pc16, by dsimp [P, compileUProg]; omega⟩, regs, out⟩).regs r < Mbound := by
  intro P d
  have hP_regs : P.numRegs = R := rfl
  have hP_states : P.numStates = code.length := rfl
  let rNO : Fin P.numRegs := ⟨3, by rw [hP_regs]; omega⟩
  let rIdx : Fin P.numRegs := ⟨4, by rw [hP_regs]; omega⟩
  let rCmp : Fin P.numRegs := ⟨5, by rw [hP_regs]; omega⟩
  have hb16_common : ∀ (oVal : ℕ) (regs : Fin R → ℕ) (out : List Bool)
      (hrNO : regs ⟨3, by omega⟩ = no) (hrIdx : regs ⟨4, by omega⟩ = oVal)
      (hbnd : ∀ r : Fin R, regs r < Mbound),
      let c0 : ProgConfig P.numRegs P.numStates := ⟨⟨pc16, by rw [hP_states]; omega⟩, fun r => regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩, out⟩
      let regsB : Fin R → ℕ := fun r => if r.1 = 5 then no - oVal else regs r
      (P.stepConfig^[3] c0).pc = ⟨if no - oVal = 0 then pc19 else pc17, by split_ifs <;> (rw [hP_states]; omega)⟩ ∧
      (P.stepConfig^[3] c0).out = out ∧
      (∀ r : Fin R, (P.stepConfig^[3] c0).regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩ = regsB r) ∧
      ∀ s ≤ 3, ∀ r : Fin R, (P.stepConfig^[s] c0).regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩ < Mbound := by
    intro oVal regs out hrNO hrIdx hbnd
    let regsP : Fin P.numRegs → ℕ := fun r => regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
    let c0 : ProgConfig P.numRegs P.numStates := ⟨⟨pc16, by rw [hP_states]; omega⟩, regsP, out⟩
    have hi0 : P.instr ⟨pc16, by rw [hP_states]; omega⟩ = .copy rCmp rNO ⟨pc16 + 1, by rw [hP_states]; omega⟩ := by
      change (code[pc16]'(by omega)).toRegInstr code.length hS = _; rw [hb16_0]; exact toRegInstr_copy hS rfl rfl rfl
    have hi1 : P.instr ⟨pc16 + 1, by rw [hP_states]; omega⟩ = .sub rCmp rIdx ⟨pc16 + 2, by rw [hP_states]; omega⟩ := by
      change (code[pc16 + 1]'(by omega)).toRegInstr code.length hS = _; rw [hb16_1]; exact toRegInstr_sub hS rfl rfl rfl
    have hi2 : P.instr ⟨pc16 + 2, by rw [hP_states]; omega⟩ =
        .zeroBranch rCmp ⟨pc19, by rw [hP_states]; omega⟩ ⟨pc17, by rw [hP_states]; omega⟩ := by
      change (code[pc16 + 2]'(by omega)).toRegInstr code.length hS = _; rw [hb16_2]; exact toRegInstr_zeroBranch hS rfl rfl rfl
    let r1fn : Fin P.numRegs → ℕ := fun r => if r = rCmp then no else regsP r
    let r2fn : Fin P.numRegs → ℕ := fun r => if r = rCmp then no - oVal else regsP r
    have hne_45 : rIdx ≠ rCmp := Fin.ne_of_val_ne (by dsimp [rIdx, rCmp]; omega)
    have h1 : P.stepConfig^[1] c0 = ⟨⟨pc16 + 1, by rw [hP_states]; omega⟩, r1fn, out⟩ := by
      rw [Function.iterate_one]; dsimp [LogspaceProg.stepConfig, c0]; rw [hi0]; dsimp only
      exact progConfig_eq rfl (funext fun r => by
        by_cases hr : r = rCmp
        · subst hr; dsimp [r1fn, regsP]; exact hrNO
        · dsimp [r1fn]; rw [if_neg hr, if_neg hr]) rfl
    have h2 : P.stepConfig^[2] c0 = ⟨⟨pc16 + 2, by rw [hP_states]; omega⟩, r2fn, out⟩ := by
      rw [Function.iterate_succ_apply', h1]; dsimp [LogspaceProg.stepConfig]; rw [hi1]; dsimp only
      exact progConfig_eq rfl (funext fun r => by
        by_cases hr : r = rCmp
        · subst hr
          have h4 : (⟨rIdx.1, Nat.lt_of_lt_of_eq rIdx.2 hP_regs⟩ : Fin R) = ⟨4, by omega⟩ := rfl
          dsimp [r2fn, r1fn, regsP]; rw [if_neg hne_45, h4, hrIdx]
        · dsimp [r2fn, r1fn]; simp [if_neg hr]) rfl
    have hr2_cmp : r2fn rCmp = no - oVal := by dsimp [r2fn]
    have h3 : P.stepConfig^[3] c0 =
        ⟨⟨if no - oVal = 0 then pc19 else pc17, by split_ifs <;> (rw [hP_states]; omega)⟩, r2fn, out⟩ := by
      rw [Function.iterate_succ_apply', h2]; dsimp [LogspaceProg.stepConfig]; rw [hi2]; dsimp only
      simp only [hr2_cmp]; split_ifs <;> rfl
    refine ⟨by rw [h3], by rw [h3], fun r => by
      rw [h3]; dsimp [r2fn, regsP]
      by_cases h5 : r.1 = 5
      · have hP : (⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩ : Fin P.numRegs) = rCmp := Fin.ext h5
        rw [if_pos h5, if_pos hP]
      · have hP : (⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩ : Fin P.numRegs) ≠ rCmp := Fin.ne_of_val_ne h5
        rw [if_neg h5, if_neg hP], ?_⟩
    intro s hs r
    have hbr1 : ∀ x : Fin R, r1fn ⟨x.1, Nat.lt_of_lt_of_eq x.2 hP_regs.symm⟩ < Mbound := fun x => by
      dsimp [r1fn, regsP]; split_ifs; exact hno_lt; exact hbnd x
    have hbr2 : ∀ x : Fin R, r2fn ⟨x.1, Nat.lt_of_lt_of_eq x.2 hP_regs.symm⟩ < Mbound := fun x => by
      dsimp [r2fn, regsP]; split_ifs; exact lt_of_le_of_lt (Nat.sub_le _ _) hno_lt; exact hbnd x
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl
    · exact hbnd r
    · rw [h1]; exact hbr1 r
    · rw [h2]; exact hbr2 r
    · rw [h3]; exact hbr2 r
  induction d with
  | zero =>
    intro o ho hd regs hrN hrNO hrIdx hrOne hbnd out
    have hsub0 : no - o = 0 := by omega
    let c0 : ProgConfig P.numRegs P.numStates := ⟨⟨pc16, by rw [hP_states]; omega⟩, fun r => regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩, out⟩
    have hb := hb16_common o regs out hrNO hrIdx hbnd
    refine ⟨3, ?_, ?_, ?_⟩
    · change (P.stepConfig^[3] c0).pc = _; rw [hb.1]; simp [hsub0]
    · change (P.stepConfig^[3] c0).out = _
      rw [hb.2.1, List.flatMap_eq_nil_iff.mpr (fun x _ => absurd x.2 (by omega)), List.append_nil]
    · intro s hs r; exact hb.2.2.2 s hs r
  | succ d' ih =>
    intro o ho hd regs hrN hrNO hrIdx hrOne hbnd out
    have ho_lt : o < no := by omega
    let oFin : Fin no := ⟨o, ho_lt⟩
    let c0 : ProgConfig P.numRegs P.numStates := ⟨⟨pc16, by rw [hP_states]; omega⟩, fun r => regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩, out⟩
    have hb16 := hb16_common o regs out hrNO hrIdx hbnd
    let regsB : Fin R → ℕ := fun r => if r.1 = 5 then no - o else regs r
    have hsub_ne : no - o ≠ 0 := by omega
    have hb16_pc : (P.stepConfig^[3] c0).pc = ⟨pc17, by rw [hP_states]; omega⟩ := by rw [hb16.1]; simp [hsub_ne]
    have hcfgB : P.stepConfig^[3] c0 = ⟨⟨pc17, by rw [hP_states]; omega⟩, regsB, out⟩ :=
      progConfig_eq hb16_pc (funext fun r => hb16.2.2.1 ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩) hb16.2.1
    have hbB : ∀ r : Fin R, regsB r < Mbound := fun r => by
      dsimp [regsB]; split_ifs; exact lt_of_le_of_lt (Nat.sub_le _ _) hno_lt; exact hbnd r
    obtain ⟨Tog, hog_halt, hog_reg, hog_bnd⟩ := hq_og oFin
    have hB17 := lpRunSub1 (R := R) (scratchBase := 12) (by decide) Qog hQog hRog code hS
      ⟨4, by omega⟩ ⟨7, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) pc17 (by omega) hb17 n o Kout_og Ktot Tog hK_og
      hog_halt hog_bnd regsB (by dsimp [regsB]; exact hrN)
      (by dsimp [regsB]; exact hrIdx) (hM_eq ▸ hbB) out
    obtain ⟨Δ17, h17_pc, h17_out, h17_dst, h17_pres, h17_bnd, h17_steps⟩ := hB17
    let cfg17 := P.stepConfig^[Δ17] ⟨⟨pc17, by rw [hP_states]; omega⟩, regsB, out⟩
    let regs17 : Fin R → ℕ := fun r => cfg17.regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩
    have hcfg17 : cfg17 = ⟨⟨pc18, by rw [hP_states]; omega⟩, regs17, out⟩ :=
      progConfig_eq (Fin.ext ((congrArg Fin.val h17_pc).trans hpc17_18.symm))
        (funext fun r => congrArg cfg17.regs (Fin.ext rfl)) h17_out
    have h17_pres_lt12 : ∀ r : Fin R, r.1 < 12 → r.1 ≠ 7 → regs17 r = regsB r := fun r hr hne =>
      h17_pres r hr (Fin.ne_of_val_ne (by simpa using hne))
    have h17_val : regs17 ⟨7, by omega⟩ = og oFin := h17_dst.trans hog_reg
    obtain ⟨Δ18, h18_pc, h18_out, h18_idx, h18_pres, h18_steps⟩ :=
      dgEmitValAdd hR code hS pc18 pc16 (by omega) (by omega) hb18_e hb18_a regs17 out Mbound
        (by rw [h17_pres_lt12 ⟨6, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]; dsimp [regsB]; exact hrOne)
        (by rw [h17_pres_lt12 ⟨4, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]; dsimp [regsB]; omega)
        (hM_eq ▸ h17_bnd)
    let cfg18 := P.stepConfig^[Δ18] ⟨⟨pc18, by rw [hP_states]; omega⟩, regs17, out⟩
    let regs18 : Fin R → ℕ := fun r => cfg18.regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩
    have hcfg18 : cfg18 = ⟨⟨pc16, by rw [hP_states]; omega⟩, regs18, out ++ encodeNatPF (og oFin)⟩ :=
      progConfig_eq h18_pc (funext fun r => congrArg cfg18.regs (Fin.ext rfl)) (by rw [h18_out, h17_val])
    have hb18_bnd : ∀ r : Fin R, regs18 r < Mbound := fun r => h18_steps Δ18 le_rfl r
    have hr18a_pres : ∀ r : Fin R, r.1 ≠ 4 → r.1 ≠ 7 → regs18 r = regs17 r := fun r h4 h7 =>
      h18_pres r h4 h7
    have hr18_pres : ∀ r : Fin R, r.1 < 12 → r.1 ≠ 4 → r.1 ≠ 7 → regs18 r = regsB r := fun r hlt h4 h7 =>
      (hr18a_pres r h4 h7).trans (h17_pres_lt12 r hlt h7)
    have hr18_idx : regs18 ⟨4, by omega⟩ = o + 1 := by
      have hidx : regs18 ⟨4, by omega⟩ = regs17 ⟨4, by omega⟩ + 1 := h18_idx
      rw [hidx, h17_pres_lt12 ⟨4, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
      dsimp [regsB]; exact congrArg (· + 1) hrIdx
    obtain ⟨Δrest, hr_pc, hr_out, hr_steps⟩ := ih (o + 1) (by omega) (by omega) regs18
      (by rw [hr18_pres ⟨0, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)]; dsimp [regsB]; exact hrN)
      (by rw [hr18_pres ⟨3, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)]; dsimp [regsB]; exact hrNO)
      hr18_idx
      (by rw [hr18_pres ⟨6, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)]; dsimp [regsB]; exact hrOne)
      hb18_bnd (out ++ encodeNatPF (og oFin))
    let t17 := 3 + Δ17
    let Δpre := t17 + Δ18
    have hm17 : P.stepConfig^[t17] c0 = cfg17 := by dsimp [t17]; rw [lpProg_step_add, hcfgB]
    have hpre_eq : P.stepConfig^[Δpre] c0 =
        ⟨⟨pc16, by rw [hP_states]; omega⟩, regs18, out ++ encodeNatPF (og oFin)⟩ := by
      change P.stepConfig^[t17 + Δ18] c0 = _
      rw [lpProg_step_add, hm17, hcfg17]; exact hcfg18
    refine ⟨Δpre + Δrest, ?_, ?_, ?_⟩
    · change (P.stepConfig^[Δpre + Δrest] c0).pc = _; rw [lpProg_step_add, hpre_eq]; exact hr_pc
    · change (P.stepConfig^[Δpre + Δrest] c0).out = _
      rw [lpProg_step_add, hpre_eq, hr_out, List.append_assoc]
      congr 1
      exact (finRange_flatMap_drop no (fun x => encodeNatPF (og x)) o ho_lt).symm
    · intro s hs r
      change (P.stepConfig^[s] c0).regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩ < Mbound
      by_cases hs3 : s ≤ 3
      · exact hb16.2.2.2 s hs3 r
      · by_cases hs17 : s ≤ t17
        · rw [show s = 3 + (s - 3) from by omega, lpProg_step_add, hcfgB]
          exact hM_eq ▸ (h17_steps (s - 3) (by omega)).2 r
        · by_cases hs18 : s ≤ Δpre
          · rw [show s = t17 + (s - t17) from by omega, lpProg_step_add, hm17, hcfg17]
            exact h18_steps (s - t17) (by omega) r
          · rw [show s = Δpre + (s - Δpre) from by omega, lpProg_step_add, hpre_eq]
            exact hr_steps (s - Δpre) (by omega) r

private lemma directGenCode_slices {R : ℕ} (hR : 12 ≤ R)
    (Qni Qng Qno Qtag Qarg1 Qarg2 Qdep Qog : LogspaceProg)
    (hQni : 1 < Qni.numRegs) (hQng : 1 < Qng.numRegs) (hQno : 1 < Qno.numRegs)
    (hQtag : 2 < Qtag.numRegs) (hQarg1 : 2 < Qarg1.numRegs) (hQarg2 : 2 < Qarg2.numRegs)
    (hQdep : 2 < Qdep.numRegs) (hQog : 2 < Qog.numRegs)
    (hRni : 12 + Qni.numRegs ≤ R) (hRng : 12 + Qng.numRegs ≤ R) (hRno : 12 + Qno.numRegs ≤ R)
    (hRtag : 12 + Qtag.numRegs ≤ R) (hRarg1 : 12 + Qarg1.numRegs ≤ R)
    (hRarg2 : 12 + Qarg2.numRegs ≤ R) (hRdep : 12 + Qdep.numRegs ≤ R) (hRog : 12 + Qog.numRegs ≤ R)
    (code : List (UInstr R))
    (hcode_eq : code = directGenCode R hR Qni Qng Qno Qtag Qarg1 Qarg2 Qdep Qog
      hQni hQng hQno hQtag hQarg1 hQarg2 hQdep hQog
      hRni hRng hRno hRtag hRarg1 hRarg2 hRdep hRog) :
    let pc1 := 1
    let pc2 := pc1 + (Qni.numRegs + Qni.numStates + 1)
    let pc3 := pc2 + 8
    let pc4 := pc3 + (Qng.numRegs + Qng.numStates + 1)
    let pc5 := pc4 + 8
    let pc6 := pc5 + (Qno.numRegs + Qno.numStates + 1)
    let pc7 := pc6 + 8
    let pc8 := pc7 + 1
    let pc9 := pc8 + 3
    let pc10 := pc9 + (Qtag.numRegs + Qtag.numStates + 1)
    let pc11 := pc10 + (Qarg1.numRegs + Qarg1.numStates + 1)
    let pc12 := pc11 + (Qarg2.numRegs + Qarg2.numStates + 1)
    let pc13 := pc12 + (Qdep.numRegs + Qdep.numStates + 1)
    let pc14 := pc13 + 47
    let pc15 := pc14 + 9
    let pc16 := pc15 + 1
    let pc17 := pc16 + 3
    let pc18 := pc17 + (Qog.numRegs + Qog.numStates + 1)
    let pc19 := pc18 + 8
    ∃ hlen : code.length = pc19 + 1,
      (code[0]'(by rw [hlen]; exact Nat.succ_pos _) = .loadConst ⟨6, by omega⟩ 1 pc1) ∧
      (∀ j (hj : j < Qni.numRegs + Qni.numStates + 1),
        code[pc1 + j]'(by omega) = (lpSub0Code R 12 (by decide) Qni hQni hRni ⟨1, by omega⟩ pc1)[j]'(by rw [lpSub0Code_length]; exact hj)) ∧
      (code[pc2]'(by omega) = .copy ⟨7, by omega⟩ ⟨1, by omega⟩ (pc2 + 1)) ∧
      (∀ j (hj : j < 7),
        code[(pc2 + 1) + j]'(by omega) = (lpEmitNatPFCode ⟨7, by omega⟩ (pc2 + 1) pc3)[j]'(by rw [lpEmitNatPFCode_length]; exact hj)) ∧
      (∀ j (hj : j < Qng.numRegs + Qng.numStates + 1),
        code[pc3 + j]'(by omega) = (lpSub0Code R 12 (by decide) Qng hQng hRng ⟨2, by omega⟩ pc3)[j]'(by rw [lpSub0Code_length]; exact hj)) ∧
      (code[pc4]'(by omega) = .copy ⟨7, by omega⟩ ⟨2, by omega⟩ (pc4 + 1)) ∧
      (∀ j (hj : j < 7),
        code[(pc4 + 1) + j]'(by omega) = (lpEmitNatPFCode ⟨7, by omega⟩ (pc4 + 1) pc5)[j]'(by rw [lpEmitNatPFCode_length]; exact hj)) ∧
      (∀ j (hj : j < Qno.numRegs + Qno.numStates + 1),
        code[pc5 + j]'(by omega) = (lpSub0Code R 12 (by decide) Qno hQno hRno ⟨3, by omega⟩ pc5)[j]'(by rw [lpSub0Code_length]; exact hj)) ∧
      (code[pc6]'(by omega) = .copy ⟨7, by omega⟩ ⟨3, by omega⟩ (pc6 + 1)) ∧
      (∀ j (hj : j < 7),
        code[(pc6 + 1) + j]'(by omega) = (lpEmitNatPFCode ⟨7, by omega⟩ (pc6 + 1) pc7)[j]'(by rw [lpEmitNatPFCode_length]; exact hj)) ∧
      (code[pc7]'(by omega) = .loadConst ⟨4, by omega⟩ 0 pc8) ∧
      (code[pc8]'(by omega) = .copy ⟨5, by omega⟩ ⟨2, by omega⟩ (pc8 + 1)) ∧
      (code[pc8 + 1]'(by omega) = .sub ⟨5, by omega⟩ ⟨4, by omega⟩ (pc8 + 2)) ∧
      (code[pc8 + 2]'(by omega) = .zeroBranch ⟨5, by omega⟩ pc15 pc9) ∧
      (∀ j (hj : j < Qtag.numRegs + Qtag.numStates + 1),
        code[pc9 + j]'(by omega) = (lpSub1Code R 12 (by decide) Qtag hQtag hRtag ⟨4, by omega⟩ ⟨8, by omega⟩ pc9)[j]'(by rw [lpSub1Code_length]; exact hj)) ∧
      (∀ j (hj : j < Qarg1.numRegs + Qarg1.numStates + 1),
        code[pc10 + j]'(by omega) = (lpSub1Code R 12 (by decide) Qarg1 hQarg1 hRarg1 ⟨4, by omega⟩ ⟨9, by omega⟩ pc10)[j]'(by rw [lpSub1Code_length]; exact hj)) ∧
      (∀ j (hj : j < Qarg2.numRegs + Qarg2.numStates + 1),
        code[pc11 + j]'(by omega) = (lpSub1Code R 12 (by decide) Qarg2 hQarg2 hRarg2 ⟨4, by omega⟩ ⟨10, by omega⟩ pc11)[j]'(by rw [lpSub1Code_length]; exact hj)) ∧
      (∀ j (hj : j < Qdep.numRegs + Qdep.numStates + 1),
        code[pc12 + j]'(by omega) = (lpSub1Code R 12 (by decide) Qdep hQdep hRdep ⟨4, by omega⟩ ⟨11, by omega⟩ pc12)[j]'(by rw [lpSub1Code_length]; exact hj)) ∧
      (∀ j (hj : j < 47),
        code[pc13 + j]'(by omega) = (lpGateDispCode hR pc13 pc14)[j]'(by rw [lpGateDispCode_length]; exact hj)) ∧
      (code[pc14]'(by omega) = .copy ⟨7, by omega⟩ ⟨11, by omega⟩ (pc14 + 1)) ∧
      (∀ j (hj : j < 7),
        code[(pc14 + 1) + j]'(by omega) = (lpEmitNatPFCode ⟨7, by omega⟩ (pc14 + 1) (pc14 + 8))[j]'(by rw [lpEmitNatPFCode_length]; exact hj)) ∧
      (code[pc14 + 8]'(by omega) = .add ⟨4, by omega⟩ ⟨6, by omega⟩ pc8) ∧
      (code[pc15]'(by omega) = .loadConst ⟨4, by omega⟩ 0 pc16) ∧
      (code[pc16]'(by omega) = .copy ⟨5, by omega⟩ ⟨3, by omega⟩ (pc16 + 1)) ∧
      (code[pc16 + 1]'(by omega) = .sub ⟨5, by omega⟩ ⟨4, by omega⟩ (pc16 + 2)) ∧
      (code[pc16 + 2]'(by omega) = .zeroBranch ⟨5, by omega⟩ pc19 pc17) ∧
      (∀ j (hj : j < Qog.numRegs + Qog.numStates + 1),
        code[pc17 + j]'(by omega) = (lpSub1Code R 12 (by decide) Qog hQog hRog ⟨4, by omega⟩ ⟨7, by omega⟩ pc17)[j]'(by rw [lpSub1Code_length]; exact hj)) ∧
      (∀ j (hj : j < 7),
        code[pc18 + j]'(by omega) = (lpEmitNatPFCode ⟨7, by omega⟩ pc18 (pc18 + 7))[j]'(by rw [lpEmitNatPFCode_length]; exact hj)) ∧
      (code[pc18 + 7]'(by omega) = .add ⟨4, by omega⟩ ⟨6, by omega⟩ pc16) ∧
      (code[pc19]'(by omega) = .halt) := by
  intro pc1 pc2 pc3 pc4 pc5 pc6 pc7 pc8 pc9 pc10 pc11 pc12 pc13 pc14 pc15 pc16 pc17 pc18 pc19
  have hclen_eq : code.length = pc19 + 1 := by
    rw [hcode_eq, directGenCode_length]
  have hle19 : pc19 + 1 ≤ code.length := by rw [hclen_eq]
  have hle18 : pc18 + 8 ≤ code.length := Nat.le_trans (Nat.le_succ pc19) hle19
  have hle17 : pc17 + (Qog.numRegs + Qog.numStates + 1) ≤ code.length := Nat.le_trans (Nat.le_add_right pc18 8) hle18
  have hle16 : pc16 + 3 ≤ code.length := Nat.le_trans (Nat.le_add_right pc17 (Qog.numRegs + Qog.numStates + 1)) hle17
  have hle15 : pc15 + 1 ≤ code.length := Nat.le_trans (Nat.le_add_right pc16 3) hle16
  have hle14 : pc14 + 9 ≤ code.length := Nat.le_trans (Nat.le_add_right pc15 1) hle15
  have hle13 : pc13 + 47 ≤ code.length := Nat.le_trans (Nat.le_add_right pc14 9) hle14
  have hle12 : pc12 + (Qdep.numRegs + Qdep.numStates + 1) ≤ code.length := Nat.le_trans (Nat.le_add_right pc13 47) hle13
  have hle11 : pc11 + (Qarg2.numRegs + Qarg2.numStates + 1) ≤ code.length := Nat.le_trans (Nat.le_add_right pc12 (Qdep.numRegs + Qdep.numStates + 1)) hle12
  have hle10 : pc10 + (Qarg1.numRegs + Qarg1.numStates + 1) ≤ code.length := Nat.le_trans (Nat.le_add_right pc11 (Qarg2.numRegs + Qarg2.numStates + 1)) hle11
  have hle9 : pc9 + (Qtag.numRegs + Qtag.numStates + 1) ≤ code.length := Nat.le_trans (Nat.le_add_right pc10 (Qarg1.numRegs + Qarg1.numStates + 1)) hle10
  have hle8 : pc8 + 3 ≤ code.length := Nat.le_trans (Nat.le_add_right pc9 (Qtag.numRegs + Qtag.numStates + 1)) hle9
  have hle7 : pc7 + 1 ≤ code.length := Nat.le_trans (Nat.le_add_right pc8 3) hle8
  have hle6 : pc6 + 8 ≤ code.length := Nat.le_trans (Nat.le_add_right pc7 1) hle7
  have hle5 : pc5 + (Qno.numRegs + Qno.numStates + 1) ≤ code.length := Nat.le_trans (Nat.le_add_right pc6 8) hle6
  have hle4 : pc4 + 8 ≤ code.length := Nat.le_trans (Nat.le_add_right pc5 (Qno.numRegs + Qno.numStates + 1)) hle5
  have hle3 : pc3 + (Qng.numRegs + Qng.numStates + 1) ≤ code.length := Nat.le_trans (Nat.le_add_right pc4 8) hle4
  have hle2 : pc2 + 8 ≤ code.length := Nat.le_trans (Nat.le_add_right pc3 (Qng.numRegs + Qng.numStates + 1)) hle3
  have hle1 : pc1 + (Qni.numRegs + Qni.numStates + 1) ≤ code.length := Nat.le_trans (Nat.le_add_right pc2 8) hle2
  have hle0 : 1 ≤ code.length := Nat.le_trans (Nat.le_add_right pc1 (Qni.numRegs + Qni.numStates + 1)) hle1
  let rNI : Fin R := ⟨1, by omega⟩
  let rNG : Fin R := ⟨2, by omega⟩
  let rNO : Fin R := ⟨3, by omega⟩
  let rIdx : Fin R := ⟨4, by omega⟩
  let rCmp : Fin R := ⟨5, by omega⟩
  let rOne : Fin R := ⟨6, by omega⟩
  let rVal : Fin R := ⟨7, by omega⟩
  let rTag : Fin R := ⟨8, by omega⟩
  let rArg1 : Fin R := ⟨9, by omega⟩
  let rArg2 : Fin R := ⟨10, by omega⟩
  let rDepth : Fin R := ⟨11, by omega⟩
  let b0 : List (UInstr R) := [.loadConst rOne 1 pc1]
  let b1 := lpSub0Code R 12 (by decide) Qni hQni hRni rNI pc1
  let b2 : List (UInstr R) := [.copy rVal rNI (pc2 + 1)] ++ lpEmitNatPFCode rVal (pc2 + 1) pc3
  let b3 := lpSub0Code R 12 (by decide) Qng hQng hRng rNG pc3
  let b4 : List (UInstr R) := [.copy rVal rNG (pc4 + 1)] ++ lpEmitNatPFCode rVal (pc4 + 1) pc5
  let b5 := lpSub0Code R 12 (by decide) Qno hQno hRno rNO pc5
  let b6 : List (UInstr R) := [.copy rVal rNO (pc6 + 1)] ++ lpEmitNatPFCode rVal (pc6 + 1) pc7
  let b7 : List (UInstr R) := [.loadConst rIdx 0 pc8]
  let b8 : List (UInstr R) := [.copy rCmp rNG (pc8 + 1), .sub rCmp rIdx (pc8 + 2), .zeroBranch rCmp pc15 pc9]
  let b9 := lpSub1Code R 12 (by decide) Qtag hQtag hRtag rIdx rTag pc9
  let b10 := lpSub1Code R 12 (by decide) Qarg1 hQarg1 hRarg1 rIdx rArg1 pc10
  let b11 := lpSub1Code R 12 (by decide) Qarg2 hQarg2 hRarg2 rIdx rArg2 pc11
  let b12 := lpSub1Code R 12 (by decide) Qdep hQdep hRdep rIdx rDepth pc12
  let b13 := lpGateDispCode hR pc13 pc14
  let b14 : List (UInstr R) := [.copy rVal rDepth (pc14 + 1)] ++ lpEmitNatPFCode rVal (pc14 + 1) (pc14 + 8) ++ [.add rIdx rOne pc8]
  let b15 : List (UInstr R) := [.loadConst rIdx 0 pc16]
  let b16 : List (UInstr R) := [.copy rCmp rNO (pc16 + 1), .sub rCmp rIdx (pc16 + 2), .zeroBranch rCmp pc19 pc17]
  let b17 := lpSub1Code R 12 (by decide) Qog hQog hRog rIdx rVal pc17
  let b18 : List (UInstr R) := lpEmitNatPFCode rVal pc18 (pc18 + 7) ++ [.add rIdx rOne pc16]
  let b19 : List (UInstr R) := [.halt]
  have hcode_eq2 : code = b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++
      b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19 := by
    rw [hcode_eq]; rfl
  have hb0_len : b0.length = 1 := rfl
  have hb1_len : b1.length = Qni.numRegs + Qni.numStates + 1 := lpSub0Code_length _ _ _ _ _ _ _ _
  have hb2_len : b2.length = 8 := by simp only [b2, List.length_append, List.length_cons, List.length_nil, lpEmitNatPFCode_length]
  have hb3_len : b3.length = Qng.numRegs + Qng.numStates + 1 := lpSub0Code_length _ _ _ _ _ _ _ _
  have hb4_len : b4.length = 8 := by simp only [b4, List.length_append, List.length_cons, List.length_nil, lpEmitNatPFCode_length]
  have hb5_len : b5.length = Qno.numRegs + Qno.numStates + 1 := lpSub0Code_length _ _ _ _ _ _ _ _
  have hb6_len : b6.length = 8 := by simp only [b6, List.length_append, List.length_cons, List.length_nil, lpEmitNatPFCode_length]
  have hb7_len : b7.length = 1 := rfl
  have hb8_len : b8.length = 3 := rfl
  have hb9_len : b9.length = Qtag.numRegs + Qtag.numStates + 1 := lpSub1Code_length _ _ _ _ _ _ _ _ _
  have hb10_len : b10.length = Qarg1.numRegs + Qarg1.numStates + 1 := lpSub1Code_length _ _ _ _ _ _ _ _ _
  have hb11_len : b11.length = Qarg2.numRegs + Qarg2.numStates + 1 := lpSub1Code_length _ _ _ _ _ _ _ _ _
  have hb12_len : b12.length = Qdep.numRegs + Qdep.numStates + 1 := lpSub1Code_length _ _ _ _ _ _ _ _ _
  have hb13_len : b13.length = 47 := lpGateDispCode_length hR pc13 pc14
  have hb14_len : b14.length = 9 := by simp only [b14, List.length_append, List.length_cons, List.length_nil, lpEmitNatPFCode_length]
  have hb15_len : b15.length = 1 := rfl
  have hb16_len : b16.length = 3 := rfl
  have hb17_len : b17.length = Qog.numRegs + Qog.numStates + 1 := lpSub1Code_length _ _ _ _ _ _ _ _ _
  have hb18_len : b18.length = 8 := by simp only [b18, List.length_append, List.length_cons, List.length_nil, lpEmitNatPFCode_length]
  have hb19_len : b19.length = 1 := rfl
  let p0 : List (UInstr R) := []
  let p1 := b0
  let p2 := p1 ++ b1
  let p3 := p2 ++ b2
  let p4 := p3 ++ b3
  let p5 := p4 ++ b4
  let p6 := p5 ++ b5
  let p7 := p6 ++ b6
  let p8 := p7 ++ b7
  let p9 := p8 ++ b8
  let p10 := p9 ++ b9
  let p11 := p10 ++ b10
  let p12 := p11 ++ b11
  let p13 := p12 ++ b12
  let p14 := p13 ++ b13
  let p15 := p14 ++ b14
  let p16 := p15 ++ b15
  let p17 := p16 ++ b16
  let p18 := p17 ++ b17
  let p19 := p18 ++ b18
  have hlen0 : p0.length = 0 := rfl
  have hlen1 : p1.length = pc1 := hb0_len
  have hlen2 : p2.length = pc2 := by dsimp only [p2]; rw [List.length_append, hlen1, hb1_len]
  have hlen3 : p3.length = pc3 := by dsimp only [p3]; rw [List.length_append, hlen2, hb2_len]
  have hlen4 : p4.length = pc4 := by dsimp only [p4]; rw [List.length_append, hlen3, hb3_len]
  have hlen5 : p5.length = pc5 := by dsimp only [p5]; rw [List.length_append, hlen4, hb4_len]
  have hlen6 : p6.length = pc6 := by dsimp only [p6]; rw [List.length_append, hlen5, hb5_len]
  have hlen7 : p7.length = pc7 := by dsimp only [p7]; rw [List.length_append, hlen6, hb6_len]
  have hlen8 : p8.length = pc8 := by dsimp only [p8]; rw [List.length_append, hlen7, hb7_len]
  have hlen9 : p9.length = pc9 := by dsimp only [p9]; rw [List.length_append, hlen8, hb8_len]
  have hlen10 : p10.length = pc10 := by dsimp only [p10]; rw [List.length_append, hlen9, hb9_len]
  have hlen11 : p11.length = pc11 := by dsimp only [p11]; rw [List.length_append, hlen10, hb10_len]
  have hlen12 : p12.length = pc12 := by dsimp only [p12]; rw [List.length_append, hlen11, hb11_len]
  have hlen13 : p13.length = pc13 := by dsimp only [p13]; rw [List.length_append, hlen12, hb12_len]
  have hlen14 : p14.length = pc14 := by dsimp only [p14]; rw [List.length_append, hlen13, hb13_len]
  have hlen15 : p15.length = pc15 := by dsimp only [p15]; rw [List.length_append, hlen14, hb14_len]
  have hlen16 : p16.length = pc16 := by dsimp only [p16]; rw [List.length_append, hlen15, hb15_len]
  have hlen17 : p17.length = pc17 := by dsimp only [p17]; rw [List.length_append, hlen16, hb16_len]
  have hlen18 : p18.length = pc18 := by dsimp only [p18]; rw [List.length_append, hlen17, hb17_len]
  have hlen19 : p19.length = pc19 := by dsimp only [p19]; rw [List.length_append, hlen18, hb18_len]
  let s19 : List (UInstr R) := []
  let s18 := b19 ++ s19
  let s17 := b18 ++ s18
  let s16 := b17 ++ s17
  let s15 := b16 ++ s16
  let s14 := b15 ++ s15
  let s13 := b14 ++ s14
  let s12 := b13 ++ s13
  let s11 := b12 ++ s12
  let s10 := b11 ++ s11
  let s9 := b10 ++ s10
  let s8 := b9 ++ s9
  let s7 := b8 ++ s8
  let s6 := b7 ++ s7
  let s5 := b6 ++ s6
  let s4 := b5 ++ s5
  let s3 := b4 ++ s4
  let s2 := b3 ++ s3
  let s1 := b2 ++ s2
  let s0 := b1 ++ s1
  have hc19 : code = p19 ++ (b19 ++ s19) := hcode_eq2.trans (congrArg (p19 ++ ·) (List.append_nil b19).symm)
  have hc18 : code = p18 ++ (b18 ++ s18) := hc19.trans (List.append_assoc p18 b18 s18)
  have hc17 : code = p17 ++ (b17 ++ s17) := hc18.trans (List.append_assoc p17 b17 s17)
  have hc16 : code = p16 ++ (b16 ++ s16) := hc17.trans (List.append_assoc p16 b16 s16)
  have hc15 : code = p15 ++ (b15 ++ s15) := hc16.trans (List.append_assoc p15 b15 s15)
  have hc14 : code = p14 ++ (b14 ++ s14) := hc15.trans (List.append_assoc p14 b14 s14)
  have hc13 : code = p13 ++ (b13 ++ s13) := hc14.trans (List.append_assoc p13 b13 s13)
  have hc12 : code = p12 ++ (b12 ++ s12) := hc13.trans (List.append_assoc p12 b12 s12)
  have hc11 : code = p11 ++ (b11 ++ s11) := hc12.trans (List.append_assoc p11 b11 s11)
  have hc10 : code = p10 ++ (b10 ++ s10) := hc11.trans (List.append_assoc p10 b10 s10)
  have hc9 : code = p9 ++ (b9 ++ s9) := hc10.trans (List.append_assoc p9 b9 s9)
  have hc8 : code = p8 ++ (b8 ++ s8) := hc9.trans (List.append_assoc p8 b8 s8)
  have hc7 : code = p7 ++ (b7 ++ s7) := hc8.trans (List.append_assoc p7 b7 s7)
  have hc6 : code = p6 ++ (b6 ++ s6) := hc7.trans (List.append_assoc p6 b6 s6)
  have hc5 : code = p5 ++ (b5 ++ s5) := hc6.trans (List.append_assoc p5 b5 s5)
  have hc4 : code = p4 ++ (b4 ++ s4) := hc5.trans (List.append_assoc p4 b4 s4)
  have hc3 : code = p3 ++ (b3 ++ s3) := hc4.trans (List.append_assoc p3 b3 s3)
  have hc2 : code = p2 ++ (b2 ++ s2) := hc3.trans (List.append_assoc p2 b2 s2)
  have hc1 : code = p1 ++ (b1 ++ s1) := hc2.trans (List.append_assoc p1 b1 s1)
  have hc0 : code = p0 ++ (b0 ++ s0) := hc1.trans (List.nil_append (b0 ++ s0)).symm
  refine ⟨hclen_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact dgGetElem_slice code p0 b0 s0 hc0 (base := 0) (i := 0) hlen0.symm (by rw [hb0_len]; decide) (Nat.lt_of_lt_of_le (by decide) hle0)
  · exact fun j hj => dgGetElem_slice code p1 b1 s1 hc1 (base := pc1) (i := j) hlen1.symm (by rw [hb1_len]; exact hj)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj pc1) hle1)
  · have hm := dgGetElem_slice code p2 b2 s2 hc2 (base := pc2) (i := 0) hlen2.symm (by rw [hb2_len]; decide)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) pc2) hle2)
    simp only [b2, List.singleton_append, List.getElem_cons_zero] at hm; exact hm
  · intro j hj
    have hm := dgGetElem_slice code p2 b2 s2 hc2 (base := pc2) (i := 1 + j) hlen2.symm
      (by rw [hb2_len]; exact Nat.add_lt_add_left hj 1)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.add_lt_add_left hj 1) pc2) hle2)
    simp only [b2, ← Nat.add_assoc, List.singleton_append] at hm
    simp only [Nat.add_comm 1 j, List.getElem_cons_succ] at hm; exact hm
  · exact fun j hj => dgGetElem_slice code p3 b3 s3 hc3 (base := pc3) (i := j) hlen3.symm (by rw [hb3_len]; exact hj)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj pc3) hle3)
  · have hm := dgGetElem_slice code p4 b4 s4 hc4 (base := pc4) (i := 0) hlen4.symm (by rw [hb4_len]; decide)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) pc4) hle4)
    simp only [b4, List.singleton_append, List.getElem_cons_zero] at hm; exact hm
  · intro j hj
    have hm := dgGetElem_slice code p4 b4 s4 hc4 (base := pc4) (i := 1 + j) hlen4.symm
      (by rw [hb4_len]; exact Nat.add_lt_add_left hj 1)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.add_lt_add_left hj 1) pc4) hle4)
    simp only [b4, ← Nat.add_assoc, List.singleton_append] at hm
    simp only [Nat.add_comm 1 j, List.getElem_cons_succ] at hm; exact hm
  · exact fun j hj => dgGetElem_slice code p5 b5 s5 hc5 (base := pc5) (i := j) hlen5.symm (by rw [hb5_len]; exact hj)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj pc5) hle5)
  · have hm := dgGetElem_slice code p6 b6 s6 hc6 (base := pc6) (i := 0) hlen6.symm (by rw [hb6_len]; decide)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) pc6) hle6)
    simp only [b6, List.singleton_append, List.getElem_cons_zero] at hm; exact hm
  · intro j hj
    have hm := dgGetElem_slice code p6 b6 s6 hc6 (base := pc6) (i := 1 + j) hlen6.symm
      (by rw [hb6_len]; exact Nat.add_lt_add_left hj 1)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.add_lt_add_left hj 1) pc6) hle6)
    simp only [b6, ← Nat.add_assoc, List.singleton_append] at hm
    simp only [Nat.add_comm 1 j, List.getElem_cons_succ] at hm; exact hm
  · exact dgGetElem_slice code p7 b7 s7 hc7 (base := pc7) (i := 0) hlen7.symm (by rw [hb7_len]; decide)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) pc7) hle7)
  · exact dgGetElem_slice code p8 b8 s8 hc8 (base := pc8) (i := 0) hlen8.symm (by rw [hb8_len]; decide)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) pc8) hle8)
  · exact dgGetElem_slice code p8 b8 s8 hc8 (base := pc8) (i := 1) hlen8.symm (by rw [hb8_len]; decide)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) pc8) hle8)
  · exact dgGetElem_slice code p8 b8 s8 hc8 (base := pc8) (i := 2) hlen8.symm (by rw [hb8_len]; decide)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) pc8) hle8)
  · exact fun j hj => dgGetElem_slice code p9 b9 s9 hc9 (base := pc9) (i := j) hlen9.symm (by rw [hb9_len]; exact hj)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj pc9) hle9)
  · exact fun j hj => dgGetElem_slice code p10 b10 s10 hc10 (base := pc10) (i := j) hlen10.symm (by rw [hb10_len]; exact hj)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj pc10) hle10)
  · exact fun j hj => dgGetElem_slice code p11 b11 s11 hc11 (base := pc11) (i := j) hlen11.symm (by rw [hb11_len]; exact hj)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj pc11) hle11)
  · exact fun j hj => dgGetElem_slice code p12 b12 s12 hc12 (base := pc12) (i := j) hlen12.symm (by rw [hb12_len]; exact hj)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj pc12) hle12)
  · exact fun j hj => dgGetElem_slice code p13 b13 s13 hc13 (base := pc13) (i := j) hlen13.symm (by rw [hb13_len]; exact hj)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj pc13) hle13)
  · have hm := dgGetElem_slice code p14 b14 s14 hc14 (base := pc14) (i := 0) hlen14.symm (by rw [hb14_len]; decide)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) pc14) hle14)
    simp only [b14, List.append_assoc, List.singleton_append, List.getElem_cons_zero] at hm
    exact hm
  · intro j hj
    have hm := dgGetElem_slice code p14 b14 s14 hc14 (base := pc14) (i := 1 + j) hlen14.symm
      (by rw [hb14_len]; exact Nat.lt_trans (Nat.add_lt_add_left hj 1) (by decide))
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_trans (Nat.add_lt_add_left hj 1) (by decide)) pc14) hle14)
    simp only [b14, ← Nat.add_assoc, List.append_assoc, List.singleton_append] at hm
    simp only [Nat.add_comm 1 j, List.getElem_cons_succ] at hm
    simp only [List.getElem_append_left (by rw [lpEmitNatPFCode_length rVal (pc14 + 1) (pc14 + 8)]; exact hj)] at hm
    exact hm
  · have hm := dgGetElem_slice code p14 b14 s14 hc14 (base := pc14) (i := 8) hlen14.symm (by rw [hb14_len]; decide)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) pc14) hle14)
    simp only [b14, List.append_assoc, List.singleton_append, List.getElem_cons_succ] at hm
    simp only [List.getElem_append_right (by rw [lpEmitNatPFCode_length rVal (pc14 + 1) (pc14 + 8)])] at hm
    simpa [lpEmitNatPFCode_length] using hm
  · exact dgGetElem_slice code p15 b15 s15 hc15 (base := pc15) (i := 0) hlen15.symm (by rw [hb15_len]; decide)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) pc15) hle15)
  · exact dgGetElem_slice code p16 b16 s16 hc16 (base := pc16) (i := 0) hlen16.symm (by rw [hb16_len]; decide)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) pc16) hle16)
  · exact dgGetElem_slice code p16 b16 s16 hc16 (base := pc16) (i := 1) hlen16.symm (by rw [hb16_len]; decide)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) pc16) hle16)
  · exact dgGetElem_slice code p16 b16 s16 hc16 (base := pc16) (i := 2) hlen16.symm (by rw [hb16_len]; decide)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) pc16) hle16)
  · exact fun j hj => dgGetElem_slice code p17 b17 s17 hc17 (base := pc17) (i := j) hlen17.symm (by rw [hb17_len]; exact hj)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj pc17) hle17)
  · intro j hj
    have hm := dgGetElem_slice code p18 b18 s18 hc18 (base := pc18) (i := j) hlen18.symm (by rw [hb18_len]; exact Nat.lt_succ_of_lt hj)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_lt hj) pc18) hle18)
    simp only [b18, List.getElem_append_left (by rw [lpEmitNatPFCode_length rVal pc18 (pc18 + 7)]; exact hj)] at hm
    exact hm
  · have hm := dgGetElem_slice code p18 b18 s18 hc18 (base := pc18) (i := 7) hlen18.symm (by rw [hb18_len]; decide)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) pc18) hle18)
    simp only [b18] at hm
    simp only [List.getElem_append_right (by rw [lpEmitNatPFCode_length rVal pc18 (pc18 + 7)])] at hm
    simpa [lpEmitNatPFCode_length] using hm
  · exact dgGetElem_slice code p19 b19 s19 hc19 (base := pc19) (i := 0) hlen19.symm (by rw [hb19_len]; decide)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) pc19) hle19)

private lemma directCircuitGen_run (C : ℕ → BoolCircuit)
    (Qni Qng Qno Qtag Qarg1 Qarg2 Qdep Qog : LogspaceProg)
    (hQni : 1 < Qni.numRegs) (hQng : 1 < Qng.numRegs) (hQno : 1 < Qno.numRegs)
    (hQtag : 2 < Qtag.numRegs) (hQarg1 : 2 < Qarg1.numRegs) (hQarg2 : 2 < Qarg2.numRegs)
    (hQdep : 2 < Qdep.numRegs) (hQog : 2 < Qog.numRegs)
    (Kout_ni Kout_ng Kout_no Kout_tag Kout_arg1 Kout_arg2 Kout_dep Kout_og : ℕ)
    (hrun_ni : ∀ (n : ℕ) (args : Fin 0 → ℕ), (∀ i, args i < (n + 2) ^ 0) → ∃ T,
      Qni.instr (Qni.runWithArgs n args T).pc = .halt ∧
      (Qni.runWithArgs n args T).regs ⟨1, hQni⟩ = (C n).numInputs ∧
      ∀ t ≤ T, ∀ r : Fin Qni.numRegs, (Qni.runWithArgs n args t).regs r < (n + 2) ^ Kout_ni)
    (hrun_ng : ∀ (n : ℕ) (args : Fin 0 → ℕ), (∀ i, args i < (n + 2) ^ 0) → ∃ T,
      Qng.instr (Qng.runWithArgs n args T).pc = .halt ∧
      (Qng.runWithArgs n args T).regs ⟨1, hQng⟩ = (C n).numGates ∧
      ∀ t ≤ T, ∀ r : Fin Qng.numRegs, (Qng.runWithArgs n args t).regs r < (n + 2) ^ Kout_ng)
    (hrun_no : ∀ (n : ℕ) (args : Fin 0 → ℕ), (∀ i, args i < (n + 2) ^ 0) → ∃ T,
      Qno.instr (Qno.runWithArgs n args T).pc = .halt ∧
      (Qno.runWithArgs n args T).regs ⟨1, hQno⟩ = (C n).numOutputs ∧
      ∀ t ≤ T, ∀ r : Fin Qno.numRegs, (Qno.runWithArgs n args t).regs r < (n + 2) ^ Kout_no)
    (hrun_tag : ∀ (n : ℕ) (args : Fin 1 → ℕ), (∀ i, args i < (n + 2) ^ Kout_ng) → ∃ T,
      Qtag.instr (Qtag.runWithArgs n args T).pc = .halt ∧
      (Qtag.runWithArgs n args T).regs ⟨2, hQtag⟩ =
        (if h : args 0 < (C n).numGates then ((C n).gate ⟨args 0, h⟩).tag else 0) ∧
      ∀ t ≤ T, ∀ r : Fin Qtag.numRegs, (Qtag.runWithArgs n args t).regs r < (n + 2) ^ Kout_tag)
    (hrun_arg1 : ∀ (n : ℕ) (args : Fin 1 → ℕ), (∀ i, args i < (n + 2) ^ Kout_ng) → ∃ T,
      Qarg1.instr (Qarg1.runWithArgs n args T).pc = .halt ∧
      (Qarg1.runWithArgs n args T).regs ⟨2, hQarg1⟩ =
        (if h : args 0 < (C n).numGates then ((C n).gate ⟨args 0, h⟩).arg1 else 0) ∧
      ∀ t ≤ T, ∀ r : Fin Qarg1.numRegs, (Qarg1.runWithArgs n args t).regs r < (n + 2) ^ Kout_arg1)
    (hrun_arg2 : ∀ (n : ℕ) (args : Fin 1 → ℕ), (∀ i, args i < (n + 2) ^ Kout_ng) → ∃ T,
      Qarg2.instr (Qarg2.runWithArgs n args T).pc = .halt ∧
      (Qarg2.runWithArgs n args T).regs ⟨2, hQarg2⟩ =
        (if h : args 0 < (C n).numGates then ((C n).gate ⟨args 0, h⟩).arg2 else 0) ∧
      ∀ t ≤ T, ∀ r : Fin Qarg2.numRegs, (Qarg2.runWithArgs n args t).regs r < (n + 2) ^ Kout_arg2)
    (hrun_dep : ∀ (n : ℕ) (args : Fin 1 → ℕ), (∀ i, args i < (n + 2) ^ Kout_ng) → ∃ T,
      Qdep.instr (Qdep.runWithArgs n args T).pc = .halt ∧
      (Qdep.runWithArgs n args T).regs ⟨2, hQdep⟩ =
        (if h : args 0 < (C n).numGates then (C n).depth ⟨args 0, h⟩ else 0) ∧
      ∀ t ≤ T, ∀ r : Fin Qdep.numRegs, (Qdep.runWithArgs n args t).regs r < (n + 2) ^ Kout_dep)
    (hrun_og : ∀ (n : ℕ) (args : Fin 1 → ℕ), (∀ i, args i < (n + 2) ^ Kout_no) → ∃ T,
      Qog.instr (Qog.runWithArgs n args T).pc = .halt ∧
      (Qog.runWithArgs n args T).regs ⟨2, hQog⟩ =
        (if h : args 0 < (C n).numOutputs then ((C n).outputGate ⟨args 0, h⟩).1 else 0) ∧
      ∀ t ≤ T, ∀ r : Fin Qog.numRegs, (Qog.runWithArgs n args t).regs r < (n + 2) ^ Kout_og)
    (R : ℕ) (hR : 12 ≤ R)
    (hRni : 12 + Qni.numRegs ≤ R) (hRng : 12 + Qng.numRegs ≤ R) (hRno : 12 + Qno.numRegs ≤ R)
    (hRtag : 12 + Qtag.numRegs ≤ R) (hRarg1 : 12 + Qarg1.numRegs ≤ R)
    (hRarg2 : 12 + Qarg2.numRegs ≤ R) (hRdep : 12 + Qdep.numRegs ≤ R) (hRog : 12 + Qog.numRegs ≤ R)
    (Ktot : ℕ) (h3_le : 3 ≤ Ktot)
    (hK_ni : Kout_ni ≤ Ktot) (hK_ng : Kout_ng ≤ Ktot) (hK_no : Kout_no ≤ Ktot)
    (hK_tag : Kout_tag ≤ Ktot) (hK_arg1 : Kout_arg1 ≤ Ktot) (hK_arg2 : Kout_arg2 ≤ Ktot)
    (hK_dep : Kout_dep ≤ Ktot) (hK_og : Kout_og ≤ Ktot)
    (code : List (UInstr R))
    (hcode_eq : code = directGenCode R hR Qni Qng Qno Qtag Qarg1 Qarg2 Qdep Qog
      hQni hQng hQno hQtag hQarg1 hQarg2 hQdep hQog
      hRni hRng hRno hRtag hRarg1 hRarg2 hRdep hRog)
    (hS : 0 < code.length) :
    ∀ n : ℕ, ∃ T : ℕ,
      (compileUProg R (Nat.lt_of_lt_of_le (by decide) hR) code hS).RunsInBound n Ktot T (encodeBoolCircuit (C n)) := by
  intro n
  let P := compileUProg R (Nat.lt_of_lt_of_le (by decide) hR) code hS
  have hP_regs : P.numRegs = R := rfl
  have hP_states : P.numStates = code.length := rfl
  let Mbound := (n + 2) ^ Ktot
  have h8_M : 8 ≤ Mbound := by
    dsimp [Mbound]
    calc 8 = 2 ^ 3 := by decide
      _ ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (Nat.le_add_left 2 n) 3
      _ ≤ (n + 2) ^ Ktot := Nat.pow_le_pow_right (Nat.le_add_left 1 (n + 1)) h3_le
  have h4_M : 4 < Mbound := Nat.lt_of_lt_of_le (by decide) h8_M
  have h1_M : 1 < Mbound := Nat.lt_of_lt_of_le (by decide) h8_M
  have h0_M : 0 < Mbound := Nat.lt_of_lt_of_le (by decide) h8_M
  let rN : Fin R := ⟨0, Nat.lt_of_lt_of_le (by decide) hR⟩
  let rNI : Fin R := ⟨1, Nat.lt_of_lt_of_le (by decide) hR⟩
  let rNG : Fin R := ⟨2, Nat.lt_of_lt_of_le (by decide) hR⟩
  let rNO : Fin R := ⟨3, Nat.lt_of_lt_of_le (by decide) hR⟩
  let rIdx : Fin R := ⟨4, Nat.lt_of_lt_of_le (by decide) hR⟩
  let rOne : Fin R := ⟨6, Nat.lt_of_lt_of_le (by decide) hR⟩
  let pc1 := 1
  let pc2 := pc1 + (Qni.numRegs + Qni.numStates + 1)
  let pc3 := pc2 + 8
  let pc4 := pc3 + (Qng.numRegs + Qng.numStates + 1)
  let pc5 := pc4 + 8
  let pc6 := pc5 + (Qno.numRegs + Qno.numStates + 1)
  let pc7 := pc6 + 8
  let pc8 := pc7 + 1
  let pc9 := pc8 + 3
  let pc10 := pc9 + (Qtag.numRegs + Qtag.numStates + 1)
  let pc11 := pc10 + (Qarg1.numRegs + Qarg1.numStates + 1)
  let pc12 := pc11 + (Qarg2.numRegs + Qarg2.numStates + 1)
  let pc13 := pc12 + (Qdep.numRegs + Qdep.numStates + 1)
  let pc14 := pc13 + 47
  let pc15 := pc14 + 9
  let pc16 := pc15 + 1
  let pc17 := pc16 + 3
  let pc18 := pc17 + (Qog.numRegs + Qog.numStates + 1)
  let pc19 := pc18 + 8
  obtain ⟨hclen_eq, h0_c, h1_s, h2_c, h2_e, h3_s, h4_c, h4_e, h5_s, h6_c, h6_e, h7_c,
      hb8_0, hb8_1, hb8_2, hb9, hb10, hb11, hb12, hb13, hb14_c, hb14_e, hb14_a,
      h15_c, hb16_0, hb16_1, hb16_2, hb17, hb18_e, hb18_a, h19_c⟩ :=
    directGenCode_slices hR Qni Qng Qno Qtag Qarg1 Qarg2 Qdep Qog hQni hQng hQno hQtag hQarg1 hQarg2 hQdep hQog
      hRni hRng hRno hRtag hRarg1 hRarg2 hRdep hRog code hcode_eq
  have hle19 : pc19 + 1 ≤ code.length := by rw [hclen_eq]
  have hlt19 : pc19 < code.length := hle19
  have hle18 : pc18 + 8 ≤ code.length := Nat.le_trans (Nat.le_succ pc19) hle19
  have hle17 : pc17 + (Qog.numRegs + Qog.numStates + 1) ≤ code.length := Nat.le_trans (Nat.le_add_right pc18 8) hle18
  have hlt17 : pc17 < code.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) hle17
  have hle16 : pc16 + 3 ≤ code.length := Nat.le_trans (Nat.le_add_right pc17 (Qog.numRegs + Qog.numStates + 1)) hle17
  have hlt16 : pc16 < code.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hle16
  have hle15 : pc15 + 1 ≤ code.length := Nat.le_trans (Nat.le_add_right pc16 3) hle16
  have hlt15 : pc15 < code.length := hle15
  have hle14 : pc14 + 9 ≤ code.length := Nat.le_trans (Nat.le_add_right pc15 1) hle15
  have hle13 : pc13 + 47 ≤ code.length := Nat.le_trans (Nat.le_add_right pc14 9) hle14
  have hlt13 : pc13 < code.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hle13
  have hle12 : pc12 + (Qdep.numRegs + Qdep.numStates + 1) ≤ code.length := Nat.le_trans (Nat.le_add_right pc13 47) hle13
  have hlt12 : pc12 < code.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) hle12
  have hle11 : pc11 + (Qarg2.numRegs + Qarg2.numStates + 1) ≤ code.length := Nat.le_trans (Nat.le_add_right pc12 (Qdep.numRegs + Qdep.numStates + 1)) hle12
  have hlt11 : pc11 < code.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) hle11
  have hle10 : pc10 + (Qarg1.numRegs + Qarg1.numStates + 1) ≤ code.length := Nat.le_trans (Nat.le_add_right pc11 (Qarg2.numRegs + Qarg2.numStates + 1)) hle11
  have hlt10 : pc10 < code.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) hle10
  have hle9 : pc9 + (Qtag.numRegs + Qtag.numStates + 1) ≤ code.length := Nat.le_trans (Nat.le_add_right pc10 (Qarg1.numRegs + Qarg1.numStates + 1)) hle10
  have hlt9 : pc9 < code.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) hle9
  have hle8 : pc8 + 3 ≤ code.length := Nat.le_trans (Nat.le_add_right pc9 (Qtag.numRegs + Qtag.numStates + 1)) hle9
  have hlt8 : pc8 < code.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hle8
  have hle7 : pc7 + 1 ≤ code.length := Nat.le_trans (Nat.le_add_right pc8 3) hle8
  have hlt7 : pc7 < code.length := hle7
  have hle6 : pc6 + 8 ≤ code.length := Nat.le_trans (Nat.le_add_right pc7 1) hle7
  have hlt6 : pc6 < code.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hle6
  have hle5 : pc5 + (Qno.numRegs + Qno.numStates + 1) ≤ code.length := Nat.le_trans (Nat.le_add_right pc6 8) hle6
  have hlt5 : pc5 < code.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) hle5
  have hle4 : pc4 + 8 ≤ code.length := Nat.le_trans (Nat.le_add_right pc5 (Qno.numRegs + Qno.numStates + 1)) hle5
  have hlt4 : pc4 < code.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hle4
  have hle3 : pc3 + (Qng.numRegs + Qng.numStates + 1) ≤ code.length := Nat.le_trans (Nat.le_add_right pc4 8) hle4
  have hlt3 : pc3 < code.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) hle3
  have hle2 : pc2 + 8 ≤ code.length := Nat.le_trans (Nat.le_add_right pc3 (Qng.numRegs + Qng.numStates + 1)) hle3
  have hlt2 : pc2 < code.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hle2
  have hle1 : pc1 + (Qni.numRegs + Qni.numStates + 1) ≤ code.length := Nat.le_trans (Nat.le_add_right pc2 8) hle2
  have hlt1 : pc1 < code.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) hle1
  have hle0 : 1 ≤ code.length := Nat.le_trans (Nat.le_add_right pc1 (Qni.numRegs + Qni.numStates + 1)) hle1
  -- Call arity-0 header subroutines
  obtain ⟨Tni, hni_halt, hni_out, hni_bnd⟩ := hrun_ni n Fin.elim0 (fun i => Fin.elim0 i)
  obtain ⟨Tng, hng_halt, hng_out, hng_bnd⟩ := hrun_ng n Fin.elim0 (fun i => Fin.elim0 i)
  obtain ⟨Tno, hno_halt, hno_out, hno_bnd⟩ := hrun_no n Fin.elim0 (fun i => Fin.elim0 i)
  have hni_lt : (C n).numInputs < (n + 2) ^ Kout_ni := by rw [← hni_out]; exact hni_bnd Tni le_rfl ⟨1, hQni⟩
  have hng_lt : (C n).numGates < (n + 2) ^ Kout_ng := by rw [← hng_out]; exact hng_bnd Tng le_rfl ⟨1, hQng⟩
  have hno_lt : (C n).numOutputs < (n + 2) ^ Kout_no := by rw [← hno_out]; exact hno_bnd Tno le_rfl ⟨1, hQno⟩
  have hng_M : (C n).numGates < Mbound := lt_of_lt_of_le hng_lt (lp_pow_mono_exp n hK_ng)
  have hno_M : (C n).numOutputs < Mbound := lt_of_lt_of_le hno_lt (lp_pow_mono_exp n hK_no)
  -- Initial configuration
  let r0 : Fin R → ℕ := fun r => (P.runWithArgs (arity := 0) n Fin.elim0 0).regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩
  have hr0_bnd : ∀ r : Fin R, r0 r < Mbound := fun r => by
    dsimp [r0, LogspaceProg.runWithArgs]
    split_ifs
    · exact lp_n_lt_pow n Ktot (Nat.lt_of_lt_of_le (by decide) h3_le)
    · exact h0_M
  have hcfg0_eq : P.runWithArgs (arity := 0) n Fin.elim0 0 =
      ⟨⟨0, by rw [hP_states]; exact hle0⟩, fun r => r0 ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩, []⟩ :=
    progConfig_eq rfl (funext fun r => congrArg (P.runWithArgs (arity := 0) n Fin.elim0 0).regs (Fin.ext rfl)) rfl
  -- Step 0: loadConst rOne 1 -> pc1
  have hi0 : P.instr ⟨0, by rw [hP_states]; exact hle0⟩ =
      .loadConst ⟨6, by rw [hP_regs]; exact Nat.lt_of_lt_of_le (by decide) hR⟩ 1 ⟨pc1, by rw [hP_states]; exact hlt1⟩ := by
    change (code[0]'hle0).toRegInstr code.length hS = _
    rw [show code[0]'hle0 = .loadConst rOne 1 pc1 from h0_c]
    exact toRegInstr_loadConst hS rfl rfl
  let regs1 : Fin R → ℕ := fun r => if r.1 = 6 then 1 else r0 r
  have hstep_init : P.stepConfig (P.runWithArgs (arity := 0) n Fin.elim0 0) =
      ⟨⟨pc1, by rw [hP_states]; exact hlt1⟩, regs1, []⟩ := by
    rw [hcfg0_eq]; dsimp [LogspaceProg.stepConfig]; erw [hi0]; dsimp only
    exact progConfig_eq rfl (funext fun r => by
      by_cases hr : r.1 = 6
      · have hrP : r = ⟨6, by rw [hP_regs]; exact Nat.lt_of_lt_of_le (by decide) hR⟩ := Fin.ext hr
        rw [hrP]; dsimp [regs1]
      · have hrP : r ≠ ⟨6, by rw [hP_regs]; exact Nat.lt_of_lt_of_le (by decide) hR⟩ := Fin.ne_of_val_ne hr
        dsimp [regs1]; rw [if_neg hrP, if_neg hr]) rfl
  have hregs1_bnd : ∀ r : Fin R, regs1 r < Mbound := fun r => by
    dsimp [regs1]; split_ifs; exact h1_M; exact hr0_bnd r
  -- B1: numInputs -> rNI
  have hB1 := lpRunSub0 (R := R) (scratchBase := 12) (by decide) Qni hQni hRni code hS rNI
    (by change (1 : ℕ) < 12; decide) pc1 hlt2 h1_s
    n Kout_ni Ktot Tni hK_ni hni_halt hni_bnd regs1
    (by dsimp [regs1, rN, r0, LogspaceProg.runWithArgs]) hregs1_bnd []
  obtain ⟨Δ1, h1_pc, h1_out, h1_ni, h1_pres, h1_bnd, h1_steps⟩ := hB1
  let cfg1 := P.stepConfig^[Δ1] ⟨⟨pc1, by rw [hP_states]; exact hlt1⟩, regs1, []⟩
  let r1 : Fin R → ℕ := fun r => cfg1.regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩
  have hcfg1_eq : cfg1 = ⟨⟨pc2, by rw [hP_states]; exact hlt2⟩, r1, []⟩ :=
    progConfig_eq (Fin.ext (congrArg Fin.val h1_pc)) (funext fun r => congrArg cfg1.regs (Fin.ext rfl)) h1_out
  -- B2: emit numInputs
  obtain ⟨Δ2, h2_pc, h2_out, h2_pres, h2_steps⟩ := dgEmitCopy hR code hS pc2 pc3 rNI
    (by change (1 : ℕ) ≠ 7; decide) hle2 hlt3 h2_c h2_e r1 [] Mbound h1_bnd
  let cfg2 := P.stepConfig^[Δ2] ⟨⟨pc2, by rw [hP_states]; exact hlt2⟩, r1, []⟩
  let r2 : Fin R → ℕ := fun r => cfg2.regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩
  have h2_out_eq : cfg2.out = encodeNatPF (C n).numInputs := by
    dsimp [cfg2]; rw [h2_out, List.nil_append, show r1 rNI = cfg1.regs rNI from rfl, h1_ni, hni_out]
  have hcfg2_eq : cfg2 = ⟨⟨pc3, by rw [hP_states]; exact hlt3⟩, r2, encodeNatPF (C n).numInputs⟩ :=
    progConfig_eq h2_pc (funext fun r => congrArg cfg2.regs (Fin.ext rfl)) h2_out_eq
  have hr2_bnd : ∀ r : Fin R, r2 r < Mbound := fun r => h2_steps Δ2 le_rfl r
  have hr2_pres : ∀ r : Fin R, r.1 < 12 → r.1 ≠ 1 → r.1 ≠ 7 → r2 r = regs1 r := fun r h12 h1 h7 => by
    have h2p : r2 r = r1 r := h2_pres r h7
    have h1p : r1 r = regs1 r := h1_pres r h12 (Fin.ne_of_val_ne (by simpa [rNI] using h1))
    exact h2p.trans h1p
  -- B3: numGates -> rNG
  have hB3 := lpRunSub0 (R := R) (scratchBase := 12) (by decide) Qng hQng hRng code hS rNG
    (by change (2 : ℕ) < 12; decide) pc3 hlt4 h3_s
    n Kout_ng Ktot Tng hK_ng hng_halt hng_bnd r2
    (by rw [hr2_pres rN (by change (0 : ℕ) < 12; decide) (by change (0 : ℕ) ≠ 1; decide) (by change (0 : ℕ) ≠ 7; decide)]
        dsimp [regs1, rN, r0, LogspaceProg.runWithArgs])
    hr2_bnd (encodeNatPF (C n).numInputs)
  obtain ⟨Δ3, h3_pc, h3_out, h3_ng, h3_pres, h3_bnd, h3_steps⟩ := hB3
  let cfg3 := P.stepConfig^[Δ3] ⟨⟨pc3, by rw [hP_states]; exact hlt3⟩, r2, encodeNatPF (C n).numInputs⟩
  let r3 : Fin R → ℕ := fun r => cfg3.regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩
  have hcfg3_eq : cfg3 = ⟨⟨pc4, by rw [hP_states]; exact hlt4⟩, r3, encodeNatPF (C n).numInputs⟩ :=
    progConfig_eq (Fin.ext (congrArg Fin.val h3_pc)) (funext fun r => congrArg cfg3.regs (Fin.ext rfl)) h3_out
  -- B4: emit numGates
  obtain ⟨Δ4, h4_pc, h4_out, h4_pres, h4_steps⟩ := dgEmitCopy hR code hS pc4 pc5 rNG
    (by change (2 : ℕ) ≠ 7; decide) hle4 hlt5 h4_c h4_e r3 (encodeNatPF (C n).numInputs) Mbound h3_bnd
  let cfg4 := P.stepConfig^[Δ4] ⟨⟨pc4, by rw [hP_states]; exact hlt4⟩, r3, encodeNatPF (C n).numInputs⟩
  let r4 : Fin R → ℕ := fun r => cfg4.regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩
  have h4_out_eq : cfg4.out = encodeNatPF (C n).numInputs ++ encodeNatPF (C n).numGates := by
    dsimp [cfg4]; rw [h4_out, show r3 rNG = cfg3.regs rNG from rfl, h3_ng, hng_out]
  have hcfg4_eq : cfg4 = ⟨⟨pc5, by rw [hP_states]; exact hlt5⟩, r4, encodeNatPF (C n).numInputs ++ encodeNatPF (C n).numGates⟩ :=
    progConfig_eq h4_pc (funext fun r => congrArg cfg4.regs (Fin.ext rfl)) h4_out_eq
  have hr4_bnd : ∀ r : Fin R, r4 r < Mbound := fun r => h4_steps Δ4 le_rfl r
  have hr4_pres : ∀ r : Fin R, r.1 < 12 → r.1 ≠ 1 → r.1 ≠ 2 → r.1 ≠ 7 → r4 r = regs1 r := fun r h12 h1 h2 h7 => by
    have h4p : r4 r = r3 r := h4_pres r h7
    have h3p : r3 r = r2 r := h3_pres r h12 (Fin.ne_of_val_ne (by simpa [rNG] using h2))
    exact h4p.trans (h3p.trans (hr2_pres r h12 h1 h7))
  have hr4_ng : r4 rNG = (C n).numGates := by
    have h4p : r4 rNG = r3 rNG := h4_pres rNG (by change (2 : ℕ) ≠ 7; decide)
    have h3p : r3 rNG = (Qng.runWithArgs n Fin.elim0 Tng).regs ⟨1, hQng⟩ := h3_ng
    exact h4p.trans (h3p.trans hng_out)
  -- B5: numOutputs -> rNO
  have hB5 := lpRunSub0 (R := R) (scratchBase := 12) (by decide) Qno hQno hRno code hS rNO
    (by change (3 : ℕ) < 12; decide) pc5 hlt6 h5_s
    n Kout_no Ktot Tno hK_no hno_halt hno_bnd r4
    (by rw [hr4_pres rN (by change (0 : ℕ) < 12; decide) (by change (0 : ℕ) ≠ 1; decide) (by change (0 : ℕ) ≠ 2; decide) (by change (0 : ℕ) ≠ 7; decide)]
        dsimp [regs1, rN, r0, LogspaceProg.runWithArgs])
    hr4_bnd (encodeNatPF (C n).numInputs ++ encodeNatPF (C n).numGates)
  obtain ⟨Δ5, h5_pc, h5_out, h5_no, h5_pres, h5_bnd, h5_steps⟩ := hB5
  let cfg5 := P.stepConfig^[Δ5] ⟨⟨pc5, by rw [hP_states]; exact hlt5⟩, r4, encodeNatPF (C n).numInputs ++ encodeNatPF (C n).numGates⟩
  let r5 : Fin R → ℕ := fun r => cfg5.regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩
  have hcfg5_eq : cfg5 = ⟨⟨pc6, by rw [hP_states]; exact hlt6⟩, r5, encodeNatPF (C n).numInputs ++ encodeNatPF (C n).numGates⟩ :=
    progConfig_eq (Fin.ext (congrArg Fin.val h5_pc)) (funext fun r => congrArg cfg5.regs (Fin.ext rfl)) h5_out
  -- B6: emit numOutputs
  let outHdr := encodeNatPF (C n).numInputs ++ encodeNatPF (C n).numGates ++ encodeNatPF (C n).numOutputs
  obtain ⟨Δ6, h6_pc, h6_out, h6_pres, h6_steps⟩ := dgEmitCopy hR code hS pc6 pc7 rNO
    (by change (3 : ℕ) ≠ 7; decide) hle6 hlt7 h6_c h6_e r5
    (encodeNatPF (C n).numInputs ++ encodeNatPF (C n).numGates) Mbound h5_bnd
  let cfg6 := P.stepConfig^[Δ6] ⟨⟨pc6, by rw [hP_states]; exact hlt6⟩, r5,
    encodeNatPF (C n).numInputs ++ encodeNatPF (C n).numGates⟩
  let r6 : Fin R → ℕ := fun r => cfg6.regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩
  have h6_out_eq : cfg6.out = outHdr := by
    dsimp [cfg6, outHdr]; rw [h6_out, show r5 rNO = cfg5.regs rNO from rfl, h5_no, hno_out]
  have hcfg6_eq : cfg6 = ⟨⟨pc7, by rw [hP_states]; exact hlt7⟩, r6, outHdr⟩ :=
    progConfig_eq h6_pc (funext fun r => congrArg cfg6.regs (Fin.ext rfl)) h6_out_eq
  have hr6_bnd : ∀ r : Fin R, r6 r < Mbound := fun r => h6_steps Δ6 le_rfl r
  have hr6_ng : r6 rNG = (C n).numGates := by
    have h6p : r6 rNG = r5 rNG := h6_pres rNG (by change (2 : ℕ) ≠ 7; decide)
    have h5p : r5 rNG = r4 rNG := h5_pres rNG (by change (2 : ℕ) < 12; decide) (Fin.ne_of_val_ne (by change (2 : ℕ) ≠ 3; decide))
    exact h6p.trans (h5p.trans hr4_ng)
  have hr6_no : r6 rNO = (C n).numOutputs := by
    have h6p : r6 rNO = r5 rNO := h6_pres rNO (by change (3 : ℕ) ≠ 7; decide)
    have h5p : r5 rNO = (Qno.runWithArgs n Fin.elim0 Tno).regs ⟨1, hQno⟩ := h5_no
    exact h6p.trans (h5p.trans hno_out)
  have hr6_n : r6 rN = n := by
    have h6p : r6 rN = r5 rN := h6_pres rN (by change (0 : ℕ) ≠ 7; decide)
    have h5p : r5 rN = r4 rN := h5_pres rN (by change (0 : ℕ) < 12; decide) (Fin.ne_of_val_ne (by change (0 : ℕ) ≠ 3; decide))
    rw [h6p, h5p, hr4_pres rN (by change (0 : ℕ) < 12; decide) (by change (0 : ℕ) ≠ 1; decide) (by change (0 : ℕ) ≠ 2; decide) (by change (0 : ℕ) ≠ 7; decide)]
    dsimp [regs1, rN, r0, LogspaceProg.runWithArgs]
  have hr6_one : r6 rOne = 1 := by
    have h6p : r6 rOne = r5 rOne := h6_pres rOne (by change (6 : ℕ) ≠ 7; decide)
    have h5p : r5 rOne = r4 rOne := h5_pres rOne (by change (6 : ℕ) < 12; decide) (Fin.ne_of_val_ne (by change (6 : ℕ) ≠ 3; decide))
    rw [h6p, h5p, hr4_pres rOne (by change (6 : ℕ) < 12; decide) (by change (6 : ℕ) ≠ 1; decide) (by change (6 : ℕ) ≠ 2; decide) (by change (6 : ℕ) ≠ 7; decide)]
    dsimp [regs1, rOne]
  -- B7: loadConst rIdx 0 -> pc8
  have hi7 : P.instr ⟨pc7, by rw [hP_states]; exact hlt7⟩ =
      .loadConst ⟨4, by rw [hP_regs]; exact Nat.lt_of_lt_of_le (by decide) hR⟩ 0 ⟨pc8, by rw [hP_states]; exact hlt8⟩ := by
    change (code[pc7]'hle7).toRegInstr code.length hS = _
    rw [show code[pc7]'hle7 = .loadConst rIdx 0 pc8 from h7_c]
    exact toRegInstr_loadConst hS rfl rfl
  let r7 : Fin R → ℕ := fun r => if r.1 = 4 then 0 else r6 r
  have hstep7 : P.stepConfig cfg6 = ⟨⟨pc8, by rw [hP_states]; exact hlt8⟩, r7, outHdr⟩ := by
    rw [hcfg6_eq]; dsimp [LogspaceProg.stepConfig]; rw [hi7]; dsimp only
    exact progConfig_eq rfl (funext fun r => by
      by_cases hr : r.1 = 4
      · have hrP : r = ⟨4, by rw [hP_regs]; exact Nat.lt_of_lt_of_le (by decide) hR⟩ := Fin.ext hr
        rw [hrP]; dsimp [r7]
      · have hrP : r ≠ ⟨4, by rw [hP_regs]; exact Nat.lt_of_lt_of_le (by decide) hR⟩ := Fin.ne_of_val_ne hr
        dsimp [r7]; rw [if_neg hrP, if_neg hr]) rfl
  have hr7_bnd : ∀ r : Fin R, r7 r < Mbound := fun r => by dsimp [r7]; split_ifs; exact h0_M; exact hr6_bnd r
  -- Gate loop (b8..b14)
  have hq_tag' : ∀ g : Fin (C n).numGates, ∃ T,
      Qtag.instr (Qtag.runWithArgs n ![g.1] T).pc = .halt ∧
      (Qtag.runWithArgs n ![g.1] T).regs ⟨2, hQtag⟩ = ((C n).gate g).tag ∧
      ∀ t ≤ T, ∀ r : Fin Qtag.numRegs, (Qtag.runWithArgs n ![g.1] t).regs r < (n + 2) ^ Kout_tag := fun g => by
    obtain ⟨T, h1, h2, h3⟩ := hrun_tag n ![g.1] (fun i => by fin_cases i; exact lt_trans g.2 hng_lt)
    exact ⟨T, h1, by simpa [g.2] using h2, h3⟩
  have hq_arg1' : ∀ g : Fin (C n).numGates, ∃ T,
      Qarg1.instr (Qarg1.runWithArgs n ![g.1] T).pc = .halt ∧
      (Qarg1.runWithArgs n ![g.1] T).regs ⟨2, hQarg1⟩ = ((C n).gate g).arg1 ∧
      ∀ t ≤ T, ∀ r : Fin Qarg1.numRegs, (Qarg1.runWithArgs n ![g.1] t).regs r < (n + 2) ^ Kout_arg1 := fun g => by
    obtain ⟨T, h1, h2, h3⟩ := hrun_arg1 n ![g.1] (fun i => by fin_cases i; exact lt_trans g.2 hng_lt)
    exact ⟨T, h1, by simpa [g.2] using h2, h3⟩
  have hq_arg2' : ∀ g : Fin (C n).numGates, ∃ T,
      Qarg2.instr (Qarg2.runWithArgs n ![g.1] T).pc = .halt ∧
      (Qarg2.runWithArgs n ![g.1] T).regs ⟨2, hQarg2⟩ = ((C n).gate g).arg2 ∧
      ∀ t ≤ T, ∀ r : Fin Qarg2.numRegs, (Qarg2.runWithArgs n ![g.1] t).regs r < (n + 2) ^ Kout_arg2 := fun g => by
    obtain ⟨T, h1, h2, h3⟩ := hrun_arg2 n ![g.1] (fun i => by fin_cases i; exact lt_trans g.2 hng_lt)
    exact ⟨T, h1, by simpa [g.2] using h2, h3⟩
  have hq_dep' : ∀ g : Fin (C n).numGates, ∃ T,
      Qdep.instr (Qdep.runWithArgs n ![g.1] T).pc = .halt ∧
      (Qdep.runWithArgs n ![g.1] T).regs ⟨2, hQdep⟩ = (C n).depth g ∧
      ∀ t ≤ T, ∀ r : Fin Qdep.numRegs, (Qdep.runWithArgs n ![g.1] t).regs r < (n + 2) ^ Kout_dep := fun g => by
    obtain ⟨T, h1, h2, h3⟩ := hrun_dep n ![g.1] (fun i => by fin_cases i; exact lt_trans g.2 hng_lt)
    exact ⟨T, h1, by simpa [g.2] using h2, h3⟩
  have hGate := dgGateLoop hR code hS Qtag Qarg1 Qarg2 Qdep hQtag hQarg1 hQarg2 hQdep
    hRtag hRarg1 hRarg2 hRdep pc8 pc9 pc10 pc11 pc12 pc13 pc14 pc15 rfl rfl rfl rfl rfl rfl
    hle14 hlt15
    hb8_0 hb8_1 hb8_2 hb9 hb10 hb11 hb12 hb13 hb14_c hb14_e hb14_a
    n (C n).numInputs (C n).numGates Mbound h4_M hng_M (C n).gate (C n).depth
    Ktot Kout_tag Kout_arg1 Kout_arg2 Kout_dep hK_tag hK_arg1 hK_arg2 hK_dep rfl
    hq_tag' hq_arg1' hq_arg2' hq_dep'
    (C n).numGates 0 (Nat.zero_le _) rfl r7
    (by dsimp [r7]; exact hr6_n)
    (by dsimp [r7]; exact hr6_ng)
    (by dsimp [r7])
    (by dsimp [r7]; exact hr6_one)
    hr7_bnd outHdr
  obtain ⟨ΔG, hG_pc, hG_out, hG_pres, hG_steps⟩ := hGate
  let cfgG := P.stepConfig^[ΔG] ⟨⟨pc8, by rw [hP_states]; exact hlt8⟩, r7, outHdr⟩
  let rG : Fin R → ℕ := fun r => cfgG.regs ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs.symm⟩
  let outGates := outHdr ++ ((List.finRange (C n).numGates).flatMap fun j =>
    encodeGateOp ((C n).gate j) ++ encodeNatPF ((C n).depth j))
  have hG_out_eq : cfgG.out = outGates := by
    dsimp [cfgG, outGates]; rw [hG_out]; simp [Fin.eta]
  have hcfgG_eq : cfgG = ⟨⟨pc15, by rw [hP_states]; exact hlt15⟩, rG, outGates⟩ :=
    progConfig_eq hG_pc (funext fun r => congrArg cfgG.regs (Fin.ext rfl)) hG_out_eq
  have hrG_bnd : ∀ r : Fin R, rG r < Mbound := fun r => hG_steps ΔG le_rfl r
  -- B15: loadConst rIdx 0 -> pc16
  have hi15 : P.instr ⟨pc15, by rw [hP_states]; exact hlt15⟩ =
      .loadConst ⟨4, by rw [hP_regs]; exact Nat.lt_of_lt_of_le (by decide) hR⟩ 0 ⟨pc16, by rw [hP_states]; exact hlt16⟩ := by
    change (code[pc15]'hle15).toRegInstr code.length hS = _
    rw [show code[pc15]'hle15 = .loadConst rIdx 0 pc16 from h15_c]
    exact toRegInstr_loadConst hS rfl rfl
  let r15 : Fin R → ℕ := fun r => if r.1 = 4 then 0 else rG r
  have hstep15 : P.stepConfig cfgG = ⟨⟨pc16, by rw [hP_states]; exact hlt16⟩, r15, outGates⟩ := by
    rw [hcfgG_eq]; dsimp [LogspaceProg.stepConfig]; rw [hi15]; dsimp only
    exact progConfig_eq rfl (funext fun r => by
      by_cases hr : r.1 = 4
      · have hrP : r = ⟨4, by rw [hP_regs]; exact Nat.lt_of_lt_of_le (by decide) hR⟩ := Fin.ext hr
        rw [hrP]; dsimp [r15]
      · have hrP : r ≠ ⟨4, by rw [hP_regs]; exact Nat.lt_of_lt_of_le (by decide) hR⟩ := Fin.ne_of_val_ne hr
        dsimp [r15]; rw [if_neg hrP, if_neg hr]) rfl
  have hr15_bnd : ∀ r : Fin R, r15 r < Mbound := fun r => by dsimp [r15]; split_ifs; exact h0_M; exact hrG_bnd r
  -- Output loop (b16..b18)
  have hq_og' : ∀ o : Fin (C n).numOutputs, ∃ T,
      Qog.instr (Qog.runWithArgs n ![o.1] T).pc = .halt ∧
      (Qog.runWithArgs n ![o.1] T).regs ⟨2, hQog⟩ = ((C n).outputGate o).1 ∧
      ∀ t ≤ T, ∀ r : Fin Qog.numRegs, (Qog.runWithArgs n ![o.1] t).regs r < (n + 2) ^ Kout_og := fun o => by
    obtain ⟨T, h1, h2, h3⟩ := hrun_og n ![o.1] (fun i => by fin_cases i; exact lt_trans o.2 hno_lt)
    exact ⟨T, h1, by simpa [o.2] using h2, h3⟩
  have hGp_N : rG rN = r7 rN := hG_pres rN (Or.inl (by change (0 : ℕ) ≤ 3; decide))
  have hGp_NO : rG rNO = r7 rNO := hG_pres rNO (Or.inl (by change (3 : ℕ) ≤ 3; decide))
  have hGp_One : rG rOne = r7 rOne := hG_pres rOne (Or.inr rfl)
  have hOut := dgOutLoop hR code hS Qog hQog hRog pc16 pc17 pc18 pc19 rfl rfl
    hle18 hlt19 hb16_0 hb16_1 hb16_2 hb17 hb18_e hb18_a
    n (C n).numOutputs Mbound hno_M (fun o => ((C n).outputGate o).1)
    Ktot Kout_og hK_og rfl hq_og'
    (C n).numOutputs 0 (Nat.zero_le _) rfl r15
    (by dsimp [r15]; rw [hGp_N]; dsimp [r7]; exact hr6_n)
    (by dsimp [r15]; rw [hGp_NO]; dsimp [r7]; exact hr6_no)
    (by dsimp [r15])
    (by dsimp [r15]; rw [hGp_One]; dsimp [r7]; exact hr6_one)
    hr15_bnd outGates
  obtain ⟨ΔO, hO_pc, hO_out, hO_steps⟩ := hOut
  have hi19 : P.instr ⟨pc19, by rw [hP_states]; exact hlt19⟩ = .halt := by
    change (code[pc19]'hle19).toRegInstr code.length hS = .halt
    rw [show code[pc19]'hle19 = .halt from h19_c]; rfl
  let s1 := 1 + Δ1
  let s2 := s1 + Δ2
  let s3 := s2 + Δ3
  let s4 := s3 + Δ4
  let s5 := s4 + Δ5
  let s6 := s5 + Δ6
  let s7 := s6 + 1
  let sG := s7 + ΔG
  let s15 := sG + 1
  let Ttot := s15 + ΔO
  have hm0 : P.stepConfig^[1] (P.runWithArgs (arity := 0) n Fin.elim0 0) =
      ⟨⟨pc1, by rw [hP_states]; exact hlt1⟩, regs1, []⟩ := by
    rw [Function.iterate_one]; exact hstep_init
  have hm1 : P.stepConfig^[s1] (P.runWithArgs (arity := 0) n Fin.elim0 0) = cfg1 := by
    dsimp only [s1]; rw [lpProg_step_add, hm0]
  have hm2 : P.stepConfig^[s2] (P.runWithArgs (arity := 0) n Fin.elim0 0) = cfg2 := by
    dsimp only [s2]; rw [lpProg_step_add, hm1, hcfg1_eq]
  have hm3 : P.stepConfig^[s3] (P.runWithArgs (arity := 0) n Fin.elim0 0) = cfg3 := by
    dsimp only [s3]; rw [lpProg_step_add, hm2, hcfg2_eq]
  have hm4 : P.stepConfig^[s4] (P.runWithArgs (arity := 0) n Fin.elim0 0) = cfg4 := by
    dsimp only [s4]; rw [lpProg_step_add, hm3, hcfg3_eq]
  have hm5 : P.stepConfig^[s5] (P.runWithArgs (arity := 0) n Fin.elim0 0) = cfg5 := by
    dsimp only [s5]; rw [lpProg_step_add, hm4, hcfg4_eq]
  have hm6 : P.stepConfig^[s6] (P.runWithArgs (arity := 0) n Fin.elim0 0) = cfg6 := by
    dsimp only [s6]; rw [lpProg_step_add, hm5, hcfg5_eq]
  have hm7 : P.stepConfig^[s7] (P.runWithArgs (arity := 0) n Fin.elim0 0) =
      ⟨⟨pc8, by rw [hP_states]; exact hlt8⟩, r7, outHdr⟩ := by
    change P.stepConfig^[s6 + 1] _ = _
    rw [lpProg_step_add, hm6, Function.iterate_one]; exact hstep7
  have hmG : P.stepConfig^[sG] (P.runWithArgs (arity := 0) n Fin.elim0 0) = cfgG := by
    dsimp only [sG]; rw [lpProg_step_add, hm7]
  have hm15 : P.stepConfig^[s15] (P.runWithArgs (arity := 0) n Fin.elim0 0) =
      ⟨⟨pc16, by rw [hP_states]; exact hlt16⟩, r15, outGates⟩ := by
    change P.stepConfig^[sG + 1] _ = _
    rw [lpProg_step_add, hmG, Function.iterate_one]; exact hstep15
  have hrun_end : P.runWithArgs (arity := 0) n Fin.elim0 Ttot =
      P.stepConfig^[ΔO] ⟨⟨pc16, by rw [hP_states]; exact hlt16⟩, r15, outGates⟩ := by
    rw [lpProg_runWithArgs_eq_iterate]
    change P.stepConfig^[s15 + ΔO] _ = _
    rw [lpProg_step_add, hm15]
  refine ⟨Ttot, ?_, ?_, ?_⟩
  · rw [hrun_end, hO_pc]; exact hi19
  · rw [hrun_end, hO_out]
    dsimp [outGates, outHdr, encodeBoolCircuit]
    simp [Fin.eta, List.append_assoc]
  · intro t ht r
    rw [lpProg_runWithArgs_eq_iterate]
    by_cases ht0 : t = 0
    · rcases ht0 with rfl; exact hr0_bnd ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
    · by_cases ht1 : t ≤ s1
      · rw [← Nat.add_sub_of_le (Nat.one_le_iff_ne_zero.mpr ht0), lpProg_step_add, hm0]
        exact (h1_steps (t - 1) (Nat.sub_le_iff_le_add'.mpr ht1)).2 ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
      · have hs1_le : s1 ≤ t := Nat.le_of_not_ge ht1
        by_cases ht2 : t ≤ s2
        · rw [← Nat.add_sub_of_le hs1_le, lpProg_step_add, hm1, hcfg1_eq]
          exact h2_steps (t - s1) (Nat.sub_le_iff_le_add'.mpr ht2) ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
        · have hs2_le : s2 ≤ t := Nat.le_of_not_ge ht2
          by_cases ht3 : t ≤ s3
          · rw [← Nat.add_sub_of_le hs2_le, lpProg_step_add, hm2, hcfg2_eq]
            exact (h3_steps (t - s2) (Nat.sub_le_iff_le_add'.mpr ht3)).2 ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
          · have hs3_le : s3 ≤ t := Nat.le_of_not_ge ht3
            by_cases ht4 : t ≤ s4
            · rw [← Nat.add_sub_of_le hs3_le, lpProg_step_add, hm3, hcfg3_eq]
              exact h4_steps (t - s3) (Nat.sub_le_iff_le_add'.mpr ht4) ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
            · have hs4_le : s4 ≤ t := Nat.le_of_not_ge ht4
              by_cases ht5 : t ≤ s5
              · rw [← Nat.add_sub_of_le hs4_le, lpProg_step_add, hm4, hcfg4_eq]
                exact (h5_steps (t - s4) (Nat.sub_le_iff_le_add'.mpr ht5)).2 ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
              · have hs5_le : s5 ≤ t := Nat.le_of_not_ge ht5
                by_cases ht6 : t ≤ s6
                · rw [← Nat.add_sub_of_le hs5_le, lpProg_step_add, hm5, hcfg5_eq]
                  exact h6_steps (t - s5) (Nat.sub_le_iff_le_add'.mpr ht6) ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
                · have hs7_le : s7 ≤ t := Nat.lt_of_not_ge ht6
                  by_cases htG : t ≤ sG
                  · rw [← Nat.add_sub_of_le hs7_le, lpProg_step_add, hm7]
                    exact hG_steps (t - s7) (Nat.sub_le_iff_le_add'.mpr htG) ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩
                  · have hs15_le : s15 ≤ t := Nat.lt_of_not_ge htG
                    rw [← Nat.add_sub_of_le hs15_le, lpProg_step_add, hm15]
                    exact hO_steps (t - s15) (Nat.sub_le_iff_le_add'.mpr ht) ⟨r.1, Nat.lt_of_lt_of_eq r.2 hP_regs⟩

/-- Any polynomial-size, `O(log² n)`-depth circuit family with `HasDirectCircuitGen` is
`IsLogspaceUniformNC2`.
*Proof hint*: Build one streaming `LogspaceProg` calling the `HasDirectCircuitGen` subroutines
to emit `encodeNatPF` of `numInputs, numGates, numOutputs`, loop `g = 0 .. numGates - 1`,
loop `o = 0 .. numOutputs - 1`, and apply `logspaceProg_compile_to_TM`. -/
theorem directCircuitGen_to_isLogspaceUniformNC2 (C : ℕ → BoolCircuit)
    (hgen : HasDirectCircuitGen C)
    (hsize : ∃ sizePoly : Polynomial ℕ, ∀ n : ℕ, (C n).size ≤ sizePoly.eval n)
    (hdepth : ∃ depthC : ℕ, ∀ n : ℕ, (C n).circuitDepth ≤ depthC * (Nat.log 2 (n + 2)) ^ 2) :
    IsLogspaceUniformNC2 C := by
  refine ⟨hsize, hdepth, ?_⟩
  obtain ⟨Qni, hQni, Kout_ni, hrun_ni⟩ := hgen.numInputs_comp 0
  obtain ⟨Qng, hQng, Kout_ng, hrun_ng⟩ := hgen.numGates_comp 0
  obtain ⟨Qno, hQno, Kout_no, hrun_no⟩ := hgen.numOutputs_comp 0
  obtain ⟨Qtag, hQtag, Kout_tag, hrun_tag⟩ := hgen.gateTag_comp Kout_ng
  obtain ⟨Qarg1, hQarg1, Kout_arg1, hrun_arg1⟩ := hgen.gateArg1_comp Kout_ng
  obtain ⟨Qarg2, hQarg2, Kout_arg2, hrun_arg2⟩ := hgen.gateArg2_comp Kout_ng
  obtain ⟨Qdep, hQdep, Kout_dep, hrun_dep⟩ := hgen.depth_comp Kout_ng
  obtain ⟨Qog, hQog, Kout_og, hrun_og⟩ := hgen.outputGate_comp Kout_no
  have hQni' : 1 < Qni.numRegs := hQni
  have hQng' : 1 < Qng.numRegs := hQng
  have hQno' : 1 < Qno.numRegs := hQno
  have hQtag' : 2 < Qtag.numRegs := hQtag
  have hQarg1' : 2 < Qarg1.numRegs := hQarg1
  have hQarg2' : 2 < Qarg2.numRegs := hQarg2
  have hQdep' : 2 < Qdep.numRegs := hQdep
  have hQog' : 2 < Qog.numRegs := hQog
  let bankSize := max Qni.numRegs (max Qng.numRegs (max Qno.numRegs
    (max Qtag.numRegs (max Qarg1.numRegs (max Qarg2.numRegs (max Qdep.numRegs Qog.numRegs))))))
  let R := 12 + bankSize
  have hR : 12 ≤ R := Nat.le_add_right 12 bankSize
  have hRni : 12 + Qni.numRegs ≤ R := Nat.add_le_add_left (le_max_left _ _) 12
  have hRng : 12 + Qng.numRegs ≤ R := Nat.add_le_add_left (le_max_of_le_right (le_max_left _ _)) 12
  have hRno : 12 + Qno.numRegs ≤ R := Nat.add_le_add_left (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) 12
  have hRtag : 12 + Qtag.numRegs ≤ R := Nat.add_le_add_left (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))) 12
  have hRarg1 : 12 + Qarg1.numRegs ≤ R := Nat.add_le_add_left (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))) 12
  have hRarg2 : 12 + Qarg2.numRegs ≤ R := Nat.add_le_add_left (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))) 12
  have hRdep : 12 + Qdep.numRegs ≤ R := Nat.add_le_add_left (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))))) 12
  have hRog : 12 + Qog.numRegs ≤ R := Nat.add_le_add_left (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))))) 12
  let Ktot := max 3 (max Kout_ni (max Kout_ng (max Kout_no
    (max Kout_tag (max Kout_arg1 (max Kout_arg2 (max Kout_dep Kout_og)))))))
  have h3_le : 3 ≤ Ktot := le_max_left _ _
  have hK_ni : Kout_ni ≤ Ktot := le_max_of_le_right (le_max_left _ _)
  have hK_ng : Kout_ng ≤ Ktot := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hK_no : Kout_no ≤ Ktot := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hK_tag : Kout_tag ≤ Ktot := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
  have hK_arg1 : Kout_arg1 ≤ Ktot := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))
  have hK_arg2 : Kout_arg2 ≤ Ktot := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))))
  have hK_dep : Kout_dep ≤ Ktot := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))))
  have hK_og : Kout_og ≤ Ktot := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))))))
  let code := directGenCode R hR Qni Qng Qno Qtag Qarg1 Qarg2 Qdep Qog
    hQni' hQng' hQno' hQtag' hQarg1' hQarg2' hQdep' hQog'
    hRni hRng hRno hRtag hRarg1 hRarg2 hRdep hRog
  have hcode_len := directGenCode_length R hR Qni Qng Qno Qtag Qarg1 Qarg2 Qdep Qog
    hQni' hQng' hQno' hQtag' hQarg1' hQarg2' hQdep' hQog'
    hRni hRng hRno hRtag hRarg1 hRarg2 hRdep hRog
  have hS : 0 < code.length := by rw [hcode_len]; exact Nat.add_pos_right _ Nat.one_pos
  let P := compileUProg R (Nat.lt_of_lt_of_le (by decide) hR) code hS
  obtain ⟨M, c_sp, hcomp⟩ := logspaceProg_compile_to_TM P Ktot
  refine ⟨M, c_sp, fun n => ?_⟩
  obtain ⟨Ttot, hrun⟩ := directCircuitGen_run C Qni Qng Qno Qtag Qarg1 Qarg2 Qdep Qog
    hQni' hQng' hQno' hQtag' hQarg1' hQarg2' hQdep' hQog'
    Kout_ni Kout_ng Kout_no Kout_tag Kout_arg1 Kout_arg2 Kout_dep Kout_og
    hrun_ni hrun_ng hrun_no hrun_tag hrun_arg1 hrun_arg2 hrun_dep hrun_og
    R hR hRni hRng hRno hRtag hRarg1 hRarg2 hRdep hRog
    Ktot h3_le hK_ni hK_ng hK_no hK_tag hK_arg1 hK_arg2 hK_dep hK_og
    code rfl hS n
  exact hcomp n Ttot (encodeBoolCircuit (C n)) hrun

/-! ### Concrete `BoolCircuit` Combinators -/

private lemma nat_div_add_lt_mul {a b c d : ℕ} (_ha : a < b) (hc : c < d) :
    (a * d + c) / d = a ∧ (a * d + c) % d = c := by
  have hd : 0 < d := by omega
  rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt hc, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  exact ⟨rfl, rfl⟩

lemma div_lt_of_lt_mul_left {a b c : ℕ} (h : a < b * c) : a / c < b :=
  Nat.div_lt_of_lt_mul (by rwa [mul_comm])

lemma div_div_lt_of_lt_mul3 {a b c d : ℕ} (h : a < b * c * d) : (a / d) / c < b :=
  div_lt_of_lt_mul_left (div_lt_of_lt_mul_left h)

/-- Constant output circuit (`nOutputs` gates of depth `0`). -/
def constCircuit (nInputs nOutputs : ℕ) (val : Fin nOutputs → Bool) : BoolCircuit where
  numInputs := nInputs
  numGates := nOutputs
  numOutputs := nOutputs
  gate := fun o => .const (val o)
  outputGate := id
  depth := fun _ => 0
  acyclic := fun _ => trivial

@[simp] lemma constCircuit_numInputs (ni no : ℕ) (v : Fin no → Bool) :
    (constCircuit ni no v).numInputs = ni := rfl
@[simp] lemma constCircuit_numOutputs (ni no : ℕ) (v : Fin no → Bool) :
    (constCircuit ni no v).numOutputs = no := rfl

/-- Wire routing / fanout / permutation circuit (`nOutputs` gates of depth `0`). -/
def wirePermCircuit (nInputs nOutputs : ℕ) (f : Fin nOutputs → Fin nInputs) : BoolCircuit where
  numInputs := nInputs
  numGates := nOutputs
  numOutputs := nOutputs
  gate := fun o => .input (f o)
  outputGate := id
  depth := fun _ => 0
  acyclic := fun _ => trivial

@[simp] lemma wirePermCircuit_numInputs (ni no : ℕ) (f : Fin no → Fin ni) :
    (wirePermCircuit ni no f).numInputs = ni := rfl
@[simp] lemma wirePermCircuit_numOutputs (ni no : ℕ) (f : Fin no → Fin ni) :
    (wirePermCircuit ni no f).numOutputs = no := rfl

/-- Bitwise unary NOT circuit (`2 * b` gates, depth `1`). -/
def bitwiseNotCircuit (b : ℕ) : BoolCircuit where
  numInputs := b
  numGates := 2 * b
  numOutputs := b
  gate := fun g =>
    if h : g.1 < b then .input ⟨g.1, h⟩
    else .not ⟨g.1 - b, by omega⟩
  outputGate := fun o => ⟨b + o.1, by omega⟩
  depth := fun g => if g.1 < b then 0 else 1
  acyclic := fun g => by
    split_ifs with h
    · exact trivial
    · dsimp only [GateOp.Acyclic]
      have hlt : g.1 - b < b := by omega
      simp [hlt]

@[simp] lemma bitwiseNotCircuit_numInputs (b : ℕ) : (bitwiseNotCircuit b).numInputs = b := rfl
@[simp] lemma bitwiseNotCircuit_numOutputs (b : ℕ) : (bitwiseNotCircuit b).numOutputs = b := rfl

/-- Bitwise binary gate array (`and` if `isAnd`, else `or`) on two `b`-bit vectors (`2*b → b`). -/
def bitwiseOpCircuit (b : ℕ) (isAnd : Bool) : BoolCircuit where
  numInputs := 2 * b
  numGates := 3 * b
  numOutputs := b
  gate := fun g =>
    if h : g.1 < 2 * b then .input ⟨g.1, h⟩
    else
      let o : ℕ := g.1 - 2 * b
      let g₁ : Fin (3 * b) := ⟨o, by omega⟩
      let g₂ : Fin (3 * b) := ⟨b + o, by omega⟩
      if isAnd then .and g₁ g₂ else .or g₁ g₂
  outputGate := fun o => ⟨2 * b + o.1, by omega⟩
  depth := fun g => if g.1 < 2 * b then 0 else 1
  acyclic := fun g => by
    by_cases h : g.1 < 2 * b
    · simp only [dif_pos h, GateOp.Acyclic]
    · cases isAnd <;>
        simp only [dif_neg h, if_neg h, Bool.false_eq_true, ↓reduceIte, GateOp.Acyclic] <;>
        exact ⟨by simp [show g.1 - 2 * b < 2 * b by omega],
               by simp [show b + (g.1 - 2 * b) < 2 * b by omega]⟩

@[simp] lemma bitwiseOpCircuit_numInputs (b : ℕ) (a : Bool) :
    (bitwiseOpCircuit b a).numInputs = 2 * b := rfl
@[simp] lemma bitwiseOpCircuit_numOutputs (b : ℕ) (a : Bool) :
    (bitwiseOpCircuit b a).numOutputs = b := rfl

/-- Compose `C₁` followed by `C₂`, where each input `i` of `C₂` reads either an original input
(`Sum.inl j`) or an output of `C₁` (`Sum.inr o`). -/
def composeCircuit (C₁ C₂ : BoolCircuit)
    (wire : Fin C₂.numInputs → Fin C₁.numInputs ⊕ Fin C₁.numOutputs) : BoolCircuit where
  numInputs := C₁.numInputs
  numGates := C₁.numGates + C₂.numGates
  numOutputs := C₂.numOutputs
  gate := fun g =>
    if h : g.1 < C₁.numGates then
      match C₁.gate ⟨g.1, h⟩ with
      | .const b => .const b
      | .input i => .input i
      | .not c => .not ⟨c.1, by omega⟩
      | .and c₁ c₂ => .and ⟨c₁.1, by omega⟩ ⟨c₂.1, by omega⟩
      | .or c₁ c₂ => .or ⟨c₁.1, by omega⟩ ⟨c₂.1, by omega⟩
    else
      match C₂.gate ⟨g.1 - C₁.numGates, by omega⟩ with
      | .const b => .const b
      | .input i =>
        match wire i with
        | Sum.inl j => .input j
        | Sum.inr o =>
          let out := C₁.outputGate o
          .and ⟨out.1, by omega⟩ ⟨out.1, by omega⟩
      | .not c => .not ⟨C₁.numGates + c.1, by omega⟩
      | .and c₁ c₂ => .and ⟨C₁.numGates + c₁.1, by omega⟩ ⟨C₁.numGates + c₂.1, by omega⟩
      | .or c₁ c₂ => .or ⟨C₁.numGates + c₁.1, by omega⟩ ⟨C₁.numGates + c₂.1, by omega⟩
  outputGate := fun o => ⟨C₁.numGates + (C₂.outputGate o).1, by omega⟩
  depth := fun g =>
    if h : g.1 < C₁.numGates then C₁.depth ⟨g.1, h⟩
    else C₁.circuitDepth + 1 + C₂.depth ⟨g.1 - C₁.numGates, by omega⟩
  acyclic := fun g => by
    by_cases h : g.1 < C₁.numGates
    · have ha := C₁.acyclic ⟨g.1, h⟩
      cases hg : C₁.gate ⟨g.1, h⟩ with
      | const b => simp only [dif_pos h, hg, GateOp.Acyclic]
      | input i => simp only [dif_pos h, hg, GateOp.Acyclic]
      | not c =>
        rw [hg] at ha; dsimp only [GateOp.Acyclic] at ha
        simp only [dif_pos h, hg, dif_pos c.2, GateOp.Acyclic]; exact ha
      | and c₁ c₂ =>
        rw [hg] at ha; dsimp only [GateOp.Acyclic] at ha
        simp only [dif_pos h, hg, dif_pos c₁.2, dif_pos c₂.2, GateOp.Acyclic]; exact ha
      | or c₁ c₂ =>
        rw [hg] at ha; dsimp only [GateOp.Acyclic] at ha
        simp only [dif_pos h, hg, dif_pos c₁.2, dif_pos c₂.2, GateOp.Acyclic]; exact ha
    · have ha := C₂.acyclic ⟨g.1 - C₁.numGates, by omega⟩
      cases hg : C₂.gate ⟨g.1 - C₁.numGates, by omega⟩ with
      | const b => simp only [dif_neg h, hg, GateOp.Acyclic]
      | input i =>
        simp only [dif_neg h, hg]
        cases hw : wire i with
        | inl j => simp only [GateOp.Acyclic]
        | inr o =>
          simp only [GateOp.Acyclic, dif_pos (C₁.outputGate o).2, Fin.eta]
          have hle := C₁.depth_le_circuitDepth (C₁.outputGate o)
          omega
      | not c =>
        rw [hg] at ha; dsimp only [GateOp.Acyclic] at ha
        simp only [dif_neg h, hg, dif_neg (by omega : ¬ C₁.numGates + c.1 < C₁.numGates),
          GateOp.Acyclic]
        have h1 : C₁.numGates + c.1 - C₁.numGates = c.1 := by omega
        simp only [h1, Fin.eta]; omega
      | and c₁ c₂ =>
        rw [hg] at ha; dsimp only [GateOp.Acyclic] at ha
        simp only [dif_neg h, hg, dif_neg (by omega : ¬ C₁.numGates + c₁.1 < C₁.numGates),
          dif_neg (by omega : ¬ C₁.numGates + c₂.1 < C₁.numGates), GateOp.Acyclic]
        have h1 : C₁.numGates + c₁.1 - C₁.numGates = c₁.1 := by omega
        have h2 : C₁.numGates + c₂.1 - C₁.numGates = c₂.1 := by omega
        simp only [h1, h2, Fin.eta]; omega
      | or c₁ c₂ =>
        rw [hg] at ha; dsimp only [GateOp.Acyclic] at ha
        simp only [dif_neg h, hg, dif_neg (by omega : ¬ C₁.numGates + c₁.1 < C₁.numGates),
          dif_neg (by omega : ¬ C₁.numGates + c₂.1 < C₁.numGates), GateOp.Acyclic]
        have h1 : C₁.numGates + c₁.1 - C₁.numGates = c₁.1 := by omega
        have h2 : C₁.numGates + c₂.1 - C₁.numGates = c₂.1 := by omega
        simp only [h1, h2, Fin.eta]; omega

@[simp] lemma composeCircuit_numInputs (C₁ C₂ : BoolCircuit)
    (w : Fin C₂.numInputs → Fin C₁.numInputs ⊕ Fin C₁.numOutputs) :
    (composeCircuit C₁ C₂ w).numInputs = C₁.numInputs := rfl
@[simp] lemma composeCircuit_numOutputs (C₁ C₂ : BoolCircuit)
    (w : Fin C₂.numInputs → Fin C₁.numInputs ⊕ Fin C₁.numOutputs) :
    (composeCircuit C₁ C₂ w).numOutputs = C₂.numOutputs := rfl

/-- Parallel composition of two circuits `C₁` and `C₂` on disjoint inputs. -/
def parCircuit (C₁ C₂ : BoolCircuit) : BoolCircuit where
  numInputs := C₁.numInputs + C₂.numInputs
  numGates := C₁.numGates + C₂.numGates
  numOutputs := C₁.numOutputs + C₂.numOutputs
  gate := fun g =>
    if h : g.1 < C₁.numGates then
      match C₁.gate ⟨g.1, h⟩ with
      | .const b => .const b
      | .input i => .input ⟨i.1, by omega⟩
      | .not c => .not ⟨c.1, by omega⟩
      | .and c₁ c₂ => .and ⟨c₁.1, by omega⟩ ⟨c₂.1, by omega⟩
      | .or c₁ c₂ => .or ⟨c₁.1, by omega⟩ ⟨c₂.1, by omega⟩
    else
      match C₂.gate ⟨g.1 - C₁.numGates, by omega⟩ with
      | .const b => .const b
      | .input i => .input ⟨C₁.numInputs + i.1, by omega⟩
      | .not c => .not ⟨C₁.numGates + c.1, by omega⟩
      | .and c₁ c₂ => .and ⟨C₁.numGates + c₁.1, by omega⟩ ⟨C₁.numGates + c₂.1, by omega⟩
      | .or c₁ c₂ => .or ⟨C₁.numGates + c₁.1, by omega⟩ ⟨C₁.numGates + c₂.1, by omega⟩
  outputGate := fun o =>
    if h : o.1 < C₁.numOutputs then ⟨(C₁.outputGate ⟨o.1, h⟩).1, by omega⟩
    else ⟨C₁.numGates + (C₂.outputGate ⟨o.1 - C₁.numOutputs, by omega⟩).1, by omega⟩
  depth := fun g =>
    if h : g.1 < C₁.numGates then C₁.depth ⟨g.1, h⟩
    else C₂.depth ⟨g.1 - C₁.numGates, by omega⟩
  acyclic := fun g => by
    by_cases h : g.1 < C₁.numGates
    · have ha := C₁.acyclic ⟨g.1, h⟩
      cases hg : C₁.gate ⟨g.1, h⟩ with
      | const b => simp only [dif_pos h, hg, GateOp.Acyclic]
      | input i => simp only [dif_pos h, hg, GateOp.Acyclic]
      | not c =>
        rw [hg] at ha; dsimp only [GateOp.Acyclic] at ha
        simp only [dif_pos h, hg, dif_pos c.2, GateOp.Acyclic]; exact ha
      | and c₁ c₂ =>
        rw [hg] at ha; dsimp only [GateOp.Acyclic] at ha
        simp only [dif_pos h, hg, dif_pos c₁.2, dif_pos c₂.2, GateOp.Acyclic]; exact ha
      | or c₁ c₂ =>
        rw [hg] at ha; dsimp only [GateOp.Acyclic] at ha
        simp only [dif_pos h, hg, dif_pos c₁.2, dif_pos c₂.2, GateOp.Acyclic]; exact ha
    · have ha := C₂.acyclic ⟨g.1 - C₁.numGates, by omega⟩
      cases hg : C₂.gate ⟨g.1 - C₁.numGates, by omega⟩ with
      | const b => simp only [dif_neg h, hg, GateOp.Acyclic]
      | input i => simp only [dif_neg h, hg, GateOp.Acyclic]
      | not c =>
        rw [hg] at ha; dsimp only [GateOp.Acyclic] at ha
        simp only [dif_neg h, hg, dif_neg (by omega : ¬ C₁.numGates + c.1 < C₁.numGates),
          GateOp.Acyclic]
        have h1 : C₁.numGates + c.1 - C₁.numGates = c.1 := by omega
        simp only [h1, Fin.eta]; exact ha
      | and c₁ c₂ =>
        rw [hg] at ha; dsimp only [GateOp.Acyclic] at ha
        simp only [dif_neg h, hg, dif_neg (by omega : ¬ C₁.numGates + c₁.1 < C₁.numGates),
          dif_neg (by omega : ¬ C₁.numGates + c₂.1 < C₁.numGates), GateOp.Acyclic]
        have h1 : C₁.numGates + c₁.1 - C₁.numGates = c₁.1 := by omega
        have h2 : C₁.numGates + c₂.1 - C₁.numGates = c₂.1 := by omega
        simp only [h1, h2, Fin.eta]; exact ha
      | or c₁ c₂ =>
        rw [hg] at ha; dsimp only [GateOp.Acyclic] at ha
        simp only [dif_neg h, hg, dif_neg (by omega : ¬ C₁.numGates + c₁.1 < C₁.numGates),
          dif_neg (by omega : ¬ C₁.numGates + c₂.1 < C₁.numGates), GateOp.Acyclic]
        have h1 : C₁.numGates + c₁.1 - C₁.numGates = c₁.1 := by omega
        have h2 : C₁.numGates + c₂.1 - C₁.numGates = c₂.1 := by omega
        simp only [h1, h2, Fin.eta]; exact ha

@[simp] lemma parCircuit_numInputs (C₁ C₂ : BoolCircuit) :
    (parCircuit C₁ C₂).numInputs = C₁.numInputs + C₂.numInputs := rfl
@[simp] lemma parCircuit_numOutputs (C₁ C₂ : BoolCircuit) :
    (parCircuit C₁ C₂).numOutputs = C₁.numOutputs + C₂.numOutputs := rfl

/-- Parallel composition of `C₁` and `C₂` sharing the same `numInputs`. -/
def shareParCircuit (C₁ C₂ : BoolCircuit) (_h : C₁.numInputs = C₂.numInputs) : BoolCircuit :=
  let c := parCircuit C₁ C₂
  { numInputs := C₁.numInputs
    numGates := c.numGates
    numOutputs := c.numOutputs
    gate := fun g =>
      match c.gate g with
      | .const b => .const b
      | .input i => .input ⟨if i.1 < C₁.numInputs then i.1 else i.1 - C₁.numInputs, by
          split_ifs with hi
          · exact hi
          · have hi2 : i.1 < C₁.numInputs + C₂.numInputs := i.2; omega⟩
      | .not g₁ => .not g₁
      | .and g₁ g₂ => .and g₁ g₂
      | .or g₁ g₂ => .or g₁ g₂
    outputGate := c.outputGate
    depth := c.depth
    acyclic := fun g => by
      have ha := c.acyclic g
      cases hg : c.gate g with
      | const b => simp only [GateOp.Acyclic]
      | input i => simp only [GateOp.Acyclic]
      | not g₁ => rw [hg] at ha; simpa only [hg, GateOp.Acyclic] using ha
      | and g₁ g₂ => rw [hg] at ha; simpa only [hg, GateOp.Acyclic] using ha
      | or g₁ g₂ => rw [hg] at ha; simpa only [hg, GateOp.Acyclic] using ha }

@[simp] lemma shareParCircuit_numInputs (C₁ C₂ : BoolCircuit) (h : C₁.numInputs = C₂.numInputs) :
    (shareParCircuit C₁ C₂ h).numInputs = C₁.numInputs := rfl
@[simp] lemma shareParCircuit_numOutputs (C₁ C₂ : BoolCircuit) (h : C₁.numInputs = C₂.numInputs) :
    (shareParCircuit C₁ C₂ h).numOutputs = C₁.numOutputs + C₂.numOutputs := rfl

/-- Replicate `k` disjoint parallel copies of a single circuit `C`. -/
def parReplicateCircuit (k : ℕ) (C : BoolCircuit) : BoolCircuit :=
  let copySize := max C.numGates 1
  { numInputs := k * C.numInputs
    numGates := k * copySize
    numOutputs := k * C.numOutputs
    gate := fun g =>
      let idx := g.1 / copySize
      let loc := g.1 % copySize
      let base := idx * copySize
      have hidx : idx < k := div_lt_of_lt_mul_left g.2
      if hloc : loc < C.numGates then
        match C.gate ⟨loc, hloc⟩ with
        | .const b => .const b
        | .input i => .input ⟨idx * C.numInputs + i.1, by nlinarith [i.2]⟩
        | .not c => .not ⟨base + c.1, by
            dsimp only [base]
            have hcopy : C.numGates ≤ copySize := le_max_left _ _
            have hc : c.1 < C.numGates := c.2
            nlinarith [hidx]⟩
        | .and c₁ c₂ => .and
            ⟨base + c₁.1, by
              dsimp only [base]
              have hcopy : C.numGates ≤ copySize := le_max_left _ _
              have hc1 : c₁.1 < C.numGates := c₁.2
              nlinarith [hidx]⟩
            ⟨base + c₂.1, by
              dsimp only [base]
              have hcopy : C.numGates ≤ copySize := le_max_left _ _
              have hc2 : c₂.1 < C.numGates := c₂.2
              nlinarith [hidx]⟩
        | .or c₁ c₂ => .or
            ⟨base + c₁.1, by
              dsimp only [base]
              have hcopy : C.numGates ≤ copySize := le_max_left _ _
              have hc1 : c₁.1 < C.numGates := c₁.2
              nlinarith [hidx]⟩
            ⟨base + c₂.1, by
              dsimp only [base]
              have hcopy : C.numGates ≤ copySize := le_max_left _ _
              have hc2 : c₂.1 < C.numGates := c₂.2
              nlinarith [hidx]⟩
      else .const false
    outputGate := fun o =>
      if hho0 : C.numOutputs = 0 then ⟨0, by
        have hk : 0 < k := by
          by_contra hk0; have : k = 0 := by omega
          subst this; exact Fin.elim0 (by simpa [zero_mul] using o)
        exact Nat.mul_pos hk (by omega)⟩
      else
        let idx := o.1 / C.numOutputs
        let locO : Fin C.numOutputs := ⟨o.1 % C.numOutputs, Nat.mod_lt _ (Nat.pos_of_ne_zero hho0)⟩
        have hidx : idx < k := div_lt_of_lt_mul_left o.2
        ⟨idx * copySize + (C.outputGate locO).1, by
          have hcopy : C.numGates ≤ copySize := le_max_left _ _
          have hout : (C.outputGate locO).1 < C.numGates := (C.outputGate locO).2
          nlinarith [hidx]⟩
    depth := fun g =>
      let loc := g.1 % copySize
      if hloc : loc < C.numGates then C.depth ⟨loc, hloc⟩ else 0
    acyclic := fun g => by
      have hidx : g.1 / copySize < k := div_lt_of_lt_mul_left g.2
      by_cases hloc : g.1 % copySize < C.numGates
      · have ha := C.acyclic ⟨g.1 % copySize, hloc⟩
        cases hg : C.gate ⟨g.1 % copySize, hloc⟩ with
        | const b => simp only [dif_pos hloc, hg, GateOp.Acyclic]
        | input i => simp only [dif_pos hloc, hg, GateOp.Acyclic]
        | not c =>
          rw [hg] at ha; dsimp only [GateOp.Acyclic] at ha
          simp only [dif_pos hloc, hg, GateOp.Acyclic]
          have hc : c.1 < copySize := lt_of_lt_of_le c.2 (le_max_left _ _)
          have hmod := nat_div_add_lt_mul hidx hc
          rw [dif_pos (by rw [hmod.2]; exact c.2)]
          have hfin : (⟨(g.1 / copySize * copySize + c.1) % copySize,
            by rw [hmod.2]; exact c.2⟩ : Fin C.numGates) = c := Fin.ext hmod.2
          rw [hfin]; exact ha
        | and c₁ c₂ =>
          rw [hg] at ha; dsimp only [GateOp.Acyclic] at ha
          simp only [dif_pos hloc, hg, GateOp.Acyclic]
          have hc1 : c₁.1 < copySize := lt_of_lt_of_le c₁.2 (le_max_left _ _)
          have hc2 : c₂.1 < copySize := lt_of_lt_of_le c₂.2 (le_max_left _ _)
          have hm1 := nat_div_add_lt_mul hidx hc1
          have hm2 := nat_div_add_lt_mul hidx hc2
          refine ⟨?_, ?_⟩
          · rw [dif_pos (by rw [hm1.2]; exact c₁.2)]
            have hfin : (⟨(g.1 / copySize * copySize + c₁.1) % copySize,
              by rw [hm1.2]; exact c₁.2⟩ : Fin C.numGates) = c₁ := Fin.ext hm1.2
            rw [hfin]; exact ha.1
          · rw [dif_pos (by rw [hm2.2]; exact c₂.2)]
            have hfin : (⟨(g.1 / copySize * copySize + c₂.1) % copySize,
              by rw [hm2.2]; exact c₂.2⟩ : Fin C.numGates) = c₂ := Fin.ext hm2.2
            rw [hfin]; exact ha.2
        | or c₁ c₂ =>
          rw [hg] at ha; dsimp only [GateOp.Acyclic] at ha
          simp only [dif_pos hloc, hg, GateOp.Acyclic]
          have hc1 : c₁.1 < copySize := lt_of_lt_of_le c₁.2 (le_max_left _ _)
          have hc2 : c₂.1 < copySize := lt_of_lt_of_le c₂.2 (le_max_left _ _)
          have hm1 := nat_div_add_lt_mul hidx hc1
          have hm2 := nat_div_add_lt_mul hidx hc2
          refine ⟨?_, ?_⟩
          · rw [dif_pos (by rw [hm1.2]; exact c₁.2)]
            have hfin : (⟨(g.1 / copySize * copySize + c₁.1) % copySize,
              by rw [hm1.2]; exact c₁.2⟩ : Fin C.numGates) = c₁ := Fin.ext hm1.2
            rw [hfin]; exact ha.1
          · rw [dif_pos (by rw [hm2.2]; exact c₂.2)]
            have hfin : (⟨(g.1 / copySize * copySize + c₂.1) % copySize,
              by rw [hm2.2]; exact c₂.2⟩ : Fin C.numGates) = c₂ := Fin.ext hm2.2
            rw [hfin]; exact ha.2
      · simp only [dif_neg hloc, GateOp.Acyclic] }

@[simp] lemma parReplicateCircuit_numInputs (k : ℕ) (C : BoolCircuit) :
    (parReplicateCircuit k C).numInputs = k * C.numInputs := rfl
@[simp] lemma parReplicateCircuit_numOutputs (k : ℕ) (C : BoolCircuit) :
    (parReplicateCircuit k C).numOutputs = k * C.numOutputs := rfl

lemma mul_add_lt_mul_left {a k c M : ℕ} (ha : a < k) (hc : c < M) :
    a * M + c < k * M := by
  calc a * M + c < a * M + M := Nat.add_lt_add_left hc _
    _ = (a + 1) * M := by ring
    _ ≤ k * M := Nat.mul_le_mul_right M ha

/-- Parallel array of `k` parameterized circuits sharing the same `numInputs`. -/
def shareParArrayCircuit (ni ho k : ℕ) (C : Fin k → BoolCircuit)
    (hni : ∀ i, (C i).numInputs = ni) (hho : ∀ i, (C i).numOutputs = ho) : BoolCircuit :=
  let ng : ℕ := ((List.finRange k).map fun i => (C i).numGates).foldl max 0
  let copySize := max ng 1
  have hng : ∀ i : Fin k, (C i).numGates ≤ ng := by
    intro i
    have hmem : (C i).numGates ∈ (List.finRange k).map fun i => (C i).numGates :=
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have hfold : ∀ (l : List ℕ) (a : ℕ), (∀ x ∈ l, x ≤ l.foldl max a) ∧ a ≤ l.foldl max a := by
      intro l
      induction l with
      | nil => intro a; exact ⟨fun _ hx => by simp at hx, le_rfl⟩
      | cons y ys ih =>
        intro a
        simp only [List.foldl_cons]
        have hrec := ih (max a y)
        refine ⟨fun x hx => ?_, (le_max_left a y).trans hrec.2⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact (le_max_right a x).trans hrec.2
        · exact hrec.1 x hx'
    exact (hfold _ 0).1 _ hmem
  { numInputs := ni
    numGates := k * copySize
    numOutputs := k * ho
    gate := fun g =>
      let idx : Fin k := ⟨g.1 / copySize, div_lt_of_lt_mul_left g.2⟩
      let loc := g.1 % copySize
      let base := idx.1 * copySize
      if hloc : loc < (C idx).numGates then
        match (C idx).gate ⟨loc, hloc⟩ with
        | .const b => .const b
        | .input j => .input ⟨j.1, by rw [← hni idx]; exact j.2⟩
        | .not c => .not ⟨base + c.1, mul_add_lt_mul_left idx.2
            (Nat.lt_of_lt_of_le c.2 ((hng idx).trans (le_max_left _ _)))⟩
        | .and c₁ c₂ => .and
            ⟨base + c₁.1, mul_add_lt_mul_left idx.2
              (Nat.lt_of_lt_of_le c₁.2 ((hng idx).trans (le_max_left _ _)))⟩
            ⟨base + c₂.1, mul_add_lt_mul_left idx.2
              (Nat.lt_of_lt_of_le c₂.2 ((hng idx).trans (le_max_left _ _)))⟩
        | .or c₁ c₂ => .or
            ⟨base + c₁.1, mul_add_lt_mul_left idx.2
              (Nat.lt_of_lt_of_le c₁.2 ((hng idx).trans (le_max_left _ _)))⟩
            ⟨base + c₂.1, mul_add_lt_mul_left idx.2
              (Nat.lt_of_lt_of_le c₂.2 ((hng idx).trans (le_max_left _ _)))⟩
      else .const false
    outputGate := fun o =>
      if hho0 : ho = 0 then ⟨0, by
        have hk : 0 < k := by
          by_contra hk0; have : k = 0 := by omega
          subst this; exact Fin.elim0 (by simpa [zero_mul] using o)
        exact Nat.mul_pos hk (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))⟩
      else
        let idx : Fin k := ⟨o.1 / ho, div_lt_of_lt_mul_left o.2⟩
        let locO : Fin (C idx).numOutputs := ⟨o.1 % ho, by
          rw [hho idx]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero hho0)⟩
        ⟨idx.1 * copySize + ((C idx).outputGate locO).1, mul_add_lt_mul_left idx.2
          (Nat.lt_of_lt_of_le ((C idx).outputGate locO).2 ((hng idx).trans (le_max_left _ _)))⟩
    depth := fun g =>
      let idx : Fin k := ⟨g.1 / copySize, div_lt_of_lt_mul_left g.2⟩
      let loc := g.1 % copySize
      if hloc : loc < (C idx).numGates then (C idx).depth ⟨loc, hloc⟩ else 0
    acyclic := fun g => by
      have hidx_lt : g.1 / copySize < k := div_lt_of_lt_mul_left g.2
      have hdep : ∀ (i₁ i₂ : Fin k) (_hi : i₁ = i₂)
          (x : Fin (C i₁).numGates) (y : Fin (C i₂).numGates),
          x.1 = y.1 → (C i₁).depth x = (C i₂).depth y := by
        rintro i₁ _ rfl x y hxy; cases Fin.ext hxy; rfl
      have depth_child :
          ∀ (c : Fin (C ⟨g.1 / copySize, hidx_lt⟩).numGates)
            (hp : g.1 / copySize * copySize + c.1 < k * copySize),
            (if h' : (g.1 / copySize * copySize + c.1) % copySize <
                (C ⟨(g.1 / copySize * copySize + c.1) / copySize, div_lt_of_lt_mul_left hp⟩).numGates then
              (C ⟨(g.1 / copySize * copySize + c.1) / copySize, div_lt_of_lt_mul_left hp⟩).depth
                ⟨(g.1 / copySize * copySize + c.1) % copySize, h'⟩
            else 0) = (C ⟨g.1 / copySize, hidx_lt⟩).depth c := by
        intro c hp
        have hc : c.1 < copySize :=
          Nat.lt_of_lt_of_le c.2 ((hng ⟨g.1 / copySize, hidx_lt⟩).trans (le_max_left _ _))
        have hm := nat_div_add_lt_mul hidx_lt hc
        have hidx_eq : (⟨(g.1 / copySize * copySize + c.1) / copySize, div_lt_of_lt_mul_left hp⟩ : Fin k) =
            ⟨g.1 / copySize, hidx_lt⟩ := Fin.ext hm.1
        have hlt' : (g.1 / copySize * copySize + c.1) % copySize <
            (C ⟨(g.1 / copySize * copySize + c.1) / copySize, div_lt_of_lt_mul_left hp⟩).numGates := by
          rw [hidx_eq, hm.2]; exact c.2
        rw [dif_pos hlt']
        exact hdep _ _ hidx_eq _ _ hm.2
      by_cases hloc : g.1 % copySize < (C ⟨g.1 / copySize, hidx_lt⟩).numGates
      · have ha := (C ⟨g.1 / copySize, hidx_lt⟩).acyclic ⟨g.1 % copySize, hloc⟩
        cases hg : (C ⟨g.1 / copySize, hidx_lt⟩).gate ⟨g.1 % copySize, hloc⟩ with
        | const b => simp only [dif_pos hloc, hg, GateOp.Acyclic]
        | input i => simp only [GateOp.Acyclic, dif_pos hloc, hg]
        | not c =>
          rw [hg] at ha; dsimp only [GateOp.Acyclic] at ha
          simp only [dif_pos hloc, hg, GateOp.Acyclic]
          exact lt_of_eq_of_lt (depth_child c (mul_add_lt_mul_left hidx_lt
            (Nat.lt_of_lt_of_le c.2 ((hng ⟨g.1 / copySize, hidx_lt⟩).trans (le_max_left _ _))))) ha
        | and c₁ c₂ =>
          rw [hg] at ha; dsimp only [GateOp.Acyclic] at ha
          simp only [dif_pos hloc, hg, GateOp.Acyclic]
          exact ⟨lt_of_eq_of_lt (depth_child c₁ (mul_add_lt_mul_left hidx_lt
            (Nat.lt_of_lt_of_le c₁.2 ((hng ⟨g.1 / copySize, hidx_lt⟩).trans (le_max_left _ _))))) ha.1,
                 lt_of_eq_of_lt (depth_child c₂ (mul_add_lt_mul_left hidx_lt
            (Nat.lt_of_lt_of_le c₂.2 ((hng ⟨g.1 / copySize, hidx_lt⟩).trans (le_max_left _ _))))) ha.2⟩
        | or c₁ c₂ =>
          rw [hg] at ha; dsimp only [GateOp.Acyclic] at ha
          simp only [dif_pos hloc, hg, GateOp.Acyclic]
          exact ⟨lt_of_eq_of_lt (depth_child c₁ (mul_add_lt_mul_left hidx_lt
            (Nat.lt_of_lt_of_le c₁.2 ((hng ⟨g.1 / copySize, hidx_lt⟩).trans (le_max_left _ _))))) ha.1,
                 lt_of_eq_of_lt (depth_child c₂ (mul_add_lt_mul_left hidx_lt
            (Nat.lt_of_lt_of_le c₂.2 ((hng ⟨g.1 / copySize, hidx_lt⟩).trans (le_max_left _ _))))) ha.2⟩
      · simp only [dif_neg hloc, GateOp.Acyclic] }

@[simp] lemma shareParArrayCircuit_numInputs (ni ho k : ℕ) (C : Fin k → BoolCircuit)
    (hni : ∀ i, (C i).numInputs = ni) (hho : ∀ i, (C i).numOutputs = ho) :
    (shareParArrayCircuit ni ho k C hni hho).numInputs = ni := rfl
@[simp] lemma shareParArrayCircuit_numOutputs (ni ho k : ℕ) (C : Fin k → BoolCircuit)
    (hni : ∀ i, (C i).numInputs = ni) (hho : ∀ i, (C i).numOutputs = ho) :
    (shareParArrayCircuit ni ho k C hni hho).numOutputs = k * ho := rfl

lemma composeCircuit_numInputs_eq {C₁ C₂ : BoolCircuit} {w} {n : ℕ}
    (h : C₁.numInputs = n) : (composeCircuit C₁ C₂ w).numInputs = n := h

lemma composeCircuit_numOutputs_eq {C₁ C₂ : BoolCircuit} {w} {n : ℕ}
    (h : C₂.numOutputs = n) : (composeCircuit C₁ C₂ w).numOutputs = n := h

lemma shareParCircuit_numInputs_eq {C₁ C₂ : BoolCircuit} {h12} {n : ℕ}
    (h : C₁.numInputs = n) : (shareParCircuit C₁ C₂ h12).numInputs = n := h

lemma shareParCircuit_numOutputs_eq {C₁ C₂ : BoolCircuit} {h12} {a b : ℕ}
    (ha : C₁.numOutputs = a) (hb : C₂.numOutputs = b) :
    (shareParCircuit C₁ C₂ h12).numOutputs = a + b := congrArg₂ (· + ·) ha hb

lemma shareParArrayCircuit_numInputs_eq {ni ho k : ℕ} {C : Fin k → BoolCircuit}
    {hni hho} : (shareParArrayCircuit ni ho k C hni hho).numInputs = ni := rfl

lemma shareParArrayCircuit_numOutputs_eq {ni ho k : ℕ} {C : Fin k → BoolCircuit}
    {hni hho} : (shareParArrayCircuit ni ho k C hni hho).numOutputs = k * ho := rfl

lemma wirePermCircuit_numInputs_eq {ni no : ℕ} {w} :
    (wirePermCircuit ni no w).numInputs = ni := rfl

lemma wirePermCircuit_numOutputs_eq {ni no : ℕ} {w} :
    (wirePermCircuit ni no w).numOutputs = no := rfl

lemma constCircuit_numInputs_eq {ni no : ℕ} {v} :
    (constCircuit ni no v).numInputs = ni := rfl

lemma constCircuit_numOutputs_eq {ni no : ℕ} {v} :
    (constCircuit ni no v).numOutputs = no := rfl

structure SC (ni no : ℕ) where
  c : BoolCircuit
  hIn : c.numInputs = ni
  hOut : c.numOutputs = no

def scOf (c : BoolCircuit) {ni no : ℕ} (hi : c.numInputs = ni)
    (ho : c.numOutputs = no) : SC ni no :=
  ⟨c, hi, ho⟩

def scCastOut {ni no no' : ℕ} (ho : no = no') (x : SC ni no) : SC ni no' :=
  ⟨x.c, x.hIn, x.hOut.trans ho⟩

def scWire (ni no : ℕ) (w : Fin no → Fin ni) : SC ni no :=
  ⟨wirePermCircuit ni no w, wirePermCircuit_numInputs_eq, wirePermCircuit_numOutputs_eq⟩

def scConst (ni no : ℕ) (v : Fin no → Bool) : SC ni no :=
  ⟨constCircuit ni no v, constCircuit_numInputs_eq, constCircuit_numOutputs_eq⟩

def scShare {ni no₁ no₂ : ℕ} (a : SC ni no₁) (b : SC ni no₂) : SC ni (no₁ + no₂) :=
  ⟨shareParCircuit a.c b.c (a.hIn.trans b.hIn.symm),
    shareParCircuit_numInputs_eq a.hIn,
    shareParCircuit_numOutputs_eq a.hOut b.hOut⟩

def scPar {ni₁ ni₂ no₁ no₂ : ℕ} (a : SC ni₁ no₁) (b : SC ni₂ no₂) :
    SC (ni₁ + ni₂) (no₁ + no₂) :=
  ⟨parCircuit a.c b.c,
    (parCircuit_numInputs a.c b.c).trans (congrArg₂ (· + ·) a.hIn b.hIn),
    (parCircuit_numOutputs a.c b.c).trans (congrArg₂ (· + ·) a.hOut b.hOut)⟩

def scCompose {ni no₁ ni₂ no₂ : ℕ} (a : SC ni no₁) (b : SC ni₂ no₂)
    (w : Fin ni₂ → Fin ni ⊕ Fin no₁) : SC ni no₂ :=
  ⟨composeCircuit a.c b.c (fun i => match w ⟨i.1, Nat.lt_of_lt_of_eq i.2 b.hIn⟩ with
      | Sum.inl j => Sum.inl ⟨j.1, Nat.lt_of_lt_of_eq j.2 a.hIn.symm⟩
      | Sum.inr j => Sum.inr ⟨j.1, Nat.lt_of_lt_of_eq j.2 a.hOut.symm⟩),
    composeCircuit_numInputs_eq a.hIn,
    composeCircuit_numOutputs_eq b.hOut⟩

def scPipe {ni no₁ ni₂ no₂ : ℕ} (a : SC ni no₁) (b : SC ni₂ no₂)
    (w : Fin ni₂ → Fin no₁) : SC ni no₂ :=
  ⟨composeCircuit a.c b.c (fun i =>
      let j := w ⟨i.1, Nat.lt_of_lt_of_eq i.2 b.hIn⟩
      Sum.inr ⟨j.1, Nat.lt_of_lt_of_eq j.2 a.hOut.symm⟩),
    composeCircuit_numInputs_eq a.hIn,
    composeCircuit_numOutputs_eq b.hOut⟩

def scPipeDirect {ni no₁ no₂ : ℕ} (a : SC ni no₁) (b : SC no₁ no₂) : SC ni no₂ :=
  scPipe a b id

def scArray (ni ho k : ℕ) (f : Fin k → SC ni ho) : SC ni (k * ho) :=
  ⟨shareParArrayCircuit ni ho k (fun i => (f i).c) (fun i => (f i).hIn) (fun i => (f i).hOut),
    shareParArrayCircuit_numInputs_eq,
    shareParArrayCircuit_numOutputs_eq⟩

/-- Complete binary tree of `2^L` inputs combined by `.or` (`isOr = true`) or `.and` (`isOr = false`),
with depth `L`. -/
def completeBinaryTreeCircuit (L : ℕ) (isOr : Bool) : BoolCircuit :=
  if _hL : L = 0 then wirePermCircuit 1 1 id
  else
    { numInputs := 2 ^ L
      numGates := 2 ^ (L + 1) - 1
      numOutputs := 1
      gate := fun g =>
        if h : g.1 + 1 < 2 ^ L then
          have h1 : 2 * g.1 + 1 < 2 ^ (L + 1) - 1 := by
            have : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ, mul_comm]
            omega
          have h2 : 2 * g.1 + 2 < 2 ^ (L + 1) - 1 := by
            have : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ, mul_comm]
            omega
          if isOr then .or ⟨2 * g.1 + 1, h1⟩ ⟨2 * g.1 + 2, h2⟩
          else .and ⟨2 * g.1 + 1, h1⟩ ⟨2 * g.1 + 2, h2⟩
        else
          .input ⟨g.1 + 1 - 2 ^ L, by
            have : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ, mul_comm]
            omega⟩
      outputGate := fun _ => ⟨0, by
        have : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow _ _ (by decide)
        omega⟩
      depth := fun g => L - Nat.log 2 (g.1 + 1)
      acyclic := fun g => by
        split_ifs with h1 h2
        · dsimp only [GateOp.Acyclic]
          have hlog1 : Nat.log 2 (2 * g.1 + 1 + 1) = Nat.log 2 (g.1 + 1) + 1 := by
            rw [show 2 * g.1 + 1 + 1 = 2 * (g.1 + 1) by ring]
            rw [mul_comm, Nat.log_mul_base (by decide) (by omega)]
          have hlog2 : Nat.log 2 (2 * g.1 + 2 + 1) = Nat.log 2 (g.1 + 1) + 1 := by
            apply (Nat.log_eq_iff (Or.inl (Nat.succ_ne_zero _))).mpr
            have hlo : 2 ^ Nat.log 2 (g.1 + 1) ≤ g.1 + 1 := Nat.pow_log_le_self 2 (by omega)
            have hhi : g.1 + 1 < 2 ^ (Nat.log 2 (g.1 + 1) + 1) := Nat.lt_pow_succ_log_self (by decide) _
            have hp1 : 2 ^ (Nat.log 2 (g.1 + 1) + 1) = 2 * 2 ^ Nat.log 2 (g.1 + 1) := by
              rw [pow_succ, mul_comm]
            have hp2 : 2 ^ (Nat.log 2 (g.1 + 1) + 1 + 1) = 2 * 2 ^ (Nat.log 2 (g.1 + 1) + 1) := by
              rw [pow_succ, mul_comm]
            omega
          have hltL : Nat.log 2 (g.1 + 1) < L :=
            (Nat.log_lt_iff_lt_pow (by decide) (by omega : g.1 + 1 ≠ 0)).mpr h1
          rw [hlog1, hlog2]; omega
        · dsimp only [GateOp.Acyclic]
          have hlog1 : Nat.log 2 (2 * g.1 + 1 + 1) = Nat.log 2 (g.1 + 1) + 1 := by
            rw [show 2 * g.1 + 1 + 1 = 2 * (g.1 + 1) by ring]
            rw [mul_comm, Nat.log_mul_base (by decide) (by omega)]
          have hlog2 : Nat.log 2 (2 * g.1 + 2 + 1) = Nat.log 2 (g.1 + 1) + 1 := by
            apply (Nat.log_eq_iff (Or.inl (Nat.succ_ne_zero _))).mpr
            have hlo : 2 ^ Nat.log 2 (g.1 + 1) ≤ g.1 + 1 := Nat.pow_log_le_self 2 (by omega)
            have hhi : g.1 + 1 < 2 ^ (Nat.log 2 (g.1 + 1) + 1) := Nat.lt_pow_succ_log_self (by decide) _
            have hp1 : 2 ^ (Nat.log 2 (g.1 + 1) + 1) = 2 * 2 ^ Nat.log 2 (g.1 + 1) := by
              rw [pow_succ, mul_comm]
            have hp2 : 2 ^ (Nat.log 2 (g.1 + 1) + 1 + 1) = 2 * 2 ^ (Nat.log 2 (g.1 + 1) + 1) := by
              rw [pow_succ, mul_comm]
            omega
          have hltL : Nat.log 2 (g.1 + 1) < L :=
            (Nat.log_lt_iff_lt_pow (by decide) (by omega : g.1 + 1 ≠ 0)).mpr h1
          rw [hlog1, hlog2]; omega
        · exact trivial }

@[simp] lemma completeBinaryTreeCircuit_numInputs (L : ℕ) (isOr : Bool) :
    (completeBinaryTreeCircuit L isOr).numInputs = 2 ^ L := by
  unfold completeBinaryTreeCircuit
  split_ifs with hL <;> simp [hL]

@[simp] lemma completeBinaryTreeCircuit_numOutputs (L : ℕ) (isOr : Bool) :
    (completeBinaryTreeCircuit L isOr).numOutputs = 1 := by
  unfold completeBinaryTreeCircuit
  split_ifs <;> rfl

/-- Balanced OR-tree or AND-tree over `k` input wires (`depth ≤ Nat.log 2 (k + 1) + 2`). -/
def balancedBoolTreeCircuit (k : ℕ) (isOr : Bool) : BoolCircuit :=
  if _hk : k = 0 then constCircuit 0 1 (fun _ => !isOr)
  else
    let L := if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1
    let pad := constCircuit k 1 (fun _ => !isOr)
    let tree := completeBinaryTreeCircuit L isOr
    composeCircuit pad tree fun i =>
      if hi : i.1 < k then Sum.inl ⟨i.1, hi⟩
      else Sum.inr ⟨0, by simp [pad]⟩

@[simp] lemma balancedBoolTreeCircuit_numInputs (k : ℕ) (isOr : Bool) :
    (balancedBoolTreeCircuit k isOr).numInputs = k := by
  by_cases hk : k = 0
  · simp [balancedBoolTreeCircuit, hk]
  · dsimp only [balancedBoolTreeCircuit]
    rw [dif_neg hk, composeCircuit_numInputs, constCircuit_numInputs]

@[simp] lemma balancedBoolTreeCircuit_numOutputs (k : ℕ) (isOr : Bool) :
    (balancedBoolTreeCircuit k isOr).numOutputs = 1 := by
  by_cases hk : k = 0
  · simp [balancedBoolTreeCircuit, hk]
  · dsimp only [balancedBoolTreeCircuit]
    rw [dif_neg hk, composeCircuit_numOutputs, completeBinaryTreeCircuit_numOutputs]

def binaryTreeLevelCircuitAux (L b : ℕ) (op : BoolCircuit)
    (hopIn : op.numInputs = 2 * b) (hopOut : op.numOutputs = b) :
    { c : BoolCircuit // c.numInputs = 2 ^ L * b ∧ c.numOutputs = b } :=
  match L with
  | 0 => ⟨wirePermCircuit (2 ^ 0 * b) b (fun i => ⟨i.1, by simp⟩), rfl, rfl⟩
  | L' + 1 =>
    let layer := parReplicateCircuit (2 ^ L') op
    let rest := binaryTreeLevelCircuitAux L' b op hopIn hopOut
    ⟨composeCircuit layer rest.1 fun i =>
      Sum.inr ⟨i.1, by
        have hi : i.1 < 2 ^ L' * b := Nat.lt_of_lt_of_eq i.2 rest.2.1
        simp only [layer, parReplicateCircuit_numOutputs, hopOut]; exact hi⟩,
      by change 2 ^ L' * op.numInputs = 2 ^ (L' + 1) * b; rw [hopIn, pow_succ]; ring,
      rest.2.2⟩

/-- Level-by-level binary tree circuit over `2^L` items of width `b` combined by a `2*b → b`
step circuit `op` (`depth ≤ L * (op.circuitDepth + 1)`). -/
def binaryTreeLevelCircuit (L b : ℕ) (op : BoolCircuit)
    (hopIn : op.numInputs = 2 * b) (hopOut : op.numOutputs = b) : BoolCircuit :=
  (binaryTreeLevelCircuitAux L b op hopIn hopOut).1

@[simp] lemma binaryTreeLevelCircuit_numInputs (L b : ℕ) (op : BoolCircuit)
    (hopIn : op.numInputs = 2 * b) (hopOut : op.numOutputs = b) :
    (binaryTreeLevelCircuit L b op hopIn hopOut).numInputs = 2 ^ L * b :=
  (binaryTreeLevelCircuitAux L b op hopIn hopOut).2.1

@[simp] lemma binaryTreeLevelCircuit_numOutputs (L b : ℕ) (op : BoolCircuit)
    (hopIn : op.numInputs = 2 * b) (hopOut : op.numOutputs = b) :
    (binaryTreeLevelCircuit L b op hopIn hopOut).numOutputs = b :=
  (binaryTreeLevelCircuitAux L b op hopIn hopOut).2.2

/-- Balanced binary tree combining `k` items of width `b` using `op : 2b → b` (padding with
`idElem` up to `2^L` leaves, `L = ⌈log₂ k⌉`). -/
def binaryTreeCombineCircuit (k b : ℕ) (op : BoolCircuit)
    (hopIn : op.numInputs = 2 * b) (hopOut : op.numOutputs = b) (idElem : Fin b → Bool) :
    BoolCircuit :=
  if _hk : k = 0 then constCircuit 0 b idElem
  else
    let L := if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1
    let pad := constCircuit (k * b) b idElem
    let tree := binaryTreeLevelCircuit L b op hopIn hopOut
    composeCircuit pad tree fun i =>
      if hi : i.1 < k * b then Sum.inl ⟨i.1, hi⟩
      else Sum.inr ⟨i.1 % b, by
        have hb : 0 < b := by
          by_contra hb0; have : b = 0 := by omega
          subst this
          have hi0 := i.2
          simp only [tree, binaryTreeLevelCircuit_numInputs, mul_zero] at hi0
          omega
        exact Nat.mod_lt _ hb⟩

@[simp] lemma binaryTreeCombineCircuit_numInputs (k b : ℕ) (op : BoolCircuit)
    (hopIn : op.numInputs = 2 * b) (hopOut : op.numOutputs = b) (idElem : Fin b → Bool) :
    (binaryTreeCombineCircuit k b op hopIn hopOut idElem).numInputs = k * b := by
  by_cases hk : k = 0
  · simp [binaryTreeCombineCircuit, hk]
  · dsimp only [binaryTreeCombineCircuit]
    rw [dif_neg hk, composeCircuit_numInputs, constCircuit_numInputs]

@[simp] lemma binaryTreeCombineCircuit_numOutputs (k b : ℕ) (op : BoolCircuit)
    (hopIn : op.numInputs = 2 * b) (hopOut : op.numOutputs = b) (idElem : Fin b → Bool) :
    (binaryTreeCombineCircuit k b op hopIn hopOut idElem).numOutputs = b := by
  by_cases hk : k = 0
  · simp [binaryTreeCombineCircuit, hk]
  · dsimp only [binaryTreeCombineCircuit]
    rw [dif_neg hk, composeCircuit_numOutputs, binaryTreeLevelCircuit_numOutputs]

def pow2ChainCircuitAux (init sq : BoolCircuit) (w : ℕ)
    (hinit : init.numOutputs = w) (hsqIn : sq.numInputs = 2 * w)
    (hsqOut : sq.numOutputs = w) : (L : ℕ) →
    { c : BoolCircuit // c.numInputs = init.numInputs ∧ c.numOutputs = (L + 1) * w }
  | 0 => ⟨init, rfl, by simpa using hinit⟩
  | L' + 1 =>
    let prev := pow2ChainCircuitAux init sq w hinit hsqIn hsqOut L'
    let nextSq := composeCircuit prev.1 sq fun i =>
      let loc := if i.1 < w then i.1 else i.1 - w
      Sum.inr ⟨L' * w + loc, by
        have hi : i.1 < 2 * w := Nat.lt_of_lt_of_eq i.2 hsqIn
        have hloc : loc < w := by dsimp [loc]; split_ifs <;> omega
        rw [prev.2.2]; nlinarith⟩
    ⟨shareParCircuit prev.1 nextSq (composeCircuit_numInputs _ _ _).symm,
      prev.2.1,
      by change prev.1.numOutputs + sq.numOutputs = (L' + 1 + 1) * w; rw [prev.2.2, hsqOut]; ring⟩

/-- Iterated squaring chain: given `init` (`ni → w`) and `sq` (`2 * w → w`), computes
`(A^1, A^2, A^4, ..., A^{2^L})` outputting `(L + 1) * w` bits. -/
def pow2ChainCircuit (init sq : BoolCircuit) (w : ℕ)
    (hinit : init.numOutputs = w) (hsqIn : sq.numInputs = 2 * w)
    (hsqOut : sq.numOutputs = w) (L : ℕ) : BoolCircuit :=
  (pow2ChainCircuitAux init sq w hinit hsqIn hsqOut L).1

@[simp] lemma pow2ChainCircuit_numInputs (init sq : BoolCircuit) (w : ℕ)
    (hinit : init.numOutputs = w) (hsqIn : sq.numInputs = 2 * w)
    (hsqOut : sq.numOutputs = w) (L : ℕ) :
    (pow2ChainCircuit init sq w hinit hsqIn hsqOut L).numInputs = init.numInputs :=
  (pow2ChainCircuitAux init sq w hinit hsqIn hsqOut L).2.1

@[simp] lemma pow2ChainCircuit_numOutputs (init sq : BoolCircuit) (w : ℕ)
    (hinit : init.numOutputs = w) (hsqIn : sq.numInputs = 2 * w)
    (hsqOut : sq.numOutputs = w) (L : ℕ) :
    (pow2ChainCircuit init sq w hinit hsqIn hsqOut L).numOutputs = (L + 1) * w :=
  (pow2ChainCircuitAux init sq w hinit hsqIn hsqOut L).2.2

/-- Combinator preservation lemmas for `HasDirectCircuitGen` / `HasParamDirectCircuitGen`
(sequential composition, parallel composition, replicated arrays, and balanced binary trees).
*Proof hint*: Each combinator computes its gate/depth/output index via `div`, `mod`, `<`,
and child index arithmetic using `isLogspaceComputableFn_closure`. -/
lemma isLogspaceComputableFn_congr {k : ℕ} {f g : ℕ → (Fin k → ℕ) → ℕ}
    (hfg : ∀ n a, f n a = g n a) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k f := by
  have heq : f = g := funext fun n => funext fun a => hfg n a
  subst heq; exact hg

lemma isLogspaceComputableFn_polyBound {k : ℕ} {f : ℕ → (Fin k → ℕ) → ℕ}
    (hf : IsLogspaceComputableFn k f) :
    ∀ K : ℕ, ∃ Kout : ℕ, ∀ n (args : Fin k → ℕ), (∀ i, args i < (n + 2) ^ K) → f n args < (n + 2) ^ Kout := by
  intro K
  obtain ⟨P, hR, Kout, hP⟩ := hf K
  refine ⟨Kout, fun n args hargs => ?_⟩
  obtain ⟨T, _, hval, hbnd⟩ := hP n args hargs
  rw [← hval]
  exact hbnd T le_rfl ⟨k + 1, hR⟩

lemma isLogspaceComputableFn_weakenLast {k : ℕ} {f : ℕ → (Fin k → ℕ) → ℕ}
    (hf : IsLogspaceComputableFn k f) :
    IsLogspaceComputableFn (k + 1) (fun n a => f n (fun i => a i.castSucc)) :=
  isLogspaceComputableFn_reindex k (k + 1) f hf Fin.castSucc

lemma isLogspaceComputableFn_substLast {k : ℕ} {h idx : ℕ → (Fin (k + 1) → ℕ) → ℕ}
    (hh : IsLogspaceComputableFn (k + 1) h) (hidx : IsLogspaceComputableFn (k + 1) idx) :
    IsLogspaceComputableFn (k + 1) (fun n a => h n (Fin.snoc (fun i : Fin k => a i.castSucc) (idx n a))) := by
  let fs : Fin (k + 1) → ℕ → (Fin (k + 1) → ℕ) → ℕ :=
    Fin.snoc (fun i : Fin k => fun _ a => a i.castSucc) idx
  have hfs : ∀ j : Fin (k + 1), IsLogspaceComputableFn (k + 1) (fs j) := fun j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · dsimp [fs]; rw [Fin.snoc_last]; exact hidx
    · dsimp [fs]; rw [Fin.snoc_castSucc]; exact isLogspaceComputableFn_closure.2.1 (k + 1) i.castSucc
  refine isLogspaceComputableFn_congr (fun n a => ?_) (isLogspaceComputableFn_compVec (k + 1) (k + 1) h hh fs hfs)
  congr 1; funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [fs]
  · simp [fs]

lemma isLogspaceComputableFn_substLast_dite {k : ℕ}
    (bound : ℕ → (Fin k → ℕ) → ℕ)
    (body : (n : ℕ) → (p : Fin k → ℕ) → (x : ℕ) → x < bound n p → ℕ)
    (hh : IsLogspaceComputableFn (k + 1) (fun n a =>
      let p : Fin k → ℕ := fun i => a i.castSucc
      let x := a (Fin.last k)
      if h : x < bound n p then body n p x h else 0))
    (idx : ℕ → (Fin (k + 1) → ℕ) → ℕ) (hidx : IsLogspaceComputableFn (k + 1) idx) :
    IsLogspaceComputableFn (k + 1) (fun n a =>
      let p : Fin k → ℕ := fun i => a i.castSucc
      if h : idx n a < bound n p then body n p (idx n a) h else 0) := by
  refine isLogspaceComputableFn_congr (fun n a => ?_) (isLogspaceComputableFn_substLast hh hidx)
  dsimp only
  have ha' : Fin.snoc (α := fun _ => ℕ) (fun i : Fin k => a i.castSucc) (idx n a) (Fin.last k) = idx n a :=
    Fin.snoc_last _ _
  have hp' : (fun i : Fin k => Fin.snoc (α := fun _ => ℕ) (fun i : Fin k => a i.castSucc) (idx n a) i.castSucc) =
      fun i : Fin k => a i.castSucc :=
    funext fun i => Fin.snoc_castSucc _ _ i
  have hfn : ∀ (x : ℕ) (px : Fin k → ℕ), x = idx n a → px = (fun i => a i.castSucc) →
      (if h : idx n a < bound n (fun i => a i.castSucc) then body n (fun i => a i.castSucc) (idx n a) h else 0) =
      (if h : x < bound n px then body n px x h else 0) := by
    rintro x px rfl rfl; rfl
  exact hfn _ _ ha' hp'

lemma dmax_bounds (c : BoolCircuit) : ∀ m : ℕ,
    (∀ g : Fin c.numGates, g.1 < m →
      c.depth g ≤ Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => max acc (if h : i < c.numGates then c.depth ⟨i, h⟩ else 0)) m) ∧
    Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => max acc (if h : i < c.numGates then c.depth ⟨i, h⟩ else 0)) m ≤ c.circuitDepth := by
  intro m
  induction m with
  | zero =>
    exact ⟨fun g hg => absurd hg (Nat.not_lt_zero _), Nat.zero_le _⟩
  | succ m ih =>
    refine ⟨fun g hg => ?_, max_le ih.2 ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hg with hlt | heq
      · exact le_trans (ih.1 g hlt) (le_max_left _ _)
      · have hg_eq : (⟨m, by rw [← heq]; exact g.2⟩ : Fin c.numGates) = g := Fin.ext heq.symm
        have hm : m < c.numGates := by rw [← heq]; exact g.2
        change c.depth g ≤ max _ (if h : m < c.numGates then c.depth ⟨m, h⟩ else 0)
        rw [dif_pos hm, hg_eq]
        exact le_max_right _ _
    · split_ifs with hm
      · exact c.depth_le_circuitDepth ⟨m, hm⟩
      · exact Nat.zero_le _

lemma circuitDepth_isLogspaceComputableFn {k : ℕ} (S : ℕ → (Fin k → ℕ) → BoolCircuit)
    (hS : HasParamDirectCircuitGen k S) :
    IsLogspaceComputableFn k (fun n p => (S n p).circuitDepth) := by
  let step : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n x =>
    let p : Fin k → ℕ := fun i => x i.castSucc.castSucc
    let m : ℕ := x (Fin.last k).castSucc
    let acc : ℕ := x (Fin.last (k + 1))
    max acc (if h : m < (S n p).numGates then (S n p).depth ⟨m, h⟩ else 0)
  have hstep : IsLogspaceComputableFn (k + 2) step :=
    isLogspaceComputableFn_max _ _
      (isLogspaceComputableFn_closure.2.1 (k + 2) (Fin.last (k + 1)))
      (isLogspaceComputableFn_reindex (k + 1) (k + 2) _ hS.depth_comp Fin.castSucc)
  have hrec_eq : ∀ n (p : Fin k → ℕ) (m : ℕ),
      Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => step n (Fin.snoc (Fin.snoc p i) acc)) m =
      Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => max acc (if h : i < (S n p).numGates then (S n p).depth ⟨i, h⟩ else 0)) m := by
    intro n p m
    induction m with
    | zero => rfl
    | succ m ih =>
      dsimp only [step]
      rw [ih]
      have hp : (fun i : Fin k => (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) p m)
          (Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => max acc (if h : i < (S n p).numGates then (S n p).depth ⟨i, h⟩ else 0)) m))
          i.castSucc.castSucc) = p := funext fun i => by simp
      have hm : (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) p m)
          (Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => max acc (if h : i < (S n p).numGates then (S n p).depth ⟨i, h⟩ else 0)) m))
          (Fin.last k).castSucc = m := by simp
      have ha : (Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) p m)
          (Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => max acc (if h : i < (S n p).numGates then (S n p).depth ⟨i, h⟩ else 0)) m))
          (Fin.last (k + 1)) =
          Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => max acc (if h : i < (S n p).numGates then (S n p).depth ⟨i, h⟩ else 0)) m := by simp
      rw [hm, ha]
      have hcongr : ∀ px : Fin k → ℕ, px = p →
          max (Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => max acc (if h : i < (S n p).numGates then (S n p).depth ⟨i, h⟩ else 0)) m)
            (if h : m < (S n px).numGates then (S n px).depth ⟨m, h⟩ else 0) =
          max (Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => max acc (if h : i < (S n p).numGates then (S n p).depth ⟨i, h⟩ else 0)) m)
            (if h : m < (S n p).numGates then (S n p).depth ⟨m, h⟩ else 0) := fun px hpx => by
        subst hpx; rfl
      exact hcongr _ hp
  have hcd_eq : ∀ n p, (S n p).circuitDepth =
      Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => step n (Fin.snoc (Fin.snoc p i) acc)) (S n p).numGates := by
    intro n p
    rw [hrec_eq]
    have hpair := dmax_bounds (S n p) (S n p).numGates
    exact le_antisymm (Finset.sup_le fun g _ => hpair.1 g g.2) hpair.2
  refine isLogspaceComputableFn_congr (fun n p => hcd_eq n p) ?_
  refine isLogspaceComputableFn_closure.2.2.2.2.2.2.2.2.2.2 k
    (fun n p => (S n p).numGates) step hS.numGates_comp hstep ?_
  intro K
  obtain ⟨Kng, hng⟩ := isLogspaceComputableFn_polyBound hS.numGates_comp K
  obtain ⟨Kdep, hdep⟩ := isLogspaceComputableFn_polyBound hS.depth_comp (max K Kng)
  refine ⟨Kdep, fun n a ha i _ => ?_⟩
  have hlt_cd : (S n a).circuitDepth < (n + 2) ^ Kdep := by
    refine lt_of_le_of_lt (Finset.sup_le fun g _ => Nat.le_pred_of_lt ?_)
      (Nat.sub_lt (pow_pos (by omega) _) Nat.one_pos)
    have hdp := hdep n (Fin.snoc a g.1) (fun j => by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.snoc_last]
        exact lt_of_lt_of_le (lt_trans g.2 (hng n a ha)) (Nat.pow_le_pow_right (by omega) (le_max_right K Kng))
      · simp only [Fin.snoc_castSucc]
        exact lt_of_lt_of_le (ha i) (Nat.pow_le_pow_right (by omega) (le_max_left K Kng)))
    have hp : (fun i : Fin k => (Fin.snoc (α := fun _ => ℕ) a g.1) i.castSucc) = a := funext fun i => by simp
    have hl : (Fin.snoc (α := fun _ => ℕ) a g.1) (Fin.last k) = g.1 := Fin.snoc_last _ _
    have heq : (let p := fun i : Fin k => (Fin.snoc (α := fun _ => ℕ) a g.1) i.castSucc;
        let x := (Fin.snoc (α := fun _ => ℕ) a g.1) (Fin.last k);
        if h : x < (S n p).numGates then (S n p).depth ⟨x, h⟩ else 0) = (S n a).depth g := by
      dsimp only
      rw [hl]
      have hcongr : ∀ px : Fin k → ℕ, px = a →
          (if h : g.1 < (S n px).numGates then (S n px).depth ⟨g.1, h⟩ else 0) = (S n a).depth g := by
        intro px hpx; subst hpx; rw [dif_pos g.2]
      exact hcongr _ hp
    rw [← heq]; exact hdp
  rw [hrec_eq]
  exact lt_of_le_of_lt (dmax_bounds (S n a) i).2 hlt_cd

lemma constCircuit_hasParamDirectGen {k : ℕ}
    (ni no : ℕ → (Fin k → ℕ) → ℕ) (v : ∀ n p, Fin (no n p) → Bool)
    (hni : IsLogspaceComputableFn k ni) (hno : IsLogspaceComputableFn k no)
    (hv : IsLogspaceComputableFn (k + 1) (fun n a =>
      let p : Fin k → ℕ := fun i => a i.castSucc
      let idx := a (Fin.last k)
      if h : idx < no n p then if v n p ⟨idx, h⟩ then 1 else 0 else 0)) :
    HasParamDirectCircuitGen k (fun n p => constCircuit (ni n p) (no n p) (v n p)) := by
  refine ⟨hni, hno, hno, ?_, ?_, ?_, ?_, ?_⟩
  · refine isLogspaceComputableFn_congr (fun n a => ?_) (isLogspaceComputableFn_closure.1 (k + 1) 0)
    by_cases h : a (Fin.last k) < no n fun i => a i.castSucc <;> simp [constCircuit, h, GateOp.tag]
  · refine isLogspaceComputableFn_congr (fun n a => ?_) hv
    by_cases h : a (Fin.last k) < no n fun i => a i.castSucc <;> simp [constCircuit, h, GateOp.arg1]
  · refine isLogspaceComputableFn_congr (fun n a => ?_) (isLogspaceComputableFn_closure.1 (k + 1) 0)
    by_cases h : a (Fin.last k) < no n fun i => a i.castSucc <;> simp [constCircuit, h, GateOp.arg2]
  · refine isLogspaceComputableFn_congr (fun n a => ?_) (isLogspaceComputableFn_closure.1 (k + 1) 0)
    by_cases h : a (Fin.last k) < no n fun i => a i.castSucc <;> simp [constCircuit, h]
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _
        (isLogspaceComputableFn_closure.2.1 (k + 1) (Fin.last k))
        (isLogspaceComputableFn_weakenLast hno)
        (isLogspaceComputableFn_closure.2.1 (k + 1) (Fin.last k))
        (isLogspaceComputableFn_closure.1 (k + 1) 0))
    by_cases h : a (Fin.last k) < no n fun i => a i.castSucc <;> simp [constCircuit, h]

lemma composeCircuit_preserve_paramDirectGen {k : ℕ}
    (C₁ C₂ : ℕ → (Fin k → ℕ) → BoolCircuit)
    (wire : ∀ n p, Fin (C₂ n p).numInputs → Fin (C₁ n p).numInputs ⊕ Fin (C₁ n p).numOutputs)
    (h1 : HasParamDirectCircuitGen k C₁) (h2 : HasParamDirectCircuitGen k C₂)
    (hwKind : IsLogspaceComputableFn (k + 1) (fun n a =>
      let p : Fin k → ℕ := fun i => a i.castSucc
      let idx := a (Fin.last k)
      if h : idx < (C₂ n p).numInputs then match wire n p ⟨idx, h⟩ with | Sum.inl _ => 0 | Sum.inr _ => 1 else 0))
    (hwIdx : IsLogspaceComputableFn (k + 1) (fun n a =>
      let p : Fin k → ℕ := fun i => a i.castSucc
      let idx := a (Fin.last k)
      if h : idx < (C₂ n p).numInputs then match wire n p ⟨idx, h⟩ with | Sum.inl j => j.1 | Sum.inr o => o.1 else 0)) :
    HasParamDirectCircuitGen k (fun n p => composeCircuit (C₁ n p) (C₂ n p) (wire n p)) := by
  let cl := isLogspaceComputableFn_closure
  have hc1_ng_w := isLogspaceComputableFn_weakenLast h1.numGates_comp
  have hc2_ng_w := isLogspaceComputableFn_weakenLast h2.numGates_comp
  have hsum_ng_w := cl.2.2.2.1 (k + 1) _ _ hc1_ng_w hc2_ng_w
  have hc1_cd := circuitDepth_isLogspaceComputableFn C₁ h1
  have hc1_cd_w := isLogspaceComputableFn_weakenLast hc1_cd
  have hc2_no_w := isLogspaceComputableFn_weakenLast h2.numOutputs_comp
  have hg_sub := cl.2.2.2.2.1 (k + 1) _ _ (cl.2.1 (k + 1) (Fin.last k)) hc1_ng_w
  have htag2 := isLogspaceComputableFn_substLast_dite (fun n p => (C₂ n p).numGates)
    (fun n p x h => ((C₂ n p).gate ⟨x, h⟩).tag) h2.gateTag_comp _ hg_sub
  have harg1_2 := isLogspaceComputableFn_substLast_dite (fun n p => (C₂ n p).numGates)
    (fun n p x h => ((C₂ n p).gate ⟨x, h⟩).arg1) h2.gateArg1_comp _ hg_sub
  have harg2_2 := isLogspaceComputableFn_substLast_dite (fun n p => (C₂ n p).numGates)
    (fun n p x h => ((C₂ n p).gate ⟨x, h⟩).arg2) h2.gateArg2_comp _ hg_sub
  have hdep2 := isLogspaceComputableFn_substLast_dite (fun n p => (C₂ n p).numGates)
    (fun n p x h => (C₂ n p).depth ⟨x, h⟩) h2.depth_comp _ hg_sub
  let arg1_sub := fun n (a : Fin (k + 1) → ℕ) =>
    let p : Fin k → ℕ := fun i => a i.castSucc
    let g2 := a (Fin.last k) - (C₁ n p).numGates
    if h : g2 < (C₂ n p).numGates then ((C₂ n p).gate ⟨g2, h⟩).arg1 else 0
  have hwk_arg1 := isLogspaceComputableFn_substLast_dite (fun n p => (C₂ n p).numInputs)
    (fun n p x h => match wire n p ⟨x, h⟩ with | Sum.inl _ => 0 | Sum.inr _ => 1) hwKind arg1_sub harg1_2
  have hwi_arg1 := isLogspaceComputableFn_substLast_dite (fun n p => (C₂ n p).numInputs)
    (fun n p x h => match wire n p ⟨x, h⟩ with | Sum.inl j => j.1 | Sum.inr o => o.1) hwIdx arg1_sub harg1_2
  have hog1_wi := isLogspaceComputableFn_substLast_dite (fun n p => (C₁ n p).numOutputs)
    (fun n p x h => ((C₁ n p).outputGate ⟨x, h⟩).1) h1.outputGate_comp _ hwi_arg1
  have hlast := cl.2.1 (k + 1) (Fin.last k)
  refine ⟨h1.numInputs_comp, cl.2.2.2.1 k _ _ h1.numGates_comp h2.numGates_comp, h2.numOutputs_comp, ?_, ?_, ?_, ?_, ?_⟩
  · -- gateTag
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hlast hc1_ng_w h1.gateTag_comp
        (registerComputable_ifLt _ _ _ _ hlast hsum_ng_w
          (registerComputable_ifEq _ _ _ _ htag2 (cl.1 (k + 1) 1)
            (registerComputable_ifEq _ _ _ _ hwk_arg1 (cl.1 (k + 1) 0) (cl.1 (k + 1) 1) (cl.1 (k + 1) 3))
            htag2)
          (cl.1 (k + 1) 0)))
    by_cases hlt1 : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numGates
    · have hltS : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numGates + (C₂ n fun i => a i.castSucc).numGates :=
        Nat.lt_add_right _ hlt1
      simp only [composeCircuit, hlt1, hltS, ↓reduceDIte, ↓reduceIte]
      cases (C₁ n fun i => a i.castSucc).gate ⟨a (Fin.last k), hlt1⟩ <;> rfl
    · by_cases hltS : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numGates + (C₂ n fun i => a i.castSucc).numGates
      · have hlt2 : a (Fin.last k) - (C₁ n fun i => a i.castSucc).numGates < (C₂ n fun i => a i.castSucc).numGates := by omega
        simp only [composeCircuit, hlt1, hltS, hlt2, ↓reduceDIte, ↓reduceIte]
        cases hgt2 : (C₂ n fun i => a i.castSucc).gate ⟨a (Fin.last k) - (C₁ n fun i => a i.castSucc).numGates, hlt2⟩ with
        | const _ => rfl
        | input ii =>
          simp only [arg1_sub, hgt2, hlt2, GateOp.tag, GateOp.arg1, ↓reduceDIte, ↓reduceIte, dif_pos ii.2]
          cases wire n (fun i => a i.castSucc) ii <;> rfl
        | not _ => rfl
        | and _ _ => rfl
        | or _ _ => rfl
      · simp only [composeCircuit, hlt1, hltS, ↓reduceDIte, ↓reduceIte]
  · -- gateArg1
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hlast hc1_ng_w h1.gateArg1_comp
        (registerComputable_ifLt _ _ _ _ hlast hsum_ng_w
          (registerComputable_ifEq _ _ _ _ htag2 (cl.1 (k + 1) 0) harg1_2
            (registerComputable_ifEq _ _ _ _ htag2 (cl.1 (k + 1) 1)
              (registerComputable_ifEq _ _ _ _ hwk_arg1 (cl.1 (k + 1) 0) hwi_arg1 hog1_wi)
              (cl.2.2.2.1 (k + 1) _ _ hc1_ng_w harg1_2)))
          (cl.1 (k + 1) 0)))
    by_cases hlt1 : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numGates
    · have hltS : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numGates + (C₂ n fun i => a i.castSucc).numGates :=
        Nat.lt_add_right _ hlt1
      simp only [composeCircuit, hlt1, hltS, ↓reduceDIte, ↓reduceIte]
      cases (C₁ n fun i => a i.castSucc).gate ⟨a (Fin.last k), hlt1⟩ <;> rfl
    · by_cases hltS : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numGates + (C₂ n fun i => a i.castSucc).numGates
      · have hlt2 : a (Fin.last k) - (C₁ n fun i => a i.castSucc).numGates < (C₂ n fun i => a i.castSucc).numGates := by omega
        simp only [composeCircuit, hlt1, hltS, hlt2, ↓reduceDIte, ↓reduceIte]
        cases hgt2 : (C₂ n fun i => a i.castSucc).gate ⟨a (Fin.last k) - (C₁ n fun i => a i.castSucc).numGates, hlt2⟩ with
        | const _ => rfl
        | input ii =>
          simp only [arg1_sub, hgt2, hlt2, GateOp.tag, GateOp.arg1, ↓reduceDIte, ↓reduceIte, dif_pos ii.2]
          obtain ⟨w, hw⟩ : ∃ w, wire n (fun i => a i.castSucc) ii = w := ⟨_, rfl⟩
          cases w with
          | inl j => simp [hw]
          | inr o => simp [hw, o.2]
        | not _ => rfl
        | and _ _ => rfl
        | or _ _ => rfl
      · simp only [composeCircuit, hlt1, hltS, ↓reduceDIte, ↓reduceIte]
  · -- gateArg2
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hlast hc1_ng_w h1.gateArg2_comp
        (registerComputable_ifLt _ _ _ _ hlast hsum_ng_w
          (registerComputable_ifLe _ _ _ _ htag2 (cl.1 (k + 1) 2)
            (registerComputable_ifEq _ _ _ _ htag2 (cl.1 (k + 1) 1)
              (registerComputable_ifEq _ _ _ _ hwk_arg1 (cl.1 (k + 1) 0) (cl.1 (k + 1) 0) hog1_wi)
              (cl.1 (k + 1) 0))
            (cl.2.2.2.1 (k + 1) _ _ hc1_ng_w harg2_2))
          (cl.1 (k + 1) 0)))
    by_cases hlt1 : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numGates
    · have hltS : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numGates + (C₂ n fun i => a i.castSucc).numGates :=
        Nat.lt_add_right _ hlt1
      simp only [composeCircuit, hlt1, hltS, ↓reduceDIte, ↓reduceIte]
      cases (C₁ n fun i => a i.castSucc).gate ⟨a (Fin.last k), hlt1⟩ <;> rfl
    · by_cases hltS : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numGates + (C₂ n fun i => a i.castSucc).numGates
      · have hlt2 : a (Fin.last k) - (C₁ n fun i => a i.castSucc).numGates < (C₂ n fun i => a i.castSucc).numGates := by omega
        simp only [composeCircuit, hlt1, hltS, hlt2, ↓reduceDIte, ↓reduceIte]
        cases hgt2 : (C₂ n fun i => a i.castSucc).gate ⟨a (Fin.last k) - (C₁ n fun i => a i.castSucc).numGates, hlt2⟩ with
        | const _ => rfl
        | input ii =>
          simp only [arg1_sub, hgt2, hlt2, GateOp.tag, GateOp.arg1, ↓reduceDIte, ↓reduceIte, dif_pos ii.2]
          obtain ⟨w, hw⟩ : ∃ w, wire n (fun i => a i.castSucc) ii = w := ⟨_, rfl⟩
          cases w with
          | inl j => simp [hw, GateOp.arg2]
          | inr o => simp [hw, GateOp.arg2, o.2]
        | not _ => rfl
        | and _ _ => rfl
        | or _ _ => rfl
      · simp only [composeCircuit, hlt1, hltS, ↓reduceDIte, ↓reduceIte]
  · -- depth
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hlast hc1_ng_w h1.depth_comp
        (registerComputable_ifLt _ _ _ _ hlast hsum_ng_w
          (cl.2.2.2.1 (k + 1) _ _ (cl.2.2.2.1 (k + 1) _ _ hc1_cd_w (cl.1 (k + 1) 1)) hdep2)
          (cl.1 (k + 1) 0)))
    by_cases hlt1 : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numGates
    · have hltS : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numGates + (C₂ n fun i => a i.castSucc).numGates :=
        Nat.lt_add_right _ hlt1
      simp only [composeCircuit, hlt1, hltS, ↓reduceDIte, ↓reduceIte]
    · by_cases hltS : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numGates + (C₂ n fun i => a i.castSucc).numGates
      · have hlt2 : a (Fin.last k) - (C₁ n fun i => a i.castSucc).numGates < (C₂ n fun i => a i.castSucc).numGates := by omega
        simp only [composeCircuit, hlt1, hltS, hlt2, ↓reduceDIte, ↓reduceIte]
      · simp only [composeCircuit, hlt1, hltS, ↓reduceDIte, ↓reduceIte]
  · -- outputGate
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hlast hc2_no_w
        (cl.2.2.2.1 (k + 1) _ _ hc1_ng_w h2.outputGate_comp)
        (cl.1 (k + 1) 0))
    by_cases ho : a (Fin.last k) < (C₂ n fun i => a i.castSucc).numOutputs <;> simp [composeCircuit, ho]

lemma parCircuit_preserve_paramDirectGen {k : ℕ}
    (C₁ C₂ : ℕ → (Fin k → ℕ) → BoolCircuit)
    (h1 : HasParamDirectCircuitGen k C₁) (h2 : HasParamDirectCircuitGen k C₂) :
    HasParamDirectCircuitGen k (fun n p => parCircuit (C₁ n p) (C₂ n p)) := by
  let cl := isLogspaceComputableFn_closure
  have hc1_ni_w := isLogspaceComputableFn_weakenLast h1.numInputs_comp
  have hc1_ng_w := isLogspaceComputableFn_weakenLast h1.numGates_comp
  have hc2_ng_w := isLogspaceComputableFn_weakenLast h2.numGates_comp
  have hsum_ng_w := cl.2.2.2.1 (k + 1) _ _ hc1_ng_w hc2_ng_w
  have hc1_no_w := isLogspaceComputableFn_weakenLast h1.numOutputs_comp
  have hc2_no_w := isLogspaceComputableFn_weakenLast h2.numOutputs_comp
  have hsum_no_w := cl.2.2.2.1 (k + 1) _ _ hc1_no_w hc2_no_w
  have hlast := cl.2.1 (k + 1) (Fin.last k)
  have hg_sub := cl.2.2.2.2.1 (k + 1) _ _ hlast hc1_ng_w
  have ho_sub := cl.2.2.2.2.1 (k + 1) _ _ hlast hc1_no_w
  have htag2 := isLogspaceComputableFn_substLast_dite (fun n p => (C₂ n p).numGates)
    (fun n p x h => ((C₂ n p).gate ⟨x, h⟩).tag) h2.gateTag_comp _ hg_sub
  have harg1_2 := isLogspaceComputableFn_substLast_dite (fun n p => (C₂ n p).numGates)
    (fun n p x h => ((C₂ n p).gate ⟨x, h⟩).arg1) h2.gateArg1_comp _ hg_sub
  have harg2_2 := isLogspaceComputableFn_substLast_dite (fun n p => (C₂ n p).numGates)
    (fun n p x h => ((C₂ n p).gate ⟨x, h⟩).arg2) h2.gateArg2_comp _ hg_sub
  have hdep2 := isLogspaceComputableFn_substLast_dite (fun n p => (C₂ n p).numGates)
    (fun n p x h => (C₂ n p).depth ⟨x, h⟩) h2.depth_comp _ hg_sub
  have hog2 := isLogspaceComputableFn_substLast_dite (fun n p => (C₂ n p).numOutputs)
    (fun n p x h => ((C₂ n p).outputGate ⟨x, h⟩).1) h2.outputGate_comp _ ho_sub
  refine ⟨cl.2.2.2.1 k _ _ h1.numInputs_comp h2.numInputs_comp,
    cl.2.2.2.1 k _ _ h1.numGates_comp h2.numGates_comp,
    cl.2.2.2.1 k _ _ h1.numOutputs_comp h2.numOutputs_comp, ?_, ?_, ?_, ?_, ?_⟩
  · -- gateTag
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hlast hc1_ng_w h1.gateTag_comp
        (registerComputable_ifLt _ _ _ _ hlast hsum_ng_w htag2 (cl.1 (k + 1) 0)))
    by_cases hlt1 : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numGates
    · have hltS : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numGates + (C₂ n fun i => a i.castSucc).numGates :=
        Nat.lt_add_right _ hlt1
      simp only [parCircuit, hlt1, hltS, ↓reduceDIte, ↓reduceIte]
      cases (C₁ n fun i => a i.castSucc).gate ⟨a (Fin.last k), hlt1⟩ <;> rfl
    · by_cases hltS : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numGates + (C₂ n fun i => a i.castSucc).numGates
      · have hlt2 : a (Fin.last k) - (C₁ n fun i => a i.castSucc).numGates < (C₂ n fun i => a i.castSucc).numGates := by omega
        simp only [parCircuit, hlt1, hltS, hlt2, ↓reduceDIte, ↓reduceIte]
        cases (C₂ n fun i => a i.castSucc).gate ⟨a (Fin.last k) - (C₁ n fun i => a i.castSucc).numGates, hlt2⟩ <;> rfl
      · simp only [parCircuit, hlt1, hltS, ↓reduceDIte, ↓reduceIte]
  · -- gateArg1
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hlast hc1_ng_w h1.gateArg1_comp
        (registerComputable_ifLt _ _ _ _ hlast hsum_ng_w
          (registerComputable_ifEq _ _ _ _ htag2 (cl.1 (k + 1) 0) harg1_2
            (registerComputable_ifEq _ _ _ _ htag2 (cl.1 (k + 1) 1)
              (cl.2.2.2.1 (k + 1) _ _ hc1_ni_w harg1_2)
              (cl.2.2.2.1 (k + 1) _ _ hc1_ng_w harg1_2)))
          (cl.1 (k + 1) 0)))
    by_cases hlt1 : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numGates
    · have hltS : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numGates + (C₂ n fun i => a i.castSucc).numGates :=
        Nat.lt_add_right _ hlt1
      simp only [parCircuit, hlt1, hltS, ↓reduceDIte, ↓reduceIte]
      cases (C₁ n fun i => a i.castSucc).gate ⟨a (Fin.last k), hlt1⟩ <;> rfl
    · by_cases hltS : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numGates + (C₂ n fun i => a i.castSucc).numGates
      · have hlt2 : a (Fin.last k) - (C₁ n fun i => a i.castSucc).numGates < (C₂ n fun i => a i.castSucc).numGates := by omega
        simp only [parCircuit, hlt1, hltS, hlt2, ↓reduceDIte, ↓reduceIte]
        cases (C₂ n fun i => a i.castSucc).gate ⟨a (Fin.last k) - (C₁ n fun i => a i.castSucc).numGates, hlt2⟩ <;> rfl
      · simp only [parCircuit, hlt1, hltS, ↓reduceDIte, ↓reduceIte]
  · -- gateArg2
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hlast hc1_ng_w h1.gateArg2_comp
        (registerComputable_ifLt _ _ _ _ hlast hsum_ng_w
          (registerComputable_ifLe _ _ _ _ htag2 (cl.1 (k + 1) 2) (cl.1 (k + 1) 0)
            (cl.2.2.2.1 (k + 1) _ _ hc1_ng_w harg2_2))
          (cl.1 (k + 1) 0)))
    by_cases hlt1 : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numGates
    · have hltS : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numGates + (C₂ n fun i => a i.castSucc).numGates :=
        Nat.lt_add_right _ hlt1
      simp only [parCircuit, hlt1, hltS, ↓reduceDIte, ↓reduceIte]
      cases (C₁ n fun i => a i.castSucc).gate ⟨a (Fin.last k), hlt1⟩ <;> rfl
    · by_cases hltS : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numGates + (C₂ n fun i => a i.castSucc).numGates
      · have hlt2 : a (Fin.last k) - (C₁ n fun i => a i.castSucc).numGates < (C₂ n fun i => a i.castSucc).numGates := by omega
        simp only [parCircuit, hlt1, hltS, hlt2, ↓reduceDIte, ↓reduceIte]
        cases (C₂ n fun i => a i.castSucc).gate ⟨a (Fin.last k) - (C₁ n fun i => a i.castSucc).numGates, hlt2⟩ <;> rfl
      · simp only [parCircuit, hlt1, hltS, ↓reduceDIte, ↓reduceIte]
  · -- depth
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hlast hc1_ng_w h1.depth_comp
        (registerComputable_ifLt _ _ _ _ hlast hsum_ng_w hdep2 (cl.1 (k + 1) 0)))
    by_cases hlt1 : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numGates
    · have hltS : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numGates + (C₂ n fun i => a i.castSucc).numGates :=
        Nat.lt_add_right _ hlt1
      simp only [parCircuit, hlt1, hltS, ↓reduceDIte, ↓reduceIte]
    · by_cases hltS : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numGates + (C₂ n fun i => a i.castSucc).numGates
      · have hlt2 : a (Fin.last k) - (C₁ n fun i => a i.castSucc).numGates < (C₂ n fun i => a i.castSucc).numGates := by omega
        simp only [parCircuit, hlt1, hltS, hlt2, ↓reduceDIte, ↓reduceIte]
      · simp only [parCircuit, hlt1, hltS, ↓reduceDIte, ↓reduceIte]
  · -- outputGate
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hlast hc1_no_w h1.outputGate_comp
        (registerComputable_ifLt _ _ _ _ hlast hsum_no_w
          (cl.2.2.2.1 (k + 1) _ _ hc1_ng_w hog2)
          (cl.1 (k + 1) 0)))
    by_cases hlt1 : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numOutputs
    · have hltS : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numOutputs + (C₂ n fun i => a i.castSucc).numOutputs :=
        Nat.lt_add_right _ hlt1
      simp only [parCircuit, hlt1, hltS, ↓reduceDIte, ↓reduceIte]
    · by_cases hltS : a (Fin.last k) < (C₁ n fun i => a i.castSucc).numOutputs + (C₂ n fun i => a i.castSucc).numOutputs
      · have hlt2 : a (Fin.last k) - (C₁ n fun i => a i.castSucc).numOutputs < (C₂ n fun i => a i.castSucc).numOutputs := by omega
        simp only [parCircuit, hlt1, hltS, hlt2, ↓reduceDIte, ↓reduceIte]
      · simp only [parCircuit, hlt1, hltS, ↓reduceDIte, ↓reduceIte]

lemma parReplicateCircuit_preserve_paramDirectGen {k : ℕ}
    (count : ℕ → (Fin k → ℕ) → ℕ) (C : ℕ → (Fin k → ℕ) → BoolCircuit)
    (hcnt : IsLogspaceComputableFn k count) (hC : HasParamDirectCircuitGen k C) :
    HasParamDirectCircuitGen k (fun n p => parReplicateCircuit (count n p) (C n p)) := by
  let cl := isLogspaceComputableFn_closure
  let copySize : ℕ → (Fin k → ℕ) → ℕ := fun n p => max (C n p).numGates 1
  have hcs : IsLogspaceComputableFn k copySize :=
    isLogspaceComputableFn_max _ _ hC.numGates_comp (cl.1 k 1)
  have hcnt_w := isLogspaceComputableFn_weakenLast hcnt
  have hni_w := isLogspaceComputableFn_weakenLast hC.numInputs_comp
  have hng_w := isLogspaceComputableFn_weakenLast hC.numGates_comp
  have hno_w := isLogspaceComputableFn_weakenLast hC.numOutputs_comp
  have hcs_w := isLogspaceComputableFn_weakenLast hcs
  have htot_ng_w := cl.2.2.2.2.2.1 (k + 1) _ _ hcnt_w hcs_w
  have htot_no_w := cl.2.2.2.2.2.1 (k + 1) _ _ hcnt_w hno_w
  have hlast := cl.2.1 (k + 1) (Fin.last k)
  have hidx_fn := cl.2.2.2.2.2.2.1 (k + 1) _ _ hlast hcs_w
  have hloc_fn := cl.2.2.2.2.2.2.2.1 (k + 1) _ _ hlast hcs_w
  have hbase_fn := cl.2.2.2.2.2.1 (k + 1) _ _ hidx_fn hcs_w
  have htag_loc := isLogspaceComputableFn_substLast_dite (fun n p => (C n p).numGates)
    (fun n p x h => ((C n p).gate ⟨x, h⟩).tag) hC.gateTag_comp _ hloc_fn
  have harg1_loc := isLogspaceComputableFn_substLast_dite (fun n p => (C n p).numGates)
    (fun n p x h => ((C n p).gate ⟨x, h⟩).arg1) hC.gateArg1_comp _ hloc_fn
  have harg2_loc := isLogspaceComputableFn_substLast_dite (fun n p => (C n p).numGates)
    (fun n p x h => ((C n p).gate ⟨x, h⟩).arg2) hC.gateArg2_comp _ hloc_fn
  have hdep_loc := isLogspaceComputableFn_substLast_dite (fun n p => (C n p).numGates)
    (fun n p x h => (C n p).depth ⟨x, h⟩) hC.depth_comp _ hloc_fn
  have hcs_ne : ∀ n (a : Fin (k + 1) → ℕ), copySize n (fun i => a i.castSucc) ≠ 0 := fun _ _ => by
    dsimp [copySize]; omega
  have hoidx_fn := cl.2.2.2.2.2.2.1 (k + 1) _ _ hlast hno_w
  have holoc_fn := cl.2.2.2.2.2.2.2.1 (k + 1) _ _ hlast hno_w
  have hog_loc := isLogspaceComputableFn_substLast_dite (fun n p => (C n p).numOutputs)
    (fun n p x h => ((C n p).outputGate ⟨x, h⟩).1) hC.outputGate_comp _ holoc_fn
  refine ⟨cl.2.2.2.2.2.1 k _ _ hcnt hC.numInputs_comp,
    cl.2.2.2.2.2.1 k _ _ hcnt hcs,
    cl.2.2.2.2.2.1 k _ _ hcnt hC.numOutputs_comp, ?_, ?_, ?_, ?_, ?_⟩
  · -- gateTag
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hlast htot_ng_w
        (registerComputable_ifLt _ _ _ _ hloc_fn hng_w htag_loc (cl.1 (k + 1) 0))
        (cl.1 (k + 1) 0))
    by_cases hlt : a (Fin.last k) < count n (fun i => a i.castSucc) * max (C n fun i => a i.castSucc).numGates 1
    · have hne := hcs_ne n a
      by_cases hloc : a (Fin.last k) % max (C n fun i => a i.castSucc).numGates 1 < (C n fun i => a i.castSucc).numGates
      · simp only [parReplicateCircuit, copySize, hlt, hne, hloc, ↓reduceDIte, ↓reduceIte]
        cases (C n fun i => a i.castSucc).gate ⟨_, hloc⟩ <;> rfl
      · simp only [parReplicateCircuit, copySize, hlt, hne, hloc, ↓reduceDIte, ↓reduceIte]; rfl
    · simp only [parReplicateCircuit, copySize, hlt, ↓reduceDIte, ↓reduceIte]
  · -- gateArg1
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hlast htot_ng_w
        (registerComputable_ifLt _ _ _ _ hloc_fn hng_w
          (registerComputable_ifEq _ _ _ _ htag_loc (cl.1 (k + 1) 0) harg1_loc
            (registerComputable_ifEq _ _ _ _ htag_loc (cl.1 (k + 1) 1)
              (cl.2.2.2.1 (k + 1) _ _ (cl.2.2.2.2.2.1 (k + 1) _ _ hidx_fn hni_w) harg1_loc)
              (cl.2.2.2.1 (k + 1) _ _ hbase_fn harg1_loc)))
          (cl.1 (k + 1) 0))
        (cl.1 (k + 1) 0))
    by_cases hlt : a (Fin.last k) < count n (fun i => a i.castSucc) * max (C n fun i => a i.castSucc).numGates 1
    · have hne := hcs_ne n a
      by_cases hloc : a (Fin.last k) % max (C n fun i => a i.castSucc).numGates 1 < (C n fun i => a i.castSucc).numGates
      · simp only [parReplicateCircuit, copySize, hlt, hne, hloc, ↓reduceDIte, ↓reduceIte]
        cases (C n fun i => a i.castSucc).gate ⟨_, hloc⟩ <;> rfl
      · simp only [parReplicateCircuit, copySize, hlt, hne, hloc, ↓reduceDIte, ↓reduceIte]; rfl
    · simp only [parReplicateCircuit, copySize, hlt, ↓reduceDIte, ↓reduceIte]
  · -- gateArg2
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hlast htot_ng_w
        (registerComputable_ifLt _ _ _ _ hloc_fn hng_w
          (registerComputable_ifLe _ _ _ _ htag_loc (cl.1 (k + 1) 2) (cl.1 (k + 1) 0)
            (cl.2.2.2.1 (k + 1) _ _ hbase_fn harg2_loc))
          (cl.1 (k + 1) 0))
        (cl.1 (k + 1) 0))
    by_cases hlt : a (Fin.last k) < count n (fun i => a i.castSucc) * max (C n fun i => a i.castSucc).numGates 1
    · have hne := hcs_ne n a
      by_cases hloc : a (Fin.last k) % max (C n fun i => a i.castSucc).numGates 1 < (C n fun i => a i.castSucc).numGates
      · simp only [parReplicateCircuit, copySize, hlt, hne, hloc, ↓reduceDIte, ↓reduceIte]
        cases (C n fun i => a i.castSucc).gate ⟨_, hloc⟩ <;> rfl
      · simp only [parReplicateCircuit, copySize, hlt, hne, hloc, ↓reduceDIte, ↓reduceIte]; rfl
    · simp only [parReplicateCircuit, copySize, hlt, ↓reduceDIte, ↓reduceIte]
  · -- depth
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hlast htot_ng_w
        (registerComputable_ifLt _ _ _ _ hloc_fn hng_w hdep_loc (cl.1 (k + 1) 0))
        (cl.1 (k + 1) 0))
    by_cases hlt : a (Fin.last k) < count n (fun i => a i.castSucc) * max (C n fun i => a i.castSucc).numGates 1
    · have hne := hcs_ne n a
      by_cases hloc : a (Fin.last k) % max (C n fun i => a i.castSucc).numGates 1 < (C n fun i => a i.castSucc).numGates
      · simp only [parReplicateCircuit, copySize, hlt, hne, hloc, ↓reduceDIte, ↓reduceIte]
      · simp only [parReplicateCircuit, copySize, hlt, hne, hloc, ↓reduceDIte, ↓reduceIte]
    · simp only [parReplicateCircuit, copySize, hlt, ↓reduceDIte, ↓reduceIte]
  · -- outputGate
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hlast htot_no_w
        (registerComputable_ifEq _ _ _ _ hno_w (cl.1 (k + 1) 0) (cl.1 (k + 1) 0)
          (cl.2.2.2.1 (k + 1) _ _ (cl.2.2.2.2.2.1 (k + 1) _ _ hoidx_fn hcs_w) hog_loc))
        (cl.1 (k + 1) 0))
    by_cases hlt : a (Fin.last k) < count n (fun i => a i.castSucc) * (C n fun i => a i.castSucc).numOutputs
    · have hne : (C n fun i => a i.castSucc).numOutputs ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hlt; exact absurd hlt (Nat.not_lt_zero _)
      have hloc_o : a (Fin.last k) % (C n fun i => a i.castSucc).numOutputs < (C n fun i => a i.castSucc).numOutputs :=
        Nat.mod_lt _ (Nat.pos_of_ne_zero hne)
      simp only [parReplicateCircuit, copySize, hlt, hne, hloc_o, ↓reduceDIte, ↓reduceIte]
    · simp only [parReplicateCircuit, hlt, ↓reduceDIte, ↓reduceIte]

lemma parReplicateCircuit_circuitDepth (k : ℕ) (C : BoolCircuit) :
    (parReplicateCircuit k C).circuitDepth ≤ C.circuitDepth ∧
    (k ≠ 0 → (parReplicateCircuit k C).circuitDepth = C.circuitDepth) := by
  have hle : (parReplicateCircuit k C).circuitDepth ≤ C.circuitDepth := by
    refine Finset.sup_le fun g _ => ?_
    simp only [parReplicateCircuit]
    split_ifs with hloc
    · exact C.depth_le_circuitDepth ⟨_, hloc⟩
    · exact Nat.zero_le _
  refine ⟨hle, fun hk => le_antisymm hle ?_⟩
  by_cases hng : C.numGates = 0
  · refine Finset.sup_le fun g _ => absurd (lt_of_lt_of_eq g.2 hng) (Nat.not_lt_zero _)
  · refine Finset.sup_le fun g _ => ?_
    let cs := max C.numGates 1
    have hcs_ge : C.numGates ≤ cs := le_max_left _ _
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    have hlt : g.1 < k * cs := by nlinarith [g.2]
    have hg_lt_cs : g.1 < cs := lt_of_lt_of_le g.2 hcs_ge
    let g' : Fin (parReplicateCircuit k C).numGates := ⟨g.1, hlt⟩
    have hdp : C.depth g = (parReplicateCircuit k C).depth g' := by
      simp only [parReplicateCircuit, g']
      rw [Nat.mod_eq_of_lt hg_lt_cs, dif_pos g.2, Fin.eta]
    rw [hdp]
    exact (parReplicateCircuit k C).depth_le_circuitDepth g'

lemma composeCircuit_circuitDepth_eq (A B : BoolCircuit)
    (w : Fin B.numInputs → Fin A.numInputs ⊕ Fin A.numOutputs) :
    (composeCircuit A B w).circuitDepth =
      if B.numGates = 0 then A.circuitDepth else A.circuitDepth + 1 + B.circuitDepth := by
  by_cases hB : B.numGates = 0
  · rw [if_pos hB]
    refine le_antisymm (Finset.sup_le fun g _ => ?_) (Finset.sup_le fun g _ => ?_)
    · have hlt : g.1 < A.numGates := by
        have hg2 : g.1 < A.numGates + B.numGates := g.2
        omega
      simp only [composeCircuit, dif_pos hlt]
      exact A.depth_le_circuitDepth ⟨g.1, hlt⟩
    · have hlt : g.1 < (composeCircuit A B w).numGates := by
        simp only [composeCircuit]; omega
      have hdp : A.depth g = (composeCircuit A B w).depth ⟨g.1, hlt⟩ := by
        simp only [composeCircuit, dif_pos g.2, Fin.eta]
      rw [hdp]
      exact (composeCircuit A B w).depth_le_circuitDepth ⟨g.1, hlt⟩
  · rw [if_neg hB]
    have hle : (composeCircuit A B w).circuitDepth ≤ A.circuitDepth + 1 + B.circuitDepth := by
      refine Finset.sup_le fun g _ => ?_
      simp only [composeCircuit]
      split_ifs with hlt
      · exact le_trans (A.depth_le_circuitDepth ⟨g.1, hlt⟩) (le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ _))
      · have h2 : g.1 - A.numGates < B.numGates := by
          have hg2 : g.1 < A.numGates + B.numGates := g.2
          omega
        exact Nat.add_le_add_left (B.depth_le_circuitDepth ⟨g.1 - A.numGates, h2⟩) _
    refine le_antisymm hle ?_
    have hne : (Finset.univ : Finset (Fin B.numGates)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hB⟩, Finset.mem_univ _⟩
    obtain ⟨g0, _, hg0⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin B.numGates)) hne B.depth
    have hB_eq : B.circuitDepth = B.depth g0 := hg0
    rw [hB_eq]
    have hg' : A.numGates + g0.1 < (composeCircuit A B w).numGates := by
      simp only [composeCircuit]; exact Nat.add_lt_add_left g0.2 A.numGates
    have hnot : ¬ (A.numGates + g0.1 < A.numGates) := by omega
    have hdp : (composeCircuit A B w).depth ⟨A.numGates + g0.1, hg'⟩ = A.circuitDepth + 1 + B.depth g0 := by
      simp only [composeCircuit, dif_neg hnot, Nat.add_sub_cancel_left, Fin.eta]
    rw [← hdp]
    exact (composeCircuit A B w).depth_le_circuitDepth ⟨A.numGates + g0.1, hg'⟩

lemma binaryTreeLevelCircuit_numGates (L b : ℕ) (op : BoolCircuit)
    (hopIn : op.numInputs = 2 * b) (hopOut : op.numOutputs = b) :
    (binaryTreeLevelCircuit L b op hopIn hopOut).numGates =
      (2 ^ L - 1) * max op.numGates 1 + b := by
  induction L with
  | zero =>
    simp [binaryTreeLevelCircuit, binaryTreeLevelCircuitAux, wirePermCircuit]
  | succ L' ih =>
    change (parReplicateCircuit (2 ^ L') op).numGates +
      (binaryTreeLevelCircuit L' b op hopIn hopOut).numGates = _
    rw [ih]
    have hng : (parReplicateCircuit (2 ^ L') op).numGates = 2 ^ L' * max op.numGates 1 := rfl
    rw [hng, ← Nat.add_assoc, ← Nat.add_mul]
    congr 2
    have hp : 1 ≤ 2 ^ L' := Nat.one_le_pow L' 2 (by decide)
    have hp2 : 2 ^ (L' + 1) = 2 ^ L' + 2 ^ L' := by ring
    omega

lemma binaryTreeLevelCircuit_outputGate (L b : ℕ) (op : BoolCircuit)
    (hopIn : op.numInputs = 2 * b) (hopOut : op.numOutputs = b) (o : Fin b) :
    ((binaryTreeLevelCircuit L b op hopIn hopOut).outputGate
      ⟨o.1, by simp [o.2]⟩).1 = (2 ^ L - 1) * max op.numGates 1 + o.1 := by
  induction L with
  | zero =>
    simp [binaryTreeLevelCircuit, binaryTreeLevelCircuitAux, wirePermCircuit]
  | succ L' ih =>
    change (parReplicateCircuit (2 ^ L') op).numGates +
      ((binaryTreeLevelCircuit L' b op hopIn hopOut).outputGate ⟨o.1, by simp [o.2]⟩).1 = _
    rw [ih]
    have hng : (parReplicateCircuit (2 ^ L') op).numGates = 2 ^ L' * max op.numGates 1 := rfl
    rw [hng, ← Nat.add_assoc, ← Nat.add_mul]
    congr 2
    have hp : 1 ≤ 2 ^ L' := Nat.one_le_pow L' 2 (by decide)
    have hp2 : 2 ^ (L' + 1) = 2 ^ L' + 2 ^ L' := by ring
    omega

lemma binaryTreeLevelCircuit_circuitDepth (L b : ℕ) (op : BoolCircuit)
    (hopIn : op.numInputs = 2 * b) (hopOut : op.numOutputs = b) :
    (binaryTreeLevelCircuit L b op hopIn hopOut).circuitDepth =
      if b = 0 then (if L = 0 then 0 else L * op.circuitDepth + (L - 1))
      else L * (op.circuitDepth + 1) := by
  induction L with
  | zero =>
    have h0 : (binaryTreeLevelCircuit 0 b op hopIn hopOut).circuitDepth = 0 := by
      dsimp only [binaryTreeLevelCircuit, binaryTreeLevelCircuitAux, BoolCircuit.circuitDepth, wirePermCircuit]
      apply Nat.eq_zero_of_le_zero
      exact Finset.sup_le fun _ _ => le_rfl
    rw [h0]; split_ifs <;> simp
  | succ L' ih =>
    have hcd_compose : (binaryTreeLevelCircuit (L' + 1) b op hopIn hopOut).circuitDepth =
        if (binaryTreeLevelCircuit L' b op hopIn hopOut).numGates = 0 then
          (parReplicateCircuit (2 ^ L') op).circuitDepth
        else (parReplicateCircuit (2 ^ L') op).circuitDepth + 1 +
          (binaryTreeLevelCircuit L' b op hopIn hopOut).circuitDepth :=
      composeCircuit_circuitDepth_eq _ _ _
    have hpow_ne : 2 ^ L' ≠ 0 := Nat.ne_of_gt (pow_pos (by decide) _)
    have hlay_cd := (parReplicateCircuit_circuitDepth (2 ^ L') op).2 hpow_ne
    rw [hcd_compose, hlay_cd, binaryTreeLevelCircuit_numGates]
    by_cases hb : b = 0
    · subst hb
      by_cases hL0 : L' = 0
      · subst hL0; simp
      · have hpos : (2 ^ L' - 1) * max op.numGates 1 + 0 ≠ 0 := by
          have h2 : 2 ≤ 2 ^ L' := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pos_of_ne_zero hL0)
          have hcs : 1 ≤ max op.numGates 1 := le_max_right _ _
          have hmul : 0 < (2 ^ L' - 1) * max op.numGates 1 := Nat.mul_pos (by omega) hcs
          omega
        rw [if_neg hpos, ih, if_pos rfl, if_neg hL0, if_pos rfl, if_neg (Nat.succ_ne_zero L')]
        have : 1 ≤ L' := Nat.pos_of_ne_zero hL0
        rw [Nat.succ_mul]
        omega
    · have hpos : (2 ^ L' - 1) * max op.numGates 1 + b ≠ 0 := by omega
      rw [if_neg hpos, ih, if_neg hb, if_neg hb]
      ring

lemma bt_layer_log_bounds {L q : ℕ} (hq : q < 2 ^ L - 1) :
    let j := Nat.log 2 ((2 ^ L - 1) - q)
    j < L ∧
    2 ^ L - 2 ^ (j + 1) ≤ q ∧
    q < 2 ^ L - 2 ^ j ∧
    2 ^ (j + 1) ≤ 2 ^ L := by
  have hr_lt : (2 ^ L - 1) - q < 2 ^ L := by omega
  let j := Nat.log 2 ((2 ^ L - 1) - q)
  have hj_le : 2 ^ j ≤ (2 ^ L - 1) - q := Nat.pow_log_le_self 2 (by omega)
  have hj_lt : (2 ^ L - 1) - q < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hj_L : j < L := by
    by_contra hge
    have hle : 2 ^ L ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hge)
    omega
  have hp1_le : 2 ^ (j + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide : 0 < 2) hj_L
  have hpj_le : 2 ^ j ≤ 2 ^ L := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt hj_L)
  refine ⟨hj_L, ?_, ?_, hp1_le⟩
  · dsimp only [j] at hj_lt hp1_le ⊢; omega
  · dsimp only [j] at hj_le hpj_le ⊢; omega

lemma binaryTreeLevelCircuit_gate_depth_spec (L b : ℕ) (op : BoolCircuit)
    (hopIn : op.numInputs = 2 * b) (hopOut : op.numOutputs = b) :
    ∀ (g : Fin (binaryTreeLevelCircuit L b op hopIn hopOut).numGates),
      (∀ (_hBase : (2 ^ L - 1) * max op.numGates 1 ≤ g.1),
        let T := binaryTreeLevelCircuit L b op hopIn hopOut
        let cs := max op.numGates 1
        let loc := g.1 - (2 ^ L - 1) * cs
        (L = 0 → (T.gate g).tag = 1 ∧ (T.gate g).arg1 = g.1 ∧ (T.gate g).arg2 = 0 ∧ T.depth g = 0) ∧
        (L ≠ 0 → ∃ hloc : loc < b,
          let out := (2 ^ L - 2) * cs + (op.outputGate ⟨loc, Nat.lt_of_lt_of_eq hloc hopOut.symm⟩).1
          (T.gate g).tag = 3 ∧ (T.gate g).arg1 = out ∧ (T.gate g).arg2 = out ∧
          T.depth g = L * (op.circuitDepth + 1))) ∧
      (∀ (_hLayer : g.1 < (2 ^ L - 1) * max op.numGates 1),
        let T := binaryTreeLevelCircuit L b op hopIn hopOut
        let cs := max op.numGates 1
        let q := g.1 / cs
        let j := Nat.log 2 ((2 ^ L - 1) - q)
        let base := (2 ^ L - 2 ^ (j + 1)) * cs
        let copy := q - (2 ^ L - 2 ^ (j + 1))
        let loc := g.1 % cs
        T.depth g = (L - 1 - j) * (op.circuitDepth + 1) +
          (if hl : loc < op.numGates then op.depth ⟨loc, hl⟩ else 0) ∧
        (¬ loc < op.numGates → (T.gate g).tag = 0 ∧ (T.gate g).arg1 = 0 ∧ (T.gate g).arg2 = 0) ∧
        (∀ hl : loc < op.numGates,
          let gt := op.gate ⟨loc, hl⟩
          (T.gate g).tag = (if gt.tag = 1 ∧ j + 1 < L then 3 else gt.tag) ∧
          (gt.tag = 0 → (T.gate g).arg1 = gt.arg1 ∧ (T.gate g).arg2 = 0) ∧
          (gt.tag = 2 → (T.gate g).arg1 = base + copy * cs + gt.arg1 ∧ (T.gate g).arg2 = 0) ∧
          (3 ≤ gt.tag → (T.gate g).arg1 = base + copy * cs + gt.arg1 ∧
            (T.gate g).arg2 = base + copy * cs + gt.arg2) ∧
          (gt.tag = 1 →
            let inp := copy * (2 * b) + gt.arg1
            (j + 1 = L → (T.gate g).arg1 = inp ∧ (T.gate g).arg2 = 0) ∧
            (j + 1 < L → ∃ h0 : 0 < b,
              let out := (2 ^ L - 2 ^ (j + 2)) * cs + (inp / b) * cs +
                (op.outputGate ⟨inp % b, Nat.lt_of_lt_of_eq (Nat.mod_lt _ h0) hopOut.symm⟩).1
              (T.gate g).arg1 = out ∧ (T.gate g).arg2 = out)))) := by
  induction L with
  | zero =>
    intro g
    let T := binaryTreeLevelCircuit 0 b op hopIn hopOut
    have hg_b : g.1 < b := by
      have hg' := Nat.lt_of_lt_of_eq g.2 (binaryTreeLevelCircuit_numGates 0 b op hopIn hopOut)
      simpa using hg'
    refine ⟨fun _ => ⟨fun _ => ?_, fun h0 => absurd rfl h0⟩, fun hLayer => absurd hLayer (by simp)⟩
    simp only [binaryTreeLevelCircuit, binaryTreeLevelCircuitAux, wirePermCircuit, GateOp.tag, GateOp.arg1, GateOp.arg2]
    exact ⟨trivial, trivial, trivial, trivial⟩
  | succ L' ih =>
    intro g
    let T := binaryTreeLevelCircuit (L' + 1) b op hopIn hopOut
    let cs := max op.numGates 1
    have hg_ng : g.1 < (2 ^ (L' + 1) - 1) * cs + b :=
      Nat.lt_of_lt_of_eq g.2 (binaryTreeLevelCircuit_numGates (L' + 1) b op hopIn hopOut)
    let layer := parReplicateCircuit (2 ^ L') op
    let rest := binaryTreeLevelCircuit L' b op hopIn hopOut
    have hlayer_ng : layer.numGates = 2 ^ L' * cs := rfl
    have hcs_pos : 0 < cs := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
    have hpowL'_pos : 1 ≤ 2 ^ L' := Nat.one_le_pow L' 2 (by decide)
    have h2L1_eq : 2 ^ (L' + 1) - 1 = 2 ^ L' + (2 ^ L' - 1) := by
      have : 2 ^ (L' + 1) = 2 ^ L' + 2 ^ L' := by ring
      omega
    by_cases hInLayer : g.1 < layer.numGates
    · -- Case 1: g is inside layer = parReplicateCircuit (2 ^ L') op
      have hBase_false : ¬ (2 ^ (L' + 1) - 1) * cs ≤ g.1 := by
        rw [hlayer_ng] at hInLayer
        have hle1 : 2 ^ L' ≤ 2 ^ (L' + 1) - 1 := by omega
        exact Nat.not_le_of_lt (lt_of_lt_of_le hInLayer (Nat.mul_le_mul_right cs hle1))
      refine ⟨fun hBase => absurd hBase hBase_false, fun _ => ?_⟩
      have hq_lt_pow : g.1 / cs < 2 ^ L' := by
        rw [hlayer_ng] at hInLayer
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hq_lt : g.1 / cs < 2 ^ (L' + 1) - 1 := by omega
      have hlog_eq : Nat.log 2 ((2 ^ (L' + 1) - 1) - g.1 / cs) = L' := by
        have hp2 : 2 ^ (L' + 1) = 2 ^ L' + 2 ^ L' := by ring
        have h1 : 2 ^ L' ≤ (2 ^ (L' + 1) - 1) - g.1 / cs := by
          dsimp only [cs] at hq_lt_pow ⊢; omega
        have h2 : (2 ^ (L' + 1) - 1) - g.1 / cs < 2 ^ (L' + 1) :=
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.pow_pos (by decide : 0 < 2)) Nat.one_pos)
        have hup : Nat.log 2 ((2 ^ (L' + 1) - 1) - g.1 / cs) < L' + 1 := by
          by_contra hge
          have hle1 : 2 ^ (L' + 1) ≤ 2 ^ Nat.log 2 ((2 ^ (L' + 1) - 1) - g.1 / cs) :=
            Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hge)
          have hle2 : 2 ^ Nat.log 2 ((2 ^ (L' + 1) - 1) - g.1 / cs) ≤ (2 ^ (L' + 1) - 1) - g.1 / cs :=
            Nat.pow_log_le_self 2 (by omega)
          omega
        exact le_antisymm (Nat.lt_succ_iff.mp hup) (Nat.le_log_of_pow_le (by decide) h1)
      have hInLayer_raw : g.1 < (parReplicateCircuit (2 ^ L') op).numGates := hInLayer
      have hdp : T.depth g = (L' + 1 - 1 - L') * (op.circuitDepth + 1) +
          (if hl : g.1 % cs < op.numGates then op.depth ⟨g.1 % cs, hl⟩ else 0) := by
        have hsub0 : L' + 1 - 1 - L' = 0 := by omega
        rw [hsub0, zero_mul, zero_add]
        dsimp only [T]
        simp only [binaryTreeLevelCircuit, binaryTreeLevelCircuitAux, composeCircuit]
        rw [dif_pos hInLayer_raw]
        rfl
      dsimp only
      change _ ∧ _ ∧ _
      dsimp only [cs] at hlog_eq hdp ⊢
      rw [hlog_eq]
      refine ⟨hdp, fun hnoloc => ?_, fun hl => ?_⟩
      · simp only [binaryTreeLevelCircuit, binaryTreeLevelCircuitAux, composeCircuit]
        rw [dif_pos hInLayer_raw]
        simp only [parReplicateCircuit, dif_neg hnoloc]
        exact ⟨rfl, rfl, rfl⟩
      · have hj1_lt : ¬ (L' + 1 < L' + 1) := Nat.lt_irrefl _
        simp only [hj1_lt, and_false, ↓reduceIte]
        rw [Nat.sub_self, Nat.sub_zero, zero_mul, zero_add]
        simp only [binaryTreeLevelCircuit, binaryTreeLevelCircuitAux, composeCircuit]
        rw [dif_pos hInLayer_raw]
        simp only [parReplicateCircuit, dif_pos hl]
        cases hgate : op.gate ⟨g.1 % max op.numGates 1, hl⟩ with
        | const c =>
          refine ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by simp [GateOp.tag]),
            fun h => absurd h (by simp [GateOp.tag]), fun h => absurd h (by simp [GateOp.tag])⟩
        | input ii =>
          refine ⟨rfl, fun h => absurd h (by simp [GateOp.tag]),
            fun h => absurd h (by simp [GateOp.tag]),
            fun h => absurd h (by simp [GateOp.tag]), fun _ => ?_⟩
          refine ⟨fun _ => ?_, fun hlt => False.elim hlt⟩
          simp [GateOp.arg1, GateOp.arg2, hopIn]
        | not c =>
          refine ⟨rfl, fun h => absurd h (by simp [GateOp.tag]),
            fun _ => by simp [GateOp.arg1, GateOp.arg2],
            fun h => absurd h (by simp [GateOp.tag]), fun h => absurd h (by simp [GateOp.tag])⟩
        | and c₁ c₂ =>
          refine ⟨rfl, fun h => absurd h (by simp [GateOp.tag]),
            fun h => absurd h (by simp [GateOp.tag]),
            fun _ => by simp [GateOp.arg1, GateOp.arg2],
            fun h => absurd h (by simp [GateOp.tag])⟩
        | or c₁ c₂ =>
          refine ⟨rfl, fun h => absurd h (by simp [GateOp.tag]),
            fun h => absurd h (by simp [GateOp.tag]),
            fun _ => by simp [GateOp.arg1, GateOp.arg2],
            fun h => absurd h (by simp [GateOp.tag])⟩
    · -- Case 2: g ≥ layer.numGates = 2 ^ L' * cs, so g' := g - layer.numGates inside rest
      have hge_layer : 2 ^ L' * max op.numGates 1 ≤ g.1 := by
        rw [hlayer_ng] at hInLayer; exact Nat.le_of_not_lt hInLayer
      have hg'_lt : g.1 - 2 ^ L' * cs < rest.numGates := by
        refine Nat.lt_of_lt_of_eq ?_ (binaryTreeLevelCircuit_numGates L' b op hopIn hopOut).symm
        dsimp only [cs] at hg_ng ⊢
        rw [h2L1_eq, Nat.add_mul] at hg_ng
        omega
      let g' : Fin rest.numGates := ⟨g.1 - 2 ^ L' * cs, hg'_lt⟩
      have hih := ih g'
      have hlay_cd := (parReplicateCircuit_circuitDepth (2 ^ L') op).2 (Nat.ne_of_gt hpowL'_pos)
      have hInLayer_raw : ¬ g.1 < (parReplicateCircuit (2 ^ L') op).numGates := hInLayer
      have hT_depth : T.depth g = op.circuitDepth + 1 + rest.depth g' := by
        simp only [T, binaryTreeLevelCircuit, binaryTreeLevelCircuitAux, composeCircuit]
        rw [dif_neg hInLayer_raw, hlay_cd]; rfl
      refine ⟨fun hBase => ⟨fun h0 => absurd h0 (Nat.succ_ne_zero _), fun _ => ?_⟩, fun hLayer => ?_⟩
      · dsimp only [cs] at hBase ⊢
        have hBase' : (2 ^ L' - 1) * max op.numGates 1 ≤ g'.1 := by
          dsimp only [g', cs]; rw [h2L1_eq, Nat.add_mul] at hBase; omega
        have hloc_eq : g'.1 - (2 ^ L' - 1) * max op.numGates 1 = g.1 - (2 ^ (L' + 1) - 1) * max op.numGates 1 := by
          dsimp only [g', cs]; rw [h2L1_eq, Nat.add_mul]; omega
        by_cases hL'0 : L' = 0
        · subst hL'0
          have hloc_b : g.1 - (2 ^ 1 - 1) * max op.numGates 1 < b := by omega
          have hg'_b : g'.1 < b := by dsimp only [g', cs]; omega
          obtain ⟨h0_res, _⟩ := hih.1 (by simp : (2 ^ 0 - 1) * max op.numGates 1 ≤ g'.1)
          have hgt0 := h0_res rfl
          have hrest0 : rest.gate g' = .input ⟨g'.1, by rw [binaryTreeLevelCircuit_numInputs]; simpa using hg'_b⟩ := by
            simp only [rest, binaryTreeLevelCircuit, binaryTreeLevelCircuitAux, wirePermCircuit]
          have hg'_o : g'.1 < op.numOutputs := Nat.lt_of_lt_of_eq hg'_b hopOut.symm
          have hout_eq : ((parReplicateCircuit (2 ^ 0) op).outputGate
              ⟨g'.1, by simp [parReplicateCircuit, hopOut, hg'_b]⟩).1 =
              (op.outputGate ⟨g'.1, hg'_o⟩).1 := by
            by_cases hb0 : op.numOutputs = 0
            · rw [hopOut] at hb0; omega
            · simp only [parReplicateCircuit, dif_neg hb0, Nat.div_eq_of_lt hg'_o, Nat.mod_eq_of_lt hg'_o]
              simp
          have hcs_ge : op.numGates ≤ max op.numGates 1 := le_max_left _ _
          have ho_lt_sum : (op.outputGate ⟨g'.1, hg'_o⟩).1 < 2 ^ 0 * max op.numGates 1 + b := by
            have ho := (op.outputGate ⟨g'.1, hg'_o⟩).2
            rw [pow_zero, one_mul]; omega
          have hng0 : T.numGates = max op.numGates 1 + b := by
            simpa [T] using binaryTreeLevelCircuit_numGates 1 b op hopIn hopOut
          have ho_lt_T : (op.outputGate ⟨g'.1, hg'_o⟩).1 < T.numGates := by
            rw [pow_zero, one_mul] at ho_lt_sum; omega
          have hgate_and : T.gate g = .and
              ⟨(op.outputGate ⟨g'.1, hg'_o⟩).1, ho_lt_T⟩
              ⟨(op.outputGate ⟨g'.1, hg'_o⟩).1, ho_lt_T⟩ := by
            simp only [T, binaryTreeLevelCircuit, binaryTreeLevelCircuitAux, composeCircuit]
            rw [dif_neg hInLayer_raw]
            erw [hrest0]
            dsimp only
            simp only [← hout_eq]
          refine ⟨hloc_b, ?_⟩
          have hloc_g' : g.1 - (2 ^ 1 - 1) * max op.numGates 1 = g'.1 := by dsimp only [g', cs]; omega
          rw [hgate_and, hT_depth, hgt0.2.2.2]
          simp only [GateOp.tag, GateOp.arg1, GateOp.arg2]
          have hout_fin : (op.outputGate ⟨g'.1, hg'_o⟩).1 =
              (2 ^ (0 + 1) - 2) * max op.numGates 1 +
                (op.outputGate ⟨g.1 - (2 ^ (0 + 1) - 1) * max op.numGates 1,
                  Nat.lt_of_lt_of_eq hloc_b hopOut.symm⟩).1 := by
            have hz : 2 ^ (0 + 1) - 2 = 0 := by decide
            rw [hz, zero_mul, zero_add]
            exact congrArg Fin.val (congrArg op.outputGate (Fin.ext hloc_g'.symm))
          refine ⟨trivial, hout_fin, hout_fin, by ring⟩
        · obtain ⟨hloc', htag', harg1', harg2', hdp'⟩ := (hih.1 hBase').2 hL'0
          have htag3 : (rest.gate g').tag = 3 := htag'
          have hloc_b : g.1 - (2 ^ (L' + 1) - 1) * max op.numGates 1 < b := by omega
          refine ⟨hloc_b, ?_⟩
          have h2L1_2 : (2 ^ (L' + 1) - 2) * max op.numGates 1 =
              2 ^ L' * max op.numGates 1 + (2 ^ L' - 2) * max op.numGates 1 := by
            have hle2 : 2 ≤ 2 ^ L' := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pos_of_ne_zero hL'0)
            have hp2 : 2 ^ (L' + 1) = 2 ^ L' + 2 ^ L' := by ring
            rw [← Nat.add_mul]; congr 1; omega
          have hshift : ∃ g1 g2 : Fin T.numGates,
              T.gate g = .and g1 g2 ∧ g1.1 = 2 ^ L' * max op.numGates 1 + (rest.gate g').arg1 ∧
              g2.1 = 2 ^ L' * max op.numGates 1 + (rest.gate g').arg2 := by
            simp only [T, binaryTreeLevelCircuit, binaryTreeLevelCircuitAux, composeCircuit]
            rw [dif_neg hInLayer_raw]
            cases hrg : rest.gate g' with
            | const _ => rw [hrg] at htag3; simp [GateOp.tag] at htag3
            | input _ => rw [hrg] at htag3; simp [GateOp.tag] at htag3
            | not _ => rw [hrg] at htag3; simp [GateOp.tag] at htag3
            | and c₁ c₂ =>
              erw [hrg]
              refine ⟨⟨_, _⟩, ⟨_, _⟩, rfl, ?_, ?_⟩ <;>
                simp [GateOp.arg1, GateOp.arg2, parReplicateCircuit]
            | or _ _ => rw [hrg] at htag3; simp [GateOp.tag] at htag3
          obtain ⟨g1, g2, hTg, hg1, hg2⟩ := hshift
          rw [hTg, hT_depth, hdp']
          simp only [GateOp.tag, GateOp.arg1, GateOp.arg2]
          rw [hg1, hg2, harg1', harg2']
          have hfin_eq : (⟨g'.1 - (2 ^ L' - 1) * max op.numGates 1, Nat.lt_of_lt_of_eq hloc' hopOut.symm⟩ : Fin op.numOutputs) =
              ⟨g.1 - (2 ^ (L' + 1) - 1) * max op.numGates 1, Nat.lt_of_lt_of_eq hloc_b hopOut.symm⟩ := Fin.ext hloc_eq
          refine ⟨trivial, ?_, ?_, by ring⟩
          · rw [h2L1_2, Nat.add_assoc, hfin_eq]
          · rw [h2L1_2, Nat.add_assoc, hfin_eq]
      · -- g < (2^(L'+1) - 1) * cs, and g ≥ 2^L' * cs
        dsimp only [cs] at hLayer ⊢
        have hLayer' : g'.1 < (2 ^ L' - 1) * max op.numGates 1 := by
          dsimp only [g', cs]; rw [h2L1_eq, Nat.add_mul] at hLayer; omega
        have hadd : g.1 = g'.1 + 2 ^ L' * max op.numGates 1 := by dsimp only [g', cs]; omega
        have hq'_eq : g'.1 / max op.numGates 1 = g.1 / max op.numGates 1 - 2 ^ L' := by
          dsimp only [cs] at hcs_pos
          have hdiv := Nat.add_mul_div_right g'.1 (2 ^ L') hcs_pos
          rw [← hadd] at hdiv
          exact (Nat.sub_eq_of_eq_add hdiv).symm
        have hloc'_eq : g'.1 % max op.numGates 1 = g.1 % max op.numGates 1 := by
          have := Nat.add_mul_mod_self_right g'.1 (2 ^ L') (max op.numGates 1)
          rw [← hadd] at this; exact this.symm
        have hq_ge : 2 ^ L' ≤ g.1 / max op.numGates 1 := (Nat.le_div_iff_mul_le hcs_pos).mpr hge_layer
        have hq'_lt : g'.1 / max op.numGates 1 < 2 ^ L' - 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hr_eq : (2 ^ L' - 1) - g'.1 / max op.numGates 1 = (2 ^ (L' + 1) - 1) - g.1 / max op.numGates 1 := by
          rw [hq'_eq]
          have : 2 ^ (L' + 1) = 2 ^ L' + 2 ^ L' := by ring
          omega
        obtain ⟨hj_L', hq'_low, hq'_hi, hp1_L'⟩ := bt_layer_log_bounds hq'_lt
        let j := Nat.log 2 ((2 ^ (L' + 1) - 1) - g.1 / max op.numGates 1)
        have hj_eq : Nat.log 2 ((2 ^ L' - 1) - g'.1 / max op.numGates 1) = j := by rw [hr_eq]
        have hp1' : 2 ^ (j + 1) ≤ 2 ^ L' := by simpa only [j, ← hr_eq] using hp1_L'
        have hbase_eq : (2 ^ (L' + 1) - 2 ^ (j + 1)) * max op.numGates 1 =
            2 ^ L' * max op.numGates 1 + (2 ^ L' - 2 ^ (j + 1)) * max op.numGates 1 := by
          have hp2 : 2 ^ (L' + 1) = 2 ^ L' + 2 ^ L' := by ring
          rw [← Nat.add_mul]; congr 1; omega
        have hcopy_eq : g.1 / max op.numGates 1 - (2 ^ (L' + 1) - 2 ^ (j + 1)) =
            g'.1 / max op.numGates 1 - (2 ^ L' - 2 ^ (j + 1)) := by
          have hp2 : 2 ^ (L' + 1) = 2 ^ L' + 2 ^ L' := by ring
          rw [hq'_eq]; omega
        obtain ⟨ih_dp, ih_noloc, ih_loc⟩ := hih.2 hLayer'
        rw [hj_eq] at ih_dp
        rw [hloc'_eq] at ih_dp ih_noloc
        have hj_lt_L' : j < L' := by simpa only [j, ← hr_eq] using hj_L'
        have hj1_lt_L : j + 1 < L' + 1 := by omega
        refine ⟨?_, fun hnoloc => ?_, fun hl => ?_⟩
        · rw [hT_depth, ih_dp]
          have : L' + 1 - 1 - j = 1 + (L' - 1 - j) := by omega
          rw [this, Nat.add_mul, one_mul]; ring
        · obtain ⟨ht0, ha10, ha20⟩ := ih_noloc hnoloc
          simp only [binaryTreeLevelCircuit, binaryTreeLevelCircuitAux, composeCircuit]
          rw [dif_neg hInLayer_raw]
          cases hrg : rest.gate g' with
          | const b' => erw [hrg]; rw [hrg] at ha10; simp only [GateOp.arg1] at ha10; exact ⟨rfl, ha10, rfl⟩
          | input _ => rw [hrg] at ht0; simp [GateOp.tag] at ht0
          | not _ => rw [hrg] at ht0; simp [GateOp.tag] at ht0
          | and _ _ => rw [hrg] at ht0; simp [GateOp.tag] at ht0
          | or _ _ => rw [hrg] at ht0; simp [GateOp.tag] at ht0
        · have hl' : g'.1 % max op.numGates 1 < op.numGates := by rwa [hloc'_eq]
          obtain ⟨ih_tag, ih_t0, ih_t2, ih_t3, ih_t1⟩ := ih_loc hl'
          rw [hj_eq] at ih_tag ih_t2 ih_t3 ih_t1
          rw [hcopy_eq.symm] at ih_t2 ih_t3 ih_t1
          have hfin_loc : (⟨g'.1 % max op.numGates 1, hl'⟩ : Fin op.numGates) =
              ⟨g.1 % max op.numGates 1, hl⟩ := Fin.ext hloc'_eq
          rw [hfin_loc] at ih_tag ih_t0 ih_t2 ih_t3 ih_t1
          cases hgt : op.gate ⟨g.1 % max op.numGates 1, hl⟩ with
          | const c =>
            rw [hgt] at ih_tag ih_t0
            simp only [GateOp.tag] at ih_tag ih_t0
            simp only [binaryTreeLevelCircuit, binaryTreeLevelCircuitAux, composeCircuit]
            rw [dif_neg hInLayer_raw]
            cases hrg : rest.gate g' with
            | const b' =>
              erw [hrg]; rw [hrg] at ih_t0; obtain ⟨ha1, ha2⟩ := ih_t0 trivial
              simp only [GateOp.tag, GateOp.arg1, GateOp.arg2] at ha1 ha2 ⊢
              exact ⟨rfl, fun _ => ⟨ha1, ha2⟩, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
            | input _ => rw [hrg] at ih_tag; simp at ih_tag
            | not _ => rw [hrg] at ih_tag; simp at ih_tag
            | and _ _ => rw [hrg] at ih_tag; simp at ih_tag
            | or _ _ => rw [hrg] at ih_tag; simp at ih_tag
          | not c =>
            rw [hgt] at ih_tag ih_t2
            simp only [GateOp.tag] at ih_tag ih_t2
            simp only [binaryTreeLevelCircuit, binaryTreeLevelCircuitAux, composeCircuit]
            rw [dif_neg hInLayer_raw]
            cases hrg : rest.gate g' with
            | const _ => rw [hrg] at ih_tag; simp at ih_tag
            | input _ => rw [hrg] at ih_tag; simp at ih_tag
            | not d =>
              erw [hrg]; rw [hrg] at ih_t2; obtain ⟨ha1, _⟩ := ih_t2 trivial
              simp only [GateOp.tag, GateOp.arg1, GateOp.arg2] at ha1 ⊢
              refine ⟨rfl, fun h => absurd h (by decide), fun _ => ⟨?_, trivial⟩,
                fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
              exact (congrArg (2 ^ L' * max op.numGates 1 + ·) ha1).trans (by rw [hbase_eq]; ring)
            | and _ _ => rw [hrg] at ih_tag; simp at ih_tag
            | or _ _ => rw [hrg] at ih_tag; simp at ih_tag
          | and c₁ c₂ =>
            rw [hgt] at ih_tag ih_t3
            simp only [GateOp.tag] at ih_tag ih_t3
            simp only [binaryTreeLevelCircuit, binaryTreeLevelCircuitAux, composeCircuit]
            rw [dif_neg hInLayer_raw]
            cases hrg : rest.gate g' with
            | const _ => rw [hrg] at ih_tag; simp at ih_tag
            | input _ => rw [hrg] at ih_tag; simp at ih_tag
            | not _ => rw [hrg] at ih_tag; simp at ih_tag
            | and d₁ d₂ =>
              erw [hrg]; rw [hrg] at ih_t3; obtain ⟨ha1, ha2⟩ := ih_t3 (by decide)
              simp only [GateOp.tag, GateOp.arg1, GateOp.arg2] at ha1 ha2 ⊢
              refine ⟨rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
                fun _ => ⟨?_, ?_⟩, fun h => absurd h (by decide)⟩
              · exact (congrArg (2 ^ L' * max op.numGates 1 + ·) ha1).trans (by rw [hbase_eq]; ring)
              · exact (congrArg (2 ^ L' * max op.numGates 1 + ·) ha2).trans (by rw [hbase_eq]; ring)
            | or _ _ => rw [hrg] at ih_tag; simp at ih_tag
          | or c₁ c₂ =>
            rw [hgt] at ih_tag ih_t3
            simp only [GateOp.tag] at ih_tag ih_t3
            simp only [binaryTreeLevelCircuit, binaryTreeLevelCircuitAux, composeCircuit]
            rw [dif_neg hInLayer_raw]
            cases hrg : rest.gate g' with
            | const _ => rw [hrg] at ih_tag; simp at ih_tag
            | input _ => rw [hrg] at ih_tag; simp at ih_tag
            | not _ => rw [hrg] at ih_tag; simp at ih_tag
            | and _ _ => rw [hrg] at ih_tag; simp at ih_tag
            | or d₁ d₂ =>
              erw [hrg]; rw [hrg] at ih_t3; obtain ⟨ha1, ha2⟩ := ih_t3 (by decide)
              simp only [GateOp.tag, GateOp.arg1, GateOp.arg2] at ha1 ha2 ⊢
              refine ⟨rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
                fun _ => ⟨?_, ?_⟩, fun h => absurd h (by decide)⟩
              · exact (congrArg (2 ^ L' * max op.numGates 1 + ·) ha1).trans (by rw [hbase_eq]; ring)
              · exact (congrArg (2 ^ L' * max op.numGates 1 + ·) ha2).trans (by rw [hbase_eq]; ring)
          | input ii =>
            rw [hgt] at ih_tag ih_t1
            simp only [GateOp.tag, GateOp.arg1] at ih_tag ih_t1
            have hii_2b : ii.1 < 2 * b := by rw [← hopIn]; exact ii.2
            have hb_pos : 0 < b := by omega
            have hj1_log : Nat.log 2 ((2 ^ (L' + 1) - 1) - g.1 / max op.numGates 1) + 1 < L' + 1 := hj1_lt_L
            by_cases hjL' : j + 1 = L'
            · simp only [hjL', Nat.lt_irrefl, and_false, ↓reduceIte] at ih_tag
              obtain ⟨hfin, _⟩ := ih_t1 trivial
              have hfin' := hfin hjL'
              simp only [binaryTreeLevelCircuit, binaryTreeLevelCircuitAux, composeCircuit]
              rw [dif_neg hInLayer_raw]
              cases hrg : rest.gate g' with
              | const _ => rw [hrg] at ih_tag; simp at ih_tag
              | not _ => rw [hrg] at ih_tag; simp at ih_tag
              | and _ _ => rw [hrg] at ih_tag; simp at ih_tag
              | or _ _ => rw [hrg] at ih_tag; simp at ih_tag
              | input inp =>
                erw [hrg]; rw [hrg] at hfin'; obtain ⟨hinp, _⟩ := hfin'
                simp only at hinp
                have hout_eq : ((parReplicateCircuit (2 ^ L') op).outputGate
                    ⟨inp.1, by simp [parReplicateCircuit, hopOut]; exact Nat.lt_of_lt_of_eq inp.2 (by simp [rest])⟩).1 =
                    (inp.1 / b) * max op.numGates 1 + (op.outputGate ⟨inp.1 % b, Nat.lt_of_lt_of_eq (Nat.mod_lt _ hb_pos) hopOut.symm⟩).1 := by
                  have hb_ne : op.numOutputs ≠ 0 := by rw [hopOut]; exact Nat.ne_of_gt hb_pos
                  simp only [parReplicateCircuit, dif_neg hb_ne]
                  have hdiv : inp.1 / op.numOutputs = inp.1 / b := by rw [hopOut]
                  have hfin_o : (⟨inp.1 % op.numOutputs, Nat.mod_lt _ (Nat.pos_of_ne_zero hb_ne)⟩ : Fin op.numOutputs) =
                      ⟨inp.1 % b, Nat.lt_of_lt_of_eq (Nat.mod_lt _ hb_pos) hopOut.symm⟩ :=
                    Fin.ext (by dsimp only; rw [hopOut])
                  rw [hdiv, hfin_o]
                have hzero2 : 2 ^ (L' + 1) - 2 ^ (j + 2) = 0 := by rw [show j + 2 = L' + 1 by omega, Nat.sub_self]
                simp only [GateOp.tag, GateOp.arg1, GateOp.arg2, hj1_log, and_self, ↓reduceIte]
                refine ⟨trivial, fun h => absurd h (by decide), fun h => absurd h (by decide),
                  fun h => absurd h (by decide), fun _ => ⟨fun h => absurd h (by omega), fun _ => ⟨hb_pos, ?_⟩⟩⟩
                dsimp only [j] at hinp
                rw [hzero2, zero_mul, zero_add, hout_eq, hinp]
            · have hj1_lt_L' : j + 1 < L' := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hj_lt_L') hjL'
              simp only [hj1_lt_L', true_and, ↓reduceIte] at ih_tag
              obtain ⟨_, hind⟩ := ih_t1 trivial
              obtain ⟨_, ha1, ha2⟩ := hind hj1_lt_L'
              have ht3' : (rest.gate g').tag = 3 := ih_tag
              have hp2_L' : 2 ^ (j + 2) ≤ 2 ^ L' := Nat.pow_le_pow_right (by decide : 0 < 2) hj1_lt_L'
              have h2L1_sub2 : (2 ^ (L' + 1) - 2 ^ (j + 2)) * max op.numGates 1 =
                  2 ^ L' * max op.numGates 1 + (2 ^ L' - 2 ^ (j + 2)) * max op.numGates 1 := by
                have hp2 : 2 ^ (L' + 1) = 2 ^ L' + 2 ^ L' := by ring
                rw [← Nat.add_mul]; congr 1; omega
              simp only [binaryTreeLevelCircuit, binaryTreeLevelCircuitAux, composeCircuit]
              rw [dif_neg hInLayer_raw]
              cases hrg : rest.gate g' with
              | const _ => rw [hrg] at ht3'; simp [GateOp.tag] at ht3'
              | input _ => rw [hrg] at ht3'; simp [GateOp.tag] at ht3'
              | not _ => rw [hrg] at ht3'; simp [GateOp.tag] at ht3'
              | or _ _ => rw [hrg] at ht3'; simp [GateOp.tag] at ht3'
              | and d₁ d₂ =>
                erw [hrg]; rw [hrg] at ha1 ha2
                simp only [GateOp.tag, GateOp.arg1, GateOp.arg2, hj1_log, and_self, ↓reduceIte] at ha1 ha2 ⊢
                refine ⟨trivial, fun h => absurd h (by decide), fun h => absurd h (by decide),
                  fun h => absurd h (by decide), fun _ => ⟨fun h => absurd h (by omega), fun _ => ⟨hb_pos, ?_⟩⟩⟩
                dsimp only [j] at ha1 ha2 h2L1_sub2
                refine ⟨(congrArg (2 ^ L' * max op.numGates 1 + ·) ha1).trans ?_,
                  (congrArg (2 ^ L' * max op.numGates 1 + ·) ha2).trans ?_⟩ <;>
                · rw [h2L1_sub2]; ring

lemma pow2_of_bound_isLogspaceComputableFn {k : ℕ}
    (E B : ℕ → (Fin k → ℕ) → ℕ)
    (hE : IsLogspaceComputableFn k E)
    (hB : IsLogspaceComputableFn k B)
    (hle : ∀ n p, 2 ^ E n p ≤ B n p) :
    IsLogspaceComputableFn k (fun n p => 2 ^ E n p) := by
  let cl := isLogspaceComputableFn_closure
  let bound : ℕ → (Fin k → ℕ) → ℕ := fun n p => E n p + 1
  have hbound : IsLogspaceComputableFn k bound :=
    cl.2.2.2.1 k E _ hE (cl.1 k 1)
  let step : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun _ x =>
    if x (Fin.last k).castSucc = 0 then 1 else 2 * x (Fin.last (k + 1))
  have hstep : IsLogspaceComputableFn (k + 2) step :=
    registerComputable_ifEq _ _ _ _
      (cl.2.1 (k + 2) (Fin.last k).castSucc) (cl.1 (k + 2) 0)
      (cl.1 (k + 2) 1)
      (cl.2.2.2.2.2.1 (k + 2) _ _ (cl.1 (k + 2) 2) (cl.2.1 (k + 2) (Fin.last (k + 1))))
  have hstep_val : ∀ (n : ℕ) (p : Fin k → ℕ) (i acc : ℕ),
      step n (Fin.snoc (Fin.snoc p i) acc) = if i = 0 then 1 else 2 * acc := by
    intro n p i acc
    dsimp only [step]
    rw [Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
  have hrec_val : ∀ (n : ℕ) (p : Fin k → ℕ) (t : ℕ),
      (t = 0 → Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => step n (Fin.snoc (Fin.snoc p i) acc)) t = 0) ∧
      (∀ u, t = u + 1 → Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => step n (Fin.snoc (Fin.snoc p i) acc)) t = 2 ^ u) := by
    intro n p t
    induction t with
    | zero => exact ⟨fun _ => rfl, fun u hu => by omega⟩
    | succ t' ih =>
      refine ⟨fun h => by omega, fun u hu => ?_⟩
      have htu : u = t' := by omega
      rw [htu]
      have hs : Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => step n (Fin.snoc (Fin.snoc p i) acc)) (t' + 1) =
          if t' = 0 then 1 else 2 * Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => step n (Fin.snoc (Fin.snoc p i) acc)) t' :=
        hstep_val n p t' _
      rw [hs]
      cases t' with
      | zero => simp
      | succ s =>
        rw [if_neg (Nat.succ_ne_zero s), ih.2 s rfl]
        ring
  have hacc_bnd : ∀ (K : ℕ), ∃ Kacc, ∀ (n : ℕ) (p : Fin k → ℕ), (∀ j, p j < (n + 2) ^ K) →
      ∀ i ≤ bound n p,
        Nat.rec (motive := fun _ => ℕ) 0 (fun m acc => step n (Fin.snoc (Fin.snoc p m) acc)) i < (n + 2) ^ Kacc := by
    intro K
    obtain ⟨KB, hKB⟩ := isLogspaceComputableFn_polyBound hB K
    refine ⟨KB, fun n p hp i hi => ?_⟩
    cases i with
    | zero =>
      rw [(hrec_val n p 0).1 rfl]
      exact pow_pos (by omega) _
    | succ u =>
      rw [(hrec_val n p (u + 1)).2 u rfl]
      have hu_le : u ≤ E n p := by dsimp only [bound] at hi; omega
      exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hu_le) (lt_of_le_of_lt (hle n p) (hKB n p hp))
  refine isLogspaceComputableFn_congr (fun n p => ((hrec_val n p (E n p + 1)).2 (E n p) rfl).symm)
    (cl.2.2.2.2.2.2.2.2.2.2 k bound step hbound hstep hacc_bnd)

lemma pow2Clamped_isLogspaceComputableFn {k : ℕ}
    (L : ℕ → (Fin k → ℕ) → ℕ) (m : ℕ → (Fin (k + 1) → ℕ) → ℕ)
    (hpowL : IsLogspaceComputableFn k (fun n p => 2 ^ L n p))
    (hL : IsLogspaceComputableFn k L)
    (hm : IsLogspaceComputableFn (k + 1) m) :
    IsLogspaceComputableFn (k + 1) (fun n a =>
      let p : Fin k → ℕ := fun i => a i.castSucc
      if m n a ≤ L n p then 2 ^ m n a else 0) := by
  have hL_w := isLogspaceComputableFn_weakenLast hL
  have hpowL_w := isLogspaceComputableFn_weakenLast hpowL
  let E : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
    if m n a ≤ L n (fun i => a i.castSucc) then m n a else 0
  have hE : IsLogspaceComputableFn (k + 1) E :=
    registerComputable_ifLe m _ _ _ hm hL_w hm (isLogspaceComputableFn_closure.1 _ 0)
  have hpowE : IsLogspaceComputableFn (k + 1) (fun n a => 2 ^ E n a) := by
    refine pow2_of_bound_isLogspaceComputableFn E (fun n a => 2 ^ L n (fun i => a i.castSucc)) hE hpowL_w ?_
    intro n a
    dsimp only [E]
    split_ifs with hle
    · exact Nat.pow_le_pow_right (by decide : 0 < 2) hle
    · rw [pow_zero]; exact Nat.one_le_pow _ _ (by decide)
  exact isLogspaceComputableFn_congr (fun n a => by
    dsimp only [E]
    split_ifs <;> rfl)
    (registerComputable_ifLe m _ _ _ hm hL_w hpowE (isLogspaceComputableFn_closure.1 _ 0))

lemma binaryTreeLevelCircuit_preserve_paramDirectGen {k : ℕ}
    (L b : ℕ → (Fin k → ℕ) → ℕ) (op : ℕ → (Fin k → ℕ) → BoolCircuit)
    (hopIn : ∀ n p, (op n p).numInputs = 2 * b n p)
    (hopOut : ∀ n p, (op n p).numOutputs = b n p)
    (hL : IsLogspaceComputableFn k L)
    (hpowL : IsLogspaceComputableFn k (fun n p => 2 ^ L n p))
    (hb : IsLogspaceComputableFn k b)
    (hop : HasParamDirectCircuitGen k op) :
    HasParamDirectCircuitGen k
      (fun n p => binaryTreeLevelCircuit (L n p) (b n p) (op n p) (hopIn n p) (hopOut n p)) := by
  let cl := isLogspaceComputableFn_closure
  let cs : ℕ → (Fin k → ℕ) → ℕ := fun n p => max (op n p).numGates 1
  have hcs : IsLogspaceComputableFn k cs :=
    isLogspaceComputableFn_max _ _ hop.numGates_comp (cl.1 k 1)
  let layerLim : ℕ → (Fin k → ℕ) → ℕ := fun n p => (2 ^ L n p - 1) * cs n p
  have hlayerLim : IsLogspaceComputableFn k layerLim :=
    cl.2.2.2.2.2.1 k _ cs (cl.2.2.2.2.1 k _ _ hpowL (cl.1 k 1)) hcs
  let totalNg : ℕ → (Fin k → ℕ) → ℕ := fun n p => layerLim n p + b n p
  have htotalNg : IsLogspaceComputableFn k totalNg :=
    cl.2.2.2.1 k layerLim b hlayerLim hb
  have hcdOp : IsLogspaceComputableFn k (fun n p => (op n p).circuitDepth) :=
    circuitDepth_isLogspaceComputableFn op hop
  have hng_eq : ∀ n p, (binaryTreeLevelCircuit (L n p) (b n p) (op n p) (hopIn n p) (hopOut n p)).numGates = totalNg n p :=
    fun n p => binaryTreeLevelCircuit_numGates (L n p) (b n p) (op n p) (hopIn n p) (hopOut n p)
  -- Weakened versions on Fin (k + 1) -> ℕ
  let gIdx : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun _ a => a (Fin.last k)
  have hgIdx : IsLogspaceComputableFn (k + 1) gIdx := cl.2.1 (k + 1) (Fin.last k)
  let L_w : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => L n (fun i => a i.castSucc)
  let powL_w : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => 2 ^ L n (fun i => a i.castSucc)
  let b_w : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => b n (fun i => a i.castSucc)
  let cs_w : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => cs n (fun i => a i.castSucc)
  let layerLim_w : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => layerLim n (fun i => a i.castSucc)
  let totalNg_w : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => totalNg n (fun i => a i.castSucc)
  let cdOp_w : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => (op n (fun i => a i.castSucc)).circuitDepth
  have hL_w := isLogspaceComputableFn_weakenLast hL
  have hpowL_w := isLogspaceComputableFn_weakenLast hpowL
  have hb_w := isLogspaceComputableFn_weakenLast hb
  have hcs_w := isLogspaceComputableFn_weakenLast hcs
  have hlayerLim_w := isLogspaceComputableFn_weakenLast hlayerLim
  have htotalNg_w := isLogspaceComputableFn_weakenLast htotalNg
  have hcdOp_w := isLogspaceComputableFn_weakenLast hcdOp
  -- Subexpressions inside layer (g < layerLim)
  let q : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => if cs_w n a = 0 then 0 else gIdx n a / cs_w n a
  have hq : IsLogspaceComputableFn (k + 1) q := cl.2.2.2.2.2.2.1 (k + 1) gIdx cs_w hgIdx hcs_w
  let j : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => Nat.log 2 ((powL_w n a - 1) - q n a)
  have hj : IsLogspaceComputableFn (k + 1) j :=
    cl.2.2.2.2.2.2.2.2.1 (k + 1) _
      (cl.2.2.2.2.1 (k + 1) _ q (cl.2.2.2.2.1 (k + 1) powL_w _ hpowL_w (cl.1 _ 1)) hq)
  let p2j1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
    if j n a + 1 ≤ L_w n a then 2 ^ (j n a + 1) else 0
  have hp2j1 : IsLogspaceComputableFn (k + 1) p2j1 :=
    pow2Clamped_isLogspaceComputableFn L (fun n a => j n a + 1) hpowL hL
      (cl.2.2.2.1 (k + 1) j _ hj (cl.1 _ 1))
  let p2j2 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
    if j n a + 2 ≤ L_w n a then 2 ^ (j n a + 2) else 0
  have hp2j2 : IsLogspaceComputableFn (k + 1) p2j2 :=
    pow2Clamped_isLogspaceComputableFn L (fun n a => j n a + 2) hpowL hL
      (cl.2.2.2.1 (k + 1) j _ hj (cl.1 _ 2))
  let base : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => (powL_w n a - p2j1 n a) * cs_w n a
  have hbase : IsLogspaceComputableFn (k + 1) base :=
    cl.2.2.2.2.2.1 (k + 1) _ cs_w (cl.2.2.2.2.1 (k + 1) powL_w p2j1 hpowL_w hp2j1) hcs_w
  let copy : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => q n a - (powL_w n a - p2j1 n a)
  have hcopy : IsLogspaceComputableFn (k + 1) copy :=
    cl.2.2.2.2.1 (k + 1) q _ hq (cl.2.2.2.2.1 (k + 1) powL_w p2j1 hpowL_w hp2j1)
  let loc : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => if cs_w n a = 0 then 0 else gIdx n a % cs_w n a
  have hloc : IsLogspaceComputableFn (k + 1) loc := cl.2.2.2.2.2.2.2.1 (k + 1) gIdx cs_w hgIdx hcs_w
  -- Substitutions of op fields at loc
  let gtTag : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
    let p : Fin k → ℕ := fun i => a i.castSucc
    if h : loc n a < (op n p).numGates then ((op n p).gate ⟨loc n a, h⟩).tag else 0
  have hgtTag : IsLogspaceComputableFn (k + 1) gtTag :=
    isLogspaceComputableFn_substLast_dite
      (fun n p => (op n p).numGates) (fun n p x h => ((op n p).gate ⟨x, h⟩).tag)
      hop.gateTag_comp loc hloc
  let gtArg1 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
    let p : Fin k → ℕ := fun i => a i.castSucc
    if h : loc n a < (op n p).numGates then ((op n p).gate ⟨loc n a, h⟩).arg1 else 0
  have hgtArg1 : IsLogspaceComputableFn (k + 1) gtArg1 :=
    isLogspaceComputableFn_substLast_dite
      (fun n p => (op n p).numGates) (fun n p x h => ((op n p).gate ⟨x, h⟩).arg1)
      hop.gateArg1_comp loc hloc
  let gtArg2 : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
    let p : Fin k → ℕ := fun i => a i.castSucc
    if h : loc n a < (op n p).numGates then ((op n p).gate ⟨loc n a, h⟩).arg2 else 0
  have hgtArg2 : IsLogspaceComputableFn (k + 1) gtArg2 :=
    isLogspaceComputableFn_substLast_dite
      (fun n p => (op n p).numGates) (fun n p x h => ((op n p).gate ⟨x, h⟩).arg2)
      hop.gateArg2_comp loc hloc
  let gtDepth : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
    let p : Fin k → ℕ := fun i => a i.castSucc
    if h : loc n a < (op n p).numGates then (op n p).depth ⟨loc n a, h⟩ else 0
  have hgtDepth : IsLogspaceComputableFn (k + 1) gtDepth :=
    isLogspaceComputableFn_substLast_dite
      (fun n p => (op n p).numGates) (fun n p x h => (op n p).depth ⟨x, h⟩)
      hop.depth_comp loc hloc
  -- Substitutions of op.outputGate
  let inp : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => copy n a * (2 * b_w n a) + gtArg1 n a
  have hinp : IsLogspaceComputableFn (k + 1) inp :=
    cl.2.2.2.1 (k + 1) _ gtArg1
      (cl.2.2.2.2.2.1 (k + 1) copy _ hcopy (cl.2.2.2.2.2.1 (k + 1) _ b_w (cl.1 _ 2) hb_w)) hgtArg1
  let remB : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => if b_w n a = 0 then 0 else inp n a % b_w n a
  have hremB : IsLogspaceComputableFn (k + 1) remB := cl.2.2.2.2.2.2.2.1 (k + 1) inp b_w hinp hb_w
  let outB : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
    let p : Fin k → ℕ := fun i => a i.castSucc
    if h : remB n a < (op n p).numOutputs then ((op n p).outputGate ⟨remB n a, h⟩).1 else 0
  have houtB : IsLogspaceComputableFn (k + 1) outB :=
    isLogspaceComputableFn_substLast_dite
      (fun n p => (op n p).numOutputs) (fun n p x h => ((op n p).outputGate ⟨x, h⟩).1)
      hop.outputGate_comp remB hremB
  let offBase : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => gIdx n a - layerLim_w n a
  have hoffBase : IsLogspaceComputableFn (k + 1) offBase := cl.2.2.2.2.1 (k + 1) gIdx layerLim_w hgIdx hlayerLim_w
  let outBase : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
    let p : Fin k → ℕ := fun i => a i.castSucc
    if h : offBase n a < (op n p).numOutputs then ((op n p).outputGate ⟨offBase n a, h⟩).1 else 0
  have houtBase : IsLogspaceComputableFn (k + 1) outBase :=
    isLogspaceComputableFn_substLast_dite
      (fun n p => (op n p).numOutputs) (fun n p x h => ((op n p).outputGate ⟨x, h⟩).1)
      hop.outputGate_comp offBase hoffBase
  let inpOut : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
    (powL_w n a - p2j2 n a) * cs_w n a + (if b_w n a = 0 then 0 else inp n a / b_w n a) * cs_w n a + outB n a
  have hinpOut : IsLogspaceComputableFn (k + 1) inpOut :=
    cl.2.2.2.1 (k + 1) _ outB
      (cl.2.2.2.1 (k + 1) _ _
        (cl.2.2.2.2.2.1 (k + 1) _ cs_w (cl.2.2.2.2.1 (k + 1) powL_w p2j2 hpowL_w hp2j2) hcs_w)
        (cl.2.2.2.2.2.1 (k + 1) _ cs_w (cl.2.2.2.2.2.2.1 (k + 1) inp b_w hinp hb_w) hcs_w))
      houtB
  let basePlusCopy : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => base n a + copy n a * cs_w n a
  have hbasePlusCopy : IsLogspaceComputableFn (k + 1) basePlusCopy :=
    cl.2.2.2.1 (k + 1) base _ hbase (cl.2.2.2.2.2.1 (k + 1) copy cs_w hcopy hcs_w)
  -- Safe facts about cs_w
  have hcs_ne : ∀ n a, cs_w n a ≠ 0 := fun n a => Nat.ne_of_gt (lt_of_lt_of_le Nat.one_pos (le_max_right _ _))
  -- Build HasParamDirectCircuitGen
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- numInputs
    refine isLogspaceComputableFn_congr (fun n p => ?_) (cl.2.2.2.2.2.1 k _ b hpowL hb)
    rw [binaryTreeLevelCircuit_numInputs]
  · -- numGates
    refine isLogspaceComputableFn_congr (fun n p => hng_eq n p) htotalNg
  · -- numOutputs
    refine isLogspaceComputableFn_congr (fun n p => ?_) hb
    rw [binaryTreeLevelCircuit_numOutputs]
  · -- gateTag
    let tagBody : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
      if gIdx n a < totalNg_w n a then
        if layerLim_w n a ≤ gIdx n a then
          if L_w n a = 0 then 1 else 3
        else
          if gtTag n a = 1 then (if j n a + 1 < L_w n a then 3 else 1) else gtTag n a
      else 0
    have htagBody : IsLogspaceComputableFn (k + 1) tagBody :=
      registerComputable_ifLt _ _ _ _ hgIdx htotalNg_w
        (registerComputable_ifLe _ _ _ _ hlayerLim_w hgIdx
          (registerComputable_ifEq _ _ _ _ hL_w (cl.1 _ 0) (cl.1 _ 1) (cl.1 _ 3))
          (registerComputable_ifEq _ _ _ _ hgtTag (cl.1 _ 1)
            (registerComputable_ifLt _ _ _ _
              (cl.2.2.2.1 (k + 1) j _ hj (cl.1 _ 1)) hL_w (cl.1 _ 3) (cl.1 _ 1))
            hgtTag))
        (cl.1 _ 0)
    refine isLogspaceComputableFn_congr (fun n a => ?_) htagBody
    dsimp only [tagBody, gIdx, totalNg_w, layerLim_w, cs_w, L_w, totalNg, layerLim, cs]
    by_cases hg : a (Fin.last k) < (binaryTreeLevelCircuit (L n fun i => a i.castSucc)
        (b n fun i => a i.castSucc) (op n fun i => a i.castSucc) (hopIn n _) (hopOut n _)).numGates
    · have hgT : a (Fin.last k) < (2 ^ L n (fun i => a i.castSucc) - 1) * max (op n fun i => a i.castSucc).numGates 1 +
          b n (fun i => a i.castSucc) := by
        dsimp only [totalNg, layerLim, cs] at hng_eq
        exact Nat.lt_of_lt_of_eq hg (hng_eq n (fun i => a i.castSucc))
      rw [dif_pos hg, if_pos hgT]
      have hspec := binaryTreeLevelCircuit_gate_depth_spec (L n fun i => a i.castSucc)
        (b n fun i => a i.castSucc) (op n fun i => a i.castSucc) (hopIn n _) (hopOut n _) ⟨a (Fin.last k), hg⟩
      by_cases hbase_le : (2 ^ L n (fun i => a i.castSucc) - 1) * max (op n fun i => a i.castSucc).numGates 1 ≤ a (Fin.last k)
      · rw [if_pos hbase_le]
        obtain ⟨h0, hne⟩ := hspec.1 hbase_le
        by_cases hL0 : L n (fun i => a i.castSucc) = 0
        · rw [if_pos hL0]; exact (h0 hL0).1
        · rw [if_neg hL0]; exact (hne hL0).2.1
      · rw [if_neg hbase_le]
        have hlay : a (Fin.last k) < (2 ^ L n (fun i => a i.castSucc) - 1) * max (op n fun i => a i.castSucc).numGates 1 :=
          Nat.lt_of_not_le hbase_le
        obtain ⟨_, hnoloc, hloc_spec⟩ := hspec.2 hlay
        have hq_eq : q n a = a (Fin.last k) / max (op n fun i => a i.castSucc).numGates 1 := by
          dsimp only [q, gIdx]; exact if_neg (hcs_ne n a)
        have hj_eq : j n a = Nat.log 2 ((2 ^ L n (fun i => a i.castSucc) - 1) -
            a (Fin.last k) / max (op n fun i => a i.castSucc).numGates 1) := by
          dsimp only [j, powL_w]; rw [hq_eq]
        have hloc_eq : loc n a = a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1 := by
          dsimp only [loc, gIdx]; exact if_neg (hcs_ne n a)
        by_cases hl : a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1 < (op n fun i => a i.castSucc).numGates
        · have hl' : loc n a < (op n fun i => a i.castSucc).numGates := by rwa [hloc_eq]
          have hgtTag_eq : gtTag n a =
              ((op n fun i => a i.castSucc).gate ⟨a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1, hl⟩).tag := by
            dsimp only [gtTag]; rw [dif_pos hl']
            exact congrArg GateOp.tag (congrArg (op n fun i => a i.castSucc).gate (Fin.ext hloc_eq))
          rw [(hloc_spec hl).1, hgtTag_eq, hj_eq]
          by_cases h1 : ((op n fun i => a i.castSucc).gate
              ⟨a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1, hl⟩).tag = 1
          · rw [if_pos h1]
            by_cases hj1 : Nat.log 2 ((2 ^ L n (fun i => a i.castSucc) - 1) -
                a (Fin.last k) / max (op n fun i => a i.castSucc).numGates 1) + 1 < L n (fun i => a i.castSucc)
            · rw [if_pos ⟨h1, hj1⟩, if_pos hj1]
            · rw [if_neg (fun ⟨_, h⟩ => hj1 h), if_neg hj1, h1]
          · rw [if_neg (fun ⟨h, _⟩ => h1 h), if_neg h1]
        · have hnl' : ¬ loc n a < (op n fun i => a i.castSucc).numGates := by rwa [hloc_eq]
          have hgtTag_eq : gtTag n a = 0 := by dsimp only [gtTag]; rw [dif_neg hnl']
          rw [hgtTag_eq, if_neg (by decide : ¬ (0 : ℕ) = 1)]
          exact (hnoloc hl).1
    · have hgT : ¬ a (Fin.last k) < (2 ^ L n (fun i => a i.castSucc) - 1) * max (op n fun i => a i.castSucc).numGates 1 +
          b n (fun i => a i.castSucc) := by
        dsimp only [totalNg, layerLim, cs] at hng_eq
        exact fun h => hg (Nat.lt_of_lt_of_eq h (hng_eq n (fun i => a i.castSucc)).symm)
      rw [dif_neg hg, if_neg hgT]
  · -- gateArg1
    let arg1Body : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
      if gIdx n a < totalNg_w n a then
        if layerLim_w n a ≤ gIdx n a then
          if L_w n a = 0 then gIdx n a
          else (powL_w n a - 2) * cs_w n a + outBase n a
        else
          if gtTag n a = 0 then gtArg1 n a
          else if gtTag n a = 1 then
            if j n a + 1 = L_w n a then inp n a else inpOut n a
          else basePlusCopy n a + gtArg1 n a
      else 0
    have harg1Body : IsLogspaceComputableFn (k + 1) arg1Body :=
      registerComputable_ifLt _ _ _ _ hgIdx htotalNg_w
        (registerComputable_ifLe _ _ _ _ hlayerLim_w hgIdx
          (registerComputable_ifEq _ _ _ _ hL_w (cl.1 _ 0) hgIdx
            (cl.2.2.2.1 (k + 1) _ outBase
              (cl.2.2.2.2.2.1 (k + 1) _ cs_w (cl.2.2.2.2.1 (k + 1) powL_w _ hpowL_w (cl.1 _ 2)) hcs_w)
              houtBase))
          (registerComputable_ifEq _ _ _ _ hgtTag (cl.1 _ 0) hgtArg1
            (registerComputable_ifEq _ _ _ _ hgtTag (cl.1 _ 1)
              (registerComputable_ifEq _ _ _ _
                (cl.2.2.2.1 (k + 1) j _ hj (cl.1 _ 1)) hL_w hinp hinpOut)
              (cl.2.2.2.1 (k + 1) basePlusCopy gtArg1 hbasePlusCopy hgtArg1))))
        (cl.1 _ 0)
    refine isLogspaceComputableFn_congr (fun n a => ?_) harg1Body
    dsimp only [arg1Body, gIdx, totalNg_w, layerLim_w, cs_w, L_w, powL_w, b_w, totalNg, layerLim, cs]
    by_cases hg : a (Fin.last k) < (binaryTreeLevelCircuit (L n fun i => a i.castSucc)
        (b n fun i => a i.castSucc) (op n fun i => a i.castSucc) (hopIn n _) (hopOut n _)).numGates
    · have hgT : a (Fin.last k) < (2 ^ L n (fun i => a i.castSucc) - 1) * max (op n fun i => a i.castSucc).numGates 1 +
          b n (fun i => a i.castSucc) := by
        dsimp only [totalNg, layerLim, cs] at hng_eq
        exact Nat.lt_of_lt_of_eq hg (hng_eq n (fun i => a i.castSucc))
      rw [dif_pos hg, if_pos hgT]
      have hspec := binaryTreeLevelCircuit_gate_depth_spec (L n fun i => a i.castSucc)
        (b n fun i => a i.castSucc) (op n fun i => a i.castSucc) (hopIn n _) (hopOut n _) ⟨a (Fin.last k), hg⟩
      by_cases hbase_le : (2 ^ L n (fun i => a i.castSucc) - 1) * max (op n fun i => a i.castSucc).numGates 1 ≤ a (Fin.last k)
      · rw [if_pos hbase_le]
        obtain ⟨h0, hne⟩ := hspec.1 hbase_le
        by_cases hL0 : L n (fun i => a i.castSucc) = 0
        · rw [if_pos hL0]; exact (h0 hL0).2.1
        · rw [if_neg hL0]
          obtain ⟨hloc_lt, _, ha1, _, _⟩ := hne hL0
          have hoff_eq : offBase n a = a (Fin.last k) - (2 ^ L n (fun i => a i.castSucc) - 1) *
              max (op n fun i => a i.castSucc).numGates 1 := rfl
          have hoff_lt : offBase n a < (op n fun i => a i.castSucc).numOutputs := by
            rw [hoff_eq, hopOut]; exact hloc_lt
          have hout_eq : outBase n a =
              ((op n fun i => a i.castSucc).outputGate ⟨a (Fin.last k) - (2 ^ L n (fun i => a i.castSucc) - 1) *
                max (op n fun i => a i.castSucc).numGates 1, by rw [hopOut]; exact hloc_lt⟩).1 := by
            dsimp only [outBase]; rw [dif_pos hoff_lt]
          rw [hout_eq]; exact ha1
      · rw [if_neg hbase_le]
        have hlay : a (Fin.last k) < (2 ^ L n (fun i => a i.castSucc) - 1) * max (op n fun i => a i.castSucc).numGates 1 :=
          Nat.lt_of_not_le hbase_le
        obtain ⟨_, hnoloc, hloc_spec⟩ := hspec.2 hlay
        have hq_eq : q n a = a (Fin.last k) / max (op n fun i => a i.castSucc).numGates 1 := by
          dsimp only [q, gIdx]; exact if_neg (hcs_ne n a)
        have hj_eq : j n a = Nat.log 2 ((2 ^ L n (fun i => a i.castSucc) - 1) -
            a (Fin.last k) / max (op n fun i => a i.castSucc).numGates 1) := by
          dsimp only [j, powL_w]; rw [hq_eq]
        have hloc_eq : loc n a = a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1 := by
          dsimp only [loc, gIdx]; exact if_neg (hcs_ne n a)
        have hq_lt : q n a < 2 ^ L n (fun i => a i.castSucc) - 1 := by
          rw [hq_eq]; exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlay)
        have hj_lt : j n a < L n (fun i => a i.castSucc) := by
          rw [hj_eq]; exact (bt_layer_log_bounds (hq_eq ▸ hq_lt)).1
        have hp2j1_eq : p2j1 n a = 2 ^ (j n a + 1) := by
          dsimp only [p2j1, L_w]; rw [if_pos (Nat.succ_le_of_lt hj_lt)]
        have hbase_eq : base n a = (2 ^ L n (fun i => a i.castSucc) - 2 ^ (j n a + 1)) *
            max (op n fun i => a i.castSucc).numGates 1 := by
          dsimp only [base, powL_w, cs_w, cs]; rw [hp2j1_eq]
        have hcopy_eq : copy n a = q n a - (2 ^ L n (fun i => a i.castSucc) - 2 ^ (j n a + 1)) := by
          dsimp only [copy, powL_w]; rw [hp2j1_eq]
        by_cases hl : a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1 < (op n fun i => a i.castSucc).numGates
        · have hl' : loc n a < (op n fun i => a i.castSucc).numGates := by rwa [hloc_eq]
          have hgtTag_eq : gtTag n a =
              ((op n fun i => a i.castSucc).gate ⟨a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1, hl⟩).tag := by
            dsimp only [gtTag]; rw [dif_pos hl']
            exact congrArg GateOp.tag (congrArg (op n fun i => a i.castSucc).gate (Fin.ext hloc_eq))
          have hgtArg1_eq : gtArg1 n a =
              ((op n fun i => a i.castSucc).gate ⟨a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1, hl⟩).arg1 := by
            dsimp only [gtArg1]; rw [dif_pos hl']
            exact congrArg GateOp.arg1 (congrArg (op n fun i => a i.castSucc).gate (Fin.ext hloc_eq))
          obtain ⟨_, ht0, ht2, ht3, ht1⟩ := hloc_spec hl
          by_cases htg0 : gtTag n a = 0
          · rw [if_pos htg0, hgtArg1_eq]; exact (ht0 (hgtTag_eq.symm.trans htg0)).1
          · rw [if_neg htg0]
            by_cases htg1 : gtTag n a = 1
            · rw [if_pos htg1]
              have hinp_eq : inp n a =
                  (a (Fin.last k) / max (op n fun i => a i.castSucc).numGates 1 -
                    (2 ^ L n (fun i => a i.castSucc) - 2 ^ (j n a + 1))) * (2 * b n fun i => a i.castSucc) +
                  ((op n fun i => a i.castSucc).gate ⟨a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1, hl⟩).arg1 := by
                dsimp only [inp, b_w]; rw [hcopy_eq, hq_eq, hgtArg1_eq]
              obtain ⟨h1eq, h1lt⟩ := ht1 (hgtTag_eq.symm.trans htg1)
              by_cases hj1 : j n a + 1 = L n (fun i => a i.castSucc)
              · rw [if_pos hj1, hinp_eq, hj_eq]
                exact (h1eq (hj_eq ▸ hj1)).1
              · rw [if_neg hj1]
                have hj1_lt : j n a + 1 < L n (fun i => a i.castSucc) := lt_of_le_of_ne hj_lt hj1
                have hj1_lt' : Nat.log 2 ((2 ^ L n (fun i => a i.castSucc) - 1) -
                    a (Fin.last k) / max (op n fun i => a i.castSucc).numGates 1) + 1 < L n (fun i => a i.castSucc) :=
                  hj_eq ▸ hj1_lt
                obtain ⟨hb_pos, hout1, _⟩ := h1lt hj1_lt'
                have hb_ne : b n (fun i => a i.castSucc) ≠ 0 := Nat.ne_of_gt hb_pos
                have hp2j2_eq : p2j2 n a = 2 ^ (j n a + 2) := by
                  dsimp only [p2j2, L_w]; rw [if_pos (by omega : j n a + 2 ≤ L n (fun i => a i.castSucc))]
                have hrem_lt : remB n a < (op n fun i => a i.castSucc).numOutputs := by
                  dsimp only [remB, b_w]; rw [if_neg hb_ne, hopOut]; exact Nat.mod_lt _ hb_pos
                have houtB_eq : outB n a = ((op n fun i => a i.castSucc).outputGate ⟨inp n a % b n (fun i => a i.castSucc), by
                    rw [hopOut]; exact Nat.mod_lt _ hb_pos⟩).1 := by
                  dsimp only [outB]; rw [dif_pos hrem_lt]
                  exact congrArg Fin.val (congrArg (op n fun i => a i.castSucc).outputGate
                    (Fin.ext (by dsimp only [remB, b_w]; rw [if_neg hb_ne])))
                dsimp only [inpOut, powL_w, cs_w, b_w, cs]
                rw [hp2j2_eq, if_neg hb_ne, houtB_eq, hinp_eq, hj_eq]
                exact hout1
            · rw [if_neg htg1]
              have htg_ge2 : ((op n fun i => a i.castSucc).gate
                    ⟨a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1, hl⟩).tag = 2 ∨
                  3 ≤ ((op n fun i => a i.castSucc).gate
                    ⟨a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1, hl⟩).tag := by
                have hno0 : ((op n fun i => a i.castSucc).gate
                    ⟨a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1, hl⟩).tag ≠ 0 := hgtTag_eq ▸ htg0
                have hno1 : ((op n fun i => a i.castSucc).gate
                    ⟨a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1, hl⟩).tag ≠ 1 := hgtTag_eq ▸ htg1
                cases hgc : (op n fun i => a i.castSucc).gate
                    ⟨a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1, hl⟩
                · exact absurd (by simp [hgc, GateOp.tag]) hno0
                · exact absurd (by simp [hgc, GateOp.tag]) hno1
                · exact Or.inl (by simp [GateOp.tag])
                · exact Or.inr (by simp [GateOp.tag])
                · exact Or.inr (by simp [GateOp.tag])
              dsimp only [basePlusCopy, cs_w, cs]; rw [hbase_eq, hcopy_eq, hq_eq, hgtArg1_eq, hj_eq]
              rcases htg_ge2 with h2 | h3
              · exact (ht2 h2).1
              · exact (ht3 h3).1
        · have hnl' : ¬ loc n a < (op n fun i => a i.castSucc).numGates := by rwa [hloc_eq]
          have hgtTag_eq : gtTag n a = 0 := by dsimp only [gtTag]; rw [dif_neg hnl']
          have hgtArg1_eq : gtArg1 n a = 0 := by dsimp only [gtArg1]; rw [dif_neg hnl']
          rw [if_pos hgtTag_eq, hgtArg1_eq]
          exact (hnoloc hl).2.1
    · have hgT : ¬ a (Fin.last k) < (2 ^ L n (fun i => a i.castSucc) - 1) * max (op n fun i => a i.castSucc).numGates 1 +
          b n (fun i => a i.castSucc) := by
        dsimp only [totalNg, layerLim, cs] at hng_eq
        exact fun h => hg (Nat.lt_of_lt_of_eq h (hng_eq n (fun i => a i.castSucc)).symm)
      rw [dif_neg hg, if_neg hgT]
  · -- gateArg2
    let arg2Body : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
      if gIdx n a < totalNg_w n a then
        if layerLim_w n a ≤ gIdx n a then
          if L_w n a = 0 then 0
          else (powL_w n a - 2) * cs_w n a + outBase n a
        else
          if gtTag n a = 1 then
            if j n a + 1 = L_w n a then 0 else inpOut n a
          else if 3 ≤ gtTag n a then basePlusCopy n a + gtArg2 n a
          else 0
      else 0
    have harg2Body : IsLogspaceComputableFn (k + 1) arg2Body :=
      registerComputable_ifLt _ _ _ _ hgIdx htotalNg_w
        (registerComputable_ifLe _ _ _ _ hlayerLim_w hgIdx
          (registerComputable_ifEq _ _ _ _ hL_w (cl.1 _ 0) (cl.1 _ 0)
            (cl.2.2.2.1 (k + 1) _ outBase
              (cl.2.2.2.2.2.1 (k + 1) _ cs_w (cl.2.2.2.2.1 (k + 1) powL_w _ hpowL_w (cl.1 _ 2)) hcs_w)
              houtBase))
          (registerComputable_ifEq _ _ _ _ hgtTag (cl.1 _ 1)
            (registerComputable_ifEq _ _ _ _
              (cl.2.2.2.1 (k + 1) j _ hj (cl.1 _ 1)) hL_w (cl.1 _ 0) hinpOut)
            (registerComputable_ifLe _ _ _ _ (cl.1 _ 3) hgtTag
              (cl.2.2.2.1 (k + 1) basePlusCopy gtArg2 hbasePlusCopy hgtArg2)
              (cl.1 _ 0))))
        (cl.1 _ 0)
    refine isLogspaceComputableFn_congr (fun n a => ?_) harg2Body
    dsimp only [arg2Body, gIdx, totalNg_w, layerLim_w, cs_w, L_w, powL_w, b_w, totalNg, layerLim, cs]
    by_cases hg : a (Fin.last k) < (binaryTreeLevelCircuit (L n fun i => a i.castSucc)
        (b n fun i => a i.castSucc) (op n fun i => a i.castSucc) (hopIn n _) (hopOut n _)).numGates
    · have hgT : a (Fin.last k) < (2 ^ L n (fun i => a i.castSucc) - 1) * max (op n fun i => a i.castSucc).numGates 1 +
          b n (fun i => a i.castSucc) := by
        dsimp only [totalNg, layerLim, cs] at hng_eq
        exact Nat.lt_of_lt_of_eq hg (hng_eq n (fun i => a i.castSucc))
      rw [dif_pos hg, if_pos hgT]
      have hspec := binaryTreeLevelCircuit_gate_depth_spec (L n fun i => a i.castSucc)
        (b n fun i => a i.castSucc) (op n fun i => a i.castSucc) (hopIn n _) (hopOut n _) ⟨a (Fin.last k), hg⟩
      by_cases hbase_le : (2 ^ L n (fun i => a i.castSucc) - 1) * max (op n fun i => a i.castSucc).numGates 1 ≤ a (Fin.last k)
      · rw [if_pos hbase_le]
        obtain ⟨h0, hne⟩ := hspec.1 hbase_le
        by_cases hL0 : L n (fun i => a i.castSucc) = 0
        · rw [if_pos hL0]; exact (h0 hL0).2.2.1
        · rw [if_neg hL0]
          obtain ⟨hloc_lt, _, _, ha2, _⟩ := hne hL0
          have hoff_eq : offBase n a = a (Fin.last k) - (2 ^ L n (fun i => a i.castSucc) - 1) *
              max (op n fun i => a i.castSucc).numGates 1 := rfl
          have hoff_lt : offBase n a < (op n fun i => a i.castSucc).numOutputs := by
            rw [hoff_eq, hopOut]; exact hloc_lt
          have hout_eq : outBase n a =
              ((op n fun i => a i.castSucc).outputGate ⟨a (Fin.last k) - (2 ^ L n (fun i => a i.castSucc) - 1) *
                max (op n fun i => a i.castSucc).numGates 1, by rw [hopOut]; exact hloc_lt⟩).1 := by
            dsimp only [outBase]; rw [dif_pos hoff_lt]
          rw [hout_eq]; exact ha2
      · rw [if_neg hbase_le]
        have hlay : a (Fin.last k) < (2 ^ L n (fun i => a i.castSucc) - 1) * max (op n fun i => a i.castSucc).numGates 1 :=
          Nat.lt_of_not_le hbase_le
        obtain ⟨_, hnoloc, hloc_spec⟩ := hspec.2 hlay
        have hq_eq : q n a = a (Fin.last k) / max (op n fun i => a i.castSucc).numGates 1 := by
          dsimp only [q, gIdx]; exact if_neg (hcs_ne n a)
        have hj_eq : j n a = Nat.log 2 ((2 ^ L n (fun i => a i.castSucc) - 1) -
            a (Fin.last k) / max (op n fun i => a i.castSucc).numGates 1) := by
          dsimp only [j, powL_w]; rw [hq_eq]
        have hloc_eq : loc n a = a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1 := by
          dsimp only [loc, gIdx]; exact if_neg (hcs_ne n a)
        have hq_lt : q n a < 2 ^ L n (fun i => a i.castSucc) - 1 := by
          rw [hq_eq]; exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlay)
        have hj_lt : j n a < L n (fun i => a i.castSucc) := by
          rw [hj_eq]; exact (bt_layer_log_bounds (hq_eq ▸ hq_lt)).1
        have hp2j1_eq : p2j1 n a = 2 ^ (j n a + 1) := by
          dsimp only [p2j1, L_w]; rw [if_pos (Nat.succ_le_of_lt hj_lt)]
        have hbase_eq : base n a = (2 ^ L n (fun i => a i.castSucc) - 2 ^ (j n a + 1)) *
            max (op n fun i => a i.castSucc).numGates 1 := by
          dsimp only [base, powL_w, cs_w, cs]; rw [hp2j1_eq]
        have hcopy_eq : copy n a = q n a - (2 ^ L n (fun i => a i.castSucc) - 2 ^ (j n a + 1)) := by
          dsimp only [copy, powL_w]; rw [hp2j1_eq]
        by_cases hl : a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1 < (op n fun i => a i.castSucc).numGates
        · have hl' : loc n a < (op n fun i => a i.castSucc).numGates := by rwa [hloc_eq]
          have hgtTag_eq : gtTag n a =
              ((op n fun i => a i.castSucc).gate ⟨a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1, hl⟩).tag := by
            dsimp only [gtTag]; rw [dif_pos hl']
            exact congrArg GateOp.tag (congrArg (op n fun i => a i.castSucc).gate (Fin.ext hloc_eq))
          have hgtArg1_eq : gtArg1 n a =
              ((op n fun i => a i.castSucc).gate ⟨a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1, hl⟩).arg1 := by
            dsimp only [gtArg1]; rw [dif_pos hl']
            exact congrArg GateOp.arg1 (congrArg (op n fun i => a i.castSucc).gate (Fin.ext hloc_eq))
          have hgtArg2_eq : gtArg2 n a =
              ((op n fun i => a i.castSucc).gate ⟨a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1, hl⟩).arg2 := by
            dsimp only [gtArg2]; rw [dif_pos hl']
            exact congrArg GateOp.arg2 (congrArg (op n fun i => a i.castSucc).gate (Fin.ext hloc_eq))
          obtain ⟨_, ht0, ht2, ht3, ht1⟩ := hloc_spec hl
          by_cases htg1 : gtTag n a = 1
          · rw [if_pos htg1]
            have hinp_eq : inp n a =
                (a (Fin.last k) / max (op n fun i => a i.castSucc).numGates 1 -
                  (2 ^ L n (fun i => a i.castSucc) - 2 ^ (j n a + 1))) * (2 * b n fun i => a i.castSucc) +
                ((op n fun i => a i.castSucc).gate ⟨a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1, hl⟩).arg1 := by
              dsimp only [inp, b_w]; rw [hcopy_eq, hq_eq, hgtArg1_eq]
            obtain ⟨h1eq, h1lt⟩ := ht1 (hgtTag_eq.symm.trans htg1)
            by_cases hj1 : j n a + 1 = L n (fun i => a i.castSucc)
            · rw [if_pos hj1]; exact (h1eq (hj_eq ▸ hj1)).2
            · rw [if_neg hj1]
              have hj1_lt : j n a + 1 < L n (fun i => a i.castSucc) := lt_of_le_of_ne hj_lt hj1
              have hj1_lt' : Nat.log 2 ((2 ^ L n (fun i => a i.castSucc) - 1) -
                  a (Fin.last k) / max (op n fun i => a i.castSucc).numGates 1) + 1 < L n (fun i => a i.castSucc) :=
                hj_eq ▸ hj1_lt
              obtain ⟨hb_pos, _, hout2⟩ := h1lt hj1_lt'
              have hb_ne : b n (fun i => a i.castSucc) ≠ 0 := Nat.ne_of_gt hb_pos
              have hp2j2_eq : p2j2 n a = 2 ^ (j n a + 2) := by
                dsimp only [p2j2, L_w]; rw [if_pos (by omega : j n a + 2 ≤ L n (fun i => a i.castSucc))]
              have hrem_lt : remB n a < (op n fun i => a i.castSucc).numOutputs := by
                dsimp only [remB, b_w]; rw [if_neg hb_ne, hopOut]; exact Nat.mod_lt _ hb_pos
              have houtB_eq : outB n a = ((op n fun i => a i.castSucc).outputGate ⟨inp n a % b n (fun i => a i.castSucc), by
                  rw [hopOut]; exact Nat.mod_lt _ hb_pos⟩).1 := by
                dsimp only [outB]; rw [dif_pos hrem_lt]
                exact congrArg Fin.val (congrArg (op n fun i => a i.castSucc).outputGate
                  (Fin.ext (by dsimp only [remB, b_w]; rw [if_neg hb_ne])))
              dsimp only [inpOut, powL_w, cs_w, b_w, cs]
              rw [hp2j2_eq, if_neg hb_ne, houtB_eq, hinp_eq, hj_eq]
              exact hout2
          · rw [if_neg htg1]
            by_cases htg3 : 3 ≤ gtTag n a
            · rw [if_pos htg3]
              dsimp only [basePlusCopy, cs_w, cs]; rw [hbase_eq, hcopy_eq, hq_eq, hgtArg2_eq, hj_eq]
              exact (ht3 (hgtTag_eq ▸ htg3)).2
            · rw [if_neg htg3]
              have h02 : ((op n fun i => a i.castSucc).gate
                    ⟨a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1, hl⟩).tag = 0 ∨
                  ((op n fun i => a i.castSucc).gate
                    ⟨a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1, hl⟩).tag = 2 := by
                have hno1 : ((op n fun i => a i.castSucc).gate
                    ⟨a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1, hl⟩).tag ≠ 1 := hgtTag_eq ▸ htg1
                have hno3 : ¬ 3 ≤ ((op n fun i => a i.castSucc).gate
                    ⟨a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1, hl⟩).tag := hgtTag_eq ▸ htg3
                cases hgc : (op n fun i => a i.castSucc).gate
                    ⟨a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1, hl⟩
                · exact Or.inl (by simp [GateOp.tag])
                · exact absurd (by simp [hgc, GateOp.tag]) hno1
                · exact Or.inr (by simp [GateOp.tag])
                · exact absurd (by simp [hgc, GateOp.tag]) hno3
                · exact absurd (by simp [hgc, GateOp.tag]) hno3
              rcases h02 with h0 | h2
              · exact (ht0 h0).2
              · exact (ht2 h2).2
        · have hnl' : ¬ loc n a < (op n fun i => a i.castSucc).numGates := by rwa [hloc_eq]
          have hgtTag_eq : gtTag n a = 0 := by dsimp only [gtTag]; rw [dif_neg hnl']
          rw [hgtTag_eq, if_neg (by decide : ¬ (0 : ℕ) = 1), if_neg (by decide : ¬ (3 : ℕ) ≤ 0)]
          exact (hnoloc hl).2.2
    · have hgT : ¬ a (Fin.last k) < (2 ^ L n (fun i => a i.castSucc) - 1) * max (op n fun i => a i.castSucc).numGates 1 +
          b n (fun i => a i.castSucc) := by
        dsimp only [totalNg, layerLim, cs] at hng_eq
        exact fun h => hg (Nat.lt_of_lt_of_eq h (hng_eq n (fun i => a i.castSucc)).symm)
      rw [dif_neg hg, if_neg hgT]
  · -- depth
    let depthBody : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
      if gIdx n a < totalNg_w n a then
        if layerLim_w n a ≤ gIdx n a then
          if L_w n a = 0 then 0 else L_w n a * (cdOp_w n a + 1)
        else
          (L_w n a - 1 - j n a) * (cdOp_w n a + 1) + gtDepth n a
      else 0
    have hdepthBody : IsLogspaceComputableFn (k + 1) depthBody :=
      registerComputable_ifLt _ _ _ _ hgIdx htotalNg_w
        (registerComputable_ifLe _ _ _ _ hlayerLim_w hgIdx
          (registerComputable_ifEq _ _ _ _ hL_w (cl.1 _ 0) (cl.1 _ 0)
            (cl.2.2.2.2.2.1 (k + 1) L_w _ hL_w (cl.2.2.2.1 (k + 1) cdOp_w _ hcdOp_w (cl.1 _ 1))))
          (cl.2.2.2.1 (k + 1) _ gtDepth
            (cl.2.2.2.2.2.1 (k + 1)
              (fun n a => L_w n a - 1 - j n a)
              (fun n a => cdOp_w n a + 1)
              (cl.2.2.2.2.1 (k + 1) _ j (cl.2.2.2.2.1 (k + 1) L_w _ hL_w (cl.1 _ 1)) hj)
              (cl.2.2.2.1 (k + 1) cdOp_w _ hcdOp_w (cl.1 _ 1)))
            hgtDepth))
        (cl.1 _ 0)
    refine isLogspaceComputableFn_congr (fun n a => ?_) hdepthBody
    dsimp only [depthBody, gIdx, totalNg_w, layerLim_w, cs_w, L_w, cdOp_w, totalNg, layerLim, cs]
    by_cases hg : a (Fin.last k) < (binaryTreeLevelCircuit (L n fun i => a i.castSucc)
        (b n fun i => a i.castSucc) (op n fun i => a i.castSucc) (hopIn n _) (hopOut n _)).numGates
    · have hgT : a (Fin.last k) < (2 ^ L n (fun i => a i.castSucc) - 1) * max (op n fun i => a i.castSucc).numGates 1 +
          b n (fun i => a i.castSucc) := by
        dsimp only [totalNg, layerLim, cs] at hng_eq
        exact Nat.lt_of_lt_of_eq hg (hng_eq n (fun i => a i.castSucc))
      rw [dif_pos hg, if_pos hgT]
      have hspec := binaryTreeLevelCircuit_gate_depth_spec (L n fun i => a i.castSucc)
        (b n fun i => a i.castSucc) (op n fun i => a i.castSucc) (hopIn n _) (hopOut n _) ⟨a (Fin.last k), hg⟩
      by_cases hbase_le : (2 ^ L n (fun i => a i.castSucc) - 1) * max (op n fun i => a i.castSucc).numGates 1 ≤ a (Fin.last k)
      · rw [if_pos hbase_le]
        obtain ⟨h0, hne⟩ := hspec.1 hbase_le
        by_cases hL0 : L n (fun i => a i.castSucc) = 0
        · rw [if_pos hL0]; exact (h0 hL0).2.2.2
        · rw [if_neg hL0]; exact (hne hL0).2.2.2.2
      · rw [if_neg hbase_le]
        have hlay : a (Fin.last k) < (2 ^ L n (fun i => a i.castSucc) - 1) * max (op n fun i => a i.castSucc).numGates 1 :=
          Nat.lt_of_not_le hbase_le
        obtain ⟨hdp, _, _⟩ := hspec.2 hlay
        have hq_eq : q n a = a (Fin.last k) / max (op n fun i => a i.castSucc).numGates 1 := by
          dsimp only [q, gIdx]; exact if_neg (hcs_ne n a)
        have hj_eq : j n a = Nat.log 2 ((2 ^ L n (fun i => a i.castSucc) - 1) -
            a (Fin.last k) / max (op n fun i => a i.castSucc).numGates 1) := by
          dsimp only [j, powL_w]; rw [hq_eq]
        have hloc_eq : loc n a = a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1 := by
          dsimp only [loc, gIdx]; exact if_neg (hcs_ne n a)
        have hgtD : gtDepth n a =
            if hl : a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1 < (op n fun i => a i.castSucc).numGates then
              (op n fun i => a i.castSucc).depth ⟨a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1, hl⟩
            else 0 := by
          dsimp only [gtDepth]
          by_cases hl : a (Fin.last k) % max (op n fun i => a i.castSucc).numGates 1 < (op n fun i => a i.castSucc).numGates
          · have hl' : loc n a < (op n fun i => a i.castSucc).numGates := by rwa [hloc_eq]
            rw [dif_pos hl, dif_pos hl']
            exact congrArg ((op n fun i => a i.castSucc).depth) (Fin.ext hloc_eq)
          · have hnl' : ¬ loc n a < (op n fun i => a i.castSucc).numGates := by rwa [hloc_eq]
            rw [dif_neg hl, dif_neg hnl']
        rw [hdp, hgtD, hj_eq]
    · have hgT : ¬ a (Fin.last k) < (2 ^ L n (fun i => a i.castSucc) - 1) * max (op n fun i => a i.castSucc).numGates 1 +
          b n (fun i => a i.castSucc) := by
        dsimp only [totalNg, layerLim, cs] at hng_eq
        exact fun h => hg (Nat.lt_of_lt_of_eq h (hng_eq n (fun i => a i.castSucc)).symm)
      rw [dif_neg hg, if_neg hgT]
  · -- outputGate
    let outBody : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a =>
      if gIdx n a < b_w n a then layerLim_w n a + gIdx n a else 0
    have houtBody : IsLogspaceComputableFn (k + 1) outBody :=
      registerComputable_ifLt _ _ _ _ hgIdx hb_w
        (cl.2.2.2.1 (k + 1) layerLim_w gIdx hlayerLim_w hgIdx)
        (cl.1 _ 0)
    refine isLogspaceComputableFn_congr (fun n a => ?_) houtBody
    dsimp only [outBody, gIdx, b_w, layerLim_w, layerLim, cs]
    by_cases ho : a (Fin.last k) < (binaryTreeLevelCircuit (L n fun i => a i.castSucc)
        (b n fun i => a i.castSucc) (op n fun i => a i.castSucc) (hopIn n _) (hopOut n _)).numOutputs
    · have ho' : a (Fin.last k) < b n (fun i => a i.castSucc) := by
        simpa [binaryTreeLevelCircuit_numOutputs] using ho
      rw [dif_pos ho, if_pos ho']
      exact binaryTreeLevelCircuit_outputGate (L n _) (b n _) (op n _) (hopIn n _) (hopOut n _) ⟨a (Fin.last k), ho'⟩
    · have ho' : ¬ a (Fin.last k) < b n (fun i => a i.castSucc) := by
        simpa [binaryTreeLevelCircuit_numOutputs] using ho
      rw [dif_neg ho, if_neg ho']

lemma hasParamDirectCircuitGen_ite {k : ℕ}
    (cond : ℕ → (Fin k → ℕ) → ℕ)
    (C0 C1 : ℕ → (Fin k → ℕ) → BoolCircuit)
    (hcond : IsLogspaceComputableFn k cond)
    (h0 : HasParamDirectCircuitGen k C0)
    (h1 : HasParamDirectCircuitGen k C1) :
    HasParamDirectCircuitGen k (fun n p => if cond n p = 0 then C0 n p else C1 n p) := by
  let cond_w : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => cond n (fun i => a i.castSucc)
  have hcond_w := isLogspaceComputableFn_weakenLast hcond
  let z_k : ℕ → (Fin k → ℕ) → ℕ := fun _ _ => 0
  let z_w : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun _ _ => 0
  have hz_k : IsLogspaceComputableFn k z_k := isLogspaceComputableFn_closure.1 k 0
  have hz_w : IsLogspaceComputableFn (k + 1) z_w := isLogspaceComputableFn_closure.1 (k + 1) 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine isLogspaceComputableFn_congr (fun n p => ?_)
      (registerComputable_ifEq cond z_k _ _ hcond hz_k h0.numInputs_comp h1.numInputs_comp)
    by_cases h : cond n p = 0 <;> simp [z_k, h]
  · refine isLogspaceComputableFn_congr (fun n p => ?_)
      (registerComputable_ifEq cond z_k _ _ hcond hz_k h0.numGates_comp h1.numGates_comp)
    by_cases h : cond n p = 0 <;> simp [z_k, h]
  · refine isLogspaceComputableFn_congr (fun n p => ?_)
      (registerComputable_ifEq cond z_k _ _ hcond hz_k h0.numOutputs_comp h1.numOutputs_comp)
    by_cases h : cond n p = 0 <;> simp [z_k, h]
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifEq cond_w z_w _ _ hcond_w hz_w h0.gateTag_comp h1.gateTag_comp)
    dsimp only [cond_w, z_w]
    by_cases h : cond n (fun i => a i.castSucc) = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifEq cond_w z_w _ _ hcond_w hz_w h0.gateArg1_comp h1.gateArg1_comp)
    dsimp only [cond_w, z_w]
    by_cases h : cond n (fun i => a i.castSucc) = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifEq cond_w z_w _ _ hcond_w hz_w h0.gateArg2_comp h1.gateArg2_comp)
    dsimp only [cond_w, z_w]
    by_cases h : cond n (fun i => a i.castSucc) = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifEq cond_w z_w _ _ hcond_w hz_w h0.depth_comp h1.depth_comp)
    dsimp only [cond_w, z_w]
    by_cases h : cond n (fun i => a i.castSucc) = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifEq cond_w z_w _ _ hcond_w hz_w h0.outputGate_comp h1.outputGate_comp)
    dsimp only [cond_w, z_w]
    by_cases h : cond n (fun i => a i.castSucc) = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]

lemma binaryTreeCombineCircuit_preserve_paramDirectGen :
    ∀ k (count width : ℕ → (Fin k → ℕ) → ℕ) (op : ℕ → (Fin k → ℕ) → BoolCircuit)
      (hopIn : ∀ n p, (op n p).numInputs = 2 * width n p)
      (hopOut : ∀ n p, (op n p).numOutputs = width n p)
      (idElem : ∀ n p, Fin (width n p) → Bool),
      IsLogspaceComputableFn k count → IsLogspaceComputableFn k width →
      HasParamDirectCircuitGen k op →
      IsLogspaceComputableFn (k + 1) (fun n a =>
        let p : Fin k → ℕ := fun i => a i.castSucc
        let idx := a (Fin.last k)
        if h : idx < width n p then if idElem n p ⟨idx, h⟩ then 1 else 0 else 0) →
      HasParamDirectCircuitGen k (fun n p =>
        binaryTreeCombineCircuit (count n p) (width n p) (op n p) (hopIn n p) (hopOut n p) (idElem n p)) := by
  intro k count width op hopIn hopOut idElem hcnt hwidth hop hid
  let cl := isLogspaceComputableFn_closure
  let L : ℕ → (Fin k → ℕ) → ℕ := fun n p =>
    if count n p ≤ 1 then 0 else Nat.log 2 (count n p - 1) + 1
  have hL : IsLogspaceComputableFn k L :=
    registerComputable_ifLe count _ _ _ hcnt (cl.1 k 1) (cl.1 k 0)
      (cl.2.2.2.1 k _ _
        (cl.2.2.2.2.2.2.2.2.1 k _ (cl.2.2.2.2.1 k count _ hcnt (cl.1 k 1)))
        (cl.1 k 1))
  let B : ℕ → (Fin k → ℕ) → ℕ := fun n p => 2 * count n p + 1
  have hB : IsLogspaceComputableFn k B :=
    cl.2.2.2.1 k _ _ (cl.2.2.2.2.2.1 k _ count (cl.1 k 2) hcnt) (cl.1 k 1)
  have hpowL : IsLogspaceComputableFn k (fun n p => 2 ^ L n p) := by
    refine pow2_of_bound_isLogspaceComputableFn L B hL hB ?_
    intro n p
    dsimp only [L, B]
    split_ifs with hle
    · rw [pow_zero]; omega
    · have hgt : 0 < count n p - 1 := by omega
      have hlt : count n p - 1 < 2 ^ Nat.log 2 (count n p - 1) * 2 := by
        rw [← pow_succ]; exact Nat.lt_pow_succ_log_self (by decide) _
      have hle2 : 2 ^ Nat.log 2 (count n p - 1) ≤ count n p - 1 := Nat.pow_log_le_self 2 (by omega)
      rw [pow_succ]; omega
  let zeroCirc : ℕ → (Fin k → ℕ) → BoolCircuit := fun n p =>
    constCircuit 0 (width n p) (idElem n p)
  have hzeroCirc : HasParamDirectCircuitGen k zeroCirc :=
    constCircuit_hasParamDirectGen _ width idElem (cl.1 k 0) hwidth hid
  let padCirc : ℕ → (Fin k → ℕ) → BoolCircuit := fun n p =>
    constCircuit (count n p * width n p) (width n p) (idElem n p)
  have hpadCirc : HasParamDirectCircuitGen k padCirc :=
    constCircuit_hasParamDirectGen _ width idElem (cl.2.2.2.2.2.1 k count width hcnt hwidth) hwidth hid
  let treeCirc : ℕ → (Fin k → ℕ) → BoolCircuit := fun n p =>
    binaryTreeLevelCircuit (L n p) (width n p) (op n p) (hopIn n p) (hopOut n p)
  have htreeCirc : HasParamDirectCircuitGen k treeCirc :=
    binaryTreeLevelCircuit_preserve_paramDirectGen L width op hopIn hopOut hL hpowL hwidth hop
  let wireNZ : ∀ n p, Fin (treeCirc n p).numInputs → Fin (padCirc n p).numInputs ⊕ Fin (padCirc n p).numOutputs :=
    fun n p i =>
      if hi : i.1 < count n p * width n p then Sum.inl ⟨i.1, hi⟩
      else Sum.inr ⟨i.1 % width n p, by
        have hlt : i.1 < 2 ^ L n p * width n p := by
          simpa [treeCirc, binaryTreeLevelCircuit_numInputs] using i.2
        have hw_pos : 0 < width n p := by
          by_contra hw0; have hwz : width n p = 0 := by omega
          rw [hwz, mul_zero] at hlt; omega
        exact Nat.mod_lt _ hw_pos⟩
  have hcnt_w := isLogspaceComputableFn_weakenLast hcnt
  have hwidth_w := isLogspaceComputableFn_weakenLast hwidth
  have htreeIn_w := isLogspaceComputableFn_weakenLast htreeCirc.numInputs_comp
  have hidx_w : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := cl.2.1 (k + 1) (Fin.last k)
  have hprod_w : IsLogspaceComputableFn (k + 1) (fun n a => count n (fun i => a i.castSucc) * width n (fun i => a i.castSucc)) :=
    cl.2.2.2.2.2.1 (k + 1) _ _ hcnt_w hwidth_w
  have hwKind : IsLogspaceComputableFn (k + 1) (fun n a =>
      let p : Fin k → ℕ := fun i => a i.castSucc
      let idx := a (Fin.last k)
      if h : idx < (treeCirc n p).numInputs then
        match wireNZ n p ⟨idx, h⟩ with | Sum.inl _ => 0 | Sum.inr _ => 1
      else 0) := by
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hidx_w htreeIn_w
        (registerComputable_ifLt _ _ _ _ hidx_w hprod_w (cl.1 _ 0) (cl.1 _ 1))
        (cl.1 _ 0))
    dsimp only [wireNZ]
    split_ifs <;> simp
  have hwIdx : IsLogspaceComputableFn (k + 1) (fun n a =>
      let p : Fin k → ℕ := fun i => a i.castSucc
      let idx := a (Fin.last k)
      if h : idx < (treeCirc n p).numInputs then
        match wireNZ n p ⟨idx, h⟩ with | Sum.inl j => j.1 | Sum.inr o => o.1
      else 0) := by
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hidx_w htreeIn_w
        (registerComputable_ifLt _ _ _ _ hidx_w hprod_w hidx_w
          (cl.2.2.2.2.2.2.2.1 (k + 1) _ _ hidx_w hwidth_w))
        (cl.1 _ 0))
    dsimp only [wireNZ]
    by_cases h1 : a (Fin.last k) < (treeCirc n fun i => a i.castSucc).numInputs
    · rw [dif_pos h1, if_pos h1]
      by_cases h2 : a (Fin.last k) < count n (fun i => a i.castSucc) * width n (fun i => a i.castSucc)
      · rw [dif_pos h2, if_pos h2]
      · rw [dif_neg h2, if_neg h2]
        have hlt : a (Fin.last k) < 2 ^ L n (fun i => a i.castSucc) * width n (fun i => a i.castSucc) := by
          simpa [treeCirc, binaryTreeLevelCircuit_numInputs] using h1
        have hw_ne : width n (fun i => a i.castSucc) ≠ 0 := by
          intro hw0; rw [hw0, mul_zero] at hlt; omega
        rw [if_neg hw_ne]
    · rw [dif_neg h1, if_neg h1]
  let nonZeroCirc : ℕ → (Fin k → ℕ) → BoolCircuit := fun n p =>
    composeCircuit (padCirc n p) (treeCirc n p) (wireNZ n p)
  have hnonZeroCirc : HasParamDirectCircuitGen k nonZeroCirc :=
    composeCircuit_preserve_paramDirectGen padCirc treeCirc wireNZ hpadCirc htreeCirc hwKind hwIdx
  have hite : HasParamDirectCircuitGen k (fun n p => if count n p = 0 then zeroCirc n p else nonZeroCirc n p) :=
    hasParamDirectCircuitGen_ite count zeroCirc nonZeroCirc hcnt hzeroCirc hnonZeroCirc
  have heq : (fun n p => binaryTreeCombineCircuit (count n p) (width n p) (op n p) (hopIn n p) (hopOut n p) (idElem n p)) =
      (fun n p => if count n p = 0 then zeroCirc n p else nonZeroCirc n p) := by
    funext n p
    dsimp only [binaryTreeCombineCircuit, zeroCirc, nonZeroCirc, padCirc, treeCirc, L]
    by_cases h0 : count n p = 0
    · rw [dif_pos h0, if_pos h0]
    · rw [dif_neg h0, if_neg h0]
  rw [heq]; exact hite


end LogspaceProgAndCombinators

end RealCorankOneMonoids
