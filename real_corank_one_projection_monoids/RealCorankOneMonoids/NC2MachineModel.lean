module

public import RealCorankOneMonoids.ParallelAlgorithm
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section

set_option autoImplicit false

open scoped Matrix

namespace RealCorankOneMonoids

section CircuitAndTMModel

/-- Standard fan-in-≤2 Boolean gate operations. -/
inductive GateOp (numInputs numGates : ℕ) : Type
  | const (b : Bool)
  | input (i : Fin numInputs)
  | not (g : Fin numGates)
  | and (g₁ g₂ : Fin numGates)
  | or (g₁ g₂ : Fin numGates)
  deriving DecidableEq, Repr

/-- Structural acyclicity witness: every child gate has strictly smaller `depth` than its parent. -/
def GateOp.Acyclic {numInputs numGates : ℕ} (depth : Fin numGates → ℕ)
    (parentDepth : ℕ) : GateOp numInputs numGates → Prop
  | .const _ => True
  | .input _ => True
  | .not g => depth g < parentDepth
  | .and g₁ g₂ => depth g₁ < parentDepth ∧ depth g₂ < parentDepth
  | .or g₁ g₂ => depth g₁ < parentDepth ∧ depth g₂ < parentDepth

/-- Explicit acyclic fan-in-≤2 Boolean circuit with `numInputs` input wires, `numGates` gates,
and `numOutputs` output wires. -/
structure BoolCircuit where
  numInputs : ℕ
  numGates : ℕ
  numOutputs : ℕ
  gate : Fin numGates → GateOp numInputs numGates
  outputGate : Fin numOutputs → Fin numGates
  depth : Fin numGates → ℕ
  acyclic : ∀ g : Fin numGates, (gate g).Acyclic depth (depth g)

/-- Evaluate gate `g` of circuit `c` on Boolean input `x` by well-founded recursion on `depth g`. -/
def BoolCircuit.evalGate (c : BoolCircuit) (x : Fin c.numInputs → Bool)
    (g : Fin c.numGates) : Bool :=
  match h : c.gate g with
  | .const b => b
  | .input i => x i
  | .not g₁ =>
    have hlt : c.depth g₁ < c.depth g := by
      have ha := c.acyclic g
      rw [h] at ha
      exact ha
    !(c.evalGate x g₁)
  | .and g₁ g₂ =>
    have hlt : c.depth g₁ < c.depth g ∧ c.depth g₂ < c.depth g := by
      have ha := c.acyclic g
      rw [h] at ha
      exact ha
    c.evalGate x g₁ && c.evalGate x g₂
  | .or g₁ g₂ =>
    have hlt : c.depth g₁ < c.depth g ∧ c.depth g₂ < c.depth g := by
      have ha := c.acyclic g
      rw [h] at ha
      exact ha
    c.evalGate x g₁ || c.evalGate x g₂
termination_by c.depth g
decreasing_by
  · exact hlt
  · exact hlt.1
  · exact hlt.2
  · exact hlt.1
  · exact hlt.2

/-- Evaluate the Boolean circuit `c` on input `x : Fin c.numInputs → Bool`. -/
def BoolCircuit.eval (c : BoolCircuit) (x : Fin c.numInputs → Bool) :
    Fin c.numOutputs → Bool :=
  fun o => c.evalGate x (c.outputGate o)

/-- Circuit size (`numGates`). -/
def BoolCircuit.size (c : BoolCircuit) : ℕ := c.numGates

/-- Circuit depth (`max_g depth g`, or `0` if empty). -/
def BoolCircuit.circuitDepth (c : BoolCircuit) : ℕ :=
  Finset.univ.sup c.depth

lemma BoolCircuit.depth_le_circuitDepth (c : BoolCircuit) (g : Fin c.numGates) :
    c.depth g ≤ c.circuitDepth :=
  Finset.le_sup (Finset.mem_univ g)

lemma BoolCircuit.evalGate_eq (c : BoolCircuit) (x : Fin c.numInputs → Bool)
    (g : Fin c.numGates) :
    c.evalGate x g =
      match c.gate g with
      | .const b => b
      | .input i => x i
      | .not g₁ => !(c.evalGate x g₁)
      | .and g₁ g₂ => c.evalGate x g₁ && c.evalGate x g₂
      | .or g₁ g₂ => c.evalGate x g₁ || c.evalGate x g₂ := by
  rw [BoolCircuit.evalGate]
  split <;> rename_i heq <;> simp [heq]

/-- Prefix-free binary encoding of `ℕ`: `0 ↦ [true]`, `n + 1 ↦ [false, bit0] ++ encodeNatPF ((n+1)/2)`. -/
def encodeNatPF : ℕ → List Bool
  | 0 => [true]
  | n + 1 => [false, decide ((n + 1) % 2 = 1)] ++ encodeNatPF ((n + 1) / 2)
termination_by n => n

/-- Prefix-free binary encoding of a `GateOp`. -/
def encodeGateOp {numInputs numGates : ℕ} : GateOp numInputs numGates → List Bool
  | .const b => [false, false, b]
  | .input i => [false, true] ++ encodeNatPF i.1
  | .not g => [true, false, false] ++ encodeNatPF g.1
  | .and g₁ g₂ => [true, false, true] ++ encodeNatPF g₁.1 ++ encodeNatPF g₂.1
  | .or g₁ g₂ => [true, true] ++ encodeNatPF g₁.1 ++ encodeNatPF g₂.1

/-- Complete self-delimiting binary encoding of a `BoolCircuit`. -/
def encodeBoolCircuit (c : BoolCircuit) : List Bool :=
  encodeNatPF c.numInputs ++
  encodeNatPF c.numGates ++
  encodeNatPF c.numOutputs ++
  ((List.finRange c.numGates).flatMap fun g =>
    encodeGateOp (c.gate g) ++ encodeNatPF (c.depth g)) ++
  ((List.finRange c.numOutputs).flatMap fun o =>
    encodeNatPF (c.outputGate o).1)

/-- `encodeNatPF` is prefix-free and uniquely decodable, so `encodeBoolCircuit` unambiguously
determines the full circuit description.
*Proof hint*: Strong induction on `a`, separating `a = 0` vs `a = a' + 1` via `[true]` vs `[false, ...]`. -/
lemma encodeNatPF_prefix_inj {a b : ℕ} {r₁ r₂ : List Bool}
    (h : encodeNatPF a ++ r₁ = encodeNatPF b ++ r₂) : a = b ∧ r₁ = r₂ := by
  induction a using Nat.strong_induction_on generalizing b r₁ r₂ with
  | ind a ih =>
    cases a with
    | zero =>
      cases b with
      | zero =>
        simp only [encodeNatPF, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
        exact ⟨rfl, h⟩
      | succ b' =>
        simp only [encodeNatPF, List.cons_append, List.nil_append, List.cons.injEq, Bool.true_eq_false,
          false_and] at h
    | succ a' =>
      cases b with
      | zero =>
        simp only [encodeNatPF, List.cons_append, List.nil_append, List.cons.injEq, Bool.false_eq_true,
          false_and] at h
      | succ b' =>
        rw [encodeNatPF, encodeNatPF] at h
        simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
        obtain ⟨hbit, htail⟩ := h
        have hlt : (a' + 1) / 2 < a' + 1 := Nat.div_lt_self (Nat.succ_pos a') (by decide)
        obtain ⟨hdiv, hr⟩ := ih _ hlt htail
        have hmod : (a' + 1) % 2 = (b' + 1) % 2 := by
          have ha2 : (a' + 1) % 2 = 0 ∨ (a' + 1) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
          have hb2 : (b' + 1) % 2 = 0 ∨ (b' + 1) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
          rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp_all
        refine ⟨by omega, hr⟩

/-- Read-only input tape symbols for unary `1^n` surrounded by sentinels `bos`/`eos`. -/
inductive InputSym : Type
  | bos
  | one
  | eos
  deriving DecidableEq

instance : Fintype InputSym :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun k => match k with | 0 => .bos | 1 => .one | 2 => .eos
      invFun := fun s => match s with | .bos => 0 | .one => 1 | .eos => 2
      left_inv := fun k => by fin_cases k <;> rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Head movement direction. -/
inductive TapeDir : Type
  | left
  | stay
  | right
  deriving DecidableEq

instance : Fintype TapeDir :=
  Fintype.ofEquiv (Fin 3)
    { toFun := fun k => match k with | 0 => .left | 1 => .stay | 2 => .right
      invFun := fun s => match s with | .left => 0 | .stay => 1 | .right => 2
      left_inv := fun k => by fin_cases k <;> rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Deterministic 3-tape logspace transducer:
- finite state space `Q` (`q₀`, `qHalt`),
- finite work-tape alphabet `Γ` (`blank`),
- read-only input tape holding unary `1^n` (`bos` at `0`, `one` at `1..n`, `eos` at `n+1`),
- read/write work tape,
- write-only `Bool` output tape. -/
structure LogspaceTM where
  Q : Type
  Γ : Type
  [qFin : Fintype Q]
  [gFin : Fintype Γ]
  [qDec : DecidableEq Q]
  [gDec : DecidableEq Γ]
  blank : Γ
  q₀ : Q
  qHalt : Q
  step : Q → InputSym → Γ → Q × TapeDir × Γ × TapeDir × Option Bool

attribute [instance] LogspaceTM.qFin LogspaceTM.gFin LogspaceTM.qDec LogspaceTM.gDec

/-- Configuration of `LogspaceTM` on input `1^n`. -/
structure LogspaceConfig (Γ Q : Type) where
  state : Q
  inputHead : ℕ
  workHead : ℕ
  workTape : ℕ → Γ
  out : List Bool

def readInputTape (n pos : ℕ) : InputSym :=
  if pos = 0 then .bos else if pos ≤ n then .one else .eos

def moveInputHead (n pos : ℕ) : TapeDir → ℕ
  | .left => pos - 1
  | .stay => pos
  | .right => min (pos + 1) (n + 1)

def moveWorkHead (pos : ℕ) : TapeDir → ℕ
  | .left => pos - 1
  | .stay => pos
  | .right => pos + 1

def LogspaceTM.init (M : LogspaceTM) : LogspaceConfig M.Γ M.Q :=
  { state := M.q₀
    inputHead := 0
    workHead := 0
    workTape := fun _ => M.blank
    out := [] }

def LogspaceTM.stepConfig (M : LogspaceTM) (n : ℕ)
    (cfg : LogspaceConfig M.Γ M.Q) : LogspaceConfig M.Γ M.Q :=
  if cfg.state = M.qHalt then cfg
  else
    let sym := readInputTape n cfg.inputHead
    let wsym := cfg.workTape cfg.workHead
    let (q', dIn, w', dWork, outOpt) := M.step cfg.state sym wsym
    { state := q'
      inputHead := moveInputHead n cfg.inputHead dIn
      workHead := moveWorkHead cfg.workHead dWork
      workTape := fun k => if k = cfg.workHead then w' else cfg.workTape k
      out := match outOpt with | none => cfg.out | some b => cfg.out ++ [b] }

def LogspaceTM.run (M : LogspaceTM) (n : ℕ) : ℕ → LogspaceConfig M.Γ M.Q
  | 0 => M.init
  | t + 1 => M.stepConfig n (M.run n t)

/-- `M` halts on input `1^n`, outputs `target`, and never visits work-tape cell `≥ S`. -/
def LogspaceTM.ComputesInSpace (M : LogspaceTM) (n S : ℕ) (target : List Bool) : Prop :=
  ∃ T : ℕ,
    (M.run n T).state = M.qHalt ∧
    (M.run n T).out = target ∧
    ∀ t ≤ T, (M.run n t).workHead < S

/-- **Deterministic logspace-uniform Boolean `NC²` circuit family** (`IsLogspaceUniformNC2 C`):
1. Polynomial circuit size: `∀ n, (C n).size ≤ sizePoly.eval n`,
2. `O(log² n)` depth: `∀ n, (C n).circuitDepth ≤ depthC * (Nat.log 2 (n + 2)) ^ 2`,
3. Logspace uniformity: an explicit deterministic 3-tape `LogspaceTM` running in
   `c_sp * Nat.log 2 (n + 2)` work-tape cells emits `encodeBoolCircuit (C n)` on input `1^n`. -/
def IsLogspaceUniformNC2 (C : ℕ → BoolCircuit) : Prop :=
  (∃ sizePoly : Polynomial ℕ, ∀ n : ℕ, (C n).size ≤ sizePoly.eval n) ∧
  (∃ depthC : ℕ, ∀ n : ℕ, (C n).circuitDepth ≤ depthC * (Nat.log 2 (n + 2)) ^ 2) ∧
  (∃ (M : LogspaceTM) (c_sp : ℕ), ∀ n : ℕ,
    M.ComputesInSpace n (c_sp * Nat.log 2 (n + 2)) (encodeBoolCircuit (C n)))

end CircuitAndTMModel

section LogspaceProgAndCombinators

/-- Register instructions for deterministic bounded-value logspace machines. -/
inductive RegInstr (R S : ℕ) : Type
  | halt
  | loadConst (r : Fin R) (val : ℕ) (next : Fin S)
  | copy (dst src : Fin R) (next : Fin S)
  | add (dst src : Fin R) (next : Fin S)
  | sub (dst src : Fin R) (next : Fin S)
  | shl1 (r : Fin R) (next : Fin S)
  | shr1 (r : Fin R) (next : Fin S)
  | lsbBranch (r : Fin R) (ifOdd ifEven : Fin S)
  | zeroBranch (r : Fin R) (ifZero ifPos : Fin S)
  | emit (b : Bool) (next : Fin S)
  deriving DecidableEq

/-- Fixed finite-state, fixed-register program starting with `regs 0 = n` (and optional arguments). -/
structure LogspaceProg where
  numRegs : ℕ
  numStates : ℕ
  [rPos : NeZero numRegs]
  [sPos : NeZero numStates]
  instr : Fin numStates → RegInstr numRegs numStates

attribute [instance] LogspaceProg.rPos LogspaceProg.sPos

structure ProgConfig (R S : ℕ) where
  pc : Fin S
  regs : Fin R → ℕ
  out : List Bool

def LogspaceProg.stepConfig (P : LogspaceProg)
    (cfg : ProgConfig P.numRegs P.numStates) : ProgConfig P.numRegs P.numStates :=
  match P.instr cfg.pc with
  | .halt => cfg
  | .loadConst r val next =>
    { cfg with pc := next, regs := fun k => if k = r then val else cfg.regs k }
  | .copy dst src next =>
    { cfg with pc := next, regs := fun k => if k = dst then cfg.regs src else cfg.regs k }
  | .add dst src next =>
    { cfg with pc := next, regs := fun k => if k = dst then cfg.regs dst + cfg.regs src else cfg.regs k }
  | .sub dst src next =>
    { cfg with pc := next, regs := fun k => if k = dst then cfg.regs dst - cfg.regs src else cfg.regs k }
  | .shl1 r next =>
    { cfg with pc := next, regs := fun k => if k = r then 2 * cfg.regs r else cfg.regs k }
  | .shr1 r next =>
    { cfg with pc := next, regs := fun k => if k = r then cfg.regs r / 2 else cfg.regs k }
  | .lsbBranch r ifOdd ifEven =>
    { cfg with pc := if cfg.regs r % 2 = 1 then ifOdd else ifEven }
  | .zeroBranch r ifZero ifPos =>
    { cfg with pc := if cfg.regs r = 0 then ifZero else ifPos }
  | .emit b next =>
    { cfg with pc := next, out := cfg.out ++ [b] }

def LogspaceProg.runWithArgs {arity : ℕ} (P : LogspaceProg)
    (n : ℕ) (args : Fin arity → ℕ) : ℕ → ProgConfig P.numRegs P.numStates
  | 0 =>
    { pc := ⟨0, NeZero.pos P.numStates⟩
      regs := fun r =>
        if r.1 = 0 then n
        else if h : r.1 - 1 < arity then args ⟨r.1 - 1, h⟩
        else 0
      out := [] }
  | t + 1 => P.stepConfig (P.runWithArgs n args t)

/-- `LogspaceProg` execution from `initRegs n` (`arity = 0`), bounded by `(n + 2) ^ K`. -/
def LogspaceProg.RunsInBound (P : LogspaceProg) (n K T : ℕ) (target : List Bool) : Prop :=
  let run := P.runWithArgs (arity := 0) n Fin.elim0
  P.instr (run T).pc = .halt ∧
  (run T).out = target ∧
  ∀ t ≤ T, ∀ r : Fin P.numRegs, (run t).regs r < (n + 2) ^ K

/-- Compiler from bounded-value `LogspaceProg` to a genuine 3-tape `LogspaceTM` running in
`O(log n)` work-tape cells.
*Proof hint*: Use a `(P.numRegs + 2)`-track work tape of `W = 2 * K * max 2 (bitLen n)` cells
(allocating `2 * K` cells per bit of `n` while scanning `1^n` on the input tape into track `0`),
and simulate `add, sub, shl1, shr1, copy, loadConst, lsbBranch, zeroBranch` by linear sweeps
over `[0, W - 1]`. -/
private def lpMaxConst (P : LogspaceProg) : ℕ :=
  Finset.univ.sup fun s => match P.instr s with | .loadConst _ v _ => v | _ => 0

private lemma lpMaxConst_le {P : LogspaceProg} {s : Fin P.numStates} {r : Fin P.numRegs}
    {v : ℕ} {next : Fin P.numStates} (h : P.instr s = .loadConst r v next) :
    v ≤ lpMaxConst P := by
  have hs : v ≤ Finset.univ.sup (fun s => match P.instr s with | .loadConst _ v _ => v | _ => 0) :=
    Finset.le_sup (f := fun s => match P.instr s with | .loadConst _ v _ => v | _ => 0)
      (Finset.mem_univ s) |>.trans' (by simp [h])
  exact hs

private structure LP_Cell (R : ℕ) where
  isInit : Bool
  isStart : Bool
  isEnd : Bool
  scratch : Bool
  bits : Fin R → Bool

private instance (R : ℕ) : DecidableEq (LP_Cell R) := fun a b =>
  decidable_of_iff
    (a.isInit = b.isInit ∧ a.isStart = b.isStart ∧ a.isEnd = b.isEnd ∧
      a.scratch = b.scratch ∧ ∀ r, a.bits r = b.bits r)
    ⟨fun ⟨h1, h2, h3, h4, h5⟩ => by cases a; cases b; simp only [LP_Cell.mk.injEq]; exact ⟨h1, h2, h3, h4, funext h5⟩,
     fun h => by subst h; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩⟩

private instance (R : ℕ) : Fintype (LP_Cell R) :=
  Fintype.ofEquiv (Bool × Bool × Bool × Bool × (Fin R → Bool))
    { toFun := fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩
      invFun := fun x => ⟨x.isInit, x.isStart, x.isEnd, x.scratch, x.bits⟩
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }

private def lpBlankCell (R : ℕ) : LP_Cell R :=
  ⟨false, false, false, false, fun _ => false⟩

private inductive LP_State (R S maxC K : ℕ) : Type
  | initStart
  | scanCheck
  | scanInc
  | scanNewEnd
  | scanRewind
  | markAll
  | expFind
  | expSeekEnd
  | expAppend (idx : Fin (2 * K + 1))
  | dispatch (pc : Fin S)
  | loadConstFwd (r : Fin R) (next : Fin S) (v : Fin (maxC + 1))
  | copyFwd (dst src : Fin R) (next : Fin S)
  | addFwd (dst src : Fin R) (next : Fin S) (carry : Bool)
  | subFwd (dst src : Fin R) (next : Fin S) (borrow : Bool)
  | subClearBwd (dst : Fin R) (next : Fin S)
  | shl1Fwd (r : Fin R) (next : Fin S) (carry : Bool)
  | shr1Seek (r : Fin R) (next : Fin S)
  | shr1Bwd (r : Fin R) (next : Fin S) (carry : Bool)
  | zeroFwd (r : Fin R) (ifZero ifPos : Fin S) (allZero : Bool)
  | zeroRewind (next : Fin S)
  | halt
  deriving DecidableEq

private instance (R S maxC K : ℕ) : Fintype (LP_State R S maxC K) :=
  let Code :=
    Fin 9 ⊕
    Fin (2 * K + 1) ⊕
    Fin S ⊕
    (Fin R × Fin S × Fin (maxC + 1)) ⊕
    (Fin R × Fin R × Fin S) ⊕
    (Fin R × Fin R × Fin S × Bool) ⊕
    (Fin R × Fin R × Fin S × Bool) ⊕
    (Fin R × Fin S) ⊕
    (Fin R × Fin S × Bool) ⊕
    (Fin R × Fin S) ⊕
    (Fin R × Fin S × Bool) ⊕
    (Fin R × Fin S × Fin S × Bool) ⊕
    Fin S
  let toFun : Code → LP_State R S maxC K
    | .inl 0 => .initStart
    | .inl 1 => .scanCheck
    | .inl 2 => .scanInc
    | .inl 3 => .scanNewEnd
    | .inl 4 => .scanRewind
    | .inl 5 => .markAll
    | .inl 6 => .expFind
    | .inl 7 => .expSeekEnd
    | .inl 8 => .halt
    | .inr (.inl i) => .expAppend i
    | .inr (.inr (.inl pc)) => .dispatch pc
    | .inr (.inr (.inr (.inl (r, next, v)))) => .loadConstFwd r next v
    | .inr (.inr (.inr (.inr (.inl (d, s, n))))) => .copyFwd d s n
    | .inr (.inr (.inr (.inr (.inr (.inl (d, s, n, c)))))) => .addFwd d s n c
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (d, s, n, b))))))) => .subFwd d s n b
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (d, n)))))))) => .subClearBwd d n
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, n, c))))))))) => .shl1Fwd r n c
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, n)))))))))) => .shr1Seek r n
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, n, c))))))))))) => .shr1Bwd r n c
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, z, p, a)))))))))))) => .zeroFwd r z p a
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr n))))))))))) => .zeroRewind n
  let invFun : LP_State R S maxC K → Code
    | .initStart => .inl 0
    | .scanCheck => .inl 1
    | .scanInc => .inl 2
    | .scanNewEnd => .inl 3
    | .scanRewind => .inl 4
    | .markAll => .inl 5
    | .expFind => .inl 6
    | .expSeekEnd => .inl 7
    | .halt => .inl 8
    | .expAppend i => .inr (.inl i)
    | .dispatch pc => .inr (.inr (.inl pc))
    | .loadConstFwd r next v => .inr (.inr (.inr (.inl (r, next, v))))
    | .copyFwd d s n => .inr (.inr (.inr (.inr (.inl (d, s, n)))))
    | .addFwd d s n c => .inr (.inr (.inr (.inr (.inr (.inl (d, s, n, c))))))
    | .subFwd d s n b => .inr (.inr (.inr (.inr (.inr (.inr (.inl (d, s, n, b)))))))
    | .subClearBwd d n => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (d, n))))))))
    | .shl1Fwd r n c => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, n, c)))))))))
    | .shr1Seek r n => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, n))))))))))
    | .shr1Bwd r n c => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, n, c)))))))))))
    | .zeroFwd r z p a => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, z, p, a))))))))))))
    | .zeroRewind n => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr n)))))))))))
  Fintype.ofEquiv Code
    { toFun := toFun
      invFun := invFun
      left_inv := by
        intro c
        rcases c with i | i | pc | ⟨r, n, v⟩ | ⟨d, s, n⟩ | ⟨d, s, n, c⟩ | ⟨d, s, n, b⟩ |
          ⟨d, n⟩ | ⟨r, n, c⟩ | ⟨r, n⟩ | ⟨r, n, c⟩ | ⟨r, z, p, a⟩ | n
        · fin_cases i <;> rfl
        all_goals rfl
      right_inv := fun s => by cases s <;> rfl }

private def lpStep (P : LogspaceProg) (K : ℕ) :
    LP_State P.numRegs P.numStates (lpMaxConst P) K → InputSym → LP_Cell P.numRegs →
    LP_State P.numRegs P.numStates (lpMaxConst P) K × TapeDir × LP_Cell P.numRegs × TapeDir × Option Bool
  | .initStart, _, _ =>
    (.scanCheck, .right, ⟨true, true, true, false, fun _ => false⟩, .stay, none)
  | .scanCheck, .one, cell =>
    (.scanInc, .stay, cell, .stay, none)
  | .scanCheck, _, cell =>
    if K = 0 then (.dispatch ⟨0, NeZero.pos P.numStates⟩, .stay, cell, .stay, none)
    else (.markAll, .stay, cell, .stay, none)
  | .scanInc, _, cell =>
    let r0 : Fin P.numRegs := ⟨0, NeZero.pos P.numRegs⟩
    if cell.bits r0 = false then
      (.scanRewind, .stay, { cell with bits := fun r => if r = r0 then true else cell.bits r }, .stay, none)
    else if cell.isEnd = false then
      (.scanInc, .stay, { cell with bits := fun r => if r = r0 then false else cell.bits r }, .right, none)
    else
      (.scanNewEnd, .stay,
        { cell with isEnd := false, bits := fun r => if r = r0 then false else cell.bits r }, .right, none)
  | .scanNewEnd, _, _ =>
    (.scanRewind, .stay, ⟨true, false, true, false, fun r => decide (r.1 = 0)⟩, .stay, none)
  | .scanRewind, _, cell =>
    if cell.isStart then (.scanCheck, .right, cell, .stay, none)
    else (.scanRewind, .stay, cell, .left, none)
  | .markAll, _, cell =>
    let cell' := { cell with scratch := true }
    if cell.isEnd then (.expFind, .stay, cell', .stay, none)
    else (.markAll, .stay, cell', .right, none)
  | .expFind, _, cell =>
    if cell.scratch then (.expSeekEnd, .stay, { cell with scratch := false }, .stay, none)
    else if cell.isStart then (.dispatch ⟨0, NeZero.pos P.numStates⟩, .stay, cell, .stay, none)
    else (.expFind, .stay, cell, .left, none)
  | .expSeekEnd, _, cell =>
    if cell.isEnd = false then (.expSeekEnd, .stay, cell, .right, none)
    else if _hK : 0 < 2 * K then
      (.expAppend ⟨0, by omega⟩, .stay, { cell with isEnd := false }, .right, none)
    else (.dispatch ⟨0, NeZero.pos P.numStates⟩, .stay, cell, .stay, none)
  | .expAppend idx, _, _ =>
    if h : idx.1 + 1 < 2 * K then
      (.expAppend ⟨idx.1 + 1, by omega⟩, .stay, ⟨true, false, false, false, fun _ => false⟩, .right, none)
    else
      (.expFind, .stay, ⟨true, false, true, false, fun _ => false⟩, .stay, none)
  | .dispatch pc, _, cell =>
    match P.instr pc with
    | .halt => (.halt, .stay, cell, .stay, none)
    | .loadConst r val next =>
      (.loadConstFwd r next ⟨min val (lpMaxConst P), Nat.lt_succ_of_le (min_le_right _ _)⟩,
        .stay, cell, .stay, none)
    | .copy dst src next => (.copyFwd dst src next, .stay, cell, .stay, none)
    | .add dst src next => (.addFwd dst src next false, .stay, cell, .stay, none)
    | .sub dst src next => (.subFwd dst src next false, .stay, cell, .stay, none)
    | .shl1 r next => (.shl1Fwd r next false, .stay, cell, .stay, none)
    | .shr1 r next => (.shr1Seek r next, .stay, cell, .stay, none)
    | .lsbBranch r ifOdd ifEven =>
      (.dispatch (if cell.bits r then ifOdd else ifEven), .stay, cell, .stay, none)
    | .zeroBranch r ifZero ifPos => (.zeroFwd r ifZero ifPos true, .stay, cell, .stay, none)
    | .emit b next => (.dispatch next, .stay, cell, .stay, some b)
  | .loadConstFwd r next v, _, cell =>
    let cell' := { cell with bits := fun k => if k = r then decide (v.1 % 2 = 1) else cell.bits k }
    let v' : Fin (lpMaxConst P + 1) := ⟨v.1 / 2, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) v.2⟩
    if cell.isEnd then (.zeroRewind next, .stay, cell', .stay, none)
    else (.loadConstFwd r next v', .stay, cell', .right, none)
  | .copyFwd dst src next, _, cell =>
    let cell' := { cell with bits := fun k => if k = dst then cell.bits src else cell.bits k }
    if cell.isEnd then (.zeroRewind next, .stay, cell', .stay, none)
    else (.copyFwd dst src next, .stay, cell', .right, none)
  | .addFwd dst src next carry, _, cell =>
    let a := cell.bits dst
    let b := cell.bits src
    let sumBit := xor (xor a b) carry
    let carry' := (a && b) || (carry && (a || b))
    let cell' := { cell with bits := fun k => if k = dst then sumBit else cell.bits k }
    if cell.isEnd then (.zeroRewind next, .stay, cell', .stay, none)
    else (.addFwd dst src next carry', .stay, cell', .right, none)
  | .subFwd dst src next borrow, _, cell =>
    let a := cell.bits dst
    let b := cell.bits src
    let diffBit := xor (xor a b) borrow
    let borrow' := (!a && (b || borrow)) || (b && borrow)
    let cell' := { cell with bits := fun k => if k = dst then diffBit else cell.bits k }
    if cell.isEnd then
      if borrow' then (.subClearBwd dst next, .stay, cell', .stay, none)
      else (.zeroRewind next, .stay, cell', .stay, none)
    else (.subFwd dst src next borrow', .stay, cell', .right, none)
  | .subClearBwd dst next, _, cell =>
    let cell' := { cell with bits := fun k => if k = dst then false else cell.bits k }
    if cell.isStart then (.dispatch next, .stay, cell', .stay, none)
    else (.subClearBwd dst next, .stay, cell', .left, none)
  | .shl1Fwd r next carry, _, cell =>
    let cell' := { cell with bits := fun k => if k = r then carry else cell.bits k }
    let carry' := cell.bits r
    if cell.isEnd then (.zeroRewind next, .stay, cell', .stay, none)
    else (.shl1Fwd r next carry', .stay, cell', .right, none)
  | .shr1Seek r next, _, cell =>
    if cell.isEnd then (.shr1Bwd r next false, .stay, cell, .stay, none)
    else (.shr1Seek r next, .stay, cell, .right, none)
  | .shr1Bwd r next carry, _, cell =>
    let cell' := { cell with bits := fun k => if k = r then carry else cell.bits k }
    let carry' := cell.bits r
    if cell.isStart then (.dispatch next, .stay, cell', .stay, none)
    else (.shr1Bwd r next carry', .stay, cell', .left, none)
  | .zeroFwd r ifZero ifPos allZero, _, cell =>
    let allZero' := allZero && !(cell.bits r)
    if cell.isEnd then (.zeroRewind (if allZero' then ifZero else ifPos), .stay, cell, .stay, none)
    else (.zeroFwd r ifZero ifPos allZero', .stay, cell, .right, none)
  | .zeroRewind next, _, cell =>
    if cell.isStart then (.dispatch next, .stay, cell, .stay, none)
    else (.zeroRewind next, .stay, cell, .left, none)
  | .halt, _, cell => (.halt, .stay, cell, .stay, none)

private def lpTM (P : LogspaceProg) (K : ℕ) : LogspaceTM where
  Q := LP_State P.numRegs P.numStates (lpMaxConst P) K
  Γ := LP_Cell P.numRegs
  blank := lpBlankCell P.numRegs
  q₀ := .initStart
  qHalt := .halt
  step := lpStep P K

private def lpTapeVal {R : ℕ} (wt : ℕ → LP_Cell R) (k : ℕ) (r : Fin R) : ℕ :=
  ∑ i ∈ Finset.range k, if (wt i).bits r then 2 ^ i else 0

private def lpTapeValRange {R : ℕ} (wt : ℕ → LP_Cell R) (lo hi : ℕ) (r : Fin R) : ℕ :=
  ∑ i ∈ Finset.Ico lo hi, if (wt i).bits r then 2 ^ i else 0

private lemma lpTapeVal_zero {R : ℕ} (wt : ℕ → LP_Cell R) (r : Fin R) :
    lpTapeVal wt 0 r = 0 := by simp [lpTapeVal]

private lemma lpTapeVal_succ {R : ℕ} (wt : ℕ → LP_Cell R) (k : ℕ) (r : Fin R) :
    lpTapeVal wt (k + 1) r = lpTapeVal wt k r + (if (wt k).bits r then 2 ^ k else 0) := by
  simp [lpTapeVal, Finset.sum_range_succ]

private lemma lpTapeVal_lt_pow {R : ℕ} (wt : ℕ → LP_Cell R) (k : ℕ) (r : Fin R) :
    lpTapeVal wt k r < 2 ^ k := by
  induction k with
  | zero => simp [lpTapeVal]
  | succ k ih =>
    rw [lpTapeVal_succ]
    split_ifs
    · rw [pow_succ, mul_two]; omega
    · rw [add_zero]; exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))

private lemma lpTapeVal_congr {R : ℕ} {wt₁ wt₂ : ℕ → LP_Cell R} {k : ℕ} {r : Fin R}
    (h : ∀ i < k, (wt₁ i).bits r = (wt₂ i).bits r) :
    lpTapeVal wt₁ k r = lpTapeVal wt₂ k r := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [h i hi]

private lemma lpTapeVal_eq_range {R : ℕ} (wt : ℕ → LP_Cell R) (W : ℕ) (r : Fin R) :
    lpTapeVal wt W r = lpTapeValRange wt 0 W r := by
  simp [lpTapeVal, lpTapeValRange, Nat.Ico_zero_eq_range]

private lemma lpTapeValRange_empty {R : ℕ} (wt : ℕ → LP_Cell R) (W : ℕ) (r : Fin R) :
    lpTapeValRange wt W W r = 0 := by
  simp [lpTapeValRange]

private lemma lpTapeValRange_succ_left {R : ℕ} (wt : ℕ → LP_Cell R) {lo hi : ℕ} (h : lo < hi)
    (r : Fin R) :
    lpTapeValRange wt lo hi r =
      (if (wt lo).bits r then 2 ^ lo else 0) + lpTapeValRange wt (lo + 1) hi r := by
  unfold lpTapeValRange
  rw [Finset.sum_eq_sum_Ico_succ_bot h]

private lemma lpTapeValRange_congr {R : ℕ} {wt₁ wt₂ : ℕ → LP_Cell R} {lo hi : ℕ} {r : Fin R}
    (h : ∀ i, lo ≤ i → i < hi → (wt₁ i).bits r = (wt₂ i).bits r) :
    lpTapeValRange wt₁ lo hi r = lpTapeValRange wt₂ lo hi r := by
  refine Finset.sum_congr rfl fun i hi' => ?_
  rw [Finset.mem_Ico] at hi'
  rw [h i hi'.1 hi'.2]

private lemma lpTapeVal_mod_two {R : ℕ} (wt : ℕ → LP_Cell R) {W : ℕ} (hW : 0 < W) (r : Fin R) :
    lpTapeVal wt W r % 2 = 1 ↔ (wt 0).bits r = true := by
  rw [lpTapeVal_eq_range, lpTapeValRange_succ_left wt hW]
  have heven : 2 ∣ lpTapeValRange wt 1 W r := by
    unfold lpTapeValRange
    refine Finset.dvd_sum fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    split_ifs
    · exact dvd_pow_self 2 (by omega)
    · exact dvd_zero 2
  rcases heven with ⟨q, hq⟩
  rw [hq]
  cases (wt 0).bits r <;> simp

private def lpWellFormed {R : ℕ} (W : ℕ) (wt : ℕ → LP_Cell R) (scr : ℕ → Bool) : Prop :=
  0 < W ∧ ∀ k < W,
    (wt k).isInit = true ∧
    ((wt k).isStart = true ↔ k = 0) ∧
    ((wt k).isEnd = true ↔ k = W - 1) ∧
    (wt k).scratch = scr k

private lemma fun_ite_self_eq {α β : Type*} [DecidableEq α] (x : α) (f : α → β) :
    (fun k => if k = x then f x else f k) = f := by
  funext k; split_ifs with hk
  · subst hk; rfl
  · rfl

private lemma ite_cond_congr_bool {α : Type*} (b₁ b₂ : Bool) (h : b₁ = b₂) (x y : α) :
    (if b₁ = true then x else y) = (if b₂ = true then x else y) := by
  subst h; rfl

private abbrev LP_TMConfig (P : LogspaceProg) (K : ℕ) :=
  LogspaceConfig (LP_Cell P.numRegs) (LP_State P.numRegs P.numStates (lpMaxConst P) K)

private def lpTMStep (P : LogspaceProg) (K n : ℕ) (cfg : LP_TMConfig P K) : LP_TMConfig P K :=
  (lpTM P K).stepConfig n cfg

private def lpTMInit (P : LogspaceProg) (K : ℕ) : LP_TMConfig P K :=
  { state := .initStart
    inputHead := 0
    workHead := 0
    workTape := fun _ => lpBlankCell P.numRegs
    out := [] }

private def lpTMRun (P : LogspaceProg) (K n : ℕ) : ℕ → LP_TMConfig P K
  | 0 => lpTMInit P K
  | t + 1 => lpTMStep P K n (lpTMRun P K n t)

private lemma lpTMRun_add (P : LogspaceProg) (K n t₁ t₂ : ℕ) :
    lpTMRun P K n (t₁ + t₂) = Nat.iterate (lpTMStep P K n) t₂ (lpTMRun P K n t₁) := by
  induction t₂ with
  | zero => rfl
  | succ t₂ ih => rw [← add_assoc, lpTMRun, ih, Function.iterate_succ_apply']

private lemma lpTM_run_eq_lpTMRun (P : LogspaceProg) (K n t : ℕ) :
    ((lpTM P K).run n t).state = (lpTMRun P K n t).state ∧
    ((lpTM P K).run n t).inputHead = (lpTMRun P K n t).inputHead ∧
    ((lpTM P K).run n t).workHead = (lpTMRun P K n t).workHead ∧
    ((lpTM P K).run n t).workTape = (lpTMRun P K n t).workTape ∧
    ((lpTM P K).run n t).out = (lpTMRun P K n t).out := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ t ih =>
    have hcfg : ((lpTM P K).run n t : LP_TMConfig P K) = lpTMRun P K n t := by
      cases h1 : (lpTM P K).run n t
      cases h2 : lpTMRun P K n t
      simp only [h1, h2] at ih
      rcases ih with ⟨rfl, rfl, rfl, rfl, rfl⟩
      rfl
    have hst : (lpTM P K).run n (t + 1) = lpTMStep P K n ((lpTM P K).run n t) := rfl
    rw [hst, hcfg]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma lpTMStep_iter_add_seq (P : LogspaceProg) (K n a b : ℕ)
    (cfg : LP_TMConfig P K) :
    Nat.iterate (lpTMStep P K n) (a + b) cfg =
      Nat.iterate (lpTMStep P K n) b (Nat.iterate (lpTMStep P K n) a cfg) := by
  rw [Nat.add_comm a b, Function.iterate_add_apply]

private lemma lpTMStep_of (P : LogspaceProg) (K n : ℕ)
    (q q' : LP_State P.numRegs P.numStates (lpMaxConst P) K)
    (inH wh : ℕ) (wt : ℕ → LP_Cell P.numRegs) (out : List Bool)
    (hne : q ≠ .halt)
    (dIn : TapeDir) (w' : LP_Cell P.numRegs) (dWork : TapeDir) (outOpt : Option Bool)
    (hstep : lpStep P K q (readInputTape n inH) (wt wh) = (q', dIn, w', dWork, outOpt)) :
    lpTMStep P K n { state := q, inputHead := inH, workHead := wh, workTape := wt, out := out } =
      { state := q'
        inputHead := moveInputHead n inH dIn
        workHead := moveWorkHead wh dWork
        workTape := fun k => if k = wh then w' else wt k
        out := match outOpt with | none => out | some b => out ++ [b] } := by
  unfold lpTMStep LogspaceTM.stepConfig lpTM
  rw [if_neg hne]
  change (match lpStep P K q (readInputTape n inH) (wt wh) with
    | (q1, d1, w1, dw1, oo1) =>
      ({ state := q1
         inputHead := moveInputHead n inH d1
         workHead := moveWorkHead wh dw1
         workTape := fun k => if k = wh then w1 else wt k
         out := match oo1 with | none => out | some b => out ++ [b] } : LP_TMConfig P K)) = _
  conv_lhs => rw [hstep]
  cases outOpt <;> rfl

private lemma lp_rewind_run {P : LogspaceProg} {K n : ℕ}
    (mkQ endQ : LP_State P.numRegs P.numStates (lpMaxConst P) K)
    (endDir : TapeDir)
    (hm : mkQ ≠ .halt)
    (hstep : ∀ sym cell, lpStep P K mkQ sym cell =
      if cell.isStart then (endQ, endDir, cell, .stay, none)
      else (mkQ, .stay, cell, .left, none))
    (W : ℕ) (wt : ℕ → LP_Cell P.numRegs) (scr : ℕ → Bool) (hwf : lpWellFormed W wt scr)
    (inH : ℕ) (out : List Bool) (pos : ℕ) (hpos : pos < W) :
    let cfg0 : LP_TMConfig P K :=
      { state := mkQ, inputHead := inH, workHead := pos, workTape := wt, out := out }
    (Nat.iterate (lpTMStep P K n) (pos + 1) cfg0) =
      { state := endQ, inputHead := moveInputHead n inH endDir, workHead := 0, workTape := wt, out := out } ∧
    ∀ t ≤ pos + 1, (Nat.iterate (lpTMStep P K n) t cfg0).workHead < W := by
  induction pos with
  | zero =>
    intro cfg0
    have h0 : (wt 0).isStart = true := (hwf.2 0 hpos).2.1.mpr rfl
    have hs : lpTMStep P K n cfg0 =
        { state := endQ, inputHead := moveInputHead n inH endDir, workHead := 0, workTape := wt, out := out } := by
      refine (lpTMStep_of P K n mkQ endQ inH 0 wt out hm endDir (wt 0) .stay none ?_).trans ?_
      · rw [hstep, if_pos h0]
      · simp [moveWorkHead, fun_ite_self_eq]
    refine ⟨by simpa using hs, fun t ht => ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
    · exact hpos
    · rw [Function.iterate_one, hs]; exact hwf.1
  | succ p ih =>
    intro cfg0
    have hp_lt : p < W := Nat.lt_of_succ_lt hpos
    have hns : (wt (p + 1)).isStart = false := by
      by_contra h
      have hs := (hwf.2 (p + 1) hpos).2.1.mp (Bool.eq_true_of_not_eq_false h)
      omega
    have h1 : lpTMStep P K n cfg0 =
        { state := mkQ, inputHead := inH, workHead := p, workTape := wt, out := out } := by
      refine (lpTMStep_of P K n mkQ mkQ inH (p + 1) wt out hm .stay (wt (p + 1)) .left none ?_).trans ?_
      · rw [hstep, if_neg (by rw [hns]; exact Bool.false_ne_true)]
      · simp [moveInputHead, moveWorkHead, fun_ite_self_eq]
    obtain ⟨hend, hwh⟩ := ih hp_lt
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply, h1]
      exact hend
    · intro t ht
      cases t with
      | zero => exact hpos
      | succ t' =>
        rw [Function.iterate_succ_apply, h1]
        exact hwh t' (by omega)

private def lpFwdSim {R : ℕ} {St : Type} (fCell : LP_Cell R → St → LP_Cell R)
    (fState : LP_Cell R → St → St) (W : ℕ) :
    ℕ → St → (ℕ → LP_Cell R) → St × (ℕ → LP_Cell R)
  | 0, σ, wt => (σ, wt)
  | d + 1, σ, wt =>
    let k := W - 1 - d
    let c := wt k
    lpFwdSim fCell fState W d (fState c σ) (fun i => if i = k then fCell c σ else wt i)

private lemma lpFwdSim_pres_before {R : ℕ} {St : Type}
    (fCell : LP_Cell R → St → LP_Cell R) (fState : LP_Cell R → St → St)
    (W d : ℕ) (hd : d ≤ W) (σ : St) (wt : ℕ → LP_Cell R) (i : ℕ) (hi : i < W - d) :
    (lpFwdSim fCell fState W d σ wt).2 i = wt i := by
  induction d generalizing σ wt with
  | zero => rfl
  | succ d ih =>
    simp only [lpFwdSim]
    rw [ih (Nat.le_of_lt hd) _ _ (by omega)]
    rw [if_neg (by omega)]

private lemma lp_fwd_run {P : LogspaceProg} {K n : ℕ} {St : Type}
    (mkQ : St → LP_State P.numRegs P.numStates (lpMaxConst P) K)
    (endQ : St → LP_State P.numRegs P.numStates (lpMaxConst P) K)
    (fCell : LP_Cell P.numRegs → St → LP_Cell P.numRegs)
    (fState : LP_Cell P.numRegs → St → St)
    (hm : ∀ σ, mkQ σ ≠ .halt)
    (hstep : ∀ σ sym cell, lpStep P K (mkQ σ) sym cell =
      if cell.isEnd then (endQ (fState cell σ), .stay, fCell cell σ, .stay, none)
      else (mkQ (fState cell σ), .stay, fCell cell σ, .right, none))
    (W : ℕ) (scr scr' : ℕ → Bool)
    (hcellMeta : ∀ k cell σ, k < W → cell.scratch = scr k →
      (fCell cell σ).isInit = cell.isInit ∧
      (fCell cell σ).isStart = cell.isStart ∧
      (fCell cell σ).isEnd = cell.isEnd ∧
      ((fCell cell σ).scratch = scr' k))
    (inH : ℕ) (out : List Bool)
    (d : ℕ) (hd : d < W) (σ0 : St) (wt : ℕ → LP_Cell P.numRegs)
    (hwf : lpWellFormed W wt scr) :
    let pos := W - 1 - d
    let scrOut : ℕ → Bool := fun i => if pos ≤ i ∧ i < W then scr' i else scr i
    let cfg0 : LP_TMConfig P K :=
      { state := mkQ σ0, inputHead := inH, workHead := pos, workTape := wt, out := out }
    let res := lpFwdSim fCell fState W (d + 1) σ0 wt
    (Nat.iterate (lpTMStep P K n) (d + 1) cfg0) =
      { state := endQ res.1, inputHead := inH, workHead := W - 1, workTape := res.2, out := out } ∧
    lpWellFormed W res.2 scrOut ∧
    (∀ k < pos, res.2 k = wt k) ∧
    (∀ k, W ≤ k → res.2 k = wt k) ∧
    (∀ t ≤ d + 1, (Nat.iterate (lpTMStep P K n) t cfg0).workHead < W) := by
  suffices h : ∀ d < W, ∀ (scr : ℕ → Bool) (σ0 : St) (wt : ℕ → LP_Cell P.numRegs),
      lpWellFormed W wt scr →
      (∀ k cell σ, W - 1 - d ≤ k → k < W → cell.scratch = scr k →
        (fCell cell σ).isInit = cell.isInit ∧
        (fCell cell σ).isStart = cell.isStart ∧
        (fCell cell σ).isEnd = cell.isEnd ∧
        (fCell cell σ).scratch = scr' k) →
      let pos := W - 1 - d
      let scrOut : ℕ → Bool := fun i => if pos ≤ i ∧ i < W then scr' i else scr i
      let cfg0 : LP_TMConfig P K :=
        { state := mkQ σ0, inputHead := inH, workHead := pos, workTape := wt, out := out }
      let res := lpFwdSim fCell fState W (d + 1) σ0 wt
      (Nat.iterate (lpTMStep P K n) (d + 1) cfg0) =
        { state := endQ res.1, inputHead := inH, workHead := W - 1, workTape := res.2, out := out } ∧
      lpWellFormed W res.2 scrOut ∧
      (∀ k < pos, res.2 k = wt k) ∧
      (∀ k, W ≤ k → res.2 k = wt k) ∧
      (∀ t ≤ d + 1, (Nat.iterate (lpTMStep P K n) t cfg0).workHead < W) from
    h d hd scr σ0 wt hwf (fun k cell σ _ hk hcs => hcellMeta k cell σ hk hcs)
  intro d
  induction d with
  | zero =>
    intro hd scr σ0 wt hwf hcellMeta pos scrOut cfg0 res
    have hpos : pos = W - 1 := Nat.sub_zero (W - 1)
    have hpos_lt : pos < W := by omega
    have hend : (wt pos).isEnd = true := (hwf.2 pos hpos_lt).2.2.1.mpr hpos
    have h1 : lpTMStep P K n cfg0 =
        { state := endQ (fState (wt pos) σ0), inputHead := inH, workHead := W - 1,
          workTape := fun i => if i = pos then fCell (wt pos) σ0 else wt i, out := out } := by
      refine (lpTMStep_of P K n (mkQ σ0) (endQ (fState (wt pos) σ0)) inH pos wt out (hm σ0)
        .stay (fCell (wt pos) σ0) .stay none ?_).trans ?_
      · rw [hstep, if_pos hend]
      · simp [moveInputHead, moveWorkHead, hpos]
    have hwf' : lpWellFormed W (fun i => if i = pos then fCell (wt pos) σ0 else wt i) scrOut := by
      refine ⟨hwf.1, fun k hk => ?_⟩
      dsimp [scrOut]; split_ifs with hkpos hrange
      · subst hkpos
        have hok := hwf.2 pos hk
        have hm' := hcellMeta pos (wt pos) σ0 (by omega) hk hok.2.2.2
        exact ⟨hm'.1.trans hok.1, ⟨fun h => hok.2.1.mp (hm'.2.1 ▸ h), fun h => hm'.2.1.symm ▸ hok.2.1.mpr h⟩,
          ⟨fun h => hok.2.2.1.mp (hm'.2.2.1 ▸ h), fun h => hm'.2.2.1.symm ▸ hok.2.2.1.mpr h⟩,
          hm'.2.2.2⟩
      · omega
      · omega
      · exact hwf.2 k hk
    have hres_eq : res = (fState (wt pos) σ0, fun i => if i = pos then fCell (wt pos) σ0 else wt i) := by
      simp [res, lpFwdSim, pos]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.iterate_one, h1, hres_eq]
    · rw [hres_eq]; exact hwf'
    · intro k hk; rw [hres_eq]; dsimp; rw [if_neg (by omega)]
    · intro k hk; rw [hres_eq]; dsimp; rw [if_neg (by omega)]
    · intro t ht
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · exact hpos_lt
      · rw [Function.iterate_one, h1]; exact Nat.sub_lt hwf.1 Nat.zero_lt_one
  | succ d ih =>
    intro hd scr σ0 wt hwf hcellMeta pos scrOut cfg0 res
    have hd_lt : d < W := Nat.lt_of_succ_lt hd
    have hpos_lt : pos < W := by dsimp [pos]; omega
    have hne : (wt pos).isEnd = false := by
      by_contra h
      have := (hwf.2 pos hpos_lt).2.2.1.mp (Bool.eq_true_of_not_eq_false h)
      omega
    let wt1 := fun i => if i = pos then fCell (wt pos) σ0 else wt i
    let σ1 := fState (wt pos) σ0
    let scr1 : ℕ → Bool := fun i => if i = pos then scr' pos else scr i
    have hpos1 : pos + 1 = W - 1 - d := by dsimp [pos]; omega
    have h1 : lpTMStep P K n cfg0 =
        { state := mkQ σ1, inputHead := inH, workHead := W - 1 - d, workTape := wt1, out := out } := by
      refine (lpTMStep_of P K n (mkQ σ0) (mkQ σ1) inH pos wt out (hm σ0)
        .stay (fCell (wt pos) σ0) .right none ?_).trans ?_
      · rw [hstep, if_neg (by rw [hne]; exact Bool.false_ne_true)]
      · simp only [moveInputHead, moveWorkHead, hpos1]; rfl
    have hwf1 : lpWellFormed W wt1 scr1 := by
      refine ⟨hwf.1, fun k hk => ?_⟩
      dsimp [wt1, scr1]; split_ifs with hkpos
      · subst hkpos
        have hok := hwf.2 pos hk
        have hm' := hcellMeta pos (wt pos) σ0 (by omega) hk hok.2.2.2
        exact ⟨hm'.1.trans hok.1, ⟨fun h => hok.2.1.mp (hm'.2.1 ▸ h), fun h => hm'.2.1.symm ▸ hok.2.1.mpr h⟩,
          ⟨fun h => hok.2.2.1.mp (hm'.2.2.1 ▸ h), fun h => hm'.2.2.1.symm ▸ hok.2.2.1.mpr h⟩,
          hm'.2.2.2⟩
      · exact hwf.2 k hk
    have hcellMeta1 : ∀ k cell σ, W - 1 - d ≤ k → k < W → cell.scratch = scr1 k →
        (fCell cell σ).isInit = cell.isInit ∧ (fCell cell σ).isStart = cell.isStart ∧
        (fCell cell σ).isEnd = cell.isEnd ∧ (fCell cell σ).scratch = scr' k := by
      intro k cell σ hlo hk hcs
      have hne_pos : k ≠ pos := by omega
      dsimp [scr1] at hcs
      rw [if_neg hne_pos] at hcs
      exact hcellMeta k cell σ (by omega) hk hcs
    obtain ⟨hend, hwf_f, hlt_f, hge_f, hwh_f⟩ := ih hd_lt scr1 σ1 wt1 hwf1 hcellMeta1
    have hres : res = lpFwdSim fCell fState W (d + 1) σ1 wt1 := by
      simp [res, lpFwdSim, pos, σ1, wt1]
    have hscr_eq : (fun i => if W - 1 - d ≤ i ∧ i < W then scr' i else scr1 i) = scrOut := by
      ext i; dsimp [scr1, scrOut]
      by_cases hiW : i < W
      · by_cases hieq : i = pos
        · subst hieq
          simp [hiW, show ¬(W - 1 - d ≤ pos) by omega]
        · have hnot : ¬(pos ≤ i ∧ i < W) ↔ ¬(W - 1 - d ≤ i ∧ i < W) := by omega
          by_cases hle : W - 1 - d ≤ i
          · have hle' : pos ≤ i := by omega
            simp [hiW, hle, hle']
          · have hle' : ¬(pos ≤ i) := by omega
            simp [hiW, hle, hle', hieq]
      · have hne : i ≠ pos := by omega
        simp [hiW, hne]
    rw [hscr_eq] at hwf_f
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, h1]
      simpa [hres] using hend
    · simpa [hres] using hwf_f
    · intro k hk
      rw [hres, hlt_f k (by omega)]
      dsimp [wt1]; rw [if_neg (by omega)]
    · intro k hk
      rw [hres, hge_f k hk]
      dsimp [wt1]; rw [if_neg (by omega)]
    · intro t ht
      cases t with
      | zero => exact hpos_lt
      | succ t' =>
        rw [Function.iterate_succ_apply, h1]
        exact hwh_f t' (by omega)

private def lpBwdSim {R : ℕ} {St : Type} (gCell : LP_Cell R → St → LP_Cell R)
    (gState : LP_Cell R → St → St) :
    ℕ → St → (ℕ → LP_Cell R) → St × (ℕ → LP_Cell R)
  | 0, σ, wt =>
    let c := wt 0
    (gState c σ, fun i => if i = 0 then gCell c σ else wt i)
  | pos + 1, σ, wt =>
    let c := wt (pos + 1)
    lpBwdSim gCell gState pos (gState c σ) (fun i => if i = pos + 1 then gCell c σ else wt i)

private lemma lpBwdSim_pres_after {R : ℕ} {St : Type}
    (gCell : LP_Cell R → St → LP_Cell R) (gState : LP_Cell R → St → St)
    (pos : ℕ) (σ : St) (wt : ℕ → LP_Cell R) (i : ℕ) (hi : pos < i) :
    (lpBwdSim gCell gState pos σ wt).2 i = wt i := by
  induction pos generalizing σ wt with
  | zero =>
    simp only [lpBwdSim]
    rw [if_neg (by omega)]
  | succ p ih =>
    simp only [lpBwdSim]
    rw [ih _ _ (by omega)]
    rw [if_neg (by omega)]

private lemma lp_bwd_run {P : LogspaceProg} {K n : ℕ} {St : Type}
    (mkQ : St → LP_State P.numRegs P.numStates (lpMaxConst P) K)
    (endQ : St → LP_State P.numRegs P.numStates (lpMaxConst P) K)
    (gCell : LP_Cell P.numRegs → St → LP_Cell P.numRegs)
    (gState : LP_Cell P.numRegs → St → St)
    (hm : ∀ σ, mkQ σ ≠ .halt)
    (hstep : ∀ σ sym cell, lpStep P K (mkQ σ) sym cell =
      if cell.isStart then (endQ (gState cell σ), .stay, gCell cell σ, .stay, none)
      else (mkQ (gState cell σ), .stay, gCell cell σ, .left, none))
    (hcellMeta : ∀ cell σ,
      (gCell cell σ).isInit = cell.isInit ∧
      (gCell cell σ).isStart = cell.isStart ∧
      (gCell cell σ).isEnd = cell.isEnd ∧
      (gCell cell σ).scratch = cell.scratch)
    (W : ℕ) (scr : ℕ → Bool)
    (inH : ℕ) (out : List Bool)
    (pos : ℕ) (hpos : pos < W) (σ0 : St) (wt : ℕ → LP_Cell P.numRegs)
    (hwf : lpWellFormed W wt scr) :
    let cfg0 : LP_TMConfig P K :=
      { state := mkQ σ0, inputHead := inH, workHead := pos, workTape := wt, out := out }
    let res := lpBwdSim gCell gState pos σ0 wt
    (Nat.iterate (lpTMStep P K n) (pos + 1) cfg0) =
      { state := endQ res.1, inputHead := inH, workHead := 0, workTape := res.2, out := out } ∧
    lpWellFormed W res.2 scr ∧
    (∀ k, pos < k → res.2 k = wt k) ∧
    (∀ t ≤ pos + 1, (Nat.iterate (lpTMStep P K n) t cfg0).workHead < W) := by
  induction pos generalizing σ0 wt with
  | zero =>
    intro cfg0 res
    have h0 : (wt 0).isStart = true := (hwf.2 0 hpos).2.1.mpr rfl
    have h1 : lpTMStep P K n cfg0 =
        { state := endQ (gState (wt 0) σ0), inputHead := inH, workHead := 0,
          workTape := fun i => if i = 0 then gCell (wt 0) σ0 else wt i, out := out } := by
      refine (lpTMStep_of P K n (mkQ σ0) (endQ (gState (wt 0) σ0)) inH 0 wt out (hm σ0)
        .stay (gCell (wt 0) σ0) .stay none ?_).trans ?_
      · rw [hstep, if_pos h0]
      · simp [moveInputHead, moveWorkHead]
    have hwf' : lpWellFormed W (fun i => if i = 0 then gCell (wt 0) σ0 else wt i) scr := by
      refine ⟨hwf.1, fun k hk => ?_⟩
      dsimp only; split_ifs with hk0
      · subst hk0
        have hm' := hcellMeta (wt 0) σ0
        have hok := hwf.2 0 hk
        exact ⟨hm'.1.trans hok.1, ⟨fun h => hok.2.1.mp (hm'.2.1 ▸ h), fun h => hm'.2.1.symm ▸ hok.2.1.mpr h⟩,
          ⟨fun h => hok.2.2.1.mp (hm'.2.2.1 ▸ h), fun h => hm'.2.2.1.symm ▸ hok.2.2.1.mpr h⟩,
          hm'.2.2.2.trans hok.2.2.2⟩
      · exact hwf.2 k hk
    have hres_eq : res = (gState (wt 0) σ0, fun i => if i = 0 then gCell (wt 0) σ0 else wt i) := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Function.iterate_one, h1, hres_eq]
    · rw [hres_eq]; exact hwf'
    · intro k hk; rw [hres_eq]; dsimp; rw [if_neg (by omega)]
    · intro t ht
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · exact hpos
      · rw [Function.iterate_one, h1]; exact hwf.1
  | succ p ih =>
    intro cfg0 res
    have hp_lt : p < W := Nat.lt_of_succ_lt hpos
    have hns : (wt (p + 1)).isStart = false := by
      by_contra h
      have hs := (hwf.2 (p + 1) hpos).2.1.mp (Bool.eq_true_of_not_eq_false h)
      omega
    let wt1 := fun i => if i = p + 1 then gCell (wt (p + 1)) σ0 else wt i
    let σ1 := gState (wt (p + 1)) σ0
    have h1 : lpTMStep P K n cfg0 =
        { state := mkQ σ1, inputHead := inH, workHead := p, workTape := wt1, out := out } := by
      refine (lpTMStep_of P K n (mkQ σ0) (mkQ σ1) inH (p + 1) wt out (hm σ0)
        .stay (gCell (wt (p + 1)) σ0) .left none ?_).trans ?_
      · rw [hstep, if_neg (by rw [hns]; exact Bool.false_ne_true)]
      · simp [moveInputHead, moveWorkHead, wt1, σ1]
    have hwf1 : lpWellFormed W wt1 scr := by
      refine ⟨hwf.1, fun k hk => ?_⟩
      dsimp [wt1]; split_ifs with hkpos
      · subst hkpos
        have hm' := hcellMeta (wt (p + 1)) σ0
        have hok := hwf.2 (p + 1) hk
        exact ⟨hm'.1.trans hok.1, ⟨fun h => hok.2.1.mp (hm'.2.1 ▸ h), fun h => hm'.2.1.symm ▸ hok.2.1.mpr h⟩,
          ⟨fun h => hok.2.2.1.mp (hm'.2.2.1 ▸ h), fun h => hm'.2.2.1.symm ▸ hok.2.2.1.mpr h⟩,
          hm'.2.2.2.trans hok.2.2.2⟩
      · exact hwf.2 k hk
    obtain ⟨hend, hwf_f, hgt_f, hwh_f⟩ := ih hp_lt σ1 wt1 hwf1
    have hres : res = lpBwdSim gCell gState p σ1 wt1 := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, h1]
      simpa [hres] using hend
    · simpa [hres] using hwf_f
    · intro k hk
      rw [hres, hgt_f k (by omega)]
      dsimp [wt1]; rw [if_neg (by omega)]
    · intro t ht
      cases t with
      | zero => exact hpos
      | succ t' =>
        rw [Function.iterate_succ_apply, h1]
        exact hwh_f t' (by omega)

private lemma lp_seekEnd_run {P : LogspaceProg} {K n : ℕ}
    (mkQ endQ : LP_State P.numRegs P.numStates (lpMaxConst P) K)
    (hm : mkQ ≠ .halt)
    (hstep : ∀ sym cell, lpStep P K mkQ sym cell =
      if cell.isEnd then (endQ, .stay, cell, .stay, none)
      else (mkQ, .stay, cell, .right, none))
    (W : ℕ) (scr : ℕ → Bool) (inH : ℕ) (out : List Bool)
    (pos : ℕ) (hpos : pos < W) (wt : ℕ → LP_Cell P.numRegs) (hwf : lpWellFormed W wt scr) :
    let cfg0 : LP_TMConfig P K :=
      { state := mkQ, inputHead := inH, workHead := pos, workTape := wt, out := out }
    (Nat.iterate (lpTMStep P K n) (W - pos) cfg0) =
      { state := endQ, inputHead := inH, workHead := W - 1, workTape := wt, out := out } ∧
    ∀ t ≤ W - pos, (Nat.iterate (lpTMStep P K n) t cfg0).workHead < W := by
  have hsub : ∃ d, d < W ∧ pos = W - 1 - d := ⟨W - 1 - pos, by omega, by omega⟩
  rcases hsub with ⟨d, hd, rfl⟩
  have hlen : W - (W - 1 - d) = d + 1 := by omega
  rw [hlen]
  have hres := lp_fwd_run (P := P) (K := K) (n := n) (fun _ : Unit => mkQ) (fun _ : Unit => endQ)
    (fun c _ => c) (fun _ _ => ()) (fun _ => hm) (fun _ sym cell => hstep sym cell)
    W scr scr (fun _ _ _ _ hcs => ⟨rfl, rfl, rfl, hcs⟩) inH out d hd () wt hwf
  have hsim : ∀ m wt', (lpFwdSim (fun c _ => c) (fun (_ : LP_Cell P.numRegs) (_ : Unit) => ()) W m () wt').2 = wt' := by
    intro m
    induction m with
    | zero => intro wt'; rfl
    | succ m ihm =>
      intro wt'
      simp only [lpFwdSim]
      rw [ihm, fun_ite_self_eq]
  refine ⟨?_, hres.2.2.2.2⟩
  simpa [hsim] using hres.1

private lemma lp_add_cell_id (a b c : Bool) (k : ℕ) :
    (if xor (xor a b) c then 2 ^ k else 0) +
      (if (a && b) || (c && (a || b)) then 2 ^ (k + 1) else 0) =
    (if a then 2 ^ k else 0) + (if b then 2 ^ k else 0) + (if c then 2 ^ k else 0) := by
  cases a <;> cases b <;> cases c <;> (simp [pow_succ, mul_two]; try ring)

private lemma lp_sub_cell_id (a b c : Bool) (k : ℕ) :
    (if a then 2 ^ k else 0) +
      (if (!a && (b || c)) || (b && c) then 2 ^ (k + 1) else 0) =
    (if xor (xor a b) c then 2 ^ k else 0) +
      (if b then 2 ^ k else 0) + (if c then 2 ^ k else 0) := by
  cases a <;> cases b <;> cases c <;> (simp [pow_succ, mul_two]; try ring)

private lemma lp_shl1_cell_id (a c : Bool) (k : ℕ) :
    (if c then 2 ^ k else 0) + (if a then 2 ^ (k + 1) else 0) =
    2 * (if a then 2 ^ k else 0) + (if c then 2 ^ k else 0) := by
  cases a <;> cases c <;> simp [pow_succ, mul_two] <;> ring

private lemma lp_fwd_add_invariant {R : ℕ} (dst src : Fin R) (W : ℕ)
    (d : ℕ) (hd : d ≤ W) (c0 : Bool) (wt : ℕ → LP_Cell R) :
    let fCell : LP_Cell R → Bool → LP_Cell R := fun cell carry =>
      let a := cell.bits dst
      let b := cell.bits src
      let sumBit := xor (xor a b) carry
      { cell with bits := fun k => if k = dst then sumBit else cell.bits k }
    let fState : LP_Cell R → Bool → Bool := fun cell carry =>
      let a := cell.bits dst
      let b := cell.bits src
      (a && b) || (carry && (a || b))
    let k := W - d
    let res := lpFwdSim fCell fState W d c0 wt
    (∀ i, k ≤ i → i < W →
      ∀ r ≠ dst, (res.2 i).bits r = (wt i).bits r) ∧
    lpTapeValRange res.2 k W dst + (if res.1 then 2 ^ W else 0) =
      lpTapeValRange wt k W dst + lpTapeValRange wt k W src + (if c0 then 2 ^ k else 0) := by
  induction d generalizing c0 wt with
  | zero =>
    intro fCell fState k res
    have hk : k = W := Nat.sub_zero W
    simp only [res, lpFwdSim, hk, lpTapeValRange_empty, zero_add]
    refine ⟨fun i hi1 hi2 => by omega, by cases c0 <;> simp⟩
  | succ d ih =>
    intro fCell fState k res
    have hk : k < W := by dsimp [k]; omega
    have hk1 : W - 1 - d = k := by dsimp [k]; omega
    have hk_succ : W - d = k + 1 := by dsimp [k]; omega
    let wt1 := fun i => if i = k then fCell (wt k) c0 else wt i
    let c1 := fState (wt k) c0
    have hres : res = lpFwdSim fCell fState W d c1 wt1 := by
      simp [res, lpFwdSim, hk1, wt1, c1]
    obtain ⟨hpres, hsum⟩ := ih (Nat.le_of_lt hd) c1 wt1
    rw [hk_succ] at hpres hsum
    have hdst_eq : lpTapeValRange wt1 (k + 1) W dst = lpTapeValRange wt (k + 1) W dst :=
      lpTapeValRange_congr fun i hi1 _ => by dsimp [wt1]; rw [if_neg (by omega)]
    have hsrc_eq : lpTapeValRange wt1 (k + 1) W src = lpTapeValRange wt (k + 1) W src :=
      lpTapeValRange_congr fun i hi1 _ => by dsimp [wt1]; rw [if_neg (by omega)]
    have hres_at_k : res.2 k = fCell (wt k) c0 := by
      rw [hres, lpFwdSim_pres_before fCell fState W d (Nat.le_of_lt hd) c1 wt1 k (by omega)]
      simp [wt1]
    refine ⟨fun i hi1 hi2 r hr => ?_, ?_⟩
    · rcases eq_or_lt_of_le hi1 with rfl | hlt
      · rw [hres_at_k]; simp [fCell, hr]
      · rw [hres, hpres i hlt hi2 r hr]
        dsimp [wt1]; rw [if_neg (by omega)]
    · rw [lpTapeValRange_succ_left res.2 hk, lpTapeValRange_succ_left wt hk, lpTapeValRange_succ_left wt hk]
      have hres_k : (res.2 k).bits dst = xor (xor ((wt k).bits dst) ((wt k).bits src)) c0 := by
        rw [hres_at_k]; simp [fCell]
      have hsum' := hsum
      rw [hdst_eq, hsrc_eq, ← hres] at hsum'
      rw [hres_k]
      have hcell_id := lp_add_cell_id ((wt k).bits dst) ((wt k).bits src) c0 k
      dsimp [c1, fState] at hsum'
      linarith

private lemma lp_fwd_sub_invariant {R : ℕ} (dst src : Fin R) (W : ℕ)
    (d : ℕ) (hd : d ≤ W) (b0 : Bool) (wt : ℕ → LP_Cell R) :
    let fCell : LP_Cell R → Bool → LP_Cell R := fun cell borrow =>
      let a := cell.bits dst
      let b := cell.bits src
      let diffBit := xor (xor a b) borrow
      { cell with bits := fun k => if k = dst then diffBit else cell.bits k }
    let fState : LP_Cell R → Bool → Bool := fun cell borrow =>
      let a := cell.bits dst
      let b := cell.bits src
      (!a && (b || borrow)) || (b && borrow)
    let k := W - d
    let res := lpFwdSim fCell fState W d b0 wt
    (∀ i, k ≤ i → i < W →
      ∀ r ≠ dst, (res.2 i).bits r = (wt i).bits r) ∧
    lpTapeValRange wt k W dst + (if res.1 then 2 ^ W else 0) =
      lpTapeValRange res.2 k W dst + lpTapeValRange wt k W src + (if b0 then 2 ^ k else 0) := by
  induction d generalizing b0 wt with
  | zero =>
    intro fCell fState k res
    have hk : k = W := Nat.sub_zero W
    simp only [res, lpFwdSim, hk, lpTapeValRange_empty, zero_add]
    refine ⟨fun i hi1 hi2 => by omega, by cases b0 <;> simp⟩
  | succ d ih =>
    intro fCell fState k res
    have hk : k < W := by dsimp [k]; omega
    have hk1 : W - 1 - d = k := by dsimp [k]; omega
    have hk_succ : W - d = k + 1 := by dsimp [k]; omega
    let wt1 := fun i => if i = k then fCell (wt k) b0 else wt i
    let b1 := fState (wt k) b0
    have hres : res = lpFwdSim fCell fState W d b1 wt1 := by
      simp [res, lpFwdSim, hk1, wt1, b1]
    obtain ⟨hpres, hsum⟩ := ih (Nat.le_of_lt hd) b1 wt1
    rw [hk_succ] at hpres hsum
    have hdst_eq : lpTapeValRange wt1 (k + 1) W dst = lpTapeValRange wt (k + 1) W dst :=
      lpTapeValRange_congr fun i hi1 _ => by dsimp [wt1]; rw [if_neg (by omega)]
    have hsrc_eq : lpTapeValRange wt1 (k + 1) W src = lpTapeValRange wt (k + 1) W src :=
      lpTapeValRange_congr fun i hi1 _ => by dsimp [wt1]; rw [if_neg (by omega)]
    have hres_at_k : res.2 k = fCell (wt k) b0 := by
      rw [hres, lpFwdSim_pres_before fCell fState W d (Nat.le_of_lt hd) b1 wt1 k (by omega)]
      simp [wt1]
    refine ⟨fun i hi1 hi2 r hr => ?_, ?_⟩
    · rcases eq_or_lt_of_le hi1 with rfl | hlt
      · rw [hres_at_k]; simp [fCell, hr]
      · rw [hres, hpres i hlt hi2 r hr]
        dsimp [wt1]; rw [if_neg (by omega)]
    · rw [lpTapeValRange_succ_left res.2 hk, lpTapeValRange_succ_left wt hk, lpTapeValRange_succ_left wt hk]
      have hres_k : (res.2 k).bits dst = xor (xor ((wt k).bits dst) ((wt k).bits src)) b0 := by
        rw [hres_at_k]; simp [fCell]
      have hsum' := hsum
      rw [hdst_eq, hsrc_eq, ← hres] at hsum'
      rw [hres_k]
      have hcell_id := lp_sub_cell_id ((wt k).bits dst) ((wt k).bits src) b0 k
      change _ + (if b1 then 2 ^ (k + 1) else 0) = _ at hcell_id
      linarith

private lemma lp_fwd_shl1_invariant {R : ℕ} (r : Fin R) (W : ℕ)
    (d : ℕ) (hd : d ≤ W) (c0 : Bool) (wt : ℕ → LP_Cell R) :
    let fCell : LP_Cell R → Bool → LP_Cell R := fun cell carry =>
      { cell with bits := fun k => if k = r then carry else cell.bits k }
    let fState : LP_Cell R → Bool → Bool := fun cell _ => cell.bits r
    let k := W - d
    let res := lpFwdSim fCell fState W d c0 wt
    (∀ i, k ≤ i → i < W → ∀ r' ≠ r, (res.2 i).bits r' = (wt i).bits r') ∧
    lpTapeValRange res.2 k W r + (if res.1 then 2 ^ W else 0) =
      2 * lpTapeValRange wt k W r + (if c0 then 2 ^ k else 0) := by
  induction d generalizing c0 wt with
  | zero =>
    intro fCell fState k res
    have hk : k = W := Nat.sub_zero W
    simp only [res, lpFwdSim, hk, lpTapeValRange_empty, mul_zero, zero_add]
    refine ⟨fun i hi1 hi2 => by omega, by cases c0 <;> simp⟩
  | succ d ih =>
    intro fCell fState k res
    have hk : k < W := by dsimp [k]; omega
    have hk1 : W - 1 - d = k := by dsimp [k]; omega
    have hk_succ : W - d = k + 1 := by dsimp [k]; omega
    let wt1 := fun i => if i = k then fCell (wt k) c0 else wt i
    let c1 := (wt k).bits r
    have hres : res = lpFwdSim fCell fState W d c1 wt1 := by
      simp [res, lpFwdSim, hk1, wt1, c1, fState]
    obtain ⟨hpres, hsum⟩ := ih (Nat.le_of_lt hd) c1 wt1
    rw [hk_succ] at hpres hsum
    have hr_eq : lpTapeValRange wt1 (k + 1) W r = lpTapeValRange wt (k + 1) W r :=
      lpTapeValRange_congr fun i hi1 _ => by dsimp [wt1]; rw [if_neg (by omega)]
    have hres_at_k : res.2 k = fCell (wt k) c0 := by
      rw [hres, lpFwdSim_pres_before fCell fState W d (Nat.le_of_lt hd) c1 wt1 k (by omega)]
      simp [wt1]
    refine ⟨fun i hi1 hi2 r' hr' => ?_, ?_⟩
    · rcases eq_or_lt_of_le hi1 with rfl | hlt
      · rw [hres_at_k]; simp [fCell, hr']
      · rw [hres, hpres i hlt hi2 r' hr']
        dsimp [wt1]; rw [if_neg (by omega)]
    · rw [lpTapeValRange_succ_left res.2 hk, lpTapeValRange_succ_left wt hk]
      have hres_k : (res.2 k).bits r = c0 := by
        rw [hres_at_k]; simp [fCell]
      have hsum' := hsum
      rw [hr_eq, ← hres] at hsum'
      rw [hres_k]
      have hcell_id := lp_shl1_cell_id ((wt k).bits r) c0 k
      change _ + (if c1 then 2 ^ (k + 1) else 0) = _ at hcell_id
      linarith

private lemma lp_bwd_shr1_invariant {R : ℕ} (r : Fin R) (pos : ℕ) (c0 : Bool) (wt : ℕ → LP_Cell R) :
    let gCell : LP_Cell R → Bool → LP_Cell R := fun cell carry =>
      { cell with bits := fun k => if k = r then carry else cell.bits k }
    let gState : LP_Cell R → Bool → Bool := fun cell _ => cell.bits r
    let res := lpBwdSim gCell gState pos c0 wt
    (∀ i ≤ pos, ∀ r' ≠ r, (res.2 i).bits r' = (wt i).bits r') ∧
    lpTapeVal wt (pos + 1) r + (if c0 then 2 ^ (pos + 1) else 0) =
      2 * lpTapeVal res.2 (pos + 1) r + (if res.1 then 1 else 0) := by
  induction pos generalizing c0 wt with
  | zero =>
    intro gCell gState res
    refine ⟨fun i hi r' hr' => ?_, ?_⟩
    · have hi0 : i = 0 := by omega
      subst hi0; simp [res, lpBwdSim, gCell, hr']
    · simp only [res, lpBwdSim, gCell, gState, lpTapeVal_succ, lpTapeVal_zero, zero_add]
      cases (wt 0).bits r <;> cases c0 <;> simp
  | succ p ih =>
    intro gCell gState res
    let wt1 := fun i => if i = p + 1 then gCell (wt (p + 1)) c0 else wt i
    let c1 := (wt (p + 1)).bits r
    have hres : res = lpBwdSim gCell gState p c1 wt1 := rfl
    obtain ⟨hpres, hsum⟩ := ih c1 wt1
    have hlt_wt1 : lpTapeVal wt1 (p + 1) r = lpTapeVal wt (p + 1) r :=
      lpTapeVal_congr fun i hi => by dsimp [wt1]; rw [if_neg (by omega)]
    have hres_at_top : res.2 (p + 1) = gCell (wt (p + 1)) c0 := by
      rw [hres, lpBwdSim_pres_after gCell gState p c1 wt1 (p + 1) (Nat.lt_succ_self p)]
      simp [wt1]
    have hres_top : (res.2 (p + 1)).bits r = c0 := by
      rw [hres_at_top]; simp [gCell]
    refine ⟨fun i hi r' hr' => ?_, ?_⟩
    · rcases eq_or_lt_of_le hi with rfl | hlt
      · rw [hres_at_top]; simp [gCell, hr']
      · rw [hres, hpres i (Nat.lt_succ_iff.mp hlt) r' hr']
        dsimp [wt1]; rw [if_neg (by omega)]
    · rw [lpTapeVal_succ wt (p + 1) r, lpTapeVal_succ res.2 (p + 1) r, hres_top]
      have hres_lo : lpTapeVal res.2 (p + 1) r = lpTapeVal (lpBwdSim gCell gState p c1 wt1).2 (p + 1) r := rfl
      have hres_st : res.1 = (lpBwdSim gCell gState p c1 wt1).1 := rfl
      rw [hres_lo, hres_st]
      have hsum' := hsum
      rw [hlt_wt1] at hsum'
      have h1 : lpTapeVal wt (p + 1) r + (if (wt (p + 1)).bits r then 2 ^ (p + 1) else 0) +
          (if c0 then 2 ^ (p + 1 + 1) else 0) =
          (lpTapeVal wt (p + 1) r + (if c1 then 2 ^ (p + 1) else 0)) + (if c0 then 2 ^ (p + 1 + 1) else 0) := rfl
      rw [h1, hsum']
      cases c0 <;> simp [pow_succ, mul_two] <;> ring

private lemma lp_fwd_loadConst_invariant {R : ℕ} (r : Fin R) (W maxC : ℕ)
    (d : ℕ) (hd : d ≤ W) (v0 : Fin (maxC + 1)) (wt : ℕ → LP_Cell R) :
    let fCell : LP_Cell R → Fin (maxC + 1) → LP_Cell R := fun cell v =>
      { cell with bits := fun k => if k = r then decide (v.1 % 2 = 1) else cell.bits k }
    let fState : LP_Cell R → Fin (maxC + 1) → Fin (maxC + 1) := fun _ v =>
      ⟨v.1 / 2, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) v.2⟩
    let k := W - d
    let res := lpFwdSim fCell fState W d v0 wt
    (∀ i, k ≤ i → i < W → ∀ r' ≠ r, (res.2 i).bits r' = (wt i).bits r') ∧
    lpTapeValRange res.2 k W r + 2 ^ W * res.1.1 = 2 ^ k * v0.1 := by
  induction d generalizing v0 wt with
  | zero =>
    intro fCell fState k res
    refine ⟨fun i hi1 hi2 => by dsimp [k] at hi1; omega, ?_⟩
    dsimp [res, lpFwdSim, k]
    rw [lpTapeValRange_empty, zero_add]
  | succ d ih =>
    intro fCell fState k res
    have hk : k < W := by dsimp [k]; omega
    have hk1 : W - 1 - d = k := by dsimp [k]; omega
    have hk_succ : W - d = k + 1 := by dsimp [k]; omega
    let wt1 := fun i => if i = k then fCell (wt k) v0 else wt i
    let v1 : Fin (maxC + 1) := ⟨v0.1 / 2, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) v0.2⟩
    have hres : res = lpFwdSim fCell fState W d v1 wt1 := by
      simp [res, lpFwdSim, hk1, wt1, v1, fState]
    obtain ⟨hpres, hsum⟩ := ih (Nat.le_of_lt hd) v1 wt1
    rw [hk_succ] at hpres hsum
    have hres_at_k : res.2 k = fCell (wt k) v0 := by
      rw [hres, lpFwdSim_pres_before fCell fState W d (Nat.le_of_lt hd) v1 wt1 k (by omega)]
      simp [wt1]
    refine ⟨fun i hi1 hi2 r' hr' => ?_, ?_⟩
    · rcases eq_or_lt_of_le hi1 with rfl | hlt
      · rw [hres_at_k]; simp [fCell, hr']
      · rw [hres, hpres i hlt hi2 r' hr']
        dsimp [wt1]; rw [if_neg (by omega)]
    · rw [lpTapeValRange_succ_left res.2 hk]
      have hres_k : (res.2 k).bits r = decide (v0.1 % 2 = 1) := by
        rw [hres_at_k]; simp [fCell]
      have hsum' := hsum
      rw [← hres] at hsum'
      rw [hres_k, add_assoc, hsum']
      have hv_eq : (if decide (v0.1 % 2 = 1) = true then 2 ^ k else 0) + 2 ^ (k + 1) * (v0.1 / 2) =
          2 ^ k * v0.1 := by
        have hdiv := Nat.div_add_mod v0.1 2
        rcases Nat.mod_two_eq_zero_or_one v0.1 with h0 | h1
        · rw [h0] at hdiv ⊢
          have hdec0 : decide (0 = 1) = false := by decide
          rw [hdec0, if_neg Bool.false_ne_true, zero_add]
          rw [add_zero] at hdiv
          conv_rhs => rw [← hdiv]
          rw [pow_succ]; ring
        · rw [h1] at hdiv ⊢
          have hdec1 : decide (1 = 1) = true := rfl
          rw [hdec1, if_pos rfl]
          conv_rhs => rw [← hdiv]
          rw [pow_succ]; ring
      simpa [v1] using hv_eq

private lemma lp_fwd_copy_invariant {R : ℕ} (dst src : Fin R) (W : ℕ)
    (d : ℕ) (hd : d ≤ W) (wt : ℕ → LP_Cell R) :
    let fCell : LP_Cell R → Unit → LP_Cell R := fun cell _ =>
      { cell with bits := fun k => if k = dst then cell.bits src else cell.bits k }
    let fState : LP_Cell R → Unit → Unit := fun _ _ => ()
    let k := W - d
    let res := lpFwdSim fCell fState W d () wt
    (∀ i, k ≤ i → i < W → ∀ r' ≠ dst, (res.2 i).bits r' = (wt i).bits r') ∧
    lpTapeValRange res.2 k W dst = lpTapeValRange wt k W src := by
  induction d generalizing wt with
  | zero =>
    intro fCell fState k res
    refine ⟨fun i hi1 hi2 => by dsimp [k] at hi1; omega, ?_⟩
    dsimp [res, lpFwdSim, k]
    rw [lpTapeValRange_empty, lpTapeValRange_empty]
  | succ d ih =>
    intro fCell fState k res
    have hk : k < W := by dsimp [k]; omega
    have hk1 : W - 1 - d = k := by dsimp [k]; omega
    have hk_succ : W - d = k + 1 := by dsimp [k]; omega
    let wt1 := fun i => if i = k then fCell (wt k) () else wt i
    have hres : res = lpFwdSim fCell fState W d () wt1 := by
      simp [res, lpFwdSim, hk1, wt1, fState]
    obtain ⟨hpres, hsum⟩ := ih (Nat.le_of_lt hd) wt1
    rw [hk_succ] at hpres hsum
    have hsrc_eq : lpTapeValRange wt1 (k + 1) W src = lpTapeValRange wt (k + 1) W src :=
      lpTapeValRange_congr fun i hi1 _ => by dsimp [wt1]; rw [if_neg (by omega)]
    have hres_at_k : res.2 k = fCell (wt k) () := by
      rw [hres, lpFwdSim_pres_before fCell fState W d (Nat.le_of_lt hd) () wt1 k (by omega)]
      simp [wt1]
    refine ⟨fun i hi1 hi2 r' hr' => ?_, ?_⟩
    · rcases eq_or_lt_of_le hi1 with rfl | hlt
      · rw [hres_at_k]; simp [fCell, hr']
      · rw [hres, hpres i hlt hi2 r' hr']
        dsimp [wt1]; rw [if_neg (by omega)]
    · rw [lpTapeValRange_succ_left res.2 hk, lpTapeValRange_succ_left wt hk]
      have hres_k : (res.2 k).bits dst = (wt k).bits src := by
        rw [hres_at_k]; simp [fCell]
      have hsum' := hsum
      rw [← hres] at hsum'
      rw [hres_k, hsum', hsrc_eq]

private lemma lp_bwd_clear_invariant {R : ℕ} (dst : Fin R) (pos : ℕ) (wt : ℕ → LP_Cell R) :
    let gCell : LP_Cell R → Unit → LP_Cell R := fun cell _ =>
      { cell with bits := fun k => if k = dst then false else cell.bits k }
    let gState : LP_Cell R → Unit → Unit := fun _ _ => ()
    let res := lpBwdSim gCell gState pos () wt
    (∀ i ≤ pos, ∀ r' ≠ dst, (res.2 i).bits r' = (wt i).bits r') ∧
    lpTapeVal res.2 (pos + 1) dst = 0 := by
  induction pos generalizing wt with
  | zero =>
    intro gCell gState res
    refine ⟨fun i hi r' hr' => ?_, ?_⟩
    · have hi0 : i = 0 := by omega
      subst hi0; dsimp [res, lpBwdSim, gCell]; simp [hr']
    · dsimp [res, lpBwdSim, gCell]; simp [lpTapeVal]
  | succ p ih =>
    intro gCell gState res
    let wt1 := fun i => if i = p + 1 then gCell (wt (p + 1)) () else wt i
    have hres : res = lpBwdSim gCell gState p () wt1 := rfl
    obtain ⟨hpres, hsum⟩ := ih wt1
    have hres_at_top : res.2 (p + 1) = gCell (wt (p + 1)) () := by
      rw [hres, lpBwdSim_pres_after gCell gState p () wt1 (p + 1) (Nat.lt_succ_self p)]
      simp [wt1]
    have hres_top : (res.2 (p + 1)).bits dst = false := by
      rw [hres_at_top]; simp [gCell]
    refine ⟨fun i hi r' hr' => ?_, ?_⟩
    · rcases eq_or_lt_of_le hi with rfl | hlt
      · rw [hres_at_top]; simp [gCell, hr']
      · rw [hres, hpres i (Nat.lt_succ_iff.mp hlt) r' hr']
        dsimp [wt1]; rw [if_neg (by omega)]
    · rw [lpTapeVal_succ res.2 (p + 1) dst, hres_top, if_neg Bool.false_ne_true, add_zero]
      exact hsum

private lemma lp_fwd_zero_invariant {R : ℕ} (r : Fin R) (W : ℕ)
    (d : ℕ) (hd : d ≤ W) (az0 : Bool) (wt : ℕ → LP_Cell R) :
    let fCell : LP_Cell R → Bool → LP_Cell R := fun cell _ => cell
    let fState : LP_Cell R → Bool → Bool := fun cell az => az && !(cell.bits r)
    let k := W - d
    let res := lpFwdSim fCell fState W d az0 wt
    res.2 = wt ∧ (res.1 = true ↔ az0 = true ∧ lpTapeValRange wt k W r = 0) := by
  induction d generalizing az0 wt with
  | zero =>
    intro fCell fState k res
    dsimp [res, lpFwdSim, k]
    rw [lpTapeValRange_empty]
    simp
  | succ d ih =>
    intro fCell fState k res
    have hk : k < W := by dsimp [k]; omega
    have hk1 : W - 1 - d = k := by dsimp [k]; omega
    have hk_succ : W - d = k + 1 := by dsimp [k]; omega
    have hwt1 : (fun i => if i = k then wt k else wt i) = wt := fun_ite_self_eq k wt
    let az1 := az0 && !(wt k).bits r
    have hres : res = lpFwdSim fCell fState W d az1 wt := by
      simp [res, lpFwdSim, hk1, az1, fCell, fState, hwt1]
    obtain ⟨hwt_eq, haz⟩ := ih (Nat.le_of_lt hd) az1 wt
    rw [hk_succ] at haz
    rw [hres, hwt_eq]
    refine ⟨rfl, ?_⟩
    rw [haz, lpTapeValRange_succ_left wt hk]
    cases az0 <;> cases hbit : (wt k).bits r <;> simp [az1, hbit]

private lemma lp_scanInc_run {P : LogspaceProg} {K n : ℕ}
    (W : ℕ) (wt : ℕ → LP_Cell P.numRegs) (hwf : lpWellFormed W wt (fun _ => false))
    (inH : ℕ) (out : List Bool) (pos : ℕ) (hpos : pos < W) :
    let r0 : Fin P.numRegs := ⟨0, NeZero.pos P.numRegs⟩
    let cfg0 : LP_TMConfig P K :=
      { state := .scanInc, inputHead := inH, workHead := pos, workTape := wt, out := out }
    ∃ T W' wt',
      1 ≤ T ∧
      Nat.iterate (lpTMStep P K n) T cfg0 =
        { state := .scanCheck, inputHead := moveInputHead n inH .right, workHead := 0,
          workTape := wt', out := out } ∧
      lpWellFormed W' wt' (fun _ => false) ∧
      lpTapeVal wt' W' r0 = lpTapeVal wt W r0 + 2 ^ pos ∧
      (∀ r ≠ r0, lpTapeVal wt' W' r = lpTapeVal wt W r) ∧
      (W' = W ∨ (W' = W + 1 ∧ 2 ^ W ≤ lpTapeVal wt' W' r0)) ∧
      ∀ t ≤ T, (Nat.iterate (lpTMStep P K n) t cfg0).workHead < W' := by
  suffices h : ∀ (d : ℕ) (pos : ℕ) (wt : ℕ → LP_Cell P.numRegs),
      pos + d = W - 1 → pos < W → lpWellFormed W wt (fun _ => false) →
      let r0 : Fin P.numRegs := ⟨0, NeZero.pos P.numRegs⟩
      let cfg0 : LP_TMConfig P K :=
        { state := .scanInc, inputHead := inH, workHead := pos, workTape := wt, out := out }
      ∃ T W' wt',
        1 ≤ T ∧
        Nat.iterate (lpTMStep P K n) T cfg0 =
          { state := .scanCheck, inputHead := moveInputHead n inH .right, workHead := 0,
            workTape := wt', out := out } ∧
        lpWellFormed W' wt' (fun _ => false) ∧
        lpTapeVal wt' W' r0 = lpTapeVal wt W r0 + 2 ^ pos ∧
        (∀ r ≠ r0, lpTapeVal wt' W' r = lpTapeVal wt W r) ∧
        (W' = W ∨ (W' = W + 1 ∧ 2 ^ W ≤ lpTapeVal wt' W' r0)) ∧
        ∀ t ≤ T, (Nat.iterate (lpTMStep P K n) t cfg0).workHead < W' from
    h (W - 1 - pos) pos wt (by omega) hpos hwf
  intro d
  induction d with
  | zero =>
    intro pos wt hd hpos hwf_cur r0 cfg0
    have hpos_end : pos = W - 1 := by omega
    have hend : (wt pos).isEnd = true := (hwf_cur.2 pos hpos).2.2.1.mpr hpos_end
    by_cases hbit : (wt pos).bits r0 = false
    · let wt1 := fun k => if k = pos then
        { wt pos with bits := fun r => if r = r0 then true else (wt pos).bits r } else wt k
      have hwf1 : lpWellFormed W wt1 (fun _ => false) := by
        refine ⟨hwf_cur.1, fun k hk => ?_⟩
        by_cases hkpos : k = pos
        · subst hkpos; simp only [wt1, if_pos rfl]; exact hwf_cur.2 k hk
        · simp only [wt1, if_neg hkpos]; exact hwf_cur.2 k hk
      have h1 : lpTMStep P K n cfg0 =
          { state := .scanRewind, inputHead := inH, workHead := pos, workTape := wt1, out := out } := by
        refine (lpTMStep_of P K n .scanInc .scanRewind inH pos wt out (by intro h; cases h)
          .stay { wt pos with bits := fun r => if r = r0 then true else (wt pos).bits r } .stay none ?_).trans ?_
        · have hbit0 : (wt pos).bits 0 = false := hbit
          simp [lpStep, r0, hbit0]
        · simp [moveInputHead, moveWorkHead, wt1]
      obtain ⟨hrew, hwh_rew⟩ := lp_rewind_run (P := P) (K := K) (n := n)
        .scanRewind .scanCheck .right (by intro h; cases h)
        (fun sym cell => by simp [lpStep]) W wt1 (fun _ => false) hwf1 inH out pos hpos
      refine ⟨1 + (pos + 1), W, wt1, by omega, ?_, hwf1, ?_, ?_, Or.inl rfl, ?_⟩
      · rw [lpTMStep_iter_add_seq, Function.iterate_one, h1]
        exact hrew
      · have hsplit : ∀ (f : ℕ → ℕ),
            (∑ i ∈ Finset.range W, f i) = f pos + ∑ i ∈ (Finset.range W).erase pos, f i := fun f => by
          rw [← Finset.add_sum_erase _ f (Finset.mem_range.mpr hpos)]
        dsimp [lpTapeVal]
        rw [hsplit, hsplit]
        have heq_other :
            (∑ i ∈ (Finset.range W).erase pos, if (wt1 i).bits r0 then 2 ^ i else 0) =
            ∑ i ∈ (Finset.range W).erase pos, if (wt i).bits r0 then 2 ^ i else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ pos := (Finset.mem_erase.mp hi).1
          simp only [wt1, if_neg hne]
        have hw1p : (wt1 pos).bits r0 = true := by dsimp [wt1]; simp
        rw [heq_other, hbit, hw1p]
        simp; omega
      · intro r hr
        refine lpTapeVal_congr fun i _ => ?_
        by_cases hip : i = pos
        · subst hip; simp [wt1, hr]
        · simp [wt1, hip]
      · intro t ht
        cases t with
        | zero => exact hpos
        | succ t' =>
          rw [Function.iterate_succ_apply, h1]
          exact hwh_rew t' (by omega)
    · have hbit_t : (wt pos).bits r0 = true := Bool.eq_true_of_not_eq_false hbit
      let wt1 := fun k => if k = pos then
        { wt pos with isEnd := false, bits := fun r => if r = r0 then false else (wt pos).bits r }
        else wt k
      let cellEnd : LP_Cell P.numRegs := ⟨true, false, true, false, fun r => decide (r.1 = 0)⟩
      let wt2 := fun k => if k = pos + 1 then cellEnd else wt1 k
      have hW_pos1 : pos + 1 = W := by omega
      have hwf2 : lpWellFormed (W + 1) wt2 (fun _ => false) := by
        refine ⟨by omega, fun k hk => ?_⟩
        by_cases hkp : k = pos + 1
        · subst hkp
          simp only [wt2, if_pos rfl]
          refine ⟨rfl, ⟨fun h => False.elim (by simp [cellEnd] at h), fun h => by omega⟩,
            ⟨fun _ => by omega, fun _ => rfl⟩, rfl⟩
        · simp only [wt2, if_neg hkp]
          by_cases hkp0 : k = pos
          · subst hkp0
            simp only [wt1, if_pos rfl]
            have hok := hwf_cur.2 k hpos
            exact ⟨hok.1, hok.2.1, ⟨fun h => False.elim (by simp at h), fun h => by omega⟩, hok.2.2.2⟩
          · simp only [wt1, if_neg hkp0]
            have hok := hwf_cur.2 k (by omega)
            refine ⟨hok.1, hok.2.1, ⟨fun h => ?_, fun h => ?_⟩, hok.2.2.2⟩
            · have := hok.2.2.1.mp h; omega
            · omega
      have h1 : lpTMStep P K n cfg0 =
          { state := .scanNewEnd, inputHead := inH, workHead := pos + 1, workTape := wt1, out := out } := by
        refine (lpTMStep_of P K n .scanInc .scanNewEnd inH pos wt out (by intro h; cases h)
          .stay { wt pos with isEnd := false, bits := fun r => if r = r0 then false else (wt pos).bits r }
          .right none ?_).trans ?_
        · have hbit0 : (wt pos).bits 0 = true := hbit_t
          simp [lpStep, r0, hbit0, hend]
        · simp [moveInputHead, moveWorkHead, wt1]
      have h2 : lpTMStep P K n
          { state := .scanNewEnd, inputHead := inH, workHead := pos + 1, workTape := wt1, out := out } =
          { state := .scanRewind, inputHead := inH, workHead := pos + 1, workTape := wt2, out := out } := by
        refine (lpTMStep_of P K n .scanNewEnd .scanRewind inH (pos + 1) wt1 out
          (by intro h; cases h) .stay cellEnd .stay none ?_).trans ?_
        · simp [lpStep, cellEnd]
        · simp [moveInputHead, moveWorkHead, wt2, cellEnd]
      obtain ⟨hrew, hwh_rew⟩ := lp_rewind_run (P := P) (K := K) (n := n)
        .scanRewind .scanCheck .right (by intro h; cases h)
        (fun sym cell => by simp [lpStep]) (W + 1) wt2 (fun _ => false) hwf2 inH out (pos + 1) (by omega)
      have hwt2_val : lpTapeVal wt2 (W + 1) r0 = lpTapeVal wt W r0 + 2 ^ pos := by
        rw [lpTapeVal_succ wt2 W r0]
        have htop : (wt2 W).bits r0 = true := by
          rw [← hW_pos1]; dsimp [wt2, cellEnd]; simp [r0]
        have hlo : lpTapeVal wt2 W r0 = lpTapeVal wt1 W r0 := by
          refine lpTapeVal_congr fun i hi => ?_
          dsimp [wt2]; rw [if_neg (by omega)]
        rw [htop, if_pos rfl, hlo]
        have hsplit : ∀ (f : ℕ → ℕ),
            (∑ i ∈ Finset.range W, f i) = f pos + ∑ i ∈ (Finset.range W).erase pos, f i := fun f => by
          rw [← Finset.add_sum_erase _ f (Finset.mem_range.mpr hpos)]
        dsimp [lpTapeVal]
        rw [hsplit, hsplit]
        have heq_other :
            (∑ i ∈ (Finset.range W).erase pos, if (wt1 i).bits r0 then 2 ^ i else 0) =
            ∑ i ∈ (Finset.range W).erase pos, if (wt i).bits r0 then 2 ^ i else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ pos := (Finset.mem_erase.mp hi).1
          simp only [wt1, if_neg hne]
        have hw1p : (wt1 pos).bits r0 = false := by dsimp [wt1]; simp
        rw [heq_other, hbit_t, hw1p]
        have h2w : 2 ^ W = 2 ^ pos + 2 ^ pos := by
          rw [← hW_pos1, pow_succ, mul_two]
        rw [h2w]
        simp; omega
      have hge : 2 ^ W ≤ lpTapeVal wt2 (W + 1) r0 := by
        rw [lpTapeVal_succ wt2 W r0]
        have htop : (wt2 W).bits r0 = true := by
          rw [← hW_pos1]; dsimp [wt2, cellEnd]; simp [r0]
        rw [htop, if_pos rfl]
        omega
      refine ⟨2 + (pos + 1 + 1), W + 1, wt2, by omega, ?_, hwf2, hwt2_val, ?_, Or.inr ⟨rfl, hge⟩, ?_⟩
      · rw [lpTMStep_iter_add_seq]
        have hstep2 : Nat.iterate (lpTMStep P K n) 2 cfg0 =
            { state := .scanRewind, inputHead := inH, workHead := pos + 1, workTape := wt2, out := out } := by
          rw [show (2 : ℕ) = 1 + 1 by rfl, lpTMStep_iter_add_seq, Function.iterate_one, h1, h2]
        rw [hstep2]
        exact hrew
      · intro r hr
        rw [lpTapeVal_succ wt2 W r]
        have htop : (wt2 W).bits r = false := by
          rw [← hW_pos1]; dsimp [wt2, cellEnd]
          rw [if_pos rfl, decide_eq_false_iff_not]
          intro h0; apply hr; ext; exact h0
        rw [htop, if_neg Bool.false_ne_true, add_zero]
        refine lpTapeVal_congr fun i hi => ?_
        by_cases hip : i = pos
        · subst hip; simp [wt2, wt1, hr]
        · simp [wt2, wt1, show i ≠ pos + 1 by omega, hip]
      · intro t ht
        cases t with
        | zero => dsimp [cfg0]; omega
        | succ t1 =>
          cases t1 with
          | zero => rw [Function.iterate_one, h1]; dsimp; omega
          | succ t2 =>
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1, h2]
            exact hwh_rew t2 (by omega)
  | succ d ih =>
    intro pos wt hd hpos hwf_cur r0 cfg0
    have hpos1_lt : pos + 1 < W := by omega
    have hnotEnd : (wt pos).isEnd = false := by
      by_contra h
      have heq := (hwf_cur.2 pos hpos).2.2.1.mp (Bool.eq_true_of_not_eq_false h)
      omega
    by_cases hbit : (wt pos).bits r0 = false
    · let wt1 := fun k => if k = pos then
        { wt pos with bits := fun r => if r = r0 then true else (wt pos).bits r } else wt k
      have hwf1 : lpWellFormed W wt1 (fun _ => false) := by
        refine ⟨hwf_cur.1, fun k hk => ?_⟩
        by_cases hkpos : k = pos
        · subst hkpos; simp only [wt1, if_pos rfl]; exact hwf_cur.2 k hk
        · simp only [wt1, if_neg hkpos]; exact hwf_cur.2 k hk
      have h1 : lpTMStep P K n cfg0 =
          { state := .scanRewind, inputHead := inH, workHead := pos, workTape := wt1, out := out } := by
        refine (lpTMStep_of P K n .scanInc .scanRewind inH pos wt out (by intro h; cases h)
          .stay { wt pos with bits := fun r => if r = r0 then true else (wt pos).bits r } .stay none ?_).trans ?_
        · have hbit0 : (wt pos).bits 0 = false := hbit
          simp [lpStep, r0, hbit0]
        · simp [moveInputHead, moveWorkHead, wt1]
      obtain ⟨hrew, hwh_rew⟩ := lp_rewind_run (P := P) (K := K) (n := n)
        .scanRewind .scanCheck .right (by intro h; cases h)
        (fun sym cell => by simp [lpStep]) W wt1 (fun _ => false) hwf1 inH out pos hpos
      refine ⟨1 + (pos + 1), W, wt1, by omega, ?_, hwf1, ?_, ?_, Or.inl rfl, ?_⟩
      · rw [lpTMStep_iter_add_seq, Function.iterate_one, h1]
        exact hrew
      · have hsplit : ∀ (f : ℕ → ℕ),
            (∑ i ∈ Finset.range W, f i) = f pos + ∑ i ∈ (Finset.range W).erase pos, f i := fun f => by
          rw [← Finset.add_sum_erase _ f (Finset.mem_range.mpr hpos)]
        dsimp [lpTapeVal]
        rw [hsplit, hsplit]
        have heq_other :
            (∑ i ∈ (Finset.range W).erase pos, if (wt1 i).bits r0 then 2 ^ i else 0) =
            ∑ i ∈ (Finset.range W).erase pos, if (wt i).bits r0 then 2 ^ i else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ pos := (Finset.mem_erase.mp hi).1
          simp only [wt1, if_neg hne]
        have hw1p : (wt1 pos).bits r0 = true := by dsimp [wt1]; simp
        rw [heq_other, hbit, hw1p]
        simp; omega
      · intro r hr
        refine lpTapeVal_congr fun i _ => ?_
        by_cases hip : i = pos
        · subst hip; simp [wt1, hr]
        · simp [wt1, hip]
      · intro t ht
        cases t with
        | zero => exact hpos
        | succ t' =>
          rw [Function.iterate_succ_apply, h1]
          exact hwh_rew t' (by omega)
    · have hbit_t : (wt pos).bits r0 = true := Bool.eq_true_of_not_eq_false hbit
      let wt1 := fun k => if k = pos then
        { wt pos with bits := fun r => if r = r0 then false else (wt pos).bits r } else wt k
      have hwf1 : lpWellFormed W wt1 (fun _ => false) := by
        refine ⟨hwf_cur.1, fun k hk => ?_⟩
        by_cases hkpos : k = pos
        · subst hkpos; simp only [wt1, if_pos rfl]; exact hwf_cur.2 k hk
        · simp only [wt1, if_neg hkpos]; exact hwf_cur.2 k hk
      have h1 : lpTMStep P K n cfg0 =
          { state := .scanInc, inputHead := inH, workHead := pos + 1, workTape := wt1, out := out } := by
        refine (lpTMStep_of P K n .scanInc .scanInc inH pos wt out (by intro h; cases h)
          .stay { wt pos with bits := fun r => if r = r0 then false else (wt pos).bits r } .right none ?_).trans ?_
        · have hbit0 : (wt pos).bits 0 = true := hbit_t
          simp [lpStep, r0, hbit0, hnotEnd]
        · simp [moveInputHead, moveWorkHead, wt1]
      obtain ⟨T', W', wt', hT', hend, hwf', hval', hoth', hW', hwh'⟩ :=
        ih (pos + 1) wt1 (by omega) hpos1_lt hwf1
      have hwt1_val : lpTapeVal wt1 W r0 + 2 ^ pos = lpTapeVal wt W r0 := by
        have hsplit : ∀ (f : ℕ → ℕ),
            (∑ i ∈ Finset.range W, f i) = f pos + ∑ i ∈ (Finset.range W).erase pos, f i := fun f => by
          rw [← Finset.add_sum_erase _ f (Finset.mem_range.mpr hpos)]
        dsimp [lpTapeVal]
        rw [hsplit, hsplit]
        have heq_other :
            (∑ i ∈ (Finset.range W).erase pos, if (wt1 i).bits r0 then 2 ^ i else 0) =
            ∑ i ∈ (Finset.range W).erase pos, if (wt i).bits r0 then 2 ^ i else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ pos := (Finset.mem_erase.mp hi).1
          simp only [wt1, if_neg hne]
        have hw1p : (wt1 pos).bits r0 = false := by dsimp [wt1]; simp
        rw [heq_other, hbit_t, hw1p]
        simp; omega
      refine ⟨1 + T', W', wt', by omega, ?_, hwf', ?_, ?_, hW', ?_⟩
      · rw [lpTMStep_iter_add_seq, Function.iterate_one, h1]
        exact hend
      · rw [hval', ← hwt1_val, pow_succ]
        ring
      · intro r hr
        rw [hoth' r hr]
        refine lpTapeVal_congr fun i _ => ?_
        by_cases hip : i = pos
        · subst hip; simp [wt1, hr]
        · simp [wt1, hip]
      · intro t ht
        cases t with
        | zero =>
          dsimp [cfg0]
          rcases hW' with rfl | ⟨rfl, _⟩ <;> omega
        | succ t' =>
          rw [Function.iterate_succ_apply, h1]
          exact hwh' t' (by omega)

private lemma lp_scan_phase (P : LogspaceProg) (K n : ℕ) :
    let r0 : Fin P.numRegs := ⟨0, NeZero.pos P.numRegs⟩
    let W_scan := Nat.log 2 n + 1
    ∃ T wt,
      lpTMRun P K n T =
        { state := if K = 0 then .dispatch ⟨0, NeZero.pos P.numStates⟩ else .markAll
          inputHead := n + 1
          workHead := 0
          workTape := wt
          out := [] } ∧
      lpWellFormed W_scan wt (fun _ => false) ∧
      lpTapeVal wt W_scan r0 = n ∧
      (∀ r ≠ r0, lpTapeVal wt W_scan r = 0) ∧
      ∀ t ≤ T, (lpTMRun P K n t).workHead < W_scan := by
  intro r0 W_scan
  have hprefix : ∀ m ≤ n,
      let Wm := Nat.log 2 m + 1
      ∃ Tm wt_m,
        lpTMRun P K n Tm =
          { state := .scanCheck
            inputHead := min (m + 1) (n + 1)
            workHead := 0
            workTape := wt_m
            out := [] } ∧
        lpWellFormed Wm wt_m (fun _ => false) ∧
        lpTapeVal wt_m Wm r0 = m ∧
        (∀ r ≠ r0, lpTapeVal wt_m Wm r = 0) ∧
        ∀ t ≤ Tm, (lpTMRun P K n t).workHead < Wm := by
    intro m hm
    induction m with
    | zero =>
      let c0 : LP_Cell P.numRegs := ⟨true, true, true, false, fun _ => false⟩
      let wt0 := fun i => if i = 0 then c0 else lpBlankCell P.numRegs
      have hwf0 : lpWellFormed 1 wt0 (fun _ => false) := by
        refine ⟨by decide, fun k hk => ?_⟩
        have hk0 : k = 0 := by omega
        subst hk0
        exact ⟨rfl, ⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => rfl⟩, rfl⟩
      have hstep0 : lpTMRun P K n 1 =
          { state := .scanCheck, inputHead := min 1 (n + 1), workHead := 0, workTape := wt0, out := [] } := by
        rw [lpTMRun]
        refine (lpTMStep_of P K n .initStart .scanCheck 0 0 (fun _ => lpBlankCell P.numRegs) []
          (by intro h; cases h) .right c0 .stay none ?_).trans ?_
        · simp [lpStep, c0]
        · simp [moveInputHead, moveWorkHead, wt0, c0]
      have hW0 : Nat.log 2 0 + 1 = 1 := by simp
      refine ⟨1, wt0, hstep0, by simpa [hW0] using hwf0, ?_, ?_, ?_⟩
      · simp [lpTapeVal, wt0, c0]
      · intro r _; simp [lpTapeVal, wt0, c0]
      · intro t ht
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
        · simp [lpTMRun, lpTMInit]
        · rw [hstep0]; simp
    | succ m ih =>
      obtain ⟨Tm, wtm, hrun_m, hwf_m, hval_m, hoth_m, hwh_m⟩ := ih (Nat.le_of_lt hm)
      have hmin_m : min (m + 1) (n + 1) = m + 1 := min_eq_left (by omega)
      have hread : readInputTape n (m + 1) = .one := by
        simp [readInputTape, show m + 1 ≤ n by omega]
      have hstep_chk : lpTMStep P K n (lpTMRun P K n Tm) =
          { state := .scanInc, inputHead := m + 1, workHead := 0, workTape := wtm, out := [] } := by
        rw [hrun_m, hmin_m]
        refine (lpTMStep_of P K n .scanCheck .scanInc (m + 1) 0 wtm []
          (by intro h; cases h) .stay (wtm 0) .stay none ?_).trans ?_
        · rw [hread]; simp [lpStep]
        · simp [moveInputHead, moveWorkHead, fun_ite_self_eq]
      obtain ⟨Δ, W', wt', hΔ, hend, hwf', hval', hoth', hW', hwh'⟩ :=
        lp_scanInc_run (P := P) (K := K) (n := n) (Nat.log 2 m + 1) wtm hwf_m (m + 1) [] 0 (by omega)
      simp only [pow_zero] at hval'
      have hval_m' : lpTapeVal wtm (Nat.log 2 m + 1) r0 = m := hval_m
      have hm1 : lpTapeVal wt' W' r0 = m + 1 := by
        rw [hval', hval_m']
      have hW'_eq : W' = Nat.log 2 (m + 1) + 1 := by
        rcases hW' with rfl | ⟨rfl, hge⟩
        · have hlt : m + 1 < 2 ^ (Nat.log 2 m + 1) := by
            rw [← hm1]; exact lpTapeVal_lt_pow wt' (Nat.log 2 m + 1) r0
          have hlog : Nat.log 2 (m + 1) = Nat.log 2 m := by
            refine le_antisymm ?_ (Nat.log_mono_right (Nat.le_succ m))
            by_contra h
            have hle : Nat.log 2 m + 1 ≤ Nat.log 2 (m + 1) := by omega
            have hpow1 : 2 ^ (Nat.log 2 m + 1) ≤ 2 ^ Nat.log 2 (m + 1) :=
              Nat.pow_le_pow_right (by decide) hle
            have hpow2 : 2 ^ Nat.log 2 (m + 1) ≤ m + 1 :=
              Nat.pow_log_le_self 2 (by omega)
            omega
          rw [hlog]
        · have hge' : 2 ^ (Nat.log 2 m + 1) ≤ m + 1 := by
            rw [← hm1]; exact hge
          have hlt' : m + 1 < 2 ^ (Nat.log 2 m + 2) := by
            rw [← hm1]; exact lpTapeVal_lt_pow wt' (Nat.log 2 m + 1 + 1) r0
          have hlog : Nat.log 2 (m + 1) = Nat.log 2 m + 1 := by
            refine le_antisymm ?_ ?_
            · by_contra h
              have hle : Nat.log 2 m + 2 ≤ Nat.log 2 (m + 1) := by omega
              have hpow1 : 2 ^ (Nat.log 2 m + 2) ≤ 2 ^ Nat.log 2 (m + 1) :=
                Nat.pow_le_pow_right (by decide) hle
              have hpow2 : 2 ^ Nat.log 2 (m + 1) ≤ m + 1 :=
                Nat.pow_log_le_self 2 (by omega)
              omega
            · by_contra h
              have hle : Nat.log 2 (m + 1) + 1 ≤ Nat.log 2 m + 1 := by omega
              have hpow1 : 2 ^ (Nat.log 2 (m + 1) + 1) ≤ 2 ^ (Nat.log 2 m + 1) :=
                Nat.pow_le_pow_right (by decide) hle
              have hlt1 : m + 1 < 2 ^ (Nat.log 2 (m + 1) + 1) :=
                Nat.lt_pow_succ_log_self (by decide) (m + 1)
              omega
          rw [hlog]
      have hWm_le : Nat.log 2 m + 1 ≤ Nat.log 2 (m + 1) + 1 := by
        rcases hW' with rfl | ⟨rfl, _⟩
        · exact hW'_eq.le
        · rw [← hW'_eq]; omega
      refine ⟨Tm + 1 + Δ, wt', ?_, ?_, ?_, ?_, ?_⟩
      · rw [lpTMRun_add, lpTMRun, hstep_chk, hend]
        simp [moveInputHead, min_eq_left (show m + 1 + 1 ≤ n + 1 by omega)]
      · simpa [← hW'_eq] using hwf'
      · simpa [← hW'_eq] using hm1
      · intro r hr
        simpa [← hW'_eq, hoth_m r hr] using hoth' r hr
      · intro t ht
        by_cases hle : t ≤ Tm
        · exact lt_of_lt_of_le (hwh_m t hle) hWm_le
        · have ht_sub : t = Tm + 1 + (t - (Tm + 1)) := by omega
          rw [ht_sub, lpTMRun_add, lpTMRun, hstep_chk]
          rw [← hW'_eq]
          exact hwh' (t - (Tm + 1)) (by omega)
  obtain ⟨Tn, wtn, hrun_n, hwf_n, hval_n, hoth_n, hwh_n⟩ := hprefix n le_rfl
  have hmin_n : min (n + 1) (n + 1) = n + 1 := min_self _
  have hread_eos : readInputTape n (n + 1) = .eos := by
    simp [readInputTape, show ¬(n + 1 ≤ n) by omega]
  have hstep_end : lpTMStep P K n (lpTMRun P K n Tn) =
      { state := if K = 0 then .dispatch ⟨0, NeZero.pos P.numStates⟩ else .markAll
        inputHead := n + 1
        workHead := 0
        workTape := wtn
        out := [] } := by
    rw [hrun_n, hmin_n]
    refine (lpTMStep_of P K n .scanCheck
        (if K = 0 then .dispatch ⟨0, NeZero.pos P.numStates⟩ else .markAll)
        (n + 1) 0 wtn [] (by intro h; cases h)
      .stay (wtn 0) .stay none ?_).trans ?_
    · rw [hread_eos]; dsimp [lpStep]; split_ifs <;> rfl
    · split_ifs <;> simp [moveInputHead, moveWorkHead, fun_ite_self_eq]
  refine ⟨Tn + 1, wtn, ?_, hwf_n, hval_n, hoth_n, ?_⟩
  · rw [lpTMRun, hstep_end]
  · intro t ht
    rcases Nat.le_succ_iff.mp ht with hle | rfl
    · exact hwh_n t hle
    · rw [lpTMRun, hstep_end]; exact hwf_n.1

private lemma lpTapeVal_add_zero {R : ℕ} (wt : ℕ → LP_Cell R) (W M : ℕ) (r : Fin R)
    (hzero : ∀ i, W ≤ i → i < W + M → (wt i).bits r = false) :
    lpTapeVal wt (W + M) r = lpTapeVal wt W r := by
  induction M with
  | zero => rfl
  | succ m ih =>
    rw [← add_assoc, lpTapeVal_succ, hzero (W + m) (by omega) (by omega),
      if_neg Bool.false_ne_true, add_zero]
    exact ih fun i hi1 hi2 => hzero i hi1 (by omega)

private lemma lp_expAppend_run {P : LogspaceProg} {K n : ℕ} (hK : 0 < K)
    (W₀ : ℕ) (hW₀ : 0 < W₀) (scr : ℕ → Bool) (inH : ℕ) (out : List Bool)
    (wt : ℕ → LP_Cell P.numRegs)
    (hwf0 : ∀ k < W₀, (wt k).isInit = true ∧ ((wt k).isStart = true ↔ k = 0) ∧
      (wt k).isEnd = false ∧ (wt k).scratch = scr k) :
    let cfg0 : LP_TMConfig P K :=
      { state := .expAppend ⟨0, by omega⟩, inputHead := inH, workHead := W₀,
        workTape := wt, out := out }
    ∃ wt',
      Nat.iterate (lpTMStep P K n) (2 * K) cfg0 =
        { state := .expFind, inputHead := inH, workHead := W₀ + 2 * K - 1,
          workTape := wt', out := out } ∧
      lpWellFormed (W₀ + 2 * K) wt' (fun i => if i < W₀ then scr i else false) ∧
      (∀ k < W₀, wt' k = wt k) ∧
      (∀ k, W₀ ≤ k → k < W₀ + 2 * K → (wt' k).bits = fun _ => false) ∧
      ∀ t ≤ 2 * K, (Nat.iterate (lpTMStep P K n) t cfg0).workHead < W₀ + 2 * K := by
  suffices h : ∀ (rem : ℕ) (idx : Fin (2 * K + 1)),
      idx.1 + 1 + rem = 2 * K →
      ∀ (wt : ℕ → LP_Cell P.numRegs),
      (∀ k < W₀ + idx.1, (wt k).isInit = true ∧ ((wt k).isStart = true ↔ k = 0) ∧
        (wt k).isEnd = false ∧ (wt k).scratch = (if k < W₀ then scr k else false)) →
      (∀ k, W₀ ≤ k → k < W₀ + idx.1 → (wt k).bits = fun _ => false) →
      let cfg0 : LP_TMConfig P K :=
        { state := .expAppend idx, inputHead := inH, workHead := W₀ + idx.1,
          workTape := wt, out := out }
      ∃ wt',
        Nat.iterate (lpTMStep P K n) (rem + 1) cfg0 =
          { state := .expFind, inputHead := inH, workHead := W₀ + 2 * K - 1,
            workTape := wt', out := out } ∧
        lpWellFormed (W₀ + 2 * K) wt' (fun i => if i < W₀ then scr i else false) ∧
        (∀ k < W₀ + idx.1, wt' k = wt k) ∧
        (∀ k, W₀ ≤ k → k < W₀ + 2 * K → (wt' k).bits = fun _ => false) ∧
        ∀ t ≤ rem + 1, (Nat.iterate (lpTMStep P K n) t cfg0).workHead < W₀ + 2 * K by
    obtain ⟨wt', hend, hwf', hpres, hzero, hwh⟩ :=
      h (2 * K - 1) ⟨0, by omega⟩ (by simp; omega) wt
        (fun k hk => by simpa [show k < W₀ from hk] using hwf0 k hk)
        (fun k hk1 hk2 => by simp at hk2; omega)
    rw [show 2 * K - 1 + 1 = 2 * K by omega] at hend hwh
    exact ⟨wt', hend, hwf', hpres, hzero, hwh⟩
  intro rem
  induction rem with
  | zero =>
    intro idx hidx wt hwf_pre hzero_pre cfg0
    have hidx_eq : idx.1 + 1 = 2 * K := by omega
    have hnot : ¬(idx.1 + 1 < 2 * K) := by omega
    let cellE : LP_Cell P.numRegs := ⟨true, false, true, false, fun _ => false⟩
    let wt1 := fun k => if k = W₀ + idx.1 then cellE else wt k
    have h1 : lpTMStep P K n cfg0 =
        { state := .expFind, inputHead := inH, workHead := W₀ + 2 * K - 1,
          workTape := wt1, out := out } := by
      refine (lpTMStep_of P K n (.expAppend idx) .expFind inH (W₀ + idx.1) wt out
        (by intro h; cases h) .stay cellE .stay none ?_).trans ?_
      · simp [lpStep, hnot, cellE]
      · simp [moveInputHead, moveWorkHead, wt1, cellE, show W₀ + idx.1 = W₀ + 2 * K - 1 by omega]
    have hwf1 : lpWellFormed (W₀ + 2 * K) wt1 (fun i => if i < W₀ then scr i else false) := by
      refine ⟨by omega, fun k hk => ?_⟩
      by_cases hkeq : k = W₀ + idx.1
      · subst hkeq
        simp only [wt1, if_pos rfl]
        refine ⟨rfl, ⟨fun h => False.elim (Bool.false_ne_true h), fun h => by omega⟩,
          ?_, ?_⟩
        · simp [cellE, show W₀ + idx.1 = W₀ + 2 * K - 1 by omega]
        · simp [cellE, show ¬(W₀ + idx.1 < W₀) by omega]
      · simp only [wt1, if_neg hkeq]
        have hklt : k < W₀ + idx.1 := by omega
        have hok := hwf_pre k hklt
        exact ⟨hok.1, hok.2.1, ⟨fun h => False.elim (Bool.false_ne_true (hok.2.2.1.symm.trans h)),
          fun h => by omega⟩, hok.2.2.2⟩
    refine ⟨wt1, by rw [Function.iterate_one, h1], hwf1, ?_, ?_, ?_⟩
    · intro k hk; dsimp [wt1]; rw [if_neg (by omega)]
    · intro k hk1 hk2
      by_cases hkeq : k = W₀ + idx.1
      · subst hkeq; simp [wt1, cellE]
      · simp only [wt1, if_neg hkeq]
        exact hzero_pre k hk1 (by omega)
    · intro t ht
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · dsimp [cfg0]; omega
      · rw [Function.iterate_one, h1]; dsimp; omega
  | succ rem ih =>
    intro idx hidx wt hwf_pre hzero_pre cfg0
    have hlt : idx.1 + 1 < 2 * K := by omega
    let idx' : Fin (2 * K + 1) := ⟨idx.1 + 1, by omega⟩
    let cellM : LP_Cell P.numRegs := ⟨true, false, false, false, fun _ => false⟩
    let wt1 := fun k => if k = W₀ + idx.1 then cellM else wt k
    have h1 : lpTMStep P K n cfg0 =
        { state := .expAppend idx', inputHead := inH, workHead := W₀ + idx'.1,
          workTape := wt1, out := out } := by
      refine (lpTMStep_of P K n (.expAppend idx) (.expAppend idx') inH (W₀ + idx.1) wt out
        (by intro h; cases h) .stay cellM .right none ?_).trans ?_
      · simp [lpStep, hlt, idx', cellM]
      · simp [moveInputHead, moveWorkHead, wt1, idx', cellM, add_assoc]
    have hwf1 : ∀ k < W₀ + idx'.1, (wt1 k).isInit = true ∧ ((wt1 k).isStart = true ↔ k = 0) ∧
        (wt1 k).isEnd = false ∧ (wt1 k).scratch = (if k < W₀ then scr k else false) := by
      intro k hk
      by_cases hkeq : k = W₀ + idx.1
      · subst hkeq
        simp only [wt1, if_pos rfl]
        refine ⟨rfl, ⟨fun h => False.elim (Bool.false_ne_true h), fun h => by omega⟩,
          rfl, ?_⟩
        · simp [cellM, show ¬(W₀ + idx.1 < W₀) by omega]
      · simp only [wt1, if_neg hkeq]
        exact hwf_pre k (by simp [idx'] at hk; omega)
    have hzero1 : ∀ k, W₀ ≤ k → k < W₀ + idx'.1 → (wt1 k).bits = fun _ => false := by
      intro k hk1 hk2
      by_cases hkeq : k = W₀ + idx.1
      · subst hkeq; simp [wt1, cellM]
      · simp only [wt1, if_neg hkeq]
        exact hzero_pre k hk1 (by simp [idx'] at hk2; omega)
    obtain ⟨wt', hend, hwf', hpres, hzero', hwh⟩ :=
      ih idx' (by simp [idx']; omega) wt1 hwf1 hzero1
    refine ⟨wt', ?_, hwf', ?_, hzero', ?_⟩
    · rw [Function.iterate_succ_apply, h1]
      exact hend
    · intro k hk
      rw [hpres k (by simp [idx']; omega)]
      dsimp [wt1]; rw [if_neg (by omega)]
    · intro t ht
      cases t with
      | zero => dsimp [cfg0]; omega
      | succ t' =>
        rw [Function.iterate_succ_apply, h1]
        exact hwh t' (by omega)

private lemma lp_expFind_walk {P : LogspaceProg} {K n : ℕ}
    (W m : ℕ) (hm : m ≤ W) (wt : ℕ → LP_Cell P.numRegs)
    (hwf : lpWellFormed W wt (fun i => decide (i < m)))
    (inH : ℕ) (out : List Bool) (pos : ℕ) (hpos : pos < W) :
    let cfg0 : LP_TMConfig P K :=
      { state := .expFind, inputHead := inH, workHead := pos, workTape := wt, out := out }
    if m = 0 then
      Nat.iterate (lpTMStep P K n) (pos + 1) cfg0 =
        { state := .dispatch ⟨0, NeZero.pos P.numStates⟩, inputHead := inH, workHead := 0,
          workTape := wt, out := out } ∧
      ∀ t ≤ pos + 1, (Nat.iterate (lpTMStep P K n) t cfg0).workHead < W
    else
      m - 1 ≤ pos →
      let wt1 := fun i => if i = m - 1 then { wt (m - 1) with scratch := false } else wt i
      Nat.iterate (lpTMStep P K n) (pos - (m - 1) + 1) cfg0 =
        { state := .expSeekEnd, inputHead := inH, workHead := m - 1,
          workTape := wt1, out := out } ∧
      lpWellFormed W wt1 (fun i => decide (i < m - 1)) ∧
      (∀ k < W, (wt1 k).bits = (wt k).bits) ∧
      ∀ t ≤ pos - (m - 1) + 1, (Nat.iterate (lpTMStep P K n) t cfg0).workHead < W := by
  intro cfg0
  by_cases hm0 : m = 0
  · rw [if_pos hm0]
    subst hm0
    induction pos with
    | zero =>
      have hns : (wt 0).scratch = false := by simpa using (hwf.2 0 hpos).2.2.2
      have hs0 : (wt 0).isStart = true := (hwf.2 0 hpos).2.1.mpr rfl
      have h1 : lpTMStep P K n cfg0 =
          { state := .dispatch ⟨0, NeZero.pos P.numStates⟩, inputHead := inH, workHead := 0,
            workTape := wt, out := out } := by
        refine (lpTMStep_of P K n .expFind (.dispatch ⟨0, NeZero.pos P.numStates⟩) inH 0 wt out
          (by intro h; cases h) .stay (wt 0) .stay none ?_).trans ?_
        · simp [lpStep, hns, hs0]
        · simp [moveInputHead, moveWorkHead, fun_ite_self_eq]
      refine ⟨by rw [Function.iterate_one, h1], fun t ht => ?_⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · exact hpos
      · rw [Function.iterate_one, h1]; exact hpos
    | succ p ih =>
      have hp_lt : p < W := Nat.lt_of_succ_lt hpos
      have hns : (wt (p + 1)).scratch = false := by simpa using (hwf.2 (p + 1) hpos).2.2.2
      have hns0 : (wt (p + 1)).isStart = false := by
        by_contra h
        have heq := (hwf.2 (p + 1) hpos).2.1.mp (Bool.eq_true_of_not_eq_false h)
        omega
      have h1 : lpTMStep P K n cfg0 =
          { state := .expFind, inputHead := inH, workHead := p, workTape := wt, out := out } := by
        refine (lpTMStep_of P K n .expFind .expFind inH (p + 1) wt out
          (by intro h; cases h) .stay (wt (p + 1)) .left none ?_).trans ?_
        · simp [lpStep, hns, hns0]
        · simp [moveInputHead, moveWorkHead, fun_ite_self_eq]
      obtain ⟨hend, hwh⟩ := ih hp_lt
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply, h1]; exact hend
      · intro t ht
        cases t with
        | zero => exact hpos
        | succ t' =>
          rw [Function.iterate_succ_apply, h1]
          exact hwh t' (by omega)
  · rw [if_neg hm0]
    intro hle
    suffices h : ∀ (d pos : ℕ), pos < W → m - 1 ≤ pos → pos - (m - 1) = d →
        let cfg : LP_TMConfig P K := ⟨.expFind, inH, pos, wt, out⟩
        let wt1 := fun i => if i = m - 1 then { wt (m - 1) with scratch := false } else wt i
        Nat.iterate (lpTMStep P K n) (d + 1) cfg =
          { state := .expSeekEnd, inputHead := inH, workHead := m - 1,
            workTape := wt1, out := out } ∧
        lpWellFormed W wt1 (fun i => decide (i < m - 1)) ∧
        (∀ k < W, (wt1 k).bits = (wt k).bits) ∧
        ∀ t ≤ d + 1, (Nat.iterate (lpTMStep P K n) t cfg).workHead < W by
      simpa using h (pos - (m - 1)) pos hpos hle rfl
    intro d
    induction d with
    | zero =>
      intro pos hpos_lt hle_pos hd cfg wt1
      have hpos_eq : pos = m - 1 := by omega
      subst hpos_eq
      have hscr : (wt (m - 1)).scratch = true := by
        simpa [show m - 1 < m by omega] using (hwf.2 (m - 1) hpos_lt).2.2.2
      have h1 : lpTMStep P K n cfg =
          { state := .expSeekEnd, inputHead := inH, workHead := m - 1,
            workTape := wt1, out := out } := by
        refine (lpTMStep_of P K n .expFind .expSeekEnd inH (m - 1) wt out
          (by intro h; cases h) .stay { wt (m - 1) with scratch := false } .stay none ?_).trans ?_
        · simp [lpStep, hscr]
        · simp [moveInputHead, moveWorkHead, wt1]
      have hwf1 : lpWellFormed W wt1 (fun i => decide (i < m - 1)) := by
        refine ⟨hwf.1, fun k hk => ?_⟩
        have hok := hwf.2 k hk
        by_cases hkeq : k = m - 1
        · subst hkeq
          simp only [wt1, if_pos rfl]
          exact ⟨hok.1, hok.2.1, hok.2.2.1, by simp⟩
        · simp only [wt1, if_neg hkeq]
          have hiff : (k < m) ↔ (k < m - 1) := by omega
          refine ⟨hok.1, hok.2.1, hok.2.2.1, ?_⟩
          rw [hok.2.2.2]
          simp [hiff]
      refine ⟨by rw [Function.iterate_one, h1], hwf1, ?_, ?_⟩
      · intro k _
        by_cases hk : k = m - 1
        · subst hk; simp [wt1]
        · simp [wt1, hk]
      · intro t ht
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
        · exact hpos_lt
        · rw [Function.iterate_one, h1]; exact hpos_lt
    | succ d ih =>
      intro pos hpos_lt hle_pos hd cfg wt1
      have hpos_gt : m - 1 < pos := by omega
      have hm_le_pos : m ≤ pos := by omega
      have hscr : (wt pos).scratch = false := by
        have hnot : ¬(pos < m) := by omega
        simpa [hnot] using (hwf.2 pos hpos_lt).2.2.2
      have hns : (wt pos).isStart = false := by
        by_contra h
        have heq := (hwf.2 pos hpos_lt).2.1.mp (Bool.eq_true_of_not_eq_false h)
        omega
      have h1 : lpTMStep P K n cfg =
          { state := .expFind, inputHead := inH, workHead := pos - 1,
            workTape := wt, out := out } := by
        refine (lpTMStep_of P K n .expFind .expFind inH pos wt out
          (by intro h; cases h) .stay (wt pos) .left none ?_).trans ?_
        · simp [lpStep, hscr, hns]
        · simp [moveInputHead, moveWorkHead, fun_ite_self_eq]
      obtain ⟨hend, hwf1, hbits1, hwh1⟩ :=
        ih (pos - 1) (by omega) (by omega) (by omega)
      refine ⟨?_, hwf1, hbits1, ?_⟩
      · rw [Function.iterate_succ_apply, h1]; exact hend
      · intro t ht
        cases t with
        | zero => exact hpos_lt
        | succ t' =>
          rw [Function.iterate_succ_apply, h1]
          exact hwh1 t' (by omega)

private lemma lp_expSeekEnd_run {P : LogspaceProg} {K n : ℕ} (hK : 0 < K)
    (W : ℕ) (scr : ℕ → Bool) (wt : ℕ → LP_Cell P.numRegs) (hwf : lpWellFormed W wt scr)
    (inH : ℕ) (out : List Bool) (pos : ℕ) (hpos : pos < W) :
    let cfg0 : LP_TMConfig P K :=
      { state := .expSeekEnd, inputHead := inH, workHead := pos, workTape := wt, out := out }
    let wt1 := fun k => if k = W - 1 then { wt (W - 1) with isEnd := false } else wt k
    Nat.iterate (lpTMStep P K n) (W - pos) cfg0 =
      { state := .expAppend ⟨0, by omega⟩, inputHead := inH, workHead := W,
        workTape := wt1, out := out } ∧
    (∀ k < W, (wt1 k).isInit = true ∧ ((wt1 k).isStart = true ↔ k = 0) ∧
      (wt1 k).isEnd = false ∧ (wt1 k).scratch = scr k) ∧
    (∀ k < W, (wt1 k).bits = (wt k).bits) ∧
    ∀ t ≤ W - pos, (Nat.iterate (lpTMStep P K n) t cfg0).workHead ≤ W := by
  suffices h : ∀ (d pos : ℕ), pos < W → W - 1 - pos = d →
      let cfg0 : LP_TMConfig P K :=
        { state := .expSeekEnd, inputHead := inH, workHead := pos, workTape := wt, out := out }
      let wt1 := fun k => if k = W - 1 then { wt (W - 1) with isEnd := false } else wt k
      Nat.iterate (lpTMStep P K n) (d + 1) cfg0 =
        { state := .expAppend ⟨0, by omega⟩, inputHead := inH, workHead := W,
          workTape := wt1, out := out } ∧
      (∀ k < W, (wt1 k).isInit = true ∧ ((wt1 k).isStart = true ↔ k = 0) ∧
        (wt1 k).isEnd = false ∧ (wt1 k).scratch = scr k) ∧
      (∀ k < W, (wt1 k).bits = (wt k).bits) ∧
      ∀ t ≤ d + 1, (Nat.iterate (lpTMStep P K n) t cfg0).workHead ≤ W by
    rw [show W - pos = (W - 1 - pos) + 1 by omega]
    exact h (W - 1 - pos) pos hpos rfl
  intro d
  induction d with
  | zero =>
    intro pos hpos_lt hd cfg0 wt1
    have hpos_eq : pos = W - 1 := by omega
    subst hpos_eq
    have hend : (wt (W - 1)).isEnd = true := (hwf.2 (W - 1) hpos_lt).2.2.1.mpr rfl
    have h2K : 0 < 2 * K := by omega
    have h1 : lpTMStep P K n cfg0 =
        { state := .expAppend ⟨0, by omega⟩, inputHead := inH, workHead := W,
          workTape := wt1, out := out } := by
      refine (lpTMStep_of P K n .expSeekEnd (.expAppend ⟨0, by omega⟩) inH (W - 1) wt out
        (by intro h; cases h) .stay { wt (W - 1) with isEnd := false } .right none ?_).trans ?_
      · simp [lpStep, hend, h2K]
      · simp [moveInputHead, moveWorkHead, wt1, show W - 1 + 1 = W by omega]
    have hwf1 : ∀ k < W, (wt1 k).isInit = true ∧ ((wt1 k).isStart = true ↔ k = 0) ∧
        (wt1 k).isEnd = false ∧ (wt1 k).scratch = scr k := by
      intro k hk
      have hok := hwf.2 k hk
      by_cases hkeq : k = W - 1
      · subst hkeq
        dsimp only [wt1]
        rw [if_pos rfl]
        exact ⟨hok.1, hok.2.1, rfl, hok.2.2.2⟩
      · simp only [wt1, if_neg hkeq]
        refine ⟨hok.1, hok.2.1, ?_, hok.2.2.2⟩
        by_contra hne
        have := hok.2.2.1.mp (Bool.eq_true_of_not_eq_false hne)
        omega
    refine ⟨by rw [Function.iterate_one, h1], hwf1, ?_, ?_⟩
    · intro k _
      by_cases hk : k = W - 1
      · subst hk; simp [wt1]
      · simp [wt1, hk]
    · intro t ht
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · dsimp [cfg0]; omega
      · rw [Function.iterate_one, h1]
  | succ d ih =>
    intro pos hpos_lt hd cfg0 wt1
    have hnotEnd : (wt pos).isEnd = false := by
      by_contra h
      have := (hwf.2 pos hpos_lt).2.2.1.mp (Bool.eq_true_of_not_eq_false h)
      omega
    have h1 : lpTMStep P K n cfg0 =
        { state := .expSeekEnd, inputHead := inH, workHead := pos + 1,
          workTape := wt, out := out } := by
      refine (lpTMStep_of P K n .expSeekEnd .expSeekEnd inH pos wt out (by intro h; cases h)
        .stay (wt pos) .right none ?_).trans ?_
      · simp [lpStep, hnotEnd]
      · simp [moveInputHead, moveWorkHead, fun_ite_self_eq]
    obtain ⟨hend, hwf1, hbits1, hwh1⟩ := ih (pos + 1) (by omega) (by omega)
    refine ⟨?_, hwf1, hbits1, ?_⟩
    · rw [Function.iterate_succ_apply, h1]; exact hend
    · intro t ht
      cases t with
      | zero => dsimp [cfg0]; omega
      | succ t' =>
        rw [Function.iterate_succ_apply, h1]
        exact hwh1 t' (by omega)

private lemma lp_expLoop_run {P : LogspaceProg} {K n : ℕ} (hK : 0 < K)
    (inH : ℕ) (out : List Bool) (m W_cur : ℕ) (hm : m ≤ W_cur) (hW : 0 < W_cur)
    (wt : ℕ → LP_Cell P.numRegs) (hwf : lpWellFormed W_cur wt (fun i => decide (i < m))) :
    let W_fin := W_cur + 2 * K * m
    let cfg0 : LP_TMConfig P K :=
      { state := .expFind, inputHead := inH, workHead := W_cur - 1, workTape := wt, out := out }
    ∃ T wt_fin,
      Nat.iterate (lpTMStep P K n) T cfg0 =
        { state := .dispatch ⟨0, NeZero.pos P.numStates⟩, inputHead := inH, workHead := 0,
          workTape := wt_fin, out := out } ∧
      lpWellFormed W_fin wt_fin (fun _ => false) ∧
      (∀ r : Fin P.numRegs, lpTapeVal wt_fin W_fin r = lpTapeVal wt W_cur r) ∧
      ∀ t ≤ T, (Nat.iterate (lpTMStep P K n) t cfg0).workHead < W_fin := by
  induction m generalizing W_cur wt with
  | zero =>
    intro W_fin cfg0
    have hfin : W_fin = W_cur := by simp [W_fin]
    have hwalk := lp_expFind_walk (P := P) (K := K) (n := n) W_cur 0 (Nat.zero_le W_cur)
      wt hwf inH out (W_cur - 1) (by omega)
    rw [if_pos rfl] at hwalk
    refine ⟨W_cur - 1 + 1, wt, hwalk.1, ?_, fun _ => by simp [hfin], ?_⟩
    · simpa [W_fin] using hwf
    · intro t ht; simpa [hfin] using hwalk.2 t ht
  | succ m ih =>
    intro W_fin cfg0
    have hm_lt : m < W_cur := by omega
    have hwalk := lp_expFind_walk (P := P) (K := K) (n := n) W_cur (m + 1) hm
      wt hwf inH out (W_cur - 1) (by omega)
    rw [if_neg (Nat.succ_ne_zero m)] at hwalk
    obtain ⟨hwalk_end, hwf_a, hbits_a, hwh_a⟩ := hwalk (by omega)
    let wt_a := fun i => if i = m then { wt m with scratch := false } else wt i
    have hwalk_end' : Nat.iterate (lpTMStep P K n) (W_cur - 1 - m + 1) cfg0 =
        { state := .expSeekEnd, inputHead := inH, workHead := m,
          workTape := wt_a, out := out } := by
      simpa [wt_a] using hwalk_end
    obtain ⟨hseek_end, hwf_b, hbits_b, hwh_b⟩ :=
      lp_expSeekEnd_run (P := P) (K := K) (n := n) hK W_cur (fun i => decide (i < m))
        wt_a (by simpa [wt_a] using hwf_a) inH out m hm_lt
    let wt_b := fun k => if k = W_cur - 1 then { wt_a (W_cur - 1) with isEnd := false } else wt_a k
    obtain ⟨wt_c, happ_end, hwf_c, hpres_c, hzero_c, hwh_c⟩ :=
      lp_expAppend_run (P := P) (K := K) (n := n) hK W_cur hW (fun i => decide (i < m))
        inH out wt_b hwf_b
    have hwf_c' : lpWellFormed (W_cur + 2 * K) wt_c (fun i => decide (i < m)) := by
      refine ⟨hwf_c.1, fun k hk => ?_⟩
      have hok := hwf_c.2 k hk
      refine ⟨hok.1, hok.2.1, hok.2.2.1, ?_⟩
      rw [hok.2.2.2]
      dsimp only
      split_ifs with hkw
      · rfl
      · symm; simp [show ¬(k < m) by omega]
    obtain ⟨T', wt_fin, hend', hwf_fin, hval_fin, hwh'⟩ :=
      ih (W_cur + 2 * K) (by omega) (by omega) wt_c hwf_c'
    let Δ₁ := W_cur - 1 - m + 1
    let Δ₂ := W_cur - m
    let Δ₃ := 2 * K
    have hW_fin_eq : W_cur + 2 * K + 2 * K * m = W_fin := by
      dsimp [W_fin]; ring
    have hstep123 : Nat.iterate (lpTMStep P K n) (Δ₁ + Δ₂ + Δ₃) cfg0 =
        { state := .expFind, inputHead := inH, workHead := W_cur + 2 * K - 1,
          workTape := wt_c, out := out } := by
      rw [lpTMStep_iter_add_seq, lpTMStep_iter_add_seq, hwalk_end', hseek_end]
      exact happ_end
    refine ⟨Δ₁ + Δ₂ + Δ₃ + T', wt_fin, ?_, ?_, ?_, ?_⟩
    · rw [lpTMStep_iter_add_seq, hstep123]
      exact hend'
    · simpa [hW_fin_eq] using hwf_fin
    · intro r
      rw [← hW_fin_eq, hval_fin r]
      rw [lpTapeVal_add_zero wt_c W_cur (2 * K) r (fun i hi1 hi2 => by rw [hzero_c i hi1 hi2])]
      refine lpTapeVal_congr fun i hi => ?_
      have hi1 : (wt_c i).bits r = (wt_b i).bits r := by rw [hpres_c i hi]
      have hi2 : (wt_b i).bits r = (wt_a i).bits r := congrFun (hbits_b i hi) r
      have hi3 : (wt_a i).bits r = (wt i).bits r := congrFun (by simpa [wt_a] using hbits_a i hi) r
      rw [hi1, hi2, hi3]
    · intro t ht
      by_cases h1 : t ≤ Δ₁
      · exact lt_of_lt_of_le (hwh_a t h1) (by dsimp [W_fin]; omega)
      · by_cases h2 : t ≤ Δ₁ + Δ₂
        · have ht_sub : t = Δ₁ + (t - Δ₁) := by omega
          rw [ht_sub, lpTMStep_iter_add_seq, hwalk_end']
          have := hwh_b (t - Δ₁) (by omega)
          dsimp [W_fin]
          have hKm : 0 < 2 * K * (m + 1) := Nat.mul_pos (by omega) (Nat.succ_pos m)
          omega
        · by_cases h3 : t ≤ Δ₁ + Δ₂ + Δ₃
          · have ht_sub : t = (Δ₁ + Δ₂) + (t - (Δ₁ + Δ₂)) := by omega
            rw [ht_sub, lpTMStep_iter_add_seq, lpTMStep_iter_add_seq, hwalk_end', hseek_end]
            have hltc := hwh_c (t - (Δ₁ + Δ₂)) (by omega)
            dsimp [wt_b] at hltc
            dsimp [W_fin]
            have hKle : 2 * K ≤ 2 * K * (m + 1) := Nat.le_mul_of_pos_right (2 * K) (Nat.succ_pos m)
            exact lt_of_lt_of_le hltc (Nat.add_le_add_left hKle W_cur)
          · have ht_sub : t = (Δ₁ + Δ₂ + Δ₃) + (t - (Δ₁ + Δ₂ + Δ₃)) := by omega
            rw [ht_sub, lpTMStep_iter_add_seq, hstep123, ← hW_fin_eq]
            exact hwh' (t - (Δ₁ + Δ₂ + Δ₃)) (by omega)

private lemma lp_expand_phase (P : LogspaceProg) (K n : ℕ) :
    let r0 : Fin P.numRegs := ⟨0, NeZero.pos P.numRegs⟩
    let W_final := (2 * K + 1) * (Nat.log 2 n + 1)
    ∃ T wt,
      lpTMRun P K n T =
        { state := .dispatch ⟨0, NeZero.pos P.numStates⟩
          inputHead := n + 1
          workHead := 0
          workTape := wt
          out := [] } ∧
      lpWellFormed W_final wt (fun _ => false) ∧
      lpTapeVal wt W_final r0 = n ∧
      (∀ r ≠ r0, lpTapeVal wt W_final r = 0) ∧
      ∀ t ≤ T, (lpTMRun P K n t).workHead < W_final := by
  intro r0 W_final
  obtain ⟨T_scan, wt_scan, hrun_scan, hwf_scan, hval_scan, hoth_scan, hwh_scan⟩ :=
    lp_scan_phase P K n
  by_cases hK : K = 0
  · subst hK
    have hWf : W_final = Nat.log 2 n + 1 := by simp [W_final]
    simp only [↓reduceIte] at hrun_scan
    refine ⟨T_scan, wt_scan, hrun_scan, ?_, ?_, ?_, ?_⟩
    · rw [hWf]; exact hwf_scan
    · rw [hWf]; exact hval_scan
    · intro r hr; rw [hWf]; exact hoth_scan r hr
    · intro t ht; rw [hWf]; exact hwh_scan t ht
  · have hK_pos : 0 < K := Nat.pos_of_ne_zero hK
    simp only [hK, ↓reduceIte] at hrun_scan
    let W_scan := Nat.log 2 n + 1
    let fCell : LP_Cell P.numRegs → Unit → LP_Cell P.numRegs := fun c _ => { c with scratch := true }
    let fState : LP_Cell P.numRegs → Unit → Unit := fun _ _ => ()
    obtain ⟨hmark_end, hwf_m, _, _, hwh_m⟩ :=
      lp_fwd_run (P := P) (K := K) (n := n) (fun _ : Unit => .markAll) (fun _ : Unit => .expFind)
        fCell fState (fun _ => by intro h; cases h) (fun _ sym cell => by simp [lpStep, fCell])
        W_scan (fun _ => false) (fun _ => true)
        (fun k cell _ hk _ => ⟨rfl, rfl, rfl, rfl⟩)
        (n + 1) [] (W_scan - 1) (by omega) () wt_scan hwf_scan
    rw [show W_scan - 1 - (W_scan - 1) = 0 by omega, show W_scan - 1 + 1 = W_scan by omega]
      at hmark_end hwf_m hwh_m
    let wt_m := (lpFwdSim fCell fState W_scan W_scan () wt_scan).2
    have hwf_m' : lpWellFormed W_scan wt_m (fun i => decide (i < W_scan)) := by
      refine ⟨hwf_m.1, fun k hk => ?_⟩
      have hok := hwf_m.2 k hk
      refine ⟨hok.1, hok.2.1, hok.2.2.1, ?_⟩
      rw [hok.2.2.2]
      simp [hk]
    have hbits_m : ∀ wt' m,
        ∀ i < W_scan, ((lpFwdSim fCell fState W_scan m () wt').2 i).bits = (wt' i).bits := by
      intro wt' m
      induction m generalizing wt' with
      | zero => intro _ _; rfl
      | succ m ihm =>
        intro i hi
        simp only [lpFwdSim]
        rw [ihm _ i hi]
        by_cases hieq : i = W_scan - 1 - m
        · subst hieq; simp [fCell]
        · rw [if_neg hieq]
    have hval_m : ∀ r : Fin P.numRegs, lpTapeVal wt_m W_scan r = lpTapeVal wt_scan W_scan r := by
      intro r
      refine lpTapeVal_congr fun i hi => ?_
      exact congrFun (hbits_m wt_scan W_scan i hi) r
    obtain ⟨T_exp, wt_fin, hexp_end, hwf_fin, hval_fin, hwh_exp⟩ :=
      lp_expLoop_run (P := P) (K := K) (n := n) hK_pos (n + 1) [] W_scan W_scan le_rfl
        (Nat.succ_pos _) wt_m hwf_m'
    have hWf_eq : W_scan + 2 * K * W_scan = W_final := by
      dsimp [W_scan, W_final]; ring
    have hW_scan_le : W_scan ≤ W_final := by dsimp [W_scan, W_final]; nlinarith
    refine ⟨T_scan + W_scan + T_exp, wt_fin, ?_, ?_, ?_, ?_, ?_⟩
    · rw [lpTMRun_add, lpTMRun_add, hrun_scan, hmark_end]
      simpa [wt_m] using hexp_end
    · simpa [hWf_eq] using hwf_fin
    · rw [← hWf_eq, hval_fin r0, hval_m r0, hval_scan]
    · intro r hr
      rw [← hWf_eq, hval_fin r, hval_m r, hoth_scan r hr]
    · intro t ht
      by_cases h1 : t ≤ T_scan
      · exact lt_of_lt_of_le (hwh_scan t h1) hW_scan_le
      · by_cases h2 : t ≤ T_scan + W_scan
        · have ht_sub : t = T_scan + (t - T_scan) := by omega
          rw [ht_sub, lpTMRun_add, hrun_scan]
          exact lt_of_lt_of_le (hwh_m (t - T_scan) (by omega)) hW_scan_le
        · have ht_sub : t = (T_scan + W_scan) + (t - (T_scan + W_scan)) := by omega
          rw [ht_sub, lpTMRun_add, lpTMRun_add, hrun_scan, hmark_end]
          rw [← hWf_eq]
          exact hwh_exp (t - (T_scan + W_scan)) (by omega)

private lemma lp_exec_step (P : LogspaceProg) (K n W : ℕ) (scr : ℕ → Bool)
    (inH : ℕ) (cfg : ProgConfig P.numRegs P.numStates)
    (hne : P.instr cfg.pc ≠ .halt)
    (hnext : ∀ r : Fin P.numRegs, (P.stepConfig cfg).regs r < 2 ^ W)
    (wt : ℕ → LP_Cell P.numRegs) (hwf : lpWellFormed W wt scr)
    (hvals : ∀ r : Fin P.numRegs, lpTapeVal wt W r = cfg.regs r) :
    let cfg' := P.stepConfig cfg
    let tm0 : LP_TMConfig P K :=
      { state := .dispatch cfg.pc, inputHead := inH, workHead := 0, workTape := wt, out := cfg.out }
    ∃ Δ wt',
      Nat.iterate (lpTMStep P K n) Δ tm0 =
        { state := .dispatch cfg'.pc, inputHead := inH, workHead := 0, workTape := wt', out := cfg'.out } ∧
      lpWellFormed W wt' scr ∧
      (∀ r : Fin P.numRegs, lpTapeVal wt' W r = cfg'.regs r) ∧
      ∀ t ≤ Δ, (Nat.iterate (lpTMStep P K n) t tm0).workHead < W := by
  intro cfg' tm0
  have hW : 0 < W := hwf.1
  have hscr_out : (fun i => if 0 ≤ i ∧ i < W then scr i else scr i) = scr := by
    funext i; split_ifs <;> rfl
  cases hinstr : P.instr cfg.pc with
  | halt => exact absurd hinstr hne
  | loadConst r val next =>
    have hcfg' : cfg' = { cfg with pc := next, regs := fun k => if k = r then val else cfg.regs k } := by
      simp [cfg', LogspaceProg.stepConfig, hinstr]
    have hval_le : val ≤ lpMaxConst P := lpMaxConst_le hinstr
    have hmin : min val (lpMaxConst P) = val := min_eq_left hval_le
    let v0 : Fin (lpMaxConst P + 1) := ⟨val, Nat.lt_succ_of_le hval_le⟩
    have h1 : lpTMStep P K n tm0 =
        { state := .loadConstFwd r next v0, inputHead := inH, workHead := 0,
          workTape := wt, out := cfg.out } := by
      refine (lpTMStep_of P K n (.dispatch cfg.pc) (.loadConstFwd r next v0) inH 0 wt cfg.out
        (by intro h; cases h) .stay (wt 0) .stay none ?_).trans ?_
      · simp [lpStep, hinstr, v0, hmin]
      · simp [moveInputHead, moveWorkHead, fun_ite_self_eq]
    let fCell : LP_Cell P.numRegs → Fin (lpMaxConst P + 1) → LP_Cell P.numRegs := fun cell v =>
      { cell with bits := fun k => if k = r then decide (v.1 % 2 = 1) else cell.bits k }
    let fState : LP_Cell P.numRegs → Fin (lpMaxConst P + 1) → Fin (lpMaxConst P + 1) := fun _ v =>
      ⟨v.1 / 2, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) v.2⟩
    obtain ⟨hfwd_end, hwf_f, _, _, hwh_f⟩ :=
      lp_fwd_run (P := P) (K := K) (n := n)
        (fun v => .loadConstFwd r next v) (fun _ => .zeroRewind next)
        fCell fState (fun _ => by intro h; cases h)
        (fun v sym cell => by simp [lpStep, fCell, fState])
        W scr scr (fun _ _ _ _ hcs => ⟨rfl, rfl, rfl, hcs⟩)
        inH cfg.out (W - 1) (by omega) v0 wt hwf
    rw [show W - 1 - (W - 1) = 0 by omega, show W - 1 + 1 = W by omega]
      at hfwd_end hwf_f hwh_f
    rw [hscr_out] at hwf_f
    let res := lpFwdSim fCell fState W W v0 wt
    obtain ⟨hpres_f, hsum_f⟩ := lp_fwd_loadConst_invariant r W (lpMaxConst P) W le_rfl v0 wt
    rw [Nat.sub_self] at hpres_f hsum_f
    rw [pow_zero, one_mul] at hsum_f
    have hval_lt : val < 2 ^ W := by
      simpa [LogspaceProg.stepConfig, hinstr] using hnext r
    have hrem0 : res.1.1 = 0 := by
      by_contra h
      have hge1 : 1 ≤ res.1.1 := Nat.pos_of_ne_zero h
      have h2ge : 2 ^ W ≤ 2 ^ W * res.1.1 := Nat.le_mul_of_pos_right _ hge1
      have : val ≥ 2 ^ W := by
        calc val = v0.1 := rfl
        _ = lpTapeValRange res.2 0 W r + 2 ^ W * res.1.1 := hsum_f.symm
        _ ≥ 2 ^ W * res.1.1 := Nat.le_add_left _ _
        _ ≥ 2 ^ W := h2ge
      omega
    have hres_val : lpTapeVal res.2 W r = val := by
      rw [lpTapeVal_eq_range]
      have hv0 : v0.1 = val := rfl
      have hmul0 : 2 ^ W * res.1.1 = 0 := by rw [hrem0, mul_zero]
      dsimp only [res] at hmul0 ⊢
      rw [hv0, hmul0, add_zero] at hsum_f
      exact hsum_f
    obtain ⟨hrew_end, hwh_rew⟩ :=
      lp_rewind_run (P := P) (K := K) (n := n) (.zeroRewind next) (.dispatch next) .stay
        (by intro h; cases h)
        (fun sym cell => by simp [lpStep]) W res.2 scr hwf_f inH cfg.out (W - 1) (by omega)
    rw [show W - 1 + 1 = W by omega] at hrew_end hwh_rew
    refine ⟨1 + W + W, res.2, ?_, hwf_f, ?_, ?_⟩
    · rw [lpTMStep_iter_add_seq, lpTMStep_iter_add_seq, Function.iterate_one, h1, hfwd_end]
      simpa [hcfg', moveInputHead, res] using hrew_end
    · intro r'
      rw [hcfg']; dsimp
      split_ifs with hr'
      · subst hr'; exact hres_val
      · rw [← hvals r']
        exact lpTapeVal_congr fun i hi => hpres_f i (Nat.zero_le i) hi r' hr'
    · intro t ht
      by_cases h1t : t = 0
      · subst h1t; exact hW
      · by_cases h2t : t ≤ 1 + W
        · have ht_sub : t = 1 + (t - 1) := by omega
          rw [ht_sub, lpTMStep_iter_add_seq, Function.iterate_one, h1]
          exact hwh_f (t - 1) (by omega)
        · have ht_sub : t = (1 + W) + (t - (1 + W)) := by omega
          rw [ht_sub, lpTMStep_iter_add_seq, lpTMStep_iter_add_seq, Function.iterate_one, h1, hfwd_end]
          exact hwh_rew (t - (1 + W)) (by omega)
  | copy dst src next =>
    have hcfg' : cfg' = { cfg with pc := next, regs := fun k => if k = dst then cfg.regs src else cfg.regs k } := by
      simp [cfg', LogspaceProg.stepConfig, hinstr]
    have h1 : lpTMStep P K n tm0 =
        { state := .copyFwd dst src next, inputHead := inH, workHead := 0,
          workTape := wt, out := cfg.out } := by
      refine (lpTMStep_of P K n (.dispatch cfg.pc) (.copyFwd dst src next) inH 0 wt cfg.out
        (by intro h; cases h) .stay (wt 0) .stay none ?_).trans ?_
      · simp [lpStep, hinstr]
      · simp [moveInputHead, moveWorkHead, fun_ite_self_eq]
    let fCell : LP_Cell P.numRegs → Unit → LP_Cell P.numRegs := fun cell _ =>
      { cell with bits := fun k => if k = dst then cell.bits src else cell.bits k }
    let fState : LP_Cell P.numRegs → Unit → Unit := fun _ _ => ()
    obtain ⟨hfwd_end, hwf_f, _, _, hwh_f⟩ :=
      lp_fwd_run (P := P) (K := K) (n := n)
        (fun _ : Unit => .copyFwd dst src next) (fun _ : Unit => .zeroRewind next)
        fCell fState        (fun _ => by intro h; cases h)
        (fun _ sym cell => by simp [lpStep, fCell])
        W scr scr (fun _ _ _ _ hcs => ⟨rfl, rfl, rfl, hcs⟩)
        inH cfg.out (W - 1) (by omega) () wt hwf
    rw [show W - 1 - (W - 1) = 0 by omega, show W - 1 + 1 = W by omega]
      at hfwd_end hwf_f hwh_f
    rw [hscr_out] at hwf_f
    let res := lpFwdSim fCell fState W W () wt
    obtain ⟨hpres_f, hsum_f⟩ := lp_fwd_copy_invariant dst src W W le_rfl wt
    rw [Nat.sub_self] at hpres_f hsum_f
    obtain ⟨hrew_end, hwh_rew⟩ :=
      lp_rewind_run (P := P) (K := K) (n := n) (.zeroRewind next) (.dispatch next) .stay
        (by intro h; cases h)
        (fun sym cell => by simp [lpStep]) W res.2 scr hwf_f inH cfg.out (W - 1) (by omega)
    rw [show W - 1 + 1 = W by omega] at hrew_end hwh_rew
    refine ⟨1 + W + W, res.2, ?_, hwf_f, ?_, ?_⟩
    · rw [lpTMStep_iter_add_seq, lpTMStep_iter_add_seq, Function.iterate_one, h1, hfwd_end]
      simpa [hcfg', moveInputHead, res] using hrew_end
    · intro r'
      rw [hcfg']; dsimp
      split_ifs with hr'
      · subst hr'
        rw [lpTapeVal_eq_range, hsum_f, ← lpTapeVal_eq_range, hvals src]
      · rw [← hvals r']
        exact lpTapeVal_congr fun i hi => hpres_f i (Nat.zero_le i) hi r' hr'
    · intro t ht
      by_cases h1t : t = 0
      · subst h1t; exact hW
      · by_cases h2t : t ≤ 1 + W
        · have ht_sub : t = 1 + (t - 1) := by omega
          rw [ht_sub, lpTMStep_iter_add_seq, Function.iterate_one, h1]
          exact hwh_f (t - 1) (by omega)
        · have ht_sub : t = (1 + W) + (t - (1 + W)) := by omega
          rw [ht_sub, lpTMStep_iter_add_seq, lpTMStep_iter_add_seq, Function.iterate_one, h1, hfwd_end]
          exact hwh_rew (t - (1 + W)) (by omega)
  | add dst src next =>
    have hcfg' : cfg' =
        { cfg with pc := next, regs := fun k => if k = dst then cfg.regs dst + cfg.regs src else cfg.regs k } := by
      simp [cfg', LogspaceProg.stepConfig, hinstr]
    have h1 : lpTMStep P K n tm0 =
        { state := .addFwd dst src next false, inputHead := inH, workHead := 0,
          workTape := wt, out := cfg.out } := by
      refine (lpTMStep_of P K n (.dispatch cfg.pc) (.addFwd dst src next false) inH 0 wt cfg.out
        (by intro h; cases h) .stay (wt 0) .stay none ?_).trans ?_
      · simp [lpStep, hinstr]
      · simp [moveInputHead, moveWorkHead, fun_ite_self_eq]
    let fCell : LP_Cell P.numRegs → Bool → LP_Cell P.numRegs := fun cell carry =>
      let a := cell.bits dst
      let b := cell.bits src
      let sumBit := xor (xor a b) carry
      { cell with bits := fun k => if k = dst then sumBit else cell.bits k }
    let fState : LP_Cell P.numRegs → Bool → Bool := fun cell carry =>
      let a := cell.bits dst
      let b := cell.bits src
      (a && b) || (carry && (a || b))
    obtain ⟨hfwd_end, hwf_f, _, _, hwh_f⟩ :=
      lp_fwd_run (P := P) (K := K) (n := n)
        (fun c => .addFwd dst src next c) (fun _ => .zeroRewind next)
        fCell fState (fun _ => by intro h; cases h)
        (fun _ sym cell => by simp [lpStep, fCell, fState])
        W scr scr (fun _ _ _ _ hcs => ⟨rfl, rfl, rfl, hcs⟩)
        inH cfg.out (W - 1) (by omega) false wt hwf
    rw [show W - 1 - (W - 1) = 0 by omega, show W - 1 + 1 = W by omega]
      at hfwd_end hwf_f hwh_f
    rw [hscr_out] at hwf_f
    let res := lpFwdSim fCell fState W W false wt
    obtain ⟨hpres_f, hsum_f⟩ := lp_fwd_add_invariant dst src W W le_rfl false wt
    rw [Nat.sub_self] at hpres_f hsum_f
    rw [if_neg Bool.false_ne_true, add_zero] at hsum_f
    have hadd_lt : cfg.regs dst + cfg.regs src < 2 ^ W := by
      simpa [LogspaceProg.stepConfig, hinstr] using hnext dst
    rw [← lpTapeVal_eq_range _ W dst, ← lpTapeVal_eq_range wt W dst, ← lpTapeVal_eq_range wt W src,
      hvals dst, hvals src] at hsum_f
    have hcarry_false : res.1 = false := by
      by_contra h
      have ht : res.1 = true := Bool.eq_true_of_not_eq_false h
      rw [ht, if_pos rfl] at hsum_f
      omega
    have hres_val : lpTapeVal res.2 W dst = cfg.regs dst + cfg.regs src := by
      rw [hcarry_false, if_neg Bool.false_ne_true, add_zero] at hsum_f
      dsimp only [res]
      exact hsum_f
    obtain ⟨hrew_end, hwh_rew⟩ :=
      lp_rewind_run (P := P) (K := K) (n := n) (.zeroRewind next) (.dispatch next) .stay
        (by intro h; cases h)
        (fun sym cell => by simp [lpStep]) W res.2 scr hwf_f inH cfg.out (W - 1) (by omega)
    rw [show W - 1 + 1 = W by omega] at hrew_end hwh_rew
    refine ⟨1 + W + W, res.2, ?_, hwf_f, ?_, ?_⟩
    · rw [lpTMStep_iter_add_seq, lpTMStep_iter_add_seq, Function.iterate_one, h1, hfwd_end]
      simpa [hcfg', moveInputHead, res] using hrew_end
    · intro r'
      rw [hcfg']; dsimp
      split_ifs with hr'
      · subst hr'; exact hres_val
      · rw [← hvals r']
        exact lpTapeVal_congr fun i hi => hpres_f i (Nat.zero_le i) hi r' hr'
    · intro t ht
      by_cases h1t : t = 0
      · subst h1t; exact hW
      · by_cases h2t : t ≤ 1 + W
        · have ht_sub : t = 1 + (t - 1) := by omega
          rw [ht_sub, lpTMStep_iter_add_seq, Function.iterate_one, h1]
          exact hwh_f (t - 1) (by omega)
        · have ht_sub : t = (1 + W) + (t - (1 + W)) := by omega
          rw [ht_sub, lpTMStep_iter_add_seq, lpTMStep_iter_add_seq, Function.iterate_one, h1, hfwd_end]
          exact hwh_rew (t - (1 + W)) (by omega)
  | sub dst src next =>
    have hcfg' : cfg' =
        { cfg with pc := next, regs := fun k => if k = dst then cfg.regs dst - cfg.regs src else cfg.regs k } := by
      simp [cfg', LogspaceProg.stepConfig, hinstr]
    have h1 : lpTMStep P K n tm0 =
        { state := .subFwd dst src next false, inputHead := inH, workHead := 0,
          workTape := wt, out := cfg.out } := by
      refine (lpTMStep_of P K n (.dispatch cfg.pc) (.subFwd dst src next false) inH 0 wt cfg.out
        (by intro h; cases h) .stay (wt 0) .stay none ?_).trans ?_
      · simp [lpStep, hinstr]
      · simp [moveInputHead, moveWorkHead, fun_ite_self_eq]
    let fCell : LP_Cell P.numRegs → Bool → LP_Cell P.numRegs := fun cell borrow =>
      let a := cell.bits dst
      let b := cell.bits src
      let diffBit := xor (xor a b) borrow
      { cell with bits := fun k => if k = dst then diffBit else cell.bits k }
    let fState : LP_Cell P.numRegs → Bool → Bool := fun cell borrow =>
      let a := cell.bits dst
      let b := cell.bits src
      (!a && (b || borrow)) || (b && borrow)
    let endQ : Bool → LP_State P.numRegs P.numStates (lpMaxConst P) K := fun bor =>
      if bor then .subClearBwd dst next else .zeroRewind next
    obtain ⟨hfwd_end, hwf_f, _, _, hwh_f⟩ :=
      lp_fwd_run (P := P) (K := K) (n := n)
        (fun b => .subFwd dst src next b) endQ
        fCell fState (fun _ => by intro h; cases h)
        (fun b sym cell => by
          by_cases he : cell.isEnd = true
          · simp only [lpStep, he, ↓reduceIte, endQ, fCell, fState]; split_ifs <;> rfl
          · have he' : cell.isEnd = false := Bool.eq_false_iff.mpr he
            simp only [lpStep, he', Bool.false_eq_true, ↓reduceIte, fCell, fState])
        W scr scr (fun _ _ _ _ hcs => ⟨rfl, rfl, rfl, hcs⟩)
        inH cfg.out (W - 1) (by omega) false wt hwf
    rw [show W - 1 - (W - 1) = 0 by omega, show W - 1 + 1 = W by omega]
      at hfwd_end hwf_f hwh_f
    rw [hscr_out] at hwf_f
    let res := lpFwdSim fCell fState W W false wt
    obtain ⟨hpres_f, hsum_f⟩ := lp_fwd_sub_invariant dst src W W le_rfl false wt
    rw [Nat.sub_self] at hpres_f hsum_f
    rw [if_neg Bool.false_ne_true, add_zero] at hsum_f
    rw [← lpTapeVal_eq_range, ← lpTapeVal_eq_range, ← lpTapeVal_eq_range, hvals dst, hvals src] at hsum_f
    by_cases hbor : res.1 = false
    · have hres_val : lpTapeVal res.2 W dst = cfg.regs dst - cfg.regs src := by
        rw [hbor, if_neg Bool.false_ne_true, add_zero] at hsum_f
        dsimp only [res, fCell, fState] at *
        omega
      have hendQ : endQ res.1 = .zeroRewind next := by simp [endQ, hbor]
      obtain ⟨hrew_end, hwh_rew⟩ :=
        lp_rewind_run (P := P) (K := K) (n := n) (.zeroRewind next) (.dispatch next) .stay
          (by intro h; cases h)
          (fun sym cell => by simp [lpStep]) W res.2 scr hwf_f inH cfg.out (W - 1) (by omega)
      rw [show W - 1 + 1 = W by omega] at hrew_end hwh_rew
      refine ⟨1 + W + W, res.2, ?_, hwf_f, ?_, ?_⟩
      · rw [lpTMStep_iter_add_seq, lpTMStep_iter_add_seq, Function.iterate_one, h1, hfwd_end]
        rw [show (lpFwdSim fCell fState W W false wt).1 = res.1 from rfl, hendQ]
        simpa [hcfg', moveInputHead, res] using hrew_end
      · intro r'
        rw [hcfg']; dsimp
        split_ifs with hr'
        · subst hr'; exact hres_val
        · rw [← hvals r']
          exact lpTapeVal_congr fun i hi => hpres_f i (Nat.zero_le i) hi r' hr'
      · intro t ht
        by_cases h1t : t = 0
        · subst h1t; exact hW
        · by_cases h2t : t ≤ 1 + W
          · have ht_sub : t = 1 + (t - 1) := by omega
            rw [ht_sub, lpTMStep_iter_add_seq, Function.iterate_one, h1]
            exact hwh_f (t - 1) (by omega)
          · have ht_sub : t = (1 + W) + (t - (1 + W)) := by omega
            rw [ht_sub, lpTMStep_iter_add_seq, lpTMStep_iter_add_seq, Function.iterate_one, h1, hfwd_end]
            rw [show (lpFwdSim fCell fState W W false wt).1 = res.1 from rfl, hendQ]
            exact hwh_rew (t - (1 + W)) (by omega)
    · have hbor_t : res.1 = true := Bool.eq_true_of_not_eq_false hbor
      have hres_lt : lpTapeVal res.2 W dst < 2 ^ W := lpTapeVal_lt_pow res.2 W dst
      have hsub0 : cfg.regs dst - cfg.regs src = 0 := by
        rw [hbor_t, if_pos rfl] at hsum_f
        dsimp only [res, fCell, fState] at *
        omega
      have hendQ : endQ res.1 = .subClearBwd dst next := by simp [endQ, hbor_t]
      let gCell : LP_Cell P.numRegs → Unit → LP_Cell P.numRegs := fun cell _ =>
        { cell with bits := fun k => if k = dst then false else cell.bits k }
      let gState : LP_Cell P.numRegs → Unit → Unit := fun _ _ => ()
      obtain ⟨hbwd_end, hwf_b, _, hwh_b⟩ :=
        lp_bwd_run (P := P) (K := K) (n := n)
          (fun _ : Unit => .subClearBwd dst next) (fun _ : Unit => .dispatch next)
          gCell gState (fun _ => by intro h; cases h)
          (fun _ sym cell => by simp [lpStep, gCell])
          (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩)
          W scr inH cfg.out (W - 1) (by omega) () res.2 hwf_f
      rw [show W - 1 + 1 = W by omega] at hbwd_end hwh_b
      let resB := lpBwdSim gCell gState (W - 1) () res.2
      obtain ⟨hpres_b, hclr_b⟩ := lp_bwd_clear_invariant dst (W - 1) res.2
      rw [show W - 1 + 1 = W by omega] at hclr_b
      refine ⟨1 + W + W, resB.2, ?_, hwf_b, ?_, ?_⟩
      · rw [lpTMStep_iter_add_seq, lpTMStep_iter_add_seq, Function.iterate_one, h1, hfwd_end]
        rw [show (lpFwdSim fCell fState W W false wt).1 = res.1 from rfl, hendQ]
        simpa [hcfg', res, resB] using hbwd_end
      · intro r'
        rw [hcfg']; dsimp
        split_ifs with hr'
        · subst hr'; rw [hsub0]; exact hclr_b
        · rw [← hvals r']
          refine lpTapeVal_congr fun i hi => ?_
          rw [hpres_b i (by omega) r' hr', hpres_f i (Nat.zero_le i) hi r' hr']
      · intro t ht
        by_cases h1t : t = 0
        · subst h1t; exact hW
        · by_cases h2t : t ≤ 1 + W
          · have ht_sub : t = 1 + (t - 1) := by omega
            rw [ht_sub, lpTMStep_iter_add_seq, Function.iterate_one, h1]
            exact hwh_f (t - 1) (by omega)
          · have ht_sub : t = (1 + W) + (t - (1 + W)) := by omega
            rw [ht_sub, lpTMStep_iter_add_seq, lpTMStep_iter_add_seq, Function.iterate_one, h1, hfwd_end]
            rw [show (lpFwdSim fCell fState W W false wt).1 = res.1 from rfl, hendQ]
            exact hwh_b (t - (1 + W)) (by omega)
  | shl1 r next =>
    have hcfg' : cfg' =
        { cfg with pc := next, regs := fun k => if k = r then 2 * cfg.regs r else cfg.regs k } := by
      simp [cfg', LogspaceProg.stepConfig, hinstr]
    have h1 : lpTMStep P K n tm0 =
        { state := .shl1Fwd r next false, inputHead := inH, workHead := 0,
          workTape := wt, out := cfg.out } := by
      refine (lpTMStep_of P K n (.dispatch cfg.pc) (.shl1Fwd r next false) inH 0 wt cfg.out
        (by intro h; cases h) .stay (wt 0) .stay none ?_).trans ?_
      · simp [lpStep, hinstr]
      · simp [moveInputHead, moveWorkHead, fun_ite_self_eq]
    let fCell : LP_Cell P.numRegs → Bool → LP_Cell P.numRegs := fun cell carry =>
      { cell with bits := fun k => if k = r then carry else cell.bits k }
    let fState : LP_Cell P.numRegs → Bool → Bool := fun cell _ => cell.bits r
    obtain ⟨hfwd_end, hwf_f, _, _, hwh_f⟩ :=
      lp_fwd_run (P := P) (K := K) (n := n)
        (fun c => .shl1Fwd r next c) (fun _ => .zeroRewind next)
        fCell fState (fun _ => by intro h; cases h)
        (fun _ sym cell => by simp [lpStep, fCell, fState])
        W scr scr (fun _ _ _ _ hcs => ⟨rfl, rfl, rfl, hcs⟩)
        inH cfg.out (W - 1) (by omega) false wt hwf
    rw [show W - 1 - (W - 1) = 0 by omega, show W - 1 + 1 = W by omega]
      at hfwd_end hwf_f hwh_f
    rw [hscr_out] at hwf_f
    let res := lpFwdSim fCell fState W W false wt
    obtain ⟨hpres_f, hsum_f⟩ := lp_fwd_shl1_invariant r W W le_rfl false wt
    rw [Nat.sub_self] at hpres_f hsum_f
    rw [if_neg Bool.false_ne_true, add_zero] at hsum_f
    have hshl_lt : 2 * cfg.regs r < 2 ^ W := by
      simpa [LogspaceProg.stepConfig, hinstr] using hnext r
    have hcarry_false : res.1 = false := by
      by_contra h
      have ht : res.1 = true := Bool.eq_true_of_not_eq_false h
      rw [ht, if_pos rfl, ← lpTapeVal_eq_range, ← lpTapeVal_eq_range, hvals r] at hsum_f
      omega
    have hres_val : lpTapeVal res.2 W r = 2 * cfg.regs r := by
      rw [hcarry_false, if_neg Bool.false_ne_true, add_zero] at hsum_f
      rw [lpTapeVal_eq_range, hsum_f, ← lpTapeVal_eq_range, hvals r]
    obtain ⟨hrew_end, hwh_rew⟩ :=
      lp_rewind_run (P := P) (K := K) (n := n) (.zeroRewind next) (.dispatch next) .stay
        (by intro h; cases h)
        (fun sym cell => by simp [lpStep]) W res.2 scr hwf_f inH cfg.out (W - 1) (by omega)
    rw [show W - 1 + 1 = W by omega] at hrew_end hwh_rew
    refine ⟨1 + W + W, res.2, ?_, hwf_f, ?_, ?_⟩
    · rw [lpTMStep_iter_add_seq, lpTMStep_iter_add_seq, Function.iterate_one, h1, hfwd_end]
      simpa [hcfg', moveInputHead, res] using hrew_end
    · intro r'
      rw [hcfg']; dsimp
      split_ifs with hr'
      · subst hr'; exact hres_val
      · rw [← hvals r']
        exact lpTapeVal_congr fun i hi => hpres_f i (Nat.zero_le i) hi r' hr'
    · intro t ht
      by_cases h1t : t = 0
      · subst h1t; exact hW
      · by_cases h2t : t ≤ 1 + W
        · have ht_sub : t = 1 + (t - 1) := by omega
          rw [ht_sub, lpTMStep_iter_add_seq, Function.iterate_one, h1]
          exact hwh_f (t - 1) (by omega)
        · have ht_sub : t = (1 + W) + (t - (1 + W)) := by omega
          rw [ht_sub, lpTMStep_iter_add_seq, lpTMStep_iter_add_seq, Function.iterate_one, h1, hfwd_end]
          exact hwh_rew (t - (1 + W)) (by omega)
  | shr1 r next =>
    have hcfg' : cfg' =
        { cfg with pc := next, regs := fun k => if k = r then cfg.regs r / 2 else cfg.regs k } := by
      simp [cfg', LogspaceProg.stepConfig, hinstr]
    have h1 : lpTMStep P K n tm0 =
        { state := .shr1Seek r next, inputHead := inH, workHead := 0,
          workTape := wt, out := cfg.out } := by
      refine (lpTMStep_of P K n (.dispatch cfg.pc) (.shr1Seek r next) inH 0 wt cfg.out
        (by intro h; cases h) .stay (wt 0) .stay none ?_).trans ?_
      · simp [lpStep, hinstr]
      · simp [moveInputHead, moveWorkHead, fun_ite_self_eq]
    obtain ⟨hseek_end, hwh_seek⟩ :=
      lp_seekEnd_run (P := P) (K := K) (n := n) (.shr1Seek r next) (.shr1Bwd r next false)
        (by intro h; cases h)
        (fun sym cell => by simp [lpStep]) W scr inH cfg.out 0 hW wt hwf
    rw [Nat.sub_zero] at hseek_end hwh_seek
    let gCell : LP_Cell P.numRegs → Bool → LP_Cell P.numRegs := fun cell carry =>
      { cell with bits := fun k => if k = r then carry else cell.bits k }
    let gState : LP_Cell P.numRegs → Bool → Bool := fun cell _ => cell.bits r
    obtain ⟨hbwd_end, hwf_b, _, hwh_b⟩ :=
      lp_bwd_run (P := P) (K := K) (n := n)
        (fun c => .shr1Bwd r next c) (fun _ => .dispatch next)
        gCell gState (fun _ => by intro h; cases h)
        (fun _ sym cell => by simp [lpStep, gCell, gState])
        (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩)
        W scr inH cfg.out (W - 1) (by omega) false wt hwf
    rw [show W - 1 + 1 = W by omega] at hbwd_end hwh_b
    let res := lpBwdSim gCell gState (W - 1) false wt
    obtain ⟨hpres_b, hsum_b⟩ := lp_bwd_shr1_invariant r (W - 1) false wt
    rw [show W - 1 + 1 = W by omega, if_neg Bool.false_ne_true, add_zero, hvals r] at hsum_b
    have hres_val : lpTapeVal res.2 W r = cfg.regs r / 2 := by
      dsimp only [res, gCell, gState] at *
      split_ifs at hsum_b <;> omega
    refine ⟨1 + W + W, res.2, ?_, hwf_b, ?_, ?_⟩
    · rw [lpTMStep_iter_add_seq, lpTMStep_iter_add_seq, Function.iterate_one, h1, hseek_end]
      simpa [hcfg', res] using hbwd_end
    · intro r'
      rw [hcfg']; dsimp
      split_ifs with hr'
      · subst hr'; exact hres_val
      · rw [← hvals r']
        exact lpTapeVal_congr fun i hi => hpres_b i (by omega) r' hr'
    · intro t ht
      by_cases h1t : t = 0
      · subst h1t; exact hW
      · by_cases h2t : t ≤ 1 + W
        · have ht_sub : t = 1 + (t - 1) := by omega
          rw [ht_sub, lpTMStep_iter_add_seq, Function.iterate_one, h1]
          exact hwh_seek (t - 1) (by omega)
        · have ht_sub : t = (1 + W) + (t - (1 + W)) := by omega
          rw [ht_sub, lpTMStep_iter_add_seq, lpTMStep_iter_add_seq, Function.iterate_one, h1, hseek_end]
          exact hwh_b (t - (1 + W)) (by omega)
  | lsbBranch r ifOdd ifEven =>
    have hcfg' : cfg' = { cfg with pc := if cfg.regs r % 2 = 1 then ifOdd else ifEven } := by
      simp [cfg', LogspaceProg.stepConfig, hinstr]
    have hmod : (wt 0).bits r = true ↔ cfg.regs r % 2 = 1 := by
      rw [← lpTapeVal_mod_two wt hW r, hvals r]
    have hpc_eq : (if (wt 0).bits r then ifOdd else ifEven) = cfg'.pc := by
      rw [hcfg']; dsimp
      by_cases h : cfg.regs r % 2 = 1
      · have ht := hmod.mpr h; simp [h, ht]
      · have hf : (wt 0).bits r = false := by
          cases hb : (wt 0).bits r
          · rfl
          · exact absurd (hmod.mp hb) h
        simp [h, hf]
    have h1 : lpTMStep P K n tm0 =
        { state := .dispatch cfg'.pc, inputHead := inH, workHead := 0,
          workTape := wt, out := cfg'.out } := by
      refine (lpTMStep_of P K n (.dispatch cfg.pc) (.dispatch cfg'.pc) inH 0 wt cfg.out
        (by intro h; cases h) .stay (wt 0) .stay none ?_).trans ?_
      · simp [lpStep, hinstr, hpc_eq]
      · simp [moveInputHead, moveWorkHead, fun_ite_self_eq, hcfg']
    refine ⟨1, wt, by rw [Function.iterate_one, h1], hwf, ?_, ?_⟩
    · intro r'; rw [hcfg']; exact hvals r'
    · intro t ht
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · exact hW
      · rw [Function.iterate_one, h1]; exact hW
  | zeroBranch r ifZero ifPos =>
    have hcfg' : cfg' = { cfg with pc := if cfg.regs r = 0 then ifZero else ifPos } := by
      simp [cfg', LogspaceProg.stepConfig, hinstr]
    have h1 : lpTMStep P K n tm0 =
        { state := .zeroFwd r ifZero ifPos true, inputHead := inH, workHead := 0,
          workTape := wt, out := cfg.out } := by
      refine (lpTMStep_of P K n (.dispatch cfg.pc) (.zeroFwd r ifZero ifPos true) inH 0 wt cfg.out
        (by intro h; cases h) .stay (wt 0) .stay none ?_).trans ?_
      · simp [lpStep, hinstr]
      · simp [moveInputHead, moveWorkHead, fun_ite_self_eq]
    let fCell : LP_Cell P.numRegs → Bool → LP_Cell P.numRegs := fun cell _ => cell
    let fState : LP_Cell P.numRegs → Bool → Bool := fun cell az => az && !(cell.bits r)
    obtain ⟨hfwd_end, hwf_f, _, _, hwh_f⟩ :=
      lp_fwd_run (P := P) (K := K) (n := n)
        (fun az => .zeroFwd r ifZero ifPos az) (fun az => .zeroRewind (if az then ifZero else ifPos))
        fCell fState (fun _ => by intro h; cases h)
        (fun _ sym cell => by simp [lpStep, fCell, fState])
        W scr scr (fun _ _ _ _ hcs => ⟨rfl, rfl, rfl, hcs⟩)
        inH cfg.out (W - 1) (by omega) true wt hwf
    rw [show W - 1 - (W - 1) = 0 by omega, show W - 1 + 1 = W by omega]
      at hfwd_end hwf_f hwh_f
    rw [hscr_out] at hwf_f
    let res := lpFwdSim fCell fState W W true wt
    obtain ⟨hwt_eq, hzero_iff⟩ := lp_fwd_zero_invariant r W W le_rfl true wt
    rw [Nat.sub_self, ← lpTapeVal_eq_range, hvals r] at hzero_iff
    have hres_pc : (if res.1 then ifZero else ifPos) = cfg'.pc := by
      rw [hcfg']; dsimp
      by_cases h0 : cfg.regs r = 0
      · have ht : res.1 = true := hzero_iff.mpr ⟨rfl, h0⟩
        simp [h0, ht]
      · have hf : res.1 = false := by
          cases hb : res.1
          · rfl
          · exact absurd (hzero_iff.mp hb).2 h0
        simp [h0, hf]
    obtain ⟨hrew_end, hwh_rew⟩ :=
      lp_rewind_run (P := P) (K := K) (n := n)
        (.zeroRewind cfg'.pc) (.dispatch cfg'.pc) .stay (by intro h; cases h)
        (fun sym cell => by simp [lpStep]) W res.2 scr hwf_f inH cfg.out (W - 1) (by omega)
    rw [show W - 1 + 1 = W by omega] at hrew_end hwh_rew
    refine ⟨1 + W + W, res.2, ?_, hwf_f, ?_, ?_⟩
    · rw [lpTMStep_iter_add_seq, lpTMStep_iter_add_seq, Function.iterate_one, h1, hfwd_end]
      rw [show (lpFwdSim fCell fState W W true wt).1 = res.1 from rfl, hres_pc]
      simpa [hcfg', moveInputHead, res] using hrew_end
    · intro r'
      rw [hcfg']; dsimp
      rw [show res.2 = wt from hwt_eq]
      exact hvals r'
    · intro t ht
      by_cases h1t : t = 0
      · subst h1t; exact hW
      · by_cases h2t : t ≤ 1 + W
        · have ht_sub : t = 1 + (t - 1) := by omega
          rw [ht_sub, lpTMStep_iter_add_seq, Function.iterate_one, h1]
          exact hwh_f (t - 1) (by omega)
        · have ht_sub : t = (1 + W) + (t - (1 + W)) := by omega
          rw [ht_sub, lpTMStep_iter_add_seq, lpTMStep_iter_add_seq, Function.iterate_one, h1, hfwd_end]
          rw [show (lpFwdSim fCell fState W W true wt).1 = res.1 from rfl, hres_pc]
          exact hwh_rew (t - (1 + W)) (by omega)
  | emit b next =>
    have hcfg' : cfg' = { cfg with pc := next, out := cfg.out ++ [b] } := by
      simp [cfg', LogspaceProg.stepConfig, hinstr]
    have h1 : lpTMStep P K n tm0 =
        { state := .dispatch cfg'.pc, inputHead := inH, workHead := 0,
          workTape := wt, out := cfg'.out } := by
      refine (lpTMStep_of P K n (.dispatch cfg.pc) (.dispatch cfg'.pc) inH 0 wt cfg.out
        (by intro h; cases h) .stay (wt 0) .stay (some b) ?_).trans ?_
      · simp [lpStep, hinstr, hcfg']
      · simp [moveInputHead, moveWorkHead, fun_ite_self_eq, hcfg']
    refine ⟨1, wt, by rw [Function.iterate_one, h1], hwf, ?_, ?_⟩
    · intro r'; rw [hcfg']; exact hvals r'
    · intro t ht
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · exact hW
      · rw [Function.iterate_one, h1]; exact hW

theorem logspaceProg_compile_to_TM (P : LogspaceProg) (K : ℕ) :
    ∃ (M : LogspaceTM) (c_sp : ℕ), ∀ (n T : ℕ) (target : List Bool),
      P.RunsInBound n K T target →
      M.ComputesInSpace n (c_sp * Nat.log 2 (n + 2)) target := by
  refine ⟨lpTM P K, 4 * K + 2, fun n T target hrun => ?_⟩
  rcases hrun with ⟨hhalt, hout, hbound⟩
  let W := (2 * K + 1) * (Nat.log 2 n + 1)
  have hW_lt_sp : W ≤ (4 * K + 2) * Nat.log 2 (n + 2) := by
    have hlog1 : 1 ≤ Nat.log 2 (n + 2) :=
      (show (1 : ℕ) = Nat.log 2 2 by decide) ▸ Nat.log_mono_right (b := 2) (by omega)
    have hlog2 : Nat.log 2 n ≤ Nat.log 2 (n + 2) :=
      Nat.log_mono_right (by omega)
    dsimp [W]
    nlinarith
  have hpow_lt : (n + 2) ^ K < 2 ^ W := by
    by_cases hK : K = 0
    · subst hK
      have hWpos : 1 ≤ W := by dsimp [W]; omega
      have h2le : 2 ^ 1 ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hWpos
      exact lt_of_lt_of_le (by decide : 1 < 2 ^ 1) h2le
    · have hL : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
      have h2le : 2 ≤ 2 ^ (Nat.log 2 n + 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ Nat.log 2 n + 1 by omega)
      have hn2_lt : n + 2 < 2 ^ (Nat.log 2 n + 2) := by
        rw [pow_succ, mul_two]; omega
      have hpowK : (n + 2) ^ K < (2 ^ (Nat.log 2 n + 2)) ^ K :=
        Nat.pow_lt_pow_left hn2_lt hK
      rw [← pow_mul] at hpowK
      have hexp : (Nat.log 2 n + 2) * K ≤ W := by
        dsimp [W]; nlinarith
      exact lt_of_lt_of_le hpowK (Nat.pow_le_pow_right (by decide : 0 < 2) hexp)
  let run := P.runWithArgs (arity := 0) n Fin.elim0
  obtain ⟨T0, wt0, hrun0, hwf0, hval0, hoth0, hwh0⟩ := lp_expand_phase P K n
  have hsim : ∀ t ≤ T,
      ∃ Tt wt,
        lpWellFormed W wt (fun _ => false) ∧
        (∀ r : Fin P.numRegs, lpTapeVal wt W r = (run t).regs r) ∧
        (∀ s ≤ T0 + Tt, (lpTMRun P K n s).workHead < W) ∧
        ((lpTMRun P K n (T0 + Tt) =
            { state := .dispatch (run t).pc, inputHead := n + 1, workHead := 0,
              workTape := wt, out := (run t).out }) ∨
          (P.instr (run t).pc = .halt ∧
           lpTMRun P K n (T0 + Tt) =
            { state := .halt, inputHead := n + 1, workHead := 0,
              workTape := wt, out := (run t).out })) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨0, wt0, hwf0, ?_, hwh0, Or.inl ?_⟩
      · intro r
        dsimp [run, LogspaceProg.runWithArgs]
        by_cases hr0 : r.1 = 0
        · have heq : r = ⟨0, NeZero.pos P.numRegs⟩ := Fin.ext hr0
          rw [heq, if_pos rfl]
          exact hval0
        · have hne : r ≠ ⟨0, NeZero.pos P.numRegs⟩ := fun h => hr0 (congrArg Fin.val h)
          rw [if_neg hr0]
          exact hoth0 r hne
      · dsimp [run, LogspaceProg.runWithArgs]
        exact hrun0
    | succ t ih =>
      intro ht_le
      obtain ⟨Tt, wt, hwf_t, hvals_t, hwh_t, hcfg_t⟩ := ih (Nat.le_of_lt ht_le)
      rcases hcfg_t with hdisp | ⟨hhalt_t, hhalted⟩
      · by_cases hhalt_t : P.instr (run t).pc = .halt
        · have hstep_t : run (t + 1) = run t := by
            dsimp only [run, LogspaceProg.runWithArgs, LogspaceProg.stepConfig]
            rw [hhalt_t]
          have h1 : lpTMRun P K n (T0 + Tt + 1) =
              { state := .halt, inputHead := n + 1, workHead := 0,
                workTape := wt, out := (run t).out } := by
            rw [lpTMRun, hdisp]
            refine (lpTMStep_of P K n (.dispatch (run t).pc) .halt (n + 1) 0 wt (run t).out
              (by intro h; cases h) .stay (wt 0) .stay none ?_).trans ?_
            · simp [lpStep, hhalt_t]
            · simp [moveInputHead, moveWorkHead, fun_ite_self_eq]
          refine ⟨Tt + 1, wt, hwf_t, fun r => ?_, fun s hs => ?_, Or.inr ⟨?_, ?_⟩⟩
          · rw [hstep_t]; exact hvals_t r
          · rcases Nat.lt_or_eq_of_le hs with hslt | rfl
            · exact hwh_t s (by omega)
            · rw [← add_assoc, h1]; exact hwf_t.1
          · rw [hstep_t]; exact hhalt_t
          · rw [← add_assoc, h1, hstep_t]
        · have hnext_lt : ∀ r : Fin P.numRegs, (P.stepConfig (run t)).regs r < 2 ^ W := fun r =>
            lt_trans (hbound (t + 1) ht_le r) hpow_lt
          obtain ⟨Δ, wt', hend', hwf', hvals', hwh'⟩ :=
            lp_exec_step P K n W (fun _ => false) (n + 1) (run t) hhalt_t hnext_lt wt hwf_t hvals_t
          have hrun_succ : run (t + 1) = P.stepConfig (run t) := rfl
          refine ⟨Tt + Δ, wt', hwf', fun r => ?_, fun s hs => ?_, Or.inl ?_⟩
          · rw [hrun_succ]; exact hvals' r
          · by_cases hsle : s ≤ T0 + Tt
            · exact hwh_t s hsle
            · have hs_sub : s = (T0 + Tt) + (s - (T0 + Tt)) := by omega
              rw [hs_sub, lpTMRun_add, hdisp]
              exact hwh' (s - (T0 + Tt)) (by omega)
          · rw [← add_assoc, lpTMRun_add, hdisp, hend', hrun_succ]
      · have hstep_t : run (t + 1) = run t := by
          dsimp only [run, LogspaceProg.runWithArgs, LogspaceProg.stepConfig]
          rw [hhalt_t]
        refine ⟨Tt, wt, hwf_t, fun r => ?_, hwh_t, Or.inr ⟨?_, ?_⟩⟩
        · rw [hstep_t]; exact hvals_t r
        · rw [hstep_t]; exact hhalt_t
        · rw [hstep_t]; exact hhalted
  obtain ⟨TT, wtT, hwfT, _, hwhT, hcfgT⟩ := hsim T le_rfl
  rcases hcfgT with hdispT | ⟨_, hhaltedT⟩
  · have h1 : lpTMRun P K n (T0 + TT + 1) =
        { state := .halt, inputHead := n + 1, workHead := 0,
          workTape := wtT, out := (run T).out } := by
      rw [lpTMRun, hdispT]
      refine (lpTMStep_of P K n (.dispatch (run T).pc) .halt (n + 1) 0 wtT (run T).out
        (by intro h; cases h) .stay (wtT 0) .stay none ?_).trans ?_
      · simp [lpStep, show P.instr (run T).pc = .halt from hhalt]
      · simp [moveInputHead, moveWorkHead, fun_ite_self_eq]
    refine ⟨T0 + TT + 1, ?_, ?_, ?_⟩
    · rw [(lpTM_run_eq_lpTMRun P K n (T0 + TT + 1)).1, h1]; rfl
    · rw [(lpTM_run_eq_lpTMRun P K n (T0 + TT + 1)).2.2.2.2, h1]; exact hout
    · intro t ht
      rw [(lpTM_run_eq_lpTMRun P K n t).2.2.1]
      rcases Nat.le_succ_iff.mp ht with htle | rfl
      · exact lt_of_lt_of_le (hwhT t htle) hW_lt_sp
      · rw [h1]; exact lt_of_lt_of_le hwfT.1 hW_lt_sp
  · refine ⟨T0 + TT, ?_, ?_, ?_⟩
    · rw [(lpTM_run_eq_lpTMRun P K n (T0 + TT)).1, hhaltedT]; rfl
    · rw [(lpTM_run_eq_lpTMRun P K n (T0 + TT)).2.2.2.2, hhaltedT]; exact hout
    · intro t ht
      rw [(lpTM_run_eq_lpTMRun P K n t).2.2.1]
      exact lt_of_lt_of_le (hwhT t ht) hW_lt_sp

/-- A function `(n, args) ↦ f n args` is logspace-computable if for every polynomial
input-bound exponent `K`, an explicit `LogspaceProg` computes it in register `arity + 1`
with all intermediate register values bounded by `(n + 2)^Kout`. -/
def IsLogspaceComputableFn (arity : ℕ) (f : ℕ → (Fin arity → ℕ) → ℕ) : Prop :=
  ∀ K : ℕ, ∃ (P : LogspaceProg) (hR : arity + 1 < P.numRegs) (Kout : ℕ),
    ∀ (n : ℕ) (args : Fin arity → ℕ),
      (∀ i, args i < (n + 2) ^ K) →
      ∃ T : ℕ,
        let st := P.runWithArgs n args T
        P.instr st.pc = .halt ∧
        st.regs ⟨arity + 1, hR⟩ = f n args ∧
        ∀ t ≤ T, ∀ r : Fin P.numRegs, (P.runWithArgs n args t).regs r < (n + 2) ^ Kout

lemma lp_n_lt_pow (n K : ℕ) (hK : 1 ≤ K) : n < (n + 2) ^ K :=
  lt_of_lt_of_le (by omega : n < n + 2)
    (by simpa using Nat.pow_le_pow_right (by omega : 0 < n + 2) hK)

private lemma lp_one_lt_pow (n K : ℕ) (hK : 1 ≤ K) : 1 < (n + 2) ^ K :=
  lt_of_lt_of_le (by omega : 1 < n + 2)
    (by simpa using Nat.pow_le_pow_right (by omega : 0 < n + 2) hK)

lemma lp_pow_mono_exp (n : ℕ) {a b : ℕ} (h : a ≤ b) : (n + 2) ^ a ≤ (n + 2) ^ b :=
  Nat.pow_le_pow_right (by omega) h

private lemma lp_two_mul_lt_pow (n K x : ℕ) (hx : x < (n + 2) ^ K) :
    2 * x < (n + 2) ^ (K + 1) := by
  calc
    2 * x < (n + 2) ^ K * 2 := by omega
    _ ≤ (n + 2) ^ K * (n + 2) := Nat.mul_le_mul_left _ (by omega)
    _ = (n + 2) ^ (K + 1) := (pow_succ _ _).symm

private lemma lp_const_lt_pow (n c : ℕ) : c < (n + 2) ^ (c + 1) := by
  have hc : c < 2 ^ (c + 1) := by
    induction c with
    | zero => decide
    | succ m ih => rw [pow_succ]; omega
  exact lt_of_lt_of_le hc (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) (c + 1))

inductive UInstr (R : ℕ) where
  | halt
  | loadConst (r : Fin R) (val : ℕ) (next : ℕ)
  | copy (dst src : Fin R) (next : ℕ)
  | add (dst src : Fin R) (next : ℕ)
  | sub (dst src : Fin R) (next : ℕ)
  | shl1 (r : Fin R) (next : ℕ)
  | shr1 (r : Fin R) (next : ℕ)
  | lsbBranch (r : Fin R) (ifOdd ifEven : ℕ)
  | zeroBranch (r : Fin R) (ifZero ifPos : ℕ)
  | emit (b : Bool) (next : ℕ)

def UInstr.toRegInstr {R : ℕ} (S : ℕ) (hS : 0 < S) : UInstr R → RegInstr R S
  | .halt => .halt
  | .loadConst r val next =>
    .loadConst r val ⟨if next < S then next else 0, by split_ifs <;> omega⟩
  | .copy dst src next =>
    .copy dst src ⟨if next < S then next else 0, by split_ifs <;> omega⟩
  | .add dst src next =>
    .add dst src ⟨if next < S then next else 0, by split_ifs <;> omega⟩
  | .sub dst src next =>
    .sub dst src ⟨if next < S then next else 0, by split_ifs <;> omega⟩
  | .shl1 r next =>
    .shl1 r ⟨if next < S then next else 0, by split_ifs <;> omega⟩
  | .shr1 r next =>
    .shr1 r ⟨if next < S then next else 0, by split_ifs <;> omega⟩
  | .lsbBranch r a b =>
    .lsbBranch r ⟨if a < S then a else 0, by split_ifs <;> omega⟩
      ⟨if b < S then b else 0, by split_ifs <;> omega⟩
  | .zeroBranch r a b =>
    .zeroBranch r ⟨if a < S then a else 0, by split_ifs <;> omega⟩
      ⟨if b < S then b else 0, by split_ifs <;> omega⟩
  | .emit b next =>
    .emit b ⟨if next < S then next else 0, by split_ifs <;> omega⟩

def compileUProg (R : ℕ) (hR : 0 < R) (code : List (UInstr R)) (hS : 0 < code.length) :
    LogspaceProg where
  numRegs := R
  numStates := code.length
  rPos := ⟨Nat.ne_of_gt hR⟩
  sPos := ⟨Nat.ne_of_gt hS⟩
  instr := fun s => (code[s.1]'(s.2)).toRegInstr code.length hS

@[simp] private lemma compileUProg_numRegs (R : ℕ) (hR : 0 < R) (code : List (UInstr R)) (hS : 0 < code.length) :
    (compileUProg R hR code hS).numRegs = R := rfl

@[simp] private lemma compileUProg_numStates (R : ℕ) (hR : 0 < R) (code : List (UInstr R)) (hS : 0 < code.length) :
    (compileUProg R hR code hS).numStates = code.length := rfl

lemma progConfig_eq {R S : ℕ} {c : ProgConfig R S} {pc : Fin S} {regs : Fin R → ℕ} {out : List Bool}
    (h1 : c.pc = pc) (h2 : c.regs = regs) (h3 : c.out = out) : c = ⟨pc, regs, out⟩ := by
  cases c; subst h1 h2 h3; rfl

lemma lpProg_step_add (P : LogspaceProg) (a b : ℕ)
    (cfg : ProgConfig P.numRegs P.numStates) :
    Nat.iterate P.stepConfig (a + b) cfg =
      Nat.iterate P.stepConfig b (Nat.iterate P.stepConfig a cfg) := by
  rw [Nat.add_comm a b, Function.iterate_add_apply]

lemma lpProg_runWithArgs_eq_iterate (P : LogspaceProg) {arity : ℕ}
    (n : ℕ) (args : Fin arity → ℕ) (t : ℕ) :
    P.runWithArgs n args t = Nat.iterate P.stepConfig t (P.runWithArgs n args 0) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ← ih]; rfl

private lemma lpProg_runWithArgs_halt_mono (P : LogspaceProg) {arity : ℕ}
    (n : ℕ) (args : Fin arity → ℕ) {T0 t : ℕ}
    (hhalt : P.instr (P.runWithArgs n args T0).pc = .halt) (hle : T0 ≤ t) :
    P.runWithArgs n args t = P.runWithArgs n args T0 := by
  have hconst : ∀ d, P.runWithArgs n args (T0 + d) = P.runWithArgs n args T0 := fun d => by
    induction d with
    | zero => rfl
    | succ d ih => rw [← add_assoc, LogspaceProg.runWithArgs, ih, LogspaceProg.stepConfig, hhalt]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact hconst d

def mapRegInstr {R1 R2 S1 S2 : ℕ} [NeZero R1]
    (regMap : Fin R1 → Fin R2) (pcMap : Fin S1 → Fin S2) (retPC : Fin S2) :
    RegInstr R1 S1 → RegInstr R2 S2
  | .halt => .zeroBranch (regMap ⟨0, NeZero.pos R1⟩) retPC retPC
  | .loadConst r val next => .loadConst (regMap r) val (pcMap next)
  | .copy dst src next => .copy (regMap dst) (regMap src) (pcMap next)
  | .add dst src next => .add (regMap dst) (regMap src) (pcMap next)
  | .sub dst src next => .sub (regMap dst) (regMap src) (pcMap next)
  | .shl1 r next => .shl1 (regMap r) (pcMap next)
  | .shr1 r next => .shr1 (regMap r) (pcMap next)
  | .lsbBranch r a b => .lsbBranch (regMap r) (pcMap a) (pcMap b)
  | .zeroBranch r a b => .zeroBranch (regMap r) (pcMap a) (pcMap b)
  | .emit _ next => .zeroBranch (regMap ⟨0, NeZero.pos R1⟩) (pcMap next) (pcMap next)

def embedQInstrs {R : ℕ} (Q : LogspaceProg) (regMap : Fin Q.numRegs → Fin R)
    (basePC retPC : ℕ) : List (UInstr R) :=
  List.ofFn fun s : Fin Q.numStates =>
    match Q.instr s with
    | .halt => .zeroBranch (regMap ⟨0, NeZero.pos Q.numRegs⟩) retPC retPC
    | .loadConst r val next => .loadConst (regMap r) val (basePC + next.1)
    | .copy dst src next => .copy (regMap dst) (regMap src) (basePC + next.1)
    | .add dst src next => .add (regMap dst) (regMap src) (basePC + next.1)
    | .sub dst src next => .sub (regMap dst) (regMap src) (basePC + next.1)
    | .shl1 r next => .shl1 (regMap r) (basePC + next.1)
    | .shr1 r next => .shr1 (regMap r) (basePC + next.1)
    | .lsbBranch r a b => .lsbBranch (regMap r) (basePC + a.1) (basePC + b.1)
    | .zeroBranch r a b => .zeroBranch (regMap r) (basePC + a.1) (basePC + b.1)
    | .emit _ next => .zeroBranch (regMap ⟨0, NeZero.pos Q.numRegs⟩) (basePC + next.1) (basePC + next.1)

@[simp] lemma embedQInstrs_length {R : ℕ} (Q : LogspaceProg)
    (regMap : Fin Q.numRegs → Fin R) (basePC retPC : ℕ) :
    (embedQInstrs Q regMap basePC retPC).length = Q.numStates := by
  simp [embedQInstrs]

lemma compileUProg_embedQInstrs {R : ℕ} (hR : 0 < R) (code : List (UInstr R))
    (hS : 0 < code.length) (Q : LogspaceProg) (regMap : Fin Q.numRegs → Fin R)
    (basePC retPC : ℕ) (hbase : basePC + Q.numStates ≤ code.length) (hret : retPC < code.length)
    (hslice : ∀ s : Fin Q.numStates, ∃ hs : basePC + s.1 < code.length,
      code[basePC + s.1]'hs =
        (embedQInstrs Q regMap basePC retPC)[s.1]'(by simp [s.isLt])) :
    ∀ s : Fin Q.numStates,
      (compileUProg R hR code hS).instr ⟨basePC + s.1, by rw [compileUProg_numStates]; omega⟩ =
        mapRegInstr (R1 := Q.numRegs) (R2 := (compileUProg R hR code hS).numRegs)
          regMap (fun q => ⟨basePC + q.1, by rw [compileUProg_numStates]; omega⟩) ⟨retPC, by rw [compileUProg_numStates]; omega⟩ (Q.instr s) := by
  intro s
  obtain ⟨hs, hcode⟩ := hslice s
  change (code[basePC + s.1]'hs).toRegInstr code.length hS = _
  rw [hcode]
  simp only [embedQInstrs, List.getElem_ofFn]
  cases Q.instr s <;>
    simp [UInstr.toRegInstr, mapRegInstr, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Fin.isLt _) basePC) hbase,
      hret]

lemma lpEmbedSubroutine (P Q : LogspaceProg)
    (regMap : Fin Q.numRegs → Fin P.numRegs) (hinj : Function.Injective regMap)
    (pcMap : Fin Q.numStates → Fin P.numStates) (retPC : Fin P.numStates)
    (hinstr : ∀ s : Fin Q.numStates, P.instr (pcMap s) = mapRegInstr regMap pcMap retPC (Q.instr s))
    (n arity : ℕ) (qArgs : Fin arity → ℕ) (K_q T : ℕ)
    (hq_halt : Q.instr (Q.runWithArgs n qArgs T).pc = .halt)
    (hq_bound : ∀ t ≤ T, ∀ rq : Fin Q.numRegs, (Q.runWithArgs n qArgs t).regs rq < (n + 2) ^ K_q)
    (cfgP0 : ProgConfig P.numRegs P.numStates)
    (hpc0 : cfgP0.pc = pcMap ⟨0, NeZero.pos Q.numStates⟩)
    (hregs0 : ∀ rq : Fin Q.numRegs, cfgP0.regs (regMap rq) = (Q.runWithArgs n qArgs 0).regs rq) :
    ∃ Δ : ℕ, 1 ≤ Δ ∧
      let cfgPEnd := Nat.iterate P.stepConfig Δ cfgP0
      cfgPEnd.pc = retPC ∧
      cfgPEnd.out = cfgP0.out ∧
      (∀ rq : Fin Q.numRegs, cfgPEnd.regs (regMap rq) = (Q.runWithArgs n qArgs T).regs rq) ∧
      (∀ rp : Fin P.numRegs, (∀ rq, regMap rq ≠ rp) → cfgPEnd.regs rp = cfgP0.regs rp) ∧
      ∀ s ≤ Δ,
        (Nat.iterate P.stepConfig s cfgP0).out = cfgP0.out ∧
        (∀ rp : Fin P.numRegs, (∀ rq, regMap rq ≠ rp) →
          (Nat.iterate P.stepConfig s cfgP0).regs rp = cfgP0.regs rp) ∧
        (∀ rq : Fin Q.numRegs, (Nat.iterate P.stepConfig s cfgP0).regs (regMap rq) < (n + 2) ^ K_q) := by
  classical
  have hex : ∃ t, Q.instr (Q.runWithArgs n qArgs t).pc = .halt := ⟨T, hq_halt⟩
  let T0 := Nat.find hex
  have hT0_le : T0 ≤ T := Nat.find_min' hex hq_halt
  have hT0_halt : Q.instr (Q.runWithArgs n qArgs T0).pc = .halt := Nat.find_spec hex
  have hno_halt : ∀ t < T0, Q.instr (Q.runWithArgs n qArgs t).pc ≠ .halt :=
    fun t ht => Nat.find_min hex ht
  have hsim : ∀ t ≤ T0,
      let cfgP := Nat.iterate P.stepConfig t cfgP0
      let cfgQ := Q.runWithArgs n qArgs t
      cfgP.pc = pcMap cfgQ.pc ∧
      cfgP.out = cfgP0.out ∧
      (∀ rq : Fin Q.numRegs, cfgP.regs (regMap rq) = cfgQ.regs rq) ∧
      (∀ rp : Fin P.numRegs, (∀ rq, regMap rq ≠ rp) → cfgP.regs rp = cfgP0.regs rp) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨?_, rfl, hregs0, fun _ _ => rfl⟩
      exact hpc0
    | succ t ih =>
      intro ht_le
      obtain ⟨hpc_t, hout_t, hregs_t, hpres_t⟩ := ih (Nat.le_of_lt ht_le)
      have hne : Q.instr (Q.runWithArgs n qArgs t).pc ≠ .halt := hno_halt t (Nat.lt_of_lt_of_le (Nat.lt_succ_self t) ht_le)
      rw [Function.iterate_succ_apply', LogspaceProg.runWithArgs]
      dsimp only [LogspaceProg.stepConfig]
      rw [hpc_t, hinstr]
      cases hi : Q.instr (Q.runWithArgs n qArgs t).pc with
      | halt => exact False.elim (hne hi)
      | loadConst r val next =>
        refine ⟨rfl, hout_t, fun rq => ?_, fun rp hno => ?_⟩
        · simp [mapRegInstr, hinj.eq_iff, hregs_t]
        · simp [mapRegInstr, Ne.symm (hno r), hpres_t rp hno]
      | copy dst src next =>
        refine ⟨rfl, hout_t, fun rq => ?_, fun rp hno => ?_⟩
        · simp [mapRegInstr, hinj.eq_iff, hregs_t]
        · simp [mapRegInstr, Ne.symm (hno dst), hpres_t rp hno]
      | add dst src next =>
        refine ⟨rfl, hout_t, fun rq => ?_, fun rp hno => ?_⟩
        · simp [mapRegInstr, hinj.eq_iff, hregs_t]
        · simp [mapRegInstr, Ne.symm (hno dst), hpres_t rp hno]
      | sub dst src next =>
        refine ⟨rfl, hout_t, fun rq => ?_, fun rp hno => ?_⟩
        · simp [mapRegInstr, hinj.eq_iff, hregs_t]
        · simp [mapRegInstr, Ne.symm (hno dst), hpres_t rp hno]
      | shl1 r next =>
        refine ⟨rfl, hout_t, fun rq => ?_, fun rp hno => ?_⟩
        · simp [mapRegInstr, hinj.eq_iff, hregs_t]
        · simp [mapRegInstr, Ne.symm (hno r), hpres_t rp hno]
      | shr1 r next =>
        refine ⟨rfl, hout_t, fun rq => ?_, fun rp hno => ?_⟩
        · simp [mapRegInstr, hinj.eq_iff, hregs_t]
        · simp [mapRegInstr, Ne.symm (hno r), hpres_t rp hno]
      | lsbBranch r a b =>
        simp only [mapRegInstr, hregs_t r]
        split_ifs <;> exact ⟨rfl, hout_t, hregs_t, hpres_t⟩
      | zeroBranch r a b =>
        simp only [mapRegInstr, hregs_t r]
        split_ifs <;> exact ⟨rfl, hout_t, hregs_t, hpres_t⟩
      | emit b next =>
        simp only [mapRegInstr]
        split_ifs <;> exact ⟨rfl, hout_t, hregs_t, hpres_t⟩
  obtain ⟨hpc_T0, hout_T0, hregs_T0, hpres_T0⟩ := hsim T0 le_rfl
  have hstep_end :
      Nat.iterate P.stepConfig (T0 + 1) cfgP0 =
        { (Nat.iterate P.stepConfig T0 cfgP0) with pc := retPC } := by
    rw [Function.iterate_succ_apply']
    dsimp [LogspaceProg.stepConfig]
    rw [hpc_T0, hinstr, hT0_halt]
    dsimp [mapRegInstr]
    split_ifs <;> rfl
  have hq_T_eq : Q.runWithArgs n qArgs T = Q.runWithArgs n qArgs T0 :=
    lpProg_runWithArgs_halt_mono Q n qArgs hT0_halt hT0_le
  refine ⟨T0 + 1, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hstep_end]
  · rw [hstep_end]; exact hout_T0
  · intro rq; rw [hstep_end, hq_T_eq]; exact hregs_T0 rq
  · intro rp hno; rw [hstep_end]; exact hpres_T0 rp hno
  · intro s hs
    rcases Nat.le_succ_iff.mp hs with hs_le | rfl
    · obtain ⟨_, hout_s, hregs_s, hpres_s⟩ := hsim s hs_le
      refine ⟨hout_s, hpres_s, fun rq => ?_⟩
      rw [hregs_s rq]
      exact hq_bound s (le_trans hs_le hT0_le) rq
    · refine ⟨by rw [hstep_end]; exact hout_T0, fun rp hno => by rw [hstep_end]; exact hpres_T0 rp hno,
        fun rq => ?_⟩
      rw [hstep_end]
      dsimp
      rw [hregs_T0 rq]
      exact hq_bound T0 hT0_le rq

inductive SeqOp (R : ℕ) where
  | loadConst (r : Fin R) (val : ℕ)
  | copy (dst src : Fin R)
  | add (dst src : Fin R)
  | sub (dst src : Fin R)

def SeqOp.toUInstr {R : ℕ} (nxt : ℕ) : SeqOp R → UInstr R
  | .loadConst r val => .loadConst r val nxt
  | .copy dst src => .copy dst src nxt
  | .add dst src => .add dst src nxt
  | .sub dst src => .sub dst src nxt

def SeqOp.apply {R : ℕ} (regs : Fin R → ℕ) : SeqOp R → (Fin R → ℕ)
  | .loadConst r val => fun k => if k = r then val else regs k
  | .copy dst src => fun k => if k = dst then regs src else regs k
  | .add dst src => fun k => if k = dst then regs dst + regs src else regs k
  | .sub dst src => fun k => if k = dst then regs dst - regs src else regs k

def SeqOp.applyList {R : ℕ} (ops : List (SeqOp R)) (regs : Fin R → ℕ) : Fin R → ℕ :=
  ops.foldl SeqOp.apply regs

def SeqOp.compile {R : ℕ} (basePC : ℕ) : List (SeqOp R) → List (UInstr R)
  | [] => []
  | op :: rest => op.toUInstr (basePC + 1) :: SeqOp.compile (basePC + 1) rest

@[simp] lemma SeqOp.compile_length {R : ℕ} (basePC : ℕ) (ops : List (SeqOp R)) :
    (SeqOp.compile basePC ops).length = ops.length := by
  induction ops generalizing basePC with
  | nil => simp [SeqOp.compile]
  | cons op rest ih => simp [SeqOp.compile, ih]

lemma SeqOp.compile_getElem {R : ℕ} (basePC : ℕ) (ops : List (SeqOp R))
    {i : ℕ} (hi : i < ops.length) :
    (SeqOp.compile basePC ops)[i]'(by simp [hi]) =
      (ops[i]'hi).toUInstr (basePC + i + 1) := by
  induction ops generalizing basePC i with
  | nil => simp at hi
  | cons op rest ih =>
    cases i with
    | zero => simp [SeqOp.compile]
    | succ j =>
      simp only [SeqOp.compile, List.getElem_cons_succ, List.length_cons] at hi ⊢
      rw [ih (basePC + 1) (Nat.lt_of_succ_lt_succ hi)]
      congr 1
      omega

lemma compileUProg_seqOps {R : ℕ} (hR : 0 < R) (code : List (UInstr R)) (hS : 0 < code.length)
    (basePC : ℕ) (ops : List (SeqOp R)) (hend : basePC + ops.length < code.length)
    (hslice : ∀ (i : ℕ) (hi : i < ops.length), ∃ hc : basePC + i < code.length,
      code[basePC + i]'hc = (ops[i]'hi).toUInstr (basePC + i + 1))
    (regs0 : Fin R → ℕ) (out0 : List Bool) :
    let P := compileUProg R hR code hS
    let cfg0 : ProgConfig P.numRegs P.numStates :=
      { pc := ⟨basePC, by dsimp [P]; omega⟩, regs := regs0, out := out0 }
    Nat.iterate P.stepConfig ops.length cfg0 =
      { pc := ⟨basePC + ops.length, by dsimp [P]; omega⟩,
        regs := SeqOp.applyList ops regs0, out := out0 } ∧
    ∀ s ≤ ops.length,
      (Nat.iterate P.stepConfig s cfg0).out = out0 ∧
      (Nat.iterate P.stepConfig s cfg0).regs = SeqOp.applyList (ops.take s) regs0 := by
  induction ops generalizing basePC regs0 with
  | nil =>
    intro P cfg0
    refine ⟨rfl, fun s hs => ?_⟩
    have hs0 : s = 0 := Nat.le_zero.mp hs
    subst hs0
    exact ⟨rfl, rfl⟩
  | cons op rest ih =>
    intro P cfg0
    obtain ⟨hc0, hcode0⟩ := hslice 0 (by simp)
    have hstep1 : P.stepConfig cfg0 =
        { pc := ⟨basePC + 1, by dsimp [P]; simp at hend; omega⟩,
          regs := SeqOp.apply regs0 op, out := out0 } := by
      dsimp [LogspaceProg.stepConfig, cfg0, P, compileUProg]
      have hce : code[basePC]'(by simp at hend; omega) = op.toUInstr (basePC + 0 + 1) := by
        simpa using hcode0
      change match (code[basePC]'(by simp at hend; omega)).toRegInstr code.length hS with
        | _ => _ = _
      rw [hce]
      have hlt1 : basePC + 0 + 1 < code.length := by simp at hend; omega
      cases op <;> simp [SeqOp.toUInstr, SeqOp.apply, UInstr.toRegInstr, hlt1]
    have hih := ih (basePC + 1) (by simp at hend ⊢; omega)
      (fun i hi => by
        obtain ⟨hci, hci_eq⟩ := hslice (i + 1) (by simp at hi ⊢; omega)
        have hidx : basePC + 1 + i = basePC + (i + 1) := by omega
        refine ⟨by omega, ?_⟩
        simp only [hidx]
        exact hci_eq)
      (SeqOp.apply regs0 op)
    obtain ⟨hend_rest, hall_rest⟩ := hih
    have hend_rest' : P.stepConfig^[rest.length]
        { pc := ⟨basePC + 1, by dsimp [P]; simp at hend; omega⟩,
          regs := SeqOp.apply regs0 op, out := out0 } =
        { pc := ⟨basePC + 1 + rest.length, by dsimp [P]; simp at hend; omega⟩,
          regs := SeqOp.applyList rest (SeqOp.apply regs0 op), out := out0 } := hend_rest
    have hall_rest' : ∀ s ≤ rest.length,
        (P.stepConfig^[s]
            { pc := ⟨basePC + 1, by dsimp [P]; simp at hend; omega⟩,
              regs := SeqOp.apply regs0 op, out := out0 }).out = out0 ∧
          (P.stepConfig^[s]
            { pc := ⟨basePC + 1, by dsimp [P]; simp at hend; omega⟩,
              regs := SeqOp.apply regs0 op, out := out0 }).regs =
            SeqOp.applyList (List.take s rest) (SeqOp.apply regs0 op) := hall_rest
    refine ⟨?_, fun s hs => ?_⟩
    · conv_lhs =>
        rw [List.length_cons, Function.iterate_succ_apply, hstep1, hend_rest']
      exact progConfig_eq (Fin.ext (by simp [Nat.add_assoc, Nat.add_comm])) rfl rfl
    · cases s with
      | zero => exact ⟨rfl, rfl⟩
      | succ s' =>
        rw [Function.iterate_succ_apply, hstep1]
        obtain ⟨ho, hr⟩ := hall_rest' s' (Nat.lt_succ_iff.mp (by simpa using hs))
        refine ⟨ho, ?_⟩
        dsimp only [SeqOp.applyList] at hr ⊢
        rw [List.take_succ_cons, List.foldl_cons]
        exact hr

private lemma list_getElem_mid {α : Type*} (A B C : List α) {i : ℕ} (hi : i < B.length)
    (h : A.length + i < (A ++ B ++ C).length := by simp; omega) :
    (A ++ B ++ C)[A.length + i]'h = B[i]'hi := by
  have h1 : A.length + i < (A ++ B).length := by simp; omega
  rw [List.getElem_append_left h1, List.getElem_append_right (by omega)]
  simp

private lemma list_getElem_pfx {α : Type*} {L A B : List α} (heq : L = A ++ B)
    {i : ℕ} (hi : i < A.length) (h : i < L.length) :
    L[i]'h = A[i]'hi := by
  subst heq
  exact List.getElem_append_left hi

private lemma list_getElem_slice {α : Type*} {L A B C : List α} (heq : L = A ++ B ++ C)
    {base i : ℕ} (hbase : base = A.length) (hi : i < B.length) (h : base + i < L.length) :
    L[base + i]'h = B[i]'hi := by
  subst heq hbase
  exact list_getElem_mid A B C hi h

private lemma list_getElem_slice0 {α : Type*} {L A B C : List α} (heq : L = A ++ B ++ C)
    {base : ℕ} (hbase : base = A.length) (h0 : 0 < B.length) (h : base < L.length) :
    L[base]'h = B[0]'h0 := by
  subst heq hbase
  exact list_getElem_mid A B C h0 h

private lemma list_getElem_sfx {α : Type*} {L A B : List α} (heq : L = A ++ B)
    {base i : ℕ} (hbase : base = A.length) (hi : i < B.length) (h : base + i < L.length) :
    L[base + i]'h = B[i]'hi := by
  subst heq hbase
  rw [List.getElem_append_right (by omega)]
  simp

private lemma list_getElem_sfx0 {α : Type*} {L A B : List α} (heq : L = A ++ B)
    {base : ℕ} (hbase : base = A.length) (h0 : 0 < B.length) (h : base < L.length) :
    L[base]'h = B[0]'h0 := by
  subst heq hbase
  rw [List.getElem_append_right le_rfl]
  simp

def mkSetupAux (R scratchBase Qregs : ℕ) (hfit : scratchBase + Qregs ≤ R)
    (srcFn : Fin Qregs → Option (Fin R)) : ∀ m : ℕ, m ≤ Qregs → List (SeqOp R)
  | 0, _ => []
  | m + 1, hm =>
    mkSetupAux R scratchBase Qregs hfit srcFn m (Nat.le_of_lt hm) ++
      [let dst : Fin R := ⟨scratchBase + m, by omega⟩
       match srcFn ⟨m, hm⟩ with
       | some src => .copy dst src
       | none => .loadConst dst 0]

@[simp] lemma mkSetupAux_length (R scratchBase Qregs : ℕ) (hfit : scratchBase + Qregs ≤ R)
    (srcFn : Fin Qregs → Option (Fin R)) (m : ℕ) (hm : m ≤ Qregs) :
    (mkSetupAux R scratchBase Qregs hfit srcFn m hm).length = m := by
  induction m with
  | zero => simp [mkSetupAux]
  | succ m ih => simp [mkSetupAux, ih (Nat.le_of_lt hm)]

lemma mkSetupAux_take (R scratchBase Qregs : ℕ) (hfit : scratchBase + Qregs ≤ R)
    (srcFn : Fin Qregs → Option (Fin R)) (m : ℕ) (hm : m ≤ Qregs) (s : ℕ) (hs : s ≤ m) :
    (mkSetupAux R scratchBase Qregs hfit srcFn m hm).take s =
      mkSetupAux R scratchBase Qregs hfit srcFn s (le_trans hs hm) := by
  induction m with
  | zero =>
    have hs0 : s = 0 := Nat.le_zero.mp hs
    subst hs0; simp [mkSetupAux]
  | succ m ih =>
    rcases Nat.le_succ_iff.mp hs with hle | rfl
    · simp only [mkSetupAux]
      rw [List.take_append_of_le_length (by simp [hle])]
      exact ih (Nat.le_of_lt hm) hle
    · rw [List.take_of_length_le (by simp)]

lemma applyList_mkSetupAux (R scratchBase Qregs : ℕ) (hfit : scratchBase + Qregs ≤ R)
    (srcFn : Fin Qregs → Option (Fin R))
    (hdisj : ∀ rq src, srcFn rq = some src → src.1 < scratchBase ∨ scratchBase + Qregs ≤ src.1)
    (m : ℕ) (hm : m ≤ Qregs) (regs : Fin R → ℕ) :
    let regs' := SeqOp.applyList (mkSetupAux R scratchBase Qregs hfit srcFn m hm) regs
    (∀ r : Fin R, (r.1 < scratchBase ∨ scratchBase + m ≤ r.1) → regs' r = regs r) ∧
    (∀ (k : ℕ) (hk : k < m),
      regs' ⟨scratchBase + k, by omega⟩ =
        match srcFn ⟨k, lt_of_lt_of_le hk hm⟩ with
        | some src => regs src
        | none => 0) ∧
    (∀ B : ℕ, 0 < B → (∀ r, regs r < B) → ∀ r, regs' r < B) := by
  induction m with
  | zero =>
    intro regs'
    refine ⟨fun _ _ => rfl, fun k hk => by omega, fun B _ hB r => hB r⟩
  | succ m ih =>
    intro regs'
    have hm' : m ≤ Qregs := Nat.le_of_lt hm
    let prev := SeqOp.applyList (mkSetupAux R scratchBase Qregs hfit srcFn m hm') regs
    have hprev := ih hm'
    have hregs'_eq : regs' = SeqOp.apply prev
        (match srcFn ⟨m, hm⟩ with
          | some src => .copy ⟨scratchBase + m, by omega⟩ src
          | none => .loadConst ⟨scratchBase + m, by omega⟩ 0) := by
      dsimp [regs', SeqOp.applyList, mkSetupAux, prev]
      rw [List.foldl_append]; rfl
    have hsrc_unmodified : ∀ src, srcFn ⟨m, hm⟩ = some src → prev src = regs src := fun src hs => by
      apply hprev.1 src
      rcases hdisj ⟨m, hm⟩ src hs with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by omega)
    refine ⟨fun r hr => ?_, fun k hk => ?_, fun B hB0 hB r => ?_⟩
    · rw [hregs'_eq]
      have hne : r ≠ ⟨scratchBase + m, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      cases hsf : srcFn ⟨m, hm⟩ with
      | some src =>
        simp [SeqOp.apply, hne]
        exact hprev.1 r (by rcases hr with h1 | h2; exact Or.inl h1; exact Or.inr (by omega))
      | none =>
        simp [SeqOp.apply, hne]
        exact hprev.1 r (by rcases hr with h1 | h2; exact Or.inl h1; exact Or.inr (by omega))
    · rw [hregs'_eq]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hkeq
      · have hne : (⟨scratchBase + k, by omega⟩ : Fin R) ≠ ⟨scratchBase + m, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        cases srcFn ⟨m, hm⟩ <;> (simp [SeqOp.apply, hne]; exact hprev.2.1 k hlt)
      · simp only [hkeq]
        cases hsf : srcFn ⟨m, hm⟩ with
        | some src => simp [SeqOp.apply, hsrc_unmodified src hsf]
        | none => simp [SeqOp.apply]
    · rw [hregs'_eq]
      cases hsf : srcFn ⟨m, hm⟩ with
      | some src =>
        dsimp [SeqOp.apply]
        split_ifs
        · rw [hsrc_unmodified src hsf]; exact hB src
        · exact hprev.2.2 B hB0 hB r
      | none =>
        dsimp [SeqOp.apply]
        split_ifs
        · exact hB0
        · exact hprev.2.2 B hB0 hB r

lemma isLogspaceComputableFn_reindex (k1 k2 : ℕ)
    (f : ℕ → (Fin k1 → ℕ) → ℕ) (hf : IsLogspaceComputableFn k1 f)
    (idxMap : Fin k1 → Fin k2) :
    IsLogspaceComputableFn k2 (fun n a => f n (fun i => a (idxMap i))) := by
  intro K
  obtain ⟨Q, hRQ, Kout_q, hQ⟩ := hf K
  let scratchBase := k2 + 2
  let R := scratchBase + Q.numRegs
  have hR : k2 + 1 < R := by dsimp [R, scratchBase]; omega
  let srcFn : Fin Q.numRegs → Option (Fin R) := fun rq =>
    if rq.1 = 0 then some ⟨0, by omega⟩
    else if h : rq.1 - 1 < k1 then some ⟨1 + (idxMap ⟨rq.1 - 1, h⟩).1, by omega⟩
    else none
  have hdisj : ∀ rq src, srcFn rq = some src → src.1 < scratchBase ∨ scratchBase + Q.numRegs ≤ src.1 := by
    intro rq src hsrc
    dsimp [srcFn] at hsrc
    split_ifs at hsrc with h0 h1
    · injection hsrc with hsrc'; subst hsrc'; exact Or.inl (by dsimp [scratchBase]; omega)
    · injection hsrc with hsrc'; subst hsrc'; exact Or.inl (by dsimp [scratchBase]; omega)
  let setupOps := mkSetupAux R scratchBase Q.numRegs (by omega) srcFn Q.numRegs le_rfl
  let basePC := setupOps.length
  let retPC := basePC + Q.numStates
  let regMap : Fin Q.numRegs → Fin R := fun rq => ⟨scratchBase + rq.1, by omega⟩
  have hinj : Function.Injective regMap := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp [regMap] at this; omega)
  let code : List (UInstr R) :=
    SeqOp.compile 0 setupOps ++
      embedQInstrs Q regMap basePC retPC ++
      [.copy ⟨k2 + 1, by omega⟩ ⟨scratchBase + k1 + 1, by omega⟩ (retPC + 1), .halt]
  have hS : 0 < code.length := by simp [code]
  let P := compileUProg R (by omega) code hS
  have hcode_len : code.length = retPC + 2 := by simp [code, retPC, basePC]; omega
  have hk2_P : k2 + 1 < P.numRegs := by dsimp [P]; omega
  have hbase_P : basePC < P.numStates := by simp [P, compileUProg_numStates, hcode_len, retPC]; omega
  have hret_P : retPC < P.numStates := by simp [P, compileUProg_numStates, hcode_len]
  have hret1_P : retPC + 1 < P.numStates := by simp [P, compileUProg_numStates, hcode_len]
  refine ⟨P, hk2_P, max K (max Kout_q 1), fun n args hargs => ?_⟩
  let qArgs : Fin k1 → ℕ := fun i => args (idxMap i)
  have hqArgs : ∀ i, qArgs i < (n + 2) ^ K := fun i => hargs (idxMap i)
  obtain ⟨Tq, hq_halt, hq_out, hq_bnd⟩ := hQ n qArgs hqArgs
  let Kout := max K (max Kout_q 1)
  have hK_le : K ≤ Kout := le_max_left _ _
  have hKq_le : Kout_q ≤ Kout := le_trans (le_max_left _ _) (le_max_right _ _)
  have h1_le : 1 ≤ Kout := le_trans (le_max_right _ _) (le_max_right _ _)
  let r0 : Fin R → ℕ := fun r => (P.runWithArgs n args 0).regs ⟨r.1, by simp [P]⟩
  have hinit_bnd : ∀ r : Fin R, r0 r < (n + 2) ^ Kout := by
    intro r
    change (P.runWithArgs n args 0).regs ⟨r.1, by simp [P]⟩ < _
    dsimp [LogspaceProg.runWithArgs]
    split_ifs
    · exact lp_n_lt_pow n Kout h1_le
    · exact lt_of_lt_of_le (hargs _) (lp_pow_mono_exp n hK_le)
    · exact lt_trans (Nat.zero_lt_succ 0) (lp_one_lt_pow n Kout h1_le)
  have hsetup := compileUProg_seqOps (R := R) (by omega) code hS 0 setupOps
    (by simp [hcode_len, retPC, basePC]; omega)
    (fun i hi => ⟨by simp [hcode_len, retPC, basePC]; omega, by
      have hc : code = SeqOp.compile 0 setupOps ++ (embedQInstrs Q regMap basePC retPC ++
          [.copy ⟨k2 + 1, by omega⟩ ⟨scratchBase + k1 + 1, by omega⟩ (retPC + 1), .halt]) := by
        simp [code, List.append_assoc]
      have hm := list_getElem_pfx hc (by simpa using hi)
        (by simp [hcode_len, retPC, basePC]; omega)
      have h0i : 0 + i = i := Nat.zero_add i
      simpa only [h0i, hm] using SeqOp.compile_getElem 0 setupOps hi⟩)
    r0 []
  obtain ⟨hsetup_end, hsetup_steps⟩ := hsetup
  have happly_end := applyList_mkSetupAux R scratchBase Q.numRegs (by omega) srcFn hdisj Q.numRegs le_rfl r0
  have hsub_instr := compileUProg_embedQInstrs (R := R) (by omega) code hS Q regMap basePC retPC
    (by simp [hcode_len, retPC]) (by simp [hcode_len])
    (fun s => ⟨by simp [basePC, hcode_len, retPC]; omega, by
      have hc : code = SeqOp.compile 0 setupOps ++ embedQInstrs Q regMap basePC retPC ++
          [.copy ⟨k2 + 1, by omega⟩ ⟨scratchBase + k1 + 1, by omega⟩ (retPC + 1), .halt] := rfl
      exact list_getElem_slice hc (by simp [basePC]) (by simp [s.isLt])
        (by simp [basePC, hcode_len, retPC]; omega)⟩)
  let cfg1 : ProgConfig P.numRegs P.numStates := Nat.iterate P.stepConfig setupOps.length (P.runWithArgs n args 0)
  have hcfg1_eq : cfg1 =
      { pc := ⟨basePC, hbase_P⟩,
        regs := @SeqOp.applyList R setupOps r0,
        out := [] } := by
    rw [show cfg1 = Nat.iterate P.stepConfig setupOps.length (P.runWithArgs n args 0) from rfl]
    change (compileUProg R (by omega) code hS).stepConfig^[setupOps.length]
      ⟨⟨0, by simp [hcode_len, retPC, basePC]⟩, r0, []⟩ = _
    rw [hsetup_end]
    exact progConfig_eq (Fin.ext (by simp [basePC])) (funext fun _ => rfl) rfl
  have hregs1 : ∀ rq : Fin Q.numRegs, cfg1.regs (regMap rq) = (Q.runWithArgs n qArgs 0).regs rq := by
    intro rq
    rw [hcfg1_eq]
    dsimp [regMap]
    rw [happly_end.2.1 rq.1 rq.isLt]
    dsimp [srcFn]
    by_cases h0 : rq.1 = 0
    · rw [if_pos h0]; dsimp [r0, LogspaceProg.runWithArgs]; simp [h0]
    · rw [if_neg h0]
      by_cases h1 : rq.1 - 1 < k1
      · rw [dif_pos h1]; dsimp [r0, LogspaceProg.runWithArgs]; simp [h0, h1, qArgs]
      · rw [dif_neg h1]; dsimp [r0, LogspaceProg.runWithArgs]; simp [h0, h1]
  have hsub := lpEmbedSubroutine P Q regMap hinj
    (fun q => ⟨basePC + q.1, by simp [P, hcode_len, retPC]; omega⟩) ⟨retPC, hret_P⟩ hsub_instr
    n k1 qArgs Kout_q Tq hq_halt hq_bnd cfg1 (by rw [hcfg1_eq]; rfl) hregs1
  obtain ⟨Δ, hΔ_pos, hsub_pc, hsub_out, hsub_regs, hsub_pres, hsub_steps⟩ := hsub
  let cfg2 := Nat.iterate P.stepConfig Δ cfg1
  have hstep_copy : P.stepConfig cfg2 =
      { pc := ⟨retPC + 1, hret1_P⟩,
        regs := fun k => if k = ⟨k2 + 1, hk2_P⟩ then cfg2.regs ⟨scratchBase + k1 + 1, by simp [P]; omega⟩
          else cfg2.regs k,
        out := cfg2.out } := by
    have hcopy_instr : P.instr ⟨retPC, hret_P⟩ =
        .copy ⟨k2 + 1, hk2_P⟩ ⟨scratchBase + k1 + 1, by simp [P]; omega⟩ ⟨retPC + 1, hret1_P⟩ := by
      change (code[retPC]'(by simp [hcode_len])).toRegInstr code.length hS = _
      have hc : code = (SeqOp.compile 0 setupOps ++ embedQInstrs Q regMap basePC retPC) ++
          [.copy ⟨k2 + 1, by omega⟩ ⟨scratchBase + k1 + 1, by omega⟩ (retPC + 1), .halt] := rfl
      have h_eq := list_getElem_sfx0 hc (base := retPC) (by simp [retPC, basePC]) (by simp) (by simp [hcode_len])
      rw [h_eq]
      simp [P, UInstr.toRegInstr, hcode_len]
    dsimp [LogspaceProg.stepConfig]; rw [hsub_pc, hcopy_instr]
  have hhalt_pc : P.instr ⟨retPC + 1, hret1_P⟩ = .halt := by
    change (code[retPC + 1]'(by simp [hcode_len])).toRegInstr code.length hS = .halt
    have hc : code = (SeqOp.compile 0 setupOps ++ embedQInstrs Q regMap basePC retPC) ++
        [.copy ⟨k2 + 1, by omega⟩ ⟨scratchBase + k1 + 1, by omega⟩ (retPC + 1), .halt] := rfl
    have h_eq := list_getElem_sfx hc (base := retPC) (i := 1) (by simp [retPC, basePC]) (by simp) (by simp [hcode_len])
    rw [h_eq]; rfl
  refine ⟨setupOps.length + Δ + 1, ?_, ?_, ?_⟩
  · rw [lpProg_runWithArgs_eq_iterate, lpProg_step_add, lpProg_step_add, Function.iterate_one]
    change P.instr (P.stepConfig cfg2).pc = .halt
    rw [hstep_copy]; exact hhalt_pc
  · rw [lpProg_runWithArgs_eq_iterate, lpProg_step_add, lpProg_step_add, Function.iterate_one]
    change (P.stepConfig cfg2).regs ⟨k2 + 1, hk2_P⟩ = _
    rw [hstep_copy]
    dsimp; rw [if_pos rfl]
    have heq_reg : cfg2.regs ⟨scratchBase + k1 + 1, by simp [P]; omega⟩ = cfg2.regs (regMap ⟨k1 + 1, hRQ⟩) :=
      congrArg cfg2.regs (Fin.ext (by dsimp [regMap]; omega))
    rw [heq_reg, hsub_regs ⟨k1 + 1, hRQ⟩, hq_out]
  · intro t ht (r : Fin R)
    rw [lpProg_runWithArgs_eq_iterate]
    have h0_lt : 0 < (n + 2) ^ Kout := lt_trans (Nat.zero_lt_succ 0) (lp_one_lt_pow n Kout h1_le)
    by_cases ht1 : t ≤ setupOps.length
    · change ((compileUProg R (by omega) code hS).stepConfig^[t]
        { pc := ⟨0, by simp [hcode_len, retPC, basePC]⟩,
          regs := r0, out := [] }).regs r < _
      rw [(hsetup_steps t ht1).2]
      dsimp [setupOps]
      rw [mkSetupAux_take]
      · exact (applyList_mkSetupAux R scratchBase Q.numRegs (by omega) srcFn hdisj t
          (by simp [setupOps] at ht1; exact ht1) r0).2.2 ((n + 2) ^ Kout) h0_lt hinit_bnd r
      · simp [setupOps] at ht1; exact ht1
    · by_cases ht2 : t ≤ setupOps.length + Δ
      · have hsub_t : t = setupOps.length + (t - setupOps.length) := by omega
        rw [hsub_t, lpProg_step_add]
        have hs := (hsub_steps (t - setupOps.length) (by omega)).2
        by_cases hr_bank : scratchBase ≤ r.1
        · have hr_lt : r.1 - scratchBase < Q.numRegs := by dsimp [R] at r; omega
          have hrm : r = regMap ⟨r.1 - scratchBase, hr_lt⟩ := Fin.ext (by dsimp [regMap]; omega)
          rw [hrm]
          exact lt_of_lt_of_le (hs.2 ⟨r.1 - scratchBase, hr_lt⟩) (lp_pow_mono_exp n hKq_le)
        · have hno : ∀ rq, regMap rq ≠ r := fun rq h => by
            have := congrArg Fin.val h; dsimp [regMap] at this; omega
          rw [hs.1 r hno, hcfg1_eq]
          dsimp
          rw [happly_end.1 r (Or.inl (by omega))]
          exact hinit_bnd r
      · have ht_eq : t = setupOps.length + Δ + 1 := by omega
        rw [ht_eq, lpProg_step_add, lpProg_step_add, Function.iterate_one]
        change (P.stepConfig cfg2).regs r < (n + 2) ^ Kout
        rw [hstep_copy]
        dsimp
        have hcfg2_bnd : ∀ r' : Fin R, cfg2.regs r' < (n + 2) ^ Kout := fun r' => by
          have hs := (hsub_steps Δ le_rfl).2
          by_cases hr_bank : scratchBase ≤ r'.1
          · have hr_lt : r'.1 - scratchBase < Q.numRegs := by dsimp [R] at r'; omega
            have hrm : r' = regMap ⟨r'.1 - scratchBase, hr_lt⟩ := Fin.ext (by dsimp [regMap]; omega)
            rw [hrm]
            exact lt_of_lt_of_le (hs.2 ⟨r'.1 - scratchBase, hr_lt⟩) (lp_pow_mono_exp n hKq_le)
          · have hno : ∀ rq, regMap rq ≠ r' := fun rq h => by
              have := congrArg Fin.val h; dsimp [regMap] at this; omega
            rw [hs.1 r' hno, hcfg1_eq]
            dsimp
            rw [happly_end.1 r' (Or.inl (by omega))]
            exact hinit_bnd r'
        split_ifs
        · exact hcfg2_bnd ⟨scratchBase + k1 + 1, by omega⟩
        · exact hcfg2_bnd r

private lemma isLogspaceComputableFn_snoc (k : ℕ)
    (f : ℕ → (Fin k → ℕ) → ℕ) (hf : IsLogspaceComputableFn k f)
    (g : ℕ → (Fin (k + 1) → ℕ) → ℕ) (hg : IsLogspaceComputableFn (k + 1) g) :
    IsLogspaceComputableFn k (fun n a => g n (Fin.snoc a (f n a))) := by
  intro K
  obtain ⟨Qf, hRf, Kout_f, hQf⟩ := hf K
  obtain ⟨Qg, hRg, Kout_g, hQg⟩ := hg (max K Kout_f)
  let scratchBase := k + 2
  let bankSize := max Qf.numRegs Qg.numRegs
  let R := scratchBase + bankSize + 1
  let regY : Fin R := ⟨scratchBase + bankSize, by omega⟩
  have hR : k + 1 < R := by dsimp [R, scratchBase]; omega
  let srcF : Fin Qf.numRegs → Option (Fin R) := fun rq =>
    if rq.1 = 0 then some ⟨0, by omega⟩
    else if h : rq.1 - 1 < k then some ⟨1 + (rq.1 - 1), by omega⟩
    else none
  let srcG : Fin Qg.numRegs → Option (Fin R) := fun rq =>
    if rq.1 = 0 then some ⟨0, by omega⟩
    else if h : rq.1 - 1 < k then some ⟨1 + (rq.1 - 1), by omega⟩
    else if rq.1 - 1 = k then some regY
    else none
  have hdisjF : ∀ rq src, srcF rq = some src → src.1 < scratchBase ∨ scratchBase + Qf.numRegs ≤ src.1 := by
    intro rq src hsrc; dsimp [srcF] at hsrc
    split_ifs at hsrc <;> (injection hsrc with h'; subst h'; exact Or.inl (by dsimp [scratchBase]; omega))
  have hdisjG : ∀ rq src, srcG rq = some src → src.1 < scratchBase ∨ scratchBase + Qg.numRegs ≤ src.1 := by
    intro rq src hsrc; dsimp [srcG] at hsrc
    split_ifs at hsrc
    · injection hsrc with h'; subst h'; exact Or.inl (by dsimp [scratchBase]; omega)
    · injection hsrc with h'; subst h'; exact Or.inl (by dsimp [scratchBase]; omega)
    · injection hsrc with h'; subst h'; exact Or.inr (by dsimp [regY, bankSize]; omega)
  let regMapF : Fin Qf.numRegs → Fin R := fun rq => ⟨scratchBase + rq.1, by omega⟩
  let regMapG : Fin Qg.numRegs → Fin R := fun rq => ⟨scratchBase + rq.1, by omega⟩
  have hinjF : Function.Injective regMapF := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp [regMapF] at this; omega)
  have hinjG : Function.Injective regMapG := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp [regMapG] at this; omega)
  let setupF := mkSetupAux R scratchBase Qf.numRegs (by omega) srcF Qf.numRegs le_rfl
  let setupG := mkSetupAux R scratchBase Qg.numRegs (by omega) srcG Qg.numRegs le_rfl
  let pc1 := setupF.length
  let pc2 := pc1 + Qf.numStates
  let pc3 := pc2 + 1
  let pc4 := pc3 + setupG.length
  let pc5 := pc4 + Qg.numStates
  let code : List (UInstr R) :=
    SeqOp.compile 0 setupF ++
      embedQInstrs Qf regMapF pc1 pc2 ++
      [.copy regY ⟨scratchBase + k + 1, by omega⟩ pc3] ++
      SeqOp.compile pc3 setupG ++
      embedQInstrs Qg regMapG pc4 pc5 ++
      [.copy ⟨k + 1, by omega⟩ ⟨scratchBase + k + 2, by omega⟩ (pc5 + 1), .halt]
  have hS : 0 < code.length := by simp [code]
  let P := compileUProg R (by omega) code hS
  have hcode_len : code.length = pc5 + 2 := by
    simp [code, pc5, pc4, pc3, pc2, pc1]; omega
  have hk1_P : k + 1 < P.numRegs := by dsimp [P]; omega
  have hpc1_P : pc1 < P.numStates := by simp [P, compileUProg_numStates, hcode_len, pc5, pc4, pc3, pc2]; omega
  have hpc2_P : pc2 < P.numStates := by simp [P, compileUProg_numStates, hcode_len, pc5, pc4, pc3]; omega
  have hpc3_P : pc3 < P.numStates := by simp [P, compileUProg_numStates, hcode_len, pc5, pc4]; omega
  have hpc4_P : pc4 < P.numStates := by simp [P, compileUProg_numStates, hcode_len, pc5]; omega
  have hpc5_P : pc5 < P.numStates := by simp [P, compileUProg_numStates, hcode_len]
  have hpc51_P : pc5 + 1 < P.numStates := by simp [P, compileUProg_numStates, hcode_len]
  refine ⟨P, hk1_P, max K (max Kout_f (max Kout_g 1)), fun n args hargs => ?_⟩
  let Kout := max K (max Kout_f (max Kout_g 1))
  have hK_le : K ≤ Kout := le_max_left _ _
  have hKf_le : Kout_f ≤ Kout := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKg_le : Kout_g ≤ Kout := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have h1_le : 1 ≤ Kout := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have h0_lt : 0 < (n + 2) ^ Kout := lt_trans (Nat.zero_lt_succ 0) (lp_one_lt_pow n Kout h1_le)
  let r0 : Fin R → ℕ := fun r => (P.runWithArgs n args 0).regs ⟨r.1, by simp [P]⟩
  have hinit_bnd : ∀ r : Fin R, r0 r < (n + 2) ^ Kout := by
    intro r; change (P.runWithArgs n args 0).regs ⟨r.1, by simp [P]⟩ < _; dsimp [LogspaceProg.runWithArgs]
    split_ifs
    · exact lp_n_lt_pow n Kout h1_le
    · exact lt_of_lt_of_le (hargs _) (lp_pow_mono_exp n hK_le)
    · exact h0_lt
  obtain ⟨Tf, hqf_halt, hqf_out, hqf_bnd⟩ := hQf n args hargs
  let gArgs : Fin (k + 1) → ℕ := Fin.snoc args (f n args)
  have hgArgs : ∀ j : Fin (k + 1), gArgs j < (n + 2) ^ max K Kout_f := by
    intro j
    by_cases hj : j.1 < k
    · have hj_eq : j = Fin.castSucc ⟨j.1, hj⟩ := Fin.ext rfl
      rw [show gArgs j = args ⟨j.1, hj⟩ by dsimp [gArgs]; conv_lhs => rw [hj_eq, Fin.snoc_castSucc]]
      exact lt_of_lt_of_le (hargs _) (lp_pow_mono_exp n (le_max_left _ _))
    · have hj_eq : j = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
      rw [show gArgs j = f n args by dsimp [gArgs]; conv_lhs => rw [hj_eq, Fin.snoc_last]]
      rw [← hqf_out]
      exact lt_of_lt_of_le (hqf_bnd Tf le_rfl ⟨k + 1, hRf⟩) (lp_pow_mono_exp n (le_max_right _ _))
  obtain ⟨Tg, hqg_halt, hqg_out, hqg_bnd⟩ := hQg n gArgs hgArgs
  have hsetupF := compileUProg_seqOps (R := R) (by omega) code hS 0 setupF
    (by simp [hcode_len, pc5, pc4, pc3, pc2, pc1]; omega)
    (fun i hi => ⟨by omega, by
      have hc : code = SeqOp.compile 0 setupF ++
          (embedQInstrs Qf regMapF pc1 pc2 ++ [.copy regY ⟨scratchBase + k + 1, by omega⟩ pc3] ++
          SeqOp.compile pc3 setupG ++ embedQInstrs Qg regMapG pc4 pc5 ++
          [.copy ⟨k + 1, by omega⟩ ⟨scratchBase + k + 2, by omega⟩ (pc5 + 1), .halt]) := by
        simp [code, List.append_assoc]
      have hm := list_getElem_pfx hc (by simpa using hi)
        (by simp [hcode_len, pc5, pc4, pc3, pc2, pc1]; omega)
      have h0i : 0 + i = i := Nat.zero_add i
      simpa only [h0i, hm] using SeqOp.compile_getElem 0 setupF hi⟩)
    r0 []
  obtain ⟨hsetupF_end, hsetupF_steps⟩ := hsetupF
  have happlyF := applyList_mkSetupAux R scratchBase Qf.numRegs (by omega) srcF hdisjF Qf.numRegs le_rfl r0
  let cfg1 := Nat.iterate P.stepConfig pc1 (P.runWithArgs n args 0)
  have hcfg1_eq : cfg1 =
      { pc := ⟨pc1, hpc1_P⟩,
        regs := @SeqOp.applyList R setupF r0,
        out := [] } := by
    rw [show cfg1 = Nat.iterate P.stepConfig pc1 (P.runWithArgs n args 0) from rfl]
    change (compileUProg R (by omega) code hS).stepConfig^[pc1]
      ⟨⟨0, by simp [hcode_len, pc5, pc4, pc3, pc2, pc1]⟩, r0, []⟩ = _
    rw [hsetupF_end]
    exact progConfig_eq (Fin.ext (by simp [pc1])) (funext fun _ => rfl) rfl
  have hsubF_instr := compileUProg_embedQInstrs (R := R) (by omega) code hS Qf regMapF pc1 pc2
    (by simp [hcode_len, pc5, pc4, pc3, pc2]; omega) (by simp [hcode_len, pc5, pc4, pc3]; omega)
    (fun s => ⟨by simp [hcode_len, pc5, pc4, pc3, pc2]; omega, by
      have hc : code = SeqOp.compile 0 setupF ++ embedQInstrs Qf regMapF pc1 pc2 ++
          ([.copy regY ⟨scratchBase + k + 1, by omega⟩ pc3] ++ SeqOp.compile pc3 setupG ++
          embedQInstrs Qg regMapG pc4 pc5 ++
          [.copy ⟨k + 1, by omega⟩ ⟨scratchBase + k + 2, by omega⟩ (pc5 + 1), .halt]) := by
        simp [code, List.append_assoc]
      exact list_getElem_slice hc (by simp [pc1]) (by simp [s.isLt])
        (by simp [hcode_len, pc5, pc4, pc3, pc2]; omega)⟩)
  have hregs1 : ∀ rq : Fin Qf.numRegs, cfg1.regs (regMapF rq) = (Qf.runWithArgs n args 0).regs rq := by
    intro rq; rw [hcfg1_eq]; dsimp [regMapF]; rw [happlyF.2.1 rq.1 rq.isLt]
    dsimp [srcF]
    by_cases h0 : rq.1 = 0
    · rw [if_pos h0]; dsimp [r0, LogspaceProg.runWithArgs]; simp [h0]
    · rw [if_neg h0]
      by_cases h1 : rq.1 - 1 < k
      · rw [dif_pos h1]; dsimp [r0, LogspaceProg.runWithArgs]; simp [h0, h1]
      · rw [dif_neg h1]; dsimp [r0, LogspaceProg.runWithArgs]; simp [h0, h1]
  have hsubF := lpEmbedSubroutine P Qf regMapF hinjF
    (fun q => ⟨pc1 + q.1, by simp [P, hcode_len, pc5, pc4, pc3, pc2]; omega⟩) ⟨pc2, hpc2_P⟩ hsubF_instr
    n k args Kout_f Tf hqf_halt hqf_bnd cfg1 (by rw [hcfg1_eq]; rfl) hregs1
  obtain ⟨Δf, hΔf_pos, hsubF_pc, hsubF_out, hsubF_regs, hsubF_pres, hsubF_steps⟩ := hsubF
  let cfg2 := Nat.iterate P.stepConfig Δf cfg1
  have hstep3 : P.stepConfig cfg2 =
      { pc := ⟨pc3, hpc3_P⟩,
        regs := fun r => if r = ⟨scratchBase + bankSize, by simp [P]; omega⟩ then cfg2.regs ⟨scratchBase + k + 1, by simp [P]; omega⟩ else cfg2.regs r,
        out := [] } := by
    have hcopy3 : P.instr ⟨pc2, hpc2_P⟩ =
        .copy ⟨scratchBase + bankSize, by simp [P]; omega⟩ ⟨scratchBase + k + 1, by simp [P]; omega⟩ ⟨pc3, hpc3_P⟩ := by
      change (code[pc2]'(by simp [hcode_len, pc5, pc4, pc3]; omega)).toRegInstr code.length hS = _
      have hc : code = (SeqOp.compile 0 setupF ++ embedQInstrs Qf regMapF pc1 pc2) ++
          [.copy regY ⟨scratchBase + k + 1, by omega⟩ pc3] ++
          (SeqOp.compile pc3 setupG ++ embedQInstrs Qg regMapG pc4 pc5 ++
          [.copy ⟨k + 1, by omega⟩ ⟨scratchBase + k + 2, by omega⟩ (pc5 + 1), .halt]) := by
        simp [code, List.append_assoc]
      have hmid := list_getElem_slice0 hc (base := pc2) (by simp [pc2, pc1]) (by simp)
        (by simp [hcode_len, pc5, pc4, pc3]; omega)
      have hpc3_lt : pc3 < code.length := by simp [hcode_len, pc5, pc4]; omega
      rw [hmid]; simp [P, UInstr.toRegInstr, hpc3_lt, pc3, regY]
    have hcfg2_out : cfg2.out = [] := by
      change (P.stepConfig^[Δf] cfg1).out = []
      rw [hsubF_out, hcfg1_eq]
    dsimp [LogspaceProg.stepConfig]; rw [hsubF_pc, hcfg2_out, hcopy3]
  let cfg3 := P.stepConfig cfg2
  have hcfg3_bnd : ∀ r : Fin R, cfg3.regs r < (n + 2) ^ Kout := by
    have hcfg2_bnd : ∀ r : Fin R, cfg2.regs r < (n + 2) ^ Kout := fun r => by
      have hs := (hsubF_steps Δf le_rfl).2
      by_cases h1 : scratchBase ≤ r.1 ∧ r.1 < scratchBase + Qf.numRegs
      · have hrm : r = regMapF ⟨r.1 - scratchBase, by omega⟩ := Fin.ext (by dsimp [regMapF]; omega)
        rw [hrm]; exact lt_of_lt_of_le (hs.2 _) (lp_pow_mono_exp n hKf_le)
      · have hno : ∀ rq, regMapF rq ≠ r := fun rq h => by
          have := congrArg Fin.val h; dsimp [regMapF] at this; omega
        rw [hs.1 r hno, hcfg1_eq]; dsimp
        rw [happlyF.1 r (by omega)]; exact hinit_bnd r
    intro r
    let rP : Fin P.numRegs := ⟨r.1, by simp [P]⟩
    rw [show cfg3.regs r = (P.stepConfig cfg2).regs rP from congrArg cfg3.regs (Fin.ext rfl), hstep3]; dsimp
    split_ifs
    · exact hcfg2_bnd ⟨scratchBase + k + 1, by omega⟩
    · rw [show cfg2.regs rP = cfg2.regs r from congrArg cfg2.regs (Fin.ext rfl)]
      exact hcfg2_bnd r
  let r3 : Fin R → ℕ := fun r => cfg3.regs ⟨r.1, by simp [P]⟩
  have hr3_bnd : ∀ r : Fin R, r3 r < (n + 2) ^ Kout := fun r => hcfg3_bnd r
  have hsetupG := compileUProg_seqOps (R := R) (by omega) code hS pc3 setupG
    (by simp [hcode_len, pc5, pc4, pc3]; omega)
    (fun i hi => ⟨by simp [hcode_len, pc5, pc4, pc3]; omega, by
      have hc : code = (SeqOp.compile 0 setupF ++ embedQInstrs Qf regMapF pc1 pc2 ++
          [.copy regY ⟨scratchBase + k + 1, by omega⟩ pc3]) ++ SeqOp.compile pc3 setupG ++
          (embedQInstrs Qg regMapG pc4 pc5 ++
          [.copy ⟨k + 1, by omega⟩ ⟨scratchBase + k + 2, by omega⟩ (pc5 + 1), .halt]) := by
        simp [code, List.append_assoc]
      have hmid := list_getElem_slice hc (base := pc3) (i := i) (by simp [pc3, pc2, pc1]; omega) (by simpa using hi)
        (by simp [hcode_len, pc5, pc4, pc3]; omega)
      rw [hmid]; exact SeqOp.compile_getElem pc3 setupG hi⟩)
    r3 []
  obtain ⟨hsetupG_end, hsetupG_steps⟩ := hsetupG
  have happlyG := applyList_mkSetupAux R scratchBase Qg.numRegs (by omega) srcG hdisjG Qg.numRegs le_rfl r3
  let cfg4 := Nat.iterate P.stepConfig setupG.length cfg3
  have h3eq : cfg3 = { pc := ⟨pc3, hpc3_P⟩, regs := fun rp : Fin P.numRegs => r3 ⟨rp.1, by simpa [P] using rp.2⟩, out := [] } :=
    progConfig_eq (by dsimp [cfg3]; rw [hstep3]) (funext fun _ => rfl) (by dsimp [cfg3]; rw [hstep3])
  have hcfg4_eq : cfg4 =
      { pc := ⟨pc4, hpc4_P⟩,
        regs := @SeqOp.applyList R setupG r3,
        out := [] } := by
    rw [show cfg4 = Nat.iterate P.stepConfig setupG.length cfg3 from rfl, h3eq]
    change (compileUProg R (by omega) code hS).stepConfig^[setupG.length]
      { pc := ⟨pc3, by simp [hcode_len, pc5, pc4, pc3]; omega⟩, regs := r3, out := [] } = _
    rw [hsetupG_end]
    exact progConfig_eq (Fin.ext (by simp [pc4])) (funext fun _ => rfl) rfl
  have hr3_pres_init : ∀ r : Fin R, r.1 < scratchBase → r3 r = r0 r := by
    intro r hr
    let rP : Fin P.numRegs := ⟨r.1, by simp [P]⟩
    have hne : rP ≠ ⟨scratchBase + bankSize, by simp [P]; omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp [rP] at this; omega
    have hnoF : ∀ rq, regMapF rq ≠ r := fun rq h => by
      have := congrArg Fin.val h; dsimp [regMapF] at this; omega
    rw [show r3 r = (P.stepConfig cfg2).regs rP from congrArg cfg3.regs (Fin.ext rfl), hstep3]; dsimp
    rw [if_neg hne, show cfg2.regs rP = cfg2.regs r from congrArg cfg2.regs (Fin.ext rfl),
      hsubF_pres r hnoF, hcfg1_eq]; dsimp
    exact happlyF.1 r (Or.inl hr)
  have hr3_regY : r3 regY = f n args := by
    change (P.stepConfig cfg2).regs ⟨scratchBase + bankSize, by simp [P]; omega⟩ = f n args
    rw [hstep3]; dsimp; rw [if_pos rfl]
    have heq_f : cfg2.regs ⟨scratchBase + k + 1, by simp [P]; omega⟩ = cfg2.regs (regMapF ⟨k + 1, hRf⟩) :=
      congrArg cfg2.regs (Fin.ext (by dsimp [regMapF]; omega))
    rw [heq_f, hsubF_regs ⟨k + 1, hRf⟩, hqf_out]
  have hsubG_instr := compileUProg_embedQInstrs (R := R) (by omega) code hS Qg regMapG pc4 pc5
    (by simp [hcode_len, pc5, pc4]) (by simp [hcode_len, pc5])
    (fun s => ⟨by simp [hcode_len, pc5, pc4]; omega, by
      have hc : code = (SeqOp.compile 0 setupF ++ embedQInstrs Qf regMapF pc1 pc2 ++
          [.copy regY ⟨scratchBase + k + 1, by omega⟩ pc3] ++ SeqOp.compile pc3 setupG) ++
          embedQInstrs Qg regMapG pc4 pc5 ++
          [.copy ⟨k + 1, by omega⟩ ⟨scratchBase + k + 2, by omega⟩ (pc5 + 1), .halt] := by
        simp [code, List.append_assoc]
      exact list_getElem_slice hc (base := pc4) (i := s.1) (by simp [pc4, pc3, pc2, pc1]; omega) (by simp [s.isLt])
        (by simp [hcode_len, pc5, pc4]; omega)⟩)
  have hregs4 : ∀ rq : Fin Qg.numRegs, cfg4.regs (regMapG rq) = (Qg.runWithArgs n gArgs 0).regs rq := by
    intro rq; rw [hcfg4_eq]; dsimp [regMapG]; rw [happlyG.2.1 rq.1 rq.isLt]
    dsimp [srcG]
    by_cases h0 : rq.1 = 0
    · rw [if_pos h0]; dsimp
      change r3 ⟨0, by omega⟩ = _
      rw [hr3_pres_init ⟨0, by omega⟩ (by dsimp [scratchBase]; omega)]
      dsimp [r0, LogspaceProg.runWithArgs]; simp [h0]
    · rw [if_neg h0]
      by_cases h1 : rq.1 - 1 < k
      · rw [dif_pos h1]; dsimp
        rw [hr3_pres_init ⟨1 + (rq.1 - 1), by omega⟩ (by dsimp [scratchBase]; omega)]
        dsimp [r0, LogspaceProg.runWithArgs]
        have hlt : rq.1 - 1 < k + 1 := by omega
        simp only [h0, ↓reduceIte, hlt, ↓reduceDIte]
        have hg : ∀ h', gArgs ⟨rq.1 - 1, h'⟩ = args ⟨rq.1 - 1, h1⟩ := fun _ => by
          dsimp [gArgs]
          rw [show (⟨rq.1 - 1, _⟩ : Fin (k + 1)) = Fin.castSucc ⟨rq.1 - 1, h1⟩ from Fin.ext rfl, Fin.snoc_castSucc]
        rw [hg]; simp [h1]
      · by_cases h2 : rq.1 - 1 = k
        · rw [dif_neg h1, if_pos h2]; dsimp
          rw [hr3_regY]
          dsimp [LogspaceProg.runWithArgs]
          have hlt : rq.1 - 1 < k + 1 := by omega
          simp only [h0, ↓reduceIte, hlt, ↓reduceDIte]
          have hj_eq : (⟨rq.1 - 1, hlt⟩ : Fin (k + 1)) = Fin.last k := Fin.ext h2
          rw [hj_eq]; dsimp [gArgs]; rw [Fin.snoc_last]
        · rw [dif_neg h1, if_neg h2]; dsimp
          dsimp [LogspaceProg.runWithArgs]
          have hlt : ¬rq.1 - 1 < k + 1 := by omega
          simp [h0, hlt]
  have hsubG := lpEmbedSubroutine P Qg regMapG hinjG
    (fun q => ⟨pc4 + q.1, by simp [P, hcode_len, pc5, pc4]; omega⟩) ⟨pc5, hpc5_P⟩ hsubG_instr
    n (k + 1) gArgs Kout_g Tg hqg_halt hqg_bnd cfg4 (by rw [hcfg4_eq]; rfl) hregs4
  obtain ⟨Δg, hΔg_pos, hsubG_pc, hsubG_out, hsubG_regs, hsubG_pres, hsubG_steps⟩ := hsubG
  let cfg5 := Nat.iterate P.stepConfig Δg cfg4
  have hstep6 : P.stepConfig cfg5 =
      { pc := ⟨pc5 + 1, hpc51_P⟩,
        regs := fun r => if r = ⟨k + 1, hk1_P⟩ then cfg5.regs ⟨scratchBase + k + 2, by simp [P]; omega⟩
          else cfg5.regs r,
        out := cfg5.out } := by
    have hcopy6 : P.instr ⟨pc5, hpc5_P⟩ =
        .copy ⟨k + 1, hk1_P⟩ ⟨scratchBase + k + 2, by simp [P]; omega⟩ ⟨pc5 + 1, hpc51_P⟩ := by
      change (code[pc5]'(by simp [hcode_len])).toRegInstr code.length hS = _
      have hc : code = (SeqOp.compile 0 setupF ++ embedQInstrs Qf regMapF pc1 pc2 ++
          [.copy regY ⟨scratchBase + k + 1, by omega⟩ pc3] ++ SeqOp.compile pc3 setupG ++
          embedQInstrs Qg regMapG pc4 pc5) ++
          [.copy ⟨k + 1, by omega⟩ ⟨scratchBase + k + 2, by omega⟩ (pc5 + 1), .halt] := by
        simp [code, List.append_assoc]
      have hright := list_getElem_sfx0 hc (base := pc5) (by simp [pc5, pc4, pc3, pc2, pc1]; omega)
        (by simp) (by simp [hcode_len])
      rw [hright]; simp [P, UInstr.toRegInstr, hcode_len]
    dsimp [LogspaceProg.stepConfig]; rw [hsubG_pc, hcopy6]
  have hhalt6 : P.instr ⟨pc5 + 1, hpc51_P⟩ = .halt := by
    change (code[pc5 + 1]'(by simp [hcode_len])).toRegInstr code.length hS = .halt
    have hc : code = (SeqOp.compile 0 setupF ++ embedQInstrs Qf regMapF pc1 pc2 ++
        [.copy regY ⟨scratchBase + k + 1, by omega⟩ pc3] ++ SeqOp.compile pc3 setupG ++
        embedQInstrs Qg regMapG pc4 pc5) ++
        [.copy ⟨k + 1, by omega⟩ ⟨scratchBase + k + 2, by omega⟩ (pc5 + 1), .halt] := by
      simp [code, List.append_assoc]
    have hright := list_getElem_sfx hc (base := pc5) (i := 1) (by simp [pc5, pc4, pc3, pc2, pc1]; omega)
      (by simp) (by simp [hcode_len])
    rw [hright]; rfl
  let T_tot := pc1 + Δf + 1 + setupG.length + Δg + 1
  have hcfg4_bnd : ∀ r : Fin R, cfg4.regs r < (n + 2) ^ Kout := fun r => by
    rw [hcfg4_eq]; exact happlyG.2.2 _ h0_lt hr3_bnd r
  have hcfg5_bnd : ∀ r : Fin R, cfg5.regs r < (n + 2) ^ Kout := fun r => by
    have hs := (hsubG_steps Δg le_rfl).2
    by_cases h1 : scratchBase ≤ r.1 ∧ r.1 < scratchBase + Qg.numRegs
    · have hrm : r = regMapG ⟨r.1 - scratchBase, by omega⟩ := Fin.ext (by dsimp [regMapG]; omega)
      rw [hrm]; exact lt_of_lt_of_le (hs.2 _) (lp_pow_mono_exp n hKg_le)
    · have hno : ∀ rq, regMapG rq ≠ r := fun rq h => by
        have := congrArg Fin.val h; dsimp [regMapG] at this; omega
      rw [hs.1 r hno]; exact hcfg4_bnd r
  have h_it3 : Nat.iterate P.stepConfig (pc1 + Δf + 1) (P.runWithArgs n args 0) = cfg3 := by
    rw [Function.iterate_succ_apply', lpProg_step_add]
  have h_it4 : Nat.iterate P.stepConfig (pc1 + Δf + 1 + setupG.length) (P.runWithArgs n args 0) = cfg4 := by
    rw [lpProg_step_add, h_it3]
  have h_it5 : Nat.iterate P.stepConfig (pc1 + Δf + 1 + setupG.length + Δg) (P.runWithArgs n args 0) = cfg5 := by
    rw [lpProg_step_add, h_it4]
  have h_it6 : Nat.iterate P.stepConfig T_tot (P.runWithArgs n args 0) = P.stepConfig cfg5 := by
    change Nat.iterate P.stepConfig ((pc1 + Δf + 1 + setupG.length + Δg) + 1) _ = _
    rw [Function.iterate_succ_apply', h_it5]
  refine ⟨T_tot, ?_, ?_, ?_⟩
  · rw [lpProg_runWithArgs_eq_iterate, h_it6, hstep6]; exact hhalt6
  · rw [lpProg_runWithArgs_eq_iterate, h_it6, hstep6]; dsimp; rw [if_pos rfl]
    have heq_reg : cfg5.regs ⟨scratchBase + k + 2, by simp [P]; omega⟩ = cfg5.regs (regMapG ⟨k + 2, hRg⟩) :=
      congrArg cfg5.regs (Fin.ext (by dsimp [regMapG]; omega))
    rw [heq_reg, hsubG_regs ⟨k + 2, hRg⟩, hqg_out]
  · intro t ht (r : Fin R)
    rw [lpProg_runWithArgs_eq_iterate]
    by_cases ht1 : t ≤ pc1
    · change ((compileUProg R (by omega) code hS).stepConfig^[t]
        { pc := ⟨0, by simp [hcode_len, pc5, pc4, pc3, pc2, pc1]⟩,
          regs := r0, out := [] }).regs r < _
      rw [(hsetupF_steps t ht1).2]
      dsimp [setupF]
      rw [mkSetupAux_take]
      · exact (applyList_mkSetupAux R scratchBase Qf.numRegs (by omega) srcF hdisjF t
          (by simp [pc1, setupF] at ht1; exact ht1) r0).2.2 ((n + 2) ^ Kout) h0_lt hinit_bnd r
      · simp [pc1, setupF] at ht1; exact ht1
    · by_cases ht2 : t ≤ pc1 + Δf
      · have hs_eq : t = pc1 + (t - pc1) := by omega
        rw [hs_eq, lpProg_step_add]
        have hs := (hsubF_steps (t - pc1) (by omega)).2
        by_cases h1 : scratchBase ≤ r.1 ∧ r.1 < scratchBase + Qf.numRegs
        · have hrm : r = regMapF ⟨r.1 - scratchBase, by omega⟩ := Fin.ext (by dsimp [regMapF]; omega)
          rw [hrm]; exact lt_of_lt_of_le (hs.2 _) (lp_pow_mono_exp n hKf_le)
        · have hno : ∀ rq, regMapF rq ≠ r := fun rq h => by
            have := congrArg Fin.val h; dsimp [regMapF] at this; omega
          rw [hs.1 r hno, hcfg1_eq]; dsimp
          rw [happlyF.1 r (by omega)]; exact hinit_bnd r
      · by_cases ht3 : t = pc1 + Δf + 1
        · subst ht3
          rw [h_it3]
          exact hcfg3_bnd r
        · by_cases ht4 : t ≤ pc1 + Δf + 1 + setupG.length
          · have hs_eq : t = (pc1 + Δf + 1) + (t - (pc1 + Δf + 1)) := by omega
            rw [hs_eq, lpProg_step_add, h_it3, h3eq]
            change ((compileUProg R (by omega) code hS).stepConfig^[t - (pc1 + Δf + 1)]
              { pc := ⟨pc3, by simp [hcode_len, pc5, pc4, pc3]; omega⟩, regs := r3, out := [] }).regs r < _
            rw [(hsetupG_steps (t - (pc1 + Δf + 1)) (by omega)).2]
            dsimp [setupG]
            rw [mkSetupAux_take]
            · exact (applyList_mkSetupAux R scratchBase Qg.numRegs (by omega) srcG hdisjG
                (t - (pc1 + Δf + 1)) (by simp [setupG] at ht4; omega) r3).2.2 ((n + 2) ^ Kout) h0_lt hr3_bnd r
            · simp [setupG] at ht4; omega
          · by_cases ht5 : t ≤ pc1 + Δf + 1 + setupG.length + Δg
            · have hs_eq : t = (pc1 + Δf + 1 + setupG.length) + (t - (pc1 + Δf + 1 + setupG.length)) := by omega
              rw [hs_eq, lpProg_step_add, h_it4]
              have hs := (hsubG_steps (t - (pc1 + Δf + 1 + setupG.length)) (by omega)).2
              by_cases h1 : scratchBase ≤ r.1 ∧ r.1 < scratchBase + Qg.numRegs
              · have hrm : r = regMapG ⟨r.1 - scratchBase, by omega⟩ := Fin.ext (by dsimp [regMapG]; omega)
                rw [hrm]; exact lt_of_lt_of_le (hs.2 _) (lp_pow_mono_exp n hKg_le)
              · have hno : ∀ rq, regMapG rq ≠ r := fun rq h => by
                  have := congrArg Fin.val h; dsimp [regMapG] at this; omega
                rw [hs.1 r hno]; exact hcfg4_bnd r
            · have ht_eq : t = T_tot := by omega
              rw [ht_eq, h_it6, hstep6]; dsimp
              split_ifs <;> exact hcfg5_bnd _

private lemma isLogspaceComputableFn_compVec_aux (r : ℕ) :
    ∀ (k : ℕ) (h : ℕ → (Fin (k + r) → ℕ) → ℕ) (gs : Fin r → ℕ → (Fin k → ℕ) → ℕ),
      IsLogspaceComputableFn (k + r) h →
      (∀ j, IsLogspaceComputableFn k (gs j)) →
      IsLogspaceComputableFn k (fun n a =>
        h n (fun i => if hi : i.1 < k then a ⟨i.1, hi⟩ else gs ⟨i.1 - k, by omega⟩ n a)) := by
  induction r with
  | zero =>
    intro k h gs hh _
    have h_eq : (fun n (a : Fin k → ℕ) =>
        h n (fun i : Fin (k + 0) => if hi : i.1 < k then a ⟨i.1, hi⟩
          else gs ⟨i.1 - k, by omega⟩ n a)) =
        fun n a => h n (fun i : Fin (k + 0) => a ⟨i.1, i.2⟩) := by
      funext n a; congr 1; funext i; exact dif_pos i.2
    rw [h_eq]
    exact isLogspaceComputableFn_reindex (k + 0) k h hh (fun i => ⟨i.1, i.2⟩)
  | succ r ih =>
    intro k h gs hh hgs
    let hCast : ℕ → (Fin ((k + r) + 1) → ℕ) → ℕ :=
      fun n b => h n (fun i => b ⟨i.1, by omega⟩)
    have hhCast : IsLogspaceComputableFn ((k + r) + 1) hCast :=
      isLogspaceComputableFn_reindex (k + (r + 1)) ((k + r) + 1) h hh (fun i => ⟨i.1, by omega⟩)
    let lastFn : ℕ → (Fin (k + r) → ℕ) → ℕ :=
      fun n b => gs ⟨r, Nat.lt_succ_self r⟩ n (fun i => b ⟨i.1, by omega⟩)
    have hlastFn : IsLogspaceComputableFn (k + r) lastFn :=
      isLogspaceComputableFn_reindex k (k + r) (gs ⟨r, Nat.lt_succ_self r⟩)
        (hgs ⟨r, Nat.lt_succ_self r⟩) (fun i => ⟨i.1, by omega⟩)
    let h' : ℕ → (Fin (k + r) → ℕ) → ℕ := fun n b => hCast n (Fin.snoc b (lastFn n b))
    have hh' : IsLogspaceComputableFn (k + r) h' :=
      isLogspaceComputableFn_snoc (k + r) lastFn hlastFn hCast hhCast
    have hres := ih k h' (fun j => gs ⟨j.1, by omega⟩) hh' (fun j => hgs ⟨j.1, by omega⟩)
    have h_eq : (fun n (a : Fin k → ℕ) =>
        h n (fun i : Fin (k + (r + 1)) =>
          if hi : i.1 < k then a ⟨i.1, hi⟩ else gs ⟨i.1 - k, by omega⟩ n a)) =
        fun n a => h' n (fun i : Fin (k + r) =>
          if hi : i.1 < k then a ⟨i.1, hi⟩ else gs ⟨i.1 - k, by omega⟩ n a) := by
      funext n a
      dsimp [h', hCast, lastFn]
      congr 1; funext i
      have hcast : ∀ (x : Fin ((k + r) + 1)) (hx : x.1 < k + r), x = Fin.castSucc ⟨x.1, hx⟩ :=
        fun _ _ => Fin.ext rfl
      have hlast : ∀ (x : Fin ((k + r) + 1)), ¬x.1 < k + r → x = Fin.last (k + r) :=
        fun _ hx => Fin.ext (by rw [Fin.val_last]; omega)
      by_cases hi1 : i.1 < k + r
      · rw [hcast _ hi1, Fin.snoc_castSucc]
        by_cases hk : i.1 < k <;> simp [hk]
      · rw [hlast _ hi1, Fin.snoc_last]
        have hfl : (Fin.last (k + r)).1 = k + r := Fin.val_last (k + r)
        have hnotk : ¬(Fin.last (k + r)).1 < k := by rw [hfl]; omega
        rw [dif_neg hnotk]
        have hr_eq : (⟨(Fin.last (k + r)).1 - k, by rw [hfl]; omega⟩ : Fin (r + 1)) =
            ⟨r, Nat.lt_succ_self r⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hr_eq]
        congr 1; funext j; simp [j.2]
    rw [h_eq]
    exact hres

lemma isLogspaceComputableFn_compVec (m k : ℕ)
    (g : ℕ → (Fin m → ℕ) → ℕ) (hg : IsLogspaceComputableFn m g)
    (fs : Fin m → ℕ → (Fin k → ℕ) → ℕ) (hfs : ∀ j, IsLogspaceComputableFn k (fs j)) :
    IsLogspaceComputableFn k (fun n a => g n (fun j => fs j n a)) := by
  let h : ℕ → (Fin (k + m) → ℕ) → ℕ := fun n b => g n (fun j => b ⟨k + j.1, by omega⟩)
  have hh : IsLogspaceComputableFn (k + m) h :=
    isLogspaceComputableFn_reindex m (k + m) g hg (fun j => ⟨k + j.1, by omega⟩)
  have haux := isLogspaceComputableFn_compVec_aux m k h fs hh hfs
  have h_eq : (fun n a => g n (fun j => fs j n a)) =
      fun n a => h n (fun i => if hi : i.1 < k then a ⟨i.1, hi⟩ else fs ⟨i.1 - k, by omega⟩ n a) := by
    funext n a
    dsimp [h]
    congr 1; funext j
    rw [dif_neg (by omega)]
    congr 1; ext; simp
  rw [h_eq]
  exact haux

private lemma fin4_cases {R : ℕ} (hR : R = 4) (r : Fin R) :
    r = ⟨0, hR ▸ by decide⟩ ∨ r = ⟨1, hR ▸ by decide⟩ ∨
    r = ⟨2, hR ▸ by decide⟩ ∨ r = ⟨3, hR ▸ by decide⟩ := by
  subst hR; fin_cases r <;> simp

private lemma fin5_cases {R : ℕ} (hR : R = 5) (r : Fin R) :
    r = ⟨0, hR ▸ by decide⟩ ∨ r = ⟨1, hR ▸ by decide⟩ ∨ r = ⟨2, hR ▸ by decide⟩ ∨
    r = ⟨3, hR ▸ by decide⟩ ∨ r = ⟨4, hR ▸ by decide⟩ := by
  subst hR; fin_cases r <;> simp

private lemma fin8_cases {R : ℕ} (hR : R = 8) (r : Fin R) :
    r = ⟨0, hR ▸ by decide⟩ ∨ r = ⟨1, hR ▸ by decide⟩ ∨ r = ⟨2, hR ▸ by decide⟩ ∨
    r = ⟨3, hR ▸ by decide⟩ ∨ r = ⟨4, hR ▸ by decide⟩ ∨ r = ⟨5, hR ▸ by decide⟩ ∨
    r = ⟨6, hR ▸ by decide⟩ ∨ r = ⟨7, hR ▸ by decide⟩ := by
  subst hR; fin_cases r <;> simp

private lemma lp_addBase : IsLogspaceComputableFn 2 (fun _ a => a 0 + a 1) := by
  intro K
  let code : List (UInstr 4) := [.copy 3 1 1, .add 3 2 2, .halt]
  let P := compileUProg 4 (by decide) code (by simp [code])
  refine ⟨P, by dsimp [P]; decide, K + 1, fun n args hargs => ?_⟩
  let cfg0 := P.runWithArgs n args 0
  have hc0 : cfg0.pc = 0 ∧ cfg0.regs 0 = n ∧ cfg0.regs 1 = args 0 ∧
      cfg0.regs 2 = args 1 ∧ cfg0.regs 3 = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h1 : P.stepConfig cfg0 =
      { pc := 1, regs := fun k => if k = 3 then cfg0.regs 1 else cfg0.regs k, out := cfg0.out } := by
    dsimp [LogspaceProg.stepConfig]; rw [hc0.1]; rfl
  let cfg1 := P.stepConfig cfg0
  have h2 : P.stepConfig cfg1 =
      { pc := 2, regs := fun k => if k = 3 then cfg1.regs 3 + cfg1.regs 2 else cfg1.regs k, out := cfg1.out } := by
    dsimp [cfg1]; rw [h1]; dsimp [LogspaceProg.stepConfig]; rfl
  let M := (n + 2) ^ (K + 1)
  have hK1 : 1 ≤ K + 1 := by omega
  have ha0 : args 0 < (n + 2) ^ K := hargs 0
  have ha1 : args 1 < (n + 2) ^ K := hargs 1
  have hsum_lt : args 0 + args 1 < M :=
    lt_of_le_of_lt (by omega) (lp_two_mul_lt_pow n K (max (args 0) (args 1)) (max_lt ha0 ha1))
  have hn_lt : n < M := lp_n_lt_pow n (K + 1) hK1
  have ha0_lt : args 0 < M := lt_of_lt_of_le ha0 (lp_pow_mono_exp n (by omega))
  have ha1_lt : args 1 < M := lt_of_lt_of_le ha1 (lp_pow_mono_exp n (by omega))
  have h0_lt : 0 < M := lt_trans (Nat.zero_lt_succ 0) (lp_one_lt_pow n (K + 1) hK1)
  have hcfg0_bnd : ∀ r : Fin P.numRegs, cfg0.regs r < M := fun r => by
    rcases fin4_cases (rfl : P.numRegs = 4) r with rfl | rfl | rfl | rfl
    · change cfg0.regs 0 < M; rw [hc0.2.1]; exact hn_lt
    · change cfg0.regs 1 < M; rw [hc0.2.2.1]; exact ha0_lt
    · change cfg0.regs 2 < M; rw [hc0.2.2.2.1]; exact ha1_lt
    · change cfg0.regs 3 < M; rw [hc0.2.2.2.2]; exact h0_lt
  have hcfg1_bnd : ∀ r : Fin P.numRegs, cfg1.regs r < M := fun r => by
    dsimp [cfg1]; rw [h1]; dsimp; split_ifs <;> exact hcfg0_bnd _
  refine ⟨2, ?_, ?_, ?_⟩
  · change P.instr (P.stepConfig (P.stepConfig cfg0)).pc = .halt
    rw [h2]; rfl
  · change (P.stepConfig cfg1).regs 3 = _
    rw [h2]; dsimp [cfg1]; rw [h1]
    change cfg0.regs 1 + cfg0.regs 2 = args 0 + args 1
    rw [hc0.2.2.1, hc0.2.2.2.1]
  · intro t ht (r : Fin P.numRegs)
    cases t with
    | zero => exact hcfg0_bnd r
    | succ t1 =>
      cases t1 with
      | zero => exact hcfg1_bnd r
      | succ t2 =>
        have ht2 : t2 = 0 := by omega
        subst ht2
        change (P.stepConfig cfg1).regs r < M
        rw [h2]; dsimp; split_ifs
        · dsimp [cfg1]; rw [h1]
          change cfg0.regs 1 + cfg0.regs 2 < M
          rw [hc0.2.2.1, hc0.2.2.2.1]; exact hsum_lt
        · exact hcfg1_bnd r

private lemma lp_subBase : IsLogspaceComputableFn 2 (fun _ a => a 0 - a 1) := by
  intro K
  let code : List (UInstr 4) := [.copy 3 1 1, .sub 3 2 2, .halt]
  let P := compileUProg 4 (by decide) code (by simp [code])
  refine ⟨P, by dsimp [P]; decide, max K 1, fun n args hargs => ?_⟩
  let cfg0 := P.runWithArgs n args 0
  have hc0 : cfg0.pc = 0 ∧ cfg0.regs 0 = n ∧ cfg0.regs 1 = args 0 ∧
      cfg0.regs 2 = args 1 ∧ cfg0.regs 3 = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h1 : P.stepConfig cfg0 =
      { pc := 1, regs := fun k => if k = 3 then cfg0.regs 1 else cfg0.regs k, out := cfg0.out } := by
    dsimp [LogspaceProg.stepConfig]; rw [hc0.1]; rfl
  let cfg1 := P.stepConfig cfg0
  have h2 : P.stepConfig cfg1 =
      { pc := 2, regs := fun k => if k = 3 then cfg1.regs 3 - cfg1.regs 2 else cfg1.regs k, out := cfg1.out } := by
    dsimp [cfg1]; rw [h1]; dsimp [LogspaceProg.stepConfig]; rfl
  let M := (n + 2) ^ max K 1
  have hK1 : 1 ≤ max K 1 := le_max_right _ _
  have hn_lt : n < M := lp_n_lt_pow n (max K 1) hK1
  have ha0_lt : args 0 < M := lt_of_lt_of_le (hargs 0) (lp_pow_mono_exp n (le_max_left _ _))
  have ha1_lt : args 1 < M := lt_of_lt_of_le (hargs 1) (lp_pow_mono_exp n (le_max_left _ _))
  have h0_lt : 0 < M := lt_trans (Nat.zero_lt_succ 0) (lp_one_lt_pow n (max K 1) hK1)
  have hsub_lt : args 0 - args 1 < M := lt_of_le_of_lt (Nat.sub_le _ _) ha0_lt
  have hcfg0_bnd : ∀ r : Fin P.numRegs, cfg0.regs r < M := fun r => by
    rcases fin4_cases (rfl : P.numRegs = 4) r with rfl | rfl | rfl | rfl
    · change cfg0.regs 0 < M; rw [hc0.2.1]; exact hn_lt
    · change cfg0.regs 1 < M; rw [hc0.2.2.1]; exact ha0_lt
    · change cfg0.regs 2 < M; rw [hc0.2.2.2.1]; exact ha1_lt
    · change cfg0.regs 3 < M; rw [hc0.2.2.2.2]; exact h0_lt
  have hcfg1_bnd : ∀ r : Fin P.numRegs, cfg1.regs r < M := fun r => by
    dsimp [cfg1]; rw [h1]; dsimp; split_ifs <;> exact hcfg0_bnd _
  refine ⟨2, ?_, ?_, ?_⟩
  · change P.instr (P.stepConfig (P.stepConfig cfg0)).pc = .halt; rw [h2]; rfl
  · change (P.stepConfig cfg1).regs 3 = _
    rw [h2]; dsimp [cfg1]; rw [h1]
    change cfg0.regs 1 - cfg0.regs 2 = args 0 - args 1
    rw [hc0.2.2.1, hc0.2.2.2.1]
  · intro t ht (r : Fin P.numRegs)
    cases t with
    | zero => exact hcfg0_bnd r
    | succ t1 =>
      cases t1 with
      | zero => exact hcfg1_bnd r
      | succ t2 =>
        have ht2 : t2 = 0 := by omega
        subst ht2
        change (P.stepConfig cfg1).regs r < M
        rw [h2]; dsimp; split_ifs
        · dsimp [cfg1]; rw [h1]
          change cfg0.regs 1 - cfg0.regs 2 < M
          rw [hc0.2.2.1, hc0.2.2.2.1]; exact hsub_lt
        · exact hcfg1_bnd r

private lemma lp_iteBase : IsLogspaceComputableFn 3 (fun _ a => if a 0 = 0 then a 2 else a 1) := by
  intro K
  let code : List (UInstr 5) := [.zeroBranch 1 1 2, .copy 4 3 3, .copy 4 2 3, .halt]
  let P := compileUProg 5 (by decide) code (by simp [code])
  refine ⟨P, by dsimp [P]; decide, max K 1, fun n args hargs => ?_⟩
  let cfg0 := P.runWithArgs n args 0
  have hc0 : cfg0.pc = 0 ∧ cfg0.regs 0 = n ∧ cfg0.regs 1 = args 0 ∧
      cfg0.regs 2 = args 1 ∧ cfg0.regs 3 = args 2 ∧ cfg0.regs 4 = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  let M := (n + 2) ^ max K 1
  have hK1 : 1 ≤ max K 1 := le_max_right _ _
  have hn_lt : n < M := lp_n_lt_pow n (max K 1) hK1
  have ha0_lt : args 0 < M := lt_of_lt_of_le (hargs 0) (lp_pow_mono_exp n (le_max_left _ _))
  have ha1_lt : args 1 < M := lt_of_lt_of_le (hargs 1) (lp_pow_mono_exp n (le_max_left _ _))
  have ha2_lt : args 2 < M := lt_of_lt_of_le (hargs 2) (lp_pow_mono_exp n (le_max_left _ _))
  have h0_lt : 0 < M := lt_trans (Nat.zero_lt_succ 0) (lp_one_lt_pow n (max K 1) hK1)
  have hcfg0_bnd : ∀ r : Fin P.numRegs, cfg0.regs r < M := fun r => by
    rcases fin5_cases (rfl : P.numRegs = 5) r with rfl | rfl | rfl | rfl | rfl
    · change cfg0.regs 0 < M; rw [hc0.2.1]; exact hn_lt
    · change cfg0.regs 1 < M; rw [hc0.2.2.1]; exact ha0_lt
    · change cfg0.regs 2 < M; rw [hc0.2.2.2.1]; exact ha1_lt
    · change cfg0.regs 3 < M; rw [hc0.2.2.2.2.1]; exact ha2_lt
    · change cfg0.regs 4 < M; rw [hc0.2.2.2.2.2]; exact h0_lt
  by_cases ha0 : args 0 = 0
  · have h1 : P.stepConfig cfg0 = { cfg0 with pc := 1 } := by
      change { cfg0 with pc := if cfg0.regs 1 = 0 then 1 else 2 } = _
      rw [hc0.2.2.1, if_pos ha0]
    have h2 : P.stepConfig (P.stepConfig cfg0) =
        { pc := 3, regs := fun k => if k = 4 then cfg0.regs 3 else cfg0.regs k, out := cfg0.out } := by
      rw [h1]; dsimp [LogspaceProg.stepConfig]; rfl
    refine ⟨2, ?_, ?_, ?_⟩
    · change P.instr (P.stepConfig (P.stepConfig cfg0)).pc = .halt; rw [h2]; rfl
    · change (P.stepConfig (P.stepConfig cfg0)).regs 4 = _; rw [h2]
      change cfg0.regs 3 = if args 0 = 0 then args 2 else args 1
      rw [hc0.2.2.2.2.1, if_pos ha0]
    · intro t ht (r : Fin P.numRegs)
      cases t with
      | zero => exact hcfg0_bnd r
      | succ t1 =>
        cases t1 with
        | zero => change (P.stepConfig cfg0).regs r < M; rw [h1]; exact hcfg0_bnd r
        | succ t2 =>
          have ht2 : t2 = 0 := by omega
          subst ht2
          change (P.stepConfig (P.stepConfig cfg0)).regs r < M
          rw [h2]; dsimp; split_ifs <;> exact hcfg0_bnd _
  · have h1 : P.stepConfig cfg0 = { cfg0 with pc := 2 } := by
      change { cfg0 with pc := if cfg0.regs 1 = 0 then 1 else 2 } = _
      rw [hc0.2.2.1, if_neg ha0]
    have h2 : P.stepConfig (P.stepConfig cfg0) =
        { pc := 3, regs := fun k => if k = 4 then cfg0.regs 2 else cfg0.regs k, out := cfg0.out } := by
      rw [h1]; dsimp [LogspaceProg.stepConfig]; rfl
    refine ⟨2, ?_, ?_, ?_⟩
    · change P.instr (P.stepConfig (P.stepConfig cfg0)).pc = .halt; rw [h2]; rfl
    · change (P.stepConfig (P.stepConfig cfg0)).regs 4 = _; rw [h2]
      change cfg0.regs 2 = if args 0 = 0 then args 2 else args 1
      rw [hc0.2.2.2.1, if_neg ha0]
    · intro t ht (r : Fin P.numRegs)
      cases t with
      | zero => exact hcfg0_bnd r
      | succ t1 =>
        cases t1 with
        | zero => change (P.stepConfig cfg0).regs r < M; rw [h1]; exact hcfg0_bnd r
        | succ t2 =>
          have ht2 : t2 = 0 := by omega
          subst ht2
          change (P.stepConfig (P.stepConfig cfg0)).regs r < M
          rw [h2]; dsimp; split_ifs <;> exact hcfg0_bnd _

private lemma nat_log2_step (x : ℕ) (hx : 2 ≤ x) : Nat.log 2 x = Nat.log 2 (x / 2) + 1 :=
  Nat.log_of_one_lt_of_le (by decide) hx

private lemma nat_log2_le_self (x : ℕ) : Nat.log 2 x ≤ x := by
  refine Nat.strongRecOn x ?_
  intro x ih
  by_cases hx : x < 2
  · rw [Nat.log_of_lt hx]; omega
  · rw [nat_log2_step x (by omega)]
    have ih' := ih (x / 2) (Nat.div_lt_self (by omega) (by decide))
    omega

private lemma lp_logBase : IsLogspaceComputableFn 1 (fun _ a => Nat.log 2 (a 0)) := by
  intro K
  let code : List (UInstr 5) :=
    [ .loadConst 3 1 1
    , .copy 4 1 2
    , .sub 4 3 3
    , .zeroBranch 4 6 4
    , .shr1 1 5
    , .add 2 3 1
    , .halt ]
  let P := compileUProg 5 (by decide) code (by simp [code])
  refine ⟨P, by dsimp [P]; decide, max K 1, fun n args hargs => ?_⟩
  let M := (n + 2) ^ max K 1
  have hK1 : 1 ≤ max K 1 := le_max_right _ _
  have hn_lt : n < M := lp_n_lt_pow n (max K 1) hK1
  have hx0_lt : args 0 < M := lt_of_lt_of_le (hargs 0) (lp_pow_mono_exp n (le_max_left _ _))
  have h1_lt : 1 < M := lp_one_lt_pow n (max K 1) hK1
  have hloop : ∀ (x : ℕ), ∀ (acc : ℕ) (regs : Fin P.numRegs → ℕ) (out : List Bool),
      regs 0 = n → regs 1 = x → regs 2 = acc → regs 3 = 1 → regs 4 < M →
      x < M → acc + Nat.log 2 x < M →
      ∃ T : ℕ,
        let cfg0 : ProgConfig P.numRegs P.numStates := ⟨1, regs, out⟩
        let cfgT := Nat.iterate P.stepConfig T cfg0
        P.instr cfgT.pc = .halt ∧
        cfgT.regs 2 = acc + Nat.log 2 x ∧
        ∀ t ≤ T, ∀ r : Fin P.numRegs, (Nat.iterate P.stepConfig t cfg0).regs r < M := by
    intro x
    refine Nat.strongRecOn x ?_
    intro x ih acc regs out hr0 hr1 hr2 hr3 hr4 hx_lt hacc_lt
    let cfg0 : ProgConfig P.numRegs P.numStates := ⟨1, regs, out⟩
    have hcfg0_bnd : ∀ r : Fin P.numRegs, cfg0.regs r < M := fun r => by
      rcases fin5_cases (rfl : P.numRegs = 5) r with rfl | rfl | rfl | rfl | rfl
      · change regs 0 < M; rw [hr0]; exact hn_lt
      · change regs 1 < M; rw [hr1]; exact hx_lt
      · change regs 2 < M; rw [hr2]; exact lt_of_le_of_lt (Nat.le_add_right _ _) hacc_lt
      · change regs 3 < M; rw [hr3]; exact h1_lt
      · exact hr4
    have h1 : P.stepConfig cfg0 =
        { pc := 2, regs := fun k => if k = 4 then regs 1 else regs k, out := out } := by
      dsimp [LogspaceProg.stepConfig, cfg0]; rfl
    let cfg1 := P.stepConfig cfg0
    have h2 : P.stepConfig cfg1 =
        { pc := 3, regs := fun k => if k = 4 then cfg1.regs 4 - cfg1.regs 3 else cfg1.regs k, out := out } := by
      dsimp [cfg1]; rw [h1]; dsimp [LogspaceProg.stepConfig]; rfl
    let cfg2 := P.stepConfig cfg1
    have hcfg1_bnd : ∀ r : Fin P.numRegs, cfg1.regs r < M := fun r => by
      dsimp [cfg1]; rw [h1]; dsimp; split_ifs <;> exact hcfg0_bnd _
    have hcfg2_bnd : ∀ r : Fin P.numRegs, cfg2.regs r < M := fun r => by
      dsimp [cfg2]; rw [h2]; dsimp; split_ifs
      · exact lt_of_le_of_lt (Nat.sub_le _ _) (hcfg1_bnd 4)
      · exact hcfg1_bnd r
    have hcfg2_r4 : cfg2.regs 4 = x - 1 := by
      dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]
      change regs 1 - regs 3 = x - 1; rw [hr1, hr3]
    by_cases hx_le1 : x ≤ 1
    · have hx1_0 : x - 1 = 0 := by omega
      have h3 : P.stepConfig cfg2 = { cfg2 with pc := 6 } := by
        change { cfg2 with pc := if cfg2.regs 4 = 0 then 6 else 4 } = _
        rw [hcfg2_r4, hx1_0, if_pos rfl]
      refine ⟨3, ?_, ?_, ?_⟩
      · change P.instr (Nat.iterate P.stepConfig 3 cfg0).pc = .halt
        change P.instr (P.stepConfig cfg2).pc = .halt
        rw [h3]; rfl
      · change (Nat.iterate P.stepConfig 3 cfg0).regs 2 = _
        change (P.stepConfig cfg2).regs 2 = _
        rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]
        change regs 2 = acc + Nat.log 2 x
        rw [hr2, Nat.log_of_lt (show x < 2 by omega)]; rfl
      · intro t ht r
        cases t with
        | zero => exact hcfg0_bnd r
        | succ t1 =>
          cases t1 with
          | zero => exact hcfg1_bnd r
          | succ t2 =>
            cases t2 with
            | zero => exact hcfg2_bnd r
            | succ t3 =>
              have ht3 : t3 = 0 := by omega
              subst ht3
              change (P.stepConfig cfg2).regs r < M
              rw [h3]; exact hcfg2_bnd r
    · have hx_ge2 : 2 ≤ x := by omega
      have hx1_ne : x - 1 ≠ 0 := by omega
      have h3 : P.stepConfig cfg2 = { cfg2 with pc := 4 } := by
        change { cfg2 with pc := if cfg2.regs 4 = 0 then 6 else 4 } = _
        rw [hcfg2_r4, if_neg hx1_ne]
      let cfg3 := P.stepConfig cfg2
      have h4 : P.stepConfig cfg3 =
          { pc := 5, regs := fun k => if k = 1 then cfg3.regs 1 / 2 else cfg3.regs k, out := out } := by
        dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; dsimp [LogspaceProg.stepConfig]; rfl
      let cfg4 := P.stepConfig cfg3
      have h5 : P.stepConfig cfg4 =
          { pc := 1, regs := fun k => if k = 2 then cfg4.regs 2 + cfg4.regs 3 else cfg4.regs k, out := out } := by
        dsimp [cfg4]; rw [h4]; dsimp [LogspaceProg.stepConfig]; rfl
      let cfg5 := P.stepConfig cfg4
      have hcfg5_pc : cfg5.pc = 1 := by dsimp [cfg5]; rw [h5]
      have hcfg5_r0 : cfg5.regs 0 = n := by
        dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]
        exact hr0
      have hcfg5_r1 : cfg5.regs 1 = x / 2 := by
        dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]
        change regs 1 / 2 = x / 2; rw [hr1]
      have hcfg5_r2 : cfg5.regs 2 = acc + 1 := by
        dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]
        change regs 2 + regs 3 = acc + 1; rw [hr2, hr3]
      have hcfg5_r3 : cfg5.regs 3 = 1 := by
        dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]
        exact hr3
      have hcfg5_r4 : cfg5.regs 4 < M := by
        have hx1_lt : cfg2.regs 4 < M := by rw [hcfg2_r4]; omega
        dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; exact hx1_lt
      have hcfg5_eq : cfg5 = ⟨1, cfg5.regs, out⟩ :=
        progConfig_eq hcfg5_pc rfl (by dsimp [cfg5]; rw [h5])
      have hsum_eq : (acc + 1) + Nat.log 2 (x / 2) = acc + Nat.log 2 x := by
        rw [nat_log2_step x hx_ge2]; omega
      obtain ⟨T', hhalt', hout', hbnd'⟩ := ih (x / 2) (Nat.div_lt_self (by omega) (by decide))
        (acc + 1) cfg5.regs out hcfg5_r0 hcfg5_r1 hcfg5_r2 hcfg5_r3 hcfg5_r4 (by omega) (by omega)
      have hcfg3_bnd : ∀ r : Fin P.numRegs, cfg3.regs r < M := fun r => by dsimp [cfg3]; rw [h3]; exact hcfg2_bnd r
      have hcfg4_bnd : ∀ r : Fin P.numRegs, cfg4.regs r < M := fun r => by
        dsimp [cfg4]; rw [h4]; dsimp
        split_ifs
        · exact lt_of_le_of_lt (Nat.div_le_self _ _) (hcfg3_bnd 1)
        · exact hcfg3_bnd r
      refine ⟨5 + T', ?_, ?_, ?_⟩
      · rw [lpProg_step_add, show Nat.iterate P.stepConfig 5 cfg0 = cfg5 from rfl, hcfg5_eq]
        exact hhalt'
      · rw [lpProg_step_add, show Nat.iterate P.stepConfig 5 cfg0 = cfg5 from rfl, hcfg5_eq]
        rw [hout', hsum_eq]
      · intro t ht r
        cases t with
        | zero => exact hcfg0_bnd r
        | succ t1 =>
          cases t1 with
          | zero => exact hcfg1_bnd r
          | succ t2 =>
            cases t2 with
            | zero => exact hcfg2_bnd r
            | succ t3 =>
              cases t3 with
              | zero => exact hcfg3_bnd r
              | succ t4 =>
                cases t4 with
                | zero => exact hcfg4_bnd r
                | succ t5 =>
                  have ht_sub : t5 + 5 = 5 + t5 := by omega
                  change (Nat.iterate P.stepConfig (t5 + 5) cfg0).regs r < M
                  rw [ht_sub, lpProg_step_add, show Nat.iterate P.stepConfig 5 cfg0 = cfg5 from rfl, hcfg5_eq]
                  exact hbnd' t5 (by omega) r
  let cfg_init := P.runWithArgs n args 0
  have hc0 : cfg_init.pc = 0 ∧ cfg_init.regs 0 = n ∧ cfg_init.regs 1 = args 0 ∧
      cfg_init.regs 2 = 0 ∧ cfg_init.regs 3 = 0 ∧ cfg_init.regs 4 = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hinit1 : P.stepConfig cfg_init =
      { pc := 1, regs := fun k => if k = 3 then 1 else cfg_init.regs k, out := [] } := by
    dsimp [LogspaceProg.stepConfig]; rw [hc0.1]; rfl
  let cfg_loop := P.stepConfig cfg_init
  obtain ⟨T', hhalt', hout', hbnd'⟩ := hloop (args 0) 0 cfg_loop.regs []
    (by dsimp [cfg_loop]; rw [hinit1]; exact hc0.2.1)
    (by dsimp [cfg_loop]; rw [hinit1]; exact hc0.2.2.1)
    (by dsimp [cfg_loop]; rw [hinit1]; exact hc0.2.2.2.1)
    (by dsimp [cfg_loop]; rw [hinit1]; rfl)
    (by dsimp [cfg_loop]; rw [hinit1]; change cfg_init.regs 4 < M; rw [hc0.2.2.2.2.2]; exact lt_trans (Nat.zero_lt_succ 0) h1_lt)
    hx0_lt (by rw [zero_add]; exact lt_of_le_of_lt (nat_log2_le_self (args 0)) hx0_lt)
  have hcloop_eq : P.stepConfig (P.runWithArgs n args 0) = ⟨1, cfg_loop.regs, []⟩ :=
    progConfig_eq (by change (P.stepConfig cfg_init).pc = _; rw [hinit1]) rfl (by change (P.stepConfig cfg_init).out = _; rw [hinit1])
  refine ⟨1 + T', ?_, ?_, ?_⟩
  · rw [lpProg_runWithArgs_eq_iterate, lpProg_step_add, Function.iterate_one, hcloop_eq]
    exact hhalt'
  · rw [lpProg_runWithArgs_eq_iterate, lpProg_step_add, Function.iterate_one, hcloop_eq]
    change (P.stepConfig^[T'] ⟨1, cfg_loop.regs, []⟩).regs 2 = _
    rw [hout', zero_add]
  · intro t ht (r : Fin P.numRegs)
    rw [lpProg_runWithArgs_eq_iterate]
    cases t with
    | zero =>
      rcases fin5_cases (rfl : P.numRegs = 5) r with rfl | rfl | rfl | rfl | rfl
      · change cfg_init.regs 0 < M; rw [hc0.2.1]; exact hn_lt
      · change cfg_init.regs 1 < M; rw [hc0.2.2.1]; exact hx0_lt
      · change cfg_init.regs 2 < M; rw [hc0.2.2.2.1]; exact lt_trans (Nat.zero_lt_succ 0) h1_lt
      · change cfg_init.regs 3 < M; rw [hc0.2.2.2.2.1]; exact lt_trans (Nat.zero_lt_succ 0) h1_lt
      · change cfg_init.regs 4 < M; rw [hc0.2.2.2.2.2]; exact lt_trans (Nat.zero_lt_succ 0) h1_lt
    | succ t' =>
      have ht_sub : t' + 1 = 1 + t' := by omega
      rw [ht_sub, lpProg_step_add, Function.iterate_one, hcloop_eq]
      exact hbnd' t' (by omega) r

private lemma lp_mulBase : IsLogspaceComputableFn 2 (fun _ a => a 0 * a 1) := by
  intro K
  let code : List (UInstr 4) :=
    [ .zeroBranch 1 5 1
    , .lsbBranch 1 2 3
    , .add 3 2 3
    , .shr1 1 4
    , .shl1 2 0
    , .halt ]
  let P := compileUProg 4 (by decide) code (by simp [code])
  refine ⟨P, by dsimp [P]; decide, 2 * K + 1, fun n args hargs => ?_⟩
  let M := (n + 2) ^ (2 * K + 1)
  have hK1 : 1 ≤ 2 * K + 1 := by omega
  have hn_lt : n < M := lp_n_lt_pow n (2 * K + 1) hK1
  have hprod_lt2 : args 0 * args 1 < (n + 2) ^ (2 * K) := by
    have := Nat.mul_lt_mul'' (hargs 0) (hargs 1)
    simpa [two_mul, pow_add] using this
  have h2prod_lt : 2 * (args 0 * args 1) < M := lp_two_mul_lt_pow n (2 * K) (args 0 * args 1) hprod_lt2
  have ha0_lt : args 0 < M := lt_of_lt_of_le (hargs 0) (lp_pow_mono_exp n (by omega))
  have ha1_lt : args 1 < M := lt_of_lt_of_le (hargs 1) (lp_pow_mono_exp n (by omega))
  have hloop : ∀ (x : ℕ), ∀ (y acc : ℕ) (regs : Fin P.numRegs → ℕ) (out : List Bool),
      regs 0 = n → regs 1 = x → regs 2 = y → regs 3 = acc →
      acc + x * y = args 0 * args 1 → x < M → y < M →
      ∃ T : ℕ,
        let cfg0 : ProgConfig P.numRegs P.numStates := ⟨0, regs, out⟩
        let cfgT := Nat.iterate P.stepConfig T cfg0
        P.instr cfgT.pc = .halt ∧
        cfgT.regs 3 = args 0 * args 1 ∧
        ∀ t ≤ T, ∀ r : Fin P.numRegs, (Nat.iterate P.stepConfig t cfg0).regs r < M := by
    intro x
    refine Nat.strongRecOn x ?_
    intro x ih y acc regs out hr0 hr1 hr2 hr3 hinv hx_lt hy_lt
    let cfg0 : ProgConfig P.numRegs P.numStates := ⟨0, regs, out⟩
    have hacc_lt : acc < M := by
      have : acc ≤ args 0 * args 1 := by omega
      omega
    have hcfg0_bnd : ∀ r : Fin P.numRegs, cfg0.regs r < M := fun r => by
      rcases fin4_cases (rfl : P.numRegs = 4) r with rfl | rfl | rfl | rfl
      · change regs 0 < M; rw [hr0]; exact hn_lt
      · change regs 1 < M; rw [hr1]; exact hx_lt
      · change regs 2 < M; rw [hr2]; exact hy_lt
      · change regs 3 < M; rw [hr3]; exact hacc_lt
    by_cases hx0 : x = 0
    · have h1 : P.stepConfig cfg0 = { cfg0 with pc := 5 } := by
        dsimp [LogspaceProg.stepConfig, cfg0]
        change { cfg0 with pc := if regs 1 = 0 then 5 else 1 } = _
        rw [hr1, if_pos hx0]
      refine ⟨1, ?_, ?_, ?_⟩
      · change P.instr (P.stepConfig cfg0).pc = .halt; rw [h1]; rfl
      · change (P.stepConfig cfg0).regs 3 = _; rw [h1]
        change regs 3 = args 0 * args 1; rw [hr3]; rw [hx0, Nat.zero_mul, Nat.add_zero] at hinv; exact hinv
      · intro t ht r
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
        · exact hcfg0_bnd r
        · change (P.stepConfig cfg0).regs r < M; rw [h1]; exact hcfg0_bnd r
    · have hx_pos : 0 < x := Nat.pos_of_ne_zero hx0
      have h2y_lt : 2 * y < M := by
        have hxy : y ≤ x * y := Nat.le_mul_of_pos_left y hx_pos
        omega
      have h1 : P.stepConfig cfg0 = { cfg0 with pc := 1 } := by
        dsimp [LogspaceProg.stepConfig, cfg0]
        change { cfg0 with pc := if regs 1 = 0 then 5 else 1 } = _
        rw [hr1, if_neg hx0]
      let cfg1 := P.stepConfig cfg0
      have hcfg1_bnd : ∀ r, cfg1.regs r < M := fun r => by dsimp [cfg1]; rw [h1]; exact hcfg0_bnd r
      have hr1_1 : cfg1.regs 1 = x := by dsimp [cfg1]; rw [h1]; exact hr1
      rcases Nat.mod_two_eq_zero_or_one x with heven | hodd
      · have h2 : P.stepConfig cfg1 = { cfg1 with pc := 3 } := by
          have hpc1 : cfg1.pc = 1 := by dsimp [cfg1]; rw [h1]
          dsimp [LogspaceProg.stepConfig]
          rw [hpc1]
          change { cfg1 with pc := if cfg1.regs 1 % 2 = 1 then 2 else 3 } = _
          rw [hr1_1, if_neg (by omega)]
        let cfg2 := P.stepConfig cfg1
        have h3 : P.stepConfig cfg2 =
            { pc := 4, regs := fun k => if k = 1 then cfg2.regs 1 / 2 else cfg2.regs k, out := out } := by
          dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; dsimp [LogspaceProg.stepConfig]; rfl
        let cfg3 := P.stepConfig cfg2
        have h4 : P.stepConfig cfg3 =
            { pc := 0, regs := fun k => if k = 2 then 2 * cfg3.regs 2 else cfg3.regs k, out := out } := by
          dsimp [cfg3]; rw [h3]; dsimp [LogspaceProg.stepConfig]; rfl
        let cfg4 := P.stepConfig cfg3
        have hcfg2_bnd : ∀ r, cfg2.regs r < M := fun r => by dsimp [cfg2]; rw [h2]; exact hcfg1_bnd r
        have hcfg3_bnd : ∀ r, cfg3.regs r < M := fun r => by
          dsimp [cfg3]; rw [h3]; dsimp
          split_ifs
          · exact lt_of_le_of_lt (Nat.div_le_self _ _) (hcfg2_bnd 1)
          · exact hcfg2_bnd r
        have hcfg4_r0 : cfg4.regs 0 = n := by
          dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr0
        have hcfg4_r1 : cfg4.regs 1 = x / 2 := by
          dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]
          change regs 1 / 2 = x / 2; rw [hr1]
        have hcfg4_r2 : cfg4.regs 2 = 2 * y := by
          dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]
          change 2 * regs 2 = 2 * y; rw [hr2]
        have hcfg4_r3 : cfg4.regs 3 = acc := by
          dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr3
        have hinv' : acc + (x / 2) * (2 * y) = args 0 * args 1 := by
          have hx2 : 2 * (x / 2) = x := by omega
          calc acc + (x / 2) * (2 * y) = acc + (2 * (x / 2)) * y := by ring
            _ = acc + x * y := by rw [hx2]
            _ = args 0 * args 1 := hinv
        have hcfg4_eq : cfg4 = ⟨0, cfg4.regs, out⟩ :=
          progConfig_eq (by dsimp [cfg4]; rw [h4]) rfl (by dsimp [cfg4]; rw [h4])
        obtain ⟨T', hhalt', hout', hbnd'⟩ := ih (x / 2) (Nat.div_lt_self hx_pos (by decide))
          (2 * y) acc cfg4.regs out hcfg4_r0 hcfg4_r1 hcfg4_r2 hcfg4_r3 hinv'
          (lt_of_le_of_lt (Nat.div_le_self _ _) hx_lt) h2y_lt
        refine ⟨4 + T', ?_, ?_, ?_⟩
        · rw [lpProg_step_add, show Nat.iterate P.stepConfig 4 cfg0 = cfg4 from rfl, hcfg4_eq]
          exact hhalt'
        · rw [lpProg_step_add, show Nat.iterate P.stepConfig 4 cfg0 = cfg4 from rfl, hcfg4_eq]
          exact hout'
        · intro t ht r
          cases t with
          | zero => exact hcfg0_bnd r
          | succ t1 =>
            cases t1 with
            | zero => exact hcfg1_bnd r
            | succ t2 =>
              cases t2 with
              | zero => exact hcfg2_bnd r
              | succ t3 =>
                cases t3 with
                | zero => exact hcfg3_bnd r
                | succ t4 =>
                  have ht_sub : t4 + 4 = 4 + t4 := by omega
                  change (Nat.iterate P.stepConfig (t4 + 4) cfg0).regs r < M
                  rw [ht_sub, lpProg_step_add, show Nat.iterate P.stepConfig 4 cfg0 = cfg4 from rfl, hcfg4_eq]
                  exact hbnd' t4 (by omega) r
      · have h2 : P.stepConfig cfg1 = { cfg1 with pc := 2 } := by
          have hpc1 : cfg1.pc = 1 := by dsimp [cfg1]; rw [h1]
          dsimp [LogspaceProg.stepConfig]
          rw [hpc1]
          change { cfg1 with pc := if cfg1.regs 1 % 2 = 1 then 2 else 3 } = _
          rw [hr1_1, if_pos hodd]
        let cfg2 := P.stepConfig cfg1
        have h3 : P.stepConfig cfg2 =
            { pc := 3, regs := fun k => if k = 3 then cfg2.regs 3 + cfg2.regs 2 else cfg2.regs k, out := out } := by
          dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; dsimp [LogspaceProg.stepConfig]; rfl
        let cfg3 := P.stepConfig cfg2
        have h4 : P.stepConfig cfg3 =
            { pc := 4, regs := fun k => if k = 1 then cfg3.regs 1 / 2 else cfg3.regs k, out := out } := by
          dsimp [cfg3]; rw [h3]; dsimp [LogspaceProg.stepConfig]; rfl
        let cfg4 := P.stepConfig cfg3
        have h5 : P.stepConfig cfg4 =
            { pc := 0, regs := fun k => if k = 2 then 2 * cfg4.regs 2 else cfg4.regs k, out := out } := by
          dsimp [cfg4]; rw [h4]; dsimp [LogspaceProg.stepConfig]; rfl
        let cfg5 := P.stepConfig cfg4
        have hcfg2_bnd : ∀ r, cfg2.regs r < M := fun r => by dsimp [cfg2]; rw [h2]; exact hcfg1_bnd r
        have hacc_y_lt : acc + y < M := by
          have hy_le : y ≤ x * y := Nat.le_mul_of_pos_left y hx_pos
          omega
        have hcfg3_bnd : ∀ r, cfg3.regs r < M := fun r => by
          dsimp [cfg3]; rw [h3]; dsimp
          split_ifs
          · dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]
            change regs 3 + regs 2 < M; rw [hr3, hr2]; exact hacc_y_lt
          · exact hcfg2_bnd r
        have hcfg4_bnd : ∀ r, cfg4.regs r < M := fun r => by
          dsimp [cfg4]; rw [h4]; dsimp
          split_ifs
          · exact lt_of_le_of_lt (Nat.div_le_self _ _) (hcfg3_bnd 1)
          · exact hcfg3_bnd r
        have hcfg5_r0 : cfg5.regs 0 = n := by
          dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr0
        have hcfg5_r1 : cfg5.regs 1 = x / 2 := by
          dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]
          change regs 1 / 2 = x / 2; rw [hr1]
        have hcfg5_r2 : cfg5.regs 2 = 2 * y := by
          dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]
          change 2 * regs 2 = 2 * y; rw [hr2]
        have hcfg5_r3 : cfg5.regs 3 = acc + y := by
          dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]
          change regs 3 + regs 2 = acc + y; rw [hr3, hr2]
        have hinv' : (acc + y) + (x / 2) * (2 * y) = args 0 * args 1 := by
          have hx2 : 2 * (x / 2) + 1 = x := by omega
          calc (acc + y) + (x / 2) * (2 * y) = acc + (2 * (x / 2) + 1) * y := by ring
            _ = acc + x * y := by rw [hx2]
            _ = args 0 * args 1 := hinv
        have hcfg5_eq : cfg5 = ⟨0, cfg5.regs, out⟩ :=
          progConfig_eq (by dsimp [cfg5]; rw [h5]) rfl (by dsimp [cfg5]; rw [h5])
        obtain ⟨T', hhalt', hout', hbnd'⟩ := ih (x / 2) (Nat.div_lt_self hx_pos (by decide))
          (2 * y) (acc + y) cfg5.regs out hcfg5_r0 hcfg5_r1 hcfg5_r2 hcfg5_r3 hinv'
          (lt_of_le_of_lt (Nat.div_le_self _ _) hx_lt) h2y_lt
        refine ⟨5 + T', ?_, ?_, ?_⟩
        · rw [lpProg_step_add, show Nat.iterate P.stepConfig 5 cfg0 = cfg5 from rfl, hcfg5_eq]
          exact hhalt'
        · rw [lpProg_step_add, show Nat.iterate P.stepConfig 5 cfg0 = cfg5 from rfl, hcfg5_eq]
          exact hout'
        · intro t ht r
          cases t with
          | zero => exact hcfg0_bnd r
          | succ t1 =>
            cases t1 with
            | zero => exact hcfg1_bnd r
            | succ t2 =>
              cases t2 with
              | zero => exact hcfg2_bnd r
              | succ t3 =>
                cases t3 with
                | zero => exact hcfg3_bnd r
                | succ t4 =>
                  cases t4 with
                  | zero => exact hcfg4_bnd r
                  | succ t5 =>
                    have ht_sub : t5 + 5 = 5 + t5 := by omega
                    change (Nat.iterate P.stepConfig (t5 + 5) cfg0).regs r < M
                    rw [ht_sub, lpProg_step_add, show Nat.iterate P.stepConfig 5 cfg0 = cfg5 from rfl, hcfg5_eq]
                    exact hbnd' t5 (by omega) r
  let cfg_init := P.runWithArgs n args 0
  have hc0 : cfg_init.pc = 0 ∧ cfg_init.regs 0 = n ∧ cfg_init.regs 1 = args 0 ∧
      cfg_init.regs 2 = args 1 ∧ cfg_init.regs 3 = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨T, hhalt, hout, hbnd⟩ := hloop (args 0) (args 1) 0 cfg_init.regs []
    hc0.2.1 hc0.2.2.1 hc0.2.2.2.1 hc0.2.2.2.2 (by simp) ha0_lt ha1_lt
  have hceq : P.runWithArgs n args 0 = ⟨0, cfg_init.regs, []⟩ := progConfig_eq hc0.1 rfl rfl
  refine ⟨T, ?_, ?_, ?_⟩
  · rw [lpProg_runWithArgs_eq_iterate, hceq]; exact hhalt
  · rw [lpProg_runWithArgs_eq_iterate, hceq]; exact hout
  · intro t ht r; rw [lpProg_runWithArgs_eq_iterate, hceq]; exact hbnd t ht r

private def lpDivModCode (isMod : Bool) : List (UInstr 8) :=
  [ .zeroBranch 2 17 1
  , .copy 4 2 2
  , .loadConst 5 1 3
  , .copy 6 4 4
  , .sub 6 1 5
  , .zeroBranch 6 6 8
  , .shl1 4 7
  , .shl1 5 3
  , .shr1 4 9
  , .shr1 5 10
  , .zeroBranch 5 16 11
  , .copy 6 4 12
  , .sub 6 1 13
  , .zeroBranch 6 14 8
  , .sub 1 4 15
  , .add 7 5 8
  , (if isMod then .copy 3 1 17 else .copy 3 7 17)
  , .halt ]

@[reducible] private def lpDivModProg (isMod : Bool) : LogspaceProg :=
  compileUProg 8 (by decide) (lpDivModCode isMod) (by simp [lpDivModCode])

private lemma lp_divMod_phaseA (isMod : Bool) (n a b M : ℕ)
    (hb_pos : 0 < b) (hn_lt : n < M) (ha_M : a < M) (hb_M : b < M) (h2a_M : 2 * a < M)
    (h0_lt : 0 < M) :
    let P := lpDivModProg isMod
    ∀ (m : ℕ), ∀ (k d p cmp : ℕ) (regs : Fin P.numRegs → ℕ) (out : List Bool),
      a + 1 - d ≤ m → d = b * 2 ^ k → p = 2 ^ k → d < M →
      regs 0 = n → regs 1 = a → regs 2 = b → regs 3 = 0 →
      regs 4 = d → regs 5 = p → regs 6 = cmp → regs 7 = 0 → cmp < M →
      ∃ (ΔA : ℕ) (regsA : Fin P.numRegs → ℕ) (kA : ℕ),
        Nat.iterate P.stepConfig ΔA ⟨3, regs, out⟩ = ⟨8, regsA, out⟩ ∧
        regsA 0 = n ∧ regsA 1 = a ∧ regsA 2 = b ∧ regsA 3 = 0 ∧
        regsA 4 = b * 2 ^ kA ∧ regsA 5 = 2 ^ kA ∧ a < regsA 4 ∧ regsA 4 < M ∧
        regsA 6 < M ∧ regsA 7 = 0 ∧
        ∀ t ≤ ΔA, ∀ r : Fin P.numRegs, (Nat.iterate P.stepConfig t ⟨3, regs, out⟩).regs r < M := by
  intro P m
  refine Nat.strongRecOn m ?_
  intro m ih k d p cmp regs out hm hd hp hd_M hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hcmp_M
  let cfg0 : ProgConfig P.numRegs P.numStates := ⟨3, regs, out⟩
  have hp_le_d : p ≤ d := by
    rw [hd, hp]; exact Nat.le_mul_of_pos_left _ hb_pos
  have hp_M : p < M := lt_of_le_of_lt hp_le_d hd_M
  have hcfg0_bnd : ∀ r : Fin P.numRegs, cfg0.regs r < M := fun r => by
    rcases fin8_cases (rfl : P.numRegs = 8) r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change regs 0 < M; rw [hr0]; exact hn_lt
    · change regs 1 < M; rw [hr1]; exact ha_M
    · change regs 2 < M; rw [hr2]; exact hb_M
    · change regs 3 < M; rw [hr3]; exact h0_lt
    · change regs 4 < M; rw [hr4]; exact hd_M
    · change regs 5 < M; rw [hr5]; exact hp_M
    · change regs 6 < M; rw [hr6]; exact hcmp_M
    · change regs 7 < M; rw [hr7]; exact h0_lt
  have h1 : P.stepConfig cfg0 =
      { pc := 4, regs := fun r => if r = 6 then cfg0.regs 4 else cfg0.regs r, out := out } := by
    dsimp [LogspaceProg.stepConfig, cfg0]; rfl
  let cfg1 := P.stepConfig cfg0
  have h2 : P.stepConfig cfg1 =
      { pc := 5, regs := fun r => if r = 6 then cfg1.regs 6 - cfg1.regs 1 else cfg1.regs r, out := out } := by
    dsimp [cfg1]; rw [h1]; dsimp [LogspaceProg.stepConfig]; rfl
  let cfg2 := P.stepConfig cfg1
  have h_it1 : Nat.iterate P.stepConfig 1 cfg0 = cfg1 := by rw [Function.iterate_one]
  have h_it2 : Nat.iterate P.stepConfig 2 cfg0 = cfg2 := by
    rw [Function.iterate_succ_apply', h_it1]
  have hcfg1_bnd : ∀ r, cfg1.regs r < M := fun r => by
    dsimp [cfg1]; rw [h1]; dsimp; split_ifs <;> exact hcfg0_bnd _
  have hcfg2_bnd : ∀ r, cfg2.regs r < M := fun r => by
    dsimp [cfg2]; rw [h2]; dsimp; split_ifs
    · exact lt_of_le_of_lt (Nat.sub_le _ _) (hcfg1_bnd 6)
    · exact hcfg1_bnd r
  have hcfg2_r6 : cfg2.regs 6 = d - a := by
    dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]
    change regs 4 - regs 1 = d - a; rw [hr4, hr1]
  by_cases hda : d ≤ a
  · have hda0 : d - a = 0 := Nat.sub_eq_zero_of_le hda
    have h2d_M : 2 * d < M := by omega
    have h2p_M : 2 * p < M := by omega
    have h3 : P.stepConfig cfg2 = { cfg2 with pc := 6 } := by
      dsimp [LogspaceProg.stepConfig]
      have hpc2 : cfg2.pc = 5 := by dsimp [cfg2]; rw [h2]
      rw [hpc2]
      change { cfg2 with pc := if cfg2.regs 6 = 0 then 6 else 8 } = _
      rw [hcfg2_r6, hda0, if_pos rfl]
    let cfg3 := P.stepConfig cfg2
    have h4 : P.stepConfig cfg3 =
        { pc := 7, regs := fun r => if r = 4 then 2 * cfg3.regs 4 else cfg3.regs r, out := out } := by
      dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]
      dsimp [LogspaceProg.stepConfig]; rfl
    let cfg4 := P.stepConfig cfg3
    have h5 : P.stepConfig cfg4 =
        { pc := 3, regs := fun r => if r = 5 then 2 * cfg4.regs 5 else cfg4.regs r, out := out } := by
      dsimp [cfg4]; rw [h4]; dsimp [LogspaceProg.stepConfig]; rfl
    let cfg5 := P.stepConfig cfg4
    have h_it3 : Nat.iterate P.stepConfig 3 cfg0 = cfg3 := by
      rw [Function.iterate_succ_apply', h_it2]
    have h_it4 : Nat.iterate P.stepConfig 4 cfg0 = cfg4 := by
      rw [Function.iterate_succ_apply', h_it3]
    have h_it5 : Nat.iterate P.stepConfig 5 cfg0 = cfg5 := by
      rw [Function.iterate_succ_apply', h_it4]
    have hcfg3_bnd : ∀ r, cfg3.regs r < M := fun r => by dsimp [cfg3]; rw [h3]; exact hcfg2_bnd r
    have hcfg4_bnd : ∀ r, cfg4.regs r < M := fun r => by
      dsimp [cfg4]; rw [h4]; dsimp; split_ifs
      · have : cfg3.regs 4 = d := by
          dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr4
        rw [this]; exact h2d_M
      · exact hcfg3_bnd r
    have hd_pos : 0 < d := by rw [hd]; exact Nat.mul_pos hb_pos (Nat.pow_pos (by decide))
    have hm_lt : a + 1 - 2 * d < m := by omega
    have hcfg5_eq : cfg5 = ⟨3, cfg5.regs, out⟩ :=
      progConfig_eq (by dsimp [cfg5]; rw [h5]) rfl (by dsimp [cfg5]; rw [h5])
    have h5_r0 : cfg5.regs 0 = n := by dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr0
    have h5_r1 : cfg5.regs 1 = a := by dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr1
    have h5_r2 : cfg5.regs 2 = b := by dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr2
    have h5_r3 : cfg5.regs 3 = 0 := by dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr3
    have h5_r4 : cfg5.regs 4 = 2 * d := by dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; change 2 * regs 4 = 2 * d; rw [hr4]
    have h5_r5 : cfg5.regs 5 = 2 * p := by dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; change 2 * regs 5 = 2 * p; rw [hr5]
    have h5_r6 : cfg5.regs 6 = d - a := by dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; exact hcfg2_r6
    have h5_r7 : cfg5.regs 7 = 0 := by dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr7
    obtain ⟨Δ', regsA, kA, hrun', hA0, hA1, hA2, hA3, hA4, hA5, hAlt, hAM, hA6, hA7, hbnd'⟩ :=
      ih (a + 1 - 2 * d) hm_lt (k + 1) (2 * d) (2 * p) (d - a) cfg5.regs out le_rfl
        (by rw [hd, pow_succ]; ring) (by rw [hp, pow_succ]; ring) h2d_M
        h5_r0 h5_r1 h5_r2 h5_r3 h5_r4 h5_r5 h5_r6 h5_r7 (by rw [← hcfg2_r6]; exact hcfg2_bnd 6)
    refine ⟨5 + Δ', regsA, kA, ?_, hA0, hA1, hA2, hA3, hA4, hA5, hAlt, hAM, hA6, hA7, ?_⟩
    · rw [lpProg_step_add, h_it5, hcfg5_eq]; exact hrun'
    · intro t ht r
      by_cases ht5 : t < 5
      · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl | rfl | rfl
        · exact hcfg0_bnd r
        · rw [h_it1]; exact hcfg1_bnd r
        · rw [h_it2]; exact hcfg2_bnd r
        · rw [h_it3]; exact hcfg3_bnd r
        · rw [h_it4]; exact hcfg4_bnd r
      · have ht_sub : t = 5 + (t - 5) := by omega
        change (Nat.iterate P.stepConfig t cfg0).regs r < M
        rw [ht_sub, lpProg_step_add, h_it5, hcfg5_eq]
        exact hbnd' (t - 5) (by omega) r
  · have had_lt : a < d := by omega
    have hda_ne : d - a ≠ 0 := by omega
    have h3 : P.stepConfig cfg2 = { cfg2 with pc := 8 } := by
      dsimp [LogspaceProg.stepConfig]
      have hpc2 : cfg2.pc = 5 := by dsimp [cfg2]; rw [h2]
      rw [hpc2]
      change { cfg2 with pc := if cfg2.regs 6 = 0 then 6 else 8 } = _
      rw [hcfg2_r6, if_neg hda_ne]
    have h2_r4 : cfg2.regs 4 = d := by
      dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr4
    refine ⟨3, cfg2.regs, k, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (by rw [h2_r4]; exact had_lt),
      (by rw [h2_r4]; exact hd_M), ?_, ?_, ?_⟩
    · have h_it3' : Nat.iterate P.stepConfig 3 cfg0 = P.stepConfig cfg2 := by
        rw [Function.iterate_succ_apply', h_it2]
      rw [h_it3']
      exact progConfig_eq (by rw [h3]) rfl (by rw [h3]; dsimp [cfg2]; rw [h2])
    · dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr0
    · dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr1
    · dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr2
    · dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr3
    · dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; change regs 4 = b * 2 ^ k; rw [hr4, hd]
    · dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; change regs 5 = 2 ^ k; rw [hr5, hp]
    · exact hcfg2_bnd 6
    · dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr7
    · intro t ht r
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
      · exact hcfg0_bnd r
      · rw [h_it1]; exact hcfg1_bnd r
      · rw [h_it2]; exact hcfg2_bnd r
      · have h_it3' : Nat.iterate P.stepConfig 3 cfg0 = P.stepConfig cfg2 := by
          rw [Function.iterate_succ_apply', h_it2]
        rw [h_it3', h3]; exact hcfg2_bnd r

private lemma lp_divMod_phaseB (isMod : Bool) (n a b M : ℕ)
    (hb_pos : 0 < b) (hn_lt : n < M) (ha_M : a < M) (hb_M : b < M) (h0_lt : 0 < M) :
    let P := lpDivModProg isMod
    ∀ (k : ℕ), ∀ (rem q cmp : ℕ) (regs : Fin P.numRegs → ℕ) (out : List Bool),
      regs 0 = n → regs 1 = rem → regs 2 = b → regs 3 = 0 →
      regs 4 = b * 2 ^ k → regs 5 = 2 ^ k → regs 6 = cmp → regs 7 = q →
      q * b + rem = a → rem < b * 2 ^ k → b * 2 ^ k < M → cmp < M →
      ∃ ΔB : ℕ,
        let cfgT := Nat.iterate P.stepConfig ΔB ⟨8, regs, out⟩
        P.instr cfgT.pc = .halt ∧
        cfgT.regs 3 = (if isMod then a % b else a / b) ∧
        ∀ t ≤ ΔB, ∀ r : Fin P.numRegs, (Nat.iterate P.stepConfig t ⟨8, regs, out⟩).regs r < M := by
  intro P k
  induction k with
  | zero =>
    intro rem q cmp regs out hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hinv hrem_lt hd_M hcmp_M
    let cfg0 : ProgConfig P.numRegs P.numStates := ⟨8, regs, out⟩
    have hrem_b : rem < b := by simpa using hrem_lt
    have hq_le : q ≤ a := by
      have : q ≤ q * b := Nat.le_mul_of_pos_right q hb_pos
      omega
    have hcfg0_bnd : ∀ r : Fin P.numRegs, cfg0.regs r < M := fun r => by
      rcases fin8_cases (rfl : P.numRegs = 8) r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change regs 0 < M; rw [hr0]; exact hn_lt
      · change regs 1 < M; rw [hr1]; exact lt_of_le_of_lt (by omega) ha_M
      · change regs 2 < M; rw [hr2]; exact hb_M
      · change regs 3 < M; rw [hr3]; exact h0_lt
      · change regs 4 < M; rw [hr4]; exact hd_M
      · change regs 5 < M; rw [hr5]; exact lt_of_le_of_lt (Nat.le_mul_of_pos_left 1 hb_pos) (by simpa using hd_M)
      · change regs 6 < M; rw [hr6]; exact hcmp_M
      · change regs 7 < M; rw [hr7]; exact lt_of_le_of_lt hq_le ha_M
    have h1 : P.stepConfig cfg0 =
        { pc := 9, regs := fun r => if r = 4 then cfg0.regs 4 / 2 else cfg0.regs r, out := out } := by
      dsimp [LogspaceProg.stepConfig, cfg0]; rfl
    let cfg1 := P.stepConfig cfg0
    have h2 : P.stepConfig cfg1 =
        { pc := 10, regs := fun r => if r = 5 then cfg1.regs 5 / 2 else cfg1.regs r, out := out } := by
      dsimp [cfg1]; rw [h1]; dsimp [LogspaceProg.stepConfig]; rfl
    let cfg2 := P.stepConfig cfg1
    have hcfg2_r5 : cfg2.regs 5 = 0 := by
      dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]
      change regs 5 / 2 = 0; rw [hr5]; rfl
    have h3 : P.stepConfig cfg2 = { cfg2 with pc := 16 } := by
      dsimp [LogspaceProg.stepConfig]
      have hpc2 : cfg2.pc = 10 := by dsimp [cfg2]; rw [h2]
      rw [hpc2]
      change { cfg2 with pc := if cfg2.regs 5 = 0 then 16 else 11 } = _
      rw [hcfg2_r5, if_pos rfl]
    let cfg3 := P.stepConfig cfg2
    have h4 : P.stepConfig cfg3 =
        { pc := 17, regs := fun r => if r = 3 then (if isMod then cfg3.regs 1 else cfg3.regs 7) else cfg3.regs r,
          out := out } := by
      dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]
      dsimp [LogspaceProg.stepConfig]
      cases isMod <;> rfl
    have hcfg1_bnd : ∀ r, cfg1.regs r < M := fun r => by
      dsimp [cfg1]; rw [h1]; dsimp; split_ifs
      · exact lt_of_le_of_lt (Nat.div_le_self _ _) (hcfg0_bnd 4)
      · exact hcfg0_bnd r
    have hcfg2_bnd : ∀ r, cfg2.regs r < M := fun r => by
      dsimp [cfg2]; rw [h2]; dsimp; split_ifs
      · exact lt_of_le_of_lt (Nat.div_le_self _ _) (hcfg1_bnd 5)
      · exact hcfg1_bnd r
    have hcfg3_bnd : ∀ r, cfg3.regs r < M := fun r => by dsimp [cfg3]; rw [h3]; exact hcfg2_bnd r
    have h_it1 : Nat.iterate P.stepConfig 1 cfg0 = cfg1 := by rw [Function.iterate_one]
    have h_it2 : Nat.iterate P.stepConfig 2 cfg0 = cfg2 := by rw [Function.iterate_succ_apply', h_it1]
    have h_it3 : Nat.iterate P.stepConfig 3 cfg0 = cfg3 := by rw [Function.iterate_succ_apply', h_it2]
    have h_it4 : Nat.iterate P.stepConfig 4 cfg0 = P.stepConfig cfg3 := by rw [Function.iterate_succ_apply', h_it3]
    have hq_div : q = a / b := by
      rw [← hinv, Nat.add_comm, Nat.add_mul_div_right _ _ hb_pos, Nat.div_eq_of_lt hrem_b, zero_add]
    have hrem_mod : rem = a % b := by
      rw [← hinv, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_b]
    refine ⟨4, ?_, ?_, ?_⟩
    · change P.instr (P.stepConfig cfg3).pc = .halt; rw [h4]; rfl
    · change (P.stepConfig cfg3).regs 3 = _; rw [h4]; dsimp
      have hr1_3 : cfg3.regs 1 = rem := by dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr1
      have hr7_3 : cfg3.regs 7 = q := by dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr7
      cases isMod <;> simp [hr1_3, hr7_3, hq_div, hrem_mod]
    · intro t ht r
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl | rfl | rfl
      · exact hcfg0_bnd r
      · rw [h_it1]; exact hcfg1_bnd r
      · rw [h_it2]; exact hcfg2_bnd r
      · rw [h_it3]; exact hcfg3_bnd r
      · rw [h_it4, h4]; dsimp; split_ifs <;> exact hcfg3_bnd _
  | succ k' ih =>
    intro rem q cmp regs out hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hinv hrem_lt hd_M hcmp_M
    let cfg0 : ProgConfig P.numRegs P.numStates := ⟨8, regs, out⟩
    have hp_M : 2 ^ (k' + 1) < M := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hb_pos) hd_M
    have hrem_M : rem < M := lt_trans hrem_lt hd_M
    have hq_le : q ≤ a := by
      have : q ≤ q * b := Nat.le_mul_of_pos_right q hb_pos
      omega
    have hcfg0_bnd : ∀ r : Fin P.numRegs, cfg0.regs r < M := fun r => by
      rcases fin8_cases (rfl : P.numRegs = 8) r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · change regs 0 < M; rw [hr0]; exact hn_lt
      · change regs 1 < M; rw [hr1]; exact hrem_M
      · change regs 2 < M; rw [hr2]; exact hb_M
      · change regs 3 < M; rw [hr3]; exact h0_lt
      · change regs 4 < M; rw [hr4]; exact hd_M
      · change regs 5 < M; rw [hr5]; exact hp_M
      · change regs 6 < M; rw [hr6]; exact hcmp_M
      · change regs 7 < M; rw [hr7]; exact lt_of_le_of_lt hq_le ha_M
    have h1 : P.stepConfig cfg0 =
        { pc := 9, regs := fun r => if r = 4 then cfg0.regs 4 / 2 else cfg0.regs r, out := out } := by
      dsimp [LogspaceProg.stepConfig, cfg0]; rfl
    let cfg1 := P.stepConfig cfg0
    have h2 : P.stepConfig cfg1 =
        { pc := 10, regs := fun r => if r = 5 then cfg1.regs 5 / 2 else cfg1.regs r, out := out } := by
      dsimp [cfg1]; rw [h1]; dsimp [LogspaceProg.stepConfig]; rfl
    let cfg2 := P.stepConfig cfg1
    have hd_half : cfg2.regs 4 = b * 2 ^ k' := by
      dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]
      change regs 4 / 2 = b * 2 ^ k'
      rw [hr4, pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by decide)]
    have hp_half : cfg2.regs 5 = 2 ^ k' := by
      dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]
      change regs 5 / 2 = 2 ^ k'
      rw [hr5, pow_succ, Nat.mul_div_cancel _ (by decide)]
    have hp_ne0 : 2 ^ k' ≠ 0 := pow_ne_zero _ (by decide)
    have h3 : P.stepConfig cfg2 = { cfg2 with pc := 11 } := by
      dsimp [LogspaceProg.stepConfig]
      have hpc2 : cfg2.pc = 10 := by dsimp [cfg2]; rw [h2]
      rw [hpc2]
      change { cfg2 with pc := if cfg2.regs 5 = 0 then 16 else 11 } = _
      rw [hp_half, if_neg hp_ne0]
    let cfg3 := P.stepConfig cfg2
    have h4 : P.stepConfig cfg3 =
        { pc := 12, regs := fun r => if r = 6 then cfg3.regs 4 else cfg3.regs r, out := out } := by
      dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]
      dsimp [LogspaceProg.stepConfig]; rfl
    let cfg4 := P.stepConfig cfg3
    have h5 : P.stepConfig cfg4 =
        { pc := 13, regs := fun r => if r = 6 then cfg4.regs 6 - cfg4.regs 1 else cfg4.regs r, out := out } := by
      dsimp [cfg4]; rw [h4]; dsimp [LogspaceProg.stepConfig]; rfl
    let cfg5 := P.stepConfig cfg4
    have h_it1 : Nat.iterate P.stepConfig 1 cfg0 = cfg1 := by rw [Function.iterate_one]
    have h_it2 : Nat.iterate P.stepConfig 2 cfg0 = cfg2 := by rw [Function.iterate_succ_apply', h_it1]
    have h_it3 : Nat.iterate P.stepConfig 3 cfg0 = cfg3 := by rw [Function.iterate_succ_apply', h_it2]
    have h_it4 : Nat.iterate P.stepConfig 4 cfg0 = cfg4 := by rw [Function.iterate_succ_apply', h_it3]
    have h_it5 : Nat.iterate P.stepConfig 5 cfg0 = cfg5 := by rw [Function.iterate_succ_apply', h_it4]
    have hcfg1_bnd : ∀ r, cfg1.regs r < M := fun r => by
      dsimp [cfg1]; rw [h1]; dsimp; split_ifs
      · exact lt_of_le_of_lt (Nat.div_le_self _ _) (hcfg0_bnd 4)
      · exact hcfg0_bnd r
    have hcfg2_bnd : ∀ r, cfg2.regs r < M := fun r => by
      dsimp [cfg2]; rw [h2]; dsimp; split_ifs
      · exact lt_of_le_of_lt (Nat.div_le_self _ _) (hcfg1_bnd 5)
      · exact hcfg1_bnd r
    have hcfg3_bnd : ∀ r, cfg3.regs r < M := fun r => by dsimp [cfg3]; rw [h3]; exact hcfg2_bnd r
    have hcfg4_bnd : ∀ r, cfg4.regs r < M := fun r => by
      dsimp [cfg4]; rw [h4]; dsimp; split_ifs <;> exact hcfg3_bnd _
    have hcfg5_bnd : ∀ r, cfg5.regs r < M := fun r => by
      dsimp [cfg5]; rw [h5]; dsimp; split_ifs
      · exact lt_of_le_of_lt (Nat.sub_le _ _) (hcfg4_bnd 6)
      · exact hcfg4_bnd r
    have hcfg5_r6 : cfg5.regs 6 = b * 2 ^ k' - rem := by
      dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]
      have hr1_2 : cfg2.regs 1 = rem := by dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr1
      rw [hd_half, hr1_2]
    have hd'_M : b * 2 ^ k' < M := by
      have : b * 2 ^ k' ≤ b * 2 ^ (k' + 1) := by
        rw [pow_succ]; exact Nat.mul_le_mul_left b (by omega)
      exact lt_of_le_of_lt this hd_M
    by_cases hle : b * 2 ^ k' ≤ rem
    · have hsub0 : b * 2 ^ k' - rem = 0 := Nat.sub_eq_zero_of_le hle
      have h6 : P.stepConfig cfg5 = { cfg5 with pc := 14 } := by
        dsimp [LogspaceProg.stepConfig]
        have hpc5 : cfg5.pc = 13 := by dsimp [cfg5]; rw [h5]
        rw [hpc5]
        change { cfg5 with pc := if cfg5.regs 6 = 0 then 14 else 8 } = _
        rw [hcfg5_r6, hsub0, if_pos rfl]
      let cfg6 := P.stepConfig cfg5
      have h7 : P.stepConfig cfg6 =
          { pc := 15, regs := fun r => if r = 1 then cfg6.regs 1 - cfg6.regs 4 else cfg6.regs r, out := out } := by
        dsimp [cfg6]; rw [h6]; dsimp [cfg5]; rw [h5]; dsimp [LogspaceProg.stepConfig]; rfl
      let cfg7 := P.stepConfig cfg6
      have h8 : P.stepConfig cfg7 =
          { pc := 8, regs := fun r => if r = 7 then cfg7.regs 7 + cfg7.regs 5 else cfg7.regs r, out := out } := by
        dsimp [cfg7]; rw [h7]; dsimp [LogspaceProg.stepConfig]; rfl
      let cfg8 := P.stepConfig cfg7
      have h_it6 : Nat.iterate P.stepConfig 6 cfg0 = cfg6 := by rw [Function.iterate_succ_apply', h_it5]
      have h_it7 : Nat.iterate P.stepConfig 7 cfg0 = cfg7 := by rw [Function.iterate_succ_apply', h_it6]
      have h_it8 : Nat.iterate P.stepConfig 8 cfg0 = cfg8 := by rw [Function.iterate_succ_apply', h_it7]
      have hcfg6_bnd : ∀ r, cfg6.regs r < M := fun r => by dsimp [cfg6]; rw [h6]; exact hcfg5_bnd r
      have hcfg7_bnd : ∀ r, cfg7.regs r < M := fun r => by
        dsimp [cfg7]; rw [h7]; dsimp; split_ifs
        · exact lt_of_le_of_lt (Nat.sub_le _ _) (hcfg6_bnd 1)
        · exact hcfg6_bnd r
      have h8_eq : cfg8 = ⟨8, cfg8.regs, out⟩ :=
        progConfig_eq (by dsimp [cfg8]; rw [h8]) rfl (by dsimp [cfg8]; rw [h8])
      have h8_r0 : cfg8.regs 0 = n := by dsimp [cfg8]; rw [h8]; dsimp [cfg7]; rw [h7]; dsimp [cfg6]; rw [h6]; dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr0
      have h8_r1 : cfg8.regs 1 = rem - b * 2 ^ k' := by
        dsimp [cfg8]; rw [h8]; dsimp [cfg7]; rw [h7]; dsimp [cfg6]; rw [h6]; dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]
        have hr1_2 : cfg2.regs 1 = rem := by dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr1
        rw [hd_half, hr1_2]
      have h8_r2 : cfg8.regs 2 = b := by dsimp [cfg8]; rw [h8]; dsimp [cfg7]; rw [h7]; dsimp [cfg6]; rw [h6]; dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr2
      have h8_r3 : cfg8.regs 3 = 0 := by dsimp [cfg8]; rw [h8]; dsimp [cfg7]; rw [h7]; dsimp [cfg6]; rw [h6]; dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr3
      have h8_r4 : cfg8.regs 4 = b * 2 ^ k' := by dsimp [cfg8]; rw [h8]; dsimp [cfg7]; rw [h7]; dsimp [cfg6]; rw [h6]; dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; exact hd_half
      have h8_r5 : cfg8.regs 5 = 2 ^ k' := by dsimp [cfg8]; rw [h8]; dsimp [cfg7]; rw [h7]; dsimp [cfg6]; rw [h6]; dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; exact hp_half
      have h8_r6 : cfg8.regs 6 = b * 2 ^ k' - rem := by dsimp [cfg8]; rw [h8]; dsimp [cfg7]; rw [h7]; dsimp [cfg6]; rw [h6]; exact hcfg5_r6
      have h8_r7 : cfg8.regs 7 = q + 2 ^ k' := by
        dsimp [cfg8]; rw [h8]; dsimp [cfg7]; rw [h7]; dsimp [cfg6]; rw [h6]; dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]
        have hr7_2 : cfg2.regs 7 = q := by dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr7
        rw [hp_half, hr7_2]
      have hinv' : (q + 2 ^ k') * b + (rem - b * 2 ^ k') = a := by
        rw [add_mul, mul_comm (2 ^ k') b]
        omega
      have hrem'_lt : rem - b * 2 ^ k' < b * 2 ^ k' := by
        have h2k : b * 2 ^ (k' + 1) = b * 2 ^ k' + b * 2 ^ k' := by rw [pow_succ]; ring
        omega
      obtain ⟨Δ', hhalt', hout', hbnd'⟩ := ih (rem - b * 2 ^ k') (q + 2 ^ k') (b * 2 ^ k' - rem) cfg8.regs out
        h8_r0 h8_r1 h8_r2 h8_r3 h8_r4 h8_r5 h8_r6 h8_r7 hinv' hrem'_lt hd'_M (by rw [← hcfg5_r6]; exact hcfg5_bnd 6)
      refine ⟨8 + Δ', ?_, ?_, ?_⟩
      · rw [lpProg_step_add, h_it8, h8_eq]; exact hhalt'
      · rw [lpProg_step_add, h_it8, h8_eq]; exact hout'
      · intro t ht r
        by_cases ht8 : t < 8
        · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hcfg0_bnd r
          · rw [h_it1]; exact hcfg1_bnd r
          · rw [h_it2]; exact hcfg2_bnd r
          · rw [h_it3]; exact hcfg3_bnd r
          · rw [h_it4]; exact hcfg4_bnd r
          · rw [h_it5]; exact hcfg5_bnd r
          · rw [h_it6]; exact hcfg6_bnd r
          · rw [h_it7]; exact hcfg7_bnd r
        · have ht_sub : t = 8 + (t - 8) := by omega
          change (Nat.iterate P.stepConfig t cfg0).regs r < M
          rw [ht_sub, lpProg_step_add, h_it8, h8_eq]
          exact hbnd' (t - 8) (by omega) r
    · have hsub_ne : b * 2 ^ k' - rem ≠ 0 := by omega
      have h6 : P.stepConfig cfg5 = { cfg5 with pc := 8 } := by
        dsimp [LogspaceProg.stepConfig]
        have hpc5 : cfg5.pc = 13 := by dsimp [cfg5]; rw [h5]
        rw [hpc5]
        change { cfg5 with pc := if cfg5.regs 6 = 0 then 14 else 8 } = _
        rw [hcfg5_r6, if_neg hsub_ne]
      let cfg6 := P.stepConfig cfg5
      have h_it6 : Nat.iterate P.stepConfig 6 cfg0 = cfg6 := by rw [Function.iterate_succ_apply', h_it5]
      have h6_eq : cfg6 = ⟨8, cfg6.regs, out⟩ :=
        progConfig_eq (by dsimp [cfg6]; rw [h6]) rfl
          (by dsimp [cfg6]; rw [h6]; dsimp [cfg5]; rw [h5])
      have h6_r0 : cfg6.regs 0 = n := by dsimp [cfg6]; rw [h6]; dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr0
      have h6_r1 : cfg6.regs 1 = rem := by dsimp [cfg6]; rw [h6]; dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr1
      have h6_r2 : cfg6.regs 2 = b := by dsimp [cfg6]; rw [h6]; dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr2
      have h6_r3 : cfg6.regs 3 = 0 := by dsimp [cfg6]; rw [h6]; dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr3
      have h6_r4 : cfg6.regs 4 = b * 2 ^ k' := by dsimp [cfg6]; rw [h6]; dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; exact hd_half
      have h6_r5 : cfg6.regs 5 = 2 ^ k' := by dsimp [cfg6]; rw [h6]; dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; exact hp_half
      have h6_r6 : cfg6.regs 6 = b * 2 ^ k' - rem := by dsimp [cfg6]; rw [h6]; exact hcfg5_r6
      have h6_r7 : cfg6.regs 7 = q := by dsimp [cfg6]; rw [h6]; dsimp [cfg5]; rw [h5]; dsimp [cfg4]; rw [h4]; dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; exact hr7
      obtain ⟨Δ', hhalt', hout', hbnd'⟩ := ih rem q (b * 2 ^ k' - rem) cfg6.regs out
        h6_r0 h6_r1 h6_r2 h6_r3 h6_r4 h6_r5 h6_r6 h6_r7 hinv (by omega) hd'_M (by rw [← hcfg5_r6]; exact hcfg5_bnd 6)
      refine ⟨6 + Δ', ?_, ?_, ?_⟩
      · rw [lpProg_step_add, h_it6, h6_eq]; exact hhalt'
      · rw [lpProg_step_add, h_it6, h6_eq]; exact hout'
      · intro t ht r
        by_cases ht6 : t < 6
        · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5) with
            rfl | rfl | rfl | rfl | rfl | rfl
          · exact hcfg0_bnd r
          · rw [h_it1]; exact hcfg1_bnd r
          · rw [h_it2]; exact hcfg2_bnd r
          · rw [h_it3]; exact hcfg3_bnd r
          · rw [h_it4]; exact hcfg4_bnd r
          · rw [h_it5]; exact hcfg5_bnd r
        · have ht_sub : t = 6 + (t - 6) := by omega
          change (Nat.iterate P.stepConfig t cfg0).regs r < M
          rw [ht_sub, lpProg_step_add, h_it6, h6_eq]
          exact hbnd' (t - 6) (by omega) r

private lemma lp_divModBase (isMod : Bool) :
    IsLogspaceComputableFn 2 (fun _ a => if a 1 = 0 then 0 else if isMod then a 0 % a 1 else a 0 / a 1) := by
  intro K
  let P := lpDivModProg isMod
  refine ⟨P, by change 3 < 8; decide, K + 1, fun n args hargs => ?_⟩
  let a := args 0
  let b := args 1
  let M := (n + 2) ^ (K + 1)
  have hK1 : 1 ≤ K + 1 := by omega
  have hn_lt : n < M := lp_n_lt_pow n (K + 1) hK1
  have ha_lt : a < (n + 2) ^ K := hargs 0
  have hb_lt : b < (n + 2) ^ K := hargs 1
  have ha_M : a < M := lt_of_lt_of_le ha_lt (lp_pow_mono_exp n (by omega))
  have hb_M : b < M := lt_of_lt_of_le hb_lt (lp_pow_mono_exp n (by omega))
  have h2a_M : 2 * a < M := lp_two_mul_lt_pow n K a ha_lt
  have h1_lt : 1 < M := lp_one_lt_pow n (K + 1) hK1
  have h0_lt : 0 < M := lt_trans (Nat.zero_lt_succ 0) h1_lt
  let cfg_init := P.runWithArgs n args 0
  have hcfg_bnd0 : ∀ r : Fin P.numRegs, cfg_init.regs r < M := fun r => by
    rcases fin8_cases (rfl : P.numRegs = 8) r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hn_lt
    · exact ha_M
    · exact hb_M
    all_goals exact h0_lt
  by_cases hb0 : b = 0
  · have h1 : P.stepConfig cfg_init = { cfg_init with pc := 17 } := by
      change { cfg_init with pc := if b = 0 then 17 else 1 } = _
      rw [if_pos hb0]
    refine ⟨1, ?_, ?_, ?_⟩
    · rw [lpProg_runWithArgs_eq_iterate, Function.iterate_one, h1]; rfl
    · rw [lpProg_runWithArgs_eq_iterate, Function.iterate_one, h1]
      change cfg_init.regs 3 = if b = 0 then 0 else _
      rw [if_pos hb0]; rfl
    · intro t ht r
      rw [lpProg_runWithArgs_eq_iterate]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · exact hcfg_bnd0 r
      · rw [Function.iterate_one, h1]; exact hcfg_bnd0 r
  · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
    have h1 : P.stepConfig cfg_init = { cfg_init with pc := 1 } := by
      change { cfg_init with pc := if b = 0 then 17 else 1 } = _
      rw [if_neg hb0]
    let cfg1 := P.stepConfig cfg_init
    have h2 : P.stepConfig cfg1 =
        { pc := 2, regs := fun r => if r = 4 then cfg1.regs 2 else cfg1.regs r, out := [] } := by
      dsimp [cfg1]; rw [h1]; dsimp [LogspaceProg.stepConfig]; rfl
    let cfg2 := P.stepConfig cfg1
    have h3 : P.stepConfig cfg2 =
        { pc := 3, regs := fun r => if r = 5 then 1 else cfg2.regs r, out := [] } := by
      dsimp [cfg2]; rw [h2]; dsimp [LogspaceProg.stepConfig]; rfl
    let cfg3 := P.stepConfig cfg2
    have h_it1 : Nat.iterate P.stepConfig 1 cfg_init = cfg1 := by rw [Function.iterate_one]
    have h_it2 : Nat.iterate P.stepConfig 2 cfg_init = cfg2 := by rw [Function.iterate_succ_apply', h_it1]
    have h_it3 : Nat.iterate P.stepConfig 3 cfg_init = cfg3 := by rw [Function.iterate_succ_apply', h_it2]
    have hcfg1_bnd : ∀ r, cfg1.regs r < M := fun r => by dsimp [cfg1]; rw [h1]; exact hcfg_bnd0 r
    have hcfg2_bnd : ∀ r, cfg2.regs r < M := fun r => by dsimp [cfg2]; rw [h2]; dsimp; split_ifs <;> exact hcfg1_bnd _
    have h3_eq : cfg3 = ⟨3, cfg3.regs, []⟩ :=
      progConfig_eq (by dsimp [cfg3]; rw [h3]) rfl (by dsimp [cfg3]; rw [h3])
    have h3_r0 : cfg3.regs 0 = n := by dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; rfl
    have h3_r1 : cfg3.regs 1 = a := by dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; rfl
    have h3_r2 : cfg3.regs 2 = b := by dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; rfl
    have h3_r3 : cfg3.regs 3 = 0 := by dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; rfl
    have h3_r4 : cfg3.regs 4 = b := by dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; rfl
    have h3_r5 : cfg3.regs 5 = 1 := by dsimp [cfg3]; rw [h3]; rfl
    have h3_r6 : cfg3.regs 6 = 0 := by dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; rfl
    have h3_r7 : cfg3.regs 7 = 0 := by dsimp [cfg3]; rw [h3]; dsimp [cfg2]; rw [h2]; dsimp [cfg1]; rw [h1]; rfl
    obtain ⟨ΔA, regsA, kA, hA_end, hA0, hA1, hA2, hA3, hA4, hA5, hAlt, hAM, hA6, hA7, hAbnd⟩ :=
      lp_divMod_phaseA isMod n a b M hb_pos hn_lt ha_M hb_M h2a_M h0_lt
        (a + 1 - b) 0 b 1 0 cfg3.regs [] le_rfl (by simp) (by simp) hb_M
        h3_r0 h3_r1 h3_r2 h3_r3 h3_r4 h3_r5 h3_r6 h3_r7 h0_lt
    obtain ⟨ΔB, hB_halt, hB_out, hB_bnd⟩ :=
      lp_divMod_phaseB isMod n a b M hb_pos hn_lt ha_M hb_M h0_lt
        kA a 0 (regsA 6) regsA [] hA0 hA1 hA2 hA3 hA4 hA5 rfl hA7 (by simp)
        (by rw [← hA4]; exact hAlt) (by rw [← hA4]; exact hAM) hA6
    refine ⟨3 + ΔA + ΔB, ?_, ?_, ?_⟩
    · rw [lpProg_runWithArgs_eq_iterate, lpProg_step_add, lpProg_step_add, h_it3, h3_eq, hA_end]
      exact hB_halt
    · rw [lpProg_runWithArgs_eq_iterate, lpProg_step_add, lpProg_step_add, h_it3, h3_eq, hA_end]
      change ((lpDivModProg isMod).stepConfig^[ΔB] ⟨8, regsA, []⟩).regs 3 = _
      rw [hB_out]; simp [hb0, a, b]
    · intro t ht r
      rw [lpProg_runWithArgs_eq_iterate]
      by_cases ht3 : t < 3
      · rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
        · exact hcfg_bnd0 r
        · rw [h_it1]; exact hcfg1_bnd r
        · rw [h_it2]; exact hcfg2_bnd r
      · by_cases hleA : t ≤ 3 + ΔA
        · have ht_eq : t = 3 + (t - 3) := by omega
          rw [ht_eq, lpProg_step_add, h_it3, h3_eq]
          exact hAbnd (t - 3) (by omega) r
        · have ht_eq : t = (3 + ΔA) + (t - (3 + ΔA)) := by omega
          rw [ht_eq, lpProg_step_add, lpProg_step_add, h_it3, h3_eq, hA_end]
          exact hB_bnd (t - (3 + ΔA)) (by omega) r

private lemma lp_constFn (k c : ℕ) : IsLogspaceComputableFn k (fun _ _ => c) := by
  intro K
  let code : List (UInstr (k + 2)) := [.loadConst ⟨k + 1, by omega⟩ c 1, .halt]
  let P := compileUProg (k + 2) (by omega) code (by simp [code])
  refine ⟨P, by simp [P], max K (max (c + 1) 1), fun n args hargs => ?_⟩
  let Kout := max K (max (c + 1) 1)
  have hK1 : 1 ≤ Kout := le_trans (le_max_right _ _) (le_max_right _ _)
  have hKc : c + 1 ≤ Kout := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKK : K ≤ Kout := le_max_left _ _
  let M := (n + 2) ^ Kout
  have hk1_P : k + 1 < P.numRegs := by simp [P]
  have h1_P : 1 < P.numStates := by simp [P, code]
  have hinit : ∀ r : Fin P.numRegs, (P.runWithArgs n args 0).regs r < M := by
    intro r; dsimp [LogspaceProg.runWithArgs]
    split_ifs
    · exact lp_n_lt_pow n Kout hK1
    · exact lt_of_lt_of_le (hargs _) (lp_pow_mono_exp n hKK)
    · exact lt_trans (Nat.zero_lt_succ 0) (lp_one_lt_pow n Kout hK1)
  have hc_lt : c < M := lt_of_lt_of_le (lp_const_lt_pow n c) (lp_pow_mono_exp n hKc)
  have h1 : P.stepConfig (P.runWithArgs n args 0) =
      { pc := ⟨1, h1_P⟩,
        regs := fun r => if r = ⟨k + 1, hk1_P⟩ then c else (P.runWithArgs n args 0).regs r,
        out := [] } := by
    dsimp [LogspaceProg.stepConfig, LogspaceProg.runWithArgs, P, compileUProg, code, UInstr.toRegInstr]
    rfl
  refine ⟨1, ?_, ?_, ?_⟩
  · change P.instr (P.stepConfig (P.runWithArgs n args 0)).pc = .halt; rw [h1]; rfl
  · change (P.stepConfig (P.runWithArgs n args 0)).regs ⟨k + 1, hk1_P⟩ = _; rw [h1]; simp
  · intro t ht r
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
    · exact hinit r
    · rw [LogspaceProg.runWithArgs, h1]; dsimp; split_ifs
      · exact hc_lt
      · exact hinit r

private lemma lp_projFn (k : ℕ) (i : Fin k) : IsLogspaceComputableFn k (fun _ a => a i) := by
  intro K
  let code : List (UInstr (k + 2)) := [.copy ⟨k + 1, by omega⟩ ⟨1 + i.1, by omega⟩ 1, .halt]
  let P := compileUProg (k + 2) (by omega) code (by simp [code])
  refine ⟨P, by simp [P], max K 1, fun n args hargs => ?_⟩
  let Kout := max K 1
  have hK1 : 1 ≤ Kout := le_max_right _ _
  let M := (n + 2) ^ Kout
  have hk1_P : k + 1 < P.numRegs := by simp [P]
  have hi_P : 1 + i.1 < P.numRegs := by simp [P]; omega
  have h1_P : 1 < P.numStates := by simp [P, code]
  have hinit : ∀ r : Fin P.numRegs, (P.runWithArgs n args 0).regs r < M := by
    intro r; dsimp [LogspaceProg.runWithArgs]
    split_ifs
    · exact lp_n_lt_pow n Kout hK1
    · exact lt_of_lt_of_le (hargs _) (lp_pow_mono_exp n (le_max_left _ _))
    · exact lt_trans (Nat.zero_lt_succ 0) (lp_one_lt_pow n Kout hK1)
  have h1 : P.stepConfig (P.runWithArgs n args 0) =
      { pc := ⟨1, h1_P⟩,
        regs := fun r => if r = ⟨k + 1, hk1_P⟩ then (P.runWithArgs n args 0).regs ⟨1 + i.1, hi_P⟩
          else (P.runWithArgs n args 0).regs r,
        out := [] } := by
    dsimp [LogspaceProg.stepConfig, LogspaceProg.runWithArgs, P, compileUProg, code, UInstr.toRegInstr]
    rfl
  refine ⟨1, ?_, ?_, ?_⟩
  · change P.instr (P.stepConfig (P.runWithArgs n args 0)).pc = .halt; rw [h1]; rfl
  · change (P.stepConfig (P.runWithArgs n args 0)).regs ⟨k + 1, hk1_P⟩ = _; rw [h1]; dsimp
    simp [LogspaceProg.runWithArgs, i.isLt]
  · intro t ht r
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
    · exact hinit r
    · rw [LogspaceProg.runWithArgs, h1]; dsimp; split_ifs <;> exact hinit _

private lemma lp_nFn (k : ℕ) : IsLogspaceComputableFn k (fun n _ => n) := by
  intro K
  let code : List (UInstr (k + 2)) := [.copy ⟨k + 1, by omega⟩ ⟨0, by omega⟩ 1, .halt]
  let P := compileUProg (k + 2) (by omega) code (by simp [code])
  refine ⟨P, by simp [P], max K 1, fun n args hargs => ?_⟩
  let Kout := max K 1
  have hK1 : 1 ≤ Kout := le_max_right _ _
  let M := (n + 2) ^ Kout
  have hk1_P : k + 1 < P.numRegs := by simp [P]
  have h0_P : 0 < P.numRegs := by simp [P]
  have h1_P : 1 < P.numStates := by simp [P, code]
  have hinit : ∀ r : Fin P.numRegs, (P.runWithArgs n args 0).regs r < M := by
    intro r; dsimp [LogspaceProg.runWithArgs]
    split_ifs
    · exact lp_n_lt_pow n Kout hK1
    · exact lt_of_lt_of_le (hargs _) (lp_pow_mono_exp n (le_max_left _ _))
    · exact lt_trans (Nat.zero_lt_succ 0) (lp_one_lt_pow n Kout hK1)
  have h1 : P.stepConfig (P.runWithArgs n args 0) =
      { pc := ⟨1, h1_P⟩,
        regs := fun r => if r = ⟨k + 1, hk1_P⟩ then (P.runWithArgs n args 0).regs ⟨0, h0_P⟩
          else (P.runWithArgs n args 0).regs r,
        out := [] } := by
    dsimp [LogspaceProg.stepConfig, LogspaceProg.runWithArgs, P, compileUProg, code, UInstr.toRegInstr]
    rfl
  refine ⟨1, ?_, ?_, ?_⟩
  · change P.instr (P.stepConfig (P.runWithArgs n args 0)).pc = .halt; rw [h1]; rfl
  · change (P.stepConfig (P.runWithArgs n args 0)).regs ⟨k + 1, hk1_P⟩ = _; rw [h1]; dsimp
    simp [LogspaceProg.runWithArgs]
  · intro t ht r
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
    · exact hinit r
    · rw [LogspaceProg.runWithArgs, h1]; dsimp; split_ifs <;> exact hinit _

lemma toRegInstr_loadConst {R S : ℕ} (hS : 0 < S) {r r' : Fin R} {val : ℕ}
    {n : ℕ} {n' : Fin S} (hr : r.1 = r'.1) (hn : n = n'.1) :
    (UInstr.loadConst r val n).toRegInstr S hS = .loadConst r' val n' := by
  subst hn; obtain rfl := Fin.ext hr
  dsimp only [UInstr.toRegInstr]; congr 1; exact Fin.ext (if_pos n'.2)

lemma toRegInstr_copy {R S : ℕ} (hS : 0 < S) {d s d' s' : Fin R}
    {n : ℕ} {n' : Fin S} (hd : d.1 = d'.1) (hs : s.1 = s'.1) (hn : n = n'.1) :
    (UInstr.copy d s n).toRegInstr S hS = .copy d' s' n' := by
  subst hn; obtain rfl := Fin.ext hd; obtain rfl := Fin.ext hs
  dsimp only [UInstr.toRegInstr]; congr 1; exact Fin.ext (if_pos n'.2)

lemma toRegInstr_add {R S : ℕ} (hS : 0 < S) {d s d' s' : Fin R}
    {n : ℕ} {n' : Fin S} (hd : d.1 = d'.1) (hs : s.1 = s'.1) (hn : n = n'.1) :
    (UInstr.add d s n).toRegInstr S hS = .add d' s' n' := by
  subst hn; obtain rfl := Fin.ext hd; obtain rfl := Fin.ext hs
  dsimp only [UInstr.toRegInstr]; congr 1; exact Fin.ext (if_pos n'.2)

lemma toRegInstr_sub {R S : ℕ} (hS : 0 < S) {d s d' s' : Fin R}
    {n : ℕ} {n' : Fin S} (hd : d.1 = d'.1) (hs : s.1 = s'.1) (hn : n = n'.1) :
    (UInstr.sub d s n).toRegInstr S hS = .sub d' s' n' := by
  subst hn; obtain rfl := Fin.ext hd; obtain rfl := Fin.ext hs
  dsimp only [UInstr.toRegInstr]; congr 1; exact Fin.ext (if_pos n'.2)

lemma toRegInstr_shr1 {R S : ℕ} (hS : 0 < S) {r r' : Fin R}
    {n : ℕ} {n' : Fin S} (hr : r.1 = r'.1) (hn : n = n'.1) :
    (UInstr.shr1 r n).toRegInstr S hS = .shr1 r' n' := by
  subst hn; obtain rfl := Fin.ext hr
  dsimp only [UInstr.toRegInstr]; congr 1; exact Fin.ext (if_pos n'.2)

lemma toRegInstr_lsbBranch {R S : ℕ} (hS : 0 < S) {r r' : Fin R}
    {a b : ℕ} {a' b' : Fin S} (hr : r.1 = r'.1) (ha : a = a'.1) (hb : b = b'.1) :
    (UInstr.lsbBranch r a b).toRegInstr S hS = .lsbBranch r' a' b' := by
  subst ha; subst hb; obtain rfl := Fin.ext hr
  dsimp only [UInstr.toRegInstr]; congr 1
  · exact Fin.ext (if_pos a'.2)
  · exact Fin.ext (if_pos b'.2)

lemma toRegInstr_zeroBranch {R S : ℕ} (hS : 0 < S) {r r' : Fin R}
    {a b : ℕ} {a' b' : Fin S} (hr : r.1 = r'.1) (ha : a = a'.1) (hb : b = b'.1) :
    (UInstr.zeroBranch r a b).toRegInstr S hS = .zeroBranch r' a' b' := by
  subst ha; subst hb; obtain rfl := Fin.ext hr
  dsimp only [UInstr.toRegInstr]; congr 1
  · exact Fin.ext (if_pos a'.2)
  · exact Fin.ext (if_pos b'.2)

lemma toRegInstr_emit {R S : ℕ} (hS : 0 < S) {b : Bool}
    {n : ℕ} {n' : Fin S} (hn : n = n'.1) :
    (UInstr.emit (R := R) b n).toRegInstr S hS = .emit b n' := by
  subst hn; dsimp only [UInstr.toRegInstr]; congr 1; exact Fin.ext (if_pos n'.2)

private def lpNatRecCode (k R : ℕ) (hfit : k + 7 + k + 3 < R)
    (Qb Qs : LogspaceProg) (initOps setupB setupS : List (SeqOp R))
    (regMapB : Fin Qb.numRegs → Fin R) (regMapS : Fin Qs.numRegs → Fin R)
    (pc_qb pc_saveB pc_loop pc_setS pc_qs pc_postS : ℕ) : List (UInstr R) :=
  let scratchBase := k + 7
  let rBnd : Fin R := ⟨k + 2, by omega⟩
  let rI : Fin R := ⟨k + 3, by omega⟩
  let rAcc : Fin R := ⟨k + 4, by omega⟩
  let rOne : Fin R := ⟨k + 5, by omega⟩
  let rCmp : Fin R := ⟨k + 6, by omega⟩
  SeqOp.compile 0 (initOps ++ setupB) ++
    embedQInstrs Qb regMapB pc_qb pc_saveB ++
    [.copy rBnd ⟨scratchBase + k + 1, by omega⟩ pc_loop] ++
    [.copy rCmp rBnd (pc_loop + 1),
     .sub rCmp rI (pc_loop + 2),
     .zeroBranch rCmp (pc_postS + 2) pc_setS] ++
    SeqOp.compile pc_setS setupS ++
    embedQInstrs Qs regMapS pc_qs pc_postS ++
    [.copy rAcc ⟨scratchBase + k + 3, by omega⟩ (pc_postS + 1),
     .add rI rOne pc_loop] ++
    [.copy ⟨k + 1, by omega⟩ rAcc (pc_postS + 3), .halt]

private lemma lpNatRecCode_length (k R : ℕ) (hfit : k + 7 + k + 3 < R)
    (Qb Qs : LogspaceProg) (initOps setupB setupS : List (SeqOp R))
    (regMapB : Fin Qb.numRegs → Fin R) (regMapS : Fin Qs.numRegs → Fin R)
    (pc_qb pc_saveB pc_loop pc_setS pc_qs pc_postS pc_done : ℕ)
    (h1 : pc_qb = initOps.length + setupB.length)
    (h2 : pc_saveB = pc_qb + Qb.numStates) (h3 : pc_loop = pc_saveB + 1)
    (h4 : pc_setS = pc_loop + 3) (h5 : pc_qs = pc_setS + setupS.length)
    (h6 : pc_postS = pc_qs + Qs.numStates) (h7 : pc_done = pc_postS + 2) :
    (lpNatRecCode k R hfit Qb Qs initOps setupB setupS regMapB regMapS
      pc_qb pc_saveB pc_loop pc_setS pc_qs pc_postS).length = pc_done + 2 := by
  unfold lpNatRecCode
  simp only [List.length_append, List.length_cons, List.length_nil,
    SeqOp.compile_length, embedQInstrs_length]
  omega

private lemma lpNatRecCode_slices (k R : ℕ) (hfit : k + 7 + k + 3 < R)
    (Qb Qs : LogspaceProg) (initOps setupB setupS : List (SeqOp R))
    (regMapB : Fin Qb.numRegs → Fin R) (regMapS : Fin Qs.numRegs → Fin R)
    (pc_qb pc_saveB pc_loop pc_setS pc_qs pc_postS pc_done : ℕ)
    (h1 : pc_qb = initOps.length + setupB.length)
    (h2 : pc_saveB = pc_qb + Qb.numStates) (h3 : pc_loop = pc_saveB + 1)
    (h4 : pc_setS = pc_loop + 3) (h5 : pc_qs = pc_setS + setupS.length)
    (_h6 : pc_postS = pc_qs + Qs.numStates) (_h7 : pc_done = pc_postS + 2) :
    let code := lpNatRecCode k R hfit Qb Qs initOps setupB setupS regMapB regMapS
      pc_qb pc_saveB pc_loop pc_setS pc_qs pc_postS
    (∀ i (hi : i < (initOps ++ setupB).length) (hc : i < code.length),
      code[i]'hc = ((initOps ++ setupB)[i]'hi).toUInstr (0 + i + 1)) ∧
    (∀ s : Fin Qb.numStates, ∀ hc : pc_qb + s.1 < code.length,
      code[pc_qb + s.1]'hc = (embedQInstrs Qb regMapB pc_qb pc_saveB)[s.1]'(by simp [s.isLt])) ∧
    (∀ j (hj : j < setupS.length) (hc : pc_setS + j < code.length),
      code[pc_setS + j]'hc = (setupS[j]'hj).toUInstr (pc_setS + j + 1)) ∧
    (∀ s : Fin Qs.numStates, ∀ hc : pc_qs + s.1 < code.length,
      code[pc_qs + s.1]'hc = (embedQInstrs Qs regMapS pc_qs pc_postS)[s.1]'(by simp [s.isLt])) := by
  intro code
  have hcode : code = SeqOp.compile 0 (initOps ++ setupB) ++ embedQInstrs Qb regMapB pc_qb pc_saveB ++
      [.copy ⟨k + 2, by omega⟩ ⟨(k + 7) + k + 1, by omega⟩ pc_loop] ++
      [.copy ⟨k + 6, by omega⟩ ⟨k + 2, by omega⟩ (pc_loop + 1),
       .sub ⟨k + 6, by omega⟩ ⟨k + 3, by omega⟩ (pc_loop + 2),
       .zeroBranch ⟨k + 6, by omega⟩ (pc_postS + 2) pc_setS] ++
      SeqOp.compile pc_setS setupS ++ embedQInstrs Qs regMapS pc_qs pc_postS ++
      [.copy ⟨k + 4, by omega⟩ ⟨(k + 7) + k + 3, by omega⟩ (pc_postS + 1),
       .add ⟨k + 3, by omega⟩ ⟨k + 5, by omega⟩ pc_loop] ++
      [.copy ⟨k + 1, by omega⟩ ⟨k + 4, by omega⟩ (pc_postS + 3), .halt] := by
    dsimp only [code]; unfold lpNatRecCode; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi hc
    have hsplit : code = SeqOp.compile 0 (initOps ++ setupB) ++
        (embedQInstrs Qb regMapB pc_qb pc_saveB ++
         [.copy ⟨k + 2, by omega⟩ ⟨(k + 7) + k + 1, by omega⟩ pc_loop] ++
         [.copy ⟨k + 6, by omega⟩ ⟨k + 2, by omega⟩ (pc_loop + 1),
          .sub ⟨k + 6, by omega⟩ ⟨k + 3, by omega⟩ (pc_loop + 2),
          .zeroBranch ⟨k + 6, by omega⟩ (pc_postS + 2) pc_setS] ++
         SeqOp.compile pc_setS setupS ++ embedQInstrs Qs regMapS pc_qs pc_postS ++
         [.copy ⟨k + 4, by omega⟩ ⟨(k + 7) + k + 3, by omega⟩ (pc_postS + 1),
          .add ⟨k + 3, by omega⟩ ⟨k + 5, by omega⟩ pc_loop] ++
         [.copy ⟨k + 1, by omega⟩ ⟨k + 4, by omega⟩ (pc_postS + 3), .halt]) := by
      rw [hcode]; simp only [List.append_assoc]
    rw [list_getElem_pfx hsplit (by rw [SeqOp.compile_length]; exact hi) hc]
    exact SeqOp.compile_getElem 0 (initOps ++ setupB) hi
  · intro s hc
    have hsplit : code = SeqOp.compile 0 (initOps ++ setupB) ++ embedQInstrs Qb regMapB pc_qb pc_saveB ++
        ([.copy ⟨k + 2, by omega⟩ ⟨(k + 7) + k + 1, by omega⟩ pc_loop] ++
         [.copy ⟨k + 6, by omega⟩ ⟨k + 2, by omega⟩ (pc_loop + 1),
          .sub ⟨k + 6, by omega⟩ ⟨k + 3, by omega⟩ (pc_loop + 2),
          .zeroBranch ⟨k + 6, by omega⟩ (pc_postS + 2) pc_setS] ++
         SeqOp.compile pc_setS setupS ++ embedQInstrs Qs regMapS pc_qs pc_postS ++
         [.copy ⟨k + 4, by omega⟩ ⟨(k + 7) + k + 3, by omega⟩ (pc_postS + 1),
          .add ⟨k + 3, by omega⟩ ⟨k + 5, by omega⟩ pc_loop] ++
         [.copy ⟨k + 1, by omega⟩ ⟨k + 4, by omega⟩ (pc_postS + 3), .halt]) := by
      rw [hcode]; simp only [List.append_assoc]
    exact list_getElem_slice hsplit (base := pc_qb) (i := s.1)
      (by simp only [h1, List.length_append, SeqOp.compile_length])
      (by simp only [embedQInstrs_length]; exact s.isLt) hc
  · intro j hj hc
    have hsplit : code = (SeqOp.compile 0 (initOps ++ setupB) ++ embedQInstrs Qb regMapB pc_qb pc_saveB ++
        [.copy ⟨k + 2, by omega⟩ ⟨(k + 7) + k + 1, by omega⟩ pc_loop] ++
        [.copy ⟨k + 6, by omega⟩ ⟨k + 2, by omega⟩ (pc_loop + 1),
         .sub ⟨k + 6, by omega⟩ ⟨k + 3, by omega⟩ (pc_loop + 2),
         .zeroBranch ⟨k + 6, by omega⟩ (pc_postS + 2) pc_setS]) ++
        SeqOp.compile pc_setS setupS ++
        (embedQInstrs Qs regMapS pc_qs pc_postS ++
         [.copy ⟨k + 4, by omega⟩ ⟨(k + 7) + k + 3, by omega⟩ (pc_postS + 1),
          .add ⟨k + 3, by omega⟩ ⟨k + 5, by omega⟩ pc_loop] ++
         [.copy ⟨k + 1, by omega⟩ ⟨k + 4, by omega⟩ (pc_postS + 3), .halt]) := by
      rw [hcode]; simp only [List.append_assoc]
    rw [list_getElem_slice hsplit (base := pc_setS) (i := j)
      (by simp only [h4, h3, h2, h1, List.length_append, List.length_cons, List.length_nil,
            SeqOp.compile_length, embedQInstrs_length])
      (by rw [SeqOp.compile_length]; exact hj) hc]
    exact SeqOp.compile_getElem pc_setS setupS hj
  · intro s hc
    have hsplit : code = (SeqOp.compile 0 (initOps ++ setupB) ++ embedQInstrs Qb regMapB pc_qb pc_saveB ++
        [.copy ⟨k + 2, by omega⟩ ⟨(k + 7) + k + 1, by omega⟩ pc_loop] ++
        [.copy ⟨k + 6, by omega⟩ ⟨k + 2, by omega⟩ (pc_loop + 1),
         .sub ⟨k + 6, by omega⟩ ⟨k + 3, by omega⟩ (pc_loop + 2),
         .zeroBranch ⟨k + 6, by omega⟩ (pc_postS + 2) pc_setS] ++
        SeqOp.compile pc_setS setupS) ++ embedQInstrs Qs regMapS pc_qs pc_postS ++
        ([.copy ⟨k + 4, by omega⟩ ⟨(k + 7) + k + 3, by omega⟩ (pc_postS + 1),
          .add ⟨k + 3, by omega⟩ ⟨k + 5, by omega⟩ pc_loop] ++
         [.copy ⟨k + 1, by omega⟩ ⟨k + 4, by omega⟩ (pc_postS + 3), .halt]) := by
      rw [hcode]; simp only [List.append_assoc]
    exact list_getElem_slice hsplit (base := pc_qs) (i := s.1)
      (by simp only [h5, h4, h3, h2, h1, List.length_append, List.length_cons, List.length_nil,
            SeqOp.compile_length, embedQInstrs_length])
      (by simp only [embedQInstrs_length]; exact s.isLt) hc

private lemma lpNatRecCode_instrs (k R : ℕ) (hfit : k + 7 + k + 3 < R)
    (Qb Qs : LogspaceProg) (initOps setupB setupS : List (SeqOp R))
    (regMapB : Fin Qb.numRegs → Fin R) (regMapS : Fin Qs.numRegs → Fin R)
    (pc_qb pc_saveB pc_loop pc_setS pc_qs pc_postS pc_done : ℕ)
    (h1 : pc_qb = initOps.length + setupB.length)
    (h2 : pc_saveB = pc_qb + Qb.numStates) (h3 : pc_loop = pc_saveB + 1)
    (h4 : pc_setS = pc_loop + 3) (h5 : pc_qs = pc_setS + setupS.length)
    (h6 : pc_postS = pc_qs + Qs.numStates) (h7 : pc_done = pc_postS + 2)
    (hS : 0 < (lpNatRecCode k R hfit Qb Qs initOps setupB setupS regMapB regMapS
      pc_qb pc_saveB pc_loop pc_setS pc_qs pc_postS).length) :
    let code := lpNatRecCode k R hfit Qb Qs initOps setupB setupS regMapB regMapS
      pc_qb pc_saveB pc_loop pc_setS pc_qs pc_postS
    let P := compileUProg R (by omega) code hS
    have hcl : code.length = pc_done + 2 :=
      lpNatRecCode_length k R hfit Qb Qs initOps setupB setupS regMapB regMapS
        pc_qb pc_saveB pc_loop pc_setS pc_qs pc_postS pc_done h1 h2 h3 h4 h5 h6 h7
    have hP_regs : P.numRegs = R := rfl
    have hP_states : P.numStates = code.length := rfl
    P.instr ⟨pc_saveB, by rw [hP_states, hcl]; omega⟩ =
      .copy ⟨k + 2, by rw [hP_regs]; omega⟩ ⟨(k + 7) + k + 1, by rw [hP_regs]; omega⟩
        ⟨pc_loop, by rw [hP_states, hcl]; omega⟩ ∧
    P.instr ⟨pc_loop, by rw [hP_states, hcl]; omega⟩ =
      .copy ⟨k + 6, by rw [hP_regs]; omega⟩ ⟨k + 2, by rw [hP_regs]; omega⟩
        ⟨pc_loop + 1, by rw [hP_states, hcl]; omega⟩ ∧
    P.instr ⟨pc_loop + 1, by rw [hP_states, hcl]; omega⟩ =
      .sub ⟨k + 6, by rw [hP_regs]; omega⟩ ⟨k + 3, by rw [hP_regs]; omega⟩
        ⟨pc_loop + 2, by rw [hP_states, hcl]; omega⟩ ∧
    P.instr ⟨pc_loop + 2, by rw [hP_states, hcl]; omega⟩ =
      .zeroBranch ⟨k + 6, by rw [hP_regs]; omega⟩
        ⟨pc_done, by rw [hP_states, hcl]; omega⟩ ⟨pc_setS, by rw [hP_states, hcl]; omega⟩ ∧
    P.instr ⟨pc_postS, by rw [hP_states, hcl]; omega⟩ =
      .copy ⟨k + 4, by rw [hP_regs]; omega⟩ ⟨(k + 7) + k + 3, by rw [hP_regs]; omega⟩
        ⟨pc_postS + 1, by rw [hP_states, hcl]; omega⟩ ∧
    P.instr ⟨pc_postS + 1, by rw [hP_states, hcl]; omega⟩ =
      .add ⟨k + 3, by rw [hP_regs]; omega⟩ ⟨k + 5, by rw [hP_regs]; omega⟩
        ⟨pc_loop, by rw [hP_states, hcl]; omega⟩ ∧
    P.instr ⟨pc_done, by rw [hP_states, hcl]; omega⟩ =
      .copy ⟨k + 1, by rw [hP_regs]; omega⟩ ⟨k + 4, by rw [hP_regs]; omega⟩
        ⟨pc_done + 1, by rw [hP_states, hcl]; omega⟩ ∧
    P.instr ⟨pc_done + 1, by rw [hP_states, hcl]; omega⟩ = .halt := by
  intro code P hcl hP_regs hP_states
  have hcode : code = SeqOp.compile 0 (initOps ++ setupB) ++ embedQInstrs Qb regMapB pc_qb pc_saveB ++
      [.copy ⟨k + 2, by omega⟩ ⟨(k + 7) + k + 1, by omega⟩ pc_loop] ++
      [.copy ⟨k + 6, by omega⟩ ⟨k + 2, by omega⟩ (pc_loop + 1),
       .sub ⟨k + 6, by omega⟩ ⟨k + 3, by omega⟩ (pc_loop + 2),
       .zeroBranch ⟨k + 6, by omega⟩ (pc_postS + 2) pc_setS] ++
      SeqOp.compile pc_setS setupS ++ embedQInstrs Qs regMapS pc_qs pc_postS ++
      [.copy ⟨k + 4, by omega⟩ ⟨(k + 7) + k + 3, by omega⟩ (pc_postS + 1),
       .add ⟨k + 3, by omega⟩ ⟨k + 5, by omega⟩ pc_loop] ++
      [.copy ⟨k + 1, by omega⟩ ⟨k + 4, by omega⟩ (pc_postS + 3), .halt] := by
    dsimp only [code]; unfold lpNatRecCode; rfl
  have hsB : pc_saveB < code.length := by rw [hcl]; omega
  have hl0 : pc_loop < code.length := by rw [hcl]; omega
  have hl1 : pc_loop + 1 < code.length := by rw [hcl]; omega
  have hl2 : pc_loop + 2 < code.length := by rw [hcl]; omega
  have hsS : pc_setS < code.length := by rw [hcl]; omega
  have hp0 : pc_postS < code.length := by rw [hcl]; omega
  have hp1 : pc_postS + 1 < code.length := by rw [hcl]; omega
  have hd0 : pc_done < code.length := by rw [hcl]; omega
  have hd1 : pc_done + 1 < code.length := by rw [hcl]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsplit : code = (SeqOp.compile 0 (initOps ++ setupB) ++ embedQInstrs Qb regMapB pc_qb pc_saveB) ++
        [.copy ⟨k + 2, by omega⟩ ⟨(k + 7) + k + 1, by omega⟩ pc_loop] ++
        ([.copy ⟨k + 6, by omega⟩ ⟨k + 2, by omega⟩ (pc_loop + 1),
          .sub ⟨k + 6, by omega⟩ ⟨k + 3, by omega⟩ (pc_loop + 2),
          .zeroBranch ⟨k + 6, by omega⟩ (pc_postS + 2) pc_setS] ++
         SeqOp.compile pc_setS setupS ++ embedQInstrs Qs regMapS pc_qs pc_postS ++
         [.copy ⟨k + 4, by omega⟩ ⟨(k + 7) + k + 3, by omega⟩ (pc_postS + 1),
          .add ⟨k + 3, by omega⟩ ⟨k + 5, by omega⟩ pc_loop] ++
         [.copy ⟨k + 1, by omega⟩ ⟨k + 4, by omega⟩ (pc_postS + 3), .halt]) := by
      rw [hcode]; simp only [List.append_assoc]
    have hm := list_getElem_slice0 hsplit (base := pc_saveB)
      (by simp only [h2, h1, List.length_append, SeqOp.compile_length, embedQInstrs_length])
      (by simp only [List.length_cons, List.length_nil]; omega) hsB
    simp only [List.getElem_cons_zero] at hm
    change (code[pc_saveB]'hsB).toRegInstr code.length hS = _
    rw [hm]; exact toRegInstr_copy hS rfl rfl rfl
  · have hsplit : code = (SeqOp.compile 0 (initOps ++ setupB) ++ embedQInstrs Qb regMapB pc_qb pc_saveB ++
        [.copy ⟨k + 2, by omega⟩ ⟨(k + 7) + k + 1, by omega⟩ pc_loop]) ++
        [.copy ⟨k + 6, by omega⟩ ⟨k + 2, by omega⟩ (pc_loop + 1),
         .sub ⟨k + 6, by omega⟩ ⟨k + 3, by omega⟩ (pc_loop + 2),
         .zeroBranch ⟨k + 6, by omega⟩ (pc_postS + 2) pc_setS] ++
        (SeqOp.compile pc_setS setupS ++ embedQInstrs Qs regMapS pc_qs pc_postS ++
         [.copy ⟨k + 4, by omega⟩ ⟨(k + 7) + k + 3, by omega⟩ (pc_postS + 1),
          .add ⟨k + 3, by omega⟩ ⟨k + 5, by omega⟩ pc_loop] ++
         [.copy ⟨k + 1, by omega⟩ ⟨k + 4, by omega⟩ (pc_postS + 3), .halt]) := by
      rw [hcode]; simp only [List.append_assoc]
    have hm := list_getElem_slice0 hsplit (base := pc_loop)
      (by simp only [h3, h2, h1, List.length_append, List.length_cons, List.length_nil,
            SeqOp.compile_length, embedQInstrs_length])
      (by simp only [List.length_cons, List.length_nil]; omega) hl0
    simp only [List.getElem_cons_zero] at hm
    change (code[pc_loop]'hl0).toRegInstr code.length hS = _
    rw [hm]; exact toRegInstr_copy hS rfl rfl rfl
  · have hsplit : code = (SeqOp.compile 0 (initOps ++ setupB) ++ embedQInstrs Qb regMapB pc_qb pc_saveB ++
        [.copy ⟨k + 2, by omega⟩ ⟨(k + 7) + k + 1, by omega⟩ pc_loop]) ++
        [.copy ⟨k + 6, by omega⟩ ⟨k + 2, by omega⟩ (pc_loop + 1),
         .sub ⟨k + 6, by omega⟩ ⟨k + 3, by omega⟩ (pc_loop + 2),
         .zeroBranch ⟨k + 6, by omega⟩ (pc_postS + 2) pc_setS] ++
        (SeqOp.compile pc_setS setupS ++ embedQInstrs Qs regMapS pc_qs pc_postS ++
         [.copy ⟨k + 4, by omega⟩ ⟨(k + 7) + k + 3, by omega⟩ (pc_postS + 1),
          .add ⟨k + 3, by omega⟩ ⟨k + 5, by omega⟩ pc_loop] ++
         [.copy ⟨k + 1, by omega⟩ ⟨k + 4, by omega⟩ (pc_postS + 3), .halt]) := by
      rw [hcode]; simp only [List.append_assoc]
    have hm := list_getElem_slice hsplit (base := pc_loop) (i := 1)
      (by simp only [h3, h2, h1, List.length_append, List.length_cons, List.length_nil,
            SeqOp.compile_length, embedQInstrs_length])
      (by simp only [List.length_cons, List.length_nil]; omega) hl1
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hm
    change (code[pc_loop + 1]'hl1).toRegInstr code.length hS = _
    rw [hm]; exact toRegInstr_sub hS rfl rfl rfl
  · have hsplit : code = (SeqOp.compile 0 (initOps ++ setupB) ++ embedQInstrs Qb regMapB pc_qb pc_saveB ++
        [.copy ⟨k + 2, by omega⟩ ⟨(k + 7) + k + 1, by omega⟩ pc_loop]) ++
        [.copy ⟨k + 6, by omega⟩ ⟨k + 2, by omega⟩ (pc_loop + 1),
         .sub ⟨k + 6, by omega⟩ ⟨k + 3, by omega⟩ (pc_loop + 2),
         .zeroBranch ⟨k + 6, by omega⟩ (pc_postS + 2) pc_setS] ++
        (SeqOp.compile pc_setS setupS ++ embedQInstrs Qs regMapS pc_qs pc_postS ++
         [.copy ⟨k + 4, by omega⟩ ⟨(k + 7) + k + 3, by omega⟩ (pc_postS + 1),
          .add ⟨k + 3, by omega⟩ ⟨k + 5, by omega⟩ pc_loop] ++
         [.copy ⟨k + 1, by omega⟩ ⟨k + 4, by omega⟩ (pc_postS + 3), .halt]) := by
      rw [hcode]; simp only [List.append_assoc]
    have hm := list_getElem_slice hsplit (base := pc_loop) (i := 2)
      (by simp only [h3, h2, h1, List.length_append, List.length_cons, List.length_nil,
            SeqOp.compile_length, embedQInstrs_length])
      (by simp only [List.length_cons, List.length_nil]; omega) hl2
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hm
    change (code[pc_loop + 2]'hl2).toRegInstr code.length hS = _
    rw [hm]; exact toRegInstr_zeroBranch hS rfl (by dsimp; omega) rfl
  · have hsplit : code = (SeqOp.compile 0 (initOps ++ setupB) ++ embedQInstrs Qb regMapB pc_qb pc_saveB ++
        [.copy ⟨k + 2, by omega⟩ ⟨(k + 7) + k + 1, by omega⟩ pc_loop] ++
        [.copy ⟨k + 6, by omega⟩ ⟨k + 2, by omega⟩ (pc_loop + 1),
         .sub ⟨k + 6, by omega⟩ ⟨k + 3, by omega⟩ (pc_loop + 2),
         .zeroBranch ⟨k + 6, by omega⟩ (pc_postS + 2) pc_setS] ++
        SeqOp.compile pc_setS setupS ++ embedQInstrs Qs regMapS pc_qs pc_postS) ++
        [.copy ⟨k + 4, by omega⟩ ⟨(k + 7) + k + 3, by omega⟩ (pc_postS + 1),
         .add ⟨k + 3, by omega⟩ ⟨k + 5, by omega⟩ pc_loop] ++
        [.copy ⟨k + 1, by omega⟩ ⟨k + 4, by omega⟩ (pc_postS + 3), .halt] := by
      rw [hcode]
    have hm := list_getElem_slice0 hsplit (base := pc_postS)
      (by simp only [h6, h5, h4, h3, h2, h1, List.length_append, List.length_cons, List.length_nil,
            SeqOp.compile_length, embedQInstrs_length])
      (by simp only [List.length_cons, List.length_nil]; omega) hp0
    simp only [List.getElem_cons_zero] at hm
    change (code[pc_postS]'hp0).toRegInstr code.length hS = _
    rw [hm]; exact toRegInstr_copy hS rfl rfl rfl
  · have hsplit : code = (SeqOp.compile 0 (initOps ++ setupB) ++ embedQInstrs Qb regMapB pc_qb pc_saveB ++
        [.copy ⟨k + 2, by omega⟩ ⟨(k + 7) + k + 1, by omega⟩ pc_loop] ++
        [.copy ⟨k + 6, by omega⟩ ⟨k + 2, by omega⟩ (pc_loop + 1),
         .sub ⟨k + 6, by omega⟩ ⟨k + 3, by omega⟩ (pc_loop + 2),
         .zeroBranch ⟨k + 6, by omega⟩ (pc_postS + 2) pc_setS] ++
        SeqOp.compile pc_setS setupS ++ embedQInstrs Qs regMapS pc_qs pc_postS) ++
        [.copy ⟨k + 4, by omega⟩ ⟨(k + 7) + k + 3, by omega⟩ (pc_postS + 1),
         .add ⟨k + 3, by omega⟩ ⟨k + 5, by omega⟩ pc_loop] ++
        [.copy ⟨k + 1, by omega⟩ ⟨k + 4, by omega⟩ (pc_postS + 3), .halt] := by
      rw [hcode]
    have hm := list_getElem_slice hsplit (base := pc_postS) (i := 1)
      (by simp only [h6, h5, h4, h3, h2, h1, List.length_append, List.length_cons, List.length_nil,
            SeqOp.compile_length, embedQInstrs_length])
      (by simp only [List.length_cons, List.length_nil]; omega) hp1
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hm
    change (code[pc_postS + 1]'hp1).toRegInstr code.length hS = _
    rw [hm]; exact toRegInstr_add hS rfl rfl rfl
  · have hsplit : code = (SeqOp.compile 0 (initOps ++ setupB) ++ embedQInstrs Qb regMapB pc_qb pc_saveB ++
        [.copy ⟨k + 2, by omega⟩ ⟨(k + 7) + k + 1, by omega⟩ pc_loop] ++
        [.copy ⟨k + 6, by omega⟩ ⟨k + 2, by omega⟩ (pc_loop + 1),
         .sub ⟨k + 6, by omega⟩ ⟨k + 3, by omega⟩ (pc_loop + 2),
         .zeroBranch ⟨k + 6, by omega⟩ (pc_postS + 2) pc_setS] ++
        SeqOp.compile pc_setS setupS ++ embedQInstrs Qs regMapS pc_qs pc_postS ++
        [.copy ⟨k + 4, by omega⟩ ⟨(k + 7) + k + 3, by omega⟩ (pc_postS + 1),
         .add ⟨k + 3, by omega⟩ ⟨k + 5, by omega⟩ pc_loop]) ++
        [.copy ⟨k + 1, by omega⟩ ⟨k + 4, by omega⟩ (pc_postS + 3), .halt] := by
      rw [hcode]
    have hm := list_getElem_sfx0 hsplit (base := pc_done)
      (by simp only [h7, h6, h5, h4, h3, h2, h1, List.length_append, List.length_cons, List.length_nil,
            SeqOp.compile_length, embedQInstrs_length])
      (by simp only [List.length_cons, List.length_nil]; omega) hd0
    simp only [List.getElem_cons_zero] at hm
    change (code[pc_done]'hd0).toRegInstr code.length hS = _
    rw [hm]; exact toRegInstr_copy hS rfl rfl (by dsimp; omega)
  · have hsplit : code = (SeqOp.compile 0 (initOps ++ setupB) ++ embedQInstrs Qb regMapB pc_qb pc_saveB ++
        [.copy ⟨k + 2, by omega⟩ ⟨(k + 7) + k + 1, by omega⟩ pc_loop] ++
        [.copy ⟨k + 6, by omega⟩ ⟨k + 2, by omega⟩ (pc_loop + 1),
         .sub ⟨k + 6, by omega⟩ ⟨k + 3, by omega⟩ (pc_loop + 2),
         .zeroBranch ⟨k + 6, by omega⟩ (pc_postS + 2) pc_setS] ++
        SeqOp.compile pc_setS setupS ++ embedQInstrs Qs regMapS pc_qs pc_postS ++
        [.copy ⟨k + 4, by omega⟩ ⟨(k + 7) + k + 3, by omega⟩ (pc_postS + 1),
         .add ⟨k + 3, by omega⟩ ⟨k + 5, by omega⟩ pc_loop]) ++
        [.copy ⟨k + 1, by omega⟩ ⟨k + 4, by omega⟩ (pc_postS + 3), .halt] := by
      rw [hcode]
    have hm := list_getElem_sfx hsplit (base := pc_done) (i := 1)
      (by simp only [h7, h6, h5, h4, h3, h2, h1, List.length_append, List.length_cons, List.length_nil,
            SeqOp.compile_length, embedQInstrs_length])
      (by simp only [List.length_cons, List.length_nil]; omega) hd1
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hm
    change (code[pc_done + 1]'hd1).toRegInstr code.length hS = .halt
    rw [hm]; rfl

private lemma lp_natRec_loop {k R : ℕ} (hfit : k + 7 + k + 3 < R)
    (Qs : LogspaceProg) (hRs : k + 2 + 1 < Qs.numRegs) (hR_qs : k + 7 + Qs.numRegs ≤ R)
    (code : List (UInstr R)) (hS : 0 < code.length)
    (srcS : Fin Qs.numRegs → Option (Fin R))
    (hsrcS : srcS = fun rq =>
      if rq.1 = 0 then some ⟨0, by omega⟩
      else if h : rq.1 - 1 < k then some ⟨1 + (rq.1 - 1), by omega⟩
      else if rq.1 - 1 = k then some ⟨k + 3, by omega⟩
      else if rq.1 - 1 = k + 1 then some ⟨k + 4, by omega⟩
      else none)
    (setupS : List (SeqOp R))
    (hsetupS_def : setupS = mkSetupAux R (k + 7) Qs.numRegs hR_qs srcS Qs.numRegs le_rfl)
    (pc_loop pc_setS pc_qs pc_postS pc_done : ℕ)
    (hpc_qs : pc_qs = pc_setS + setupS.length)
    (hpc_postS : pc_postS = pc_qs + Qs.numStates)
    (hpc_done : pc_done = pc_postS + 2)
    (hpc_loop2 : pc_loop + 2 < code.length)
    (hpc_setS_lt : pc_setS < code.length)
    (hsetS_len_lt : pc_setS + setupS.length < code.length)
    (hpc_postS1 : pc_postS + 1 < code.length)
    (hpc_done1 : pc_done + 1 < code.length)
    (hsliceSetS : ∀ (j : ℕ) (hj : j < setupS.length) (hc : pc_setS + j < code.length),
      code[pc_setS + j]'hc = SeqOp.toUInstr (pc_setS + j + 1) setupS[j])
    (hsliceSubS : ∀ (s : Fin Qs.numStates) (hc : pc_qs + s.1 < code.length),
      code[pc_qs + s.1]'hc = (embedQInstrs Qs (fun rq => ⟨(k + 7) + rq.1, by omega⟩) pc_qs pc_postS)[s.1])
    (hinstrL0 : (compileUProg R (by omega) code hS).instr ⟨pc_loop, by dsimp [compileUProg]; omega⟩ =
      .copy ⟨k + 6, by dsimp [compileUProg]; omega⟩ ⟨k + 2, by dsimp [compileUProg]; omega⟩
        ⟨pc_loop + 1, by dsimp [compileUProg]; omega⟩)
    (hinstrL1 : (compileUProg R (by omega) code hS).instr ⟨pc_loop + 1, by dsimp [compileUProg]; omega⟩ =
      .sub ⟨k + 6, by dsimp [compileUProg]; omega⟩ ⟨k + 3, by dsimp [compileUProg]; omega⟩
        ⟨pc_loop + 2, by dsimp [compileUProg]; omega⟩)
    (hinstrL2 : (compileUProg R (by omega) code hS).instr ⟨pc_loop + 2, by dsimp [compileUProg]; omega⟩ =
      .zeroBranch ⟨k + 6, by dsimp [compileUProg]; omega⟩
        ⟨pc_done, by dsimp [compileUProg]; omega⟩ ⟨pc_setS, by dsimp [compileUProg]; omega⟩)
    (hinstrP0 : (compileUProg R (by omega) code hS).instr ⟨pc_postS, by dsimp [compileUProg]; omega⟩ =
      .copy ⟨k + 4, by dsimp [compileUProg]; omega⟩ ⟨k + 7 + k + 3, by dsimp [compileUProg]; omega⟩
        ⟨pc_postS + 1, by dsimp [compileUProg]; omega⟩)
    (hinstrP1 : (compileUProg R (by omega) code hS).instr ⟨pc_postS + 1, by dsimp [compileUProg]; omega⟩ =
      .add ⟨k + 3, by dsimp [compileUProg]; omega⟩ ⟨k + 5, by dsimp [compileUProg]; omega⟩
        ⟨pc_loop, by dsimp [compileUProg]; omega⟩)
    (hinstrDone : (compileUProg R (by omega) code hS).instr ⟨pc_done, by dsimp [compileUProg]; omega⟩ =
      .copy ⟨k + 1, by dsimp [compileUProg]; omega⟩ ⟨k + 4, by dsimp [compileUProg]; omega⟩
        ⟨pc_done + 1, by dsimp [compileUProg]; omega⟩)
    (hinstrHalt : (compileUProg R (by omega) code hS).instr ⟨pc_done + 1, by dsimp [compileUProg]; omega⟩ = .halt)
    (n K Kout_b K_acc Kout_s : ℕ) (args : Fin k → ℕ) (step : ℕ → (Fin (k + 2) → ℕ) → ℕ) (bndVal : ℕ)
    (hargs : ∀ i : Fin k, args i < (n + 2) ^ K)
    (hbnd_lt_Kb : bndVal < (n + 2) ^ Kout_b)
    (hacc : ∀ i ≤ bndVal,
      Nat.rec 0 (fun m acc => step n (Fin.snoc (Fin.snoc args m) acc)) i < (n + 2) ^ K_acc)
    (hQs : ∀ (sArgs : Fin (k + 2) → ℕ),
      (∀ i : Fin (k + 2), sArgs i < (n + 2) ^ max K (max Kout_b K_acc)) →
      ∃ T, have st := Qs.runWithArgs n sArgs T;
        Qs.instr st.pc = .halt ∧
        st.regs ⟨k + 2 + 1, hRs⟩ = step n sArgs ∧
        ∀ t ≤ T, ∀ r : Fin Qs.numRegs, (Qs.runWithArgs n sArgs t).regs r < (n + 2) ^ Kout_s) :
    let P := compileUProg R (by omega) code hS
    let Kout := max 1 (max K (max Kout_b (max K_acc Kout_s)))
    let M := (n + 2) ^ Kout
    let accRec : ℕ → ℕ := Nat.rec 0 (fun i acc => step n (Fin.snoc (Fin.snoc args i) acc))
    let rBnd : Fin R := ⟨k + 2, by omega⟩
    let rI : Fin R := ⟨k + 3, by omega⟩
    let rAcc : Fin R := ⟨k + 4, by omega⟩
    let rOne : Fin R := ⟨k + 5, by omega⟩
    let rCmp : Fin R := ⟨k + 6, by omega⟩
    ∀ (d i : ℕ) (regs : Fin R → ℕ),
      bndVal - i = d → i ≤ bndVal →
      regs ⟨0, by omega⟩ = n →
      (∀ j : Fin k, regs ⟨1 + j.1, by omega⟩ = args j) →
      regs rBnd = bndVal → regs rI = i → regs rAcc = accRec i →
      regs rOne = 1 → regs rCmp < M →
      (∀ r : Fin R, regs r < M) →
      ∃ ΔL : ℕ,
        let cfgEnd := Nat.iterate P.stepConfig ΔL ⟨⟨pc_loop, by dsimp [P, compileUProg]; omega⟩, regs, []⟩
        P.instr cfgEnd.pc = .halt ∧
        cfgEnd.regs ⟨k + 1, by dsimp [P, compileUProg]; omega⟩ = accRec bndVal ∧
        ∀ s ≤ ΔL, ∀ r : Fin R,
          (Nat.iterate P.stepConfig s ⟨⟨pc_loop, by dsimp [P, compileUProg]; omega⟩, regs, []⟩).regs r < M := by
  intro P Kout M accRec rBnd rI rAcc rOne rCmp d
  have hP_regs : P.numRegs = R := rfl
  have hP_states : P.numStates = code.length := rfl
  have hk1_P : k + 1 < P.numRegs := by rw [hP_regs]; omega
  have hpc_loop_P : pc_loop < P.numStates := by rw [hP_states]; omega
  have hpc_loop1_P : pc_loop + 1 < P.numStates := by rw [hP_states]; omega
  have hpc_loop2_P : pc_loop + 2 < P.numStates := by rw [hP_states]; omega
  have hpc_setS_P : pc_setS < P.numStates := by rw [hP_states]; omega
  have hpc_postS_P : pc_postS < P.numStates := by rw [hP_states]; omega
  have hpc_postS1_P : pc_postS + 1 < P.numStates := by rw [hP_states]; omega
  have hpc_done_P : pc_done < P.numStates := by rw [hP_states]; omega
  have hpc_done1_P : pc_done + 1 < P.numStates := by rw [hP_states]; omega
  have h1_le : 1 ≤ Kout := le_max_left _ _
  have hKs_le : Kout_s ≤ Kout := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hKb_le : Kout_b ≤ Kout := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have h1_M : 1 < M := lp_one_lt_pow n Kout h1_le
  have h0_M : 0 < M := lt_trans (Nat.zero_lt_succ 0) h1_M
  have hbnd_lt : bndVal < M := lt_of_lt_of_le hbnd_lt_Kb (lp_pow_mono_exp n hKb_le)
  let scratchBase := k + 7
  let K_step_in := max K (max Kout_b K_acc)
  have hdisjS : ∀ rq src, srcS rq = some src → src.1 < scratchBase ∨ scratchBase + Qs.numRegs ≤ src.1 := by
    intro rq src hs; rw [hsrcS] at hs; dsimp at hs
    split_ifs at hs <;> (injection hs with h'; subst h'; exact Or.inl (by dsimp [scratchBase]; omega))
  let regMapS : Fin Qs.numRegs → Fin R := fun rq => ⟨scratchBase + rq.1, by omega⟩
  have hinjS : Function.Injective regMapS := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp [regMapS] at this; omega)
  induction d with
  | zero =>
    intro i regs hdi hi_le hr0 hra hrbnd hri hracc hrone hrcmp hbnd_all
    have hi_eq : i = bndVal := by omega
    subst hi_eq
    let regsP : Fin P.numRegs → ℕ := fun r => regs ⟨r.1, by rw [← hP_regs]; exact r.2⟩
    have hcfg0_eq : (⟨⟨pc_loop, hpc_loop_P⟩, regs, []⟩ : ProgConfig P.numRegs P.numStates) =
        ⟨⟨pc_loop, hpc_loop_P⟩, regsP, []⟩ :=
      progConfig_eq rfl (funext fun _ => congrArg regs (Fin.ext rfl)) rfl
    let cfgL0 : ProgConfig P.numRegs P.numStates := ⟨⟨pc_loop, hpc_loop_P⟩, regsP, []⟩
    have h1 : P.stepConfig cfgL0 =
        { pc := ⟨pc_loop + 1, hpc_loop1_P⟩,
          regs := fun r => if r = ⟨k + 6, by rw [hP_regs]; omega⟩ then regsP ⟨k + 2, by rw [hP_regs]; omega⟩ else regsP r,
          out := [] } := by
      dsimp [LogspaceProg.stepConfig, cfgL0]; rw [hinstrL0]
    let cfgL1 := P.stepConfig cfgL0
    have h2 : P.stepConfig cfgL1 =
        { pc := ⟨pc_loop + 2, hpc_loop2_P⟩,
          regs := fun r => if r = ⟨k + 6, by rw [hP_regs]; omega⟩ then cfgL1.regs ⟨k + 6, by rw [hP_regs]; omega⟩ - cfgL1.regs ⟨k + 3, by rw [hP_regs]; omega⟩ else cfgL1.regs r,
          out := [] } := by
      dsimp [cfgL1]; rw [h1]; dsimp [LogspaceProg.stepConfig]; rw [hinstrL1]
    let cfgL2 := P.stepConfig cfgL1
    have hcmp0 : cfgL2.regs ⟨k + 6, by rw [hP_regs]; omega⟩ = 0 := by
      have hne36 : (⟨k + 3, by rw [hP_regs]; omega⟩ : Fin P.numRegs) ≠ ⟨k + 6, by rw [hP_regs]; omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      dsimp [cfgL2]; rw [h2]; dsimp [cfgL1]; rw [h1]; dsimp only [regsP]
      rw [if_pos rfl, if_pos rfl, if_neg hne36]
      have heqi : regs ⟨k + 3, by omega⟩ = regs rI := congrArg regs (Fin.ext rfl)
      have heqb : regs ⟨k + 2, by omega⟩ = regs rBnd := congrArg regs (Fin.ext rfl)
      rw [heqi, heqb, hrbnd, hri, Nat.sub_self]
    have h3 : P.stepConfig cfgL2 = { cfgL2 with pc := ⟨pc_done, hpc_done_P⟩ } := by
      dsimp [LogspaceProg.stepConfig]
      have hpc2 : cfgL2.pc = ⟨pc_loop + 2, hpc_loop2_P⟩ := by dsimp [cfgL2]; rw [h2]
      rw [hpc2, hinstrL2]; dsimp only; rw [if_pos hcmp0]
    let cfgL3 := P.stepConfig cfgL2
    have h4 : P.stepConfig cfgL3 =
        { pc := ⟨pc_done + 1, hpc_done1_P⟩,
          regs := fun r => if r = ⟨k + 1, hk1_P⟩ then cfgL3.regs ⟨k + 4, by rw [hP_regs]; omega⟩ else cfgL3.regs r,
          out := [] } := by
      dsimp only [cfgL3]; rw [h3]; dsimp only [cfgL2]; rw [h2]; dsimp [LogspaceProg.stepConfig]; rw [hinstrDone]
    have hL1_bnd : ∀ r, cfgL1.regs r < M := fun r => by
      dsimp [cfgL1]; rw [h1]; dsimp only [regsP]; split_ifs <;> exact hbnd_all _
    have hL2_bnd : ∀ r, cfgL2.regs r < M := fun r => by
      dsimp [cfgL2]; rw [h2]; dsimp only; split_ifs
      · exact lt_of_le_of_lt (Nat.sub_le _ _) (hL1_bnd _)
      · exact hL1_bnd _
    have hL3_bnd : ∀ r, cfgL3.regs r < M := fun r => by dsimp [cfgL3]; rw [h3]; exact hL2_bnd r
    have h_it1 : Nat.iterate P.stepConfig 1 cfgL0 = cfgL1 := by rw [Function.iterate_one]
    have h_it2 : Nat.iterate P.stepConfig 2 cfgL0 = cfgL2 := by rw [Function.iterate_succ_apply', h_it1]
    have h_it3 : Nat.iterate P.stepConfig 3 cfgL0 = cfgL3 := by rw [Function.iterate_succ_apply', h_it2]
    have h_it4 : Nat.iterate P.stepConfig 4 cfgL0 = P.stepConfig cfgL3 := by rw [Function.iterate_succ_apply', h_it3]
    refine ⟨4, ?_, ?_, ?_⟩
    · rw [hcfg0_eq, h_it4, h4]; exact hinstrHalt
    · rw [hcfg0_eq, h_it4, h4]; dsimp only; rw [if_pos rfl]
      have hcmp_acc : cfgL3.regs ⟨k + 4, by rw [hP_regs]; omega⟩ = regs rAcc := by
        have hne46 : (⟨k + 4, by rw [hP_regs]; omega⟩ : Fin P.numRegs) ≠ ⟨k + 6, by rw [hP_regs]; omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        dsimp [cfgL3]; rw [h3]; dsimp [cfgL2]; rw [h2]; dsimp [cfgL1]; rw [h1]; dsimp only [regsP]
        rw [if_neg hne46, if_neg hne46]
      rw [hcmp_acc, hracc]
    · intro s hs r
      rw [hcfg0_eq]
      rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) with rfl | rfl | rfl | rfl | rfl
      · exact hbnd_all r
      · rw [h_it1]; exact hL1_bnd _
      · rw [h_it2]; exact hL2_bnd _
      · rw [h_it3]; exact hL3_bnd _
      · rw [h_it4, h4]; dsimp only; split_ifs <;> exact hL3_bnd _
  | succ d' ih =>
    intro i regs hdi hi_le hr0 hra hrbnd hri hracc hrone hrcmp hbnd_all
    have hi_lt : i < bndVal := by omega
    let regsP : Fin P.numRegs → ℕ := fun r => regs ⟨r.1, by rw [← hP_regs]; exact r.2⟩
    have hcfg0_eq : (⟨⟨pc_loop, hpc_loop_P⟩, regs, []⟩ : ProgConfig P.numRegs P.numStates) =
        ⟨⟨pc_loop, hpc_loop_P⟩, regsP, []⟩ :=
      progConfig_eq rfl (funext fun _ => congrArg regs (Fin.ext rfl)) rfl
    let cfgL0 : ProgConfig P.numRegs P.numStates := ⟨⟨pc_loop, hpc_loop_P⟩, regsP, []⟩
    have h1 : P.stepConfig cfgL0 =
        { pc := ⟨pc_loop + 1, hpc_loop1_P⟩,
          regs := fun r => if r = ⟨k + 6, by rw [hP_regs]; omega⟩ then regsP ⟨k + 2, by rw [hP_regs]; omega⟩ else regsP r,
          out := [] } := by
      dsimp [LogspaceProg.stepConfig, cfgL0]; rw [hinstrL0]
    let cfgL1 := P.stepConfig cfgL0
    have h2 : P.stepConfig cfgL1 =
        { pc := ⟨pc_loop + 2, hpc_loop2_P⟩,
          regs := fun r => if r = ⟨k + 6, by rw [hP_regs]; omega⟩ then cfgL1.regs ⟨k + 6, by rw [hP_regs]; omega⟩ - cfgL1.regs ⟨k + 3, by rw [hP_regs]; omega⟩ else cfgL1.regs r,
          out := [] } := by
      dsimp [cfgL1]; rw [h1]; dsimp [LogspaceProg.stepConfig]; rw [hinstrL1]
    let cfgL2 := P.stepConfig cfgL1
    have hcmp_ne0 : cfgL2.regs ⟨k + 6, by rw [hP_regs]; omega⟩ ≠ 0 := by
      have hne36 : (⟨k + 3, by rw [hP_regs]; omega⟩ : Fin P.numRegs) ≠ ⟨k + 6, by rw [hP_regs]; omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      dsimp [cfgL2]; rw [h2]; dsimp [cfgL1]; rw [h1]; dsimp only [regsP]
      rw [if_pos rfl, if_pos rfl, if_neg hne36]
      have heqi : regs ⟨k + 3, by omega⟩ = regs rI := congrArg regs (Fin.ext rfl)
      have heqb : regs ⟨k + 2, by omega⟩ = regs rBnd := congrArg regs (Fin.ext rfl)
      rw [heqi, heqb, hrbnd, hri]
      omega
    have h3 : P.stepConfig cfgL2 = { cfgL2 with pc := ⟨pc_setS, hpc_setS_P⟩ } := by
      dsimp [LogspaceProg.stepConfig]
      have hpc2 : cfgL2.pc = ⟨pc_loop + 2, hpc_loop2_P⟩ := by dsimp [cfgL2]; rw [h2]
      rw [hpc2, hinstrL2]; dsimp only; rw [if_neg hcmp_ne0]
    let cfgL3 := P.stepConfig cfgL2
    have hL1_bnd : ∀ r, cfgL1.regs r < M := fun r => by
      dsimp [cfgL1]; rw [h1]; dsimp only [regsP]; split_ifs <;> exact hbnd_all _
    have hL2_bnd : ∀ r, cfgL2.regs r < M := fun r => by
      dsimp [cfgL2]; rw [h2]; dsimp only; split_ifs
      · exact lt_of_le_of_lt (Nat.sub_le _ _) (hL1_bnd _)
      · exact hL1_bnd _
    have hL3_bnd : ∀ r, cfgL3.regs r < M := fun r => by dsimp [cfgL3]; rw [h3]; exact hL2_bnd r
    let rL3 : Fin R → ℕ := fun r => cfgL3.regs ⟨r.1, by rw [hP_regs]; exact r.2⟩
    have hrL3_bnd : ∀ r : Fin R, rL3 r < M := fun r => hL3_bnd _
    have hrL3_pres : ∀ r : Fin R, r ≠ rCmp → rL3 r = regs r := fun r hr => by
      let rP : Fin P.numRegs := ⟨r.1, by rw [hP_regs]; exact r.2⟩
      have hneP : rP ≠ ⟨k + 6, by rw [hP_regs]; omega⟩ := Fin.ne_of_val_ne (by simpa [rP, rCmp] using Fin.val_ne_of_ne hr)
      change cfgL3.regs rP = regs r
      dsimp [cfgL3]; rw [h3]; dsimp [cfgL2]; rw [h2]; dsimp [cfgL1]; rw [h1]; dsimp only [regsP]
      rw [if_neg hneP, if_neg hneP]
    have hL3_out : cfgL3.out = [] := by
      dsimp only [cfgL3]; rw [h3]; dsimp only [cfgL2]; rw [h2]
    let cfgL3_c : ProgConfig (compileUProg R (by omega) code hS).numRegs
        (compileUProg R (by omega) code hS).numStates :=
      { pc := ⟨pc_setS, hpc_setS_P⟩, regs := rL3, out := [] }
    have hL3_eq : cfgL3 = cfgL3_c :=
      progConfig_eq (by dsimp only [cfgL3, cfgL3_c]; rw [h3])
        (funext fun rp => congrArg cfgL3.regs (Fin.ext rfl))
        hL3_out
    have hsetupS := compileUProg_seqOps (R := R) (by omega) code hS pc_setS setupS
      hsetS_len_lt
      (fun j hj => ⟨lt_trans (Nat.add_lt_add_left hj pc_setS) hsetS_len_lt,
        hsliceSetS j hj (lt_trans (Nat.add_lt_add_left hj pc_setS) hsetS_len_lt)⟩)
      rL3 []
    obtain ⟨hsetupS_end, hsetupS_steps⟩ := hsetupS
    have happlyS :=
      hsetupS_def ▸ applyList_mkSetupAux R scratchBase Qs.numRegs hR_qs srcS hdisjS Qs.numRegs le_rfl rL3
    let cfgL4 := Nat.iterate P.stepConfig setupS.length cfgL3
    have hcfgL4_eq : cfgL4 =
        { pc := ⟨pc_qs, by rw [hP_states]; omega⟩,
          regs := @SeqOp.applyList R setupS rL3,
          out := [] } := by
      rw [show cfgL4 = Nat.iterate P.stepConfig setupS.length cfgL3 from rfl, hL3_eq]
      dsimp only [P, cfgL3_c]
      rw [hsetupS_end]
      exact progConfig_eq (Fin.ext (by simp only [hpc_qs]))
        (funext fun r => congrArg (@SeqOp.applyList R setupS rL3) (Fin.ext rfl)) rfl
    let sArgs : Fin (k + 2) → ℕ := Fin.snoc (Fin.snoc args i) (accRec i)
    have hsArgs_bnd : ∀ j : Fin (k + 2), sArgs j < (n + 2) ^ K_step_in := by
      intro j
      by_cases hj : j.1 < k
      · have hj_eq : j = Fin.castSucc (Fin.castSucc ⟨j.1, hj⟩) := Fin.ext rfl
        dsimp [sArgs]; rw [hj_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact lt_of_lt_of_le (hargs _) (lp_pow_mono_exp n (le_max_left _ _))
      · by_cases hj2 : j.1 = k
        · have hj_eq : j = Fin.castSucc (Fin.last k) := Fin.ext hj2
          dsimp [sArgs]; rw [hj_eq, Fin.snoc_castSucc, Fin.snoc_last]
          exact lt_of_lt_of_le (lt_trans hi_lt hbnd_lt_Kb) (lp_pow_mono_exp n (le_trans (le_max_left _ _) (le_max_right _ _)))
        · have hj_eq : j = Fin.last (k + 1) := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
          dsimp [sArgs]; rw [hj_eq, Fin.snoc_last]
          exact lt_of_lt_of_le (hacc i hi_le) (lp_pow_mono_exp n (le_trans (le_max_right _ _) (le_max_right _ _)))
    obtain ⟨Ts, hqs_halt, hqs_out, hqs_bnd⟩ := hQs sArgs hsArgs_bnd
    have hqs_end_lt : pc_qs + Qs.numStates ≤ code.length := by omega
    have hsubS_instr := compileUProg_embedQInstrs (R := R) (by omega) code hS Qs regMapS pc_qs pc_postS
      hqs_end_lt hpc_postS_P
      (fun s => let hs_lt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left s.isLt pc_qs) hqs_end_lt; ⟨hs_lt, hsliceSubS s hs_lt⟩)
    have hregsL4_Q : ∀ rq : Fin Qs.numRegs, cfgL4.regs (regMapS rq) = (Qs.runWithArgs n sArgs 0).regs rq := by
      intro rq; rw [hcfgL4_eq]; dsimp [regMapS]; rw [happlyS.2.1 rq.1 rq.isLt]
      rw [hsrcS]; dsimp
      by_cases h0 : rq.1 = 0
      · rw [if_pos h0]; dsimp
        change rL3 ⟨0, by omega⟩ = _
        rw [hrL3_pres ⟨0, by omega⟩ (Fin.ne_of_val_ne (by dsimp [rCmp]; omega)), hr0]
        dsimp [LogspaceProg.runWithArgs]; simp [h0]
      · rw [if_neg h0]
        by_cases h1 : rq.1 - 1 < k
        · rw [dif_pos h1]; dsimp
          rw [hrL3_pres ⟨1 + (rq.1 - 1), by omega⟩ (Fin.ne_of_val_ne (by dsimp [rCmp]; omega)), hra ⟨rq.1 - 1, h1⟩]
          dsimp [LogspaceProg.runWithArgs]
          have hlt : rq.1 - 1 < k + 2 := by omega
          simp only [h0, ↓reduceIte, hlt, ↓reduceDIte]
          have hs : ∀ h', sArgs ⟨rq.1 - 1, h'⟩ = args ⟨rq.1 - 1, h1⟩ := fun _ => by
            dsimp [sArgs]
            rw [show (⟨rq.1 - 1, _⟩ : Fin (k + 2)) = Fin.castSucc (Fin.castSucc ⟨rq.1 - 1, h1⟩) from Fin.ext rfl,
              Fin.snoc_castSucc, Fin.snoc_castSucc]
          rw [hs]
        · by_cases h2 : rq.1 - 1 = k
          · rw [dif_neg h1, if_pos h2]; dsimp
            rw [hrL3_pres ⟨k + 3, by omega⟩ (Fin.ne_of_val_ne (by dsimp [rCmp]; omega)),
              show regs ⟨k + 3, by omega⟩ = regs rI from rfl, hri]
            dsimp [LogspaceProg.runWithArgs]
            have hlt : rq.1 - 1 < k + 2 := by omega
            simp only [h0, ↓reduceIte, hlt, ↓reduceDIte]
            have hs : ∀ h', sArgs ⟨rq.1 - 1, h'⟩ = i := fun _ => by
              dsimp [sArgs]
              rw [show (⟨rq.1 - 1, _⟩ : Fin (k + 2)) = Fin.castSucc (Fin.last k) from Fin.ext h2,
                Fin.snoc_castSucc, Fin.snoc_last]
            rw [hs]
          · by_cases h3 : rq.1 - 1 = k + 1
            · rw [dif_neg h1, if_neg h2, if_pos h3]; dsimp
              rw [hrL3_pres ⟨k + 4, by omega⟩ (Fin.ne_of_val_ne (by dsimp [rCmp]; omega)),
                show regs ⟨k + 4, by omega⟩ = regs rAcc from rfl, hracc]
              dsimp [LogspaceProg.runWithArgs]
              have hlt : rq.1 - 1 < k + 2 := by omega
              simp only [h0, ↓reduceIte, hlt, ↓reduceDIte]
              have hs : ∀ h', sArgs ⟨rq.1 - 1, h'⟩ = accRec i := fun _ => by
                dsimp [sArgs]
                rw [show (⟨rq.1 - 1, _⟩ : Fin (k + 2)) = Fin.last (k + 1) from Fin.ext h3, Fin.snoc_last]
              rw [hs]
            · rw [dif_neg h1, if_neg h2, if_neg h3]; dsimp
              dsimp [LogspaceProg.runWithArgs]
              have hlt : ¬rq.1 - 1 < k + 2 := by omega
              simp [h0, hlt]
    have hsubS := lpEmbedSubroutine P Qs regMapS hinjS
      (fun q => ⟨pc_qs + q.1, by rw [hP_states]; omega⟩)
      ⟨pc_postS, hpc_postS_P⟩ hsubS_instr
      n (k + 2) sArgs Kout_s Ts hqs_halt hqs_bnd cfgL4 (by rw [hcfgL4_eq]; rfl) hregsL4_Q
    obtain ⟨Δs, _, hsubS_pc, hsubS_out, hsubS_regs, hsubS_pres, hsubS_steps⟩ := hsubS
    let cfgL5 := Nat.iterate P.stepConfig Δs cfgL4
    have hL4_bnd : ∀ r : Fin P.numRegs, cfgL4.regs r < M := fun r => by
      rw [hcfgL4_eq]; exact happlyS.2.2 _ h0_M hrL3_bnd ⟨r.1, by rw [← hP_regs]; exact r.2⟩
    have hL5_bnd : ∀ r : Fin P.numRegs, cfgL5.regs r < M := fun r => by
      have hs := (hsubS_steps Δs le_rfl).2
      by_cases h1b : scratchBase ≤ r.1 ∧ r.1 < scratchBase + Qs.numRegs
      · have heq : cfgL5.regs r = cfgL5.regs (regMapS ⟨r.1 - scratchBase, by omega⟩) :=
          congrArg cfgL5.regs (Fin.ext (by dsimp [regMapS]; omega))
        rw [heq]; exact lt_of_lt_of_le (hs.2 ⟨r.1 - scratchBase, by omega⟩) (lp_pow_mono_exp n hKs_le)
      · have hno : ∀ rq, regMapS rq ≠ r := fun rq h => by
          have := congrArg Fin.val h; dsimp [regMapS] at this; omega
        rw [show cfgL5.regs r = (P.stepConfig^[Δs] cfgL4).regs r from rfl, hs.1 r hno]; exact hL4_bnd r
    have hP0 : P.stepConfig cfgL5 =
        { pc := ⟨pc_postS + 1, hpc_postS1_P⟩,
          regs := fun r => if r = ⟨k + 4, by rw [hP_regs]; omega⟩ then cfgL5.regs ⟨scratchBase + k + 3, by rw [hP_regs]; omega⟩ else cfgL5.regs r,
          out := [] } := by
      have hL4_out : cfgL4.out = [] := by rw [hcfgL4_eq]
      dsimp [LogspaceProg.stepConfig]; rw [hsubS_pc, hsubS_out, hinstrP0]
      dsimp only; dsimp only [scratchBase]; rw [hL4_out]
    let cfgL6 := P.stepConfig cfgL5
    have hP1 : P.stepConfig cfgL6 =
        { pc := ⟨pc_loop, hpc_loop_P⟩,
          regs := fun r => if r = ⟨k + 3, by rw [hP_regs]; omega⟩ then cfgL6.regs ⟨k + 3, by rw [hP_regs]; omega⟩ + cfgL6.regs ⟨k + 5, by rw [hP_regs]; omega⟩ else cfgL6.regs r,
          out := [] } := by
      dsimp [cfgL6]; rw [hP0]; dsimp [LogspaceProg.stepConfig]; rw [hinstrP1]
    let cfgL7 := P.stepConfig cfgL6
    have hL6_bnd : ∀ r, cfgL6.regs r < M := fun r => by dsimp [cfgL6]; rw [hP0]; dsimp; split_ifs <;> exact hL5_bnd _
    have hL5_pres : ∀ r : Fin R, r.1 < scratchBase → r ≠ rCmp → cfgL5.regs r = regs r := fun r hr hne => by
      have hno : ∀ rq, regMapS rq ≠ r := fun rq h => by
        have := congrArg Fin.val h; dsimp [regMapS] at this; omega
      rw [hsubS_pres r hno, hcfgL4_eq]; dsimp
      rw [happlyS.1 r (Or.inl hr)]
      exact hrL3_pres r hne
    have hL7_r0 : cfgL7.regs ⟨0, by rw [hP_regs]; omega⟩ = n := by
      dsimp [cfgL7]; rw [hP1]; dsimp [cfgL6]; rw [hP0]; dsimp
      let r0R : Fin R := ⟨0, by omega⟩
      have heq0 : cfgL5.regs 0 = cfgL5.regs r0R := congrArg cfgL5.regs (Fin.ext rfl)
      have hne0c : r0R ≠ rCmp := Fin.ne_of_val_ne (by dsimp [r0R, rCmp]; omega)
      rw [heq0, hL5_pres r0R (by dsimp [scratchBase, r0R]; omega) hne0c]
      exact hr0
    have hL7_ra : ∀ j : Fin k, cfgL7.regs ⟨1 + j.1, by rw [hP_regs]; omega⟩ = args j := fun j => by
      dsimp [cfgL7]; rw [hP1]; dsimp [cfgL6]; rw [hP0]; dsimp
      have hnej3 : (⟨1 + j.1, by rw [hP_regs]; omega⟩ : Fin P.numRegs) ≠ ⟨k + 3, by rw [hP_regs]; omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      have hnej4 : (⟨1 + j.1, by rw [hP_regs]; omega⟩ : Fin P.numRegs) ≠ ⟨k + 4, by rw [hP_regs]; omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      rw [if_neg hnej3, if_neg hnej4]
      let rjR : Fin R := ⟨1 + j.1, by omega⟩
      have heqj : cfgL5.regs ⟨1 + j.1, by rw [hP_regs]; omega⟩ = cfgL5.regs rjR :=
        congrArg cfgL5.regs (Fin.ext rfl)
      have hnejc : rjR ≠ rCmp := Fin.ne_of_val_ne (by dsimp [rjR, rCmp]; omega)
      rw [heqj, hL5_pres rjR (by dsimp [scratchBase, rjR]; omega) hnejc]
      exact hra j
    have hL7_rbnd : cfgL7.regs rBnd = bndVal := by
      change cfgL7.regs ⟨k + 2, by rw [hP_regs]; omega⟩ = bndVal
      dsimp [cfgL7]; rw [hP1]; dsimp [cfgL6]; rw [hP0]; dsimp
      have hne23 : (⟨k + 2, by rw [hP_regs]; omega⟩ : Fin P.numRegs) ≠ ⟨k + 3, by rw [hP_regs]; omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      have hne24 : (⟨k + 2, by rw [hP_regs]; omega⟩ : Fin P.numRegs) ≠ ⟨k + 4, by rw [hP_regs]; omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      rw [if_neg hne23, if_neg hne24]
      have heqb : cfgL5.regs ⟨k + 2, by rw [hP_regs]; omega⟩ = cfgL5.regs rBnd := congrArg cfgL5.regs (Fin.ext rfl)
      have hnebc : rBnd ≠ rCmp := Fin.ne_of_val_ne (by dsimp [rBnd, rCmp]; omega)
      rw [heqb, hL5_pres rBnd (by dsimp [scratchBase, rBnd]; omega) hnebc, hrbnd]
    have hL7_ri : cfgL7.regs rI = i + 1 := by
      change cfgL7.regs ⟨k + 3, by rw [hP_regs]; omega⟩ = i + 1
      dsimp [cfgL7]; rw [hP1]; dsimp [cfgL6]; rw [hP0]; dsimp
      have hne34 : (⟨k + 3, by rw [hP_regs]; omega⟩ : Fin P.numRegs) ≠ ⟨k + 4, by rw [hP_regs]; omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      have hne54 : (⟨k + 5, by rw [hP_regs]; omega⟩ : Fin P.numRegs) ≠ ⟨k + 4, by rw [hP_regs]; omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      rw [if_pos rfl, if_neg hne34, if_neg hne54]
      have heqi : cfgL5.regs ⟨k + 3, by rw [hP_regs]; omega⟩ = cfgL5.regs rI := congrArg cfgL5.regs (Fin.ext rfl)
      have heq1 : cfgL5.regs ⟨k + 5, by rw [hP_regs]; omega⟩ = cfgL5.regs rOne := congrArg cfgL5.regs (Fin.ext rfl)
      have hneic : rI ≠ rCmp := Fin.ne_of_val_ne (by dsimp [rI, rCmp]; omega)
      have hne1c : rOne ≠ rCmp := Fin.ne_of_val_ne (by dsimp [rOne, rCmp]; omega)
      rw [heqi, heq1,
        hL5_pres rI (by dsimp [scratchBase, rI]; omega) hneic,
        hL5_pres rOne (by dsimp [scratchBase, rOne]; omega) hne1c,
        hri, hrone]
    have hL7_racc : cfgL7.regs rAcc = accRec (i + 1) := by
      change cfgL7.regs ⟨k + 4, by rw [hP_regs]; omega⟩ = accRec (i + 1)
      dsimp [cfgL7]; rw [hP1]; dsimp [cfgL6]; rw [hP0]; dsimp
      have hne43 : (⟨k + 4, by rw [hP_regs]; omega⟩ : Fin P.numRegs) ≠ ⟨k + 3, by rw [hP_regs]; omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      rw [if_neg hne43, if_pos rfl]
      have heq_p : cfgL5.regs ⟨scratchBase + k + 3, by rw [hP_regs]; omega⟩ = cfgL5.regs (regMapS ⟨k + 3, hRs⟩) :=
        congrArg cfgL5.regs (Fin.ext (by dsimp [regMapS]; omega))
      rw [heq_p, hsubS_regs ⟨k + 3, hRs⟩, hqs_out]
    have hL7_rone : cfgL7.regs rOne = 1 := by
      change cfgL7.regs ⟨k + 5, by rw [hP_regs]; omega⟩ = 1
      dsimp [cfgL7]; rw [hP1]; dsimp [cfgL6]; rw [hP0]; dsimp
      have hne53 : (⟨k + 5, by rw [hP_regs]; omega⟩ : Fin P.numRegs) ≠ ⟨k + 3, by rw [hP_regs]; omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      have hne54 : (⟨k + 5, by rw [hP_regs]; omega⟩ : Fin P.numRegs) ≠ ⟨k + 4, by rw [hP_regs]; omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; omega)
      rw [if_neg hne53, if_neg hne54]
      have heq1 : cfgL5.regs ⟨k + 5, by rw [hP_regs]; omega⟩ = cfgL5.regs rOne := congrArg cfgL5.regs (Fin.ext rfl)
      have hne1c : rOne ≠ rCmp := Fin.ne_of_val_ne (by dsimp [rOne, rCmp]; omega)
      rw [heq1, hL5_pres rOne (by dsimp [scratchBase, rOne]; omega) hne1c, hrone]
    have hL7_bnd : ∀ r : Fin R, cfgL7.regs r < M := fun r => by
      let rP : Fin P.numRegs := ⟨r.1, by rw [hP_regs]; exact r.2⟩
      rw [show cfgL7.regs r = (P.stepConfig cfgL6).regs rP from congrArg cfgL7.regs (Fin.ext rfl), hP1]; dsimp
      split_ifs with hri_eq
      · have : cfgL6.regs ⟨k + 3, by rw [hP_regs]; omega⟩ + cfgL6.regs ⟨k + 5, by rw [hP_regs]; omega⟩ = i + 1 := by
          dsimp [cfgL6]; rw [hP0]; dsimp
          have hne34 : (⟨k + 3, by rw [hP_regs]; omega⟩ : Fin P.numRegs) ≠ ⟨k + 4, by rw [hP_regs]; omega⟩ :=
            Fin.ne_of_val_ne (by dsimp; omega)
          have hne54 : (⟨k + 5, by rw [hP_regs]; omega⟩ : Fin P.numRegs) ≠ ⟨k + 4, by rw [hP_regs]; omega⟩ :=
            Fin.ne_of_val_ne (by dsimp; omega)
          rw [if_neg hne34, if_neg hne54]
          have heqi : cfgL5.regs ⟨k + 3, by rw [hP_regs]; omega⟩ = cfgL5.regs rI := congrArg cfgL5.regs (Fin.ext rfl)
          have heq1 : cfgL5.regs ⟨k + 5, by rw [hP_regs]; omega⟩ = cfgL5.regs rOne := congrArg cfgL5.regs (Fin.ext rfl)
          have hneic : rI ≠ rCmp := Fin.ne_of_val_ne (by dsimp [rI, rCmp]; omega)
          have hne1c : rOne ≠ rCmp := Fin.ne_of_val_ne (by dsimp [rOne, rCmp]; omega)
          rw [heqi, heq1,
            hL5_pres rI (by dsimp [scratchBase, rI]; omega) hneic,
            hL5_pres rOne (by dsimp [scratchBase, rOne]; omega) hne1c,
            hri, hrone]
        rw [this]; exact lt_of_le_of_lt (by omega : i + 1 ≤ bndVal) hbnd_lt
      · exact hL6_bnd r
    have hL7_eq : cfgL7 = ⟨⟨pc_loop, hpc_loop_P⟩, cfgL7.regs, []⟩ :=
      progConfig_eq (by dsimp [cfgL7]; rw [hP1]) rfl (by dsimp [cfgL7]; rw [hP1])
    obtain ⟨Δ', hhalt', hout', hbnd'⟩ := ih (i + 1) cfgL7.regs (by omega) (by omega)
      hL7_r0 hL7_ra hL7_rbnd hL7_ri hL7_racc hL7_rone (hL7_bnd rCmp) hL7_bnd
    let stepIter := 3 + setupS.length + Δs + 2
    have h_itL1 : Nat.iterate P.stepConfig 1 cfgL0 = cfgL1 := by rw [Function.iterate_one]
    have h_itL2 : Nat.iterate P.stepConfig 2 cfgL0 = cfgL2 := by
      rw [Function.iterate_succ_apply', h_itL1]
    have h_itL3 : Nat.iterate P.stepConfig 3 cfgL0 = cfgL3 := by
      rw [Function.iterate_succ_apply', h_itL2]
    have h_itL4 : Nat.iterate P.stepConfig (3 + setupS.length) cfgL0 = cfgL4 := by
      rw [lpProg_step_add, h_itL3]
    have h_itL5 : Nat.iterate P.stepConfig (3 + setupS.length + Δs) cfgL0 = cfgL5 := by
      rw [lpProg_step_add, h_itL4]
    have h_itL6 : Nat.iterate P.stepConfig (3 + setupS.length + Δs + 1) cfgL0 = cfgL6 := by
      rw [Function.iterate_succ_apply', h_itL5]
    have h_it_step : Nat.iterate P.stepConfig stepIter cfgL0 = cfgL7 := by
      change Nat.iterate P.stepConfig ((3 + setupS.length + Δs + 1) + 1) cfgL0 = cfgL7
      rw [Function.iterate_succ_apply', h_itL6]
    refine ⟨stepIter + Δ', ?_, ?_, ?_⟩
    · rw [hcfg0_eq, lpProg_step_add, h_it_step, hL7_eq]; exact hhalt'
    · rw [hcfg0_eq, lpProg_step_add, h_it_step, hL7_eq]; exact hout'
    · intro s hs r
      rw [hcfg0_eq]
      by_cases hs0 : s ≤ 3
      · rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl | rfl
        · exact hbnd_all r
        · rw [h_itL1]; exact hL1_bnd _
        · rw [h_itL2]; exact hL2_bnd _
        · rw [h_itL3]; exact hL3_bnd _
      · by_cases hs1 : s ≤ 3 + setupS.length
        · have hse : s = 3 + (s - 3) := by omega
          rw [hse, lpProg_step_add, h_itL3, hL3_eq]
          dsimp only [P, cfgL3_c]
          rw [(hsetupS_steps (s - 3) (by omega)).2]
          rw [hsetupS_def, mkSetupAux_take]
          · exact (applyList_mkSetupAux R scratchBase Qs.numRegs hR_qs srcS hdisjS
              (s - 3) (by rw [hsetupS_def, mkSetupAux_length] at hs1; omega) rL3).2.2 M h0_M hrL3_bnd r
          · rw [hsetupS_def, mkSetupAux_length] at hs1; omega
        · by_cases hs2 : s ≤ 3 + setupS.length + Δs
          · have hse : s = (3 + setupS.length) + (s - (3 + setupS.length)) := by omega
            rw [hse, lpProg_step_add, h_itL4]
            have hs_sub := (hsubS_steps (s - (3 + setupS.length)) (by omega)).2
            by_cases hrb : scratchBase ≤ r.1 ∧ r.1 < scratchBase + Qs.numRegs
            · have hrm : r = regMapS ⟨r.1 - scratchBase, by omega⟩ := Fin.ext (by dsimp [regMapS]; omega)
              rw [hrm]; exact lt_of_lt_of_le (hs_sub.2 ⟨r.1 - scratchBase, by omega⟩) (lp_pow_mono_exp n hKs_le)
            · have hno : ∀ rq, regMapS rq ≠ r := fun rq h => by
                have := congrArg Fin.val h; dsimp [regMapS] at this; omega
              rw [hs_sub.1 r hno]; exact hL4_bnd r
          · by_cases hs3 : s = 3 + setupS.length + Δs + 1
            · rw [hs3, h_itL6]; exact hL6_bnd r
            · by_cases hs4 : s = stepIter
              · rw [hs4, h_it_step]; exact hL7_bnd r
              · have hse : s = stepIter + (s - stepIter) := by omega
                rw [hse, lpProg_step_add, h_it_step, hL7_eq]; exact hbnd' (s - stepIter) (by omega) r

private lemma lp_natRec (k : ℕ)
    (bound : ℕ → (Fin k → ℕ) → ℕ) (step : ℕ → (Fin (k + 2) → ℕ) → ℕ)
    (hbnd : IsLogspaceComputableFn k bound) (hstep : IsLogspaceComputableFn (k + 2) step)
    (hacc_bnd : ∀ K : ℕ, ∃ Kacc : ℕ, ∀ (n : ℕ) (a : Fin k → ℕ), (∀ j, a j < (n + 2) ^ K) →
      ∀ i ≤ bound n a,
        Nat.rec 0 (fun m acc => step n (Fin.snoc (Fin.snoc a m) acc)) i < (n + 2) ^ Kacc) :
    IsLogspaceComputableFn k (fun n a =>
      Nat.rec 0 (fun i acc => step n (Fin.snoc (Fin.snoc a i) acc)) (bound n a)) := by
  intro K
  obtain ⟨Qb, hRb, Kout_b, hQb⟩ := hbnd K
  obtain ⟨K_acc, hacc⟩ := hacc_bnd K
  let K_step_in := max K (max Kout_b K_acc)
  obtain ⟨Qs, hRs, Kout_s, hQs⟩ := hstep K_step_in
  let scratchBase := k + 7
  let bankSize := max Qb.numRegs Qs.numRegs
  let R := scratchBase + bankSize
  have hR : k + 1 < R := by dsimp [R, scratchBase]; omega
  let rBnd : Fin R := ⟨k + 2, by omega⟩
  let rI : Fin R := ⟨k + 3, by omega⟩
  let rAcc : Fin R := ⟨k + 4, by omega⟩
  let rOne : Fin R := ⟨k + 5, by omega⟩
  let rCmp : Fin R := ⟨k + 6, by omega⟩
  let srcB : Fin Qb.numRegs → Option (Fin R) := fun rq =>
    if rq.1 = 0 then some ⟨0, by omega⟩
    else if h : rq.1 - 1 < k then some ⟨1 + (rq.1 - 1), by omega⟩
    else none
  let srcS : Fin Qs.numRegs → Option (Fin R) := fun rq =>
    if rq.1 = 0 then some ⟨0, by omega⟩
    else if h : rq.1 - 1 < k then some ⟨1 + (rq.1 - 1), by omega⟩
    else if rq.1 - 1 = k then some rI
    else if rq.1 - 1 = k + 1 then some rAcc
    else none
  have hdisjB : ∀ rq src, srcB rq = some src → src.1 < scratchBase ∨ scratchBase + Qb.numRegs ≤ src.1 := by
    intro rq src hs; dsimp [srcB] at hs
    split_ifs at hs <;> (injection hs with h'; subst h'; exact Or.inl (by dsimp [scratchBase]; omega))
  let regMapB : Fin Qb.numRegs → Fin R := fun rq => ⟨scratchBase + rq.1, by omega⟩
  let regMapS : Fin Qs.numRegs → Fin R := fun rq => ⟨scratchBase + rq.1, by omega⟩
  have hinjB : Function.Injective regMapB := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp [regMapB] at this; omega)
  let initOps : List (SeqOp R) := [.loadConst rOne 1, .loadConst rI 0, .loadConst rAcc 0]
  let setupB := mkSetupAux R scratchBase Qb.numRegs (by omega) srcB Qb.numRegs le_rfl
  let setupS := mkSetupAux R scratchBase Qs.numRegs (by omega) srcS Qs.numRegs le_rfl
  let pc_setB := initOps.length
  let pc_qb := pc_setB + setupB.length
  let pc_saveB := pc_qb + Qb.numStates
  let pc_loop := pc_saveB + 1
  let pc_setS := pc_loop + 3
  let pc_qs := pc_setS + setupS.length
  let pc_postS := pc_qs + Qs.numStates
  let pc_done := pc_postS + 2
  have hfit : k + 7 + k + 3 < R := by dsimp [R, scratchBase, bankSize]; omega
  let code : List (UInstr R) :=
    lpNatRecCode k R hfit Qb Qs initOps setupB setupS regMapB regMapS
      pc_qb pc_saveB pc_loop pc_setS pc_qs pc_postS
  have hcode_len : code.length = pc_done + 2 :=
    lpNatRecCode_length k R hfit Qb Qs initOps setupB setupS regMapB regMapS
      pc_qb pc_saveB pc_loop pc_setS pc_qs pc_postS pc_done rfl rfl rfl rfl rfl rfl rfl
  have hS : 0 < code.length := by rw [hcode_len]; omega
  let P := compileUProg R (by omega) code hS
  have hP_regs : P.numRegs = R := rfl
  have hP_states : P.numStates = code.length := rfl
  have hk1_P : k + 1 < P.numRegs := by rw [hP_regs]; omega
  have hpc_qb_P : pc_qb < P.numStates := by
    rw [hP_states, hcode_len]; dsimp only [pc_done, pc_postS, pc_qs, pc_setS, pc_loop, pc_saveB]; omega
  have hpc_saveB_P : pc_saveB < P.numStates := by
    rw [hP_states, hcode_len]; dsimp only [pc_done, pc_postS, pc_qs, pc_setS, pc_loop]; omega
  have hpc_loop_P : pc_loop < P.numStates := by
    rw [hP_states, hcode_len]; dsimp only [pc_done, pc_postS, pc_qs, pc_setS]; omega
  have hpc_loop1_P : pc_loop + 1 < P.numStates := by
    rw [hP_states, hcode_len]; dsimp only [pc_done, pc_postS, pc_qs, pc_setS]; omega
  have hpc_loop2_P : pc_loop + 2 < P.numStates := by
    rw [hP_states, hcode_len]; dsimp only [pc_done, pc_postS, pc_qs, pc_setS]; omega
  have hpc_setS_P : pc_setS < P.numStates := by
    rw [hP_states, hcode_len]; dsimp only [pc_done, pc_postS, pc_qs]; omega
  have hpc_done_P : pc_done < P.numStates := by rw [hP_states, hcode_len]; omega
  have hpc_done1_P : pc_done + 1 < P.numStates := by rw [hP_states, hcode_len]; omega
  have hpc_postS_P : pc_postS < P.numStates := by
    rw [hP_states, hcode_len]; dsimp only [pc_done]; omega
  have hpc_postS1_P : pc_postS + 1 < P.numStates := by
    rw [hP_states, hcode_len]; dsimp only [pc_done]; omega
  obtain ⟨hsliceInit, hsliceSubB, hsliceSetS, hsliceSubS⟩ :=
    lpNatRecCode_slices k R hfit Qb Qs initOps setupB setupS regMapB regMapS
      pc_qb pc_saveB pc_loop pc_setS pc_qs pc_postS pc_done rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨hinstr_sB_raw, hinstrL0_raw, hinstrL1_raw, hinstrL2_raw, hinstrP0_raw, hinstrP1_raw,
      hinstrDone_raw, hinstrHalt_raw⟩ :=
    lpNatRecCode_instrs k R hfit Qb Qs initOps setupB setupS regMapB regMapS
      pc_qb pc_saveB pc_loop pc_setS pc_qs pc_postS pc_done rfl rfl rfl rfl rfl rfl rfl hS
  have hinstr_sB : P.instr ⟨pc_saveB, hpc_saveB_P⟩ =
      .copy ⟨k + 2, by rw [hP_regs]; omega⟩ ⟨scratchBase + k + 1, by rw [hP_regs]; omega⟩
        ⟨pc_loop, hpc_loop_P⟩ := hinstr_sB_raw
  have hinstrL0 : P.instr ⟨pc_loop, hpc_loop_P⟩ =
      .copy ⟨k + 6, by rw [hP_regs]; omega⟩ ⟨k + 2, by rw [hP_regs]; omega⟩
        ⟨pc_loop + 1, hpc_loop1_P⟩ := hinstrL0_raw
  have hinstrL1 : P.instr ⟨pc_loop + 1, hpc_loop1_P⟩ =
      .sub ⟨k + 6, by rw [hP_regs]; omega⟩ ⟨k + 3, by rw [hP_regs]; omega⟩
        ⟨pc_loop + 2, hpc_loop2_P⟩ := hinstrL1_raw
  have hinstrL2 : P.instr ⟨pc_loop + 2, hpc_loop2_P⟩ =
      .zeroBranch ⟨k + 6, by rw [hP_regs]; omega⟩ ⟨pc_done, hpc_done_P⟩ ⟨pc_setS, hpc_setS_P⟩ :=
    hinstrL2_raw
  have hinstrP0 : P.instr ⟨pc_postS, hpc_postS_P⟩ =
      .copy ⟨k + 4, by rw [hP_regs]; omega⟩ ⟨scratchBase + k + 3, by rw [hP_regs]; omega⟩
        ⟨pc_postS + 1, hpc_postS1_P⟩ := hinstrP0_raw
  have hinstrP1 : P.instr ⟨pc_postS + 1, hpc_postS1_P⟩ =
      .add ⟨k + 3, by rw [hP_regs]; omega⟩ ⟨k + 5, by rw [hP_regs]; omega⟩
        ⟨pc_loop, hpc_loop_P⟩ := hinstrP1_raw
  have hinstrDone : P.instr ⟨pc_done, hpc_done_P⟩ =
      .copy ⟨k + 1, hk1_P⟩ ⟨k + 4, by rw [hP_regs]; omega⟩ ⟨pc_done + 1, hpc_done1_P⟩ :=
    hinstrDone_raw
  have hinstrHalt : P.instr ⟨pc_done + 1, hpc_done1_P⟩ = .halt := hinstrHalt_raw
  let Kout := max 1 (max K (max Kout_b (max K_acc Kout_s)))
  refine ⟨P, hk1_P, Kout, fun n args hargs => ?_⟩
  let M := (n + 2) ^ Kout
  have h1_le : 1 ≤ Kout := le_max_left _ _
  have hK_le : K ≤ Kout := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKb_le : Kout_b ≤ Kout := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have h1_M : 1 < M := lp_one_lt_pow n Kout h1_le
  have h0_M : 0 < M := lt_trans (Nat.zero_lt_succ 0) h1_M
  let accRec : ℕ → ℕ := Nat.rec 0 (fun i acc => step n (Fin.snoc (Fin.snoc args i) acc))
  obtain ⟨Tb, hqb_halt, hqb_out, hqb_bnd⟩ := hQb n args hargs
  have hbnd_lt_Kb : bound n args < (n + 2) ^ Kout_b := by
    rw [← hqb_out]; exact hqb_bnd Tb le_rfl ⟨k + 1, hRb⟩
  let bndVal := bound n args
  -- Step 1: initOps ++ setupB
  let r0 : Fin R → ℕ := fun r => (P.runWithArgs n args 0).regs ⟨r.1, by rw [hP_regs]; exact r.2⟩
  have hinit_len_lt : (initOps ++ setupB).length < code.length := by
    rw [hcode_len]; dsimp only [pc_done, pc_postS, pc_qs, pc_setS, pc_loop, pc_saveB, pc_qb, pc_setB]
    rw [List.length_append]; omega
  have hinit_seq := compileUProg_seqOps (R := R) (by omega) code hS 0 (initOps ++ setupB)
    (by rw [Nat.zero_add]; exact hinit_len_lt)
    (fun i hi => by
      refine ⟨lt_trans (by rw [Nat.zero_add]; exact hi) hinit_len_lt, ?_⟩
      simpa only [Nat.zero_add] using hsliceInit i hi (lt_trans hi hinit_len_lt))
    r0 []
  obtain ⟨hsetupB_end, hsetupB_steps⟩ := hinit_seq
  have hinit0_bnd : ∀ r : Fin R, r0 r < M := by
    intro r
    change (P.runWithArgs n args 0).regs ⟨r.1, by rw [hP_regs]; exact r.2⟩ < M
    dsimp [LogspaceProg.runWithArgs]; split_ifs
    · exact lp_n_lt_pow n Kout h1_le
    · exact lt_of_lt_of_le (hargs _) (lp_pow_mono_exp n hK_le)
    · exact h0_M
  let regsInit3 : Fin R → ℕ := SeqOp.applyList initOps r0
  have hregsInit3_eq : ∀ r : Fin R, regsInit3 r =
      if r = rAcc then 0 else if r = rI then 0 else if r = rOne then 1 else r0 r :=
    fun r => rfl
  have hregsInit3_bnd : ∀ r : Fin R, regsInit3 r < M := fun r => by
    rw [hregsInit3_eq r]
    split_ifs <;> first | exact h1_M | exact h0_M | exact hinit0_bnd r
  have happlyB := applyList_mkSetupAux R scratchBase Qb.numRegs (by omega) srcB hdisjB Qb.numRegs le_rfl regsInit3
  have hsetup_take_bnd : ∀ s ≤ (initOps ++ setupB).length,
      ∀ r : Fin R, (SeqOp.applyList ((initOps ++ setupB).take s) r0) r < M := by
    intro s hs r
    by_cases hs3 : s ≤ initOps.length
    · have : (initOps ++ setupB).take s = initOps.take s := List.take_append_of_le_length hs3
      rw [this]
      rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by dsimp [initOps] at hs3; omega) with rfl | rfl | rfl | rfl
      · rw [List.take_zero]; exact hinit0_bnd r
      · have h1 : (SeqOp.applyList (initOps.take 1) r0) r = if r = rOne then 1 else r0 r := rfl
        rw [h1]; split_ifs <;> first | exact h1_M | exact hinit0_bnd r
      · have h2 : (SeqOp.applyList (initOps.take 2) r0) r =
            if r = rI then 0 else if r = rOne then 1 else r0 r := rfl
        rw [h2]; split_ifs <;> first | exact h0_M | exact h1_M | exact hinit0_bnd r
      · rw [List.take_of_length_le (by dsimp [initOps]; decide)]
        exact hregsInit3_bnd r
    · have hs_ge : initOps.length ≤ s := by omega
      have htk : (initOps ++ setupB).take s = initOps ++ setupB.take (s - initOps.length) := by
        rw [List.take_append, List.take_of_length_le hs_ge]
      rw [htk]; simp only [SeqOp.applyList, List.foldl_append]
      change (SeqOp.applyList (setupB.take (s - initOps.length)) regsInit3) r < M
      dsimp [setupB]
      rw [mkSetupAux_take]
      · exact (applyList_mkSetupAux R scratchBase Qb.numRegs (by omega) srcB hdisjB
          (s - initOps.length) (by simp only [initOps, setupB, List.length_append, List.length_cons,
            List.length_nil, mkSetupAux_length] at hs ⊢; omega) regsInit3).2.2
          M h0_M hregsInit3_bnd r
      · simp only [initOps, setupB, List.length_append, List.length_cons,
          List.length_nil, mkSetupAux_length] at hs ⊢; omega
  -- Step 2: Qb
  let cfg1 := Nat.iterate P.stepConfig (initOps ++ setupB).length (P.runWithArgs n args 0)
  have hcfg1_eq : cfg1 = { pc := ⟨pc_qb, hpc_qb_P⟩, regs := @SeqOp.applyList R setupB regsInit3, out := [] } := by
    rw [show cfg1 = Nat.iterate P.stepConfig (initOps ++ setupB).length (P.runWithArgs n args 0) from rfl]
    change (compileUProg R (by omega) code hS).stepConfig^[(initOps ++ setupB).length]
      ⟨⟨0, hS⟩, r0, []⟩ = _
    rw [hsetupB_end]
    have happ : @SeqOp.applyList R (initOps ++ setupB) r0 = @SeqOp.applyList R setupB regsInit3 :=
      List.foldl_append
    exact progConfig_eq (Fin.ext (by simp only [pc_qb, pc_setB, List.length_append, Nat.zero_add]))
      (funext fun r => congrFun happ ⟨r.1, lt_of_lt_of_eq r.2 (compileUProg_numRegs R (by omega) code hS)⟩) rfl
  have hqb_end_lt : pc_qb + Qb.numStates ≤ code.length := by
    rw [hcode_len]; dsimp only [pc_done, pc_postS, pc_qs, pc_setS, pc_loop, pc_saveB]; omega
  have hsubB_instr := compileUProg_embedQInstrs (R := R) (by omega) code hS Qb regMapB pc_qb pc_saveB
    hqb_end_lt hpc_saveB_P
    (fun s => let hs_lt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left s.isLt pc_qb) hqb_end_lt; ⟨hs_lt, hsliceSubB s hs_lt⟩)
  have hregsInit3_lt : ∀ r : Fin R, r.1 < scratchBase →
      regsInit3 r = if r = rOne then 1 else if r = rI then 0 else if r = rAcc then 0
        else r0 r := by
    intro r _; rw [hregsInit3_eq r]
    have hne1 : rI ≠ rOne := Fin.ne_of_val_ne (by dsimp [rI, rOne]; omega)
    have hne2 : rAcc ≠ rOne := Fin.ne_of_val_ne (by dsimp [rAcc, rOne]; omega)
    have hne3 : rAcc ≠ rI := Fin.ne_of_val_ne (by dsimp [rAcc, rI]; omega)
    by_cases hA : r = rAcc
    · subst hA; rw [if_pos rfl, if_neg hne2, if_neg hne3, if_pos rfl]
    · rw [if_neg hA]
      by_cases hI : r = rI
      · subst hI; rw [if_pos rfl, if_neg hne1, if_pos rfl]
      · rw [if_neg hI, if_neg hI, if_neg hA]
  have hregs1B : ∀ rq : Fin Qb.numRegs, cfg1.regs (regMapB rq) = (Qb.runWithArgs n args 0).regs rq := by
    intro rq; rw [hcfg1_eq]; dsimp [regMapB]; rw [happlyB.2.1 rq.1 rq.isLt]
    dsimp [srcB]
    by_cases h0 : rq.1 = 0
    · rw [if_pos h0]; dsimp
      change regsInit3 ⟨0, by omega⟩ = _
      rw [hregsInit3_lt ⟨0, by omega⟩ (by dsimp [scratchBase]; omega)]
      have hne1 : (⟨0, by omega⟩ : Fin R) ≠ rOne := Fin.ne_of_val_ne (by dsimp [rOne]; omega)
      have hne2 : (⟨0, by omega⟩ : Fin R) ≠ rI := Fin.ne_of_val_ne (by dsimp [rI]; omega)
      have hne3 : (⟨0, by omega⟩ : Fin R) ≠ rAcc := Fin.ne_of_val_ne (by dsimp [rAcc]; omega)
      rw [if_neg hne1, if_neg hne2, if_neg hne3]
      dsimp [r0, LogspaceProg.runWithArgs]; simp [h0]
    · rw [if_neg h0]
      by_cases h1 : rq.1 - 1 < k
      · rw [dif_pos h1]; dsimp
        rw [hregsInit3_lt ⟨1 + (rq.1 - 1), by omega⟩ (by dsimp [scratchBase]; omega)]
        have hne1 : (⟨1 + (rq.1 - 1), by omega⟩ : Fin R) ≠ rOne := Fin.ne_of_val_ne (by dsimp [rOne]; omega)
        have hne2 : (⟨1 + (rq.1 - 1), by omega⟩ : Fin R) ≠ rI := Fin.ne_of_val_ne (by dsimp [rI]; omega)
        have hne3 : (⟨1 + (rq.1 - 1), by omega⟩ : Fin R) ≠ rAcc := Fin.ne_of_val_ne (by dsimp [rAcc]; omega)
        rw [if_neg hne1, if_neg hne2, if_neg hne3]
        dsimp [r0, LogspaceProg.runWithArgs]; simp [h0, h1]
      · rw [dif_neg h1]; dsimp
        dsimp [LogspaceProg.runWithArgs]; simp [h0, h1]
  have hsubB := lpEmbedSubroutine P Qb regMapB hinjB
    (fun q => ⟨pc_qb + q.1, by rw [hP_states, hcode_len]; dsimp only [pc_done, pc_postS, pc_qs, pc_setS, pc_loop, pc_saveB]; omega⟩)
    ⟨pc_saveB, hpc_saveB_P⟩ hsubB_instr
    n k args Kout_b Tb hqb_halt hqb_bnd cfg1 (by rw [hcfg1_eq]; rfl) hregs1B
  obtain ⟨Δb, _, hsubB_pc, hsubB_out, hsubB_regs, hsubB_pres, hsubB_steps⟩ := hsubB
  let cfg2 := Nat.iterate P.stepConfig Δb cfg1
  -- Step 3: copy rBnd
  have hcfg1_out : cfg1.out = [] := by rw [hcfg1_eq]
  have hstep_saveB : P.stepConfig cfg2 =
      { pc := ⟨pc_loop, hpc_loop_P⟩,
        regs := fun r => if r = ⟨k + 2, by rw [hP_regs]; omega⟩ then cfg2.regs ⟨scratchBase + k + 1, by rw [hP_regs]; omega⟩ else cfg2.regs r,
        out := [] } := by
    dsimp [LogspaceProg.stepConfig]; rw [hsubB_pc, hsubB_out, hinstr_sB]; dsimp only; rw [hcfg1_out]
  let cfg3 := P.stepConfig cfg2
  have hcfg1_bnd : ∀ r : Fin R, cfg1.regs r < M := fun r => by
    rw [hcfg1_eq]; exact happlyB.2.2 _ h0_M hregsInit3_bnd r
  have hcfg2_bnd : ∀ r : Fin R, cfg2.regs r < M := fun r => by
    have hs := (hsubB_steps Δb le_rfl).2
    by_cases h1 : scratchBase ≤ r.1 ∧ r.1 < scratchBase + Qb.numRegs
    · have hrm : r = regMapB ⟨r.1 - scratchBase, by omega⟩ := Fin.ext (by dsimp [regMapB]; omega)
      rw [hrm]; exact lt_of_lt_of_le (hs.2 _) (lp_pow_mono_exp n hKb_le)
    · have hno : ∀ rq, regMapB rq ≠ r := fun rq h => by
        have := congrArg Fin.val h; dsimp [regMapB] at this; omega
      rw [hs.1 r hno]; exact hcfg1_bnd r
  have hcfg3_pres : ∀ r : Fin R, r.1 < scratchBase → r ≠ rBnd → cfg3.regs r = regsInit3 r := by
    intro r hr hne
    let rP : Fin P.numRegs := ⟨r.1, by rw [hP_regs]; exact r.2⟩
    have hneP : rP ≠ ⟨k + 2, by rw [hP_regs]; omega⟩ := Fin.ne_of_val_ne (by simpa [rP, rBnd] using Fin.val_ne_of_ne hne)
    have hno : ∀ rq, regMapB rq ≠ r := fun rq h => by
      have := congrArg Fin.val h; dsimp [regMapB] at this; omega
    rw [show cfg3.regs r = (P.stepConfig cfg2).regs rP from congrArg cfg3.regs (Fin.ext rfl), hstep_saveB]; dsimp
    rw [if_neg hneP, show cfg2.regs rP = cfg2.regs r from congrArg cfg2.regs (Fin.ext rfl),
      hsubB_pres r hno, hcfg1_eq]; dsimp
    exact happlyB.1 r (Or.inl hr)
  -- Loop from pc_loop
  have hloop := lp_natRec_loop hfit Qs hRs (by dsimp [R, scratchBase, bankSize]; omega)
    code hS srcS rfl setupS rfl pc_loop pc_setS pc_qs pc_postS pc_done
    rfl rfl rfl (by rw [← hP_states]; exact hpc_loop2_P) (by rw [← hP_states]; exact hpc_setS_P)
    (by rw [hcode_len]; dsimp only [pc_done, pc_postS, pc_qs]; omega)
    (by rw [← hP_states]; exact hpc_postS1_P) (by rw [← hP_states]; exact hpc_done1_P)
    hsliceSetS hsliceSubS hinstrL0 hinstrL1 hinstrL2 hinstrP0 hinstrP1 hinstrDone hinstrHalt
    n K Kout_b K_acc Kout_s args step bndVal hargs hbnd_lt_Kb (hacc n args hargs)
    (fun sArgs hsArgs => hQs n sArgs hsArgs)
  have hcfg3_eq : cfg3 = ⟨⟨pc_loop, hpc_loop_P⟩, cfg3.regs, []⟩ :=
    progConfig_eq (by dsimp [cfg3]; rw [hstep_saveB]) rfl (by dsimp [cfg3]; rw [hstep_saveB])
  have hcfg3_bnd : ∀ r : Fin R, cfg3.regs r < M := fun r => by
    let rP : Fin P.numRegs := ⟨r.1, by rw [hP_regs]; exact r.2⟩
    rw [show cfg3.regs r = (P.stepConfig cfg2).regs rP from congrArg cfg3.regs (Fin.ext rfl), hstep_saveB]; dsimp
    split_ifs
    · exact hcfg2_bnd ⟨scratchBase + k + 1, by omega⟩
    · rw [show cfg2.regs rP = cfg2.regs r from congrArg cfg2.regs (Fin.ext rfl)]; exact hcfg2_bnd r
  have hcfg3_r0 : cfg3.regs ⟨0, by omega⟩ = n := by
    let r_0 : Fin R := ⟨0, by omega⟩
    have hneB : r_0 ≠ rBnd := Fin.ne_of_val_ne (by dsimp [r_0, rBnd]; omega)
    have hne1 : r_0 ≠ rOne := Fin.ne_of_val_ne (by dsimp [r_0, rOne]; omega)
    have hneI : r_0 ≠ rI := Fin.ne_of_val_ne (by dsimp [r_0, rI]; omega)
    have hneA : r_0 ≠ rAcc := Fin.ne_of_val_ne (by dsimp [r_0, rAcc]; omega)
    change cfg3.regs r_0 = n
    rw [hcfg3_pres r_0 (by dsimp [scratchBase, r_0]; omega) hneB,
      hregsInit3_lt r_0 (by dsimp [scratchBase, r_0]; omega)]
    rw [if_neg hne1, if_neg hneI, if_neg hneA]
    dsimp [r0, r_0, LogspaceProg.runWithArgs]
  have hcfg3_ra : ∀ j : Fin k, cfg3.regs ⟨1 + j.1, by omega⟩ = args j := fun j => by
    let r_j : Fin R := ⟨1 + j.1, by omega⟩
    have hneB : r_j ≠ rBnd := Fin.ne_of_val_ne (by dsimp [r_j, rBnd]; omega)
    have hne1 : r_j ≠ rOne := Fin.ne_of_val_ne (by dsimp [r_j, rOne]; omega)
    have hneI : r_j ≠ rI := Fin.ne_of_val_ne (by dsimp [r_j, rI]; omega)
    have hneA : r_j ≠ rAcc := Fin.ne_of_val_ne (by dsimp [r_j, rAcc]; omega)
    change cfg3.regs r_j = args j
    rw [hcfg3_pres r_j (by dsimp [scratchBase, r_j]; omega) hneB,
      hregsInit3_lt r_j (by dsimp [scratchBase, r_j]; omega)]
    rw [if_neg hne1, if_neg hneI, if_neg hneA]
    dsimp [r0, r_j, LogspaceProg.runWithArgs]; simp [j.isLt]
  have hcfg3_rbnd : cfg3.regs rBnd = bndVal := by
    change (P.stepConfig cfg2).regs ⟨k + 2, by rw [hP_regs]; omega⟩ = bndVal
    rw [hstep_saveB]; dsimp; rw [if_pos rfl]
    have heq_b : cfg2.regs ⟨scratchBase + k + 1, by rw [hP_regs]; omega⟩ = cfg2.regs (regMapB ⟨k + 1, hRb⟩) :=
      congrArg cfg2.regs (Fin.ext (by dsimp [regMapB]; omega))
    rw [heq_b, hsubB_regs ⟨k + 1, hRb⟩, hqb_out]
  have hcfg3_ri : cfg3.regs rI = 0 := by
    have hneB : rI ≠ rBnd := Fin.ne_of_val_ne (by dsimp [rI, rBnd]; omega)
    have hne1 : rI ≠ rOne := Fin.ne_of_val_ne (by dsimp [rI, rOne]; omega)
    rw [hcfg3_pres rI (by dsimp [scratchBase, rI]; omega) hneB,
      hregsInit3_lt rI (by dsimp [scratchBase, rI]; omega)]
    rw [if_neg hne1, if_pos rfl]
  have hcfg3_racc : cfg3.regs rAcc = accRec 0 := by
    have hneB : rAcc ≠ rBnd := Fin.ne_of_val_ne (by dsimp [rAcc, rBnd]; omega)
    have hne1 : rAcc ≠ rOne := Fin.ne_of_val_ne (by dsimp [rAcc, rOne]; omega)
    have hneI : rAcc ≠ rI := Fin.ne_of_val_ne (by dsimp [rAcc, rI]; omega)
    rw [hcfg3_pres rAcc (by dsimp [scratchBase, rAcc]; omega) hneB,
      hregsInit3_lt rAcc (by dsimp [scratchBase, rAcc]; omega)]
    rw [if_neg hne1, if_neg hneI, if_pos rfl]; rfl
  have hcfg3_rone : cfg3.regs rOne = 1 := by
    have hneB : rOne ≠ rBnd := Fin.ne_of_val_ne (by dsimp [rOne, rBnd]; omega)
    rw [hcfg3_pres rOne (by dsimp [scratchBase, rOne]; omega) hneB,
      hregsInit3_lt rOne (by dsimp [scratchBase, rOne]; omega)]
    rw [if_pos rfl]
  obtain ⟨ΔL, hL_halt, hL_out, hL_bnd⟩ := hloop bndVal 0 cfg3.regs (by simp) (Nat.zero_le _)
    hcfg3_r0 hcfg3_ra hcfg3_rbnd hcfg3_ri hcfg3_racc hcfg3_rone (hcfg3_bnd rCmp) hcfg3_bnd
  let T_pre := (initOps ++ setupB).length + Δb + 1
  have hpre_it : Nat.iterate P.stepConfig T_pre (P.runWithArgs n args 0) = cfg3 := by
    change Nat.iterate P.stepConfig (((initOps ++ setupB).length + Δb) + 1) (P.runWithArgs n args 0) = cfg3
    rw [Function.iterate_succ_apply', lpProg_step_add]
  refine ⟨T_pre + ΔL, ?_, ?_, ?_⟩
  · rw [lpProg_runWithArgs_eq_iterate, lpProg_step_add, hpre_it, hcfg3_eq]; exact hL_halt
  · rw [lpProg_runWithArgs_eq_iterate, lpProg_step_add, hpre_it, hcfg3_eq]; exact hL_out
  · intro t ht (r : Fin R)
    rw [lpProg_runWithArgs_eq_iterate]
    by_cases ht1 : t ≤ (initOps ++ setupB).length
    · change ((compileUProg R (by omega) code hS).stepConfig^[t]
        ⟨⟨0, hS⟩, r0, []⟩).regs r < _
      rw [(hsetupB_steps t ht1).2]; exact hsetup_take_bnd t ht1 r
    · by_cases ht2 : t ≤ (initOps ++ setupB).length + Δb
      · have hte : t = (initOps ++ setupB).length + (t - (initOps ++ setupB).length) := by omega
        rw [hte, lpProg_step_add]
        have hs := (hsubB_steps (t - (initOps ++ setupB).length) (by omega)).2
        by_cases hrb : scratchBase ≤ r.1 ∧ r.1 < scratchBase + Qb.numRegs
        · have hrm : r = regMapB ⟨r.1 - scratchBase, by omega⟩ := Fin.ext (by dsimp [regMapB]; omega)
          rw [hrm]; exact lt_of_lt_of_le (hs.2 ⟨r.1 - scratchBase, by omega⟩) (lp_pow_mono_exp n hKb_le)
        · have hno : ∀ rq, regMapB rq ≠ r := fun rq h => by
            have := congrArg Fin.val h; dsimp [regMapB] at this; omega
          rw [hs.1 r hno]; exact hcfg1_bnd r
      · by_cases ht3 : t = T_pre
        · rw [ht3, hpre_it]; exact hcfg3_bnd r
        · have hte : t = T_pre + (t - T_pre) := by omega
          rw [hte, lpProg_step_add, hpre_it, hcfg3_eq]; exact hL_bnd (t - T_pre) (by omega) r

/-- Closure of `IsLogspaceComputableFn` under constants, projections, elementary arithmetic
(`+`, `-`, `*`, `/`, `%`, `Nat.log 2`), conditionals (`ite`), and polynomially bounded loops.
*Proof hint*: Disjoint-bank state/register embedding implements composition and `ite`;
shift-and-add/subtract implement `*`, `/`, `%`; repeated `shr1` implements `Nat.log 2`;
bounded `Nat.rec` loops use an iteration counter register. -/
lemma isLogspaceComputableFn_closure :
    (∀ k c, IsLogspaceComputableFn k (fun _ _ => c)) ∧
    (∀ k (i : Fin k), IsLogspaceComputableFn k (fun _ a => a i)) ∧
    (∀ k, IsLogspaceComputableFn k (fun n _ => n)) ∧
    (∀ k f g, IsLogspaceComputableFn k f → IsLogspaceComputableFn k g →
      IsLogspaceComputableFn k (fun n a => f n a + g n a)) ∧
    (∀ k f g, IsLogspaceComputableFn k f → IsLogspaceComputableFn k g →
      IsLogspaceComputableFn k (fun n a => f n a - g n a)) ∧
    (∀ k f g, IsLogspaceComputableFn k f → IsLogspaceComputableFn k g →
      IsLogspaceComputableFn k (fun n a => f n a * g n a)) ∧
    (∀ k f g, IsLogspaceComputableFn k f → IsLogspaceComputableFn k g →
      IsLogspaceComputableFn k (fun n a => if g n a = 0 then 0 else f n a / g n a)) ∧
    (∀ k f g, IsLogspaceComputableFn k f → IsLogspaceComputableFn k g →
      IsLogspaceComputableFn k (fun n a => if g n a = 0 then 0 else f n a % g n a)) ∧
    (∀ k f, IsLogspaceComputableFn k f →
      IsLogspaceComputableFn k (fun n a => Nat.log 2 (f n a))) ∧
    (∀ k cond f g, IsLogspaceComputableFn k cond → IsLogspaceComputableFn k f →
      IsLogspaceComputableFn k g →
      IsLogspaceComputableFn k (fun n a => if cond n a = 0 then g n a else f n a)) ∧
    (∀ k bound step, IsLogspaceComputableFn k bound → IsLogspaceComputableFn (k + 2) step →
      (∀ K : ℕ, ∃ Kacc : ℕ, ∀ (n : ℕ) (a : Fin k → ℕ), (∀ j, a j < (n + 2) ^ K) →
        ∀ i ≤ bound n a,
          Nat.rec 0 (fun m acc => step n (Fin.snoc (Fin.snoc a m) acc)) i < (n + 2) ^ Kacc) →
      IsLogspaceComputableFn k (fun n a =>
        Nat.rec 0 (fun i acc => step n (Fin.snoc (Fin.snoc a i) acc)) (bound n a))) := by
  refine ⟨lp_constFn, lp_projFn, lp_nFn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, lp_natRec⟩
  · intro k f g hf hg
    have h := isLogspaceComputableFn_compVec 2 k (fun _ a => a 0 + a 1) lp_addBase
      (fun j => if j.1 = 0 then f else g) (fun j => by fin_cases j <;> simpa using ‹_›)
    simpa [show (fun n a => (if (0 : Fin 2).1 = 0 then f else g) n a +
        (if (1 : Fin 2).1 = 0 then f else g) n a) = (fun n a => f n a + g n a) from rfl] using h
  · intro k f g hf hg
    have h := isLogspaceComputableFn_compVec 2 k (fun _ a => a 0 - a 1) lp_subBase
      (fun j => if j.1 = 0 then f else g) (fun j => by fin_cases j <;> simpa using ‹_›)
    simpa [show (fun n a => (if (0 : Fin 2).1 = 0 then f else g) n a -
        (if (1 : Fin 2).1 = 0 then f else g) n a) = (fun n a => f n a - g n a) from rfl] using h
  · intro k f g hf hg
    have h := isLogspaceComputableFn_compVec 2 k (fun _ a => a 0 * a 1) lp_mulBase
      (fun j => if j.1 = 0 then f else g) (fun j => by fin_cases j <;> simpa using ‹_›)
    simpa [show (fun n a => (if (0 : Fin 2).1 = 0 then f else g) n a *
        (if (1 : Fin 2).1 = 0 then f else g) n a) = (fun n a => f n a * g n a) from rfl] using h
  · intro k f g hf hg
    have h := isLogspaceComputableFn_compVec 2 k
      (fun _ a => if a 1 = 0 then 0 else a 0 / a 1) (lp_divModBase false)
      (fun j => if j.1 = 0 then f else g) (fun j => by fin_cases j <;> simpa using ‹_›)
    simpa using h
  · intro k f g hf hg
    have h := isLogspaceComputableFn_compVec 2 k
      (fun _ a => if a 1 = 0 then 0 else a 0 % a 1) (lp_divModBase true)
      (fun j => if j.1 = 0 then f else g) (fun j => by fin_cases j <;> simpa using ‹_›)
    simpa using h
  · intro k f hf
    have h := isLogspaceComputableFn_compVec 1 k (fun _ a => Nat.log 2 (a 0)) lp_logBase
      (fun _ => f) (fun _ => hf)
    simpa using h
  · intro k cond f g hc hf hg
    have h := isLogspaceComputableFn_compVec 3 k
      (fun _ a => if a 0 = 0 then a 2 else a 1) lp_iteBase
      (fun j => if j.1 = 0 then cond else if j.1 = 1 then f else g)
      (fun j => by fin_cases j <;> simpa using ‹_›)
    simpa [show (fun n a =>
        if (if (0 : Fin 3).1 = 0 then cond else if (0 : Fin 3).1 = 1 then f else g) n a = 0
        then (if (2 : Fin 3).1 = 0 then cond else if (2 : Fin 3).1 = 1 then f else g) n a
        else (if (1 : Fin 3).1 = 0 then cond else if (1 : Fin 3).1 = 1 then f else g) n a) =
      (fun n a => if cond n a = 0 then g n a else f n a) from rfl] using h

private lemma isLogspaceComputableFn_comp1 {k : ℕ}
    (g : ℕ → (Fin 1 → ℕ) → ℕ) (f : ℕ → (Fin k → ℕ) → ℕ)
    (hg : IsLogspaceComputableFn 1 g) (hf : IsLogspaceComputableFn k f) :
    IsLogspaceComputableFn k (fun n a => g n ![f n a]) := by
  have h := isLogspaceComputableFn_compVec 1 k g hg (fun _ => f) (fun _ => hf)
  have heq : (fun n a => g n ![f n a]) = fun n a => g n (fun _ => f n a) := by
    funext n a; congr 1; funext j; fin_cases j; rfl
  rwa [heq]

private lemma isLogspaceComputableFn_comp2 {k : ℕ}
    (g : ℕ → (Fin 2 → ℕ) → ℕ) (f0 f1 : ℕ → (Fin k → ℕ) → ℕ)
    (hg : IsLogspaceComputableFn 2 g)
    (hf0 : IsLogspaceComputableFn k f0) (hf1 : IsLogspaceComputableFn k f1) :
    IsLogspaceComputableFn k (fun n a => g n ![f0 n a, f1 n a]) := by
  have h := isLogspaceComputableFn_compVec 2 k g hg
    (fun j => if j.1 = 0 then f0 else f1)
    (fun j => by fin_cases j <;> simpa using ‹_›)
  have heq : (fun n a => g n ![f0 n a, f1 n a]) =
      fun n a => g n (fun j => (if j.1 = 0 then f0 else f1) n a) := by
    funext n a; congr 1; funext j; fin_cases j <;> rfl
  rwa [heq]

private lemma isLogspaceComputableFn_comp3 {k : ℕ}
    (g : ℕ → (Fin 3 → ℕ) → ℕ) (f0 f1 f2 : ℕ → (Fin k → ℕ) → ℕ)
    (hg : IsLogspaceComputableFn 3 g)
    (hf0 : IsLogspaceComputableFn k f0) (hf1 : IsLogspaceComputableFn k f1)
    (hf2 : IsLogspaceComputableFn k f2) :
    IsLogspaceComputableFn k (fun n a => g n ![f0 n a, f1 n a, f2 n a]) := by
  have h := isLogspaceComputableFn_compVec 3 k g hg
    (fun j => if j.1 = 0 then f0 else if j.1 = 1 then f1 else f2)
    (fun j => by fin_cases j <;> simpa using ‹_›)
  have heq : (fun n a => g n ![f0 n a, f1 n a, f2 n a]) =
      fun n a => g n (fun j => (if j.1 = 0 then f0 else if j.1 = 1 then f1 else f2) n a) := by
    funext n a; congr 1; funext j; fin_cases j <;> rfl
  rwa [heq]

lemma registerComputable_ifLt {k : ℕ}
    (lhs rhs fTrue fFalse : ℕ → (Fin k → ℕ) → ℕ)
    (hl : IsLogspaceComputableFn k lhs) (hr : IsLogspaceComputableFn k rhs)
    (hT : IsLogspaceComputableFn k fTrue) (hF : IsLogspaceComputableFn k fFalse) :
    IsLogspaceComputableFn k (fun n a => if lhs n a < rhs n a then fTrue n a else fFalse n a) := by
  have hsub := isLogspaceComputableFn_closure.2.2.2.2.1 k rhs lhs hr hl
  have hite := isLogspaceComputableFn_closure.2.2.2.2.2.2.2.2.2.1 k
    (fun n a => rhs n a - lhs n a) fTrue fFalse hsub hT hF
  have heq : (fun n a => if lhs n a < rhs n a then fTrue n a else fFalse n a) =
      fun n a => if rhs n a - lhs n a = 0 then fFalse n a else fTrue n a := by
    funext n a
    by_cases h : lhs n a < rhs n a
    · have : rhs n a - lhs n a ≠ 0 := by omega
      simp [h, this]
    · have : rhs n a - lhs n a = 0 := by omega
      simp [h, this]
  rwa [heq]

lemma registerComputable_ifLe {k : ℕ}
    (lhs rhs fTrue fFalse : ℕ → (Fin k → ℕ) → ℕ)
    (hl : IsLogspaceComputableFn k lhs) (hr : IsLogspaceComputableFn k rhs)
    (hT : IsLogspaceComputableFn k fTrue) (hF : IsLogspaceComputableFn k fFalse) :
    IsLogspaceComputableFn k (fun n a => if lhs n a ≤ rhs n a then fTrue n a else fFalse n a) := by
  have hite := registerComputable_ifLt rhs lhs fFalse fTrue hr hl hF hT
  have heq : (fun n a => if lhs n a ≤ rhs n a then fTrue n a else fFalse n a) =
      fun n a => if rhs n a < lhs n a then fFalse n a else fTrue n a := by
    funext n a; by_cases h : lhs n a ≤ rhs n a <;> simp [h, show rhs n a < lhs n a ↔ ¬lhs n a ≤ rhs n a from not_le.symm]
  rwa [heq]

lemma registerComputable_ifEq {k : ℕ}
    (lhs rhs fTrue fFalse : ℕ → (Fin k → ℕ) → ℕ)
    (hl : IsLogspaceComputableFn k lhs) (hr : IsLogspaceComputableFn k rhs)
    (hT : IsLogspaceComputableFn k fTrue) (hF : IsLogspaceComputableFn k fFalse) :
    IsLogspaceComputableFn k (fun n a => if lhs n a = rhs n a then fTrue n a else fFalse n a) := by
  have h1 := registerComputable_ifLe rhs lhs fTrue fFalse hr hl hT hF
  have h2 := registerComputable_ifLe lhs rhs (fun n a => if rhs n a ≤ lhs n a then fTrue n a else fFalse n a) fFalse hl hr h1 hF
  have heq : (fun n a => if lhs n a = rhs n a then fTrue n a else fFalse n a) =
      fun n a => if lhs n a ≤ rhs n a then (if rhs n a ≤ lhs n a then fTrue n a else fFalse n a) else fFalse n a := by
    funext n a; by_cases h1 : lhs n a ≤ rhs n a <;> by_cases h2 : rhs n a ≤ lhs n a <;>
      simp [h1, h2, show lhs n a = rhs n a ↔ lhs n a ≤ rhs n a ∧ rhs n a ≤ lhs n a from le_antisymm_iff]
  rwa [heq]

lemma isLogspaceComputableFn_max {k : ℕ}
    (f g : ℕ → (Fin k → ℕ) → ℕ)
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k (fun n a => max (f n a) (g n a)) := by
  have h := registerComputable_ifLe f g g f hf hg hg hf
  have heq : (fun n a => max (f n a) (g n a)) = fun n a => if f n a ≤ g n a then g n a else f n a := by
    funext n a; simp [max_def]
  rwa [heq]

private lemma isLogspaceComputableFn_min {k : ℕ}
    (f g : ℕ → (Fin k → ℕ) → ℕ)
    (hf : IsLogspaceComputableFn k f) (hg : IsLogspaceComputableFn k g) :
    IsLogspaceComputableFn k (fun n a => min (f n a) (g n a)) := by
  have h := registerComputable_ifLe f g f g hf hg hf hg
  have heq : (fun n a => min (f n a) (g n a)) = fun n a => if f n a ≤ g n a then f n a else g n a := by
    funext n a; simp [min_def]
  rwa [heq]

end LogspaceProgAndCombinators

end RealCorankOneMonoids
