module

public import RealCorankOneMonoids.NC2CircuitCombinators

@[expose] public section

set_option autoImplicit false

open scoped Matrix

namespace RealCorankOneMonoids

section BinaryRatEncodingAndHeaderWrapper

/-- Fixed-width `w`-bit little-endian binary encoding of `x : ℕ`. -/
def encodeNatBits (w x : ℕ) : List Bool :=
  (List.range w).map fun i => decide ((x / 2 ^ i) % 2 = 1)

/-- Decode a little-endian bitlist into `ℕ`. -/
def decodeNatBits (bits : List Bool) : ℕ :=
  (bits.zipIdx).foldl (fun acc (b, i) => if b then acc + 2 ^ i else acc) 0

/-- Header encoding `(d, m, B)` in prefix-free binary (`O(log d + log m + log B)` bits). -/
def encodeHeader (d m B : ℕ) : List Bool :=
  encodeNatPF d ++ encodeNatPF m ++ encodeNatPF B

/-- Bounded rational entry condition: `|num| < 2^B` and `1 ≤ den < 2^B`. -/
def IsBoundedRat (B : ℕ) (q : ℚ) : Prop :=
  q.num.natAbs < 2 ^ B ∧ q.den < 2 ^ B

/-- Standard binary encoding of one rational number `q` (`1 + 2 * B` bits: sign, `|num|`, `den`). -/
def encodeRatEntry (B : ℕ) (q : ℚ) : List Bool :=
  [decide (q.num < 0)] ++ encodeNatBits B q.num.natAbs ++ encodeNatBits B q.den

/-- Standard binary payload encoding of `m` rational `d × d` matrices (`m * d * d * (2 * B + 1)` bits). -/
def encodePayload (d m B : ℕ) (P : Fin m → Matrix (Fin d) (Fin d) ℚ) : List Bool :=
  (List.finRange m).flatMap fun i =>
    (List.finRange d).flatMap fun r =>
      (List.finRange d).flatMap fun c =>
        encodeRatEntry B (P i r c)

/-- Complete standard binary encoding of `(d, m, B, P)` (header + payload). -/
def encodeRatInput (d m B : ℕ) (P : Fin m → Matrix (Fin d) (Fin d) ℚ) : List Bool :=
  encodeHeader d m B ++ encodePayload d m B P

/-- Exact bit-length of `encodeRatInput d m B P`. -/
def encLen (d m B : ℕ) : ℕ :=
  (encodeHeader d m B).length + m * d * d * (2 * B + 1)

@[simp] lemma encLen_eq (d m B : ℕ) :
    encLen d m B = (encodeHeader d m B).length + m * d * d * (2 * B + 1) := rfl

/-- Output bit width for `optRankAndWord` on input bit-length `N`:
`s` (`w` bits), `len` (`w` bits), and `N` slots of `w` bits for indices (`w = Nat.log 2 (N + 2) + 1`). -/
def optOutputBits (N : ℕ) : ℕ :=
  (2 + N) * (Nat.log 2 (N + 2) + 1)

/-- Decode `(s, wordIndices)` from `optOutputBits N` output bits. -/
def decodeOptOutput (N : ℕ) (bits : Fin (optOutputBits N) → Bool) : ℕ × List ℕ :=
  let w := Nat.log 2 (N + 2) + 1
  let slice (slot : ℕ) : ℕ :=
    decodeNatBits ((List.range w).map fun b =>
      if h : slot * w + b < optOutputBits N then bits ⟨slot * w + b, h⟩ else false)
  let s := slice 0
  let len := slice 1
  let word := (List.range (min len N)).map fun k => slice (2 + k)
  (s, word)

/-- Enumerate all `(d, m, B)` triples with `1 ≤ d, m, B ≤ N` and `encLen d m B = N`. -/
def matchingTriples (N : ℕ) : List { t : ℕ × ℕ × ℕ // encLen t.1 t.2.1 t.2.2 = N } :=
  (List.range N).flatMap fun d0 =>
    (List.range N).flatMap fun m0 =>
      (List.range N).filterMap fun B0 =>
        let d := d0 + 1; let m := m0 + 1; let B := B0 + 1
        if h : encLen d m B = N then some ⟨(d, m, B), h⟩ else none

/-- Header-matching + masked-payload branch circuit for a single `(d, m, B)` schema with
`encLen d m B = N`. -/
def headerGuardedBranch (N d m B : ℕ) (S : ℕ → ℕ → ℕ → ℕ → BoolCircuit)
    (hIn : (S N d m B).numInputs = m * d * d * (2 * B + 1)) (outLen : ℕ)
    (hOut : (S N d m B).numOutputs = outLen) (hEq : encLen d m B = N) : BoolCircuit :=
  let hdr := encodeHeader d m B
  let hLen := hdr.length
  have hhLen : hLen ≤ N := by
    dsimp only [hLen, hdr]; rw [← hEq, encLen_eq]; exact Nat.le_add_right _ _
  let xnorChecks : BoolCircuit :=
    shareParArrayCircuit N 1 hLen
      (fun i =>
        let expected := hdr[i.1]'i.2
        let wire1 := wirePermCircuit N 1 (fun _ => ⟨i.1, lt_of_lt_of_le i.2 hhLen⟩)
        if expected then wire1
        else composeCircuit wire1 (bitwiseNotCircuit 1)
          (fun j => Sum.inr ⟨j.1, Nat.lt_of_lt_of_eq j.2 (bitwiseNotCircuit_numInputs 1)⟩))
      (fun i => by dsimp only; split_ifs <;> rfl)
      (fun i => by dsimp only; split_ifs <;> rfl)
  let hdrMatch : BoolCircuit :=
    composeCircuit xnorChecks (balancedBoolTreeCircuit hLen false)
      (fun i => Sum.inr ⟨i.1, by
        dsimp only [xnorChecks]
        rw [shareParArrayCircuit_numOutputs, mul_one]
        exact Nat.lt_of_lt_of_eq i.2 (balancedBoolTreeCircuit_numInputs hLen false)⟩)
  let runS : BoolCircuit :=
    composeCircuit hdrMatch (S N d m B) (fun i =>
      Sum.inl ⟨hLen + i.1, by
        have hi : i.1 < m * d * d * (2 * B + 1) := Nat.lt_of_lt_of_eq i.2 hIn
        have hN : N = hLen + m * d * d * (2 * B + 1) :=
          hEq.symm.trans (encLen_eq d m B)
        change hLen + i.1 < N
        omega⟩)
  let fanHdr : BoolCircuit :=
    composeCircuit hdrMatch (wirePermCircuit 1 outLen (fun _ => ⟨0, by decide⟩))
      (fun _ => Sum.inr ⟨0, by
        dsimp only [hdrMatch]
        rw [composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs]
        exact Nat.zero_lt_one⟩)
  let combined : BoolCircuit :=
    shareParCircuit runS fanHdr
      ((composeCircuit_numInputs hdrMatch _ _).trans (composeCircuit_numInputs hdrMatch _ _).symm)
  composeCircuit combined (bitwiseOpCircuit outLen true) (fun i =>
    Sum.inr ⟨i.1, by
      have hi : i.1 < 2 * outLen := Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs outLen true)
      dsimp only [combined, runS, fanHdr]
      rw [shareParCircuit_numOutputs, composeCircuit_numOutputs, composeCircuit_numOutputs,
        hOut, wirePermCircuit_numOutputs]
      omega⟩)

@[simp] lemma headerGuardedBranch_numInputs (N d m B : ℕ) (S : ℕ → ℕ → ℕ → ℕ → BoolCircuit)
    (hIn : (S N d m B).numInputs = m * d * d * (2 * B + 1)) (outLen : ℕ)
    (hOut : (S N d m B).numOutputs = outLen) (hEq : encLen d m B = N) :
    (headerGuardedBranch N d m B S hIn outLen hOut hEq).numInputs = N := rfl

@[simp] lemma headerGuardedBranch_numOutputs (N d m B : ℕ) (S : ℕ → ℕ → ℕ → ℕ → BoolCircuit)
    (hIn : (S N d m B).numInputs = m * d * d * (2 * B + 1)) (outLen : ℕ)
    (hOut : (S N d m B).numOutputs = outLen) (hEq : encLen d m B = N) :
    (headerGuardedBranch N d m B S hIn outLen hOut hEq).numOutputs = outLen := rfl

/-- Uniform `N`-indexed wrapper multiplexing all valid `(d, m, B)` schemas whose standard
binary encoding length equals `N`. -/
def wrapByHeaderCore (outLen : ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → BoolCircuit)
    (hIn : ∀ N d m B, (S N d m B).numInputs = m * d * d * (2 * B + 1))
    (hOut : ∀ N d m B, (S N d m B).numOutputs = outLen N) (N : ℕ) :
    { C : BoolCircuit // C.numInputs = N ∧ C.numOutputs = outLen N } :=
  let branches := matchingTriples N
  if hK : branches.length = 0 then
    ⟨constCircuit N (outLen N) (fun _ => false), rfl, rfl⟩
  else
    let K := branches.length
    have hKpos : 0 < K := Nat.pos_of_ne_zero hK
    let parBranches := shareParArrayCircuit N (outLen N) K
      (fun k =>
        let t := branches[k.1]'k.2
        headerGuardedBranch N t.1.1 t.1.2.1 t.1.2.2 S (hIn N _ _ _) (outLen N) (hOut N _ _ _) t.2)
      (fun k => headerGuardedBranch_numInputs N _ _ _ S (hIn N _ _ _) (outLen N) (hOut N _ _ _) _)
      (fun k => headerGuardedBranch_numOutputs N _ _ _ S (hIn N _ _ _) (outLen N) (hOut N _ _ _) _)
    let orLayer := parReplicateCircuit (outLen N) (balancedBoolTreeCircuit K true)
    let comp := composeCircuit parBranches orLayer fun i =>
      let o := i.1 / K
      let k := i.1 % K
      have hi : i.1 < outLen N * K := by
        simpa only [orLayer, parReplicateCircuit_numInputs, balancedBoolTreeCircuit_numInputs] using i.2
      have ho : o < outLen N := Nat.div_lt_of_lt_mul (by rw [mul_comm] at hi; exact hi)
      have hk : k < K := Nat.mod_lt i.1 hKpos
      Sum.inr ⟨k * outLen N + o, by
        dsimp only [parBranches]; rw [shareParArrayCircuit_numOutputs]
        have hle1 : (k + 1) * outLen N ≤ K * outLen N := Nat.mul_le_mul_right (outLen N) hk
        nlinarith⟩
    ⟨comp, by dsimp only [comp, parBranches]; rw [composeCircuit_numInputs, shareParArrayCircuit_numInputs], by
      dsimp only [comp, orLayer]
      rw [composeCircuit_numOutputs, parReplicateCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs, mul_one]⟩

def wrapByHeader (outLen : ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → BoolCircuit)
    (hIn : ∀ N d m B, (S N d m B).numInputs = m * d * d * (2 * B + 1))
    (hOut : ∀ N d m B, (S N d m B).numOutputs = outLen N) (N : ℕ) : BoolCircuit :=
  let core := wrapByHeaderCore outLen S hIn hOut N
  { numInputs := N
    numGates := core.1.numGates
    numOutputs := outLen N
    gate := fun g => match core.1.gate g with
      | .const b => .const b
      | .input i => .input ⟨i.1, Nat.lt_of_lt_of_eq i.2 core.2.1⟩
      | .not c => .not c
      | .and c₁ c₂ => .and c₁ c₂
      | .or c₁ c₂ => .or c₁ c₂
    outputGate := fun o => core.1.outputGate ⟨o.1, Nat.lt_of_lt_of_eq o.2 core.2.2.symm⟩
    depth := core.1.depth
    acyclic := fun g => by
      have ha := core.1.acyclic g
      cases hg : core.1.gate g <;> simp only [hg, GateOp.Acyclic] at ha ⊢ <;> exact ha }


@[simp] lemma wrapByHeader_numInputs (outLen : ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → BoolCircuit)
    (hIn : ∀ N d m B, (S N d m B).numInputs = m * d * d * (2 * B + 1))
    (hOut : ∀ N d m B, (S N d m B).numOutputs = outLen N) (N : ℕ) :
    (wrapByHeader outLen S hIn hOut N).numInputs = N := rfl

@[simp] lemma wrapByHeader_numOutputs (outLen : ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → BoolCircuit)
    (hIn : ∀ N d m B, (S N d m B).numInputs = m * d * d * (2 * B + 1))
    (hOut : ∀ N d m B, (S N d m B).numOutputs = outLen N) (N : ℕ) :
    (wrapByHeader outLen S hIn hOut N).numOutputs = outLen N := rfl

/-- Standard binary input length and round-trip invariants:
`(encodeRatInput d m B P).length = encLen d m B`, `d, m, B ≤ encLen d m B` for `1 ≤ d, m, B`,
and `encodeHeader` is prefix-free (`wrapByHeader` activates only the unique matching triple).
*Proof hint*: Induction on `encodeNatBits` and `encodeNatPF_prefix_inj`. -/
lemma encodeRatInput_length_and_bounds (d m B : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B)
    (P : Fin m → Matrix (Fin d) (Fin d) ℚ) :
    (encodeRatInput d m B P).length = encLen d m B ∧
    d ≤ encLen d m B ∧ m ≤ encLen d m B ∧ B ≤ encLen d m B ∧
    ∀ d' m' B' (pay pay' : List Bool),
      encodeHeader d m B ++ pay = encodeHeader d' m' B' ++ pay' →
      d = d' ∧ m = m' ∧ B = B' ∧ pay = pay' := by
  have hbits_len : ∀ w x, (encodeNatBits w x).length = w := fun w x => by
    simp [encodeNatBits]
  have hrat_len : ∀ q, (encodeRatEntry B q).length = 2 * B + 1 := fun q => by
    simp [encodeRatEntry, hbits_len]; ring
  have hflat : ∀ {α : Type} (l : List α) (f : α → List Bool) (k : ℕ),
      (∀ x ∈ l, (f x).length = k) → (l.flatMap f).length = l.length * k := by
    intro α l f k hf
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rw [hf x List.mem_cons_self, ih (fun y hy => hf y (List.mem_cons_of_mem x hy))]
      ring
  have hpay_len : (encodePayload d m B P).length = m * d * d * (2 * B + 1) := by
    unfold encodePayload
    rw [hflat _ _ (d * (d * (2 * B + 1))) (fun i _ => by
      rw [hflat _ _ (d * (2 * B + 1)) (fun r _ => by
        rw [hflat _ _ (2 * B + 1) (fun c _ => hrat_len (P i r c))]
        simp)]
      simp)]
    simp [mul_assoc]
  have hlen : (encodeRatInput d m B P).length = encLen d m B := by
    simp [encodeRatInput, encLen, hpay_len]
  have hd_le : d ≤ m * d * d * (2 * B + 1) := by
    calc d ≤ m * d := Nat.le_mul_of_pos_left d hm
      _ ≤ m * d * d := Nat.le_mul_of_pos_right _ hd
      _ ≤ m * d * d * (2 * B + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hm_le : m ≤ m * d * d * (2 * B + 1) := by
    calc m ≤ m * d := Nat.le_mul_of_pos_right m hd
      _ ≤ m * d * d := Nat.le_mul_of_pos_right _ hd
      _ ≤ m * d * d * (2 * B + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hB_le : B ≤ m * d * d * (2 * B + 1) := by
    have h1 : 0 < m * d * d := Nat.mul_pos (Nat.mul_pos hm hd) hd
    calc B ≤ 2 * B + 1 := by omega
      _ ≤ m * d * d * (2 * B + 1) := Nat.le_mul_of_pos_left _ h1
  refine ⟨hlen, le_trans hd_le (Nat.le_add_left _ _),
    le_trans hm_le (Nat.le_add_left _ _),
    le_trans hB_le (Nat.le_add_left _ _), ?_⟩
  intro d' m' B' pay pay' heq
  simp only [encodeHeader, List.append_assoc] at heq
  obtain ⟨rfl, heq1⟩ := encodeNatPF_prefix_inj heq
  obtain ⟨rfl, heq2⟩ := encodeNatPF_prefix_inj heq1
  obtain ⟨rfl, hpay⟩ := encodeNatPF_prefix_inj heq2
  exact ⟨rfl, rfl, rfl, hpay⟩


lemma hasParamDirectCircuitGen_compVec {k1 k2 : ℕ}
    (C : ℕ → (Fin k1 → ℕ) → BoolCircuit)
    (hC : HasParamDirectCircuitGen k1 C)
    (fs : Fin k1 → ℕ → (Fin k2 → ℕ) → ℕ)
    (hfs : ∀ j : Fin k1, IsLogspaceComputableFn k2 (fs j)) :
    HasParamDirectCircuitGen k2 (fun n p => C n (fun j => fs j n p)) := by
  let fs_w : Fin (k1 + 1) → ℕ → (Fin (k2 + 1) → ℕ) → ℕ :=
    Fin.snoc (fun j n a => fs j n (fun i => a i.castSucc)) (fun _ a => a (Fin.last k2))
  have hfs_w : ∀ j : Fin (k1 + 1), IsLogspaceComputableFn (k2 + 1) (fs_w j) := fun j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · dsimp [fs_w]; rw [Fin.snoc_last]; exact isLogspaceComputableFn_closure.2.1 (k2 + 1) (Fin.last k2)
    · dsimp [fs_w]; rw [Fin.snoc_castSucc]; exact isLogspaceComputableFn_weakenLast (hfs i)
  have hsnoc1 : ∀ n (a : Fin (k2 + 1) → ℕ),
      (fun i : Fin k1 => fs_w i.castSucc n a) = fun j => fs j n (fun i => a i.castSucc) := by
    intro n a; funext j; dsimp [fs_w]; rw [Fin.snoc_castSucc]
  have hsnoc2 : ∀ n (a : Fin (k2 + 1) → ℕ),
      fs_w (Fin.last k1) n a = a (Fin.last k2) := by
    intro n a; dsimp [fs_w]; rw [Fin.snoc_last]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isLogspaceComputableFn_compVec k1 k2 _ hC.numInputs_comp fs hfs
  · exact isLogspaceComputableFn_compVec k1 k2 _ hC.numGates_comp fs hfs
  · exact isLogspaceComputableFn_compVec k1 k2 _ hC.numOutputs_comp fs hfs
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (isLogspaceComputableFn_compVec (k1 + 1) (k2 + 1) _ hC.gateTag_comp fs_w hfs_w)
    dsimp only; rw [hsnoc1, hsnoc2]
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (isLogspaceComputableFn_compVec (k1 + 1) (k2 + 1) _ hC.gateArg1_comp fs_w hfs_w)
    dsimp only; rw [hsnoc1, hsnoc2]
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (isLogspaceComputableFn_compVec (k1 + 1) (k2 + 1) _ hC.gateArg2_comp fs_w hfs_w)
    dsimp only; rw [hsnoc1, hsnoc2]
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (isLogspaceComputableFn_compVec (k1 + 1) (k2 + 1) _ hC.depth_comp fs_w hfs_w)
    dsimp only; rw [hsnoc1, hsnoc2]
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (isLogspaceComputableFn_compVec (k1 + 1) (k2 + 1) _ hC.outputGate_comp fs_w hfs_w)
    dsimp only; rw [hsnoc1, hsnoc2]

lemma wirePermCircuit_hasParamDirectGen {k : ℕ}
    (ni no : ℕ → (Fin k → ℕ) → ℕ)
    (w : ∀ n p, Fin (no n p) → Fin (ni n p))
    (hni : IsLogspaceComputableFn k ni)
    (hno : IsLogspaceComputableFn k no)
    (hw : IsLogspaceComputableFn (k + 1) (fun n a =>
      let p : Fin k → ℕ := fun i => a i.castSucc
      let o := a (Fin.last k)
      if h : o < no n p then (w n p ⟨o, h⟩).1 else 0)) :
    HasParamDirectCircuitGen k (fun n p => wirePermCircuit (ni n p) (no n p) (w n p)) := by
  let cl := isLogspaceComputableFn_closure
  have hno_w := isLogspaceComputableFn_weakenLast hno
  have hg_w : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := cl.2.1 (k + 1) (Fin.last k)
  refine ⟨hni, hno, hno, ?_, hw, ?_, ?_, ?_⟩
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hg_w hno_w (cl.1 _ 1) (cl.1 _ 0))
    dsimp only [wirePermCircuit]
    by_cases h : a (Fin.last k) < no n fun i => a i.castSucc <;> simp [h, GateOp.tag]
  · refine isLogspaceComputableFn_congr (fun n a => by
      dsimp only [wirePermCircuit]
      by_cases h : a (Fin.last k) < no n fun i => a i.castSucc <;> simp [h, GateOp.arg2]) (cl.1 _ 0)
  · refine isLogspaceComputableFn_congr (fun n a => by
      dsimp only [wirePermCircuit]
      by_cases h : a (Fin.last k) < no n fun i => a i.castSucc <;> simp [h]) (cl.1 _ 0)
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hg_w hno_w hg_w (cl.1 _ 0))
    dsimp only [wirePermCircuit]
    by_cases h : a (Fin.last k) < no n fun i => a i.castSucc <;> simp [h]

lemma bitwiseNotCircuit_hasParamDirectGen {k : ℕ} (b : ℕ → (Fin k → ℕ) → ℕ)
    (hb : IsLogspaceComputableFn k b) :
    HasParamDirectCircuitGen k (fun n p => bitwiseNotCircuit (b n p)) := by
  let cl := isLogspaceComputableFn_closure
  have hb_w := isLogspaceComputableFn_weakenLast hb
  have h2b : IsLogspaceComputableFn k (fun n p => 2 * b n p) := cl.2.2.2.2.2.1 k _ b (cl.1 _ 2) hb
  have h2b_w := isLogspaceComputableFn_weakenLast h2b
  have hg_w : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := cl.2.1 (k + 1) (Fin.last k)
  refine ⟨hb, h2b, hb, ?_, ?_, ?_, ?_, ?_⟩
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hg_w h2b_w
        (registerComputable_ifLt _ _ _ _ hg_w hb_w (cl.1 _ 1) (cl.1 _ 2)) (cl.1 _ 0))
    dsimp only; by_cases h2 : a (Fin.last k) < 2 * b n fun i => a i.castSucc
    · have hg : a (Fin.last k) < (bitwiseNotCircuit (b n fun i => a i.castSucc)).numGates := h2
      rw [dif_pos hg, if_pos h2]; dsimp only [bitwiseNotCircuit]
      by_cases h1 : a (Fin.last k) < b n fun i => a i.castSucc
      · rw [dif_pos h1, if_pos h1]; rfl
      · rw [dif_neg h1, if_neg h1]; rfl
    · have hg : ¬ a (Fin.last k) < (bitwiseNotCircuit (b n fun i => a i.castSucc)).numGates := h2
      rw [dif_neg hg, if_neg h2]
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hg_w h2b_w
        (registerComputable_ifLt _ _ _ _ hg_w hb_w hg_w
          (cl.2.2.2.2.1 (k + 1) _ _ hg_w hb_w))
        (cl.1 _ 0))
    dsimp only; by_cases h2 : a (Fin.last k) < 2 * b n fun i => a i.castSucc
    · have hg : a (Fin.last k) < (bitwiseNotCircuit (b n fun i => a i.castSucc)).numGates := h2
      rw [dif_pos hg, if_pos h2]; dsimp only [bitwiseNotCircuit]
      by_cases h1 : a (Fin.last k) < b n fun i => a i.castSucc
      · rw [dif_pos h1, if_pos h1]; rfl
      · rw [dif_neg h1, if_neg h1]; rfl
    · have hg : ¬ a (Fin.last k) < (bitwiseNotCircuit (b n fun i => a i.castSucc)).numGates := h2
      rw [dif_neg hg, if_neg h2]
  · refine isLogspaceComputableFn_congr (fun n a => by
      dsimp only
      by_cases h2 : a (Fin.last k) < 2 * b n fun i => a i.castSucc
      · have hg : a (Fin.last k) < (bitwiseNotCircuit (b n fun i => a i.castSucc)).numGates := h2
        rw [dif_pos hg]; dsimp only [bitwiseNotCircuit]
        by_cases h1 : a (Fin.last k) < b n fun i => a i.castSucc
        · rw [dif_pos h1]; rfl
        · rw [dif_neg h1]; rfl
      · have hg : ¬ a (Fin.last k) < (bitwiseNotCircuit (b n fun i => a i.castSucc)).numGates := h2
        rw [dif_neg hg]) (cl.1 _ 0)
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hg_w h2b_w
        (registerComputable_ifLt _ _ _ _ hg_w hb_w (cl.1 _ 0) (cl.1 _ 1)) (cl.1 _ 0))
    dsimp only; by_cases h2 : a (Fin.last k) < 2 * b n fun i => a i.castSucc
    · have hg : a (Fin.last k) < (bitwiseNotCircuit (b n fun i => a i.castSucc)).numGates := h2
      rw [dif_pos hg, if_pos h2]; dsimp only [bitwiseNotCircuit]
    · have hg : ¬ a (Fin.last k) < (bitwiseNotCircuit (b n fun i => a i.castSucc)).numGates := h2
      rw [dif_neg hg, if_neg h2]
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hg_w hb_w
        (cl.2.2.2.1 (k + 1) _ _ hb_w hg_w) (cl.1 _ 0))
    dsimp only; by_cases ho : a (Fin.last k) < b n fun i => a i.castSucc
    · have ho' : a (Fin.last k) < (bitwiseNotCircuit (b n fun i => a i.castSucc)).numOutputs := ho
      rw [dif_pos ho', if_pos ho]; rfl
    · have ho' : ¬ a (Fin.last k) < (bitwiseNotCircuit (b n fun i => a i.castSucc)).numOutputs := ho
      rw [dif_neg ho', if_neg ho]

lemma bitwiseOpCircuit_hasParamDirectGen {k : ℕ} (b : ℕ → (Fin k → ℕ) → ℕ) (isAnd : Bool)
    (hb : IsLogspaceComputableFn k b) :
    HasParamDirectCircuitGen k (fun n p => bitwiseOpCircuit (b n p) isAnd) := by
  let cl := isLogspaceComputableFn_closure
  have hb_w := isLogspaceComputableFn_weakenLast hb
  have h2b : IsLogspaceComputableFn k (fun n p => 2 * b n p) := cl.2.2.2.2.2.1 k _ b (cl.1 _ 2) hb
  have h3b : IsLogspaceComputableFn k (fun n p => 3 * b n p) := cl.2.2.2.2.2.1 k _ b (cl.1 _ 3) hb
  have h2b_w := isLogspaceComputableFn_weakenLast h2b
  have h3b_w := isLogspaceComputableFn_weakenLast h3b
  have hg_w : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := cl.2.1 (k + 1) (Fin.last k)
  let tOp : ℕ := if isAnd then 3 else 4
  refine ⟨h2b, h3b, hb, ?_, ?_, ?_, ?_, ?_⟩
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hg_w h3b_w
        (registerComputable_ifLt _ _ _ _ hg_w h2b_w (cl.1 _ 1) (cl.1 _ tOp)) (cl.1 _ 0))
    dsimp only [tOp]; by_cases h3 : a (Fin.last k) < 3 * b n fun i => a i.castSucc
    · have hg : a (Fin.last k) < (bitwiseOpCircuit (b n fun i => a i.castSucc) isAnd).numGates := h3
      rw [dif_pos hg, if_pos h3]; dsimp only [bitwiseOpCircuit]
      by_cases h2 : a (Fin.last k) < 2 * b n fun i => a i.castSucc
      · rw [dif_pos h2, if_pos h2]; rfl
      · rw [dif_neg h2, if_neg h2]; cases isAnd <;> rfl
    · have hg : ¬ a (Fin.last k) < (bitwiseOpCircuit (b n fun i => a i.castSucc) isAnd).numGates := h3
      rw [dif_neg hg, if_neg h3]
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hg_w h3b_w
        (registerComputable_ifLt _ _ _ _ hg_w h2b_w hg_w
          (cl.2.2.2.2.1 (k + 1) _ _ hg_w h2b_w))
        (cl.1 _ 0))
    dsimp only; by_cases h3 : a (Fin.last k) < 3 * b n fun i => a i.castSucc
    · have hg : a (Fin.last k) < (bitwiseOpCircuit (b n fun i => a i.castSucc) isAnd).numGates := h3
      rw [dif_pos hg, if_pos h3]; dsimp only [bitwiseOpCircuit]
      by_cases h2 : a (Fin.last k) < 2 * b n fun i => a i.castSucc
      · rw [dif_pos h2, if_pos h2]; rfl
      · rw [dif_neg h2, if_neg h2]; cases isAnd <;> rfl
    · have hg : ¬ a (Fin.last k) < (bitwiseOpCircuit (b n fun i => a i.castSucc) isAnd).numGates := h3
      rw [dif_neg hg, if_neg h3]
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hg_w h3b_w
        (registerComputable_ifLt _ _ _ _ hg_w h2b_w (cl.1 _ 0)
          (cl.2.2.2.1 (k + 1) _ _ hb_w (cl.2.2.2.2.1 (k + 1) _ _ hg_w h2b_w)))
        (cl.1 _ 0))
    dsimp only; by_cases h3 : a (Fin.last k) < 3 * b n fun i => a i.castSucc
    · have hg : a (Fin.last k) < (bitwiseOpCircuit (b n fun i => a i.castSucc) isAnd).numGates := h3
      rw [dif_pos hg, if_pos h3]; dsimp only [bitwiseOpCircuit]
      by_cases h2 : a (Fin.last k) < 2 * b n fun i => a i.castSucc
      · rw [dif_pos h2, if_pos h2]; rfl
      · rw [dif_neg h2, if_neg h2]; cases isAnd <;> rfl
    · have hg : ¬ a (Fin.last k) < (bitwiseOpCircuit (b n fun i => a i.castSucc) isAnd).numGates := h3
      rw [dif_neg hg, if_neg h3]
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hg_w h3b_w
        (registerComputable_ifLt _ _ _ _ hg_w h2b_w (cl.1 _ 0) (cl.1 _ 1)) (cl.1 _ 0))
    dsimp only; by_cases h3 : a (Fin.last k) < 3 * b n fun i => a i.castSucc
    · have hg : a (Fin.last k) < (bitwiseOpCircuit (b n fun i => a i.castSucc) isAnd).numGates := h3
      rw [dif_pos hg, if_pos h3]; dsimp only [bitwiseOpCircuit]
    · have hg : ¬ a (Fin.last k) < (bitwiseOpCircuit (b n fun i => a i.castSucc) isAnd).numGates := h3
      rw [dif_neg hg, if_neg h3]
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hg_w hb_w
        (cl.2.2.2.1 (k + 1) _ _ h2b_w hg_w) (cl.1 _ 0))
    dsimp only; by_cases ho : a (Fin.last k) < b n fun i => a i.castSucc
    · have ho' : a (Fin.last k) < (bitwiseOpCircuit (b n fun i => a i.castSucc) isAnd).numOutputs := ho
      rw [dif_pos ho', if_pos ho]; rfl
    · have ho' : ¬ a (Fin.last k) < (bitwiseOpCircuit (b n fun i => a i.castSucc) isAnd).numOutputs := ho
      rw [dif_neg ho', if_neg ho]

lemma shareParCircuit_preserve_paramDirectGen {k : ℕ}
    (C₁ C₂ : ℕ → (Fin k → ℕ) → BoolCircuit)
    (h12 : ∀ n p, (C₁ n p).numInputs = (C₂ n p).numInputs)
    (h1 : HasParamDirectCircuitGen k C₁) (h2 : HasParamDirectCircuitGen k C₂) :
    HasParamDirectCircuitGen k (fun n p => shareParCircuit (C₁ n p) (C₂ n p) (h12 n p)) := by
  have hpar := parCircuit_preserve_paramDirectGen C₁ C₂ h1 h2
  have hc1_ni_w := isLogspaceComputableFn_weakenLast h1.numInputs_comp
  refine ⟨h1.numInputs_comp, hpar.numGates_comp, hpar.numOutputs_comp, ?_, ?_, ?_, hpar.depth_comp, hpar.outputGate_comp⟩
  · refine isLogspaceComputableFn_congr (fun n a => ?_) hpar.gateTag_comp
    dsimp only
    by_cases hg : a (Fin.last k) < (shareParCircuit (C₁ n fun i => a i.castSucc) (C₂ n fun i => a i.castSucc) (h12 n _)).numGates
    · have hg' : a (Fin.last k) < (parCircuit (C₁ n fun i => a i.castSucc) (C₂ n fun i => a i.castSucc)).numGates := hg
      rw [dif_pos hg, dif_pos hg']
      dsimp only [shareParCircuit]
      cases hgt : (parCircuit (C₁ n fun i => a i.castSucc) (C₂ n fun i => a i.castSucc)).gate ⟨a (Fin.last k), hg'⟩ <;>
        simp [GateOp.tag]
    · have hg' : ¬ a (Fin.last k) < (parCircuit (C₁ n fun i => a i.castSucc) (C₂ n fun i => a i.castSucc)).numGates := hg
      rw [dif_neg hg, dif_neg hg']
  · refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifEq _ _ _ _ hpar.gateTag_comp (isLogspaceComputableFn_closure.1 _ 1)
        (registerComputable_ifLt _ _ _ _ hpar.gateArg1_comp hc1_ni_w hpar.gateArg1_comp
          (isLogspaceComputableFn_closure.2.2.2.2.1 (k + 1) _ _ hpar.gateArg1_comp hc1_ni_w))
        hpar.gateArg1_comp)
    dsimp only
    by_cases hg : a (Fin.last k) < (shareParCircuit (C₁ n fun i => a i.castSucc) (C₂ n fun i => a i.castSucc) (h12 n _)).numGates
    · have hg' : a (Fin.last k) < (parCircuit (C₁ n fun i => a i.castSucc) (C₂ n fun i => a i.castSucc)).numGates := hg
      simp only [hg, hg', ↓reduceDIte]
      dsimp only [shareParCircuit]
      cases hgt : (parCircuit (C₁ n fun i => a i.castSucc) (C₂ n fun i => a i.castSucc)).gate ⟨a (Fin.last k), hg'⟩ with
      | const _ => simp [GateOp.tag, GateOp.arg1]
      | input i =>
        simp only [GateOp.tag, GateOp.arg1, ↓reduceIte]
        by_cases hi : i.1 < (C₁ n fun i => a i.castSucc).numInputs <;> simp [hi]
      | not _ => simp [GateOp.tag, GateOp.arg1]
      | and _ _ => simp [GateOp.tag, GateOp.arg1]
      | or _ _ => simp [GateOp.tag, GateOp.arg1]
    · have hg' : ¬ a (Fin.last k) < (parCircuit (C₁ n fun i => a i.castSucc) (C₂ n fun i => a i.castSucc)).numGates := hg
      simp only [hg, hg', ↓reduceDIte]; simp
  · refine isLogspaceComputableFn_congr (fun n a => ?_) hpar.gateArg2_comp
    dsimp only
    by_cases hg : a (Fin.last k) < (shareParCircuit (C₁ n fun i => a i.castSucc) (C₂ n fun i => a i.castSucc) (h12 n _)).numGates
    · have hg' : a (Fin.last k) < (parCircuit (C₁ n fun i => a i.castSucc) (C₂ n fun i => a i.castSucc)).numGates := hg
      rw [dif_pos hg, dif_pos hg']
      dsimp only [shareParCircuit]
      cases hgt : (parCircuit (C₁ n fun i => a i.castSucc) (C₂ n fun i => a i.castSucc)).gate ⟨a (Fin.last k), hg'⟩ <;>
        simp [GateOp.arg2]
    · have hg' : ¬ a (Fin.last k) < (parCircuit (C₁ n fun i => a i.castSucc) (C₂ n fun i => a i.castSucc)).numGates := hg
      rw [dif_neg hg, dif_neg hg']

private lemma dite_BoolCircuit_gateTag {P : Prop} [Decidable P] (t : P → BoolCircuit)
    (e : ¬ P → BoolCircuit) (h : ¬ P) (g : ℕ)
    (hg : g < (if hp : P then t hp else e hp).numGates) :
    ((if hp : P then t hp else e hp).gate ⟨g, hg⟩).tag =
      ((e h).gate ⟨g, by simpa [dif_neg h] using hg⟩).tag := by
  suffices ∀ (c : BoolCircuit) (hc : c = e h) (hg1 : g < c.numGates),
      (c.gate ⟨g, hg1⟩).tag = ((e h).gate ⟨g, hc ▸ hg1⟩).tag from this _ (dif_neg h) hg
  intro c hc hg1; subst hc; rfl

private lemma dite_BoolCircuit_gateArg1 {P : Prop} [Decidable P] (t : P → BoolCircuit)
    (e : ¬ P → BoolCircuit) (h : ¬ P) (g : ℕ)
    (hg : g < (if hp : P then t hp else e hp).numGates) :
    ((if hp : P then t hp else e hp).gate ⟨g, hg⟩).arg1 =
      ((e h).gate ⟨g, by simpa [dif_neg h] using hg⟩).arg1 := by
  suffices ∀ (c : BoolCircuit) (hc : c = e h) (hg1 : g < c.numGates),
      (c.gate ⟨g, hg1⟩).arg1 = ((e h).gate ⟨g, hc ▸ hg1⟩).arg1 from this _ (dif_neg h) hg
  intro c hc hg1; subst hc; rfl

private lemma dite_BoolCircuit_gateArg2 {P : Prop} [Decidable P] (t : P → BoolCircuit)
    (e : ¬ P → BoolCircuit) (h : ¬ P) (g : ℕ)
    (hg : g < (if hp : P then t hp else e hp).numGates) :
    ((if hp : P then t hp else e hp).gate ⟨g, hg⟩).arg2 =
      ((e h).gate ⟨g, by simpa [dif_neg h] using hg⟩).arg2 := by
  suffices ∀ (c : BoolCircuit) (hc : c = e h) (hg1 : g < c.numGates),
      (c.gate ⟨g, hg1⟩).arg2 = ((e h).gate ⟨g, hc ▸ hg1⟩).arg2 from this _ (dif_neg h) hg
  intro c hc hg1; subst hc; rfl

private lemma completeBinaryTreeCircuit_gateTag_val (L : ℕ) (isOr : Bool) (g : ℕ)
    (hg : g < (completeBinaryTreeCircuit L isOr).numGates) :
    ((completeBinaryTreeCircuit L isOr).gate ⟨g, hg⟩).tag =
      if L = 0 then 1 else if g + 1 < 2 ^ L then (if isOr then 4 else 3) else 1 := by
  cases L with
  | zero => simp [completeBinaryTreeCircuit, wirePermCircuit, GateOp.tag]
  | succ L' =>
    have hne : L' + 1 ≠ 0 := Nat.succ_ne_zero L'
    rw [if_neg hne]
    revert hg; dsimp only [completeBinaryTreeCircuit]; intro hg
    rw [dite_BoolCircuit_gateTag _ _ hne]; dsimp only
    by_cases h : g + 1 < 2 ^ (L' + 1)
    · rw [dif_pos h, if_pos h]; cases isOr <;> rfl
    · rw [dif_neg h, if_neg h]; rfl

private lemma completeBinaryTreeCircuit_gateArg1_val (L : ℕ) (isOr : Bool) (g : ℕ)
    (hg : g < (completeBinaryTreeCircuit L isOr).numGates) :
    ((completeBinaryTreeCircuit L isOr).gate ⟨g, hg⟩).arg1 =
      if L = 0 then 0 else if g + 1 < 2 ^ L then 2 * g + 1 else g + 1 - 2 ^ L := by
  cases L with
  | zero =>
    have hg0 : g = 0 := by
      have h1 : g < 1 := by simpa [completeBinaryTreeCircuit, wirePermCircuit] using hg
      omega
    subst hg0; simp [completeBinaryTreeCircuit, wirePermCircuit, GateOp.arg1]
  | succ L' =>
    have hne : L' + 1 ≠ 0 := Nat.succ_ne_zero L'
    rw [if_neg hne]
    revert hg; dsimp only [completeBinaryTreeCircuit]; intro hg
    rw [dite_BoolCircuit_gateArg1 _ _ hne]; dsimp only
    by_cases h : g + 1 < 2 ^ (L' + 1)
    · rw [dif_pos h, if_pos h]; cases isOr <;> rfl
    · rw [dif_neg h, if_neg h]; rfl

private lemma completeBinaryTreeCircuit_gateArg2_val (L : ℕ) (isOr : Bool) (g : ℕ)
    (hg : g < (completeBinaryTreeCircuit L isOr).numGates) :
    ((completeBinaryTreeCircuit L isOr).gate ⟨g, hg⟩).arg2 =
      if L = 0 then 0 else if g + 1 < 2 ^ L then 2 * g + 2 else 0 := by
  cases L with
  | zero => simp [completeBinaryTreeCircuit, wirePermCircuit, GateOp.arg2]
  | succ L' =>
    have hne : L' + 1 ≠ 0 := Nat.succ_ne_zero L'
    rw [if_neg hne]
    revert hg; dsimp only [completeBinaryTreeCircuit]; intro hg
    rw [dite_BoolCircuit_gateArg2 _ _ hne]; dsimp only
    by_cases h : g + 1 < 2 ^ (L' + 1)
    · rw [dif_pos h, if_pos h]; cases isOr <;> rfl
    · rw [dif_neg h, if_neg h]; rfl

private lemma completeBinaryTreeCircuit_depth_val (L : ℕ) (isOr : Bool) (g : ℕ)
    (hg : g < (completeBinaryTreeCircuit L isOr).numGates) :
    (completeBinaryTreeCircuit L isOr).depth ⟨g, hg⟩ =
      if L = 0 then 0 else L - Nat.log 2 (g + 1) := by
  cases L with
  | zero => simp [completeBinaryTreeCircuit, wirePermCircuit]
  | succ L' => simp [completeBinaryTreeCircuit]

private lemma completeBinaryTreeCircuit_outputGate_val (L : ℕ) (isOr : Bool) (o : ℕ)
    (ho : o < (completeBinaryTreeCircuit L isOr).numOutputs) :
    ((completeBinaryTreeCircuit L isOr).outputGate ⟨o, ho⟩).1 = 0 := by
  cases L with
  | zero =>
    have ho0 : o = 0 := by
      have h1 : o < 1 := by simpa [completeBinaryTreeCircuit_numOutputs] using ho
      omega
    subst ho0; simp [completeBinaryTreeCircuit, wirePermCircuit]
  | succ L' => simp [completeBinaryTreeCircuit]

lemma completeBinaryTreeCircuit_hasParamDirectGen {k : ℕ}
    (L : ℕ → (Fin k → ℕ) → ℕ) (isOr : Bool)
    (hL : IsLogspaceComputableFn k L)
    (hpowL : IsLogspaceComputableFn k (fun n p => 2 ^ L n p)) :
    HasParamDirectCircuitGen k (fun n p => completeBinaryTreeCircuit (L n p) isOr) := by
  let cl := isLogspaceComputableFn_closure
  have hpowL_w := isLogspaceComputableFn_weakenLast hpowL
  have hL_w := isLogspaceComputableFn_weakenLast hL
  let L_w : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => L n (fun i => a i.castSucc)
  have hg_w : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := cl.2.1 (k + 1) (Fin.last k)
  let ngNZ : ℕ → (Fin k → ℕ) → ℕ := fun n p => 2 * 2 ^ L n p - 1
  have hngNZ : IsLogspaceComputableFn k ngNZ :=
    cl.2.2.2.2.1 k _ _ (cl.2.2.2.2.2.1 k _ _ (cl.1 _ 2) hpowL) (cl.1 _ 1)
  let ng : ℕ → (Fin k → ℕ) → ℕ := fun n p => if L n p = 0 then 1 else ngNZ n p
  have hng : IsLogspaceComputableFn k ng :=
    registerComputable_ifEq L (fun _ _ => 0) (fun _ _ => 1) ngNZ hL (cl.1 _ 0) (cl.1 _ 1) hngNZ
  have hng_w := isLogspaceComputableFn_weakenLast hng
  let tOp : ℕ := if isOr then 4 else 3
  have hng_eq : ∀ n p, (completeBinaryTreeCircuit (L n p) isOr).numGates = ng n p := by
    intro n p
    dsimp only [ng, ngNZ, completeBinaryTreeCircuit]
    by_cases hL0 : L n p = 0
    · rw [dif_pos hL0, if_pos hL0]; rfl
    · rw [dif_neg hL0, if_neg hL0]; dsimp; rw [pow_succ, mul_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine isLogspaceComputableFn_congr (fun n p => ?_) hpowL
    rw [completeBinaryTreeCircuit_numInputs]
  · refine isLogspaceComputableFn_congr (fun n p => (hng_eq n p)) hng
  · refine isLogspaceComputableFn_congr (fun n p => ?_) (cl.1 k 1)
    rw [completeBinaryTreeCircuit_numOutputs]
  · -- gateTag
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hg_w hng_w
        (registerComputable_ifEq L_w (fun _ _ => 0) _ _ hL_w (cl.1 _ 0) (cl.1 _ 1)
          (registerComputable_ifLt _ _ _ _
            (cl.2.2.2.1 (k + 1) _ _ hg_w (cl.1 _ 1)) hpowL_w (cl.1 _ tOp) (cl.1 _ 1)))
        (cl.1 _ 0))
    dsimp only
    by_cases hg : a (Fin.last k) < (completeBinaryTreeCircuit (L n fun i => a i.castSucc) isOr).numGates
    · have hg' : a (Fin.last k) < ng n (fun i => a i.castSucc) := (hng_eq n _) ▸ hg
      rw [dif_pos hg, if_pos hg', completeBinaryTreeCircuit_gateTag_val]
    · have hg' : ¬ a (Fin.last k) < ng n (fun i => a i.castSucc) := by rwa [← hng_eq]
      rw [dif_neg hg, if_neg hg']
  · -- gateArg1
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hg_w hng_w
        (registerComputable_ifEq L_w (fun _ _ => 0) _ _ hL_w (cl.1 _ 0) (cl.1 _ 0)
          (registerComputable_ifLt _ _ _ _
            (cl.2.2.2.1 (k + 1) _ _ hg_w (cl.1 _ 1)) hpowL_w
            (cl.2.2.2.1 (k + 1) _ _ (cl.2.2.2.2.2.1 (k + 1) _ _ (cl.1 _ 2) hg_w) (cl.1 _ 1))
            (cl.2.2.2.2.1 (k + 1) _ _ (cl.2.2.2.1 (k + 1) _ _ hg_w (cl.1 _ 1)) hpowL_w)))
        (cl.1 _ 0))
    dsimp only
    by_cases hg : a (Fin.last k) < (completeBinaryTreeCircuit (L n fun i => a i.castSucc) isOr).numGates
    · have hg' : a (Fin.last k) < ng n (fun i => a i.castSucc) := (hng_eq n _) ▸ hg
      rw [dif_pos hg, if_pos hg', completeBinaryTreeCircuit_gateArg1_val]
    · have hg' : ¬ a (Fin.last k) < ng n (fun i => a i.castSucc) := by rwa [← hng_eq]
      rw [dif_neg hg, if_neg hg']
  · -- gateArg2
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hg_w hng_w
        (registerComputable_ifEq L_w (fun _ _ => 0) _ _ hL_w (cl.1 _ 0) (cl.1 _ 0)
          (registerComputable_ifLt _ _ _ _
            (cl.2.2.2.1 (k + 1) _ _ hg_w (cl.1 _ 1)) hpowL_w
            (cl.2.2.2.1 (k + 1) _ _ (cl.2.2.2.2.2.1 (k + 1) _ _ (cl.1 _ 2) hg_w) (cl.1 _ 2))
            (cl.1 _ 0)))
        (cl.1 _ 0))
    dsimp only
    by_cases hg : a (Fin.last k) < (completeBinaryTreeCircuit (L n fun i => a i.castSucc) isOr).numGates
    · have hg' : a (Fin.last k) < ng n (fun i => a i.castSucc) := (hng_eq n _) ▸ hg
      rw [dif_pos hg, if_pos hg', completeBinaryTreeCircuit_gateArg2_val]
    · have hg' : ¬ a (Fin.last k) < ng n (fun i => a i.castSucc) := by rwa [← hng_eq]
      rw [dif_neg hg, if_neg hg']
  · -- depth
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hg_w hng_w
        (registerComputable_ifEq L_w (fun _ _ => 0) _ _ hL_w (cl.1 _ 0) (cl.1 _ 0)
          (cl.2.2.2.2.1 (k + 1) L_w _ hL_w
            (cl.2.2.2.2.2.2.2.2.1 (k + 1) _ (cl.2.2.2.1 (k + 1) _ _ hg_w (cl.1 _ 1)))))
        (cl.1 _ 0))
    dsimp only
    by_cases hg : a (Fin.last k) < (completeBinaryTreeCircuit (L n fun i => a i.castSucc) isOr).numGates
    · have hg' : a (Fin.last k) < ng n (fun i => a i.castSucc) := (hng_eq n _) ▸ hg
      rw [dif_pos hg, if_pos hg', completeBinaryTreeCircuit_depth_val]
    · have hg' : ¬ a (Fin.last k) < ng n (fun i => a i.castSucc) := by rwa [← hng_eq]
      rw [dif_neg hg, if_neg hg']
  · -- outputGate
    refine isLogspaceComputableFn_congr (fun n a => ?_) (cl.1 (k + 1) 0)
    dsimp only
    by_cases ho : a (Fin.last k) < (completeBinaryTreeCircuit (L n fun i => a i.castSucc) isOr).numOutputs
    · rw [dif_pos ho, completeBinaryTreeCircuit_outputGate_val]
    · rw [dif_neg ho]

lemma balancedBoolTreeCircuit_hasParamDirectGen {k : ℕ}
    (cnt : ℕ → (Fin k → ℕ) → ℕ) (isOr : Bool)
    (hcnt : IsLogspaceComputableFn k cnt) :
    HasParamDirectCircuitGen k (fun n p => balancedBoolTreeCircuit (cnt n p) isOr) := by
  let cl := isLogspaceComputableFn_closure
  let L : ℕ → (Fin k → ℕ) → ℕ := fun n p =>
    if cnt n p ≤ 1 then 0 else Nat.log 2 (cnt n p - 1) + 1
  have hL : IsLogspaceComputableFn k L :=
    registerComputable_ifLe cnt _ _ _ hcnt (cl.1 k 1) (cl.1 k 0)
      (cl.2.2.2.1 k _ _ (cl.2.2.2.2.2.2.2.2.1 k _ (cl.2.2.2.2.1 k cnt _ hcnt (cl.1 k 1))) (cl.1 k 1))
  let B : ℕ → (Fin k → ℕ) → ℕ := fun n p => 2 * cnt n p + 1
  have hB : IsLogspaceComputableFn k B :=
    cl.2.2.2.1 k _ _ (cl.2.2.2.2.2.1 k _ cnt (cl.1 k 2) hcnt) (cl.1 k 1)
  have hpowL : IsLogspaceComputableFn k (fun n p => 2 ^ L n p) := by
    refine pow2_of_bound_isLogspaceComputableFn L B hL hB fun n p => ?_
    dsimp only [L, B]; split_ifs with hle
    · rw [pow_zero]; omega
    · have hgt : 0 < cnt n p - 1 := by omega
      have hlt : cnt n p - 1 < 2 ^ Nat.log 2 (cnt n p - 1) * 2 := by
        rw [← pow_succ]; exact Nat.lt_pow_succ_log_self (by decide) _
      have hle2 : 2 ^ Nat.log 2 (cnt n p - 1) ≤ cnt n p - 1 := Nat.pow_log_le_self 2 (by omega)
      rw [pow_succ]; omega
  let zeroC : ℕ → (Fin k → ℕ) → BoolCircuit := fun _ _ => constCircuit 0 1 (fun _ => !isOr)
  let cVal : ℕ := if !isOr then 1 else 0
  have hzeroC : HasParamDirectCircuitGen k zeroC :=
    constCircuit_hasParamDirectGen _ _ _ (cl.1 k 0) (cl.1 k 1) (by
      refine isLogspaceComputableFn_congr (fun n a => ?_)
        (registerComputable_ifLt _ _ _ _ (cl.2.1 _ (Fin.last k)) (cl.1 _ 1) (cl.1 _ cVal) (cl.1 _ 0))
      dsimp only [cVal]; split_ifs <;> rfl)
  let pad : ℕ → (Fin k → ℕ) → BoolCircuit := fun n p => constCircuit (cnt n p) 1 (fun _ => !isOr)
  have hpad : HasParamDirectCircuitGen k pad :=
    constCircuit_hasParamDirectGen cnt _ _ hcnt (cl.1 k 1) (by
      refine isLogspaceComputableFn_congr (fun n a => ?_)
        (registerComputable_ifLt _ _ _ _ (cl.2.1 _ (Fin.last k)) (cl.1 _ 1) (cl.1 _ cVal) (cl.1 _ 0))
      dsimp only [cVal]; split_ifs <;> rfl)
  let tree : ℕ → (Fin k → ℕ) → BoolCircuit := fun n p => completeBinaryTreeCircuit (L n p) isOr
  have htree : HasParamDirectCircuitGen k tree := completeBinaryTreeCircuit_hasParamDirectGen L isOr hL hpowL
  let wire : ∀ n p, Fin (tree n p).numInputs → Fin (pad n p).numInputs ⊕ Fin (pad n p).numOutputs :=
    fun n p i => if hi : i.1 < cnt n p then Sum.inl ⟨i.1, hi⟩ else Sum.inr ⟨0, by simp [pad]⟩
  have hcnt_w := isLogspaceComputableFn_weakenLast hcnt
  have htreeIn_w := isLogspaceComputableFn_weakenLast htree.numInputs_comp
  have hi_w : IsLogspaceComputableFn (k + 1) (fun _ a => a (Fin.last k)) := cl.2.1 (k + 1) (Fin.last k)
  have hwKind : IsLogspaceComputableFn (k + 1) (fun n a =>
      let p := fun i => a i.castSucc; let idx := a (Fin.last k)
      if h : idx < (tree n p).numInputs then match wire n p ⟨idx, h⟩ with | Sum.inl _ => 0 | Sum.inr _ => 1 else 0) := by
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hi_w htreeIn_w
        (registerComputable_ifLt _ _ _ _ hi_w hcnt_w (cl.1 _ 0) (cl.1 _ 1)) (cl.1 _ 0))
    dsimp only [wire]; split_ifs <;> simp
  have hwIdx : IsLogspaceComputableFn (k + 1) (fun n a =>
      let p := fun i => a i.castSucc; let idx := a (Fin.last k)
      if h : idx < (tree n p).numInputs then match wire n p ⟨idx, h⟩ with | Sum.inl j => j.1 | Sum.inr o => o.1 else 0) := by
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hi_w htreeIn_w
        (registerComputable_ifLt _ _ _ _ hi_w hcnt_w hi_w (cl.1 _ 0)) (cl.1 _ 0))
    dsimp only [wire]; split_ifs <;> simp
  let nzC : ℕ → (Fin k → ℕ) → BoolCircuit := fun n p => composeCircuit (pad n p) (tree n p) (wire n p)
  have hnzC : HasParamDirectCircuitGen k nzC :=
    composeCircuit_preserve_paramDirectGen pad tree wire hpad htree hwKind hwIdx
  have heq : (fun n p => balancedBoolTreeCircuit (cnt n p) isOr) =
      (fun n p => if cnt n p = 0 then zeroC n p else nzC n p) := by
    funext n p; dsimp only [balancedBoolTreeCircuit, zeroC, nzC, pad, tree, L]
    by_cases h0 : cnt n p = 0
    · rw [dif_pos h0, if_pos h0]
    · rw [dif_neg h0, if_neg h0]
  rw [heq]; exact hasParamDirectCircuitGen_ite cnt zeroC nzC hcnt hzeroC hnzC

lemma finRange_map_val (K : ℕ) : (List.finRange K).map Fin.val = List.range K := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2; simp

lemma foldl_max_eq_rec (f : ℕ → ℕ) (K : ℕ) :
    ((List.finRange K).map fun i : Fin K => f i.1).foldl max 0 =
      Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => max acc (f i)) K := by
  have hmap : ((List.finRange K).map fun i : Fin K => f i.1) = (List.range K).map f := by
    rw [← finRange_map_val K, List.map_map]; rfl
  have hrange : ∀ m, ((List.range m).map f).foldl max 0 =
      Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => max acc (f i)) m := by
    intro m
    induction m with
    | zero => rfl
    | succ m' ih =>
      rw [List.range_succ, List.map_append, List.foldl_append, ih]
      rfl
  rw [hmap, hrange]

lemma shareParArrayCircuit_preserve_paramDirectGen {k : ℕ}
    (ni ho cnt : ℕ → (Fin k → ℕ) → ℕ)
    (C : ℕ → (Fin (k + 1) → ℕ) → BoolCircuit)
    (hni : IsLogspaceComputableFn k ni)
    (hho : IsLogspaceComputableFn k ho)
    (hcnt : IsLogspaceComputableFn k cnt)
    (hC : HasParamDirectCircuitGen (k + 1) C)
    (hC_in : ∀ n p (i : Fin (cnt n p)), (C n (Fin.snoc p i.1)).numInputs = ni n p)
    (hC_out : ∀ n p (i : Fin (cnt n p)), (C n (Fin.snoc p i.1)).numOutputs = ho n p) :
    HasParamDirectCircuitGen k (fun n p =>
      shareParArrayCircuit (ni n p) (ho n p) (cnt n p) (fun i => C n (Fin.snoc p i.1))
        (hC_in n p) (hC_out n p)) := by
  let cl := isLogspaceComputableFn_closure
  -- Max number of gates via Nat.rec
  let stepMax : ℕ → (Fin (k + 2) → ℕ) → ℕ := fun n x =>
    let p : Fin k → ℕ := fun i => x i.castSucc.castSucc
    let i := x (Fin.last k).castSucc
    let acc := x (Fin.last (k + 1))
    max acc (C n (Fin.snoc p i)).numGates
  have hstepMax : IsLogspaceComputableFn (k + 2) stepMax := by
    let fs : Fin (k + 1) → ℕ → (Fin (k + 2) → ℕ) → ℕ :=
      Fin.snoc (fun i _ x => x i.castSucc.castSucc) (fun _ x => x (Fin.last k).castSucc)
    have hfs : ∀ j : Fin (k + 1), IsLogspaceComputableFn (k + 2) (fs j) := fun j => by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · dsimp [fs]; rw [Fin.snoc_last]; exact cl.2.1 (k + 2) (Fin.last k).castSucc
      · dsimp [fs]; rw [Fin.snoc_castSucc]; exact cl.2.1 (k + 2) i.castSucc.castSucc
    have hsnoc : ∀ n (x : Fin (k + 2) → ℕ),
        (fun j => fs j n x) = Fin.snoc (fun i => x i.castSucc.castSucc) (x (Fin.last k).castSucc) := by
      intro n x; funext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [fs]
    have hng_comp : IsLogspaceComputableFn (k + 2)
        (fun n x => (C n (Fin.snoc (fun i => x i.castSucc.castSucc) (x (Fin.last k).castSucc))).numGates) :=
      isLogspaceComputableFn_congr (fun n x => by congr 2; exact (hsnoc n x).symm)
        (isLogspaceComputableFn_compVec (k + 1) (k + 2) _ hC.numGates_comp fs hfs)
    exact isLogspaceComputableFn_max _ _ (cl.2.1 (k + 2) (Fin.last (k + 1))) hng_comp
  have hstep_val : ∀ n (p : Fin k → ℕ) (i acc : ℕ),
      stepMax n (Fin.snoc (Fin.snoc p i) acc) = max acc (C n (Fin.snoc p i)).numGates := by
    intro n p i acc
    dsimp only [stepMax]
    have hp : (fun j : Fin k => Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) p i) acc j.castSucc.castSucc) = p := by
      funext j; simp
    rw [hp, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]
  have hacc_bnd : ∀ K : ℕ, ∃ Kacc, ∀ n (p : Fin k → ℕ), (∀ j, p j < (n + 2) ^ K) →
      ∀ m ≤ cnt n p,
        Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => stepMax n (Fin.snoc (Fin.snoc p i) acc)) m < (n + 2) ^ Kacc := by
    intro K
    obtain ⟨Kcnt, hKcnt⟩ := isLogspaceComputableFn_polyBound hcnt K
    obtain ⟨Kng, hKng⟩ := isLogspaceComputableFn_polyBound hC.numGates_comp (max K Kcnt)
    refine ⟨Kng, fun n p hp m hm => ?_⟩
    induction m with
    | zero => exact pow_pos (by omega) _
    | succ m' ih =>
      have hm' : m' ≤ cnt n p := Nat.le_of_succ_le hm
      have ih' := ih hm'
      have hs : Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => stepMax n (Fin.snoc (Fin.snoc p i) acc)) (m' + 1) =
          max (Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => stepMax n (Fin.snoc (Fin.snoc p i) acc)) m')
            (C n (Fin.snoc p m')).numGates := hstep_val n p m' _
      rw [hs]
      have harg : ∀ j : Fin (k + 1), Fin.snoc (α := fun _ => ℕ) p m' j < (n + 2) ^ max K Kcnt := fun j => by
        refine Fin.lastCases (motive := fun j => Fin.snoc (α := fun _ => ℕ) p m' j < (n + 2) ^ max K Kcnt) ?_ (fun i => ?_) j
        · rw [Fin.snoc_last]
          exact lt_trans (Nat.lt_of_succ_le hm) (lt_of_lt_of_le (hKcnt n p hp)
            (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
        · rw [Fin.snoc_castSucc]
          exact lt_of_lt_of_le (hp i) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
      exact max_lt ih' (hKng n _ harg)
  let ng : ℕ → (Fin k → ℕ) → ℕ := fun n p =>
    Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => max acc (C n (Fin.snoc p i)).numGates) (cnt n p)
  have hng_rec : ∀ n (p : Fin k → ℕ) (t : ℕ),
      Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => stepMax n (Fin.snoc (Fin.snoc p i) acc)) t =
      Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => max acc (C n (Fin.snoc p i)).numGates) t := by
    intro n p t; induction t with
    | zero => rfl
    | succ t' ih => exact (hstep_val n p t' _).trans (congrArg (max · _) ih)
  have hng : IsLogspaceComputableFn k ng :=
    isLogspaceComputableFn_congr (fun n p => (hng_rec n p (cnt n p)).symm)
      (cl.2.2.2.2.2.2.2.2.2.2 k cnt stepMax hcnt hstepMax hacc_bnd)
  have hng_eq : ∀ n p, ((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0 = ng n p :=
    fun n p => foldl_max_eq_rec (fun i => (C n (Fin.snoc p i)).numGates) (cnt n p)
  let copySize : ℕ → (Fin k → ℕ) → ℕ := fun n p => max (ng n p) 1
  have hcs : IsLogspaceComputableFn k copySize := isLogspaceComputableFn_max _ _ hng (cl.1 k 1)
  let totalNg : ℕ → (Fin k → ℕ) → ℕ := fun n p => cnt n p * copySize n p
  have htotalNg : IsLogspaceComputableFn k totalNg := cl.2.2.2.2.2.1 k cnt copySize hcnt hcs
  let totalNo : ℕ → (Fin k → ℕ) → ℕ := fun n p => cnt n p * ho n p
  have htotalNo : IsLogspaceComputableFn k totalNo := cl.2.2.2.2.2.1 k cnt ho hcnt hho
  have hspa_ng : ∀ n p, (shareParArrayCircuit (ni n p) (ho n p) (cnt n p) (fun i => C n (Fin.snoc p i.1))
      (hC_in n p) (hC_out n p)).numGates = totalNg n p := by
    intro n p; dsimp only [shareParArrayCircuit, totalNg, copySize]; rw [hng_eq]
  have hspa_tag : ∀ n (p : Fin k → ℕ) (g : ℕ)
      (hg : g < (shareParArrayCircuit (ni n p) (ho n p) (cnt n p) (fun i => C n (Fin.snoc p i.1))
        (hC_in n p) (hC_out n p)).numGates),
      ((shareParArrayCircuit (ni n p) (ho n p) (cnt n p) (fun i => C n (Fin.snoc p i.1))
        (hC_in n p) (hC_out n p)).gate ⟨g, hg⟩).tag =
        if hloc : g % copySize n p < (C n (Fin.snoc p (g / copySize n p))).numGates then
          ((C n (Fin.snoc p (g / copySize n p))).gate ⟨g % copySize n p, hloc⟩).tag
        else 0 := by
    intro n p g hg
    dsimp only [shareParArrayCircuit]
    by_cases hloc : g % copySize n p < (C n (Fin.snoc p (g / copySize n p))).numGates
    · have hloc1 : g % max (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0) 1 <
          (C n (Fin.snoc p (g / max (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0) 1))).numGates := by
        simpa only [copySize, hng_eq] using hloc
      rw [dif_pos hloc1, dif_pos hloc]
      trans ((C n (Fin.snoc p (g / max (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0) 1))).gate
        ⟨g % max (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0) 1, hloc1⟩).tag
      · cases (C n (Fin.snoc p (g / max (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0) 1))).gate
          ⟨g % max (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0) 1, hloc1⟩ <;> rfl
      · have hcongr : ∀ x₁ x₂ (hx : x₁ = x₂) (g₁ g₂ : ℕ) (hg12 : g₁ = g₂)
            (h1 : g₁ < (C n (Fin.snoc p x₁)).numGates) (h2 : g₂ < (C n (Fin.snoc p x₂)).numGates),
            ((C n (Fin.snoc p x₁)).gate ⟨g₁, h1⟩).tag = ((C n (Fin.snoc p x₂)).gate ⟨g₂, h2⟩).tag := by
          rintro _ _ rfl _ _ rfl _ _; rfl
        exact hcongr _ _ (by dsimp [copySize]; rw [hng_eq]) _ _ (by dsimp [copySize]; rw [hng_eq]) hloc1 hloc
    · have hloc1 : ¬ g % max (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0) 1 <
          (C n (Fin.snoc p (g / max (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0) 1))).numGates := by
        simpa only [copySize, hng_eq] using hloc
      rw [dif_neg hloc1, dif_neg hloc]; try rfl
  have hspa_arg1 : ∀ n (p : Fin k → ℕ) (g : ℕ)
      (hg : g < (shareParArrayCircuit (ni n p) (ho n p) (cnt n p) (fun i => C n (Fin.snoc p i.1))
        (hC_in n p) (hC_out n p)).numGates),
      ((shareParArrayCircuit (ni n p) (ho n p) (cnt n p) (fun i => C n (Fin.snoc p i.1))
        (hC_in n p) (hC_out n p)).gate ⟨g, hg⟩).arg1 =
        if hloc : g % copySize n p < (C n (Fin.snoc p (g / copySize n p))).numGates then
          if ((C n (Fin.snoc p (g / copySize n p))).gate ⟨g % copySize n p, hloc⟩).tag ≤ 1 then
            ((C n (Fin.snoc p (g / copySize n p))).gate ⟨g % copySize n p, hloc⟩).arg1
          else g / copySize n p * copySize n p +
            ((C n (Fin.snoc p (g / copySize n p))).gate ⟨g % copySize n p, hloc⟩).arg1
        else 0 := by
    intro n p g hg
    dsimp only [shareParArrayCircuit]
    by_cases hloc : g % copySize n p < (C n (Fin.snoc p (g / copySize n p))).numGates
    · have hloc1 : g % max (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0) 1 <
          (C n (Fin.snoc p (g / max (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0) 1))).numGates := by
        simpa only [copySize, hng_eq] using hloc
      rw [dif_pos hloc1, dif_pos hloc]
      let m0 := (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0)
      trans (if ((C n (Fin.snoc p (g / max m0 1))).gate ⟨g % max m0 1, hloc1⟩).tag ≤ 1 then
          ((C n (Fin.snoc p (g / max m0 1))).gate ⟨g % max m0 1, hloc1⟩).arg1
        else g / max m0 1 * max m0 1 +
          ((C n (Fin.snoc p (g / max m0 1))).gate ⟨g % max m0 1, hloc1⟩).arg1)
      · dsimp only [m0]
        cases (C n (Fin.snoc p (g / max (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0) 1))).gate
          ⟨g % max (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0) 1, hloc1⟩ <;>
          simp [GateOp.tag, GateOp.arg1]
      · have hcongr : ∀ x₁ x₂ (hx : x₁ = x₂) (g₁ g₂ : ℕ) (hg12 : g₁ = g₂) (cs₁ cs₂ : ℕ) (hcs : cs₁ = cs₂)
            (h1 : g₁ < (C n (Fin.snoc p x₁)).numGates) (h2 : g₂ < (C n (Fin.snoc p x₂)).numGates),
            (if ((C n (Fin.snoc p x₁)).gate ⟨g₁, h1⟩).tag ≤ 1 then
              ((C n (Fin.snoc p x₁)).gate ⟨g₁, h1⟩).arg1
            else x₁ * cs₁ + ((C n (Fin.snoc p x₁)).gate ⟨g₁, h1⟩).arg1) =
            (if ((C n (Fin.snoc p x₂)).gate ⟨g₂, h2⟩).tag ≤ 1 then
              ((C n (Fin.snoc p x₂)).gate ⟨g₂, h2⟩).arg1
            else x₂ * cs₂ + ((C n (Fin.snoc p x₂)).gate ⟨g₂, h2⟩).arg1) := by
          rintro _ _ rfl _ _ rfl _ _ rfl _ _; rfl
        exact hcongr _ _ (by dsimp [m0, copySize]; rw [hng_eq]) _ _ (by dsimp [m0, copySize]; rw [hng_eq])
          _ _ (by dsimp [m0, copySize]; rw [hng_eq]) hloc1 hloc
    · have hloc1 : ¬ g % max (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0) 1 <
          (C n (Fin.snoc p (g / max (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0) 1))).numGates := by
        simpa only [copySize, hng_eq] using hloc
      rw [dif_neg hloc1, dif_neg hloc]; try rfl
  have hspa_arg2 : ∀ n (p : Fin k → ℕ) (g : ℕ)
      (hg : g < (shareParArrayCircuit (ni n p) (ho n p) (cnt n p) (fun i => C n (Fin.snoc p i.1))
        (hC_in n p) (hC_out n p)).numGates),
      ((shareParArrayCircuit (ni n p) (ho n p) (cnt n p) (fun i => C n (Fin.snoc p i.1))
        (hC_in n p) (hC_out n p)).gate ⟨g, hg⟩).arg2 =
        if hloc : g % copySize n p < (C n (Fin.snoc p (g / copySize n p))).numGates then
          if 3 ≤ ((C n (Fin.snoc p (g / copySize n p))).gate ⟨g % copySize n p, hloc⟩).tag then
            g / copySize n p * copySize n p +
              ((C n (Fin.snoc p (g / copySize n p))).gate ⟨g % copySize n p, hloc⟩).arg2
          else 0
        else 0 := by
    intro n p g hg
    dsimp only [shareParArrayCircuit]
    by_cases hloc : g % copySize n p < (C n (Fin.snoc p (g / copySize n p))).numGates
    · have hloc1 : g % max (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0) 1 <
          (C n (Fin.snoc p (g / max (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0) 1))).numGates := by
        simpa only [copySize, hng_eq] using hloc
      rw [dif_pos hloc1, dif_pos hloc]
      let m0 := (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0)
      trans (if 3 ≤ ((C n (Fin.snoc p (g / max m0 1))).gate ⟨g % max m0 1, hloc1⟩).tag then
          g / max m0 1 * max m0 1 +
            ((C n (Fin.snoc p (g / max m0 1))).gate ⟨g % max m0 1, hloc1⟩).arg2
        else 0)
      · dsimp only [m0]
        cases (C n (Fin.snoc p (g / max (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0) 1))).gate
          ⟨g % max (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0) 1, hloc1⟩ <;>
          simp [GateOp.tag, GateOp.arg2]
      · have hcongr : ∀ x₁ x₂ (hx : x₁ = x₂) (g₁ g₂ : ℕ) (hg12 : g₁ = g₂) (cs₁ cs₂ : ℕ) (hcs : cs₁ = cs₂)
            (h1 : g₁ < (C n (Fin.snoc p x₁)).numGates) (h2 : g₂ < (C n (Fin.snoc p x₂)).numGates),
            (if 3 ≤ ((C n (Fin.snoc p x₁)).gate ⟨g₁, h1⟩).tag then
              x₁ * cs₁ + ((C n (Fin.snoc p x₁)).gate ⟨g₁, h1⟩).arg2 else 0) =
            (if 3 ≤ ((C n (Fin.snoc p x₂)).gate ⟨g₂, h2⟩).tag then
              x₂ * cs₂ + ((C n (Fin.snoc p x₂)).gate ⟨g₂, h2⟩).arg2 else 0) := by
          rintro _ _ rfl _ _ rfl _ _ rfl _ _; rfl
        exact hcongr _ _ (by dsimp [m0, copySize]; rw [hng_eq]) _ _ (by dsimp [m0, copySize]; rw [hng_eq])
          _ _ (by dsimp [m0, copySize]; rw [hng_eq]) hloc1 hloc
    · have hloc1 : ¬ g % max (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0) 1 <
          (C n (Fin.snoc p (g / max (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0) 1))).numGates := by
        simpa only [copySize, hng_eq] using hloc
      rw [dif_neg hloc1, dif_neg hloc]; try rfl
  have hspa_depth : ∀ n (p : Fin k → ℕ) (g : ℕ)
      (hg : g < (shareParArrayCircuit (ni n p) (ho n p) (cnt n p) (fun i => C n (Fin.snoc p i.1))
        (hC_in n p) (hC_out n p)).numGates),
      (shareParArrayCircuit (ni n p) (ho n p) (cnt n p) (fun i => C n (Fin.snoc p i.1))
        (hC_in n p) (hC_out n p)).depth ⟨g, hg⟩ =
        if hloc : g % copySize n p < (C n (Fin.snoc p (g / copySize n p))).numGates then
          (C n (Fin.snoc p (g / copySize n p))).depth ⟨g % copySize n p, hloc⟩
        else 0 := by
    intro n p g hg
    dsimp only [shareParArrayCircuit]
    by_cases hloc : g % copySize n p < (C n (Fin.snoc p (g / copySize n p))).numGates
    · have hloc1 : g % max (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0) 1 <
          (C n (Fin.snoc p (g / max (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0) 1))).numGates := by
        simpa only [copySize, hng_eq] using hloc
      rw [dif_pos hloc1, dif_pos hloc]
      have hcongr : ∀ x₁ x₂ (hx : x₁ = x₂) (g₁ g₂ : ℕ) (hg12 : g₁ = g₂)
          (h1 : g₁ < (C n (Fin.snoc p x₁)).numGates) (h2 : g₂ < (C n (Fin.snoc p x₂)).numGates),
          (C n (Fin.snoc p x₁)).depth ⟨g₁, h1⟩ = (C n (Fin.snoc p x₂)).depth ⟨g₂, h2⟩ := by
        rintro _ _ rfl _ _ rfl _ _; rfl
      exact hcongr _ _ (by dsimp [copySize]; rw [hng_eq]) _ _ (by dsimp [copySize]; rw [hng_eq]) hloc1 hloc
    · have hloc1 : ¬ g % max (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0) 1 <
          (C n (Fin.snoc p (g / max (((List.finRange (cnt n p)).map fun i => (C n (Fin.snoc p i.1)).numGates).foldl max 0) 1))).numGates := by
        simpa only [copySize, hng_eq] using hloc
      rw [dif_neg hloc1, dif_neg hloc]
  -- Index helpers on Fin (k + 1) -> ℕ
  let gIdx : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun _ a => a (Fin.last k)
  let cnt_w : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => cnt n (fun i => a i.castSucc)
  let ho_w : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => ho n (fun i => a i.castSucc)
  let cs_w : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => copySize n (fun i => a i.castSucc)
  let totalNg_w : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => totalNg n (fun i => a i.castSucc)
  let totalNo_w : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => totalNo n (fun i => a i.castSucc)
  have hgIdx : IsLogspaceComputableFn (k + 1) gIdx := cl.2.1 (k + 1) (Fin.last k)
  have hcnt_w := isLogspaceComputableFn_weakenLast hcnt
  have hho_w := isLogspaceComputableFn_weakenLast hho
  have hcs_w := isLogspaceComputableFn_weakenLast hcs
  have htotalNg_w := isLogspaceComputableFn_weakenLast htotalNg
  have htotalNo_w := isLogspaceComputableFn_weakenLast htotalNo
  have hcs_ne : ∀ n a, cs_w n a ≠ 0 := fun n a => Nat.ne_of_gt (lt_of_lt_of_le Nat.one_pos (le_max_right _ _))
  let idxG : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => if cs_w n a = 0 then 0 else gIdx n a / cs_w n a
  have hidxG : IsLogspaceComputableFn (k + 1) idxG := cl.2.2.2.2.2.2.1 (k + 1) gIdx cs_w hgIdx hcs_w
  let locG : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => if cs_w n a = 0 then 0 else gIdx n a % cs_w n a
  have hlocG : IsLogspaceComputableFn (k + 1) locG := cl.2.2.2.2.2.2.2.1 (k + 1) gIdx cs_w hgIdx hcs_w
  let baseG : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => idxG n a * cs_w n a
  have hbaseG : IsLogspaceComputableFn (k + 1) baseG := cl.2.2.2.2.2.1 (k + 1) idxG cs_w hidxG hcs_w
  let fsGL : Fin (k + 2) → ℕ → (Fin (k + 1) → ℕ) → ℕ :=
    Fin.snoc (Fin.snoc (fun i _ a => a i.castSucc) idxG) locG
  have hfsGL : ∀ j : Fin (k + 2), IsLogspaceComputableFn (k + 1) (fsGL j) := fun j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · dsimp [fsGL]; rw [Fin.snoc_last]; exact hlocG
    · refine Fin.lastCases ?_ (fun r => ?_) i
      · dsimp [fsGL]; rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hidxG
      · dsimp [fsGL]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact cl.2.1 (k + 1) r.castSucc
  have hfsGL_param : ∀ n (a : Fin (k + 1) → ℕ),
      (fun i : Fin (k + 1) => fsGL i.castSucc n a) = Fin.snoc (fun i => a i.castSucc) (idxG n a) := by
    intro n a; funext i
    refine Fin.lastCases ?_ (fun r => ?_) i
    · dsimp [fsGL]; rw [Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]
    · dsimp [fsGL]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  have hfsGL_last : ∀ n (a : Fin (k + 1) → ℕ), fsGL (Fin.last (k + 1)) n a = locG n a := by
    intro n a; dsimp [fsGL]; rw [Fin.snoc_last]
  have hC_tag := isLogspaceComputableFn_compVec (k + 2) (k + 1) _ hC.gateTag_comp fsGL hfsGL
  have hC_arg1 := isLogspaceComputableFn_compVec (k + 2) (k + 1) _ hC.gateArg1_comp fsGL hfsGL
  have hC_arg2 := isLogspaceComputableFn_compVec (k + 2) (k + 1) _ hC.gateArg2_comp fsGL hfsGL
  have hC_depth := isLogspaceComputableFn_compVec (k + 2) (k + 1) _ hC.depth_comp fsGL hfsGL
  let idxO : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => if ho_w n a = 0 then 0 else gIdx n a / ho_w n a
  let remO : ℕ → (Fin (k + 1) → ℕ) → ℕ := fun n a => if ho_w n a = 0 then 0 else gIdx n a % ho_w n a
  have hidxO : IsLogspaceComputableFn (k + 1) idxO := cl.2.2.2.2.2.2.1 (k + 1) gIdx ho_w hgIdx hho_w
  have hremO : IsLogspaceComputableFn (k + 1) remO := cl.2.2.2.2.2.2.2.1 (k + 1) gIdx ho_w hgIdx hho_w
  let fsOR : Fin (k + 2) → ℕ → (Fin (k + 1) → ℕ) → ℕ :=
    Fin.snoc (Fin.snoc (fun i _ a => a i.castSucc) idxO) remO
  have hfsOR : ∀ j : Fin (k + 2), IsLogspaceComputableFn (k + 1) (fsOR j) := fun j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · dsimp [fsOR]; rw [Fin.snoc_last]; exact hremO
    · refine Fin.lastCases ?_ (fun r => ?_) i
      · dsimp [fsOR]; rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hidxO
      · dsimp [fsOR]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact cl.2.1 (k + 1) r.castSucc
  have hfsOR_param : ∀ n (a : Fin (k + 1) → ℕ),
      (fun i : Fin (k + 1) => fsOR i.castSucc n a) = Fin.snoc (fun i => a i.castSucc) (idxO n a) := by
    intro n a; funext i
    refine Fin.lastCases ?_ (fun r => ?_) i
    · dsimp [fsOR]; rw [Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]
    · dsimp [fsOR]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  have hfsOR_last : ∀ n (a : Fin (k + 1) → ℕ), fsOR (Fin.last (k + 1)) n a = remO n a := by
    intro n a; dsimp [fsOR]; rw [Fin.snoc_last]
  have hC_out_comp := isLogspaceComputableFn_compVec (k + 2) (k + 1) _ hC.outputGate_comp fsOR hfsOR
  refine ⟨hni, isLogspaceComputableFn_congr (fun n p => hspa_ng n p) htotalNg, htotalNo, ?_, ?_, ?_, ?_, ?_⟩
  · -- gateTag
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hgIdx htotalNg_w hC_tag (cl.1 _ 0))
    dsimp only [gIdx, totalNg_w, totalNg]
    by_cases hg : a (Fin.last k) < (shareParArrayCircuit (ni n fun i => a i.castSucc)
        (ho n fun i => a i.castSucc) (cnt n fun i => a i.castSucc)
        (fun i => C n (Fin.snoc (fun j => a j.castSucc) i.1)) (hC_in n _) (hC_out n _)).numGates
    · have hgT : a (Fin.last k) < cnt n (fun i => a i.castSucc) * copySize n (fun i => a i.castSucc) := by
        have h' := hspa_ng n (fun i => a i.castSucc)
        dsimp only [totalNg] at h'; rw [← h']; exact hg
      rw [dif_pos hg, if_pos hgT]
      rw [hfsGL_param, hfsGL_last]
      have hidx_eq : idxG n a = a (Fin.last k) / copySize n (fun i => a i.castSucc) := if_neg (hcs_ne n a)
      have hloc_eq : locG n a = a (Fin.last k) % copySize n (fun i => a i.castSucc) := if_neg (hcs_ne n a)
      rw [hspa_tag]
      have htag_congr : ∀ (x₁ x₂ : ℕ) (hx : x₁ = x₂) (g₁ g₂ : ℕ) (hg12 : g₁ = g₂),
          (if h : g₁ < (C n (Fin.snoc (fun i => a i.castSucc) x₁)).numGates then
            ((C n (Fin.snoc (fun i => a i.castSucc) x₁)).gate ⟨g₁, h⟩).tag else 0) =
          (if h : g₂ < (C n (Fin.snoc (fun i => a i.castSucc) x₂)).numGates then
            ((C n (Fin.snoc (fun i => a i.castSucc) x₂)).gate ⟨g₂, h⟩).tag else 0) := by
        rintro _ _ rfl _ _ rfl; rfl
      exact htag_congr _ _ hidx_eq.symm _ _ hloc_eq.symm
    · have hgT : ¬ a (Fin.last k) < cnt n (fun i => a i.castSucc) * copySize n (fun i => a i.castSucc) := by
        intro h; exact hg (by simpa [totalNg] using (hspa_ng n (fun i => a i.castSucc)).symm ▸ h)
      rw [dif_neg hg, if_neg hgT]
  · -- gateArg1
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hgIdx htotalNg_w
        (registerComputable_ifLe _ _ _ _ hC_tag (cl.1 _ 1) hC_arg1
          (cl.2.2.2.1 (k + 1) baseG _ hbaseG hC_arg1))
        (cl.1 _ 0))
    dsimp only [gIdx, totalNg_w, totalNg]
    by_cases hg : a (Fin.last k) < (shareParArrayCircuit (ni n fun i => a i.castSucc)
        (ho n fun i => a i.castSucc) (cnt n fun i => a i.castSucc)
        (fun i => C n (Fin.snoc (fun j => a j.castSucc) i.1)) (hC_in n _) (hC_out n _)).numGates
    · have hgT : a (Fin.last k) < cnt n (fun i => a i.castSucc) * copySize n (fun i => a i.castSucc) := by
        have h' := hspa_ng n (fun i => a i.castSucc)
        dsimp only [totalNg] at h'; rw [← h']; exact hg
      rw [dif_pos hg, if_pos hgT]
      have hidx_eq : idxG n a = a (Fin.last k) / copySize n (fun i => a i.castSucc) := if_neg (hcs_ne n a)
      have hloc_eq : locG n a = a (Fin.last k) % copySize n (fun i => a i.castSucc) := if_neg (hcs_ne n a)
      dsimp only [baseG, cs_w]
      rw [hspa_arg1]
      have harg1_congr : ∀ (p₁ p₂ : Fin (k + 1) → ℕ) (hp : p₁ = p₂) (g₁ g₂ : ℕ) (hg12 : g₁ = g₂) (x₁ x₂ : ℕ) (hx : x₁ = x₂),
          (if hloc : g₁ < (C n p₁).numGates then
            if ((C n p₁).gate ⟨g₁, hloc⟩).tag ≤ 1 then
              ((C n p₁).gate ⟨g₁, hloc⟩).arg1
            else x₁ * copySize n (fun i => a i.castSucc) +
              ((C n p₁).gate ⟨g₁, hloc⟩).arg1
          else 0) =
          (if (if h : g₂ < (C n p₂).numGates then
                ((C n p₂).gate ⟨g₂, h⟩).tag else 0) ≤ 1 then
            (if h : g₂ < (C n p₂).numGates then
              ((C n p₂).gate ⟨g₂, h⟩).arg1 else 0)
          else x₂ * copySize n (fun i => a i.castSucc) +
            (if h : g₂ < (C n p₂).numGates then
              ((C n p₂).gate ⟨g₂, h⟩).arg1 else 0)) := by
        rintro p _ rfl g _ rfl x _ rfl
        by_cases h : g < (C n p).numGates <;> simp [h]
      exact harg1_congr _ _ (by rw [hfsGL_param, hidx_eq]) _ _ (by rw [hfsGL_last, hloc_eq]) _ _ hidx_eq.symm
    · have hgT : ¬ a (Fin.last k) < cnt n (fun i => a i.castSucc) * copySize n (fun i => a i.castSucc) := by
        intro h; exact hg (by simpa [totalNg] using (hspa_ng n (fun i => a i.castSucc)).symm ▸ h)
      rw [dif_neg hg, if_neg hgT]
  · -- gateArg2
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hgIdx htotalNg_w
        (registerComputable_ifLe _ _ _ _ (cl.1 _ 3) hC_tag
          (cl.2.2.2.1 (k + 1) baseG _ hbaseG hC_arg2)
          (cl.1 _ 0))
        (cl.1 _ 0))
    dsimp only [gIdx, totalNg_w, totalNg]
    by_cases hg : a (Fin.last k) < (shareParArrayCircuit (ni n fun i => a i.castSucc)
        (ho n fun i => a i.castSucc) (cnt n fun i => a i.castSucc)
        (fun i => C n (Fin.snoc (fun j => a j.castSucc) i.1)) (hC_in n _) (hC_out n _)).numGates
    · have hgT : a (Fin.last k) < cnt n (fun i => a i.castSucc) * copySize n (fun i => a i.castSucc) := by
        have h' := hspa_ng n (fun i => a i.castSucc)
        dsimp only [totalNg] at h'; rw [← h']; exact hg
      rw [dif_pos hg, if_pos hgT]
      have hidx_eq : idxG n a = a (Fin.last k) / copySize n (fun i => a i.castSucc) := if_neg (hcs_ne n a)
      have hloc_eq : locG n a = a (Fin.last k) % copySize n (fun i => a i.castSucc) := if_neg (hcs_ne n a)
      dsimp only [baseG, cs_w]
      rw [hspa_arg2]
      have harg2_congr : ∀ (p₁ p₂ : Fin (k + 1) → ℕ) (hp : p₁ = p₂) (g₁ g₂ : ℕ) (hg12 : g₁ = g₂) (x₁ x₂ : ℕ) (hx : x₁ = x₂),
          (if hloc : g₁ < (C n p₁).numGates then
            if 3 ≤ ((C n p₁).gate ⟨g₁, hloc⟩).tag then
              x₁ * copySize n (fun i => a i.castSucc) +
                ((C n p₁).gate ⟨g₁, hloc⟩).arg2
            else 0
          else 0) =
          (if 3 ≤ (if h : g₂ < (C n p₂).numGates then
                ((C n p₂).gate ⟨g₂, h⟩).tag else 0) then
            x₂ * copySize n (fun i => a i.castSucc) +
              (if h : g₂ < (C n p₂).numGates then
                ((C n p₂).gate ⟨g₂, h⟩).arg2 else 0)
          else 0) := by
        rintro p _ rfl g _ rfl x _ rfl
        by_cases h : g < (C n p).numGates <;> simp [h]
      exact harg2_congr _ _ (by rw [hfsGL_param, hidx_eq]) _ _ (by rw [hfsGL_last, hloc_eq]) _ _ hidx_eq.symm
    · have hgT : ¬ a (Fin.last k) < cnt n (fun i => a i.castSucc) * copySize n (fun i => a i.castSucc) := by
        intro h; exact hg (by simpa [totalNg] using (hspa_ng n (fun i => a i.castSucc)).symm ▸ h)
      rw [dif_neg hg, if_neg hgT]
  · -- depth
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hgIdx htotalNg_w hC_depth (cl.1 _ 0))
    dsimp only [gIdx, totalNg_w, totalNg]
    by_cases hg : a (Fin.last k) < (shareParArrayCircuit (ni n fun i => a i.castSucc)
        (ho n fun i => a i.castSucc) (cnt n fun i => a i.castSucc)
        (fun i => C n (Fin.snoc (fun j => a j.castSucc) i.1)) (hC_in n _) (hC_out n _)).numGates
    · have hgT : a (Fin.last k) < cnt n (fun i => a i.castSucc) * copySize n (fun i => a i.castSucc) := by
        have h' := hspa_ng n (fun i => a i.castSucc)
        dsimp only [totalNg] at h'; rw [← h']; exact hg
      rw [dif_pos hg, if_pos hgT]
      rw [hfsGL_param, hfsGL_last]
      have hidx_eq : idxG n a = a (Fin.last k) / copySize n (fun i => a i.castSucc) := if_neg (hcs_ne n a)
      have hloc_eq : locG n a = a (Fin.last k) % copySize n (fun i => a i.castSucc) := if_neg (hcs_ne n a)
      rw [hspa_depth]
      have hdep_congr : ∀ (x₁ x₂ : ℕ) (hx : x₁ = x₂) (g₁ g₂ : ℕ) (hg12 : g₁ = g₂),
          (if h : g₁ < (C n (Fin.snoc (fun i => a i.castSucc) x₁)).numGates then
            (C n (Fin.snoc (fun i => a i.castSucc) x₁)).depth ⟨g₁, h⟩ else 0) =
          (if h : g₂ < (C n (Fin.snoc (fun i => a i.castSucc) x₂)).numGates then
            (C n (Fin.snoc (fun i => a i.castSucc) x₂)).depth ⟨g₂, h⟩ else 0) := by
        rintro _ _ rfl _ _ rfl; rfl
      exact hdep_congr _ _ hidx_eq.symm _ _ hloc_eq.symm
    · have hgT : ¬ a (Fin.last k) < cnt n (fun i => a i.castSucc) * copySize n (fun i => a i.castSucc) := by
        intro h; exact hg (by simpa [totalNg] using (hspa_ng n (fun i => a i.castSucc)).symm ▸ h)
      rw [dif_neg hg, if_neg hgT]
  · -- outputGate
    refine isLogspaceComputableFn_congr (fun n a => ?_)
      (registerComputable_ifLt _ _ _ _ hgIdx htotalNo_w
        (cl.2.2.2.1 (k + 1) _ _ (cl.2.2.2.2.2.1 (k + 1) idxO cs_w hidxO hcs_w) hC_out_comp)
        (cl.1 _ 0))
    dsimp only [gIdx, totalNo_w, totalNo]
    by_cases ho_lt : a (Fin.last k) < (shareParArrayCircuit (ni n fun i => a i.castSucc)
        (ho n fun i => a i.castSucc) (cnt n fun i => a i.castSucc)
        (fun i => C n (Fin.snoc (fun j => a j.castSucc) i.1)) (hC_in n _) (hC_out n _)).numOutputs
    · have hoT : a (Fin.last k) < cnt n (fun i => a i.castSucc) * ho n (fun i => a i.castSucc) := ho_lt
      have ho_ne : ho n (fun i => a i.castSucc) ≠ 0 := by
        intro hz; rw [hz, mul_zero] at hoT; exact Nat.not_lt_zero _ hoT
      have hidxO_eq : idxO n a = a (Fin.last k) / ho n (fun i => a i.castSucc) := if_neg ho_ne
      have hremO_eq : remO n a = a (Fin.last k) % ho n (fun i => a i.castSucc) := if_neg ho_ne
      rw [dif_pos ho_lt, if_pos hoT]
      rw [hfsOR_param, hfsOR_last]
      dsimp only [shareParArrayCircuit]
      rw [dif_neg ho_ne]; simp only [hng_eq]
      simp only [hidxO_eq, hremO_eq]
      have hdiv_lt : a (Fin.last k) / ho n (fun i => a i.castSucc) < cnt n (fun i => a i.castSucc) :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hoT)
      have hrem_lt : a (Fin.last k) % ho n (fun i => a i.castSucc) <
          (C n (Fin.snoc (fun i => a i.castSucc) (a (Fin.last k) / ho n fun i => a i.castSucc))).numOutputs := by
        rw [hC_out n (fun i => a i.castSucc) ⟨_, hdiv_lt⟩]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero ho_ne)
      rw [dif_pos hrem_lt]; dsimp only [cs_w, copySize]
      refine congrArg (fun z => (a (Fin.last k) / ho n (fun i => a i.castSucc)) * max (ng n (fun i => a i.castSucc)) 1 + z) ?_
      have hout_congr : ∀ (x₁ x₂ : ℕ) (hx : x₁ = x₂)
          (h1 : a (Fin.last k) % ho n (fun i => a i.castSucc) < (C n (Fin.snoc (fun i => a i.castSucc) x₁)).numOutputs)
          (h2 : a (Fin.last k) % ho n (fun i => a i.castSucc) < (C n (Fin.snoc (fun i => a i.castSucc) x₂)).numOutputs),
          ((C n (Fin.snoc (fun i => a i.castSucc) x₁)).outputGate ⟨_, h1⟩).1 =
          ((C n (Fin.snoc (fun i => a i.castSucc) x₂)).outputGate ⟨_, h2⟩).1 := by
        rintro _ _ rfl _ _; rfl
      exact hout_congr _ _ hidxO_eq.symm _ _
    · have hoT : ¬ a (Fin.last k) < cnt n (fun i => a i.castSucc) * ho n (fun i => a i.castSucc) := ho_lt
      rw [dif_neg ho_lt, if_neg hoT]

/-- Closed-form length of `encodeNatPF x`. -/
def pfLen (x : ℕ) : ℕ := if x = 0 then 1 else 2 * Nat.log 2 x + 3

lemma encodeNatPF_length (x : ℕ) : (encodeNatPF x).length = pfLen x := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    cases x with
    | zero => simp [encodeNatPF, pfLen]
    | succ y =>
      rw [encodeNatPF]
      simp only [List.length_cons, List.length_append, List.length_nil]
      have hdiv : (y + 1) / 2 < y + 1 := Nat.div_lt_self (Nat.succ_pos y) (by decide)
      rw [ih _ hdiv]
      dsimp only [pfLen]
      by_cases hy0 : y = 0
      · subst hy0; simp
      · have hd0 : (y + 1) / 2 ≠ 0 := by omega
        rw [if_neg hd0, if_neg (Nat.succ_ne_zero y)]
        have hlog : Nat.log 2 (y + 1) = Nat.log 2 ((y + 1) / 2) + 1 := by
          rw [Nat.log_of_one_lt_of_le (by decide) (by omega)]
        rw [hlog]; ring

private lemma encodeNatPF_succ (y : ℕ) :
    encodeNatPF (y + 1) = [false, decide ((y + 1) % 2 = 1)] ++ encodeNatPF ((y + 1) / 2) := by
  rw [encodeNatPF]

/-- Closed-form `i`-th bit of `encodeNatPF x` (returned as `Bool`). -/
def pfBitBool (x i : ℕ) : Bool :=
  if i + 1 = pfLen x then true
  else if i % 2 = 0 then false
  else decide ((x / 2 ^ (i / 2)) % 2 = 1)

lemma encodeNatPF_getElem (x i : ℕ) (hi : i < (encodeNatPF x).length) :
    (encodeNatPF x)[i]'hi = pfBitBool x i := by
  induction x using Nat.strong_induction_on generalizing i with
  | ind x ih =>
    cases x with
    | zero =>
      have hi0 : i = 0 := by
        have h1 : i < 1 := by simpa [encodeNatPF_length, pfLen] using hi
        omega
      subst hi0
      simp [encodeNatPF, pfBitBool, pfLen]
    | succ y =>
      have hlen_succ : (encodeNatPF (y + 1)).length = 2 + (encodeNatPF ((y + 1) / 2)).length := by
        rw [encodeNatPF_succ]; simp; omega
      have hlen_pf : pfLen (y + 1) = 2 + pfLen ((y + 1) / 2) := by
        rw [← encodeNatPF_length (y + 1), ← encodeNatPF_length ((y + 1) / 2), hlen_succ]
      cases i with
      | zero =>
        have hge : 1 < pfLen (y + 1) := by dsimp [pfLen]; omega
        simp [encodeNatPF, pfBitBool, show 0 + 1 ≠ pfLen (y + 1) by omega]
      | succ i' =>
        cases i' with
        | zero =>
          have hge : 2 < pfLen (y + 1) := by dsimp [pfLen]; omega
          simp [encodeNatPF, pfBitBool, show 1 + 1 ≠ pfLen (y + 1) by omega]
        | succ i'' =>
          have hrec_lt : (y + 1) / 2 < y + 1 := Nat.div_lt_self (Nat.succ_pos y) (by decide)
          have hi'' : i'' < (encodeNatPF ((y + 1) / 2)).length := by omega
          have heq : (encodeNatPF (y + 1))[i'' + 2]'hi = (encodeNatPF ((y + 1) / 2))[i'']'hi'' := by
            simp only [encodeNatPF_succ]; rfl
          rw [heq, ih _ hrec_lt i'' hi'']
          dsimp only [pfBitBool]
          rw [hlen_pf]
          have h1 : (i'' + 2 + 1 = 2 + pfLen ((y + 1) / 2)) ↔ (i'' + 1 = pfLen ((y + 1) / 2)) := by omega
          have h2 : (i'' + 2) % 2 = i'' % 2 := by omega
          have h3 : (y + 1) / 2 ^ ((i'' + 2) / 2) = ((y + 1) / 2) / 2 ^ (i'' / 2) := by
            rw [show (i'' + 2) / 2 = i'' / 2 + 1 by omega, pow_succ', Nat.div_div_eq_div_mul]
          simp only [h1, h2, h3]

lemma pfLen_isLogspaceComputableFn {k : ℕ} (f : ℕ → (Fin k → ℕ) → ℕ)
    (hf : IsLogspaceComputableFn k f) :
    IsLogspaceComputableFn k (fun n p => pfLen (f n p)) := by
  let cl := isLogspaceComputableFn_closure
  exact registerComputable_ifEq f (fun _ _ => 0) (fun _ _ => 1)
    (fun n p => 2 * Nat.log 2 (f n p) + 3) hf (cl.1 k 0) (cl.1 k 1)
    (cl.2.2.2.1 k _ _ (cl.2.2.2.2.2.1 k _ _ (cl.1 k 2) (cl.2.2.2.2.2.2.2.2.1 k f hf)) (cl.1 k 3))

lemma pfBitBool_isLogspaceComputableFn {k : ℕ} (fx fi : ℕ → (Fin k → ℕ) → ℕ)
    (hfx : IsLogspaceComputableFn k fx) (hfi : IsLogspaceComputableFn k fi) :
    IsLogspaceComputableFn k (fun n p =>
      if fi n p < pfLen (fx n p) then if pfBitBool (fx n p) (fi n p) then 1 else 0 else 0) := by
  let cl := isLogspaceComputableFn_closure
  let exp : ℕ → (Fin k → ℕ) → ℕ := fun n p =>
    if fi n p + 1 < pfLen (fx n p) then fi n p / 2 else 0
  have hexp : IsLogspaceComputableFn k exp :=
    registerComputable_ifLt (fun n p => fi n p + 1) (fun n p => pfLen (fx n p))
      (fun n p => fi n p / 2) (fun _ _ => 0)
      (cl.2.2.2.1 k fi _ hfi (cl.1 k 1)) (pfLen_isLogspaceComputableFn fx hfx)
      (cl.2.2.2.2.2.2.1 k fi _ hfi (cl.1 k 2)) (cl.1 k 0)
  have hpow : IsLogspaceComputableFn k (fun n p => 2 ^ exp n p) := by
    refine pow2_of_bound_isLogspaceComputableFn exp (fun n p => max (fx n p) 1) hexp
      (isLogspaceComputableFn_max _ _ hfx (cl.1 k 1)) fun n p => ?_
    dsimp only [exp]
    split_ifs with hlt
    · have hfx0 : fx n p ≠ 0 := by
        intro hz; rw [hz] at hlt; dsimp [pfLen] at hlt; omega
      have hlog : fi n p / 2 ≤ Nat.log 2 (fx n p) := by
        dsimp [pfLen] at hlt; rw [if_neg hfx0] at hlt; omega
      exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hlog)
        (le_trans (Nat.pow_log_le_self 2 hfx0) (le_max_left _ _))
    · rw [pow_zero]; exact le_max_right _ _
  have hdivPow : IsLogspaceComputableFn k (fun n p => fx n p / 2 ^ exp n p) :=
    isLogspaceComputableFn_congr
      (fun n p => (if_neg (Nat.ne_of_gt (pow_pos (by decide : 0 < 2) _))).symm)
      (cl.2.2.2.2.2.2.1 k fx _ hfx hpow)
  have hmod2 : IsLogspaceComputableFn k (fun n p => (fx n p / 2 ^ exp n p) % 2) :=
    isLogspaceComputableFn_congr
      (fun _ _ => (if_neg (by decide : (2 : ℕ) ≠ 0)).symm)
      (cl.2.2.2.2.2.2.2.1 k _ _ hdivPow (cl.1 k 2))
  let rawBit : ℕ → (Fin k → ℕ) → ℕ := fun n p =>
    if fi n p + 1 = pfLen (fx n p) then 1
    else if fi n p % 2 = 0 then 0
    else if (fx n p / 2 ^ exp n p) % 2 = 1 then 1 else 0
  have hraw : IsLogspaceComputableFn k rawBit :=
    registerComputable_ifEq (fun n p => fi n p + 1) (fun n p => pfLen (fx n p)) _ _
      (cl.2.2.2.1 k fi _ hfi (cl.1 k 1)) (pfLen_isLogspaceComputableFn fx hfx) (cl.1 k 1)
      (registerComputable_ifEq (fun n p => fi n p % 2) (fun _ _ => 0) _ _
        (cl.2.2.2.2.2.2.2.1 k fi _ hfi (cl.1 k 2)) (cl.1 k 0) (cl.1 k 0)
        (registerComputable_ifEq _ (fun _ _ => 1) _ _
          hmod2 (cl.1 k 1) (cl.1 k 1) (cl.1 k 0)))
  refine isLogspaceComputableFn_congr (fun n p => ?_)
    (registerComputable_ifLt fi (fun n p => pfLen (fx n p)) rawBit (fun _ _ => 0)
      hfi (pfLen_isLogspaceComputableFn fx hfx) hraw (cl.1 k 0))
  dsimp only [rawBit, exp]
  by_cases hlt : fi n p < pfLen (fx n p)
  · rw [if_pos hlt, if_pos hlt]
    by_cases heq : fi n p + 1 = pfLen (fx n p)
    · simp [pfBitBool, heq]
    · have hlt1 : fi n p + 1 < pfLen (fx n p) := lt_of_le_of_ne hlt heq
      by_cases hb : pfBitBool (fx n p) (fi n p) = true
      · rw [if_pos hb]
        dsimp only [pfBitBool] at hb
        rw [if_neg heq] at hb
        simp only [if_neg heq, if_pos hlt1]
        by_cases heven : fi n p % 2 = 0
        · rw [if_pos heven] at hb; cases hb
        · rw [if_neg heven] at hb; rw [if_neg heven]
          simp only [decide_eq_true_eq] at hb; rw [if_pos hb]
      · rw [if_neg hb]
        dsimp only [pfBitBool] at hb
        rw [if_neg heq] at hb
        simp only [if_neg heq, if_pos hlt1]
        by_cases heven : fi n p % 2 = 0
        · simp [heven]
        · rw [if_neg heven] at hb; rw [if_neg heven]
          simp only [decide_eq_true_eq] at hb; rw [if_neg hb]
  · rw [if_neg hlt, if_neg hlt]

lemma hdrLen_isLogspaceComputableFn {k : ℕ} (fd fm fB : ℕ → (Fin k → ℕ) → ℕ)
    (hd : IsLogspaceComputableFn k fd) (hm : IsLogspaceComputableFn k fm) (hB : IsLogspaceComputableFn k fB) :
    IsLogspaceComputableFn k (fun n p => (encodeHeader (fd n p) (fm n p) (fB n p)).length) := by
  refine isLogspaceComputableFn_congr (fun n p => ?_)
    (isLogspaceComputableFn_closure.2.2.2.1 k _ _
      (isLogspaceComputableFn_closure.2.2.2.1 k _ _
        (pfLen_isLogspaceComputableFn fd hd) (pfLen_isLogspaceComputableFn fm hm))
      (pfLen_isLogspaceComputableFn fB hB))
  simp [encodeHeader, encodeNatPF_length]; ring

private lemma getElem_append3_mid (A B C : List Bool) (i j : ℕ)
    (h1 : A.length ≤ i) (hj : i - A.length = j) (h2 : j < B.length) (h : i < (A ++ B ++ C).length) :
    (A ++ B ++ C)[i]'h = B[j]'h2 := by
  subst hj
  have h12 : i < (A ++ B).length := by simp only [List.length_append]; omega
  rw [List.getElem_append_left h12, List.getElem_append_right h1]

private lemma getElem_append3_right (A B C : List Bool) (i j : ℕ)
    (_h1 : A.length ≤ i) (_h2 : B.length ≤ i - A.length)
    (hj : i - A.length - B.length = j) (h3 : j < C.length) (h : i < (A ++ B ++ C).length) :
    (A ++ B ++ C)[i]'h = C[j]'h3 := by
  subst hj
  have h12 : (A ++ B).length ≤ i := by simp only [List.length_append]; omega
  rw [List.getElem_append_right h12]
  have hcongr : ∀ {a b : ℕ} (ha : a < C.length) (hb : b < C.length), a = b → C[a]'ha = C[b]'hb := by
    intro a b ha hb hab; subst hab; rfl
  exact hcongr _ _ (by simp only [List.length_append, Nat.sub_sub])

lemma hdrBit_isLogspaceComputableFn {k : ℕ} (fd fm fB fi : ℕ → (Fin k → ℕ) → ℕ)
    (hd : IsLogspaceComputableFn k fd) (hm : IsLogspaceComputableFn k fm)
    (hB : IsLogspaceComputableFn k fB) (hi : IsLogspaceComputableFn k fi) :
    IsLogspaceComputableFn k (fun n p =>
      let hdr := encodeHeader (fd n p) (fm n p) (fB n p)
      if h : fi n p < hdr.length then if hdr[fi n p]'h then 1 else 0 else 0) := by
  let l1 := fun n p => pfLen (fd n p)
  let l2 := fun n p => pfLen (fm n p)
  let l12 := fun n p => l1 n p + l2 n p
  have hl1 := pfLen_isLogspaceComputableFn fd hd
  have hl2 := pfLen_isLogspaceComputableFn fm hm
  have hl12 := isLogspaceComputableFn_closure.2.2.2.1 k l1 l2 hl1 hl2
  have hb1 := pfBitBool_isLogspaceComputableFn fd fi hd hi
  have hb2 := pfBitBool_isLogspaceComputableFn fm (fun n p => fi n p - l1 n p) hm
    (isLogspaceComputableFn_closure.2.2.2.2.1 k fi l1 hi hl1)
  have hb3 := pfBitBool_isLogspaceComputableFn fB (fun n p => fi n p - l12 n p) hB
    (isLogspaceComputableFn_closure.2.2.2.2.1 k fi l12 hi hl12)
  refine isLogspaceComputableFn_congr (fun n p => ?_)
    (registerComputable_ifLt fi l1 _ _ hi hl1 hb1
      (registerComputable_ifLt fi l12 _ _ hi hl12 hb2 hb3))
  dsimp only [l12, l1, l2]
  have hel1 : (encodeNatPF (fd n p)).length = pfLen (fd n p) := encodeNatPF_length _
  have hel2 : (encodeNatPF (fm n p)).length = pfLen (fm n p) := encodeNatPF_length _
  have hel3 : (encodeNatPF (fB n p)).length = pfLen (fB n p) := encodeNatPF_length _
  by_cases hlt : fi n p < (encodeHeader (fd n p) (fm n p) (fB n p)).length
  · rw [dif_pos hlt]
    have hlt' : fi n p < pfLen (fd n p) + pfLen (fm n p) + pfLen (fB n p) := by
      have hlen : (encodeHeader (fd n p) (fm n p) (fB n p)).length =
          pfLen (fd n p) + pfLen (fm n p) + pfLen (fB n p) := by
        simp [encodeHeader, hel1, hel2, hel3]; ring
      omega
    by_cases h1 : fi n p < pfLen (fd n p)
    · rw [if_pos h1, if_pos h1]
      have h1e : fi n p < (encodeNatPF (fd n p)).length := by omega
      have hget : (encodeHeader (fd n p) (fm n p) (fB n p))[fi n p]'hlt =
          (encodeNatPF (fd n p))[fi n p]'h1e := by
        simp [encodeHeader, List.getElem_append_left h1e]
      rw [hget, encodeNatPF_getElem]
    · rw [if_neg h1]
      by_cases h2 : fi n p < pfLen (fd n p) + pfLen (fm n p)
      · rw [if_pos h2, if_pos (by omega : fi n p - pfLen (fd n p) < pfLen (fm n p))]
        have h2e : fi n p - pfLen (fd n p) < (encodeNatPF (fm n p)).length := by omega
        have hget : (encodeHeader (fd n p) (fm n p) (fB n p))[fi n p]'hlt =
            (encodeNatPF (fm n p))[fi n p - pfLen (fd n p)]'h2e :=
          getElem_append3_mid (encodeNatPF _) (encodeNatPF _) (encodeNatPF _) (fi n p) _
            (by omega) (by omega) h2e hlt
        rw [hget, encodeNatPF_getElem]
      · rw [if_neg h2, if_pos (by omega : fi n p - (pfLen (fd n p) + pfLen (fm n p)) < pfLen (fB n p))]
        have h3e : fi n p - (pfLen (fd n p) + pfLen (fm n p)) < (encodeNatPF (fB n p)).length := by omega
        have hget : (encodeHeader (fd n p) (fm n p) (fB n p))[fi n p]'hlt =
            (encodeNatPF (fB n p))[fi n p - (pfLen (fd n p) + pfLen (fm n p))]'h3e :=
          getElem_append3_right (encodeNatPF _) (encodeNatPF _) (encodeNatPF _) (fi n p) _
            (by omega) (by omega) (by rw [hel1, hel2, Nat.sub_sub]) h3e hlt
        rw [hget, encodeNatPF_getElem]
  · rw [dif_neg hlt]
    have hge : pfLen (fd n p) + pfLen (fm n p) + pfLen (fB n p) ≤ fi n p := by
      have hlen : (encodeHeader (fd n p) (fm n p) (fB n p)).length =
          pfLen (fd n p) + pfLen (fm n p) + pfLen (fB n p) := by
        simp [encodeHeader, hel1, hel2, hel3]; ring
      omega
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma encLen_isLogspaceComputableFn {k : ℕ} (fd fm fB : ℕ → (Fin k → ℕ) → ℕ)
    (hd : IsLogspaceComputableFn k fd) (hm : IsLogspaceComputableFn k fm) (hB : IsLogspaceComputableFn k fB) :
    IsLogspaceComputableFn k (fun n p => encLen (fd n p) (fm n p) (fB n p)) := by
  let cl := isLogspaceComputableFn_closure
  exact isLogspaceComputableFn_congr (fun n p => (encLen_eq _ _ _).symm)
    (cl.2.2.2.1 k _ _ (hdrLen_isLogspaceComputableFn fd fm fB hd hm hB)
      (cl.2.2.2.2.2.1 k _ _
        (cl.2.2.2.2.2.1 k (fun n p => fm n p * fd n p) fd (cl.2.2.2.2.2.1 k fm fd hm hd) hd)
        (cl.2.2.2.1 k _ _ (cl.2.2.2.2.2.1 k _ fB (cl.1 k 2) hB) (cl.1 k 1))))

private lemma list_flatMap_congr {α β : Type*} (l : List α) (f g : α → List β)
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

private lemma list_filterMap_congr {α β : Type*} (l : List α) (f g : α → Option β)
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons]
    rw [h x (by simp)]
    cases g x <;> simp [ih (fun y hy => h y (by simp [hy]))]

private lemma list_range_mul_eq (A B : ℕ) :
    List.range (A * B) = (List.range A).flatMap fun a => (List.range B).map fun b => a * B + b := by
  induction A with
  | zero => simp
  | succ A' ih =>
    rw [Nat.succ_mul, List.range_add, ih, List.range_succ, List.flatMap_append]
    simp

lemma matchingTriples_map_val (N : ℕ) :
    (matchingTriples N).map Subtype.val =
      (List.range (N * N * N)).filterMap fun t =>
        let d := t / (N * N) + 1
        let m := (t / N) % N + 1
        let B := t % N + 1
        if encLen d m B = N then some (d, m, B) else none := by
  have hL : (matchingTriples N).map Subtype.val =
      (List.range N).flatMap fun d0 =>
        (List.range N).flatMap fun m0 =>
          (List.range N).filterMap fun B0 =>
            if encLen (d0 + 1) (m0 + 1) (B0 + 1) = N then some (d0 + 1, m0 + 1, B0 + 1) else none := by
    unfold matchingTriples
    simp only [List.map_flatMap]
    refine list_flatMap_congr _ _ _ fun d0 _ => ?_
    refine list_flatMap_congr _ _ _ fun m0 _ => ?_
    induction (List.range N) with
    | nil => rfl
    | cons B0 Bs ih =>
      simp only [List.filterMap_cons]
      by_cases h : encLen (d0 + 1) (m0 + 1) (B0 + 1) = N
      · rw [dif_pos h, if_pos h]; simp only [List.map_cons, ih]
      · rw [dif_neg h, if_neg h]; exact ih
  rw [hL]
  have hsplit : List.range (N * N * N) =
      (List.range N).flatMap fun d0 =>
        (List.range N).flatMap fun m0 =>
          (List.range N).map fun B0 => d0 * (N * N) + (m0 * N + B0) := by
    rw [show N * N * N = N * (N * N) by ring, list_range_mul_eq N (N * N)]
    refine list_flatMap_congr _ _ _ fun d0 _ => ?_
    rw [list_range_mul_eq N N, List.map_flatMap]
    refine list_flatMap_congr _ _ _ fun m0 _ => ?_
    simp only [List.map_map]
    refine List.map_congr_left fun B0 _ => by dsimp only [Function.comp_def]
  rw [hsplit, List.filterMap_flatMap]
  refine list_flatMap_congr _ _ _ fun d0 hd0 => ?_
  rw [List.filterMap_flatMap]
  refine list_flatMap_congr _ _ _ fun m0 hm0 => ?_
  rw [List.filterMap_map]
  refine list_filterMap_congr _ _ _ fun B0 hB0 => ?_
  have hd0' : d0 < N := List.mem_range.mp hd0
  have hm0' : m0 < N := List.mem_range.mp hm0
  have hB0' : B0 < N := List.mem_range.mp hB0
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hB0'
  have hmB_lt : m0 * N + B0 < N * N := by nlinarith
  have hd_eq : (d0 * (N * N) + (m0 * N + B0)) / (N * N) = d0 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.mul_pos hNpos hNpos), Nat.div_eq_of_lt hmB_lt, Nat.zero_add]
  have hm_eq : ((d0 * (N * N) + (m0 * N + B0)) / N) % N = m0 := by
    have hstep1 : (d0 * (N * N) + (m0 * N + B0)) / N = d0 * N + m0 := by
      have h1 : d0 * (N * N) + (m0 * N + B0) = B0 + (d0 * N + m0) * N := by ring
      rw [h1, Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt hB0', Nat.zero_add]
    rw [hstep1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm0']
  have hB_eq : (d0 * (N * N) + (m0 * N + B0)) % N = B0 := by
    have h1 : d0 * (N * N) + (m0 * N + B0) = B0 + (d0 * N + m0) * N := by ring
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hB0']
  dsimp only [Function.comp_def]; rw [hd_eq, hm_eq, hB_eq]

lemma matchingTriples_length_isLogspaceComputableFn :
    IsLogspaceComputableFn 0 (fun N _ => (matchingTriples N).length) := by
  let cl := isLogspaceComputableFn_closure
  let step : ℕ → (Fin 2 → ℕ) → ℕ := fun N x =>
    let t := x 0; let acc := x 1
    let d := (if N * N = 0 then 0 else t / (N * N)) + 1
    let m := (if N = 0 then 0 else (t / N) % N) + 1
    let B := (if N = 0 then 0 else t % N) + 1
    if encLen d m B = N then acc + 1 else acc
  have hstep : IsLogspaceComputableFn 2 step := by
    have hN := cl.2.2.1 2
    have ht := cl.2.1 2 0
    have hacc := cl.2.1 2 1
    have hNN := cl.2.2.2.2.2.1 2 _ _ hN hN
    have hd : IsLogspaceComputableFn 2 (fun N x => (if N * N = 0 then 0 else x 0 / (N * N)) + 1) :=
      cl.2.2.2.1 2 _ _ (cl.2.2.2.2.2.2.1 2 _ _ ht hNN) (cl.1 2 1)
    have ht_divN : IsLogspaceComputableFn 2 (fun N x => if N = 0 then 0 else x 0 / N) :=
      cl.2.2.2.2.2.2.1 2 _ _ ht hN
    have hm : IsLogspaceComputableFn 2 (fun N x => (if N = 0 then 0 else (x 0 / N) % N) + 1) :=
      cl.2.2.2.1 2 _ _
        (isLogspaceComputableFn_congr
          (fun N x => by by_cases h0 : N = 0 <;> simp [h0])
          (cl.2.2.2.2.2.2.2.1 2 _ _ ht_divN hN))
        (cl.1 2 1)
    have hB : IsLogspaceComputableFn 2 (fun N x => (if N = 0 then 0 else x 0 % N) + 1) :=
      cl.2.2.2.1 2 _ _ (cl.2.2.2.2.2.2.2.1 2 _ _ ht hN) (cl.1 2 1)
    exact registerComputable_ifEq _ (fun N _ => N) _ _
      (encLen_isLogspaceComputableFn _ _ _ hd hm hB) hN
      (cl.2.2.2.1 2 _ _ hacc (cl.1 2 1)) hacc
  let bound : ℕ → (Fin 0 → ℕ) → ℕ := fun N _ => N * N * N
  have hbound : IsLogspaceComputableFn 0 bound :=
    cl.2.2.2.2.2.1 0 _ _ (cl.2.2.2.2.2.1 0 _ _ (cl.2.2.1 0) (cl.2.2.1 0)) (cl.2.2.1 0)
  have hstep_val : ∀ N t acc, step N (Fin.snoc (Fin.snoc ![] t) acc) =
      if encLen ((if N * N = 0 then 0 else t / (N * N)) + 1)
        ((if N = 0 then 0 else (t / N) % N) + 1)
        ((if N = 0 then 0 else t % N) + 1) = N then acc + 1 else acc := by
    intro N t acc; dsimp [step]; simp [Fin.snoc]
  have hinv : ∀ N T,
      Nat.rec (motive := fun _ => ℕ) 0 (fun t acc => step N (Fin.snoc (Fin.snoc ![] t) acc)) T ≤ T ∧
      (0 < N → Nat.rec (motive := fun _ => ℕ) 0 (fun t acc => step N (Fin.snoc (Fin.snoc ![] t) acc)) T =
        ((List.range T).filterMap fun t =>
          let d := t / (N * N) + 1; let m := (t / N) % N + 1; let B := t % N + 1
          if encLen d m B = N then some (d, m, B) else none).length) := by
    intro N T
    induction T with
    | zero => exact ⟨le_rfl, fun _ => rfl⟩
    | succ T' ih =>
      refine ⟨?_, fun hN => ?_⟩
      · have hs := hstep_val N T' (Nat.rec (motive := fun _ => ℕ) 0 (fun t acc => step N (Fin.snoc (Fin.snoc ![] t) acc)) T')
        change step N (Fin.snoc (Fin.snoc ![] T') _) ≤ T' + 1; rw [hs]; split_ifs <;> omega
      · have hs := hstep_val N T' (Nat.rec (motive := fun _ => ℕ) 0 (fun t acc => step N (Fin.snoc (Fin.snoc ![] t) acc)) T')
        have hNN : N * N ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hN hN)
        have hNne : N ≠ 0 := Nat.ne_of_gt hN
        change step N (Fin.snoc (Fin.snoc ![] T') _) = _
        rw [hs]
        simp only [hNN, hNne, ↓reduceIte, List.range_succ, List.filterMap_append, List.length_append,
          List.filterMap_cons, List.filterMap_nil, ih.2 hN]
        by_cases h : encLen (T' / (N * N) + 1) ((T' / N) % N + 1) (T' % N + 1) = N
        · rw [if_pos h, if_pos h]; simp
        · rw [if_neg h, if_neg h]; simp
  have hacc_bnd : ∀ K, ∃ Kacc, ∀ N (a : Fin 0 → ℕ), (∀ j, a j < (N + 2) ^ K) →
      ∀ i ≤ bound N a, Nat.rec (motive := fun _ => ℕ) 0 (fun m acc => step N (Fin.snoc (Fin.snoc a m) acc)) i < (N + 2) ^ Kacc := by
    intro K; refine ⟨3, fun N a _ i hi => ?_⟩
    have ha : a = ![] := Subsingleton.elim _ _
    subst ha
    have hle := (hinv N i).1
    have hi3 : i ≤ N * N * N := hi
    calc Nat.rec (motive := fun _ => ℕ) 0 (fun m acc => step N (Fin.snoc (Fin.snoc ![] m) acc)) i ≤ i := hle
      _ ≤ N * N * N := hi3
      _ < (N + 2) ^ 3 := by nlinarith
  refine isLogspaceComputableFn_congr (fun N a => ?_)
    (cl.2.2.2.2.2.2.2.2.2.2 0 bound step hbound hstep hacc_bnd)
  have ha : a = ![] := Subsingleton.elim _ _
  subst ha
  by_cases hN0 : N = 0
  · subst hN0; simp [matchingTriples, bound]
  · rw [← List.length_map Subtype.val, matchingTriples_map_val]
    exact ((hinv N (N * N * N)).2 (Nat.pos_of_ne_zero hN0)).symm

lemma matchingTriples_triple_isLogspaceComputableFn :
    ∃ (fd fm fB : ℕ → (Fin 1 → ℕ) → ℕ),
      IsLogspaceComputableFn 1 fd ∧
      IsLogspaceComputableFn 1 fm ∧
      IsLogspaceComputableFn 1 fB ∧
      ∀ N k (hk : k < (matchingTriples N).length),
        let t := ((matchingTriples N)[k]'hk).1
        fd N (fun _ => k) = t.1 ∧ fm N (fun _ => k) = t.2.1 ∧ fB N (fun _ => k) = t.2.2 := by
  let cl := isLogspaceComputableFn_closure
  let step : ℕ → (Fin 3 → ℕ) → ℕ := fun N x =>
    let k := x 0; let t := x 1; let acc := x 2
    let M := N * N * N + 1
    let cnt := acc / M
    let found := acc % M
    let d := (if N * N = 0 then 0 else t / (N * N)) + 1
    let m := (if N = 0 then 0 else (t / N) % N) + 1
    let B := (if N = 0 then 0 else t % N) + 1
    if encLen d m B = N then
      if cnt = k then (cnt + 1) * M + t else (cnt + 1) * M + found
    else acc
  have hstep : IsLogspaceComputableFn 3 step := by
    have hN := cl.2.2.1 3
    have hk := cl.2.1 3 0
    have ht := cl.2.1 3 1
    have hacc := cl.2.1 3 2
    have hNN := cl.2.2.2.2.2.1 3 _ _ hN hN
    have hM : IsLogspaceComputableFn 3 (fun N _ => N * N * N + 1) :=
      cl.2.2.2.1 3 _ _ (cl.2.2.2.2.2.1 3 _ _ hNN hN) (cl.1 3 1)
    have hM_nz : ∀ N (x : Fin 3 → ℕ), N * N * N + 1 ≠ 0 := fun N _ => Nat.succ_ne_zero _
    have hcnt : IsLogspaceComputableFn 3 (fun N x => x 2 / (N * N * N + 1)) :=
      isLogspaceComputableFn_congr (fun N x => (if_neg (hM_nz N x)).symm)
        (cl.2.2.2.2.2.2.1 3 _ _ hacc hM)
    have hfound : IsLogspaceComputableFn 3 (fun N x => x 2 % (N * N * N + 1)) :=
      isLogspaceComputableFn_congr (fun N x => (if_neg (hM_nz N x)).symm)
        (cl.2.2.2.2.2.2.2.1 3 _ _ hacc hM)
    have hd : IsLogspaceComputableFn 3 (fun N x => (if N * N = 0 then 0 else x 1 / (N * N)) + 1) :=
      cl.2.2.2.1 3 _ _ (cl.2.2.2.2.2.2.1 3 _ _ ht hNN) (cl.1 3 1)
    have ht_divN : IsLogspaceComputableFn 3 (fun N x => if N = 0 then 0 else x 1 / N) :=
      cl.2.2.2.2.2.2.1 3 _ _ ht hN
    have hm : IsLogspaceComputableFn 3 (fun N x => (if N = 0 then 0 else (x 1 / N) % N) + 1) :=
      cl.2.2.2.1 3 _ _
        (isLogspaceComputableFn_congr
          (fun N x => by by_cases h0 : N = 0 <;> simp [h0])
          (cl.2.2.2.2.2.2.2.1 3 _ _ ht_divN hN))
        (cl.1 3 1)
    have hB : IsLogspaceComputableFn 3 (fun N x => (if N = 0 then 0 else x 1 % N) + 1) :=
      cl.2.2.2.1 3 _ _ (cl.2.2.2.2.2.2.2.1 3 _ _ ht hN) (cl.1 3 1)
    exact registerComputable_ifEq _ (fun N _ => N) _ _
      (encLen_isLogspaceComputableFn _ _ _ hd hm hB) hN
      (registerComputable_ifEq _ (fun _ x => x 0) _ _ hcnt hk
        (cl.2.2.2.1 3 _ _ (cl.2.2.2.2.2.1 3 _ _ (cl.2.2.2.1 3 _ _ hcnt (cl.1 3 1)) hM) ht)
        (cl.2.2.2.1 3 _ _ (cl.2.2.2.2.2.1 3 _ _ (cl.2.2.2.1 3 _ _ hcnt (cl.1 3 1)) hM) hfound))
      hacc
  let bound : ℕ → (Fin 1 → ℕ) → ℕ := fun N _ => N * N * N
  have hbound : IsLogspaceComputableFn 1 bound :=
    cl.2.2.2.2.2.1 1 _ _ (cl.2.2.2.2.2.1 1 _ _ (cl.2.2.1 1) (cl.2.2.1 1)) (cl.2.2.1 1)
  have hstep_val : ∀ N k t acc, step N (Fin.snoc (Fin.snoc (fun _ : Fin 1 => k) t) acc) =
      if encLen ((if N * N = 0 then 0 else t / (N * N)) + 1)
          ((if N = 0 then 0 else (t / N) % N) + 1)
          ((if N = 0 then 0 else t % N) + 1) = N then
        if acc / (N * N * N + 1) = k then (acc / (N * N * N + 1) + 1) * (N * N * N + 1) + t
        else (acc / (N * N * N + 1) + 1) * (N * N * N + 1) + acc % (N * N * N + 1)
      else acc := by
    intro N k t acc; dsimp [step]; simp [Fin.snoc]
  have hinv : ∀ N k T, T ≤ N * N * N →
      let M := N * N * N + 1
      let L := (List.range T).filterMap fun t =>
        let d := (if N * N = 0 then 0 else t / (N * N)) + 1
        let m := (if N = 0 then 0 else (t / N) % N) + 1
        let B := (if N = 0 then 0 else t % N) + 1
        if encLen d m B = N then some t else none
      let acc := Nat.rec (motive := fun _ => ℕ) 0 (fun t a => step N (Fin.snoc (Fin.snoc (fun _ : Fin 1 => k) t) a)) T
      acc / M = L.length ∧ L.length ≤ T ∧ acc % M < M ∧
      (∀ hk : k < L.length, acc % M = L[k]'hk) := by
    intro N k T hT
    induction T with
    | zero => exact ⟨Nat.zero_div _, le_rfl, Nat.zero_lt_succ _, fun hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ T' ih =>
      obtain ⟨ih_cnt, ih_len, ih_mod, ih_get⟩ := ih (Nat.le_of_succ_le hT)
      have hs := hstep_val N k T' (Nat.rec (motive := fun _ => ℕ) 0 (fun t a => step N (Fin.snoc (Fin.snoc (fun _ : Fin 1 => k) t) a)) T')
      have hM_pos : 0 < N * N * N + 1 := Nat.succ_pos _
      have hT'_lt : T' < N * N * N + 1 := by omega
      have hN : 0 < N := by
        by_contra h0
        have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
        rw [hN0] at hT; simp at hT
      have hNN : N * N ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hN hN)
      have hNne : N ≠ 0 := Nat.ne_of_gt hN
      simp only [hNN, hNne, ↓reduceIte] at hs ih_cnt ih_len ih_get ⊢
      rw [hs]
      simp only [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      split_ifs with henc hck
      · dsimp only; simp only [List.length_append, List.length_singleton]; rw [ih_cnt]
        refine ⟨?_, by omega, ?_, fun hk => ?_⟩
        · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM_pos, Nat.div_eq_of_lt hT'_lt, Nat.zero_add]
        · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hT'_lt]; exact hT'_lt
        · have hkeq : k = (List.range T' |>.filterMap _).length := (ih_cnt.symm.trans hck).symm
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hT'_lt]
          simp [hkeq]
      · dsimp only; simp only [List.length_append, List.length_singleton]; rw [ih_cnt]
        refine ⟨?_, by omega, ?_, fun hk => ?_⟩
        · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM_pos, Nat.div_eq_of_lt ih_mod, Nat.zero_add]
        · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ih_mod]; exact ih_mod
        · have hk' := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) (by rw [ih_cnt] at hck; exact Ne.symm hck)
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ih_mod, ih_get hk', List.getElem_append_left hk']
      · simp only [List.append_nil]
        exact ⟨ih_cnt, Nat.le_succ_of_le ih_len, ih_mod, ih_get⟩
  have hacc_bnd : ∀ K, ∃ Kacc, ∀ N (a : Fin 1 → ℕ), (∀ j, a j < (N + 2) ^ K) →
      ∀ i ≤ bound N a, Nat.rec (motive := fun _ => ℕ) 0 (fun m acc => step N (Fin.snoc (Fin.snoc a m) acc)) i < (N + 2) ^ Kacc := by
    intro K; refine ⟨7, fun N a _ i hi => ?_⟩
    have ha : a = (fun _ => a 0) := funext fun j => by rw [Fin.fin_one_eq_zero j]
    rw [ha]
    obtain ⟨hcnt, hlen, hmod, _⟩ := hinv N (a 0) i hi
    have hM := Nat.div_add_mod (Nat.rec (motive := fun _ => ℕ) 0 (fun t a_1 => step N (Fin.snoc (Fin.snoc (fun _ => a 0) t) a_1)) i) (N * N * N + 1)
    have hle1 : Nat.rec (motive := fun _ => ℕ) 0 (fun t a_1 => step N (Fin.snoc (Fin.snoc (fun _ => a 0) t) a_1)) i / (N * N * N + 1) ≤ N * N * N := by
      calc _ = _ := hcnt
        _ ≤ i := hlen
        _ ≤ N * N * N := hi
    have hle2 : Nat.rec (motive := fun _ => ℕ) 0 (fun t a_1 => step N (Fin.snoc (Fin.snoc (fun _ => a 0) t) a_1)) i <
        (N * N * N + 1) * (N * N * N + 1) := by
      nlinarith
    calc _ < (N * N * N + 1) * (N * N * N + 1) := hle2
      _ < (N + 2) ^ 7 := by nlinarith
  let foundIdx : ℕ → (Fin 1 → ℕ) → ℕ := fun N a =>
    Nat.rec (motive := fun _ => ℕ) 0 (fun m acc => step N (Fin.snoc (Fin.snoc a m) acc)) (bound N a) % (N * N * N + 1)
  have hfoundIdx : IsLogspaceComputableFn 1 foundIdx :=
    isLogspaceComputableFn_congr (fun N a => (if_neg (Nat.succ_ne_zero _)).symm)
      (cl.2.2.2.2.2.2.2.1 1 _ _
        (cl.2.2.2.2.2.2.2.2.2.2 1 bound step hbound hstep hacc_bnd)
        (cl.2.2.2.1 1 _ _ (cl.2.2.2.2.2.1 1 _ _ (cl.2.2.2.2.2.1 1 _ _ (cl.2.2.1 1) (cl.2.2.1 1)) (cl.2.2.1 1)) (cl.1 1 1)))
  let fd : ℕ → (Fin 1 → ℕ) → ℕ := fun N a => (if N * N = 0 then 0 else foundIdx N a / (N * N)) + 1
  let fm : ℕ → (Fin 1 → ℕ) → ℕ := fun N a => (if N = 0 then 0 else (foundIdx N a / N) % N) + 1
  let fB : ℕ → (Fin 1 → ℕ) → ℕ := fun N a => (if N = 0 then 0 else foundIdx N a % N) + 1
  refine ⟨fd, fm, fB, ?_, ?_, ?_, ?_⟩
  · exact cl.2.2.2.1 1 _ _ (cl.2.2.2.2.2.2.1 1 foundIdx _ hfoundIdx (cl.2.2.2.2.2.1 1 _ _ (cl.2.2.1 1) (cl.2.2.1 1))) (cl.1 1 1)
  · have hf_divN : IsLogspaceComputableFn 1 (fun N a => if N = 0 then 0 else foundIdx N a / N) :=
      cl.2.2.2.2.2.2.1 1 foundIdx _ hfoundIdx (cl.2.2.1 1)
    exact cl.2.2.2.1 1 _ _
      (isLogspaceComputableFn_congr
        (fun N a => by by_cases h0 : N = 0 <;> simp [h0])
        (cl.2.2.2.2.2.2.2.1 1 _ _ hf_divN (cl.2.2.1 1)))
      (cl.1 1 1)
  · exact cl.2.2.2.1 1 _ _ (cl.2.2.2.2.2.2.2.1 1 foundIdx _ hfoundIdx (cl.2.2.1 1)) (cl.1 1 1)
  · intro N k hk
    have hN0 : N ≠ 0 := by
      intro hz; subst hz; simp [matchingTriples] at hk
    have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    have hNN : N * N ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hNpos hNpos)
    obtain ⟨_, _, _, hget⟩ := hinv N k (N * N * N) le_rfl
    have hk_map0 : k < ((matchingTriples N).map Subtype.val).length := by
      rw [List.length_map]; exact hk
    let fMap : ℕ → Option (ℕ × ℕ × ℕ) := fun t =>
      let d := t / (N * N) + 1; let m := (t / N) % N + 1; let B := t % N + 1
      if encLen d m B = N then some (d, m, B) else none
    let fIdx : ℕ → Option ℕ := fun t =>
      let d := (if N * N = 0 then 0 else t / (N * N)) + 1
      let m := (if N = 0 then 0 else (t / N) % N) + 1
      let B := (if N = 0 then 0 else t % N) + 1
      if encLen d m B = N then some t else none
    have hk_map : k < ((List.range (N * N * N)).filterMap fMap).length := by
      rw [← matchingTriples_map_val]; exact hk_map0
    have hmap_L : (List.range (N * N * N)).filterMap fMap =
        ((List.range (N * N * N)).filterMap fIdx).map fun t => (t / (N * N) + 1, (t / N) % N + 1, t % N + 1) := by
      rw [List.map_filterMap]
      refine list_filterMap_congr _ _ _ fun t _ => ?_
      dsimp only [fMap, fIdx, Option.map]
      simp only [hNN, hN0, ↓reduceIte]
      by_cases h : encLen (t / (N * N) + 1) ((t / N) % N + 1) (t % N + 1) = N
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]
    have hk_idx : k < ((List.range (N * N * N)).filterMap fIdx).length := by
      rw [hmap_L, List.length_map] at hk_map; exact hk_map
    have hfound_eq : foundIdx N (fun _ => k) = ((List.range (N * N * N)).filterMap fIdx)[k]'hk_idx :=
      hget hk_idx
    have hval_eq : ((matchingTriples N)[k]'hk).1 = (((matchingTriples N).map Subtype.val)[k]'hk_map0) := by
      rw [List.getElem_map]
    have hget_list_eq : ∀ {xs ys : List (ℕ × ℕ × ℕ)} (heq : xs = ys) (hi : k < xs.length),
        xs[k]'hi = ys[k]'(heq ▸ hi) := by
      intro xs ys heq hi; subst heq; rfl
    have hmatch_eq : (((matchingTriples N).map Subtype.val)[k]'hk_map0) =
        ((List.range (N * N * N)).filterMap fMap)[k]'hk_map :=
      hget_list_eq (matchingTriples_map_val N) hk_map0
    have hget_map : ((List.range (N * N * N)).filterMap fMap)[k]'hk_map =
        (foundIdx N (fun _ => k) / (N * N) + 1, (foundIdx N (fun _ => k) / N) % N + 1, foundIdx N (fun _ => k) % N + 1) := by
      simp only [hmap_L, List.getElem_map, hfound_eq]
    dsimp only [fd, fm, fB]
    simp only [hNN, hN0, ↓reduceIte]
    rw [hval_eq, hmatch_eq, hget_map]
    exact ⟨rfl, rfl, rfl⟩



/-! ### Part B: Circuit size, depth, and semantic evaluation lemmas -/

lemma foldl_max_le (l : List ℕ) (a b : ℕ) (ha : a ≤ b) (hl : ∀ x ∈ l, x ≤ b) :
    l.foldl max a ≤ b := by
  induction l generalizing a with
  | nil => exact ha
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact ih (max a y) (max_le ha (hl y List.mem_cons_self))
      fun z hz => hl z (List.mem_cons_of_mem y hz)

lemma constCircuit_size (ni no : ℕ) (v : Fin no → Bool) :
    (constCircuit ni no v).size = no := rfl

lemma constCircuit_circuitDepth (ni no : ℕ) (v : Fin no → Bool) :
    (constCircuit ni no v).circuitDepth = 0 :=
  Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => le_rfl)

lemma constCircuit_eval (ni no : ℕ) (v : Fin no → Bool)
    (x : Fin (constCircuit ni no v).numInputs → Bool) (o : Fin (constCircuit ni no v).numOutputs) :
    (constCircuit ni no v).eval x o = v o := by
  rw [BoolCircuit.eval, BoolCircuit.evalGate_eq]; rfl

lemma wirePermCircuit_size (ni no : ℕ) (f : Fin no → Fin ni) :
    (wirePermCircuit ni no f).size = no := rfl

lemma wirePermCircuit_circuitDepth (ni no : ℕ) (f : Fin no → Fin ni) :
    (wirePermCircuit ni no f).circuitDepth = 0 :=
  Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => le_rfl)

lemma wirePermCircuit_eval (ni no : ℕ) (f : Fin no → Fin ni)
    (x : Fin (wirePermCircuit ni no f).numInputs → Bool) (o : Fin (wirePermCircuit ni no f).numOutputs) :
    (wirePermCircuit ni no f).eval x o = x (f o) := by
  rw [BoolCircuit.eval, BoolCircuit.evalGate_eq]; rfl

lemma bitwiseNotCircuit_size (b : ℕ) : (bitwiseNotCircuit b).size = 2 * b := rfl

lemma bitwiseNotCircuit_circuitDepth (b : ℕ) : (bitwiseNotCircuit b).circuitDepth ≤ 1 := by
  refine Finset.sup_le fun g _ => ?_
  simp only [bitwiseNotCircuit]
  split_ifs <;> omega

lemma bitwiseNotCircuit_eval (b : ℕ) (x : Fin (bitwiseNotCircuit b).numInputs → Bool)
    (o : Fin (bitwiseNotCircuit b).numOutputs) :
    (bitwiseNotCircuit b).eval x o = !x ⟨o.1, o.2⟩ := by
  have ho_lt : o.1 < b := by simpa only [bitwiseNotCircuit_numOutputs] using o.2
  have hnot : ¬ b + o.1 < b := by omega
  have hg1 : o.1 < (bitwiseNotCircuit b).numGates := by simp [bitwiseNotCircuit]; omega
  have hg2 : b + o.1 < (bitwiseNotCircuit b).numGates := by simp [bitwiseNotCircuit]; omega
  have h1 : (bitwiseNotCircuit b).gate ⟨b + o.1, hg2⟩ = GateOp.not ⟨o.1, hg1⟩ := by
    simp [bitwiseNotCircuit, hnot]
  have h2 : (bitwiseNotCircuit b).gate ⟨o.1, hg1⟩ = GateOp.input ⟨o.1, ho_lt⟩ := by
    simp [bitwiseNotCircuit, ho_lt]
  have hout : (bitwiseNotCircuit b).outputGate o = ⟨b + o.1, hg2⟩ := rfl
  rw [BoolCircuit.eval, hout, BoolCircuit.evalGate_eq, h1]
  dsimp only
  rw [BoolCircuit.evalGate_eq, h2]; rfl

lemma bitwiseOpCircuit_size (b : ℕ) (isAnd : Bool) : (bitwiseOpCircuit b isAnd).size = 3 * b := rfl

lemma bitwiseOpCircuit_circuitDepth (b : ℕ) (isAnd : Bool) :
    (bitwiseOpCircuit b isAnd).circuitDepth ≤ 1 := by
  refine Finset.sup_le fun g _ => ?_
  simp only [bitwiseOpCircuit]
  split_ifs <;> omega

lemma bitwiseOpCircuit_eval (b : ℕ) (isAnd : Bool)
    (x : Fin (bitwiseOpCircuit b isAnd).numInputs → Bool)
    (o : Fin (bitwiseOpCircuit b isAnd).numOutputs) :
    (bitwiseOpCircuit b isAnd).eval x o =
      if isAnd then (x ⟨o.1, by simp; omega⟩ && x ⟨b + o.1, by simp; omega⟩)
      else (x ⟨o.1, by simp; omega⟩ || x ⟨b + o.1, by simp; omega⟩) := by
  have ho_lt : o.1 < b := by simpa only [bitwiseOpCircuit_numOutputs] using o.2
  have hnot : ¬ 2 * b + o.1 < 2 * b := by omega
  have hg1 : o.1 < 2 * b := by omega
  have hg2 : b + o.1 < 2 * b := by omega
  have hgates : ∀ (fl : Bool), 2 * b + o.1 < (bitwiseOpCircuit b fl).numGates := by
    intro fl; simp [bitwiseOpCircuit]; omega
  have hgates1 : ∀ (fl : Bool), o.1 < (bitwiseOpCircuit b fl).numGates := by
    intro fl; simp [bitwiseOpCircuit]; omega
  have hgates2 : ∀ (fl : Bool), b + o.1 < (bitwiseOpCircuit b fl).numGates := by
    intro fl; simp [bitwiseOpCircuit]; omega
  cases isAnd
  · have hin1 : (bitwiseOpCircuit b false).gate ⟨o.1, hgates1 false⟩ = GateOp.input ⟨o.1, hg1⟩ := by
      simp [bitwiseOpCircuit, hg1]
    have hin2 : (bitwiseOpCircuit b false).gate ⟨b + o.1, hgates2 false⟩ = GateOp.input ⟨b + o.1, hg2⟩ := by
      simp [bitwiseOpCircuit, hg2]
    have htop : (bitwiseOpCircuit b false).gate ⟨2 * b + o.1, hgates false⟩ =
        GateOp.or ⟨o.1, hgates1 false⟩ ⟨b + o.1, hgates2 false⟩ := by
      simp [bitwiseOpCircuit, hnot]
    have hout : (bitwiseOpCircuit b false).outputGate o = ⟨2 * b + o.1, hgates false⟩ := rfl
    rw [BoolCircuit.eval, hout, BoolCircuit.evalGate_eq, htop]; dsimp only
    rw [BoolCircuit.evalGate_eq, BoolCircuit.evalGate_eq, hin1, hin2]; rfl
  · have hin1 : (bitwiseOpCircuit b true).gate ⟨o.1, hgates1 true⟩ = GateOp.input ⟨o.1, hg1⟩ := by
      simp [bitwiseOpCircuit, hg1]
    have hin2 : (bitwiseOpCircuit b true).gate ⟨b + o.1, hgates2 true⟩ = GateOp.input ⟨b + o.1, hg2⟩ := by
      simp [bitwiseOpCircuit, hg2]
    have htop : (bitwiseOpCircuit b true).gate ⟨2 * b + o.1, hgates true⟩ =
        GateOp.and ⟨o.1, hgates1 true⟩ ⟨b + o.1, hgates2 true⟩ := by
      simp [bitwiseOpCircuit, hnot]
    have hout : (bitwiseOpCircuit b true).outputGate o = ⟨2 * b + o.1, hgates true⟩ := rfl
    rw [BoolCircuit.eval, hout, BoolCircuit.evalGate_eq, htop]; dsimp only
    rw [BoolCircuit.evalGate_eq, BoolCircuit.evalGate_eq, hin1, hin2]; rfl

lemma composeCircuit_size (C₁ C₂ : BoolCircuit)
    (w : Fin C₂.numInputs → Fin C₁.numInputs ⊕ Fin C₁.numOutputs) :
    (composeCircuit C₁ C₂ w).size = C₁.size + C₂.size := rfl

lemma composeCircuit_circuitDepth_le (C₁ C₂ : BoolCircuit)
    (w : Fin C₂.numInputs → Fin C₁.numInputs ⊕ Fin C₁.numOutputs) :
    (composeCircuit C₁ C₂ w).circuitDepth ≤ C₁.circuitDepth + 1 + C₂.circuitDepth := by
  rw [composeCircuit_circuitDepth_eq]
  split_ifs <;> omega

lemma composeCircuit_eval (C₁ C₂ : BoolCircuit)
    (wire : Fin C₂.numInputs → Fin C₁.numInputs ⊕ Fin C₁.numOutputs)
    (x : Fin C₁.numInputs → Bool) (o : Fin C₂.numOutputs) :
    (composeCircuit C₁ C₂ wire).eval x o =
      C₂.eval (fun i => match wire i with | Sum.inl j => x j | Sum.inr o' => C₁.eval x o') o := by
  have hleft : ∀ d g (hg : g < C₁.numGates), C₁.depth ⟨g, hg⟩ = d →
      (composeCircuit C₁ C₂ wire).evalGate x ⟨g, Nat.lt_of_lt_of_le hg (Nat.le_add_right _ _)⟩ =
        C₁.evalGate x ⟨g, hg⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro g hg hd
      rw [BoolCircuit.evalGate_eq (composeCircuit C₁ C₂ wire) x
        ⟨g, Nat.lt_of_lt_of_le hg (Nat.le_add_right _ _)⟩]
      rw [BoolCircuit.evalGate_eq C₁ x ⟨g, hg⟩]
      have hgate_left : (composeCircuit C₁ C₂ wire).gate ⟨g, Nat.lt_of_lt_of_le hg (Nat.le_add_right _ _)⟩ =
          match C₁.gate ⟨g, hg⟩ with
          | .const b => .const b
          | .input i => .input i
          | .not c => .not ⟨c.1, Nat.lt_of_lt_of_le c.2 (Nat.le_add_right _ _)⟩
          | .and c₁ c₂ => .and ⟨c₁.1, Nat.lt_of_lt_of_le c₁.2 (Nat.le_add_right _ _)⟩
              ⟨c₂.1, Nat.lt_of_lt_of_le c₂.2 (Nat.le_add_right _ _)⟩
          | .or c₁ c₂ => .or ⟨c₁.1, Nat.lt_of_lt_of_le c₁.2 (Nat.le_add_right _ _)⟩
              ⟨c₂.1, Nat.lt_of_lt_of_le c₂.2 (Nat.le_add_right _ _)⟩ := by
        simp [composeCircuit, dif_pos hg]
        cases C₁.gate ⟨g, hg⟩ <;> rfl
      rw [hgate_left]
      have ha := C₁.acyclic ⟨g, hg⟩
      cases hcg : C₁.gate ⟨g, hg⟩ with
      | const b => rfl
      | input i => rfl
      | not c =>
        rw [hcg] at ha; dsimp only [GateOp.Acyclic] at ha
        exact congrArg Bool.not (ih (C₁.depth c) (hd ▸ ha) c.1 c.2 rfl)
      | and c₁ c₂ =>
        rw [hcg] at ha; dsimp only [GateOp.Acyclic] at ha
        exact congrArg₂ Bool.and (ih (C₁.depth c₁) (hd ▸ ha.1) c₁.1 c₁.2 rfl)
          (ih (C₁.depth c₂) (hd ▸ ha.2) c₂.1 c₂.2 rfl)
      | or c₁ c₂ =>
        rw [hcg] at ha; dsimp only [GateOp.Acyclic] at ha
        exact congrArg₂ Bool.or (ih (C₁.depth c₁) (hd ▸ ha.1) c₁.1 c₁.2 rfl)
          (ih (C₁.depth c₂) (hd ▸ ha.2) c₂.1 c₂.2 rfl)
  let x₂ : Fin C₂.numInputs → Bool := fun i =>
    match wire i with | Sum.inl j => x j | Sum.inr o' => C₁.eval x o'
  have hright : ∀ d g (hg : g < C₂.numGates), C₂.depth ⟨g, hg⟩ = d →
      (composeCircuit C₁ C₂ wire).evalGate x ⟨C₁.numGates + g, Nat.add_lt_add_left hg _⟩ =
        C₂.evalGate x₂ ⟨g, hg⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro g hg hd
      rw [BoolCircuit.evalGate_eq (composeCircuit C₁ C₂ wire) x ⟨C₁.numGates + g, Nat.add_lt_add_left hg _⟩]
      rw [BoolCircuit.evalGate_eq C₂ x₂ ⟨g, hg⟩]
      have hnot : ¬ C₁.numGates + g < C₁.numGates := by omega
      have hfin : (⟨C₁.numGates + g - C₁.numGates, by omega⟩ : Fin C₂.numGates) = ⟨g, hg⟩ :=
        Fin.ext (Nat.add_sub_cancel_left _ _)
      have hgate_right : (composeCircuit C₁ C₂ wire).gate ⟨C₁.numGates + g, Nat.add_lt_add_left hg _⟩ =
          match C₂.gate ⟨g, hg⟩ with
          | .const b => .const b
          | .input i =>
            match wire i with
            | Sum.inl j => .input j
            | Sum.inr o' => .and ⟨(C₁.outputGate o').1, Nat.lt_of_lt_of_le (C₁.outputGate o').2 (Nat.le_add_right _ _)⟩
                ⟨(C₁.outputGate o').1, Nat.lt_of_lt_of_le (C₁.outputGate o').2 (Nat.le_add_right _ _)⟩
          | .not c => .not ⟨C₁.numGates + c.1, Nat.add_lt_add_left c.2 _⟩
          | .and c₁ c₂ => .and ⟨C₁.numGates + c₁.1, Nat.add_lt_add_left c₁.2 _⟩
              ⟨C₁.numGates + c₂.1, Nat.add_lt_add_left c₂.2 _⟩
          | .or c₁ c₂ => .or ⟨C₁.numGates + c₁.1, Nat.add_lt_add_left c₁.2 _⟩
              ⟨C₁.numGates + c₂.1, Nat.add_lt_add_left c₂.2 _⟩ := by
        simp only [composeCircuit, dif_neg hnot, hfin]
        cases C₂.gate ⟨g, hg⟩ with
        | input i => cases wire i <;> rfl
        | const | not | and | or => rfl
      rw [hgate_right]
      have ha := C₂.acyclic ⟨g, hg⟩
      cases hcg : C₂.gate ⟨g, hg⟩ with
      | const b => rfl
      | input i =>
        dsimp only [x₂]
        cases hw : wire i with
        | inl j => rfl
        | inr o' =>
          dsimp only
          have h1 := hleft (C₁.depth (C₁.outputGate o')) (C₁.outputGate o').1 (C₁.outputGate o').2 rfl
          exact Eq.trans (congrArg₂ Bool.and h1 h1) (Bool.and_self _)
      | not c =>
        rw [hcg] at ha; dsimp only [GateOp.Acyclic] at ha
        exact congrArg Bool.not (ih (C₂.depth c) (hd ▸ ha) c.1 c.2 rfl)
      | and c₁ c₂ =>
        rw [hcg] at ha; dsimp only [GateOp.Acyclic] at ha
        exact congrArg₂ Bool.and (ih (C₂.depth c₁) (hd ▸ ha.1) c₁.1 c₁.2 rfl)
          (ih (C₂.depth c₂) (hd ▸ ha.2) c₂.1 c₂.2 rfl)
      | or c₁ c₂ =>
        rw [hcg] at ha; dsimp only [GateOp.Acyclic] at ha
        exact congrArg₂ Bool.or (ih (C₂.depth c₁) (hd ▸ ha.1) c₁.1 c₁.2 rfl)
          (ih (C₂.depth c₂) (hd ▸ ha.2) c₂.1 c₂.2 rfl)
  exact hright _ _ (C₂.outputGate o).2 rfl

lemma parCircuit_size (C₁ C₂ : BoolCircuit) : (parCircuit C₁ C₂).size = C₁.size + C₂.size := rfl

lemma parCircuit_circuitDepth (C₁ C₂ : BoolCircuit) :
    (parCircuit C₁ C₂).circuitDepth ≤ max C₁.circuitDepth C₂.circuitDepth := by
  refine Finset.sup_le fun g _ => ?_
  simp only [parCircuit]
  split_ifs with hg
  · exact le_trans (C₁.depth_le_circuitDepth ⟨g.1, hg⟩) (le_max_left _ _)
  · exact le_trans (C₂.depth_le_circuitDepth ⟨g.1 - C₁.numGates, by have := g.2; omega⟩) (le_max_right _ _)

lemma parCircuit_eval (C₁ C₂ : BoolCircuit)
    (x : Fin (parCircuit C₁ C₂).numInputs → Bool) (o : Fin (parCircuit C₁ C₂).numOutputs) :
    (parCircuit C₁ C₂).eval x o =
      if h : o.1 < C₁.numOutputs then
        C₁.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩) ⟨o.1, h⟩
      else
        C₂.eval (fun i => x ⟨C₁.numInputs + i.1, Nat.add_lt_add_left i.2 _⟩)
          ⟨o.1 - C₁.numOutputs, by have ho := o.2; simp only [parCircuit_numOutputs] at ho; omega⟩ := by
  let x₁ : Fin C₁.numInputs → Bool := fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩
  let x₂ : Fin C₂.numInputs → Bool := fun i => x ⟨C₁.numInputs + i.1, Nat.add_lt_add_left i.2 _⟩
  have hleft : ∀ d g (hg : g < C₁.numGates), C₁.depth ⟨g, hg⟩ = d →
      (parCircuit C₁ C₂).evalGate x ⟨g, Nat.lt_of_lt_of_le hg (Nat.le_add_right _ _)⟩ =
        C₁.evalGate x₁ ⟨g, hg⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro g hg hd
      rw [BoolCircuit.evalGate_eq]
      conv_rhs => rw [BoolCircuit.evalGate_eq]
      have hgate_left : (parCircuit C₁ C₂).gate ⟨g, Nat.lt_of_lt_of_le hg (Nat.le_add_right _ _)⟩ =
          match C₁.gate ⟨g, hg⟩ with
          | .const b => .const b
          | .input i => .input ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩
          | .not c => .not ⟨c.1, Nat.lt_of_lt_of_le c.2 (Nat.le_add_right _ _)⟩
          | .and c₁ c₂ => .and ⟨c₁.1, Nat.lt_of_lt_of_le c₁.2 (Nat.le_add_right _ _)⟩
              ⟨c₂.1, Nat.lt_of_lt_of_le c₂.2 (Nat.le_add_right _ _)⟩
          | .or c₁ c₂ => .or ⟨c₁.1, Nat.lt_of_lt_of_le c₁.2 (Nat.le_add_right _ _)⟩
              ⟨c₂.1, Nat.lt_of_lt_of_le c₂.2 (Nat.le_add_right _ _)⟩ := by
        simp [parCircuit, dif_pos hg]
        cases C₁.gate ⟨g, hg⟩ <;> rfl
      rw [hgate_left]
      have ha := C₁.acyclic ⟨g, hg⟩
      cases hcg : C₁.gate ⟨g, hg⟩ with
      | const b => rfl
      | input i => rfl
      | not c =>
        rw [hcg] at ha; dsimp only [GateOp.Acyclic] at ha
        exact congrArg Bool.not (ih (C₁.depth c) (hd ▸ ha) c.1 c.2 rfl)
      | and c₁ c₂ =>
        rw [hcg] at ha; dsimp only [GateOp.Acyclic] at ha
        exact congrArg₂ Bool.and (ih (C₁.depth c₁) (hd ▸ ha.1) c₁.1 c₁.2 rfl)
          (ih (C₁.depth c₂) (hd ▸ ha.2) c₂.1 c₂.2 rfl)
      | or c₁ c₂ =>
        rw [hcg] at ha; dsimp only [GateOp.Acyclic] at ha
        exact congrArg₂ Bool.or (ih (C₁.depth c₁) (hd ▸ ha.1) c₁.1 c₁.2 rfl)
          (ih (C₁.depth c₂) (hd ▸ ha.2) c₂.1 c₂.2 rfl)
  have hright : ∀ d g (hg : g < C₂.numGates), C₂.depth ⟨g, hg⟩ = d →
      (parCircuit C₁ C₂).evalGate x ⟨C₁.numGates + g, Nat.add_lt_add_left hg _⟩ =
        C₂.evalGate x₂ ⟨g, hg⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro g hg hd
      rw [BoolCircuit.evalGate_eq]
      conv_rhs => rw [BoolCircuit.evalGate_eq]
      have hnot : ¬ C₁.numGates + g < C₁.numGates := by omega
      have hfin : (⟨C₁.numGates + g - C₁.numGates, by omega⟩ : Fin C₂.numGates) = ⟨g, hg⟩ :=
        Fin.ext (Nat.add_sub_cancel_left _ _)
      have hgate_right : (parCircuit C₁ C₂).gate ⟨C₁.numGates + g, Nat.add_lt_add_left hg _⟩ =
          match C₂.gate ⟨g, hg⟩ with
          | .const b => .const b
          | .input i => .input ⟨C₁.numInputs + i.1, Nat.add_lt_add_left i.2 _⟩
          | .not c => .not ⟨C₁.numGates + c.1, Nat.add_lt_add_left c.2 _⟩
          | .and c₁ c₂ => .and ⟨C₁.numGates + c₁.1, Nat.add_lt_add_left c₁.2 _⟩
              ⟨C₁.numGates + c₂.1, Nat.add_lt_add_left c₂.2 _⟩
          | .or c₁ c₂ => .or ⟨C₁.numGates + c₁.1, Nat.add_lt_add_left c₁.2 _⟩
              ⟨C₁.numGates + c₂.1, Nat.add_lt_add_left c₂.2 _⟩ := by
        simp only [parCircuit, dif_neg hnot, hfin]
        cases C₂.gate ⟨g, hg⟩ <;> rfl
      rw [hgate_right]
      have ha := C₂.acyclic ⟨g, hg⟩
      cases hcg : C₂.gate ⟨g, hg⟩ with
      | const b => rfl
      | input i => rfl
      | not c =>
        rw [hcg] at ha; dsimp only [GateOp.Acyclic] at ha
        exact congrArg Bool.not (ih (C₂.depth c) (hd ▸ ha) c.1 c.2 rfl)
      | and c₁ c₂ =>
        rw [hcg] at ha; dsimp only [GateOp.Acyclic] at ha
        exact congrArg₂ Bool.and (ih (C₂.depth c₁) (hd ▸ ha.1) c₁.1 c₁.2 rfl)
          (ih (C₂.depth c₂) (hd ▸ ha.2) c₂.1 c₂.2 rfl)
      | or c₁ c₂ =>
        rw [hcg] at ha; dsimp only [GateOp.Acyclic] at ha
        exact congrArg₂ Bool.or (ih (C₂.depth c₁) (hd ▸ ha.1) c₁.1 c₁.2 rfl)
          (ih (C₂.depth c₂) (hd ▸ ha.2) c₂.1 c₂.2 rfl)
  by_cases ho : o.1 < C₁.numOutputs
  · rw [dif_pos ho]
    have hout : (parCircuit C₁ C₂).outputGate o =
        ⟨(C₁.outputGate ⟨o.1, ho⟩).1, Nat.lt_of_lt_of_le (C₁.outputGate ⟨o.1, ho⟩).2 (Nat.le_add_right _ _)⟩ := by
      simp [parCircuit, dif_pos ho]
    rw [BoolCircuit.eval, hout]
    exact hleft _ _ (C₁.outputGate ⟨o.1, ho⟩).2 rfl
  · rw [dif_neg ho]
    have ho2 : o.1 - C₁.numOutputs < C₂.numOutputs := by
      have ho_lt := o.2; simp only [parCircuit_numOutputs] at ho_lt; omega
    have hout : (parCircuit C₁ C₂).outputGate o =
        ⟨C₁.numGates + (C₂.outputGate ⟨o.1 - C₁.numOutputs, ho2⟩).1,
          Nat.add_lt_add_left (C₂.outputGate ⟨o.1 - C₁.numOutputs, ho2⟩).2 _⟩ := by
      simp [parCircuit, dif_neg ho]
    rw [BoolCircuit.eval, hout]
    exact hright _ _ (C₂.outputGate ⟨o.1 - C₁.numOutputs, ho2⟩).2 rfl

lemma shareParCircuit_size (C₁ C₂ : BoolCircuit) (h : C₁.numInputs = C₂.numInputs) :
    (shareParCircuit C₁ C₂ h).size = C₁.size + C₂.size := rfl

lemma shareParCircuit_circuitDepth (C₁ C₂ : BoolCircuit) (h : C₁.numInputs = C₂.numInputs) :
    (shareParCircuit C₁ C₂ h).circuitDepth ≤ max C₁.circuitDepth C₂.circuitDepth :=
  parCircuit_circuitDepth C₁ C₂

lemma shareParCircuit_eval (C₁ C₂ : BoolCircuit) (h : C₁.numInputs = C₂.numInputs)
    (x : Fin (shareParCircuit C₁ C₂ h).numInputs → Bool) (o : Fin (shareParCircuit C₁ C₂ h).numOutputs) :
    (shareParCircuit C₁ C₂ h).eval x o =
      if ho : o.1 < C₁.numOutputs then C₁.eval x ⟨o.1, ho⟩
      else C₂.eval (fun i => x ⟨i.1, by rw [shareParCircuit_numInputs, h]; exact i.2⟩)
        ⟨o.1 - C₁.numOutputs, by have ho_lt := o.2; simp only [shareParCircuit_numOutputs] at ho_lt; omega⟩ := by
  let x' : Fin (parCircuit C₁ C₂).numInputs → Bool := fun i =>
    if hi : i.1 < C₁.numInputs then x ⟨i.1, hi⟩
    else x ⟨i.1 - C₁.numInputs, by
      rw [shareParCircuit_numInputs, h]
      have := i.2; simp only [parCircuit_numInputs] at this; omega⟩
  have hgate_eq : ∀ d (g : Fin (parCircuit C₁ C₂).numGates), (parCircuit C₁ C₂).depth g = d →
      (shareParCircuit C₁ C₂ h).evalGate x g = (parCircuit C₁ C₂).evalGate x' g := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro g hd
      rw [BoolCircuit.evalGate_eq (shareParCircuit C₁ C₂ h) x g]
      rw [BoolCircuit.evalGate_eq (parCircuit C₁ C₂) x' g]
      have ha := (parCircuit C₁ C₂).acyclic g
      cases hcg : (parCircuit C₁ C₂).gate g with
      | const b =>
        have hsg : (shareParCircuit C₁ C₂ h).gate g = .const b := by simp [shareParCircuit, hcg]
        rw [hsg]
      | input i =>
        dsimp only [x']
        by_cases hi : i.1 < C₁.numInputs
        · have hsg : (shareParCircuit C₁ C₂ h).gate g =
              .input ⟨i.1, by rw [shareParCircuit_numInputs]; exact hi⟩ := by
            simp [shareParCircuit, hcg, hi]
          rw [hsg]; dsimp only; rw [dif_pos hi]
        · have hsg : (shareParCircuit C₁ C₂ h).gate g =
              .input ⟨i.1 - C₁.numInputs, by
                rw [shareParCircuit_numInputs, h]
                have hi2 := i.2; simp only [parCircuit_numInputs] at hi2; omega⟩ := by
            simp [shareParCircuit, hcg, hi]
          rw [hsg]; dsimp only; rw [dif_neg hi]
      | not g₁ =>
        have hsg : (shareParCircuit C₁ C₂ h).gate g = .not g₁ := by simp [shareParCircuit, hcg]
        rw [hsg]; rw [hcg] at ha; dsimp only [GateOp.Acyclic] at ha
        exact congrArg Bool.not (ih ((parCircuit C₁ C₂).depth g₁) (hd ▸ ha) g₁ rfl)
      | and g₁ g₂ =>
        have hsg : (shareParCircuit C₁ C₂ h).gate g = .and g₁ g₂ := by simp [shareParCircuit, hcg]
        rw [hsg]; rw [hcg] at ha; dsimp only [GateOp.Acyclic] at ha
        exact congrArg₂ Bool.and (ih ((parCircuit C₁ C₂).depth g₁) (hd ▸ ha.1) g₁ rfl)
          (ih ((parCircuit C₁ C₂).depth g₂) (hd ▸ ha.2) g₂ rfl)
      | or g₁ g₂ =>
        have hsg : (shareParCircuit C₁ C₂ h).gate g = .or g₁ g₂ := by simp [shareParCircuit, hcg]
        rw [hsg]; rw [hcg] at ha; dsimp only [GateOp.Acyclic] at ha
        exact congrArg₂ Bool.or (ih ((parCircuit C₁ C₂).depth g₁) (hd ▸ ha.1) g₁ rfl)
          (ih ((parCircuit C₁ C₂).depth g₂) (hd ▸ ha.2) g₂ rfl)
  let o' : Fin (parCircuit C₁ C₂).numOutputs :=
    ⟨o.1, by simpa only [shareParCircuit_numOutputs, parCircuit_numOutputs] using o.2⟩
  have ho'_eq : (shareParCircuit C₁ C₂ h).outputGate o = (parCircuit C₁ C₂).outputGate o' :=
    Fin.ext rfl
  have heval : (shareParCircuit C₁ C₂ h).eval x o = (parCircuit C₁ C₂).eval x' o' := by
    rw [BoolCircuit.eval, BoolCircuit.eval, ho'_eq]
    exact hgate_eq _ ((parCircuit C₁ C₂).outputGate o') rfl
  rw [heval, parCircuit_eval]
  by_cases ho : o.1 < C₁.numOutputs
  · have ho' : o'.1 < C₁.numOutputs := ho
    rw [dif_pos ho, dif_pos ho']
    exact congrArg₂ C₁.eval (funext fun i => by dsimp only [x']; rw [dif_pos i.2]; rfl) rfl
  · have ho' : ¬ o'.1 < C₁.numOutputs := ho
    rw [dif_neg ho, dif_neg ho']
    exact congrArg₂ C₂.eval
      (funext fun i => by
        dsimp only [x']
        rw [dif_neg (by omega)]
        exact congrArg x (Fin.ext (Nat.add_sub_cancel_left _ _)))
      (Fin.ext rfl)

lemma parReplicateCircuit_size (k : ℕ) (C : BoolCircuit) :
    (parReplicateCircuit k C).size = k * max C.numGates 1 := rfl

lemma parReplicateCircuit_eval (k : ℕ) (C : BoolCircuit)
    (x : Fin (parReplicateCircuit k C).numInputs → Bool)
    (o : Fin (parReplicateCircuit k C).numOutputs) :
    (parReplicateCircuit k C).eval x o =
      C.eval (fun i => x ⟨(o.1 / C.numOutputs) * C.numInputs + i.1, by
          have ho := o.2; simp only [parReplicateCircuit_numOutputs] at ho
          have hdiv : o.1 / C.numOutputs < k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ho)
          change _ < k * C.numInputs
          have hi2 := i.2
          nlinarith⟩)
        ⟨o.1 % C.numOutputs, by
          have ho := o.2; simp only [parReplicateCircuit_numOutputs] at ho
          have hno_pos : 0 < C.numOutputs := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt ho)
          exact Nat.mod_lt _ hno_pos⟩ := by
  let cs := max C.numGates 1
  have hcs_pos : 0 < cs := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hcs_ge : C.numGates ≤ cs := le_max_left _ _
  have hgate_eq : ∀ d g (hg : g < (parReplicateCircuit k C).numGates)
      (hloc : g % cs < C.numGates), C.depth ⟨g % cs, hloc⟩ = d →
      (parReplicateCircuit k C).evalGate x ⟨g, hg⟩ =
        C.evalGate (fun i => x ⟨(g / cs) * C.numInputs + i.1, by
          have hdiv : g / cs < k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hg)
          change _ < k * C.numInputs
          have hi2 := i.2
          nlinarith⟩) ⟨g % cs, hloc⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro g hg hloc hd
      rw [BoolCircuit.evalGate_eq]
      conv_rhs => rw [BoolCircuit.evalGate_eq]
      have hdiv_lt : g / cs < k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hg)
      have hgp : (parReplicateCircuit k C).gate ⟨g, hg⟩ =
          match C.gate ⟨g % cs, hloc⟩ with
          | .const b => .const b
          | .input i => .input ⟨(g / cs) * C.numInputs + i.1, by
              change _ < k * C.numInputs; have hi2 := i.2; nlinarith⟩
          | .not c => .not ⟨(g / cs) * cs + c.1, by
              change _ < k * cs; have hc := lt_of_lt_of_le c.2 hcs_ge; nlinarith⟩
          | .and c₁ c₂ => .and
              ⟨(g / cs) * cs + c₁.1, by
                change _ < k * cs; have hc := lt_of_lt_of_le c₁.2 hcs_ge; nlinarith⟩
              ⟨(g / cs) * cs + c₂.1, by
                change _ < k * cs; have hc := lt_of_lt_of_le c₂.2 hcs_ge; nlinarith⟩
          | .or c₁ c₂ => .or
              ⟨(g / cs) * cs + c₁.1, by
                change _ < k * cs; have hc := lt_of_lt_of_le c₁.2 hcs_ge; nlinarith⟩
              ⟨(g / cs) * cs + c₂.1, by
                change _ < k * cs; have hc := lt_of_lt_of_le c₂.2 hcs_ge; nlinarith⟩ := by
        simp only [parReplicateCircuit]
        rw [dif_pos hloc]
        cases C.gate ⟨g % cs, hloc⟩ <;> rfl
      rw [hgp]
      have ha := C.acyclic ⟨g % cs, hloc⟩
      have child_div_mod : ∀ (c : Fin C.numGates),
          ((g / cs) * cs + c.1) / cs = g / cs ∧ ((g / cs) * cs + c.1) % cs = c.1 := fun c => by
        have hc : c.1 < cs := lt_of_lt_of_le c.2 hcs_ge
        refine ⟨?_, ?_⟩
        · rw [Nat.mul_comm (g / cs) cs, Nat.mul_add_div hcs_pos, Nat.div_eq_of_lt hc, add_zero]
        · rw [Nat.mul_comm (g / cs) cs, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      have child_eval : ∀ (c : Fin C.numGates), C.depth c < d →
          (parReplicateCircuit k C).evalGate x ⟨(g / cs) * cs + c.1, by
            change _ < k * cs; have hc := lt_of_lt_of_le c.2 hcs_ge; nlinarith⟩ =
            C.evalGate (fun i => x ⟨(g / cs) * C.numInputs + i.1, by
              change _ < k * C.numInputs; have hi2 := i.2; nlinarith⟩) c := by
        intro c hlt
        have hdm := child_div_mod c
        have hloc' : ((g / cs) * cs + c.1) % cs < C.numGates := by rw [hdm.2]; exact c.2
        have hg' : (g / cs) * cs + c.1 < (parReplicateCircuit k C).numGates := by
          change _ < k * cs; have hc := lt_of_lt_of_le c.2 hcs_ge; nlinarith
        have hfin : (⟨((g / cs) * cs + c.1) % cs, hloc'⟩ : Fin C.numGates) = c := Fin.ext hdm.2
        have ihc := ih (C.depth c) hlt ((g / cs) * cs + c.1) hg' hloc' (by rw [hfin])
        rw [ihc]
        have hdiv_eq : ((g / cs) * cs + c.1) / cs = g / cs := hdm.1
        exact congrArg₂ C.evalGate (funext fun i => congrArg x (Fin.ext (by simp [hdiv_eq]))) hfin
      cases hcg : C.gate ⟨g % cs, hloc⟩ with
      | const b => rfl
      | input i => rfl
      | not c =>
        rw [hcg] at ha; dsimp only [GateOp.Acyclic] at ha
        exact congrArg Bool.not (child_eval c (hd ▸ ha))
      | and c₁ c₂ =>
        rw [hcg] at ha; dsimp only [GateOp.Acyclic] at ha
        exact congrArg₂ Bool.and (child_eval c₁ (hd ▸ ha.1)) (child_eval c₂ (hd ▸ ha.2))
      | or c₁ c₂ =>
        rw [hcg] at ha; dsimp only [GateOp.Acyclic] at ha
        exact congrArg₂ Bool.or (child_eval c₁ (hd ▸ ha.1)) (child_eval c₂ (hd ▸ ha.2))
  have ho := o.2; simp only [parReplicateCircuit_numOutputs] at ho
  have hno_pos : 0 < C.numOutputs := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt ho)
  have hno : C.numOutputs ≠ 0 := Nat.ne_of_gt hno_pos
  have hidx_o : o.1 / C.numOutputs < k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ho)
  have hloc_o : o.1 % C.numOutputs < C.numOutputs := Nat.mod_lt _ hno_pos
  let out := C.outputGate ⟨o.1 % C.numOutputs, hloc_o⟩
  have hout_lt : out.1 < cs := lt_of_lt_of_le out.2 hcs_ge
  have hout_gate : (parReplicateCircuit k C).outputGate o =
      ⟨(o.1 / C.numOutputs) * cs + out.1, by
        change _ < k * cs; nlinarith [hout_lt]⟩ := by
    simp [parReplicateCircuit, hno]; rfl
  rw [BoolCircuit.eval, hout_gate]
  have hdm : ((o.1 / C.numOutputs) * cs + out.1) / cs = o.1 / C.numOutputs ∧
      ((o.1 / C.numOutputs) * cs + out.1) % cs = out.1 := by
    refine ⟨?_, ?_⟩
    · rw [Nat.mul_comm _ cs, Nat.mul_add_div hcs_pos, Nat.div_eq_of_lt hout_lt, add_zero]
    · rw [Nat.mul_comm _ cs, Nat.mul_add_mod, Nat.mod_eq_of_lt hout_lt]
  have hloc_g : ((o.1 / C.numOutputs) * cs + out.1) % cs < C.numGates := by rw [hdm.2]; exact out.2
  rw [hgate_eq _ _ _ hloc_g rfl]
  have hfin : (⟨((o.1 / C.numOutputs) * cs + out.1) % cs, hloc_g⟩ : Fin C.numGates) = out := Fin.ext hdm.2
  rw [BoolCircuit.eval]
  exact congrArg₂ C.evalGate (funext fun i => congrArg x (Fin.ext (by simp [hdm.1]))) hfin

lemma shareParArrayCircuit_size (ni ho k : ℕ) (C : Fin k → BoolCircuit)
    (hni : ∀ i, (C i).numInputs = ni) (hho : ∀ i, (C i).numOutputs = ho) :
    (shareParArrayCircuit ni ho k C hni hho).size =
      k * max (((List.finRange k).map fun i => (C i).numGates).foldl max 0) 1 := rfl

lemma shareParArrayCircuit_size_le (ni ho k : ℕ) (C : Fin k → BoolCircuit)
    (hni : ∀ i, (C i).numInputs = ni) (hho : ∀ i, (C i).numOutputs = ho)
    (B : ℕ) (hB : ∀ i, (C i).size ≤ B) :
    (shareParArrayCircuit ni ho k C hni hho).size ≤ k * (B + 1) := by
  rw [shareParArrayCircuit_size]
  have hfold : ((List.finRange k).map fun i => (C i).numGates).foldl max 0 ≤ B :=
    foldl_max_le _ 0 B (Nat.zero_le _) fun x hx => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact hB i
  exact Nat.mul_le_mul_left k (max_le (le_trans hfold (Nat.le_add_right _ _)) (Nat.le_add_left _ _))

lemma shareParArrayCircuit_circuitDepth_le (ni ho k : ℕ) (C : Fin k → BoolCircuit)
    (hni : ∀ i, (C i).numInputs = ni) (hho : ∀ i, (C i).numOutputs = ho)
    (D : ℕ) (hD : ∀ i, (C i).circuitDepth ≤ D) :
    (shareParArrayCircuit ni ho k C hni hho).circuitDepth ≤ D := by
  refine Finset.sup_le fun g _ => ?_
  dsimp only [shareParArrayCircuit]
  split_ifs with hloc
  · exact le_trans ((C _).depth_le_circuitDepth ⟨_, hloc⟩) (hD _)
  · exact Nat.zero_le _

lemma shareParArrayCircuit_eval (ni ho k : ℕ) (C : Fin k → BoolCircuit)
    (hni : ∀ i, (C i).numInputs = ni) (hho : ∀ i, (C i).numOutputs = ho)
    (x : Fin (shareParArrayCircuit ni ho k C hni hho).numInputs → Bool)
    (o : Fin (shareParArrayCircuit ni ho k C hni hho).numOutputs) :
    (shareParArrayCircuit ni ho k C hni hho).eval x o =
      let idx : Fin k := ⟨o.1 / ho, by
        have ho_lt := o.2; simp only [shareParArrayCircuit_numOutputs] at ho_lt
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ho_lt)⟩
      let locO : Fin (C idx).numOutputs := ⟨o.1 % ho, by
        have ho_lt := o.2; simp only [shareParArrayCircuit_numOutputs] at ho_lt
        have hho_pos : 0 < ho := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt ho_lt)
        rw [hho idx]; exact Nat.mod_lt _ hho_pos⟩
      (C idx).eval (fun j => x ⟨j.1, by rw [shareParArrayCircuit_numInputs, ← hni idx]; exact j.2⟩) locO := by
  dsimp only
  let ng := ((List.finRange k).map fun i => (C i).numGates).foldl max 0
  let cs := max ng 1
  have hcs_pos : 0 < cs := lt_of_lt_of_le Nat.zero_lt_one (le_max_right ng 1)
  have hng : ∀ i : Fin k, (C i).numGates ≤ ng := fun i => by
    have hmem : (C i).numGates ∈ (List.finRange k).map fun i => (C i).numGates :=
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have hfold : ∀ (l : List ℕ) (a : ℕ), ∀ y ∈ l, y ≤ l.foldl max a := fun l => by
      induction l with
      | nil => intro _ _ hy; simp at hy
      | cons z zs ih =>
        intro a y hy
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hy with rfl | hy'
        · have hmono : ∀ (ls : List ℕ) (u : ℕ), u ≤ ls.foldl max u := fun ls => by
            induction ls with
            | nil => intro u; exact le_rfl
            | cons w ws ihw => intro u; exact le_trans (le_max_left u w) (ihw _)
          exact le_trans (le_max_right a y) (hmono _ _)
        · exact ih (max a z) y hy'
    exact hfold _ 0 _ hmem
  have hgate_eq : ∀ d g (hg : g < (shareParArrayCircuit ni ho k C hni hho).numGates)
      (hidx : g / cs < k) (hloc : g % cs < (C ⟨g / cs, hidx⟩).numGates),
      (C ⟨g / cs, hidx⟩).depth ⟨g % cs, hloc⟩ = d →
      (shareParArrayCircuit ni ho k C hni hho).evalGate x ⟨g, hg⟩ =
        (C ⟨g / cs, hidx⟩).evalGate
          (fun j => x ⟨j.1, by rw [shareParArrayCircuit_numInputs, ← hni ⟨g / cs, hidx⟩]; exact j.2⟩)
          ⟨g % cs, hloc⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro g hg hidx hloc hd
      rw [BoolCircuit.evalGate_eq (shareParArrayCircuit ni ho k C hni hho) x ⟨g, hg⟩]
      rw [BoolCircuit.evalGate_eq (C ⟨g / cs, hidx⟩) _ ⟨g % cs, hloc⟩]
      let idx : Fin k := ⟨g / cs, hidx⟩
      have hbound : ∀ (c : Fin (C idx).numGates), idx.1 * cs + c.1 < k * cs := fun c => by
        have hcl : c.1 < cs := lt_of_lt_of_le c.2 ((hng idx).trans (le_max_left ng 1))
        have hidx2 := idx.2
        nlinarith
      have hgp : (shareParArrayCircuit ni ho k C hni hho).gate ⟨g, hg⟩ =
          match (C idx).gate ⟨g % cs, hloc⟩ with
          | .const b => .const b
          | .input j => .input ⟨j.1, by rw [shareParArrayCircuit_numInputs, ← hni idx]; exact j.2⟩
          | .not c => .not ⟨idx.1 * cs + c.1, by change _ < k * cs; exact hbound c⟩
          | .and c₁ c₂ => .and
              ⟨idx.1 * cs + c₁.1, by change _ < k * cs; exact hbound c₁⟩
              ⟨idx.1 * cs + c₂.1, by change _ < k * cs; exact hbound c₂⟩
          | .or c₁ c₂ => .or
              ⟨idx.1 * cs + c₁.1, by change _ < k * cs; exact hbound c₁⟩
              ⟨idx.1 * cs + c₂.1, by change _ < k * cs; exact hbound c₂⟩ := by
        simp only [shareParArrayCircuit]
        rw [dif_pos hloc]
        cases (C idx).gate ⟨g % cs, hloc⟩ <;> rfl
      rw [hgp]
      have ha := (C idx).acyclic ⟨g % cs, hloc⟩
      have child_div_mod : ∀ (c : Fin (C idx).numGates),
          (idx.1 * cs + c.1) / cs = idx.1 ∧ (idx.1 * cs + c.1) % cs = c.1 := fun c => by
        have hc : c.1 < cs := lt_of_lt_of_le c.2 ((hng idx).trans (le_max_left ng 1))
        refine ⟨?_, ?_⟩
        · rw [Nat.mul_comm idx.1 cs, Nat.mul_add_div hcs_pos, Nat.div_eq_of_lt hc, add_zero]
        · rw [Nat.mul_comm idx.1 cs, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      have child_eval : ∀ (c : Fin (C idx).numGates), (C idx).depth c < d →
          (shareParArrayCircuit ni ho k C hni hho).evalGate x
            ⟨idx.1 * cs + c.1, by change _ < k * cs; exact hbound c⟩ =
            (C idx).evalGate
              (fun j => x ⟨j.1, by rw [shareParArrayCircuit_numInputs, ← hni idx]; exact j.2⟩) c := by
        intro c hlt
        have hdm := child_div_mod c
        have hg' : idx.1 * cs + c.1 < (shareParArrayCircuit ni ho k C hni hho).numGates := by
          change _ < k * cs; exact hbound c
        have hidx' : (idx.1 * cs + c.1) / cs < k := by rw [hdm.1]; exact idx.2
        have hfin_idx : (⟨(idx.1 * cs + c.1) / cs, hidx'⟩ : Fin k) = idx := Fin.ext hdm.1
        have hloc' : (idx.1 * cs + c.1) % cs < (C ⟨(idx.1 * cs + c.1) / cs, hidx'⟩).numGates := by
          rw [hfin_idx, hdm.2]; exact c.2
        have ihc := ih ((C idx).depth c) hlt (idx.1 * cs + c.1) hg' hidx' hloc'
          (by
            have h1 : ∀ (i1 i2 : Fin k) (e : i1 = i2) (a : ℕ)
                (ha1 : a < (C i1).numGates) (ha2 : a < (C i2).numGates),
                (C i1).depth ⟨a, ha1⟩ = (C i2).depth ⟨a, ha2⟩ := by
              rintro i1 _ rfl a ha1 ha2; rfl
            rw [h1 _ _ hfin_idx _ hloc' (by rw [hdm.2]; exact c.2)]
            have hfin2 : (⟨(idx.1 * cs + c.1) % cs, by rw [hdm.2]; exact c.2⟩ : Fin (C idx).numGates) = c :=
              Fin.ext hdm.2
            rw [hfin2])
        rw [ihc]
        clear ihc
        revert hloc'; rw [hfin_idx]; intro hloc'
        exact congrArg
          ((C idx).evalGate (fun j => x ⟨j.1, by rw [shareParArrayCircuit_numInputs, ← hni idx]; exact j.2⟩))
          (Fin.ext hdm.2 : (⟨(idx.1 * cs + c.1) % cs, hloc'⟩ : Fin (C idx).numGates) = c)
      cases hcg : (C idx).gate ⟨g % cs, hloc⟩ with
      | const b => rfl
      | input j => rfl
      | not c =>
        rw [hcg] at ha; dsimp only [GateOp.Acyclic] at ha
        exact congrArg Bool.not (child_eval c (hd ▸ ha))
      | and c₁ c₂ =>
        rw [hcg] at ha; dsimp only [GateOp.Acyclic] at ha
        exact congrArg₂ Bool.and (child_eval c₁ (hd ▸ ha.1)) (child_eval c₂ (hd ▸ ha.2))
      | or c₁ c₂ =>
        rw [hcg] at ha; dsimp only [GateOp.Acyclic] at ha
        exact congrArg₂ Bool.or (child_eval c₁ (hd ▸ ha.1)) (child_eval c₂ (hd ▸ ha.2))
  have ho_lt := o.2; simp only [shareParArrayCircuit_numOutputs] at ho_lt
  have hho_pos : 0 < ho := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt ho_lt)
  have hho_ne : ho ≠ 0 := Nat.ne_of_gt hho_pos
  have hidx_lt : o.1 / ho < k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ho_lt)
  let idx : Fin k := ⟨o.1 / ho, hidx_lt⟩
  have hloc_o : o.1 % ho < (C idx).numOutputs := by rw [hho idx]; exact Nat.mod_lt _ hho_pos
  let out := (C idx).outputGate ⟨o.1 % ho, hloc_o⟩
  have hout_cs : out.1 < cs := lt_of_lt_of_le out.2 ((hng idx).trans (le_max_left ng 1))
  have hgate_o : idx.1 * cs + out.1 < (shareParArrayCircuit ni ho k C hni hho).numGates := by
    change _ < k * cs; have hidx2 := idx.2; nlinarith [hout_cs]
  have hout_eq : (shareParArrayCircuit ni ho k C hni hho).outputGate o = ⟨idx.1 * cs + out.1, hgate_o⟩ := by
    simp only [shareParArrayCircuit, dif_neg hho_ne]; rfl
  rw [BoolCircuit.eval, hout_eq]
  have hdm : (idx.1 * cs + out.1) / cs = idx.1 ∧ (idx.1 * cs + out.1) % cs = out.1 := by
    refine ⟨?_, ?_⟩
    · rw [Nat.mul_comm idx.1 cs, Nat.mul_add_div hcs_pos, Nat.div_eq_of_lt hout_cs, add_zero]
    · rw [Nat.mul_comm idx.1 cs, Nat.mul_add_mod, Nat.mod_eq_of_lt hout_cs]
  have hidx' : (idx.1 * cs + out.1) / cs < k := by rw [hdm.1]; exact idx.2
  have hfin_idx : (⟨(idx.1 * cs + out.1) / cs, hidx'⟩ : Fin k) = idx := Fin.ext hdm.1
  have hloc' : (idx.1 * cs + out.1) % cs < (C ⟨(idx.1 * cs + out.1) / cs, hidx'⟩).numGates := by
    rw [hfin_idx, hdm.2]; exact out.2
  rw [hgate_eq _ _ hgate_o hidx' hloc' rfl]
  revert hloc'; rw [hfin_idx]; intro hloc'
  rw [BoolCircuit.eval]
  exact congrArg ((C idx).evalGate _) (Fin.ext hdm.2)

private lemma cbt_dite_gateTag {P : Prop} [Decidable P] (t : P → BoolCircuit) (e : ¬ P → BoolCircuit)
    (h : ¬ P) (g : ℕ) (hg : g < (if hp : P then t hp else e hp).numGates) (hg' : g < (e h).numGates) :
    ((if hp : P then t hp else e hp).gate ⟨g, hg⟩).tag = ((e h).gate ⟨g, hg'⟩).tag := by
  have hgen : ∀ (A B : BoolCircuit), A = B →
      ∀ (hgA : g < A.numGates) (hgB : g < B.numGates), (A.gate ⟨g, hgA⟩).tag = (B.gate ⟨g, hgB⟩).tag := by
    rintro A _ rfl hgA hgB; rfl
  exact hgen _ _ (dif_neg h) hg hg'

private lemma cbt_dite_gateArg1 {P : Prop} [Decidable P] (t : P → BoolCircuit) (e : ¬ P → BoolCircuit)
    (h : ¬ P) (g : ℕ) (hg : g < (if hp : P then t hp else e hp).numGates) (hg' : g < (e h).numGates) :
    ((if hp : P then t hp else e hp).gate ⟨g, hg⟩).arg1 = ((e h).gate ⟨g, hg'⟩).arg1 := by
  have hgen : ∀ (A B : BoolCircuit), A = B →
      ∀ (hgA : g < A.numGates) (hgB : g < B.numGates), (A.gate ⟨g, hgA⟩).arg1 = (B.gate ⟨g, hgB⟩).arg1 := by
    rintro A _ rfl hgA hgB; rfl
  exact hgen _ _ (dif_neg h) hg hg'

private lemma cbt_dite_gateArg2 {P : Prop} [Decidable P] (t : P → BoolCircuit) (e : ¬ P → BoolCircuit)
    (h : ¬ P) (g : ℕ) (hg : g < (if hp : P then t hp else e hp).numGates) (hg' : g < (e h).numGates) :
    ((if hp : P then t hp else e hp).gate ⟨g, hg⟩).arg2 = ((e h).gate ⟨g, hg'⟩).arg2 := by
  have hgen : ∀ (A B : BoolCircuit), A = B →
      ∀ (hgA : g < A.numGates) (hgB : g < B.numGates), (A.gate ⟨g, hgA⟩).arg2 = (B.gate ⟨g, hgB⟩).arg2 := by
    rintro A _ rfl hgA hgB; rfl
  exact hgen _ _ (dif_neg h) hg hg'

private lemma cbt_gateTag_val (L : ℕ) (hL : L ≠ 0) (isOr : Bool) (g : ℕ)
    (hg : g < (completeBinaryTreeCircuit L isOr).numGates) :
    ((completeBinaryTreeCircuit L isOr).gate ⟨g, hg⟩).tag =
      if g + 1 < 2 ^ L then (if isOr then 4 else 3) else 1 := by
  revert hg; dsimp only [completeBinaryTreeCircuit]; intro hg
  have hg' : g < 2 ^ (L + 1) - 1 := by simpa only [dif_neg hL] using hg
  rw [cbt_dite_gateTag _ _ hL g hg hg']; dsimp only
  by_cases h : g + 1 < 2 ^ L
  · rw [dif_pos h, if_pos h]; cases isOr <;> rfl
  · rw [dif_neg h, if_neg h]; rfl

private lemma cbt_gateArg1_val (L : ℕ) (hL : L ≠ 0) (isOr : Bool) (g : ℕ)
    (hg : g < (completeBinaryTreeCircuit L isOr).numGates) :
    ((completeBinaryTreeCircuit L isOr).gate ⟨g, hg⟩).arg1 =
      if g + 1 < 2 ^ L then 2 * g + 1 else g + 1 - 2 ^ L := by
  revert hg; dsimp only [completeBinaryTreeCircuit]; intro hg
  have hg' : g < 2 ^ (L + 1) - 1 := by simpa only [dif_neg hL] using hg
  rw [cbt_dite_gateArg1 _ _ hL g hg hg']; dsimp only
  by_cases h : g + 1 < 2 ^ L
  · rw [dif_pos h, if_pos h]; cases isOr <;> rfl
  · rw [dif_neg h, if_neg h]; rfl

private lemma cbt_gateArg2_val (L : ℕ) (hL : L ≠ 0) (isOr : Bool) (g : ℕ)
    (hg : g < (completeBinaryTreeCircuit L isOr).numGates) :
    ((completeBinaryTreeCircuit L isOr).gate ⟨g, hg⟩).arg2 =
      if g + 1 < 2 ^ L then 2 * g + 2 else 0 := by
  revert hg; dsimp only [completeBinaryTreeCircuit]; intro hg
  have hg' : g < 2 ^ (L + 1) - 1 := by simpa only [dif_neg hL] using hg
  rw [cbt_dite_gateArg2 _ _ hL g hg hg']; dsimp only
  by_cases h : g + 1 < 2 ^ L
  · rw [dif_pos h, if_pos h]; cases isOr <;> rfl
  · rw [dif_neg h, if_neg h]; rfl

private lemma cbt_evalGate_of_tag_eq_one (C : BoolCircuit) (x : Fin C.numInputs → Bool)
    (g : Fin C.numGates) (i : Fin C.numInputs)
    (htag : (C.gate g).tag = 1) (harg1 : (C.gate g).arg1 = i.1) :
    C.evalGate x g = x i := by
  rw [BoolCircuit.evalGate_eq]
  cases hcg : C.gate g with
  | const _ => simp [hcg, GateOp.tag] at htag
  | input j =>
    simp only [hcg, GateOp.arg1] at harg1
    rw [Fin.ext harg1]
  | not _ => simp [hcg, GateOp.tag] at htag
  | and _ _ => simp [hcg, GateOp.tag] at htag
  | or _ _ => simp [hcg, GateOp.tag] at htag

private lemma cbt_evalGate_of_tag_eq_three (C : BoolCircuit) (x : Fin C.numInputs → Bool)
    (g g₁ g₂ : Fin C.numGates)
    (htag : (C.gate g).tag = 3) (harg1 : (C.gate g).arg1 = g₁.1) (harg2 : (C.gate g).arg2 = g₂.1) :
    C.evalGate x g = (C.evalGate x g₁ && C.evalGate x g₂) := by
  rw [BoolCircuit.evalGate_eq]
  cases hcg : C.gate g with
  | const _ => simp [hcg, GateOp.tag] at htag
  | input _ => simp [hcg, GateOp.tag] at htag
  | not _ => simp [hcg, GateOp.tag] at htag
  | and c₁ c₂ =>
    simp only [hcg, GateOp.arg1, GateOp.arg2] at harg1 harg2
    rw [Fin.ext harg1, Fin.ext harg2]
  | or _ _ => simp [hcg, GateOp.tag] at htag

private lemma cbt_evalGate_of_tag_eq_four (C : BoolCircuit) (x : Fin C.numInputs → Bool)
    (g g₁ g₂ : Fin C.numGates)
    (htag : (C.gate g).tag = 4) (harg1 : (C.gate g).arg1 = g₁.1) (harg2 : (C.gate g).arg2 = g₂.1) :
    C.evalGate x g = (C.evalGate x g₁ || C.evalGate x g₂) := by
  rw [BoolCircuit.evalGate_eq]
  cases hcg : C.gate g with
  | const _ => simp [hcg, GateOp.tag] at htag
  | input _ => simp [hcg, GateOp.tag] at htag
  | not _ => simp [hcg, GateOp.tag] at htag
  | and _ _ => simp [hcg, GateOp.tag] at htag
  | or c₁ c₂ =>
    simp only [hcg, GateOp.arg1, GateOp.arg2] at harg1 harg2
    rw [Fin.ext harg1, Fin.ext harg2]

lemma completeBinaryTreeCircuit_size (L : ℕ) (isOr : Bool) :
    (completeBinaryTreeCircuit L isOr).size = 2 ^ (L + 1) - 1 := by
  cases L with
  | zero => simp [completeBinaryTreeCircuit, wirePermCircuit, BoolCircuit.size]
  | succ L' => simp [completeBinaryTreeCircuit, BoolCircuit.size]

lemma completeBinaryTreeCircuit_circuitDepth (L : ℕ) (isOr : Bool) :
    (completeBinaryTreeCircuit L isOr).circuitDepth ≤ L := by
  refine Finset.sup_le fun g _ => ?_
  cases L with
  | zero => simp [completeBinaryTreeCircuit, wirePermCircuit]
  | succ L' => simp [completeBinaryTreeCircuit]

lemma completeBinaryTreeCircuit_eval (L : ℕ) (isOr : Bool)
    (x : Fin (completeBinaryTreeCircuit L isOr).numInputs → Bool)
    (o : Fin (completeBinaryTreeCircuit L isOr).numOutputs) :
    (completeBinaryTreeCircuit L isOr).eval x o = true ↔
      if isOr = true then ∃ i : Fin (completeBinaryTreeCircuit L isOr).numInputs, x i = true
      else ∀ i : Fin (completeBinaryTreeCircuit L isOr).numInputs, x i = true := by
  cases L with
  | zero =>
    have ho_lt : o.1 < 1 := by simpa only [completeBinaryTreeCircuit_numOutputs] using o.2
    have ho0 : o = ⟨0, by rw [completeBinaryTreeCircuit_numOutputs]; decide⟩ :=
      Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ho_lt))
    have hout0 : (completeBinaryTreeCircuit 0 isOr).outputGate o =
        ⟨0, by simp [completeBinaryTreeCircuit, wirePermCircuit]⟩ := by
      rw [ho0]; simp [completeBinaryTreeCircuit, wirePermCircuit]
    have hg0 : (completeBinaryTreeCircuit 0 isOr).gate
        ⟨0, by simp [completeBinaryTreeCircuit, wirePermCircuit]⟩ =
        .input ⟨0, by rw [completeBinaryTreeCircuit_numInputs]; decide⟩ := by
      simp [completeBinaryTreeCircuit, wirePermCircuit]
    have hev : (completeBinaryTreeCircuit 0 isOr).eval x o =
        x ⟨0, by rw [completeBinaryTreeCircuit_numInputs]; decide⟩ := by
      rw [BoolCircuit.eval, hout0, BoolCircuit.evalGate_eq, hg0]
    rw [hev]
    cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · constructor
      · intro hx i
        have hi_lt : i.1 < 1 := by
          simpa only [completeBinaryTreeCircuit_numInputs, pow_zero] using i.2
        have hi0 : i = ⟨0, by rw [completeBinaryTreeCircuit_numInputs]; decide⟩ :=
          Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi_lt))
        rw [hi0]; exact hx
      · intro hall; exact hall _
    · constructor
      · intro hx; exact ⟨_, hx⟩
      · rintro ⟨i, hi⟩
        have hi_lt : i.1 < 1 := by
          simpa only [completeBinaryTreeCircuit_numInputs, pow_zero] using i.2
        have hi0 : i = ⟨0, by rw [completeBinaryTreeCircuit_numInputs]; decide⟩ :=
          Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi_lt))
        rw [← hi0]; exact hi
  | succ L' =>
    revert x o
    cases isOr <;> intro x o
    · let L : ℕ := L' + 1
      have hL_ne : L ≠ 0 := Nat.succ_ne_zero L'
      have hng_eq : (completeBinaryTreeCircuit L false).numGates = 2 ^ (L + 1) - 1 :=
        completeBinaryTreeCircuit_size L false
      have hni_eq : (completeBinaryTreeCircuit L false).numInputs = 2 ^ L :=
        completeBinaryTreeCircuit_numInputs L false
      have hclaim : ∀ d g (hg : g < (completeBinaryTreeCircuit L false).numGates),
          L - Nat.log 2 (g + 1) = d →
          let u := g + 1
          let k := L - Nat.log 2 u
          (completeBinaryTreeCircuit L false).evalGate x ⟨g, hg⟩ = true ↔
            ∀ i : Fin (completeBinaryTreeCircuit L false).numInputs,
              u * 2 ^ k - 2 ^ L ≤ i.1 → i.1 < (u + 1) * 2 ^ k - 2 ^ L → x i = true := by
        intro d
        induction d with
        | zero =>
          intro g hg hd
          dsimp only
          have hg_lt : g < 2 ^ (L + 1) - 1 := hng_eq ▸ hg
          have hpow_eq : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ, mul_comm]
          have hlog_le : Nat.log 2 (g + 1) ≤ L := by
            by_contra hlt; push Not at hlt
            have hp : 2 ^ (L + 1) ≤ 2 ^ Nat.log 2 (g + 1) := Nat.pow_le_pow_right (by decide) hlt
            have hself := Nat.pow_log_le_self 2 (Nat.succ_ne_zero g)
            have hcmp : 2 ^ (L + 1) ≤ g + 1 := hp.trans hself
            omega
          have hlog_eq : Nat.log 2 (g + 1) = L := by omega
          have hgeL : 2 ^ L ≤ g + 1 := by
            have := Nat.pow_log_le_self 2 (Nat.succ_ne_zero g)
            rw [hlog_eq] at this; exact this
          have hnlt : ¬ g + 1 < 2 ^ L := by omega
          let idx := g + 1 - 2 ^ L
          have hidx_lt : idx < 2 ^ L := by dsimp [idx]; rw [hpow_eq] at hg_lt; omega
          have hidx_in : idx < (completeBinaryTreeCircuit L false).numInputs := by
            rw [hni_eq]; exact hidx_lt
          have htag : ((completeBinaryTreeCircuit L false).gate ⟨g, hg⟩).tag = 1 := by
            rw [cbt_gateTag_val L hL_ne, if_neg hnlt]
          have harg1 : ((completeBinaryTreeCircuit L false).gate ⟨g, hg⟩).arg1 = idx := by
            rw [cbt_gateArg1_val L hL_ne, if_neg hnlt]
          have hev := cbt_evalGate_of_tag_eq_one _ x ⟨g, hg⟩ ⟨idx, hidx_in⟩ htag harg1
          rw [hev, hd, pow_zero, mul_one, mul_one]
          constructor
          · intro hx i hi1 hi2
            have hieq : i = ⟨idx, hidx_in⟩ := Fin.ext (by dsimp [idx] at *; omega)
            rw [hieq]; exact hx
          · intro hall
            exact hall ⟨idx, hidx_in⟩ (by dsimp [idx]; omega) (by dsimp [idx]; omega)
        | succ d' ih =>
          intro g hg hd
          dsimp only
          have hg_lt : g < 2 ^ (L + 1) - 1 := hng_eq ▸ hg
          have hlog_lt : Nat.log 2 (g + 1) < L := by omega
          have hltL : g + 1 < 2 ^ L :=
            (Nat.lt_pow_succ_log_self (by decide) (g + 1)).trans_le
              (Nat.pow_le_pow_right (by decide) hlog_lt)
          have hpow_eq : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ, mul_comm]
          have hg1 : 2 * g + 1 < (completeBinaryTreeCircuit L false).numGates := by
            rw [hng_eq, hpow_eq]; omega
          have hg2 : 2 * g + 2 < (completeBinaryTreeCircuit L false).numGates := by
            rw [hng_eq, hpow_eq]; omega
          have hlog_eq : ∀ m, 2 ^ (Nat.log 2 (g + 1) + 1) ≤ m → m < 2 ^ (Nat.log 2 (g + 1) + 2) →
              Nat.log 2 m = Nat.log 2 (g + 1) + 1 := fun m hm1 hm2 => by
            have hmpos : 0 < m := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hm1
            refine Nat.le_antisymm ?_ ?_
            · by_contra hgt; push Not at hgt
              have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgt
              have hs := Nat.pow_log_le_self 2 (Nat.ne_of_gt hmpos)
              have hexp2 : 2 ^ (Nat.log 2 (g + 1) + 2) = 4 * 2 ^ Nat.log 2 (g + 1) := by
                rw [pow_succ, pow_succ]; ring
              have hcmp : 2 ^ (Nat.log 2 (g + 1) + 2) ≤ m := hp.trans hs
              omega
            · by_contra hlt; push Not at hlt
              have hltp := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
              have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlt
              have hcmp := hltp.trans_le hp
              omega
          have hlow : 2 ^ Nat.log 2 (g + 1) ≤ g + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero g)
          have hhi : g + 1 < 2 ^ (Nat.log 2 (g + 1) + 1) :=
            Nat.lt_pow_succ_log_self (by decide) (g + 1)
          have hlog1 : Nat.log 2 (2 * g + 1 + 1) = Nat.log 2 (g + 1) + 1 :=
            hlog_eq _ (by rw [pow_succ, mul_comm]; omega) (by
              have : 2 ^ (Nat.log 2 (g + 1) + 2) = 2 * 2 ^ (Nat.log 2 (g + 1) + 1) := by
                rw [pow_succ, mul_comm]
              omega)
          have hlog2 : Nat.log 2 (2 * g + 2 + 1) = Nat.log 2 (g + 1) + 1 :=
            hlog_eq _ (by rw [pow_succ, mul_comm]; omega) (by
              have : 2 ^ (Nat.log 2 (g + 1) + 2) = 2 * 2 ^ (Nat.log 2 (g + 1) + 1) := by
                rw [pow_succ, mul_comm]
              omega)
          have hd1 : L - Nat.log 2 (2 * g + 1 + 1) = d' := by omega
          have hd2 : L - Nat.log 2 (2 * g + 2 + 1) = d' := by omega
          have ih1 := ih (2 * g + 1) hg1 hd1
          have ih2 := ih (2 * g + 2) hg2 hd2
          dsimp only at ih1 ih2
          rw [hd1] at ih1
          rw [hd2] at ih2
          have h2g2 : (2 * g + 1 + 1) * 2 ^ d' = (2 * g + 2) * 2 ^ d' := by ring
          have h2g3a : (2 * g + 1 + 1 + 1) * 2 ^ d' = (2 * g + 3) * 2 ^ d' := by ring
          have h2g3b : (2 * g + 2 + 1) * 2 ^ d' = (2 * g + 3) * 2 ^ d' := by ring
          have h2g4 : (2 * g + 2 + 1 + 1) * 2 ^ d' = (2 * g + 4) * 2 ^ d' := by ring
          rw [h2g2, h2g3a] at ih1
          rw [h2g3b, h2g4] at ih2
          have hm_eqL : (g + 1) * 2 ^ (d' + 1) = (2 * g + 2) * 2 ^ d' := by
            rw [pow_succ, mul_comm (2 ^ d') 2]; ring
          have hm_eqR : (g + 1 + 1) * 2 ^ (d' + 1) = (2 * g + 4) * 2 ^ d' := by
            rw [pow_succ, mul_comm (2 ^ d') 2]; ring
          have hpow_mid : (2 * g + 2) * 2 ^ d' ≤ (2 * g + 3) * 2 ^ d' :=
            Nat.mul_le_mul_right _ (by omega)
          have hpow_right : (2 * g + 3) * 2 ^ d' ≤ (2 * g + 4) * 2 ^ d' :=
            Nat.mul_le_mul_right _ (by omega)
          have hsub_mid : (2 * g + 2) * 2 ^ d' - 2 ^ L ≤ (2 * g + 3) * 2 ^ d' - 2 ^ L :=
            Nat.sub_le_sub_right hpow_mid _
          have hsub_right : (2 * g + 3) * 2 ^ d' - 2 ^ L ≤ (2 * g + 4) * 2 ^ d' - 2 ^ L :=
            Nat.sub_le_sub_right hpow_right _
          have htag : ((completeBinaryTreeCircuit L false).gate ⟨g, hg⟩).tag = 3 := by
            rw [cbt_gateTag_val L hL_ne, if_pos hltL]; rfl
          have harg1 : ((completeBinaryTreeCircuit L false).gate ⟨g, hg⟩).arg1 = 2 * g + 1 := by
            rw [cbt_gateArg1_val L hL_ne, if_pos hltL]
          have harg2 : ((completeBinaryTreeCircuit L false).gate ⟨g, hg⟩).arg2 = 2 * g + 2 := by
            rw [cbt_gateArg2_val L hL_ne, if_pos hltL]
          have hev := cbt_evalGate_of_tag_eq_three _ x ⟨g, hg⟩ ⟨2 * g + 1, hg1⟩ ⟨2 * g + 2, hg2⟩
            htag harg1 harg2
          rw [hd, hev, Bool.and_eq_true, ih1, ih2]
          constructor
          · rintro ⟨hl, hr⟩ i hi1 hi2
            by_cases hm : i.1 < (2 * g + 3) * 2 ^ d' - 2 ^ L
            · exact hl i (by rw [← hm_eqL]; exact hi1) hm
            · exact hr i (Nat.le_of_not_lt hm) (by rw [← hm_eqR]; exact hi2)
          · intro hall
            refine ⟨fun i hi1 hi2 => hall i (by rw [hm_eqL]; exact hi1)
                (lt_of_lt_of_le hi2 (by rw [hm_eqR]; exact hsub_right)),
              fun i hi1 hi2 => hall i (le_trans (by rw [hm_eqL]; exact hsub_mid) hi1)
                (by rw [hm_eqR]; exact hi2)⟩
      have hg0 : 0 < (completeBinaryTreeCircuit L false).numGates := by
        rw [hng_eq]; have : 0 < 2 ^ (L + 1) := Nat.pow_pos (by decide); omega
      have hout : (completeBinaryTreeCircuit L false).outputGate o = ⟨0, hg0⟩ := by
        simp [completeBinaryTreeCircuit, hL_ne]
      have hd0 : L - Nat.log 2 (0 + 1) = L := by simp
      have hroot := hclaim L 0 hg0 hd0
      dsimp only at hroot
      simp only [zero_add, Nat.log_one_right, Nat.sub_zero, one_mul, Nat.sub_self] at hroot
      have hev_root : (completeBinaryTreeCircuit (L' + 1) false).eval x o =
          (completeBinaryTreeCircuit L false).evalGate x ⟨0, hg0⟩ := by
        rw [BoolCircuit.eval]
        exact congrArg ((completeBinaryTreeCircuit L false).evalGate x) hout
      rw [hev_root, hroot]
      have htop_eq : (1 + 1) * 2 ^ L - 2 ^ L = 2 ^ L := by omega
      rw [htop_eq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro hall i; exact hall i (Nat.zero_le _) (hni_eq ▸ i.2)
      · intro hall i _ _; exact hall i
    · let L : ℕ := L' + 1
      have hL_ne : L ≠ 0 := Nat.succ_ne_zero L'
      have hng_eq : (completeBinaryTreeCircuit L true).numGates = 2 ^ (L + 1) - 1 :=
        completeBinaryTreeCircuit_size L true
      have hni_eq : (completeBinaryTreeCircuit L true).numInputs = 2 ^ L :=
        completeBinaryTreeCircuit_numInputs L true
      have hclaim : ∀ d g (hg : g < (completeBinaryTreeCircuit L true).numGates),
          L - Nat.log 2 (g + 1) = d →
          let u := g + 1
          let k := L - Nat.log 2 u
          (completeBinaryTreeCircuit L true).evalGate x ⟨g, hg⟩ = true ↔
            ∃ i : Fin (completeBinaryTreeCircuit L true).numInputs,
              u * 2 ^ k - 2 ^ L ≤ i.1 ∧ i.1 < (u + 1) * 2 ^ k - 2 ^ L ∧ x i = true := by
        intro d
        induction d with
        | zero =>
          intro g hg hd
          dsimp only
          have hg_lt : g < 2 ^ (L + 1) - 1 := hng_eq ▸ hg
          have hpow_eq : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ, mul_comm]
          have hlog_le : Nat.log 2 (g + 1) ≤ L := by
            by_contra hlt; push Not at hlt
            have hp : 2 ^ (L + 1) ≤ 2 ^ Nat.log 2 (g + 1) := Nat.pow_le_pow_right (by decide) hlt
            have hself := Nat.pow_log_le_self 2 (Nat.succ_ne_zero g)
            have hcmp := hp.trans hself
            omega
          have hlog_eq : Nat.log 2 (g + 1) = L := by omega
          have hgeL : 2 ^ L ≤ g + 1 := by
            have := Nat.pow_log_le_self 2 (Nat.succ_ne_zero g)
            rw [hlog_eq] at this; exact this
          have hnlt : ¬ g + 1 < 2 ^ L := by omega
          let idx := g + 1 - 2 ^ L
          have hidx_lt : idx < 2 ^ L := by dsimp [idx]; rw [hpow_eq] at hg_lt; omega
          have hidx_in : idx < (completeBinaryTreeCircuit L true).numInputs := by
            rw [hni_eq]; exact hidx_lt
          have htag : ((completeBinaryTreeCircuit L true).gate ⟨g, hg⟩).tag = 1 := by
            rw [cbt_gateTag_val L hL_ne, if_neg hnlt]
          have harg1 : ((completeBinaryTreeCircuit L true).gate ⟨g, hg⟩).arg1 = idx := by
            rw [cbt_gateArg1_val L hL_ne, if_neg hnlt]
          have hev := cbt_evalGate_of_tag_eq_one _ x ⟨g, hg⟩ ⟨idx, hidx_in⟩ htag harg1
          rw [hev, hd, pow_zero, mul_one, mul_one]
          constructor
          · intro hx
            exact ⟨⟨idx, hidx_in⟩, by dsimp [idx]; omega, by dsimp [idx]; omega, hx⟩
          · rintro ⟨i, hi1, hi2, hx⟩
            have hieq : i = ⟨idx, hidx_in⟩ := Fin.ext (by dsimp [idx] at *; omega)
            rw [← hieq]; exact hx
        | succ d' ih =>
          intro g hg hd
          dsimp only
          have hg_lt : g < 2 ^ (L + 1) - 1 := hng_eq ▸ hg
          have hlog_lt : Nat.log 2 (g + 1) < L := by omega
          have hltL : g + 1 < 2 ^ L :=
            (Nat.lt_pow_succ_log_self (by decide) (g + 1)).trans_le
              (Nat.pow_le_pow_right (by decide) hlog_lt)
          have hpow_eq : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ, mul_comm]
          have hg1 : 2 * g + 1 < (completeBinaryTreeCircuit L true).numGates := by
            rw [hng_eq, hpow_eq]; omega
          have hg2 : 2 * g + 2 < (completeBinaryTreeCircuit L true).numGates := by
            rw [hng_eq, hpow_eq]; omega
          have hlog_eq : ∀ m, 2 ^ (Nat.log 2 (g + 1) + 1) ≤ m → m < 2 ^ (Nat.log 2 (g + 1) + 2) →
              Nat.log 2 m = Nat.log 2 (g + 1) + 1 := fun m hm1 hm2 => by
            have hmpos : 0 < m := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hm1
            refine Nat.le_antisymm ?_ ?_
            · by_contra hgt; push Not at hgt
              have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgt
              have hs := Nat.pow_log_le_self 2 (Nat.ne_of_gt hmpos)
              have hexp2 : 2 ^ (Nat.log 2 (g + 1) + 2) = 4 * 2 ^ Nat.log 2 (g + 1) := by
                rw [pow_succ, pow_succ]; ring
              have hcmp : 2 ^ (Nat.log 2 (g + 1) + 2) ≤ m := hp.trans hs
              omega
            · by_contra hlt; push Not at hlt
              have hltp := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
              have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlt
              have hcmp := hltp.trans_le hp
              omega
          have hlow : 2 ^ Nat.log 2 (g + 1) ≤ g + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero g)
          have hhi : g + 1 < 2 ^ (Nat.log 2 (g + 1) + 1) :=
            Nat.lt_pow_succ_log_self (by decide) (g + 1)
          have hlog1 : Nat.log 2 (2 * g + 1 + 1) = Nat.log 2 (g + 1) + 1 :=
            hlog_eq _ (by rw [pow_succ, mul_comm]; omega) (by
              have : 2 ^ (Nat.log 2 (g + 1) + 2) = 2 * 2 ^ (Nat.log 2 (g + 1) + 1) := by
                rw [pow_succ, mul_comm]
              omega)
          have hlog2 : Nat.log 2 (2 * g + 2 + 1) = Nat.log 2 (g + 1) + 1 :=
            hlog_eq _ (by rw [pow_succ, mul_comm]; omega) (by
              have : 2 ^ (Nat.log 2 (g + 1) + 2) = 2 * 2 ^ (Nat.log 2 (g + 1) + 1) := by
                rw [pow_succ, mul_comm]
              omega)
          have hd1 : L - Nat.log 2 (2 * g + 1 + 1) = d' := by omega
          have hd2 : L - Nat.log 2 (2 * g + 2 + 1) = d' := by omega
          have ih1 := ih (2 * g + 1) hg1 hd1
          have ih2 := ih (2 * g + 2) hg2 hd2
          dsimp only at ih1 ih2
          rw [hd1] at ih1
          rw [hd2] at ih2
          have h2g2 : (2 * g + 1 + 1) * 2 ^ d' = (2 * g + 2) * 2 ^ d' := by ring
          have h2g3a : (2 * g + 1 + 1 + 1) * 2 ^ d' = (2 * g + 3) * 2 ^ d' := by ring
          have h2g3b : (2 * g + 2 + 1) * 2 ^ d' = (2 * g + 3) * 2 ^ d' := by ring
          have h2g4 : (2 * g + 2 + 1 + 1) * 2 ^ d' = (2 * g + 4) * 2 ^ d' := by ring
          rw [h2g2, h2g3a] at ih1
          rw [h2g3b, h2g4] at ih2
          have hm_eqL : (g + 1) * 2 ^ (d' + 1) = (2 * g + 2) * 2 ^ d' := by
            rw [pow_succ, mul_comm (2 ^ d') 2]; ring
          have hm_eqR : (g + 1 + 1) * 2 ^ (d' + 1) = (2 * g + 4) * 2 ^ d' := by
            rw [pow_succ, mul_comm (2 ^ d') 2]; ring
          have hpow_mid : (2 * g + 2) * 2 ^ d' ≤ (2 * g + 3) * 2 ^ d' :=
            Nat.mul_le_mul_right _ (by omega)
          have hpow_right : (2 * g + 3) * 2 ^ d' ≤ (2 * g + 4) * 2 ^ d' :=
            Nat.mul_le_mul_right _ (by omega)
          have hsub_mid : (2 * g + 2) * 2 ^ d' - 2 ^ L ≤ (2 * g + 3) * 2 ^ d' - 2 ^ L :=
            Nat.sub_le_sub_right hpow_mid _
          have hsub_right : (2 * g + 3) * 2 ^ d' - 2 ^ L ≤ (2 * g + 4) * 2 ^ d' - 2 ^ L :=
            Nat.sub_le_sub_right hpow_right _
          have htag : ((completeBinaryTreeCircuit L true).gate ⟨g, hg⟩).tag = 4 := by
            rw [cbt_gateTag_val L hL_ne, if_pos hltL]; rfl
          have harg1 : ((completeBinaryTreeCircuit L true).gate ⟨g, hg⟩).arg1 = 2 * g + 1 := by
            rw [cbt_gateArg1_val L hL_ne, if_pos hltL]
          have harg2 : ((completeBinaryTreeCircuit L true).gate ⟨g, hg⟩).arg2 = 2 * g + 2 := by
            rw [cbt_gateArg2_val L hL_ne, if_pos hltL]
          have hev := cbt_evalGate_of_tag_eq_four _ x ⟨g, hg⟩ ⟨2 * g + 1, hg1⟩ ⟨2 * g + 2, hg2⟩
            htag harg1 harg2
          rw [hd, hev, Bool.or_eq_true, ih1, ih2]
          constructor
          · rintro (⟨i, hi1, hi2, hx⟩ | ⟨i, hi1, hi2, hx⟩)
            · exact ⟨i, by rw [hm_eqL]; exact hi1, lt_of_lt_of_le hi2 (by rw [hm_eqR]; exact hsub_right), hx⟩
            · exact ⟨i, le_trans (by rw [hm_eqL]; exact hsub_mid) hi1, by rw [hm_eqR]; exact hi2, hx⟩
          · rintro ⟨i, hi1, hi2, hx⟩
            by_cases hm : i.1 < (2 * g + 3) * 2 ^ d' - 2 ^ L
            · exact Or.inl ⟨i, by rw [← hm_eqL]; exact hi1, hm, hx⟩
            · exact Or.inr ⟨i, Nat.le_of_not_lt hm, by rw [← hm_eqR]; exact hi2, hx⟩
      have hg0 : 0 < (completeBinaryTreeCircuit L true).numGates := by
        rw [hng_eq]; have : 0 < 2 ^ (L + 1) := Nat.pow_pos (by decide); omega
      have hout : (completeBinaryTreeCircuit L true).outputGate o = ⟨0, hg0⟩ := by
        simp [completeBinaryTreeCircuit, hL_ne]
      have hd0 : L - Nat.log 2 (0 + 1) = L := by simp
      have hroot := hclaim L 0 hg0 hd0
      dsimp only at hroot
      simp only [zero_add, Nat.log_one_right, Nat.sub_zero, one_mul, Nat.sub_self] at hroot
      have hev_root : (completeBinaryTreeCircuit (L' + 1) true).eval x o =
          (completeBinaryTreeCircuit L true).evalGate x ⟨0, hg0⟩ := by
        rw [BoolCircuit.eval]
        exact congrArg ((completeBinaryTreeCircuit L true).evalGate x) hout
      rw [hev_root, hroot]
      have htop_eq : (1 + 1) * 2 ^ L - 2 ^ L = 2 ^ L := by omega
      rw [htop_eq]
      simp only [↓reduceIte]
      constructor
      · rintro ⟨i, _, _, hx⟩; exact ⟨i, hx⟩
      · rintro ⟨i, hx⟩; exact ⟨i, Nat.zero_le _, hni_eq ▸ i.2, hx⟩

lemma balancedBoolTreeCircuit_size (k : ℕ) (isOr : Bool) :
    (balancedBoolTreeCircuit k isOr).size ≤ 4 * (k + 1) := by
  by_cases hk0 : k = 0
  · subst hk0; simp [balancedBoolTreeCircuit, constCircuit, BoolCircuit.size]
  · simp only [balancedBoolTreeCircuit, hk0, ↓reduceDIte]
    rw [composeCircuit_size, constCircuit_size, completeBinaryTreeCircuit_size]
    split_ifs with hk1
    · norm_num; omega
    · have hk_ge : 2 ≤ k := by omega
      have hpow : 2 ^ Nat.log 2 (k - 1) ≤ k - 1 := Nat.pow_log_le_self 2 (by omega)
      have hexp : 2 ^ (Nat.log 2 (k - 1) + 1 + 1) = 4 * 2 ^ Nat.log 2 (k - 1) := by
        rw [pow_succ, pow_succ]; ring
      omega

lemma balancedBoolTreeCircuit_circuitDepth (k : ℕ) (isOr : Bool) :
    (balancedBoolTreeCircuit k isOr).circuitDepth ≤ Nat.log 2 (k + 1) + 2 := by
  by_cases hk0 : k = 0
  · subst hk0; simp [balancedBoolTreeCircuit, constCircuit_circuitDepth]
  · simp only [balancedBoolTreeCircuit, hk0, ↓reduceDIte]
    refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    rw [constCircuit_circuitDepth, zero_add]
    refine le_trans (Nat.add_le_add_left (completeBinaryTreeCircuit_circuitDepth _ _) 1) ?_
    split_ifs with hk1
    · omega
    · have hmono : Nat.log 2 (k - 1) ≤ Nat.log 2 (k + 1) := Nat.log_mono_right (by omega)
      omega

lemma balancedBoolTreeCircuit_eval (k : ℕ) (isOr : Bool)
    (x : Fin (balancedBoolTreeCircuit k isOr).numInputs → Bool)
    (o : Fin (balancedBoolTreeCircuit k isOr).numOutputs) :
    (balancedBoolTreeCircuit k isOr).eval x o = true ↔
      if isOr = true then ∃ i : Fin (balancedBoolTreeCircuit k isOr).numInputs, x i = true
      else ∀ i : Fin (balancedBoolTreeCircuit k isOr).numInputs, x i = true := by
  by_cases hk0 : k = 0
  · subst hk0
    have ho_lt : o.1 < 1 := by simpa only [balancedBoolTreeCircuit_numOutputs] using o.2
    have ho0 : o = ⟨0, by rw [balancedBoolTreeCircuit_numOutputs]; decide⟩ :=
      Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ho_lt))
    have hout : (balancedBoolTreeCircuit 0 isOr).outputGate o =
        ⟨0, by simp [balancedBoolTreeCircuit, constCircuit]⟩ := by
      rw [ho0]; simp [balancedBoolTreeCircuit, constCircuit]
    have hgate : (balancedBoolTreeCircuit 0 isOr).gate
        ⟨0, by simp [balancedBoolTreeCircuit, constCircuit]⟩ = .const (!isOr) := by
      simp [balancedBoolTreeCircuit, constCircuit]
    have hev : (balancedBoolTreeCircuit 0 isOr).eval x o = !isOr := by
      rw [BoolCircuit.eval, hout, BoolCircuit.evalGate_eq, hgate]
    rw [hev]
    cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true]
    · constructor
      · intro _ i
        have hi_lt : i.1 < 0 := by simpa only [balancedBoolTreeCircuit_numInputs] using i.2
        omega
      · intro _; trivial
    · constructor
      · intro h; cases h
      · rintro ⟨i, _⟩
        have hi_lt : i.1 < 0 := by simpa only [balancedBoolTreeCircuit_numInputs] using i.2
        omega
  · let L : ℕ := if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1
    have hk_le : k ≤ 2 ^ L := by
      dsimp only [L]; split_ifs with hk1
      · rw [pow_zero]; omega
      · have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k - 1)
        change k ≤ 2 ^ (Nat.log 2 (k - 1) + 1)
        omega
    let pad : BoolCircuit := constCircuit k 1 (fun _ => !isOr)
    let tree : BoolCircuit := completeBinaryTreeCircuit L isOr
    let wire : Fin tree.numInputs → Fin pad.numInputs ⊕ Fin pad.numOutputs :=
      fun i => if hi : i.1 < k then Sum.inl ⟨i.1, by simp [pad]; exact hi⟩ else Sum.inr ⟨0, by simp [pad]⟩
    let comp : BoolCircuit := composeCircuit pad tree wire
    have hbal_eq : balancedBoolTreeCircuit k isOr = comp := by
      simp only [balancedBoolTreeCircuit, hk0, ↓reduceDIte]
      rfl
    let x' : Fin pad.numInputs → Bool := fun i => x ⟨i.1, by simpa [pad] using i.2⟩
    have ho_lt : o.1 < 1 := by simpa only [balancedBoolTreeCircuit_numOutputs] using o.2
    have ho0 : o = ⟨0, by rw [balancedBoolTreeCircuit_numOutputs]; decide⟩ :=
      Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ho_lt))
    have heval_eq : (balancedBoolTreeCircuit k isOr).eval x o =
        (composeCircuit pad tree wire).eval x' ⟨0, by simp [composeCircuit, tree]⟩ := by
      rw [ho0]
      have hgen : ∀ (C : BoolCircuit) (hC : balancedBoolTreeCircuit k isOr = C)
          (y : Fin C.numInputs → Bool)
          (hy : ∀ (i : Fin C.numInputs), y i = x ⟨i.1, hC ▸ i.2⟩),
          (balancedBoolTreeCircuit k isOr).eval x ⟨0, by rw [balancedBoolTreeCircuit_numOutputs]; decide⟩ =
            BoolCircuit.eval C y ⟨0, by rw [← hC, balancedBoolTreeCircuit_numOutputs]; decide⟩ := by
        rintro C rfl y hy
        exact congrArg (fun f => (balancedBoolTreeCircuit k isOr).eval f
          ⟨0, by rw [balancedBoolTreeCircuit_numOutputs]; decide⟩) (funext fun i => (hy i).symm)
      exact hgen comp hbal_eq x' fun _ => rfl
    have hc1 := composeCircuit_eval pad tree wire x' ⟨0, by simp [tree]⟩
    have heval_eq2 : (balancedBoolTreeCircuit k isOr).eval x o =
        tree.eval (fun i => match wire i with | Sum.inl j => x' j | Sum.inr o' => pad.eval x' o')
          ⟨0, by simp [tree]⟩ := heval_eq.trans hc1
    rw [heval_eq2, completeBinaryTreeCircuit_eval]
    have hwire : ∀ i : Fin tree.numInputs,
        (match wire i with | Sum.inl j => x' j | Sum.inr o' => pad.eval x' o') =
          if hi : i.1 < k then x ⟨i.1, by rw [balancedBoolTreeCircuit_numInputs]; exact hi⟩
          else !isOr := fun i => by
      dsimp only [wire]
      split_ifs with hi
      · rfl
      · dsimp only [pad]; rw [constCircuit_eval]
    by_cases his : isOr = true
    · simp only [his, ↓reduceIte]
      constructor
      · rintro ⟨i, hi_eq⟩
        rw [hwire i] at hi_eq
        by_cases hi : i.1 < k
        · rw [dif_pos hi] at hi_eq
          exact ⟨⟨i.1, by rw [balancedBoolTreeCircuit_numInputs]; exact hi⟩, hi_eq⟩
        · rw [dif_neg hi, his] at hi_eq; cases hi_eq
      · rintro ⟨j, hj⟩
        have hjL : j.1 < tree.numInputs := by
          dsimp only [tree]; rw [completeBinaryTreeCircuit_numInputs]
          exact lt_of_lt_of_le (by simpa [balancedBoolTreeCircuit_numInputs] using j.2) hk_le
        refine ⟨⟨j.1, hjL⟩, ?_⟩
        rw [hwire ⟨j.1, hjL⟩, dif_pos (by simpa [balancedBoolTreeCircuit_numInputs] using j.2)]; exact hj
    · have hfalse : isOr = false := Bool.eq_false_iff.mpr his
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro hall j
        have hjL : j.1 < tree.numInputs := by
          dsimp only [tree]; rw [completeBinaryTreeCircuit_numInputs]
          exact lt_of_lt_of_le (by simpa [balancedBoolTreeCircuit_numInputs] using j.2) hk_le
        have h1 := hall ⟨j.1, hjL⟩
        rw [hwire ⟨j.1, hjL⟩, dif_pos (by simpa [balancedBoolTreeCircuit_numInputs] using j.2)] at h1
        exact h1
      · intro h i
        rw [hwire i]
        by_cases hi : i.1 < k
        · rw [dif_pos hi]; exact h ⟨i.1, by rw [balancedBoolTreeCircuit_numInputs]; exact hi⟩
        · rw [dif_neg hi, hfalse]; rfl



/-! ### Part C: `wrapByHeader_isLogspaceUniformNC2` -/

private lemma shareParArrayCircuit_congr (ni ho cnt : ℕ) (f₁ f₂ : Fin cnt → BoolCircuit)
    (h1_in : ∀ i, (f₁ i).numInputs = ni) (h1_out : ∀ i, (f₁ i).numOutputs = ho)
    (h2_in : ∀ i, (f₂ i).numInputs = ni) (h2_out : ∀ i, (f₂ i).numOutputs = ho)
    (hf : ∀ i, f₁ i = f₂ i) :
    shareParArrayCircuit ni ho cnt f₁ h1_in h1_out =
      shareParArrayCircuit ni ho cnt f₂ h2_in h2_out := by
  have hfeq : f₁ = f₂ := funext hf
  subst hfeq; rfl

private lemma composeCircuit_congr (A₁ A₂ B₁ B₂ : BoolCircuit)
    (w₁ : Fin B₁.numInputs → Fin A₁.numInputs ⊕ Fin A₁.numOutputs)
    (w₂ : Fin B₂.numInputs → Fin A₂.numInputs ⊕ Fin A₂.numOutputs)
    (hA : A₁ = A₂) (hB : B₁ = B₂)
    (hw : ∀ (i1 : Fin B₁.numInputs) (i2 : Fin B₂.numInputs),
      i1.1 = i2.1 →
      (match w₁ i1 with
        | Sum.inl j => (0, j.1)
        | Sum.inr o => (1, o.1)) =
      (match w₂ i2 with
        | Sum.inl j => (0, j.1)
        | Sum.inr o => (1, o.1))) :
    composeCircuit A₁ B₁ w₁ = composeCircuit A₂ B₂ w₂ := by
  subst hA; subst hB
  have hweq : w₁ = w₂ := funext fun i => by
    have h := hw i i rfl
    cases h1 : w₁ i with
    | inl j1 =>
      cases h2 : w₂ i with
      | inl j2 =>
        rw [h1, h2] at h
        have h12 : j1 = j2 := Fin.ext (Prod.mk.inj h).2
        subst h12; rfl
      | inr o2 => rw [h1, h2] at h; cases h
    | inr o1 =>
      cases h2 : w₂ i with
      | inl j2 => rw [h1, h2] at h; cases h
      | inr o2 =>
        rw [h1, h2] at h
        have h12 : o1 = o2 := Fin.ext (Prod.mk.inj h).2
        subst h12; rfl
  subst hweq; rfl

private lemma shareParCircuit_congr (A₁ A₂ B₁ B₂ : BoolCircuit)
    (h1 : A₁.numInputs = B₁.numInputs) (h2 : A₂.numInputs = B₂.numInputs)
    (hA : A₁ = A₂) (hB : B₁ = B₂) :
    shareParCircuit A₁ B₁ h1 = shareParCircuit A₂ B₂ h2 := by
  subst hA; subst hB; rfl

private lemma bc_gateTag_eq {A B : BoolCircuit} (h : A = B) (i : Fin A.numGates) (j : Fin B.numGates) (hij : i.1 = j.1) :
    (A.gate i).tag = (B.gate j).tag := by subst h; cases Fin.ext hij; rfl

private lemma bc_gateArg1_eq {A B : BoolCircuit} (h : A = B) (i : Fin A.numGates) (j : Fin B.numGates) (hij : i.1 = j.1) :
    (A.gate i).arg1 = (B.gate j).arg1 := by subst h; cases Fin.ext hij; rfl

private lemma bc_gateArg2_eq {A B : BoolCircuit} (h : A = B) (i : Fin A.numGates) (j : Fin B.numGates) (hij : i.1 = j.1) :
    (A.gate i).arg2 = (B.gate j).arg2 := by subst h; cases Fin.ext hij; rfl

private lemma bc_depth_eq {A B : BoolCircuit} (h : A = B) (i : Fin A.numGates) (j : Fin B.numGates) (hij : i.1 = j.1) :
    A.depth i = B.depth j := by subst h; cases Fin.ext hij; rfl

private lemma bc_outputGate_eq {A B : BoolCircuit} (h : A = B) (i : Fin A.numOutputs) (j : Fin B.numOutputs) (hij : i.1 = j.1) :
    (A.outputGate i).1 = (B.outputGate j).1 := by subst h; cases Fin.ext hij; rfl

def hdrBranchTotal (outLen : ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → BoolCircuit)
    (_hIn : ∀ N d m B, (S N d m B).numInputs = m * d * d * (2 * B + 1))
    (hOut : ∀ N d m B, (S N d m B).numOutputs = outLen N)
    (N d m B : ℕ) : BoolCircuit :=
  let hdr := encodeHeader d m B
  let hLen := hdr.length
  let xnorChecks := shareParArrayCircuit N 1 hLen (fun i =>
    let wire1 := if hi : i.1 < N then wirePermCircuit N 1 (fun _ => ⟨i.1, hi⟩)
                 else constCircuit N 1 (fun _ => false)
    if hdr[i.1]'i.2 then wire1
    else composeCircuit wire1 (bitwiseNotCircuit 1) fun j => Sum.inr ⟨j.1, by
      have hj : j.1 < 1 := by simpa only [bitwiseNotCircuit_numInputs] using j.2
      dsimp only [wire1]; split_ifs <;> simp [hj]⟩)
    (fun i => by
      dsimp only
      by_cases hb : hdr[i.1]'i.2 = true
      · simp only [if_pos hb]; split_ifs <;> rfl
      · simp only [if_neg hb, composeCircuit_numInputs]; split_ifs <;> rfl)
    (fun i => by
      dsimp only
      by_cases hb : hdr[i.1]'i.2 = true
      · simp only [if_pos hb]; split_ifs <;> rfl
      · simp only [if_neg hb, composeCircuit_numOutputs]; rfl)
  let hdrMatch := composeCircuit xnorChecks (balancedBoolTreeCircuit hLen false)
    (fun i => Sum.inr ⟨i.1, by
      have hi := i.2; simp only [balancedBoolTreeCircuit_numInputs] at hi
      simp only [xnorChecks, shareParArrayCircuit_numOutputs, mul_one]; exact hi⟩)
  let runS := composeCircuit hdrMatch (S N d m B)
    (fun i => if hi : hLen + i.1 < N then Sum.inl ⟨hLen + i.1, by
        simp only [hdrMatch, xnorChecks, shareParArrayCircuit_numInputs]; exact hi⟩
      else Sum.inr ⟨0, by simp [hdrMatch]⟩)
  let fanHdr := composeCircuit hdrMatch (wirePermCircuit 1 (outLen N) (fun _ => ⟨0, by decide⟩))
    (fun _ => Sum.inr ⟨0, by simp [hdrMatch]⟩)
  let combined := shareParCircuit runS fanHdr (by
    dsimp only [runS, fanHdr, hdrMatch, xnorChecks]
    simp only [composeCircuit_numInputs, shareParArrayCircuit_numInputs])
  composeCircuit combined (bitwiseOpCircuit (outLen N) true) (fun i =>
    Sum.inr ⟨i.1, by
      have hi := i.2
      simp only [bitwiseOpCircuit_numInputs] at hi
      simp only [combined, shareParCircuit_numOutputs, runS, fanHdr, composeCircuit_numOutputs,
        hOut N d m B, wirePermCircuit_numOutputs]
      omega⟩)

lemma hdrBranchTotal_numInputs (outLen : ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → BoolCircuit)
    (hIn : ∀ N d m B, (S N d m B).numInputs = m * d * d * (2 * B + 1))
    (hOut : ∀ N d m B, (S N d m B).numOutputs = outLen N) (N d m B : ℕ) :
    (hdrBranchTotal outLen S hIn hOut N d m B).numInputs = N := by
  dsimp only [hdrBranchTotal]
  rw [composeCircuit_numInputs, shareParCircuit_numInputs, composeCircuit_numInputs,
    composeCircuit_numInputs, shareParArrayCircuit_numInputs]

lemma hdrBranchTotal_numOutputs (outLen : ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → BoolCircuit)
    (hIn : ∀ N d m B, (S N d m B).numInputs = m * d * d * (2 * B + 1))
    (hOut : ∀ N d m B, (S N d m B).numOutputs = outLen N) (N d m B : ℕ) :
    (hdrBranchTotal outLen S hIn hOut N d m B).numOutputs = outLen N := by
  dsimp only [hdrBranchTotal]
  simp only [composeCircuit_numOutputs]; rfl

lemma hdrBranchTotal_eq_headerGuardedBranch (outLen : ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → BoolCircuit)
    (hIn : ∀ N d m B, (S N d m B).numInputs = m * d * d * (2 * B + 1))
    (hOut : ∀ N d m B, (S N d m B).numOutputs = outLen N)
    (N d m B : ℕ) (hEq : encLen d m B = N) :
    hdrBranchTotal outLen S hIn hOut N d m B =
      headerGuardedBranch N d m B S (hIn N d m B) (outLen N) (hOut N d m B) hEq := by
  have hlenEq : (encodeHeader d m B).length + m * d * d * (2 * B + 1) = N := by
    rw [← encLen_eq]; exact hEq
  dsimp only [hdrBranchTotal, headerGuardedBranch]
  refine composeCircuit_congr _ _ _ _ _ _ ?_ rfl fun i1 i2 hi => by
    exact congrArg (1, ·) hi
  refine shareParCircuit_congr _ _ _ _ _ _ ?_ ?_
  · refine composeCircuit_congr _ _ _ _ _ _ ?_ rfl fun i1 i2 hi => by
      have hiS : i1.1 < m * d * d * (2 * B + 1) := by rw [← hIn N d m B]; exact i1.2
      have hltN : (encodeHeader d m B).length + i1.1 < N := by omega
      rw [dif_pos hltN]
      simp only [hi]
    refine composeCircuit_congr _ _ _ _ _ _ ?_ rfl fun i1 i2 hi => by
      exact congrArg (1, ·) hi
    refine shareParArrayCircuit_congr _ _ _ _ _ _ _ _ _ fun i => ?_
    have hiN : i.1 < N := by omega
    have hw1 : (if hi : i.1 < N then wirePermCircuit N 1 (fun _ => ⟨i.1, hi⟩)
        else constCircuit N 1 (fun _ => false)) = wirePermCircuit N 1 (fun _ => ⟨i.1, hiN⟩) :=
      dif_pos hiN
    cases hexp : (encodeHeader d m B)[i.1]'i.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact composeCircuit_congr _ _ _ _ _ _ hw1 rfl fun j1 j2 hj => by
        exact congrArg (1, ·) hj
    · simp only [↓reduceIte]; exact hw1
  · refine composeCircuit_congr _ _ _ _ _ _ ?_ rfl fun _ _ _ => rfl
    refine composeCircuit_congr _ _ _ _ _ _ ?_ rfl fun i1 i2 hi => by
      exact congrArg (1, ·) hi
    refine shareParArrayCircuit_congr _ _ _ _ _ _ _ _ _ fun i => ?_
    have hiN : i.1 < N := by omega
    have hw1 : (if hi : i.1 < N then wirePermCircuit N 1 (fun _ => ⟨i.1, hi⟩)
        else constCircuit N 1 (fun _ => false)) = wirePermCircuit N 1 (fun _ => ⟨i.1, hiN⟩) :=
      dif_pos hiN
    cases hexp : (encodeHeader d m B)[i.1]'i.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact composeCircuit_congr _ _ _ _ _ _ hw1 rfl fun j1 j2 hj => by
        exact congrArg (1, ·) hj
    · simp only [↓reduceIte]; exact hw1

private lemma hasParamDirectCircuitGen_of_zero_arity (C : ℕ → (Fin 0 → ℕ) → BoolCircuit)
    (hC : HasParamDirectCircuitGen 0 C) : HasDirectCircuitGen (fun N => C N ![]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isLogspaceComputableFn_congr (fun N a => by
        have ha : a = ![] := Subsingleton.elim _ _; subst ha; rfl) hC.numInputs_comp
  · exact isLogspaceComputableFn_congr (fun N a => by
        have ha : a = ![] := Subsingleton.elim _ _; subst ha; rfl) hC.numGates_comp
  · exact isLogspaceComputableFn_congr (fun N a => by
        have ha : a = ![] := Subsingleton.elim _ _; subst ha; rfl) hC.numOutputs_comp
  · exact isLogspaceComputableFn_congr (fun N a => by
        dsimp only; rw [show (fun i : Fin 0 => a i.castSucc) = ![] from Subsingleton.elim _ _]; rfl)
      hC.gateTag_comp
  · exact isLogspaceComputableFn_congr (fun N a => by
        dsimp only; rw [show (fun i : Fin 0 => a i.castSucc) = ![] from Subsingleton.elim _ _]; rfl)
      hC.gateArg1_comp
  · exact isLogspaceComputableFn_congr (fun N a => by
        dsimp only; rw [show (fun i : Fin 0 => a i.castSucc) = ![] from Subsingleton.elim _ _]; rfl)
      hC.gateArg2_comp
  · exact isLogspaceComputableFn_congr (fun N a => by
        dsimp only; rw [show (fun i : Fin 0 => a i.castSucc) = ![] from Subsingleton.elim _ _]; rfl)
      hC.depth_comp
  · exact isLogspaceComputableFn_congr (fun N a => by
        dsimp only; rw [show (fun i : Fin 0 => a i.castSucc) = ![] from Subsingleton.elim _ _]; rfl)
      hC.outputGate_comp

lemma hdrBranchTotal_hasParamDirectGen (outLen : ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → BoolCircuit)
    (hIn : ∀ N d m B, (S N d m B).numInputs = m * d * d * (2 * B + 1))
    (hOut : ∀ N d m B, (S N d m B).numOutputs = outLen N)
    (hgen : HasParamDirectCircuitGen 3 (fun N p => S N (p 0) (p 1) (p 2)))
    (hpolyOut : IsLogspaceComputableFn 0 (fun N _ => outLen N)) :
    HasParamDirectCircuitGen 3 (fun N p => hdrBranchTotal outLen S hIn hOut N (p 0) (p 1) (p 2)) := by
  let cl := isLogspaceComputableFn_closure
  have hout_w3 : IsLogspaceComputableFn 3 (fun N _ => outLen N) :=
    @isLogspaceComputableFn_compVec 0 3 (fun N _ => outLen N) hpolyOut
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  have hout_w4 : IsLogspaceComputableFn 4 (fun N _ => outLen N) :=
    isLogspaceComputableFn_weakenLast hout_w3
  have fd3 : IsLogspaceComputableFn 3 (fun _ p => p 0) := cl.2.1 3 0
  have fm3 : IsLogspaceComputableFn 3 (fun _ p => p 1) := cl.2.1 3 1
  have fB3 : IsLogspaceComputableFn 3 (fun _ p => p 2) := cl.2.1 3 2
  have hhLen : IsLogspaceComputableFn 3 (fun _ p => (encodeHeader (p 0) (p 1) (p 2)).length) :=
    hdrLen_isLogspaceComputableFn _ _ _ fd3 fm3 fB3
  -- 1. Element wire1 : ℕ → (Fin 4 → ℕ) → BoolCircuit
  let wire1 : ℕ → (Fin 4 → ℕ) → BoolCircuit := fun N q =>
    if hi : q 3 < N then wirePermCircuit N 1 (fun _ => ⟨q 3, hi⟩)
    else constCircuit N 1 (fun _ => false)
  have hwire1_in : ∀ N q, (wire1 N q).numInputs = N := fun N q => by
    dsimp only [wire1]; split_ifs <;> rfl
  have hwire1_ng : ∀ N q, (wire1 N q).numGates = 1 := fun N q => by
    dsimp only [wire1]; split_ifs <;> rfl
  have hwire1_out : ∀ N q, (wire1 N q).numOutputs = 1 := fun N q => by
    dsimp only [wire1]; split_ifs <;> rfl
  have hwire1 : HasParamDirectCircuitGen 4 wire1 := by
    have hN5 : IsLogspaceComputableFn 5 (fun N _ => N) := cl.2.2.1 5
    have hq3_5 : IsLogspaceComputableFn 5 (fun _ a => a ⟨3, by decide⟩) :=
      cl.2.1 5 ⟨3, by decide⟩
    have hg5 : IsLogspaceComputableFn 5 (fun _ a => a (Fin.last 4)) := cl.2.1 5 (Fin.last 4)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact isLogspaceComputableFn_congr (fun N q => hwire1_in N q) (cl.2.2.1 4)
    · exact isLogspaceComputableFn_congr (fun N q => hwire1_ng N q) (cl.1 4 1)
    · exact isLogspaceComputableFn_congr (fun N q => hwire1_out N q) (cl.1 4 1)
    · -- gateTag
      refine isLogspaceComputableFn_congr (fun N a => ?_)
        (registerComputable_ifEq _ _ _ _ hg5 (cl.1 5 0)
          (registerComputable_ifLt _ _ _ _ hq3_5 hN5 (cl.1 5 1) (cl.1 5 0)) (cl.1 5 0))
      dsimp only
      have hng_val := hwire1_ng N (fun i => a i.castSucc)
      by_cases hg : a (Fin.last 4) < (wire1 N fun i => a i.castSucc).numGates
      · have hg0 : a (Fin.last 4) = 0 := by rw [hng_val] at hg; omega
        rw [dif_pos hg, if_pos hg0]
        by_cases hi : a ⟨3, by decide⟩ < N
        · have hi' : (fun i : Fin 4 => a i.castSucc) 3 < N := hi
          have hw : wire1 N (fun i => a i.castSucc) = wirePermCircuit N 1 (fun _ => ⟨_, hi'⟩) := dif_pos hi'
          rw [if_pos hi, bc_gateTag_eq hw ⟨a (Fin.last 4), hg⟩ ⟨0, Nat.zero_lt_one⟩ hg0]; rfl
        · have hi' : ¬ (fun i : Fin 4 => a i.castSucc) 3 < N := hi
          have hw : wire1 N (fun i => a i.castSucc) = constCircuit N 1 (fun _ => false) := dif_neg hi'
          rw [if_neg hi, bc_gateTag_eq hw ⟨a (Fin.last 4), hg⟩ ⟨0, Nat.zero_lt_one⟩ hg0]; rfl
      · have hg0 : a (Fin.last 4) ≠ 0 := by rw [hng_val] at hg; omega
        rw [dif_neg hg, if_neg hg0]
    · -- gateArg1
      refine isLogspaceComputableFn_congr (fun N a => ?_)
        (registerComputable_ifEq _ _ _ _ hg5 (cl.1 5 0)
          (registerComputable_ifLt _ _ _ _ hq3_5 hN5 hq3_5 (cl.1 5 0)) (cl.1 5 0))
      dsimp only
      have hng_val := hwire1_ng N (fun i => a i.castSucc)
      by_cases hg : a (Fin.last 4) < (wire1 N fun i => a i.castSucc).numGates
      · have hg0 : a (Fin.last 4) = 0 := by rw [hng_val] at hg; omega
        rw [dif_pos hg, if_pos hg0]
        by_cases hi : a ⟨3, by decide⟩ < N
        · have hi' : (fun i : Fin 4 => a i.castSucc) 3 < N := hi
          have hw : wire1 N (fun i => a i.castSucc) = wirePermCircuit N 1 (fun _ => ⟨_, hi'⟩) := dif_pos hi'
          rw [if_pos hi, bc_gateArg1_eq hw ⟨a (Fin.last 4), hg⟩ ⟨0, Nat.zero_lt_one⟩ hg0]; rfl
        · have hi' : ¬ (fun i : Fin 4 => a i.castSucc) 3 < N := hi
          have hw : wire1 N (fun i => a i.castSucc) = constCircuit N 1 (fun _ => false) := dif_neg hi'
          rw [if_neg hi, bc_gateArg1_eq hw ⟨a (Fin.last 4), hg⟩ ⟨0, Nat.zero_lt_one⟩ hg0]; rfl
      · have hg0 : a (Fin.last 4) ≠ 0 := by rw [hng_val] at hg; omega
        rw [dif_neg hg, if_neg hg0]
    · -- gateArg2
      refine isLogspaceComputableFn_congr (fun N a => ?_) (cl.1 5 0)
      dsimp only
      have hng_val := hwire1_ng N (fun i => a i.castSucc)
      by_cases hg : a (Fin.last 4) < (wire1 N fun i => a i.castSucc).numGates
      · have hg0 : a (Fin.last 4) = 0 := by rw [hng_val] at hg; omega
        rw [dif_pos hg]
        by_cases hi : (fun i : Fin 4 => a i.castSucc) 3 < N
        · have hw : wire1 N (fun i => a i.castSucc) = wirePermCircuit N 1 (fun _ => ⟨_, hi⟩) := dif_pos hi
          rw [bc_gateArg2_eq hw ⟨a (Fin.last 4), hg⟩ ⟨0, Nat.zero_lt_one⟩ hg0]; rfl
        · have hw : wire1 N (fun i => a i.castSucc) = constCircuit N 1 (fun _ => false) := dif_neg hi
          rw [bc_gateArg2_eq hw ⟨a (Fin.last 4), hg⟩ ⟨0, Nat.zero_lt_one⟩ hg0]; rfl
      · rw [dif_neg hg]
    · -- depth
      refine isLogspaceComputableFn_congr (fun N a => ?_) (cl.1 5 0)
      dsimp only
      have hng_val := hwire1_ng N (fun i => a i.castSucc)
      by_cases hg : a (Fin.last 4) < (wire1 N fun i => a i.castSucc).numGates
      · have hg0 : a (Fin.last 4) = 0 := by rw [hng_val] at hg; omega
        rw [dif_pos hg]
        by_cases hi : (fun i : Fin 4 => a i.castSucc) 3 < N
        · have hw : wire1 N (fun i => a i.castSucc) = wirePermCircuit N 1 (fun _ => ⟨_, hi⟩) := dif_pos hi
          rw [bc_depth_eq hw ⟨a (Fin.last 4), hg⟩ ⟨0, Nat.zero_lt_one⟩ hg0]; rfl
        · have hw : wire1 N (fun i => a i.castSucc) = constCircuit N 1 (fun _ => false) := dif_neg hi
          rw [bc_depth_eq hw ⟨a (Fin.last 4), hg⟩ ⟨0, Nat.zero_lt_one⟩ hg0]; rfl
      · rw [dif_neg hg]
    · -- outputGate
      refine isLogspaceComputableFn_congr (fun N a => ?_) (cl.1 5 0)
      dsimp only
      have hout_val := hwire1_out N (fun i => a i.castSucc)
      by_cases hg : a (Fin.last 4) < (wire1 N fun i => a i.castSucc).numOutputs
      · have hg0 : a (Fin.last 4) = 0 := by rw [hout_val] at hg; omega
        rw [dif_pos hg]
        by_cases hi : (fun i : Fin 4 => a i.castSucc) 3 < N
        · have hw : wire1 N (fun i => a i.castSucc) = wirePermCircuit N 1 (fun _ => ⟨_, hi⟩) := dif_pos hi
          rw [bc_outputGate_eq hw ⟨a (Fin.last 4), hg⟩ ⟨0, Nat.zero_lt_one⟩ hg0]; rfl
        · have hw : wire1 N (fun i => a i.castSucc) = constCircuit N 1 (fun _ => false) := dif_neg hi
          rw [bc_outputGate_eq hw ⟨a (Fin.last 4), hg⟩ ⟨0, Nat.zero_lt_one⟩ hg0]; rfl
      · rw [dif_neg hg]
  have hnot1 : HasParamDirectCircuitGen 4 (fun _ _ => bitwiseNotCircuit 1) :=
    bitwiseNotCircuit_hasParamDirectGen (fun _ _ => 1) (cl.1 4 1)
  let wireNot : ∀ N (q : Fin 4 → ℕ), Fin (bitwiseNotCircuit 1).numInputs →
      Fin (wire1 N q).numInputs ⊕ Fin (wire1 N q).numOutputs :=
    fun N q j => Sum.inr ⟨j.1, by
      have hj := j.2; simp only [bitwiseNotCircuit_numInputs] at hj
      rw [hwire1_out]; exact hj⟩
  have hcomp1 : HasParamDirectCircuitGen 4 (fun N q => composeCircuit (wire1 N q) (bitwiseNotCircuit 1) (wireNot N q)) := by
    refine composeCircuit_preserve_paramDirectGen wire1 (fun _ _ => bitwiseNotCircuit 1) wireNot
      hwire1 hnot1 ?_ ?_
    · refine isLogspaceComputableFn_congr (fun N a => ?_)
        (registerComputable_ifLt _ _ _ _ (cl.2.1 5 (Fin.last 4)) (cl.1 5 1) (cl.1 5 1) (cl.1 5 0))
      dsimp only
      by_cases hc : a (Fin.last 4) < 1
      · have hc' : a (Fin.last 4) < (bitwiseNotCircuit 1).numInputs := by
          simpa only [bitwiseNotCircuit_numInputs] using hc
        simp only [dif_pos hc', if_pos hc]; rfl
      · have hc' : ¬ a (Fin.last 4) < (bitwiseNotCircuit 1).numInputs := by
          simpa only [bitwiseNotCircuit_numInputs] using hc
        simp only [dif_neg hc', if_neg hc]
    · refine isLogspaceComputableFn_congr (fun N a => ?_) (cl.1 5 0)
      dsimp only; split_ifs with h
      · simp only [bitwiseNotCircuit_numInputs] at h
        have h0 : a (Fin.last 4) = 0 := by omega
        simp only [wireNot, h0]
      · rfl
  let bitCond : ℕ → (Fin 4 → ℕ) → ℕ := fun _ q =>
    let hdr := encodeHeader (q 0) (q 1) (q 2)
    if h : q 3 < hdr.length then if hdr[q 3]'h then 1 else 0 else 0
  have hbitCond : IsLogspaceComputableFn 4 bitCond :=
    hdrBit_isLogspaceComputableFn _ _ _ _ (cl.2.1 4 0) (cl.2.1 4 1) (cl.2.1 4 2) (cl.2.1 4 3)
  let elem : ℕ → (Fin 4 → ℕ) → BoolCircuit := fun N q =>
    if bitCond N q = 0 then composeCircuit (wire1 N q) (bitwiseNotCircuit 1) (wireNot N q)
    else wire1 N q
  have helem : HasParamDirectCircuitGen 4 elem :=
    hasParamDirectCircuitGen_ite bitCond _ wire1 hbitCond hcomp1 hwire1
  -- 2. xnorChecks : ℕ → (Fin 3 → ℕ) → BoolCircuit
  have helem_in : ∀ N (p : Fin 3 → ℕ) (i : Fin (encodeHeader (p 0) (p 1) (p 2)).length),
      (elem N (Fin.snoc p i.1)).numInputs = N := fun N p i => by
    dsimp only [elem]; split_ifs <;> [simp [hwire1_in]; exact hwire1_in _ _]
  have helem_out : ∀ N (p : Fin 3 → ℕ) (i : Fin (encodeHeader (p 0) (p 1) (p 2)).length),
      (elem N (Fin.snoc p i.1)).numOutputs = 1 := fun N p i => by
    dsimp only [elem]; split_ifs <;> [simp [composeCircuit, bitwiseNotCircuit]; exact hwire1_out _ _]
  let xnorChecks : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun N p =>
    shareParArrayCircuit N 1 (encodeHeader (p 0) (p 1) (p 2)).length
      (fun i => elem N (Fin.snoc p i.1)) (helem_in N p) (helem_out N p)
  have hxnor : HasParamDirectCircuitGen 3 xnorChecks :=
    shareParArrayCircuit_preserve_paramDirectGen (fun N _ => N) (fun _ _ => 1)
      (fun _ p => (encodeHeader (p 0) (p 1) (p 2)).length) elem
      (cl.2.2.1 3) (cl.1 3 1) hhLen helem helem_in helem_out
  -- 3. hdrMatch : ℕ → (Fin 3 → ℕ) → BoolCircuit
  let treeF : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun _ p =>
    balancedBoolTreeCircuit (encodeHeader (p 0) (p 1) (p 2)).length false
  have htreeF : HasParamDirectCircuitGen 3 treeF :=
    balancedBoolTreeCircuit_hasParamDirectGen _ false hhLen
  let wireMatch : ∀ N p, Fin (treeF N p).numInputs →
      Fin (xnorChecks N p).numInputs ⊕ Fin (xnorChecks N p).numOutputs :=
    fun N p i => Sum.inr ⟨i.1, by
      have hi : i.1 < (encodeHeader (p 0) (p 1) (p 2)).length := by
        dsimp only [treeF] at i; simpa [balancedBoolTreeCircuit_numInputs] using i.2
      simp only [xnorChecks, shareParArrayCircuit_numOutputs, mul_one]; exact hi⟩
  let hdrMatch : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun N p =>
    composeCircuit (xnorChecks N p) (treeF N p) (wireMatch N p)
  have hhLen4 : IsLogspaceComputableFn 4
      (fun _ a => (encodeHeader (a (Fin.castSucc 0)) (a (Fin.castSucc 1)) (a (Fin.castSucc 2))).length) :=
    isLogspaceComputableFn_weakenLast hhLen
  have hidx4 : IsLogspaceComputableFn 4 (fun _ a => a (Fin.last 3)) := cl.2.1 4 (Fin.last 3)
  have hhdrMatch : HasParamDirectCircuitGen 3 hdrMatch := by
    refine composeCircuit_preserve_paramDirectGen xnorChecks treeF wireMatch hxnor htreeF ?_ ?_
    · refine isLogspaceComputableFn_congr (fun N a => ?_)
        (registerComputable_ifLt _ _ _ _ hidx4 hhLen4 (cl.1 4 1) (cl.1 4 0))
      dsimp only [wireMatch, treeF]; simp only [balancedBoolTreeCircuit_numInputs]; split_ifs <;> rfl
    · refine isLogspaceComputableFn_congr (fun N a => ?_)
        (registerComputable_ifLt _ _ _ _ hidx4 hhLen4 hidx4 (cl.1 4 0))
      dsimp only [wireMatch, treeF]; simp only [balancedBoolTreeCircuit_numInputs]; split_ifs <;> rfl
  -- 4. runS : ℕ → (Fin 3 → ℕ) → BoolCircuit
  let S3 : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun N p => S N (p 0) (p 1) (p 2)
  let wireS : ∀ N p, Fin (S3 N p).numInputs →
      Fin (hdrMatch N p).numInputs ⊕ Fin (hdrMatch N p).numOutputs :=
    fun N p i =>
      if hi : (encodeHeader (p 0) (p 1) (p 2)).length + i.1 < N then
        Sum.inl ⟨(encodeHeader (p 0) (p 1) (p 2)).length + i.1, by
          simp only [hdrMatch, composeCircuit_numInputs, xnorChecks, shareParArrayCircuit_numInputs]
          exact hi⟩
      else Sum.inr ⟨0, by simp [hdrMatch, treeF]⟩
  let runS : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun N p =>
    composeCircuit (hdrMatch N p) (S3 N p) (wireS N p)
  have hS_in4 : IsLogspaceComputableFn 4 (fun N a => (S3 N fun i => a i.castSucc).numInputs) :=
    isLogspaceComputableFn_weakenLast hgen.numInputs_comp
  have hN4 : IsLogspaceComputableFn 4 (fun N _ => N) := cl.2.2.1 4
  have hsum4 : IsLogspaceComputableFn 4
      (fun _ a => (encodeHeader (a (Fin.castSucc 0)) (a (Fin.castSucc 1)) (a (Fin.castSucc 2))).length + a (Fin.last 3)) :=
    cl.2.2.2.1 4 _ _ hhLen4 hidx4
  have hrunS : HasParamDirectCircuitGen 3 runS := by
    refine composeCircuit_preserve_paramDirectGen hdrMatch S3 wireS hhdrMatch hgen ?_ ?_
    · refine isLogspaceComputableFn_congr (fun N a => ?_)
        (registerComputable_ifLt _ _ _ _ hidx4 hS_in4
          (registerComputable_ifLt _ _ _ _ hsum4 hN4 (cl.1 4 0) (cl.1 4 1)) (cl.1 4 0))
      dsimp only [wireS]; split_ifs <;> rfl
    · refine isLogspaceComputableFn_congr (fun N a => ?_)
        (registerComputable_ifLt _ _ _ _ hidx4 hS_in4
          (registerComputable_ifLt _ _ _ _ hsum4 hN4 hsum4 (cl.1 4 0)) (cl.1 4 0))
      dsimp only [wireS]; split_ifs <;> rfl
  -- 5. fanHdr : ℕ → (Fin 3 → ℕ) → BoolCircuit
  let fanPerm : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun N _ =>
    wirePermCircuit 1 (outLen N) (fun _ => ⟨0, by decide⟩)
  have hfanPerm : HasParamDirectCircuitGen 3 fanPerm :=
    wirePermCircuit_hasParamDirectGen (fun _ _ => 1) (fun N _ => outLen N)
      (fun _ _ _ => ⟨0, by decide⟩) (cl.1 3 1) hout_w3
      (isLogspaceComputableFn_congr (fun N a => by dsimp only; split_ifs <;> rfl) (cl.1 4 0))
  let wireFan : ∀ N p, Fin (fanPerm N p).numInputs →
      Fin (hdrMatch N p).numInputs ⊕ Fin (hdrMatch N p).numOutputs :=
    fun N p _ => Sum.inr ⟨0, by simp [hdrMatch, treeF]⟩
  let fanHdr : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun N p =>
    composeCircuit (hdrMatch N p) (fanPerm N p) (wireFan N p)
  have hfanHdr : HasParamDirectCircuitGen 3 fanHdr := by
    refine composeCircuit_preserve_paramDirectGen hdrMatch fanPerm wireFan hhdrMatch hfanPerm ?_ ?_
    · refine isLogspaceComputableFn_congr (fun N a => ?_)
        (registerComputable_ifLt _ _ _ _ hidx4 (cl.1 4 1) (cl.1 4 1) (cl.1 4 0))
      dsimp only
      by_cases hc : a (Fin.last 3) < 1
      · have hc' : a (Fin.last 3) < (fanPerm N fun i => a i.castSucc).numInputs := by
          simpa only [fanPerm, wirePermCircuit_numInputs] using hc
        simp only [dif_pos hc', if_pos hc]; rfl
      · have hc' : ¬ a (Fin.last 3) < (fanPerm N fun i => a i.castSucc).numInputs := by
          simpa only [fanPerm, wirePermCircuit_numInputs] using hc
        simp only [dif_neg hc', if_neg hc]
    · refine isLogspaceComputableFn_congr (fun N a => ?_) (cl.1 4 0)
      dsimp only
      by_cases hc : a (Fin.last 3) < 1
      · have hc' : a (Fin.last 3) < (fanPerm N fun i => a i.castSucc).numInputs := by
          simpa only [fanPerm, wirePermCircuit_numInputs] using hc
        simp only [dif_pos hc']; rfl
      · have hc' : ¬ a (Fin.last 3) < (fanPerm N fun i => a i.castSucc).numInputs := by
          simpa only [fanPerm, wirePermCircuit_numInputs] using hc
        simp only [dif_neg hc']
  -- 6. combined and final bitwiseOpCircuit
  have hcomb_in : ∀ N p, (runS N p).numInputs = (fanHdr N p).numInputs := fun N p => by
    simp [runS, fanHdr]
  let combined : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun N p =>
    shareParCircuit (runS N p) (fanHdr N p) (hcomb_in N p)
  have hcomb : HasParamDirectCircuitGen 3 combined :=
    shareParCircuit_preserve_paramDirectGen runS fanHdr hcomb_in hrunS hfanHdr
  let andOp : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun N _ => bitwiseOpCircuit (outLen N) true
  have handOp : HasParamDirectCircuitGen 3 andOp :=
    bitwiseOpCircuit_hasParamDirectGen (fun N _ => outLen N) true hout_w3
  let wireAnd : ∀ N p, Fin (andOp N p).numInputs →
      Fin (combined N p).numInputs ⊕ Fin (combined N p).numOutputs :=
    fun N p i => Sum.inr ⟨i.1, by
      have hi : i.1 < 2 * outLen N := by simpa only [andOp, bitwiseOpCircuit_numInputs] using i.2
      simp only [combined, shareParCircuit_numOutputs, runS, fanHdr, composeCircuit_numOutputs,
        S3, hOut N (p 0) (p 1) (p 2), fanPerm, wirePermCircuit_numOutputs]
      omega⟩
  let total : ℕ → (Fin 3 → ℕ) → BoolCircuit := fun N p =>
    composeCircuit (combined N p) (andOp N p) (wireAnd N p)
  have htotal : HasParamDirectCircuitGen 3 total := by
    refine composeCircuit_preserve_paramDirectGen combined andOp wireAnd hcomb handOp ?_ ?_
    · have h2out := cl.2.2.2.2.2.1 4 _ _ (cl.1 4 2) hout_w4
      refine isLogspaceComputableFn_congr (fun N a => ?_)
        (registerComputable_ifLt _ _ _ _ hidx4 h2out (cl.1 4 1) (cl.1 4 0))
      dsimp only
      by_cases hc : a (Fin.last 3) < 2 * outLen N
      · have hc' : a (Fin.last 3) < (andOp N fun i => a i.castSucc).numInputs := by
          simpa only [andOp, bitwiseOpCircuit_numInputs] using hc
        simp only [dif_pos hc', if_pos hc]; rfl
      · have hc' : ¬ a (Fin.last 3) < (andOp N fun i => a i.castSucc).numInputs := by
          simpa only [andOp, bitwiseOpCircuit_numInputs] using hc
        simp only [dif_neg hc', if_neg hc]
    · have h2out := cl.2.2.2.2.2.1 4 _ _ (cl.1 4 2) hout_w4
      refine isLogspaceComputableFn_congr (fun N a => ?_)
        (registerComputable_ifLt _ _ _ _ hidx4 h2out hidx4 (cl.1 4 0))
      dsimp only
      by_cases hc : a (Fin.last 3) < 2 * outLen N
      · have hc' : a (Fin.last 3) < (andOp N fun i => a i.castSucc).numInputs := by
          simpa only [andOp, bitwiseOpCircuit_numInputs] using hc
        simp only [dif_pos hc', if_pos hc]; rfl
      · have hc' : ¬ a (Fin.last 3) < (andOp N fun i => a i.castSucc).numInputs := by
          simpa only [andOp, bitwiseOpCircuit_numInputs] using hc
        simp only [dif_neg hc', if_neg hc]
  have heq : (fun N p => hdrBranchTotal outLen S hIn hOut N (p 0) (p 1) (p 2)) = total := by
    funext N p
    dsimp only [hdrBranchTotal, total, combined, runS, fanHdr, fanPerm, andOp, hdrMatch, treeF, xnorChecks]
    refine composeCircuit_congr _ _ _ _ _ _ ?_ rfl fun i1 i2 hi => by
      simp only [wireAnd]; exact congrArg (1, ·) hi
    refine shareParCircuit_congr _ _ _ _ _ _ ?_ ?_
    · refine composeCircuit_congr _ _ _ _ _ _ ?_ rfl fun i1 i2 hi => by
        dsimp only [wireS]
        by_cases h1 : (encodeHeader (p 0) (p 1) (p 2)).length + i1.1 < N
        · have h2 : (encodeHeader (p 0) (p 1) (p 2)).length + i2.1 < N := by omega
          rw [dif_pos h1, dif_pos h2]; simp only [hi]
        · have h2 : ¬ (encodeHeader (p 0) (p 1) (p 2)).length + i2.1 < N := by omega
          rw [dif_neg h1, dif_neg h2]
      refine composeCircuit_congr _ _ _ _ _ _ ?_ rfl fun i1 i2 hi => by
        simp only [wireMatch]; exact congrArg (1, ·) hi
      refine shareParArrayCircuit_congr _ _ _ _ _ _ _ _ _ fun i => ?_
      dsimp only [elem, bitCond]
      have h0 : Fin.snoc (α := fun _ => ℕ) p (i.1 : ℕ) 0 = p 0 := by simp [Fin.snoc]
      have h1 : Fin.snoc (α := fun _ => ℕ) p (i.1 : ℕ) 1 = p 1 := by simp [Fin.snoc]
      have h2 : Fin.snoc (α := fun _ => ℕ) p (i.1 : ℕ) 2 = p 2 := by simp [Fin.snoc]; rfl
      have h3 : Fin.snoc (α := fun _ => ℕ) p (i.1 : ℕ) 3 = i.1 := by simp [Fin.snoc]
      simp only [h0, h1, h2, h3, dif_pos i.2]
      cases hb : (encodeHeader (p 0) (p 1) (p 2))[i.1]'i.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact composeCircuit_congr _ _ _ _ _ _ rfl rfl fun j1 j2 hj => by
          simp only [wireNot]; exact congrArg (1, ·) hj
      · simp only [↓reduceIte]; rfl
    · refine composeCircuit_congr _ _ _ _ _ _ ?_ rfl fun _ _ _ => rfl
      refine composeCircuit_congr _ _ _ _ _ _ ?_ rfl fun i1 i2 hi => by
        simp only [wireMatch]; exact congrArg (1, ·) hi
      refine shareParArrayCircuit_congr _ _ _ _ _ _ _ _ _ fun i => ?_
      dsimp only [elem, bitCond]
      have h0 : Fin.snoc (α := fun _ => ℕ) p (i.1 : ℕ) 0 = p 0 := by simp [Fin.snoc]
      have h1 : Fin.snoc (α := fun _ => ℕ) p (i.1 : ℕ) 1 = p 1 := by simp [Fin.snoc]
      have h2 : Fin.snoc (α := fun _ => ℕ) p (i.1 : ℕ) 2 = p 2 := by simp [Fin.snoc]; rfl
      have h3 : Fin.snoc (α := fun _ => ℕ) p (i.1 : ℕ) 3 = i.1 := by simp [Fin.snoc]
      simp only [h0, h1, h2, h3, dif_pos i.2]
      cases hb : (encodeHeader (p 0) (p 1) (p 2))[i.1]'i.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact composeCircuit_congr _ _ _ _ _ _ rfl rfl fun j1 j2 hj => by
          simp only [wireNot]; exact congrArg (1, ·) hj
      · simp only [↓reduceIte]; rfl
  rw [heq]; exact htotal

/-! ### Part C.2: `wrapCoreTotal` and `HasDirectCircuitGen` transfer -/

def wrapCoreTotal (outLen : ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → BoolCircuit)
    (hIn : ∀ N d m B, (S N d m B).numInputs = m * d * d * (2 * B + 1))
    (hOut : ∀ N d m B, (S N d m B).numOutputs = outLen N)
    (fd fm fB : ℕ → (Fin 1 → ℕ) → ℕ) (N : ℕ) : BoolCircuit :=
  let K := (matchingTriples N).length
  if K = 0 then constCircuit N (outLen N) (fun _ => false)
  else
    let parBranches := shareParArrayCircuit N (outLen N) K
      (fun k => hdrBranchTotal outLen S hIn hOut N
        (fd N (fun _ => k.1)) (fm N (fun _ => k.1)) (fB N (fun _ => k.1)))
      (fun k => hdrBranchTotal_numInputs outLen S hIn hOut N _ _ _)
      (fun k => hdrBranchTotal_numOutputs outLen S hIn hOut N _ _ _)
    let orLayer := parReplicateCircuit (outLen N) (balancedBoolTreeCircuit K true)
    composeCircuit parBranches orLayer fun i =>
      let o := i.1 / K
      let k := i.1 % K
      have hlt : i.1 < outLen N * K := by
        simpa only [orLayer, parReplicateCircuit_numInputs, balancedBoolTreeCircuit_numInputs] using i.2
      have hKpos : 0 < K := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hlt; omega)
      have ho : o < outLen N := Nat.div_lt_of_lt_mul (by rw [mul_comm] at hlt; exact hlt)
      have hk : k < K := Nat.mod_lt i.1 hKpos
      Sum.inr ⟨k * outLen N + o, by
        rw [shareParArrayCircuit_numOutputs]
        have hle1 : (k + 1) * outLen N ≤ K * outLen N := Nat.mul_le_mul_right (outLen N) hk
        nlinarith⟩

lemma wrapCoreTotal_numInputs (outLen : ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → BoolCircuit)
    (hIn : ∀ N d m B, (S N d m B).numInputs = m * d * d * (2 * B + 1))
    (hOut : ∀ N d m B, (S N d m B).numOutputs = outLen N)
    (fd fm fB : ℕ → (Fin 1 → ℕ) → ℕ) (N : ℕ) :
    (wrapCoreTotal outLen S hIn hOut fd fm fB N).numInputs = N := by
  dsimp only [wrapCoreTotal]
  split_ifs
  · rfl
  · rw [composeCircuit_numInputs, shareParArrayCircuit_numInputs]

lemma wrapCoreTotal_numOutputs (outLen : ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → BoolCircuit)
    (hIn : ∀ N d m B, (S N d m B).numInputs = m * d * d * (2 * B + 1))
    (hOut : ∀ N d m B, (S N d m B).numOutputs = outLen N)
    (fd fm fB : ℕ → (Fin 1 → ℕ) → ℕ) (N : ℕ) :
    (wrapCoreTotal outLen S hIn hOut fd fm fB N).numOutputs = outLen N := by
  dsimp only [wrapCoreTotal]
  split_ifs
  · rfl
  · rw [composeCircuit_numOutputs, parReplicateCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs, mul_one]

private def castWrapCore (N no : ℕ) (C : BoolCircuit)
    (hIn : C.numInputs = N) (hOut : C.numOutputs = no) : BoolCircuit :=
  { numInputs := N
    numGates := C.numGates
    numOutputs := no
    gate := fun g => match C.gate g with
      | .const b => .const b
      | .input i => .input ⟨i.1, Nat.lt_of_lt_of_eq i.2 hIn⟩
      | .not c => .not c
      | .and c₁ c₂ => .and c₁ c₂
      | .or c₁ c₂ => .or c₁ c₂
    outputGate := fun o => C.outputGate ⟨o.1, Nat.lt_of_lt_of_eq o.2 hOut.symm⟩
    depth := C.depth
    acyclic := fun g => by
      have ha := C.acyclic g
      cases hg : C.gate g <;> simp only [hg, GateOp.Acyclic] at ha ⊢ <;> exact ha }

private lemma castWrapCore_eq_of_eq (N no : ℕ) (C₁ C₂ : BoolCircuit)
    (h1i : C₁.numInputs = N) (h1o : C₁.numOutputs = no)
    (h2i : C₂.numInputs = N) (h2o : C₂.numOutputs = no) (hC : C₁ = C₂) :
    castWrapCore N no C₁ h1i h1o = castWrapCore N no C₂ h2i h2o := by
  subst hC; rfl

private lemma castWrapCore_eval (N no : ℕ) (C : BoolCircuit)
    (hIn : C.numInputs = N) (hOut : C.numOutputs = no)
    (x : Fin N → Bool) (o : Fin no) :
    (castWrapCore N no C hIn hOut).eval x o =
      C.eval (fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 hIn⟩) ⟨o.1, Nat.lt_of_lt_of_eq o.2 hOut.symm⟩ := by
  let W := castWrapCore N no C hIn hOut
  let xC : Fin C.numInputs → Bool := fun i => x ⟨i.1, Nat.lt_of_lt_of_eq i.2 hIn⟩
  have hgate : ∀ d g (hg : g < C.numGates), C.depth ⟨g, hg⟩ = d →
      W.evalGate x ⟨g, hg⟩ = C.evalGate xC ⟨g, hg⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro g hg hd
      rw [BoolCircuit.evalGate_eq W x ⟨g, hg⟩, BoolCircuit.evalGate_eq C xC ⟨g, hg⟩]
      have hwg : W.gate ⟨g, hg⟩ = match C.gate ⟨g, hg⟩ with
          | .const b => .const b
          | .input i => .input ⟨i.1, Nat.lt_of_lt_of_eq i.2 hIn⟩
          | .not c => .not c
          | .and c₁ c₂ => .and c₁ c₂
          | .or c₁ c₂ => .or c₁ c₂ := rfl
      rw [hwg]
      have ha := C.acyclic ⟨g, hg⟩
      cases hcg : C.gate ⟨g, hg⟩ with
      | const b => rfl
      | input i => rfl
      | not c =>
        rw [hcg] at ha; dsimp only [GateOp.Acyclic] at ha
        exact congrArg Bool.not (ih (C.depth c) (hd ▸ ha) c.1 c.2 rfl)
      | and c₁ c₂ =>
        rw [hcg] at ha; dsimp only [GateOp.Acyclic] at ha
        exact congrArg₂ Bool.and
          (ih (C.depth c₁) (hd ▸ ha.1) c₁.1 c₁.2 rfl)
          (ih (C.depth c₂) (hd ▸ ha.2) c₂.1 c₂.2 rfl)
      | or c₁ c₂ =>
        rw [hcg] at ha; dsimp only [GateOp.Acyclic] at ha
        exact congrArg₂ Bool.or
          (ih (C.depth c₁) (hd ▸ ha.1) c₁.1 c₁.2 rfl)
          (ih (C.depth c₂) (hd ▸ ha.2) c₂.1 c₂.2 rfl)
  exact hgate (C.depth (C.outputGate ⟨o.1, Nat.lt_of_lt_of_eq o.2 hOut.symm⟩))
    (C.outputGate ⟨o.1, Nat.lt_of_lt_of_eq o.2 hOut.symm⟩).1
    (C.outputGate ⟨o.1, Nat.lt_of_lt_of_eq o.2 hOut.symm⟩).2 rfl

private lemma wrapByHeader_eq_castWrapCore (outLen : ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → BoolCircuit)
    (hIn : ∀ N d m B, (S N d m B).numInputs = m * d * d * (2 * B + 1))
    (hOut : ∀ N d m B, (S N d m B).numOutputs = outLen N)
    (fd fm fB : ℕ → (Fin 1 → ℕ) → ℕ)
    (htriple : ∀ N k (hk : k < (matchingTriples N).length),
      let t := (matchingTriples N)[k].1
      fd N (fun _ => k) = t.1 ∧ fm N (fun _ => k) = t.2.1 ∧ fB N (fun _ => k) = t.2.2)
    (N : ℕ) :
    wrapByHeader outLen S hIn hOut N =
      castWrapCore N (outLen N) (wrapCoreTotal outLen S hIn hOut fd fm fB N)
        (wrapCoreTotal_numInputs outLen S hIn hOut fd fm fB N)
        (wrapCoreTotal_numOutputs outLen S hIn hOut fd fm fB N) := by
  have h_unwrap : wrapByHeader outLen S hIn hOut N =
      castWrapCore N (outLen N)
        (wrapByHeaderCore outLen S hIn hOut N).1
        (wrapByHeaderCore outLen S hIn hOut N).2.1
        (wrapByHeaderCore outLen S hIn hOut N).2.2 := by
    unfold wrapByHeader castWrapCore
    dsimp only
    congr 1
    funext g
    cases (wrapByHeaderCore outLen S hIn hOut N).1.gate g <;> rfl
  rw [h_unwrap]
  refine castWrapCore_eq_of_eq N (outLen N)
    (wrapByHeaderCore outLen S hIn hOut N).1
    (wrapCoreTotal outLen S hIn hOut fd fm fB N)
    (wrapByHeaderCore outLen S hIn hOut N).2.1
    (wrapByHeaderCore outLen S hIn hOut N).2.2
    (wrapCoreTotal_numInputs outLen S hIn hOut fd fm fB N)
    (wrapCoreTotal_numOutputs outLen S hIn hOut fd fm fB N) ?_
  dsimp only [wrapByHeaderCore, wrapCoreTotal]
  split_ifs
  · rfl
  · dsimp only
    refine composeCircuit_congr _ _ _ _ _ _ ?_ rfl fun i1 i2 hi => by
      dsimp only; rw [hi]
    refine shareParArrayCircuit_congr _ _ _ _ _ _ _ _ _ fun k => ?_
    have ht := htriple N k.1 k.2
    dsimp only at ht
    rw [ht.1, ht.2.1, ht.2.2]
    exact (hdrBranchTotal_eq_headerGuardedBranch outLen S hIn hOut N
      (matchingTriples N)[k.1].1.1 (matchingTriples N)[k.1].1.2.1
      (matchingTriples N)[k.1].1.2.2 (matchingTriples N)[k.1].2).symm

lemma wrapByHeader_hasDirectCircuitGen (outLen : ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → BoolCircuit)
    (hIn : ∀ N d m B, (S N d m B).numInputs = m * d * d * (2 * B + 1))
    (hOut : ∀ N d m B, (S N d m B).numOutputs = outLen N)
    (hgen : HasParamDirectCircuitGen 3 (fun N p => S N (p 0) (p 1) (p 2)))
    (hpolyOut : IsLogspaceComputableFn 0 (fun N _ => outLen N)) :
    HasDirectCircuitGen (wrapByHeader outLen S hIn hOut) := by
  obtain ⟨fd, fm, fB, hfd, hfm, hfB, htriple⟩ := matchingTriples_triple_isLogspaceComputableFn
  have hbranch3 : HasParamDirectCircuitGen 3
      (fun N p => hdrBranchTotal outLen S hIn hOut N (p 0) (p 1) (p 2)) :=
    hdrBranchTotal_hasParamDirectGen outLen S hIn hOut hgen hpolyOut
  have hbranch1 : HasParamDirectCircuitGen 1
      (fun N p => hdrBranchTotal outLen S hIn hOut N (fd N p) (fm N p) (fB N p)) := by
    let fs : Fin 3 → ℕ → (Fin 1 → ℕ) → ℕ := ![fd, fm, fB]
    have hfs : ∀ j : Fin 3, IsLogspaceComputableFn 1 (fs j) := fun j => by
      fin_cases j
      · exact hfd
      · exact hfm
      · exact hfB
    exact @hasParamDirectCircuitGen_compVec 3 1
      (fun N p => hdrBranchTotal outLen S hIn hOut N (p 0) (p 1) (p 2)) hbranch3 fs hfs
  let cl := isLogspaceComputableFn_closure
  have hK0 : IsLogspaceComputableFn 0 (fun N _ => (matchingTriples N).length) :=
    matchingTriples_length_isLogspaceComputableFn
  have hpar : HasParamDirectCircuitGen 0 (fun N p =>
      shareParArrayCircuit N (outLen N) (matchingTriples N).length
        (fun k => hdrBranchTotal outLen S hIn hOut N
          (fd N (Fin.snoc p k.1)) (fm N (Fin.snoc p k.1)) (fB N (Fin.snoc p k.1)))
        (fun k => hdrBranchTotal_numInputs outLen S hIn hOut N _ _ _)
        (fun k => hdrBranchTotal_numOutputs outLen S hIn hOut N _ _ _)) :=
    shareParArrayCircuit_preserve_paramDirectGen
      (fun N _ => N) (fun N _ => outLen N) (fun N _ => (matchingTriples N).length)
      (fun N p => hdrBranchTotal outLen S hIn hOut N (fd N p) (fm N p) (fB N p))
      (cl.2.2.1 0) hpolyOut hK0 hbranch1
      (fun N p k => hdrBranchTotal_numInputs outLen S hIn hOut N _ _ _)
      (fun N p k => hdrBranchTotal_numOutputs outLen S hIn hOut N _ _ _)
  let parB : ℕ → (Fin 0 → ℕ) → BoolCircuit := fun N _ =>
    shareParArrayCircuit N (outLen N) (matchingTriples N).length
      (fun k => hdrBranchTotal outLen S hIn hOut N
        (fd N (fun _ => k.1)) (fm N (fun _ => k.1)) (fB N (fun _ => k.1)))
      (fun k => hdrBranchTotal_numInputs outLen S hIn hOut N _ _ _)
      (fun k => hdrBranchTotal_numOutputs outLen S hIn hOut N _ _ _)
  have hparB : HasParamDirectCircuitGen 0 parB := by
    have hpeq : (fun N p => shareParArrayCircuit N (outLen N) (matchingTriples N).length
        (fun k => hdrBranchTotal outLen S hIn hOut N
          (fd N (Fin.snoc p k.1)) (fm N (Fin.snoc p k.1)) (fB N (Fin.snoc p k.1)))
        (fun k => hdrBranchTotal_numInputs outLen S hIn hOut N _ _ _)
        (fun k => hdrBranchTotal_numOutputs outLen S hIn hOut N _ _ _)) = parB := by
      funext N p
      refine shareParArrayCircuit_congr _ _ _ _ _ _ _ _ _ fun k => ?_
      have hsnoc : Fin.snoc (α := fun _ => ℕ) p (k.1 : ℕ) = fun _ => k.1 := by
        funext j; fin_cases j; simp [Fin.snoc]
      rw [hsnoc]
    rw [← hpeq]; exact hpar
  let orL : ℕ → (Fin 0 → ℕ) → BoolCircuit := fun N _ =>
    parReplicateCircuit (outLen N) (balancedBoolTreeCircuit (matchingTriples N).length true)
  have horL : HasParamDirectCircuitGen 0 orL :=
    parReplicateCircuit_preserve_paramDirectGen (fun N _ => outLen N)
      (fun N _ => balancedBoolTreeCircuit (matchingTriples N).length true)
      hpolyOut (balancedBoolTreeCircuit_hasParamDirectGen _ true hK0)
  let wireW : ∀ N (p : Fin 0 → ℕ), Fin (orL N p).numInputs →
      Fin (parB N p).numInputs ⊕ Fin (parB N p).numOutputs := fun N _ i =>
    let K := (matchingTriples N).length
    have hlt : i.1 < outLen N * K := by
      simpa only [orL, parReplicateCircuit_numInputs, balancedBoolTreeCircuit_numInputs] using i.2
    have hKpos : 0 < K := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hlt; omega)
    have ho : i.1 / K < outLen N := Nat.div_lt_of_lt_mul (by rw [mul_comm] at hlt; exact hlt)
    have hk : i.1 % K < K := Nat.mod_lt i.1 hKpos
    Sum.inr ⟨(i.1 % K) * outLen N + i.1 / K, by
      dsimp only [parB]; rw [shareParArrayCircuit_numOutputs]
      have hle1 : (i.1 % K + 1) * outLen N ≤ K * outLen N := Nat.mul_le_mul_right (outLen N) hk
      nlinarith⟩
  let compW : ℕ → (Fin 0 → ℕ) → BoolCircuit := fun N p => composeCircuit (parB N p) (orL N p) (wireW N p)
  have hcompW : HasParamDirectCircuitGen 0 compW := by
    have hK1 : IsLogspaceComputableFn 1 (fun N _ => (matchingTriples N).length) :=
      isLogspaceComputableFn_weakenLast hK0
    have hout1 : IsLogspaceComputableFn 1 (fun N _ => outLen N) :=
      isLogspaceComputableFn_weakenLast hpolyOut
    have hprod1 : IsLogspaceComputableFn 1 (fun N _ => outLen N * (matchingTriples N).length) :=
      cl.2.2.2.2.2.1 1 _ _ hout1 hK1
    have hidx1 : IsLogspaceComputableFn 1 (fun _ a => a (Fin.last 0)) := cl.2.1 1 (Fin.last 0)
    refine composeCircuit_preserve_paramDirectGen parB orL wireW hparB horL ?_ ?_
    · refine isLogspaceComputableFn_congr (fun N a => ?_)
        (registerComputable_ifLt _ _ _ _ hidx1 hprod1 (cl.1 1 1) (cl.1 1 0))
      dsimp only
      by_cases hc : a (Fin.last 0) < outLen N * (matchingTriples N).length
      · have hc' : a (Fin.last 0) < (orL N fun i => a i.castSucc).numInputs := by
          simpa only [orL, parReplicateCircuit_numInputs, balancedBoolTreeCircuit_numInputs] using hc
        simp only [dif_pos hc', if_pos hc]; rfl
      · have hc' : ¬ a (Fin.last 0) < (orL N fun i => a i.castSucc).numInputs := by
          simpa only [orL, parReplicateCircuit_numInputs, balancedBoolTreeCircuit_numInputs] using hc
        simp only [dif_neg hc', if_neg hc]
    · have hq1 := cl.2.2.2.2.2.2.1 1 _ _ hidx1 hK1
      have hr1 := cl.2.2.2.2.2.2.2.1 1 _ _ hidx1 hK1
      have hwIdx := cl.2.2.2.1 1 _ _ (cl.2.2.2.2.2.1 1 _ _ hr1 hout1) hq1
      refine isLogspaceComputableFn_congr (fun N a => ?_)
        (registerComputable_ifLt _ _ _ _ hidx1 hprod1 hwIdx (cl.1 1 0))
      dsimp only
      by_cases hc : a (Fin.last 0) < outLen N * (matchingTriples N).length
      · have hKne : (matchingTriples N).length ≠ 0 := fun h => by rw [h, mul_zero] at hc; omega
        have hc' : a (Fin.last 0) < (orL N fun i => a i.castSucc).numInputs := by
          simpa only [orL, parReplicateCircuit_numInputs, balancedBoolTreeCircuit_numInputs] using hc
        simp only [dif_pos hc', if_pos hc, if_neg hKne]; rfl
      · have hc' : ¬ a (Fin.last 0) < (orL N fun i => a i.castSucc).numInputs := by
          simpa only [orL, parReplicateCircuit_numInputs, balancedBoolTreeCircuit_numInputs] using hc
        simp only [dif_neg hc', if_neg hc]
  let zeroC : ℕ → (Fin 0 → ℕ) → BoolCircuit := fun N _ => constCircuit N (outLen N) (fun _ => false)
  have hzeroC : HasParamDirectCircuitGen 0 zeroC :=
    constCircuit_hasParamDirectGen (fun N _ => N) (fun N _ => outLen N) (fun _ _ _ => false)
      (cl.2.2.1 0) hpolyOut
      (isLogspaceComputableFn_congr (fun N a => by
        dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_ite, ite_self]) (cl.1 1 0))
  have htot0 : HasParamDirectCircuitGen 0 (fun N (_ : Fin 0 → ℕ) => wrapCoreTotal outLen S hIn hOut fd fm fB N) := by
    have hite := hasParamDirectCircuitGen_ite (fun N _ => (matchingTriples N).length) zeroC compW hK0 hzeroC hcompW
    have heq0 : (fun N (p : Fin 0 → ℕ) => if (matchingTriples N).length = 0 then zeroC N p else compW N p) =
        fun N _ => wrapCoreTotal outLen S hIn hOut fd fm fB N := by
      funext N p
      dsimp only [wrapCoreTotal]
    rw [← heq0]; exact hite
  have hdirT : HasDirectCircuitGen (wrapCoreTotal outLen S hIn hOut fd fm fB) :=
    hasParamDirectCircuitGen_of_zero_arity _ htot0
  have hcast : ∀ N, wrapByHeader outLen S hIn hOut N =
      castWrapCore N (outLen N) (wrapCoreTotal outLen S hIn hOut fd fm fB N)
        (wrapCoreTotal_numInputs outLen S hIn hOut fd fm fB N)
        (wrapCoreTotal_numOutputs outLen S hIn hOut fd fm fB N) :=
    fun N => wrapByHeader_eq_castWrapCore outLen S hIn hOut fd fm fB htriple N
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isLogspaceComputableFn_congr (fun N _ => by
      rw [wrapByHeader_numInputs, wrapCoreTotal_numInputs]) hdirT.numInputs_comp
  · exact isLogspaceComputableFn_congr (fun N _ => by
      rw [hcast N]; rfl) hdirT.numGates_comp
  · exact isLogspaceComputableFn_congr (fun N _ => by
      rw [wrapByHeader_numOutputs, wrapCoreTotal_numOutputs]) hdirT.numOutputs_comp
  · exact isLogspaceComputableFn_congr (fun N a => by
      have hng : (wrapByHeader outLen S hIn hOut N).numGates =
          (wrapCoreTotal outLen S hIn hOut fd fm fB N).numGates := by
        rw [hcast N]; rfl
      by_cases hg : a 0 < (wrapByHeader outLen S hIn hOut N).numGates
      · have hgT : a 0 < (wrapCoreTotal outLen S hIn hOut fd fm fB N).numGates := by omega
        rw [dif_pos hg, dif_pos hgT]
        have hgt := bc_gateTag_eq (hcast N) ⟨a 0, hg⟩ ⟨a 0, hgT⟩ rfl
        rw [hgt]
        dsimp only [castWrapCore]
        cases (wrapCoreTotal outLen S hIn hOut fd fm fB N).gate ⟨a 0, hgT⟩ <;> rfl
      · have hgT : ¬ a 0 < (wrapCoreTotal outLen S hIn hOut fd fm fB N).numGates := by omega
        rw [dif_neg hg, dif_neg hgT]) hdirT.gateTag_comp
  · exact isLogspaceComputableFn_congr (fun N a => by
      have hng : (wrapByHeader outLen S hIn hOut N).numGates =
          (wrapCoreTotal outLen S hIn hOut fd fm fB N).numGates := by
        rw [hcast N]; rfl
      by_cases hg : a 0 < (wrapByHeader outLen S hIn hOut N).numGates
      · have hgT : a 0 < (wrapCoreTotal outLen S hIn hOut fd fm fB N).numGates := by omega
        rw [dif_pos hg, dif_pos hgT]
        have hgt := bc_gateArg1_eq (hcast N) ⟨a 0, hg⟩ ⟨a 0, hgT⟩ rfl
        rw [hgt]
        dsimp only [castWrapCore]
        cases (wrapCoreTotal outLen S hIn hOut fd fm fB N).gate ⟨a 0, hgT⟩ <;> rfl
      · have hgT : ¬ a 0 < (wrapCoreTotal outLen S hIn hOut fd fm fB N).numGates := by omega
        rw [dif_neg hg, dif_neg hgT]) hdirT.gateArg1_comp
  · exact isLogspaceComputableFn_congr (fun N a => by
      have hng : (wrapByHeader outLen S hIn hOut N).numGates =
          (wrapCoreTotal outLen S hIn hOut fd fm fB N).numGates := by
        rw [hcast N]; rfl
      by_cases hg : a 0 < (wrapByHeader outLen S hIn hOut N).numGates
      · have hgT : a 0 < (wrapCoreTotal outLen S hIn hOut fd fm fB N).numGates := by omega
        rw [dif_pos hg, dif_pos hgT]
        have hgt := bc_gateArg2_eq (hcast N) ⟨a 0, hg⟩ ⟨a 0, hgT⟩ rfl
        rw [hgt]
        dsimp only [castWrapCore]
        cases (wrapCoreTotal outLen S hIn hOut fd fm fB N).gate ⟨a 0, hgT⟩ <;> rfl
      · have hgT : ¬ a 0 < (wrapCoreTotal outLen S hIn hOut fd fm fB N).numGates := by omega
        rw [dif_neg hg, dif_neg hgT]) hdirT.gateArg2_comp
  · exact isLogspaceComputableFn_congr (fun N a => by
      have hng : (wrapByHeader outLen S hIn hOut N).numGates =
          (wrapCoreTotal outLen S hIn hOut fd fm fB N).numGates := by
        rw [hcast N]; rfl
      by_cases hg : a 0 < (wrapByHeader outLen S hIn hOut N).numGates
      · have hgT : a 0 < (wrapCoreTotal outLen S hIn hOut fd fm fB N).numGates := by omega
        rw [dif_pos hg, dif_pos hgT]
        exact bc_depth_eq (hcast N) ⟨a 0, hg⟩ ⟨a 0, hgT⟩ rfl
      · have hgT : ¬ a 0 < (wrapCoreTotal outLen S hIn hOut fd fm fB N).numGates := by omega
        rw [dif_neg hg, dif_neg hgT]) hdirT.depth_comp
  · exact isLogspaceComputableFn_congr (fun N a => by
      have hno : (wrapByHeader outLen S hIn hOut N).numOutputs =
          (wrapCoreTotal outLen S hIn hOut fd fm fB N).numOutputs := by
        rw [wrapByHeader_numOutputs, wrapCoreTotal_numOutputs]
      by_cases ho : a 0 < (wrapByHeader outLen S hIn hOut N).numOutputs
      · have hoT : a 0 < (wrapCoreTotal outLen S hIn hOut fd fm fB N).numOutputs := by omega
        have hoC : a 0 < (castWrapCore N (outLen N) (wrapCoreTotal outLen S hIn hOut fd fm fB N)
            (wrapCoreTotal_numInputs outLen S hIn hOut fd fm fB N)
            (wrapCoreTotal_numOutputs outLen S hIn hOut fd fm fB N)).numOutputs := by
          change a 0 < outLen N
          rw [← wrapByHeader_numOutputs outLen S hIn hOut N]; exact ho
        rw [dif_pos ho, dif_pos hoT]
        have h1 := bc_outputGate_eq (hcast N) ⟨a 0, ho⟩ ⟨a 0, hoC⟩ rfl
        rw [h1]; dsimp only [castWrapCore]
      · have hoT : ¬ a 0 < (wrapCoreTotal outLen S hIn hOut fd fm fB N).numOutputs := by omega
        rw [dif_neg ho, dif_neg hoT]) hdirT.outputGate_comp

/-! ### Part C.3: Size and depth bounds for `wrapByHeader` -/

lemma matchingTriples_length_le (N : ℕ) : (matchingTriples N).length ≤ N * N * N := by
  have h1 : (matchingTriples N).length = ((matchingTriples N).map Subtype.val).length :=
    (List.length_map _).symm
  rw [h1, matchingTriples_map_val]
  calc (List.filterMap _ (List.range (N * N * N))).length
      ≤ (List.range (N * N * N)).length := List.length_filterMap_le _ _
    _ = N * N * N := List.length_range

lemma matchingTriples_mem_bounds (N k : ℕ) (hk : k < (matchingTriples N).length) :
    1 ≤ (matchingTriples N)[k].1.1 ∧
    1 ≤ (matchingTriples N)[k].1.2.1 ∧
    1 ≤ (matchingTriples N)[k].1.2.2 ∧
    encLen (matchingTriples N)[k].1.1 (matchingTriples N)[k].1.2.1 (matchingTriples N)[k].1.2.2 = N := by
  have hmem : (matchingTriples N)[k].1 ∈ (matchingTriples N).map Subtype.val :=
    List.mem_map_of_mem (List.getElem_mem hk)
  rw [matchingTriples_map_val, List.mem_filterMap] at hmem
  rcases hmem with ⟨u, _, hu⟩
  dsimp only at hu
  split_ifs at hu with heq
  have hmem_eq := Option.some.inj hu
  have h1 : _ = (matchingTriples N)[k].1.1 := congrArg Prod.fst hmem_eq
  have h2 : _ = (matchingTriples N)[k].1.2.1 := congrArg (fun p => p.2.1) hmem_eq
  have h3 : _ = (matchingTriples N)[k].1.2.2 := congrArg (fun p => p.2.2) hmem_eq
  dsimp only at h1 h2 h3
  refine ⟨?_, ?_, ?_, (matchingTriples N)[k].2⟩
  · rw [← h1]; exact Nat.succ_le_succ (Nat.zero_le _)
  · rw [← h2]; exact Nat.succ_le_succ (Nat.zero_le _)
  · rw [← h3]; exact Nat.succ_le_succ (Nat.zero_le _)

lemma headerGuardedBranch_size_le (N d m B : ℕ) (S : ℕ → ℕ → ℕ → ℕ → BoolCircuit)
    (hIn : (S N d m B).numInputs = m * d * d * (2 * B + 1))
    (outLen : ℕ) (hOut : (S N d m B).numOutputs = outLen)
    (hEq : encLen d m B = N) :
    (headerGuardedBranch N d m B S hIn outLen hOut hEq).size ≤
      16 * N + 8 + (S N d m B).size + 4 * outLen := by
  have hlen_le : (encodeHeader d m B).length ≤ N := by
    have he := encLen_eq d m B
    omega
  dsimp only [headerGuardedBranch]
  rw [composeCircuit_size, shareParCircuit_size, composeCircuit_size, composeCircuit_size,
    composeCircuit_size, bitwiseOpCircuit_size, wirePermCircuit_size]
  have hbt := balancedBoolTreeCircuit_size (encodeHeader d m B).length false
  have hx_gen : ∀ f hi ho, (∀ i, (f i).size ≤ 3) →
      (shareParArrayCircuit N 1 (encodeHeader d m B).length f hi ho).size ≤
        4 * (encodeHeader d m B).length := fun f hi ho hf => by
    refine le_trans (shareParArrayCircuit_size_le _ _ _ _ _ _ 3 hf) ?_
    exact le_of_eq (by ring)
  refine le_trans (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (?_ : _ ≤ 4 * (encodeHeader d m B).length) hbt) le_rfl)
    (Nat.add_le_add (Nat.add_le_add (?_ : _ ≤ 4 * (encodeHeader d m B).length) hbt) le_rfl)) le_rfl) ?_
  · refine hx_gen _ _ _ ?_
    intro i; split_ifs
    · rw [wirePermCircuit_size]; omega
    · rw [composeCircuit_size, wirePermCircuit_size, bitwiseNotCircuit_size]
  · refine hx_gen _ _ _ ?_
    intro i; split_ifs
    · rw [wirePermCircuit_size]; omega
    · rw [composeCircuit_size, wirePermCircuit_size, bitwiseNotCircuit_size]
  · omega

lemma headerGuardedBranch_circuitDepth_le (N d m B : ℕ) (S : ℕ → ℕ → ℕ → ℕ → BoolCircuit)
    (hIn : (S N d m B).numInputs = m * d * d * (2 * B + 1))
    (outLen : ℕ) (hOut : (S N d m B).numOutputs = outLen)
    (hEq : encLen d m B = N) :
    (headerGuardedBranch N d m B S hIn outLen hOut hEq).circuitDepth ≤
      Nat.log 2 (N + 2) + 8 + (S N d m B).circuitDepth := by
  have hlen_le : (encodeHeader d m B).length ≤ N := by
    have he := encLen_eq d m B
    omega
  dsimp only [headerGuardedBranch]
  have htree_d : (balancedBoolTreeCircuit (encodeHeader d m B).length false).circuitDepth ≤
      Nat.log 2 (N + 2) + 2 := by
    have hb := balancedBoolTreeCircuit_circuitDepth (encodeHeader d m B).length false
    have hlog := Nat.log_mono_right (b := 2) (show (encodeHeader d m B).length + 1 ≤ N + 2 by omega)
    omega
  have hop_d := bitwiseOpCircuit_circuitDepth outLen true
  have hxd_gen : ∀ f hi ho, (∀ i, (f i).circuitDepth ≤ 2) →
      (shareParArrayCircuit N 1 (encodeHeader d m B).length f hi ho).circuitDepth ≤ 2 :=
    fun _ _ _ hf => shareParArrayCircuit_circuitDepth_le _ _ _ _ _ _ 2 hf
  refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
  refine le_trans (Nat.add_le_add (Nat.add_le_add
    (le_trans (shareParCircuit_circuitDepth _ _ _)
      (max_le (?_ : _ ≤ Nat.log 2 (N + 2) + 6 + (S N d m B).circuitDepth) ?_))
    le_rfl) hop_d) ?_
  · refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (composeCircuit_circuitDepth_le _ _ _) _) _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (hxd_gen _ _ _ ?_) _) _) _) _) ?_
    · intro i; split_ifs
      · rw [wirePermCircuit_circuitDepth]; omega
      · refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
        rw [wirePermCircuit_circuitDepth]
        have hnb := bitwiseNotCircuit_circuitDepth 1
        omega
    · omega
  · refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
    rw [wirePermCircuit_circuitDepth]
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (composeCircuit_circuitDepth_le _ _ _) _) _) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (hxd_gen _ _ _ ?_) _) _) _) _) ?_
    · intro i; split_ifs
      · rw [wirePermCircuit_circuitDepth]; omega
      · refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
        rw [wirePermCircuit_circuitDepth]
        have hnb := bitwiseNotCircuit_circuitDepth 1
        omega
    · omega
  · omega

lemma wrapByHeader_size_and_depth_bounds (outLen : ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → BoolCircuit)
    (hIn : ∀ N d m B, (S N d m B).numInputs = m * d * d * (2 * B + 1))
    (hOut : ∀ N d m B, (S N d m B).numOutputs = outLen N)
    (hpolyOut : ∃ pOut : Polynomial ℕ, ∀ N, outLen N ≤ pOut.eval N)
    (hsize : ∃ pS : Polynomial ℕ, ∀ N d m B,
      1 ≤ d → 1 ≤ m → 1 ≤ B → encLen d m B = N → (S N d m B).size ≤ pS.eval N)
    (hdepth : ∃ dS : ℕ, ∀ N d m B,
      1 ≤ d → 1 ≤ m → 1 ≤ B → encLen d m B = N →
      (S N d m B).circuitDepth ≤ dS * (Nat.log 2 (N + 2)) ^ 2) :
    (∃ sizePoly : Polynomial ℕ, ∀ N, (wrapByHeader outLen S hIn hOut N).size ≤ sizePoly.eval N) ∧
    (∃ depthC : ℕ, ∀ N, (wrapByHeader outLen S hIn hOut N).circuitDepth ≤ depthC * (Nat.log 2 (N + 2)) ^ 2) := by
  obtain ⟨pOut, hpOut⟩ := hpolyOut
  obtain ⟨pS, hpS⟩ := hsize
  obtain ⟨dS, hdS⟩ := hdepth
  let sizePoly : Polynomial ℕ :=
    Polynomial.X ^ 3 * (Polynomial.C 16 * Polynomial.X + Polynomial.C 9 + pS + Polynomial.C 4 * pOut) +
    pOut * (Polynomial.C 4 * (Polynomial.X ^ 3 + Polynomial.C 1) + Polynomial.C 1)
  refine ⟨⟨sizePoly, fun N => ?_⟩, ⟨dS + 18, fun N => ?_⟩⟩
  · change (wrapByHeaderCore outLen S hIn hOut N).1.size ≤ sizePoly.eval N
    dsimp only [wrapByHeaderCore]
    split_ifs with hK0
    · rw [constCircuit_size]
      have h1 := hpOut N
      calc outLen N ≤ pOut.eval N := h1
        _ = pOut.eval N * 1 := (Nat.mul_one _).symm
        _ ≤ pOut.eval N * (4 * (N ^ 3 + 1) + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        _ ≤ sizePoly.eval N := by
          dsimp only [sizePoly]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X]
          exact Nat.le_add_left _ _
    · rw [composeCircuit_size]
      have hK_le : (matchingTriples N).length ≤ N * N * N := matchingTriples_length_le N
      have hpart1 : (matchingTriples N).length * (16 * N + 9 + pS.eval N + 4 * pOut.eval N) ≤
          N ^ 3 * (16 * N + 9 + pS.eval N + 4 * pOut.eval N) := by
        exact Nat.mul_le_mul_right _ (by rw [show N ^ 3 = N * N * N by ring]; exact hK_le)
      have hpart2 : outLen N * (4 * ((matchingTriples N).length + 1) + 1) ≤
          pOut.eval N * (4 * (N ^ 3 + 1) + 1) := by
        have ho := hpOut N
        have hK3 : (matchingTriples N).length ≤ N ^ 3 := by rw [show N ^ 3 = N * N * N by ring]; exact hK_le
        exact Nat.mul_le_mul ho (by omega)
      refine le_trans (Nat.add_le_add
        (?_ : _ ≤ (matchingTriples N).length * (16 * N + 9 + pS.eval N + 4 * pOut.eval N))
        (?_ : _ ≤ outLen N * (4 * ((matchingTriples N).length + 1) + 1))) ?_
      · refine le_trans (shareParArrayCircuit_size_le _ _ _ _ _ _
            (16 * N + 8 + pS.eval N + 4 * pOut.eval N) ?_) (le_of_eq (by ring))
        intro k
        obtain ⟨hd1, hm1, hB1, hEqk⟩ := matchingTriples_mem_bounds N k.1 k.2
        have hb := headerGuardedBranch_size_le N _ _ _ S (hIn N _ _ _) (outLen N) (hOut N _ _ _) hEqk
        have hs := hpS N _ _ _ hd1 hm1 hB1 hEqk
        have ho := hpOut N
        omega
      · rw [parReplicateCircuit_size]
        have hbt : (balancedBoolTreeCircuit (matchingTriples N).length true).numGates ≤
            4 * ((matchingTriples N).length + 1) :=
          balancedBoolTreeCircuit_size (matchingTriples N).length true
        exact Nat.mul_le_mul_left _ (by omega)
      · refine le_trans (Nat.add_le_add hpart1 hpart2) (le_of_eq ?_)
        dsimp only [sizePoly]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
  · change (wrapByHeaderCore outLen S hIn hOut N).1.circuitDepth ≤ (dS + 18) * (Nat.log 2 (N + 2)) ^ 2
    dsimp only [wrapByHeaderCore]
    split_ifs with hK0
    · rw [constCircuit_circuitDepth]; exact Nat.zero_le _
    · have hK_le : (matchingTriples N).length ≤ N * N * N := matchingTriples_length_le N
      have hL_pos : 1 ≤ Nat.log 2 (N + 2) := by
        calc 1 = Nat.log 2 2 := by decide
          _ ≤ Nat.log 2 (N + 2) := Nat.log_mono_right (by omega)
      have hL_le_sq : Nat.log 2 (N + 2) ≤ (Nat.log 2 (N + 2)) ^ 2 := by
        calc Nat.log 2 (N + 2) = Nat.log 2 (N + 2) * 1 := (mul_one _).symm
          _ ≤ Nat.log 2 (N + 2) * Nat.log 2 (N + 2) := Nat.mul_le_mul_left _ hL_pos
          _ = (Nat.log 2 (N + 2)) ^ 2 := (sq _).symm
      have hlogK : Nat.log 2 ((matchingTriples N).length + 1) ≤ 3 * Nat.log 2 (N + 2) + 2 := by
        have hlt_pow : N + 2 < 2 ^ (Nat.log 2 (N + 2) + 1) :=
          Nat.lt_pow_succ_log_self (by decide) (N + 2)
        have hcube_lt : (N + 2) ^ 3 < 2 ^ (3 * (Nat.log 2 (N + 2) + 1)) := by
          calc (N + 2) ^ 3 < (2 ^ (Nat.log 2 (N + 2) + 1)) ^ 3 := Nat.pow_lt_pow_left hlt_pow (by decide)
            _ = 2 ^ (3 * (Nat.log 2 (N + 2) + 1)) := by rw [← pow_mul]; ring_nf
        have hK_cube : (matchingTriples N).length + 1 < (N + 2) ^ 3 := by
          nlinarith
        have hpow_lt : (matchingTriples N).length + 1 < 2 ^ (3 * (Nat.log 2 (N + 2) + 1)) :=
          lt_trans hK_cube hcube_lt
        have hlog_lt : Nat.log 2 ((matchingTriples N).length + 1) < 3 * (Nat.log 2 (N + 2) + 1) :=
          Nat.log_lt_of_lt_pow (by omega) hpow_lt
        omega
      have hor_d : (parReplicateCircuit (outLen N) (balancedBoolTreeCircuit (matchingTriples N).length true)).circuitDepth ≤
          Nat.log 2 ((matchingTriples N).length + 1) + 2 := by
        have hp := (parReplicateCircuit_circuitDepth (outLen N) (balancedBoolTreeCircuit (matchingTriples N).length true)).1
        have hb := balancedBoolTreeCircuit_circuitDepth (matchingTriples N).length true
        omega
      refine le_trans (composeCircuit_circuitDepth_le _ _ _) ?_
      refine le_trans (Nat.add_le_add
        (Nat.add_le_add
          (?_ : _ ≤ Nat.log 2 (N + 2) + 8 + dS * (Nat.log 2 (N + 2)) ^ 2)
          le_rfl)
        hor_d) ?_
      · refine shareParArrayCircuit_circuitDepth_le _ _ _ _ _ _ _ ?_
        intro k
        obtain ⟨hd1, hm1, hB1, hEqk⟩ := matchingTriples_mem_bounds N k.1 k.2
        have hb := headerGuardedBranch_circuitDepth_le N _ _ _ S (hIn N _ _ _) (outLen N) (hOut N _ _ _) hEqk
        have hd := hdS N _ _ _ hd1 hm1 hB1 hEqk
        omega
      · have hsq_ge1 : 1 ≤ (Nat.log 2 (N + 2)) ^ 2 := le_trans hL_pos hL_le_sq
        have hsum_le : Nat.log 2 (N + 2) + 8 + dS * (Nat.log 2 (N + 2)) ^ 2 + 1 +
            (Nat.log 2 ((matchingTriples N).length + 1) + 2) ≤
            4 * Nat.log 2 (N + 2) + 13 + dS * (Nat.log 2 (N + 2)) ^ 2 := by
          omega
        refine le_trans hsum_le ?_
        nlinarith

/-! ### Part C.4: Semantic correctness for `wrapByHeader` -/

private lemma bc_eval_eq_of_eq {C₁ C₂ : BoolCircuit} (hC : C₁ = C₂)
    (x₁ : Fin C₁.numInputs → Bool) (x₂ : Fin C₂.numInputs → Bool)
    (hx : ∀ i1 i2, i1.1 = i2.1 → x₁ i1 = x₂ i2)
    (o₁ : Fin C₁.numOutputs) (o₂ : Fin C₂.numOutputs) (ho : o₁.1 = o₂.1) :
    C₁.eval x₁ o₁ = C₂.eval x₂ o₂ := by
  subst hC; cases Fin.ext ho
  congr 1; funext i; exact hx i i rfl

private def hdrXnorBranch (N : ℕ) (hdr : List Bool) (hlen : hdr.length ≤ N)
    (i : Fin hdr.length) : BoolCircuit :=
  let wire1 := wirePermCircuit N 1 (fun _ => ⟨i.1, Nat.lt_of_lt_of_le i.2 hlen⟩)
  if hdr[i.1]'i.2 then wire1
  else composeCircuit wire1 (bitwiseNotCircuit 1) fun j =>
    Sum.inr ⟨j.1, Nat.lt_of_lt_of_eq j.2
      ((bitwiseNotCircuit_numInputs 1).trans (wirePermCircuit_numOutputs _ _ _).symm)⟩

private lemma hdrXnorBranch_numInputs (N : ℕ) (hdr : List Bool) (hlen : hdr.length ≤ N)
    (i : Fin hdr.length) : (hdrXnorBranch N hdr hlen i).numInputs = N := by
  dsimp only [hdrXnorBranch]; split_ifs
  · exact wirePermCircuit_numInputs _ _ _
  · exact (composeCircuit_numInputs _ _ _).trans (wirePermCircuit_numInputs _ _ _)

private lemma hdrXnorBranch_numOutputs (N : ℕ) (hdr : List Bool) (hlen : hdr.length ≤ N)
    (i : Fin hdr.length) : (hdrXnorBranch N hdr hlen i).numOutputs = 1 := by
  dsimp only [hdrXnorBranch]; split_ifs
  · exact wirePermCircuit_numOutputs _ _ _
  · exact (composeCircuit_numOutputs _ _ _).trans (bitwiseNotCircuit_numOutputs _)

private def hdrXnorChecks (N : ℕ) (hdr : List Bool) (hlen : hdr.length ≤ N) : BoolCircuit :=
  shareParArrayCircuit N 1 hdr.length (hdrXnorBranch N hdr hlen)
    (hdrXnorBranch_numInputs N hdr hlen) (hdrXnorBranch_numOutputs N hdr hlen)

private lemma hdrXnorChecks_numInputs (N : ℕ) (hdr : List Bool) (hlen : hdr.length ≤ N) :
    (hdrXnorChecks N hdr hlen).numInputs = N :=
  shareParArrayCircuit_numInputs _ _ _ _ _ _

private lemma hdrXnorChecks_numOutputs (N : ℕ) (hdr : List Bool) (hlen : hdr.length ≤ N) :
    (hdrXnorChecks N hdr hlen).numOutputs = hdr.length :=
  (shareParArrayCircuit_numOutputs _ _ _ _ _ _).trans (mul_one _)

private lemma hdrXnorChecks_eval (N : ℕ) (hdr : List Bool) (hlen : hdr.length ≤ N)
    (x : Fin N → Bool) (i : Fin hdr.length)
    (ho : i.1 < (hdrXnorChecks N hdr hlen).numOutputs) :
    (hdrXnorChecks N hdr hlen).eval x ⟨i.1, ho⟩ = true ↔
      x ⟨i.1, Nat.lt_of_lt_of_le i.2 hlen⟩ = hdr[i.1]'i.2 := by
  have he := shareParArrayCircuit_eval N 1 hdr.length (hdrXnorBranch N hdr hlen)
    (hdrXnorBranch_numInputs N hdr hlen) (hdrXnorBranch_numOutputs N hdr hlen) x ⟨i.1, ho⟩
  have h0_lt : 0 < (hdrXnorBranch N hdr hlen i).numOutputs :=
    Nat.lt_of_lt_of_eq (by decide) (hdrXnorBranch_numOutputs N hdr hlen i).symm
  have he2 : (hdrXnorChecks N hdr hlen).eval x ⟨i.1, ho⟩ =
      (hdrXnorBranch N hdr hlen i).eval
        (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 (hdrXnorBranch_numInputs N hdr hlen i)⟩)
        ⟨0, h0_lt⟩ := by
    refine he.trans (bc_eval_eq_of_eq (congrArg (hdrXnorBranch N hdr hlen) (Fin.ext (Nat.div_one i.1)))
      _ _ (fun _ _ h => congrArg x (Fin.ext h)) _ _ (Nat.mod_one i.1))
  rw [he2]
  dsimp only [hdrXnorBranch]
  let w1 := wirePermCircuit N 1 (fun _ => ⟨i.1, Nat.lt_of_lt_of_le i.2 hlen⟩)
  change (if hdr[i.1]'i.2 then w1
      else composeCircuit w1 (bitwiseNotCircuit 1) fun j => Sum.inr ⟨j.1, Nat.lt_of_lt_of_eq j.2
        ((bitwiseNotCircuit_numInputs 1).trans (wirePermCircuit_numOutputs _ _ _).symm)⟩).eval
      (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 (hdrXnorBranch_numInputs N hdr hlen i)⟩) ⟨0, h0_lt⟩ = true ↔
    x ⟨i.1, Nat.lt_of_lt_of_le i.2 hlen⟩ = hdr[i.1]'i.2
  split_ifs with hbi
  · have hw := wirePermCircuit_eval N 1 (fun _ => ⟨i.1, Nat.lt_of_lt_of_le i.2 hlen⟩)
      (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 (wirePermCircuit_numInputs N 1 _)⟩)
      ⟨0, by rw [wirePermCircuit_numOutputs]; decide⟩
    have h1 := bc_eval_eq_of_eq (if_pos hbi)
      (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 (hdrXnorBranch_numInputs N hdr hlen i)⟩)
      (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 (wirePermCircuit_numInputs N 1 _)⟩)
      (fun _ _ h => congrArg x (Fin.ext h))
      ⟨0, h0_lt⟩ ⟨0, by rw [wirePermCircuit_numOutputs]; decide⟩ rfl
    rw [h1.trans hw]
    dsimp only; rw [hbi]
  · have hce := composeCircuit_eval w1 (bitwiseNotCircuit 1)
      (fun j => Sum.inr ⟨j.1, Nat.lt_of_lt_of_eq j.2
        ((bitwiseNotCircuit_numInputs 1).trans (wirePermCircuit_numOutputs _ _ _).symm)⟩)
      (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 (wirePermCircuit_numInputs N 1 _)⟩)
      ⟨0, by rw [bitwiseNotCircuit_numOutputs]; decide⟩
    have h1 := bc_eval_eq_of_eq (if_neg hbi)
      (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 (hdrXnorBranch_numInputs N hdr hlen i)⟩)
      (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2
        ((composeCircuit_numInputs w1 (bitwiseNotCircuit 1) _).trans (wirePermCircuit_numInputs N 1 _))⟩)
      (fun _ _ h => congrArg x (Fin.ext h))
      ⟨0, h0_lt⟩ ⟨0, by rw [composeCircuit_numOutputs, bitwiseNotCircuit_numOutputs]; decide⟩ rfl
    have hw := wirePermCircuit_eval N 1 (fun _ => ⟨i.1, Nat.lt_of_lt_of_le i.2 hlen⟩)
      (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 (wirePermCircuit_numInputs N 1 _)⟩)
      ⟨0, by rw [wirePermCircuit_numOutputs]; decide⟩
    have hbn := bitwiseNotCircuit_eval 1
      (fun _ => w1.eval (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 (wirePermCircuit_numInputs N 1 _)⟩)
        ⟨0, by rw [wirePermCircuit_numOutputs]; decide⟩)
      ⟨0, by rw [bitwiseNotCircuit_numOutputs]; decide⟩
    have hce2 := ((h1.trans (bc_eval_eq_of_eq rfl _ _ (fun _ _ h => congrArg x (Fin.ext h)) _ _ rfl)).trans hce).trans
      ((bc_eval_eq_of_eq rfl _ _ (fun i1 _ _ => by
          dsimp only
          exact congrArg (w1.eval (fun j => x ⟨j.1, Nat.lt_of_lt_of_eq j.2 (wirePermCircuit_numInputs N 1 _)⟩))
            (Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq i1.2 (bitwiseNotCircuit_numInputs 1)))))
        _ _ rfl).trans hbn)
    have hfin := hce2.trans (congrArg Bool.not
      ((bc_eval_eq_of_eq (rfl : w1 = _) _ _ (fun _ _ h => congrArg x (Fin.ext h)) _ _ rfl).trans hw))
    rw [hfin]
    have hf : hdr[i.1]'i.2 = false := Bool.eq_false_iff.mpr hbi
    rw [hf]
    cases x ⟨i.1, Nat.lt_of_lt_of_le i.2 hlen⟩ <;> simp

private lemma headerGuardedBranch_eval_match (d m B : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B)
    (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
    (S : ℕ → ℕ → ℕ → ℕ → BoolCircuit)
    (hIn : ∀ N d' m' B', (S N d' m' B').numInputs = m' * d' * d' * (2 * B' + 1))
    (outLen : ℕ → ℕ) (hOut : ∀ N d' m' B', (S N d' m' B').numOutputs = outLen N)
    (hin : Fin (encLen d m B) → Bool)
    (henc : ∀ i : Fin (encLen d m B), hin i = (encodeRatInput d m B P)[i.1]'(by
      rw [(encodeRatInput_length_and_bounds d m B hd hm hB P).1]; exact i.2))
    (hpay : Fin (S (encLen d m B) d m B).numInputs → Bool)
    (hpay_eq : ∀ i, hpay i = (encodePayload d m B P)[i.1]'(by
      have hlen := (encodeRatInput_length_and_bounds d m B hd hm hB P).1
      dsimp only [encodeRatInput, encLen] at hlen
      rw [List.length_append, add_left_cancel_iff] at hlen
      have hi : i.1 < m * d * d * (2 * B + 1) := by rw [← hIn]; exact i.2
      omega))
    (d' m' B' : ℕ) (hEq' : encLen d' m' B' = encLen d m B)
    (o : Fin (headerGuardedBranch (encLen d m B) d' m' B' S (hIn _ d' m' B')
      (outLen (encLen d m B)) (hOut _ d' m' B') hEq').numOutputs) :
    (headerGuardedBranch (encLen d m B) d' m' B' S (hIn _ d' m' B')
      (outLen (encLen d m B)) (hOut _ d' m' B') hEq').eval
      (fun i => hin ⟨i.1, i.2⟩) o =
      if (d', m', B') = (d, m, B) then
        (S (encLen d m B) d m B).eval hpay ⟨o.1, by
          have ho := o.2
          simp only [headerGuardedBranch, composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs] at ho
          rw [hOut]; exact ho⟩
      else false := by
  let N := encLen d m B
  let hdr' := encodeHeader d' m' B'
  let hLen' := hdr'.length
  have hsum : hLen' + m' * d' * d' * (2 * B' + 1) = N := by
    dsimp only [hLen', hdr']; rw [← encLen_eq, hEq']
  have hLen_le : hdr'.length ≤ N := by dsimp only [hLen'] at hsum; omega
  let xnorChecks := hdrXnorChecks N hdr' hLen_le
  have hxn_in : xnorChecks.numInputs = N := hdrXnorChecks_numInputs N hdr' hLen_le
  have hxn_out : xnorChecks.numOutputs = hLen' := hdrXnorChecks_numOutputs N hdr' hLen_le
  let w_hdr : Fin (balancedBoolTreeCircuit hLen' false).numInputs →
      Fin xnorChecks.numInputs ⊕ Fin xnorChecks.numOutputs := fun i =>
    Sum.inr ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 (balancedBoolTreeCircuit_numInputs _ _))
      hxn_out.symm⟩
  let hdrMatch := composeCircuit xnorChecks (balancedBoolTreeCircuit hLen' false) w_hdr
  have hmatch_in : hdrMatch.numInputs = N := (composeCircuit_numInputs _ _ _).trans hxn_in
  let runS := composeCircuit hdrMatch (S N d' m' B')
    (fun i => Sum.inl ⟨hLen' + i.1, by
      have hiS : i.1 < m' * d' * d' * (2 * B' + 1) := by rw [← hIn N d' m' B']; exact i.2
      exact Nat.lt_of_lt_of_eq (by omega : hLen' + i.1 < N) hmatch_in.symm⟩)
  let fanHdr := composeCircuit hdrMatch (wirePermCircuit 1 (outLen N) (fun _ => ⟨0, by decide⟩))
    (fun _ => Sum.inr ⟨0, by dsimp only [hdrMatch]; rw [composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs]; decide⟩)
  have hrf_in : runS.numInputs = fanHdr.numInputs :=
    (composeCircuit_numInputs _ _ _).trans (composeCircuit_numInputs _ _ _).symm
  let combined := shareParCircuit runS fanHdr hrf_in
  have hcomb_in : combined.numInputs = N :=
    (shareParCircuit_numInputs runS fanHdr hrf_in).trans hmatch_in
  have hmatch_iff : hdrMatch.eval (fun i => hin ⟨i.1, Nat.lt_of_lt_of_eq i.2 hxn_in⟩)
      ⟨0, by dsimp only [hdrMatch]; rw [composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs]; decide⟩ = true ↔
      (d', m', B') = (d, m, B) := by
    let o0 : Fin (balancedBoolTreeCircuit hLen' false).numOutputs :=
      ⟨0, by rw [balancedBoolTreeCircuit_numOutputs]; decide⟩
    have hce := composeCircuit_eval xnorChecks (balancedBoolTreeCircuit hLen' false) w_hdr
      (fun i => hin ⟨i.1, Nat.lt_of_lt_of_eq i.2 hxn_in⟩) o0
    have hmatch_eq : hdrMatch.eval (fun i => hin ⟨i.1, Nat.lt_of_lt_of_eq i.2 hxn_in⟩)
        ⟨0, by dsimp only [hdrMatch]; rw [composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs]; decide⟩ =
        (balancedBoolTreeCircuit hLen' false).eval (fun i => match w_hdr i with
          | Sum.inl j => hin ⟨j.1, Nat.lt_of_lt_of_eq j.2 hxn_in⟩
          | Sum.inr o' => xnorChecks.eval (fun i => hin ⟨i.1, Nat.lt_of_lt_of_eq i.2 hxn_in⟩) o') o0 := by
      refine Eq.trans ?_ hce
      exact bc_eval_eq_of_eq rfl _ _ (fun _ _ h => congrArg _ (Fin.ext h)) _ _ rfl
    rw [hmatch_eq, balancedBoolTreeCircuit_eval]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hbit : ∀ i : Fin hLen',
        xnorChecks.eval (fun j => hin ⟨j.1, Nat.lt_of_lt_of_eq j.2 hxn_in⟩)
          ⟨i.1, Nat.lt_of_lt_of_eq i.2 hxn_out.symm⟩ = true ↔
          hin ⟨i.1, by omega⟩ = hdr'[i.1]'i.2 := fun i => by
      have hx := hdrXnorChecks_eval N hdr' hLen_le (fun j => hin ⟨j.1, j.2⟩) i
        (Nat.lt_of_lt_of_eq i.2 hxn_out.symm)
      refine (congrArg (· = true)
        (bc_eval_eq_of_eq rfl _ _ (fun _ _ h => congrArg hin (Fin.ext h)) _ _ rfl)).to_iff.trans ?_
      exact hx
    constructor
    · intro hall
      have hprefix : ∀ (k : ℕ) (hk : k < hLen'),
          (encodeRatInput d m B P)[k]'(by
            rw [(encodeRatInput_length_and_bounds d m B hd hm hB P).1]; omega) = hdr'[k]'hk := fun k hk => by
        have hi0 := hall ⟨k, Nat.lt_of_lt_of_eq hk (balancedBoolTreeCircuit_numInputs _ _).symm⟩
        have hb := (hbit ⟨k, hk⟩).mp (by
          refine Eq.trans ?_ hi0
          exact bc_eval_eq_of_eq rfl _ _ (fun _ _ h => congrArg hin (Fin.ext h)) _ _ rfl)
        rw [← henc ⟨k, by omega⟩]; exact hb
      have htake : List.take hLen' (encodeRatInput d m B P) = hdr' := by
        refine List.ext_getElem ?_ fun k hk1 hk2 => ?_
        · rw [List.length_take, min_eq_left]
          rw [(encodeRatInput_length_and_bounds d m B hd hm hB P).1]; omega
        · rw [List.getElem_take]; exact hprefix k hk2
      have hcat : encodeHeader d m B ++ encodePayload d m B P =
          hdr' ++ List.drop hLen' (encodeRatInput d m B P) := by
        change encodeRatInput d m B P = hdr' ++ List.drop hLen' (encodeRatInput d m B P)
        rw [← htake, List.take_append_drop]
      obtain ⟨hd_eq, hm_eq, hB_eq, _⟩ :=
        (encodeRatInput_length_and_bounds d m B hd hm hB P).2.2.2.2 d' m' B'
          (encodePayload d m B P) (List.drop hLen' (encodeRatInput d m B P)) hcat
      simp [hd_eq, hm_eq, hB_eq]
    · intro heqt i
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heqt
      have hi' : i.1 < hLen' := Nat.lt_of_lt_of_eq i.2 (balancedBoolTreeCircuit_numInputs _ _)
      dsimp only [w_hdr]
      refine Eq.trans ?_ ((hbit ⟨i.1, hi'⟩).mpr ((henc ⟨i.1, by omega⟩).trans
        (List.getElem_append_left (bs := encodePayload d' m B P) hi')))
      exact bc_eval_eq_of_eq rfl _ _ (fun _ _ h => congrArg hin (Fin.ext h)) _ _ rfl
  have ho_lt : o.1 < outLen N := by
    have ho2 := o.2
    simp only [headerGuardedBranch, composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs] at ho2
    exact ho2
  have hcomb_out : combined.numOutputs = 2 * outLen N := by
    dsimp only [combined]
    rw [shareParCircuit_numOutputs]
    dsimp only [runS, fanHdr]
    rw [composeCircuit_numOutputs, composeCircuit_numOutputs, hOut, wirePermCircuit_numOutputs]
    omega
  let w_and : Fin (bitwiseOpCircuit (outLen N) true).numInputs →
      Fin combined.numInputs ⊕ Fin combined.numOutputs := fun i =>
    Sum.inr ⟨i.1, Nat.lt_of_lt_of_eq
      (Nat.lt_of_lt_of_eq i.2 (bitwiseOpCircuit_numInputs (outLen N) true)) hcomb_out.symm⟩
  have hbranch_eq : headerGuardedBranch N d' m' B' S (hIn N d' m' B') (outLen N) (hOut N d' m' B') hEq' =
      composeCircuit combined (bitwiseOpCircuit (outLen N) true) w_and := by
    unfold headerGuardedBranch
    refine composeCircuit_congr _ _ _ _ _ _ ?_ rfl fun i1 i2 hi => by dsimp only [w_and]; rw [hi]
    refine shareParCircuit_congr _ _ _ _ _ _ ?_ ?_
    · refine composeCircuit_congr _ _ _ _ _ _ ?_ rfl fun j1 j2 hj => by dsimp only; rw [hj]
      refine composeCircuit_congr _ _ _ _ _ _ ?_ rfl fun j1 j2 hj => by dsimp only; rw [hj]
      dsimp only [xnorChecks]; unfold hdrXnorChecks
      refine shareParArrayCircuit_congr _ _ _ _ _ _ _ _ _ fun k => ?_
      dsimp only [hdrXnorBranch]
    · refine composeCircuit_congr _ _ _ _ _ _ ?_ rfl fun _ _ _ => rfl
      refine composeCircuit_congr _ _ _ _ _ _ ?_ rfl fun j1 j2 hj => by dsimp only; rw [hj]
      dsimp only [xnorChecks]; unfold hdrXnorChecks
      refine shareParArrayCircuit_congr _ _ _ _ _ _ _ _ _ fun k => ?_
      dsimp only [hdrXnorBranch]
  have hbe : (headerGuardedBranch N d' m' B' S (hIn N d' m' B') (outLen N) (hOut N d' m' B') hEq').eval
      (fun i => hin ⟨i.1, i.2⟩) o =
      (composeCircuit combined (bitwiseOpCircuit (outLen N) true) w_and).eval
        (fun i => hin ⟨i.1, Nat.lt_of_lt_of_eq i.2 hcomb_in⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq ho_lt (bitwiseOpCircuit_numOutputs (outLen N) true).symm⟩ :=
    bc_eval_eq_of_eq hbranch_eq _ _ (fun _ _ h => congrArg hin (Fin.ext h)) _ _ rfl
  have heval_step : (headerGuardedBranch N d' m' B' S (hIn N d' m' B') (outLen N) (hOut N d' m' B') hEq').eval
      (fun i => hin ⟨i.1, i.2⟩) o =
      ((combined.eval (fun i => hin ⟨i.1, Nat.lt_of_lt_of_eq i.2 hcomb_in⟩) ⟨o.1, by
          dsimp only [combined]; rw [shareParCircuit_numOutputs]
          dsimp only [runS, fanHdr]
          rw [composeCircuit_numOutputs, composeCircuit_numOutputs, hOut,
            wirePermCircuit_numOutputs]; omega⟩) &&
        (combined.eval (fun i => hin ⟨i.1, Nat.lt_of_lt_of_eq i.2 hcomb_in⟩) ⟨outLen N + o.1, by
          dsimp only [combined]; rw [shareParCircuit_numOutputs]
          dsimp only [runS, fanHdr]
          rw [composeCircuit_numOutputs, composeCircuit_numOutputs, hOut,
            wirePermCircuit_numOutputs]; omega⟩)) := by
    have hcb := composeCircuit_eval combined (bitwiseOpCircuit (outLen N) true) w_and
      (fun i => hin ⟨i.1, Nat.lt_of_lt_of_eq i.2 hcomb_in⟩)
      ⟨o.1, Nat.lt_of_lt_of_eq ho_lt (bitwiseOpCircuit_numOutputs (outLen N) true).symm⟩
    rw [hbe.trans hcb, bitwiseOpCircuit_eval]
    dsimp only [w_and]
    exact congrArg₂ Bool.and
      (bc_eval_eq_of_eq rfl _ _ (fun _ _ h => congrArg hin (Fin.ext h)) _ _ rfl)
      (bc_eval_eq_of_eq rfl _ _ (fun _ _ h => congrArg hin (Fin.ext h)) _ _ rfl)
  rw [heval_step]
  have hfan_val : combined.eval (fun i => hin ⟨i.1, Nat.lt_of_lt_of_eq i.2 hcomb_in⟩) ⟨outLen N + o.1, by
        dsimp only [combined]; rw [shareParCircuit_numOutputs]
        dsimp only [runS, fanHdr]
        rw [composeCircuit_numOutputs, composeCircuit_numOutputs, hOut,
          wirePermCircuit_numOutputs]; omega⟩ =
      hdrMatch.eval (fun i => hin ⟨i.1, Nat.lt_of_lt_of_eq i.2 hxn_in⟩)
        ⟨0, by dsimp only [hdrMatch]; rw [composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs]; decide⟩ := by
    have ho_comb : outLen N + o.1 < combined.numOutputs := by
      dsimp only [combined]; rw [shareParCircuit_numOutputs]
      dsimp only [runS, fanHdr]
      rw [composeCircuit_numOutputs, composeCircuit_numOutputs, hOut, wirePermCircuit_numOutputs]; omega
    have hsp := shareParCircuit_eval runS fanHdr hrf_in
      (fun i => hin ⟨i.1, Nat.lt_of_lt_of_eq i.2 hcomb_in⟩) ⟨outLen N + o.1, ho_comb⟩
    have hnot : ¬ outLen N + o.1 < runS.numOutputs := by
      dsimp only [runS]; rw [composeCircuit_numOutputs, hOut]; omega
    have hfan_o : o.1 < fanHdr.numOutputs := by
      dsimp only [fanHdr]; rw [composeCircuit_numOutputs, wirePermCircuit_numOutputs]; exact ho_lt
    have h1 : combined.eval (fun i => hin ⟨i.1, Nat.lt_of_lt_of_eq i.2 hcomb_in⟩) ⟨outLen N + o.1, ho_comb⟩ =
        fanHdr.eval (fun i => hin ⟨i.1, Nat.lt_of_lt_of_eq i.2 hmatch_in⟩) ⟨o.1, hfan_o⟩ := by
      refine (bc_eval_eq_of_eq (rfl : combined = _) _ _ (fun _ _ h => congrArg hin (Fin.ext h)) _ _ rfl).trans ?_
      refine hsp.trans ?_
      rw [dif_neg hnot]
      exact bc_eval_eq_of_eq rfl _ _ (fun _ _ h => congrArg hin (Fin.ext h)) _ _
        (by dsimp only [runS]; rw [composeCircuit_numOutputs, hOut]; omega)
    have h2 := composeCircuit_eval hdrMatch (wirePermCircuit 1 (outLen N) (fun _ => ⟨0, by decide⟩))
      (fun _ => Sum.inr ⟨0, by dsimp only [hdrMatch]; rw [composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs]; decide⟩)
      (fun i => hin ⟨i.1, Nat.lt_of_lt_of_eq i.2 hmatch_in⟩)
      ⟨o.1, by rw [wirePermCircuit_numOutputs]; exact ho_lt⟩
    refine h1.trans ((bc_eval_eq_of_eq (rfl : fanHdr = _) _ _ (fun _ _ h => congrArg hin (Fin.ext h)) _ _ rfl).trans
      (h2.trans ?_))
    rw [wirePermCircuit_eval]
  rw [hfan_val]
  by_cases heqt : (d', m', B') = (d, m, B)
  · rw [if_pos heqt]
    have hmtrue : hdrMatch.eval (fun i => hin ⟨i.1, Nat.lt_of_lt_of_eq i.2 hxn_in⟩)
        ⟨0, by dsimp only [hdrMatch]; rw [composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs]; decide⟩ = true :=
      hmatch_iff.mpr heqt
    rw [hmtrue, Bool.and_true]
    have ho_comb : o.1 < combined.numOutputs := by
      dsimp only [combined]; rw [shareParCircuit_numOutputs]
      dsimp only [runS, fanHdr]
      rw [composeCircuit_numOutputs, composeCircuit_numOutputs, hOut, wirePermCircuit_numOutputs]; omega
    have hsp := shareParCircuit_eval runS fanHdr hrf_in
      (fun i => hin ⟨i.1, Nat.lt_of_lt_of_eq i.2 hcomb_in⟩) ⟨o.1, ho_comb⟩
    have hlt_run : o.1 < runS.numOutputs := by
      dsimp only [runS]; rw [composeCircuit_numOutputs, hOut]; exact ho_lt
    have h1 : combined.eval (fun i => hin ⟨i.1, Nat.lt_of_lt_of_eq i.2 hcomb_in⟩) ⟨o.1, ho_comb⟩ =
        runS.eval (fun i => hin ⟨i.1, Nat.lt_of_lt_of_eq i.2 hmatch_in⟩) ⟨o.1, hlt_run⟩ := by
      refine (bc_eval_eq_of_eq (rfl : combined = _) _ _ (fun _ _ h => congrArg hin (Fin.ext h)) _ _ rfl).trans ?_
      refine hsp.trans ?_
      rw [dif_pos hlt_run]
      exact bc_eval_eq_of_eq rfl _ _ (fun _ _ h => congrArg hin (Fin.ext h)) _ _ rfl
    have h2 := composeCircuit_eval hdrMatch (S N d' m' B')
      (fun i => Sum.inl ⟨hLen' + i.1, by
        have hiS : i.1 < m' * d' * d' * (2 * B' + 1) := by rw [← hIn N d' m' B']; exact i.2
        exact Nat.lt_of_lt_of_eq (by omega : hLen' + i.1 < N) hmatch_in.symm⟩)
      (fun i => hin ⟨i.1, Nat.lt_of_lt_of_eq i.2 hmatch_in⟩)
      ⟨o.1, by rw [hOut]; exact ho_lt⟩
    refine (h1.trans ((bc_eval_eq_of_eq (rfl : runS = _) _ _ (fun _ _ h => congrArg hin (Fin.ext h)) _ _ rfl).trans h2)).trans ?_
    have hd_eq : d' = d := (Prod.mk.inj heqt).1
    have hm_eq : m' = m := (Prod.mk.inj (Prod.mk.inj heqt).2).1
    have hB_eq : B' = B := (Prod.mk.inj (Prod.mk.inj heqt).2).2
    refine bc_eval_eq_of_eq (by rw [hd_eq, hm_eq, hB_eq]) _ _ (fun i1 i2 hi12 => ?_) _ _ rfl
    dsimp only
    have hi_pay : i2.1 < m * d * d * (2 * B + 1) := by rw [← hIn N d m B]; exact i2.2
    have hhdr_len : (encodeHeader d m B).length = hLen' := by
      dsimp only [hLen', hdr']; rw [hd_eq, hm_eq, hB_eq]
    have hsum2 : hLen' + m * d * d * (2 * B + 1) = N := by
      rw [← hd_eq, ← hm_eq, ← hB_eq]; exact hsum
    have hltN : hLen' + i2.1 < N := by omega
    have hi1_eq : (⟨hLen' + i1.1, by
        have hiS1 : i1.1 < m' * d' * d' * (2 * B' + 1) := by rw [← hIn N d' m' B']; exact i1.2
        omega⟩ : Fin (encLen d m B)) = ⟨hLen' + i2.1, hltN⟩ :=
      Fin.ext (by dsimp only; rw [hi12])
    refine (congrArg hin hi1_eq).trans ((henc ⟨hLen' + i2.1, hltN⟩).trans (Eq.trans ?_ (hpay_eq i2).symm))
    change (encodeHeader d m B ++ encodePayload d m B P)[hLen' + i2.1]'(by
      have hl := (encodeRatInput_length_and_bounds d m B hd hm hB P).1
      dsimp only [encodeRatInput] at hl; omega) = _
    rw [List.getElem_append_right (by rw [hhdr_len]; omega)]
    simp only [hhdr_len, Nat.add_sub_cancel_left]
  · rw [if_neg heqt]
    have hmfalse : hdrMatch.eval (fun i => hin ⟨i.1, Nat.lt_of_lt_of_eq i.2 hxn_in⟩)
        ⟨0, by dsimp only [hdrMatch]; rw [composeCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs]; decide⟩ = false :=
      Bool.eq_false_iff.mpr (fun h => heqt (hmatch_iff.mp h))
    rw [hmfalse, Bool.and_false]

private lemma mem_matchingTriples_of_valid (d m B : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B) :
    ∃ k : Fin (matchingTriples (encLen d m B)).length,
      (matchingTriples (encLen d m B))[k.1].1 = (d, m, B) := by
  let P0 : Fin m → Matrix (Fin d) (Fin d) ℚ := fun _ _ _ => 0
  have hb := encodeRatInput_length_and_bounds d m B hd hm hB P0
  let N := encLen d m B
  have hdN : d ≤ N := hb.2.1
  have hmN : m ≤ N := hb.2.2.1
  have hBN : B ≤ N := hb.2.2.2.1
  have hmem : (⟨(d, m, B), rfl⟩ : { t : ℕ × ℕ × ℕ // encLen t.1 t.2.1 t.2.2 = N }) ∈ matchingTriples N := by
    dsimp only [matchingTriples]
    rw [List.mem_flatMap]
    refine ⟨d - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_flatMap]
    refine ⟨m - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_filterMap]
    refine ⟨B - 1, List.mem_range.mpr (by omega), ?_⟩
    have hd1 : d - 1 + 1 = d := by omega
    have hm1 : m - 1 + 1 = m := by omega
    have hB1 : B - 1 + 1 = B := by omega
    simp [hd1, hm1, hB1, N, encLen_eq]
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  exact ⟨⟨k, hk⟩, congrArg Subtype.val hget⟩

theorem wrapByHeader_isLogspaceUniformNC2_aux (outLen : ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → BoolCircuit)
    (hIn : ∀ N d m B, (S N d m B).numInputs = m * d * d * (2 * B + 1))
    (hOut : ∀ N d m B, (S N d m B).numOutputs = outLen N)
    (hgen : HasParamDirectCircuitGen 3 (fun N p => S N (p 0) (p 1) (p 2)))
    (hpolyOut : IsLogspaceComputableFn 0 (fun N _ => outLen N) ∧
      ∃ pOut : Polynomial ℕ, ∀ N, outLen N ≤ pOut.eval N)
    (hsize : ∃ pS : Polynomial ℕ, ∀ N d m B,
      1 ≤ d → 1 ≤ m → 1 ≤ B → encLen d m B = N → (S N d m B).size ≤ pS.eval N)
    (hdepth : ∃ dS : ℕ, ∀ N d m B,
      1 ≤ d → 1 ≤ m → 1 ≤ B → encLen d m B = N →
      (S N d m B).circuitDepth ≤ dS * (Nat.log 2 (N + 2)) ^ 2) :
    IsLogspaceUniformNC2 (wrapByHeader outLen S hIn hOut) ∧
    ∀ (d m B : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B)
      (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
      (hin : Fin (encLen d m B) → Bool)
      (_ : ∀ i : Fin (encLen d m B), hin i = (encodeRatInput d m B P)[i.1]'(by
        rw [(encodeRatInput_length_and_bounds d m B hd hm hB P).1]; exact i.2))
      (hpay : Fin (S (encLen d m B) d m B).numInputs → Bool)
      (_ : ∀ i, hpay i = (encodePayload d m B P)[i.1]'(by
        have hlen := (encodeRatInput_length_and_bounds d m B hd hm hB P).1
        dsimp only [encodeRatInput, encLen] at hlen
        rw [List.length_append, add_left_cancel_iff] at hlen
        have hi : i.1 < m * d * d * (2 * B + 1) := by rw [← hIn]; exact i.2
        omega)),
      (wrapByHeader outLen S hIn hOut (encLen d m B)).eval hin =
        fun o => (S (encLen d m B) d m B).eval hpay
          ⟨o.1, by
            have ho : o.1 < outLen (encLen d m B) := by
              rw [← wrapByHeader_numOutputs outLen S hIn hOut (encLen d m B)]; exact o.2
            rw [hOut]; exact ho⟩ := by
  refine ⟨?_, ?_⟩
  · have hdir := wrapByHeader_hasDirectCircuitGen outLen S hIn hOut hgen hpolyOut.1
    obtain ⟨hsz, hdp⟩ := wrapByHeader_size_and_depth_bounds outLen S hIn hOut hpolyOut.2 hsize hdepth
    exact directCircuitGen_to_isLogspaceUniformNC2 _ hdir hsz hdp
  · intro d m B hd hm hB P hin henc hpay hpay_eq
    funext o
    let N := encLen d m B
    obtain ⟨k0, hk0⟩ := mem_matchingTriples_of_valid d m B hd hm hB
    have hKpos : (matchingTriples N).length ≠ 0 := by
      have hklt : k0.1 < (matchingTriples N).length := k0.2
      omega
    obtain ⟨fd, fm, fB, hfd, hfm, hfB, htriple⟩ := matchingTriples_triple_isLogspaceComputableFn
    have hcast := wrapByHeader_eq_castWrapCore outLen S hIn hOut fd fm fB htriple N
    have ho_lt : o.1 < outLen N := by
      simpa only [wrapByHeader_numOutputs] using o.2
    have hwrap_cast : (wrapByHeader outLen S hIn hOut (encLen d m B)).eval hin o =
        (castWrapCore N (outLen N) (wrapCoreTotal outLen S hIn hOut fd fm fB N)
          (wrapCoreTotal_numInputs outLen S hIn hOut fd fm fB N)
          (wrapCoreTotal_numOutputs outLen S hIn hOut fd fm fB N)).eval
          hin ⟨o.1, ho_lt⟩ :=
      bc_eval_eq_of_eq hcast hin hin (fun _ _ h => congrArg hin (Fin.ext h))
        o ⟨o.1, ho_lt⟩ rfl
    have hce := castWrapCore_eval N (outLen N) (wrapCoreTotal outLen S hIn hOut fd fm fB N)
      (wrapCoreTotal_numInputs outLen S hIn hOut fd fm fB N)
      (wrapCoreTotal_numOutputs outLen S hIn hOut fd fm fB N)
      hin ⟨o.1, ho_lt⟩
    let K := (matchingTriples N).length
    have hKgt : 0 < K := Nat.pos_of_ne_zero hKpos
    let parB := shareParArrayCircuit N (outLen N) K
      (fun j => hdrBranchTotal outLen S hIn hOut N
        (fd N (fun _ => j.1)) (fm N (fun _ => j.1)) (fB N (fun _ => j.1)))
      (fun j => hdrBranchTotal_numInputs outLen S hIn hOut N _ _ _)
      (fun j => hdrBranchTotal_numOutputs outLen S hIn hOut N _ _ _)
    have hparB_in : parB.numInputs = N := shareParArrayCircuit_numInputs _ _ _ _ _ _
    let x_par : Fin parB.numInputs → Bool := fun j => hin ⟨j.1, Nat.lt_of_lt_of_eq j.2 hparB_in⟩
    let orL := parReplicateCircuit (outLen N) (balancedBoolTreeCircuit K true)
    have horL_out : orL.numOutputs = outLen N := by
      dsimp only [orL]
      rw [parReplicateCircuit_numOutputs, balancedBoolTreeCircuit_numOutputs, mul_one]
    let wireW : Fin orL.numInputs → Fin parB.numInputs ⊕ Fin parB.numOutputs := fun i =>
      let o' := i.1 / K
      let k := i.1 % K
      have hlt : i.1 < outLen N * K := by
        simpa only [orL, parReplicateCircuit_numInputs, balancedBoolTreeCircuit_numInputs] using i.2
      have ho' : o' < outLen N := Nat.div_lt_of_lt_mul (by rw [mul_comm] at hlt; exact hlt)
      have hk : k < K := Nat.mod_lt i.1 hKgt
      Sum.inr ⟨k * outLen N + o', by
        rw [shareParArrayCircuit_numOutputs]
        have hle1 : (k + 1) * outLen N ≤ K * outLen N := Nat.mul_le_mul_right (outLen N) hk
        nlinarith⟩
    have hwc_eq : wrapCoreTotal outLen S hIn hOut fd fm fB N = composeCircuit parB orL wireW := by
      dsimp only [wrapCoreTotal]
      rw [if_neg hKpos]
    have hwc : (wrapCoreTotal outLen S hIn hOut fd fm fB N).eval
        (fun i => hin ⟨i.1, Nat.lt_of_lt_of_eq i.2 (wrapCoreTotal_numInputs outLen S hIn hOut fd fm fB N)⟩)
        ⟨o.1, Nat.lt_of_lt_of_eq ho_lt (wrapCoreTotal_numOutputs outLen S hIn hOut fd fm fB N).symm⟩ =
        (composeCircuit parB orL wireW).eval x_par ⟨o.1, Nat.lt_of_lt_of_eq ho_lt horL_out.symm⟩ :=
      bc_eval_eq_of_eq hwc_eq _ _ (fun _ _ h => congrArg hin (Fin.ext h)) _ _ rfl
    have hce_comp := composeCircuit_eval parB orL wireW x_par ⟨o.1, Nat.lt_of_lt_of_eq ho_lt horL_out.symm⟩
    have hpar_out : (parReplicateCircuit (outLen N) (balancedBoolTreeCircuit K true)).numOutputs = outLen N :=
      horL_out
    have horL_in : orL.numInputs = outLen N * (balancedBoolTreeCircuit K true).numInputs :=
      parReplicateCircuit_numInputs _ _
    have ho_lt_mul : o.1 < (balancedBoolTreeCircuit K true).numOutputs * outLen N :=
      Nat.lt_of_lt_of_eq ho_lt (by rw [balancedBoolTreeCircuit_numOutputs, one_mul])
    have hdiv_o : o.1 / (balancedBoolTreeCircuit K true).numOutputs < outLen N :=
      Nat.div_lt_of_lt_mul ho_lt_mul
    have hpe := parReplicateCircuit_eval (outLen N) (balancedBoolTreeCircuit K true)
      (fun i => match wireW i with | Sum.inl j => x_par j | Sum.inr o' => parB.eval x_par o')
      ⟨o.1, Nat.lt_of_lt_of_eq ho_lt hpar_out.symm⟩
    have h_o_eq : orL.eval (fun i => match wireW i with | Sum.inl j => x_par j | Sum.inr o' => parB.eval x_par o')
        ⟨o.1, Nat.lt_of_lt_of_eq ho_lt horL_out.symm⟩ =
        (balancedBoolTreeCircuit K true).eval (fun i => match wireW ⟨(o.1 / (balancedBoolTreeCircuit K true).numOutputs) *
            (balancedBoolTreeCircuit K true).numInputs + i.1,
            Nat.lt_of_lt_of_eq (by nlinarith [i.2, hdiv_o] :
              (o.1 / (balancedBoolTreeCircuit K true).numOutputs) * (balancedBoolTreeCircuit K true).numInputs + i.1 <
                outLen N * (balancedBoolTreeCircuit K true).numInputs) horL_in.symm⟩ with
          | Sum.inl j => x_par j
          | Sum.inr o' => parB.eval x_par o')
          ⟨0, Nat.lt_of_lt_of_eq (by decide) (balancedBoolTreeCircuit_numOutputs K true).symm⟩ := by
      refine (bc_eval_eq_of_eq (rfl : orL = _) _ _ (fun _ _ h => congrArg _ (Fin.ext h)) _ _ rfl).trans ?_
      refine hpe.trans (bc_eval_eq_of_eq rfl _ _ (fun i1 i2 h => ?_) _ _ ?_)
      · cases Fin.ext h; rfl
      · change o.1 % (balancedBoolTreeCircuit K true).numOutputs = 0
        rw [balancedBoolTreeCircuit_numOutputs, Nat.mod_one]
    refine ((hwrap_cast.trans hce).trans hwc).trans (hce_comp.trans (h_o_eq.trans ?_))
    have hbranch_eval : ∀ (k : Fin (balancedBoolTreeCircuit K true).numInputs),
        parB.eval x_par
          ⟨((o.1 / (balancedBoolTreeCircuit K true).numOutputs *
              (balancedBoolTreeCircuit K true).numInputs + k.1) % K) * outLen N +
            (o.1 / (balancedBoolTreeCircuit K true).numOutputs *
              (balancedBoolTreeCircuit K true).numInputs + k.1) / K, by
            rw [shareParArrayCircuit_numOutputs]
            have hk_lt : k.1 < K := by
              simpa only [balancedBoolTreeCircuit_numInputs] using k.2
            have hk_mod : (o.1 / (balancedBoolTreeCircuit K true).numOutputs *
                (balancedBoolTreeCircuit K true).numInputs + k.1) % K = k.1 := by
              simp only [balancedBoolTreeCircuit_numOutputs, balancedBoolTreeCircuit_numInputs, Nat.div_one]
              rw [Nat.mul_comm o.1, Nat.mul_add_mod, Nat.mod_eq_of_lt hk_lt]
            have ho_div : (o.1 / (balancedBoolTreeCircuit K true).numOutputs *
                (balancedBoolTreeCircuit K true).numInputs + k.1) / K = o.1 := by
              simp only [balancedBoolTreeCircuit_numOutputs, balancedBoolTreeCircuit_numInputs, Nat.div_one]
              rw [Nat.add_comm, Nat.mul_comm o.1, Nat.add_mul_div_left _ _ hKgt, Nat.div_eq_of_lt hk_lt, zero_add]
            rw [hk_mod, ho_div]
            have hle1 : (k.1 + 1) * outLen N ≤ K * outLen N :=
              Nat.mul_le_mul_right _ hk_lt
            nlinarith⟩ =
          if ((matchingTriples N)[k.1]'(by simpa only [balancedBoolTreeCircuit_numInputs] using k.2)).1 = (d, m, B) then
            (S N d m B).eval hpay ⟨o.1, by rw [hOut]; exact ho_lt⟩
          else false := fun k => by
      have hk_lt : k.1 < K := by
        simpa only [balancedBoolTreeCircuit_numInputs] using k.2
      have hk_mod : (o.1 / (balancedBoolTreeCircuit K true).numOutputs *
          (balancedBoolTreeCircuit K true).numInputs + k.1) % K = k.1 := by
        simp only [balancedBoolTreeCircuit_numOutputs, balancedBoolTreeCircuit_numInputs, Nat.div_one]
        rw [Nat.mul_comm o.1, Nat.mul_add_mod, Nat.mod_eq_of_lt hk_lt]
      have ho_div : (o.1 / (balancedBoolTreeCircuit K true).numOutputs *
          (balancedBoolTreeCircuit K true).numInputs + k.1) / K = o.1 := by
        simp only [balancedBoolTreeCircuit_numOutputs, balancedBoolTreeCircuit_numInputs, Nat.div_one]
        rw [Nat.add_comm, Nat.mul_comm o.1, Nat.add_mul_div_left _ _ hKgt, Nat.div_eq_of_lt hk_lt, zero_add]
      have hpos_out : 0 < outLen N := lt_of_le_of_lt (Nat.zero_le _) ho_lt
      have hidx_lt : k.1 * outLen N + o.1 < K * outLen N := by
        have hle1 : (k.1 + 1) * outLen N ≤ K * outLen N := Nat.mul_le_mul_right _ hk_lt
        nlinarith
      have hpar_idx : parB.eval x_par
          ⟨((o.1 / (balancedBoolTreeCircuit K true).numOutputs *
              (balancedBoolTreeCircuit K true).numInputs + k.1) % K) * outLen N +
            (o.1 / (balancedBoolTreeCircuit K true).numOutputs *
              (balancedBoolTreeCircuit K true).numInputs + k.1) / K, by
            rw [shareParArrayCircuit_numOutputs, hk_mod, ho_div]; exact hidx_lt⟩ =
          parB.eval x_par ⟨k.1 * outLen N + o.1, by rw [shareParArrayCircuit_numOutputs]; exact hidx_lt⟩ :=
        bc_eval_eq_of_eq rfl _ _ (fun _ _ h => congrArg _ (Fin.ext h)) _ _ (by dsimp only; rw [hk_mod, ho_div])
      have hpar_eq : parB.eval x_par ⟨k.1 * outLen N + o.1, by rw [shareParArrayCircuit_numOutputs]; exact hidx_lt⟩ =
          (hdrBranchTotal outLen S hIn hOut N
            (fd N (fun _ => k.1)) (fm N (fun _ => k.1)) (fB N (fun _ => k.1))).eval
            (fun i => hin ⟨i.1, i.2⟩) ⟨o.1, by rw [hdrBranchTotal_numOutputs]; exact ho_lt⟩ := by
        have he := shareParArrayCircuit_eval N (outLen N) K
          (fun j => hdrBranchTotal outLen S hIn hOut N
            (fd N (fun _ => j.1)) (fm N (fun _ => j.1)) (fB N (fun _ => j.1)))
          (fun j => hdrBranchTotal_numInputs outLen S hIn hOut N _ _ _)
          (fun j => hdrBranchTotal_numOutputs outLen S hIn hOut N _ _ _)
          x_par ⟨k.1 * outLen N + o.1, by rw [shareParArrayCircuit_numOutputs]; exact hidx_lt⟩
        have hdiv : (k.1 * outLen N + o.1) / outLen N = k.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos_out, Nat.div_eq_of_lt ho_lt, zero_add]
        have hmod : (k.1 * outLen N + o.1) % outLen N = o.1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ho_lt]
        refine (bc_eval_eq_of_eq rfl x_par x_par (fun _ _ h => congrArg _ (Fin.ext h)) _ _ rfl).trans (he.trans ?_)
        dsimp only
        exact bc_eval_eq_of_eq (by rw [hdiv]) _ _ (fun _ _ h => congrArg hin (Fin.ext h)) _ _ (by dsimp only; rw [hmod])
      have ht := htriple N k.1 hk_lt
      have hEqk : encLen (fd N (fun _ => k.1)) (fm N (fun _ => k.1)) (fB N (fun _ => k.1)) = N := by
        rw [ht.1, ht.2.1, ht.2.2]; exact (matchingTriples N)[k.1].2
      have hhdr_eq := hdrBranchTotal_eq_headerGuardedBranch outLen S hIn hOut N
        (fd N (fun _ => k.1)) (fm N (fun _ => k.1)) (fB N (fun _ => k.1)) hEqk
      have hev1 := bc_eval_eq_of_eq hhdr_eq (fun i => hin ⟨i.1, i.2⟩) (fun i => hin ⟨i.1, i.2⟩)
        (fun _ _ h => congrArg _ (Fin.ext h))
        ⟨o.1, by rw [hdrBranchTotal_numOutputs]; exact ho_lt⟩
        ⟨o.1, by rw [headerGuardedBranch, composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]; exact ho_lt⟩
        rfl
      have hbr := headerGuardedBranch_eval_match d m B hd hm hB P S hIn outLen hOut
        hin henc hpay hpay_eq
        (fd N (fun _ => k.1)) (fm N (fun _ => k.1)) (fB N (fun _ => k.1)) hEqk
        ⟨o.1, by rw [headerGuardedBranch, composeCircuit_numOutputs, bitwiseOpCircuit_numOutputs]; exact ho_lt⟩
      have ht3 : (fd N (fun _ => k.1), fm N (fun _ => k.1), fB N (fun _ => k.1)) = (matchingTriples N)[k.1].1 := by
        ext <;> [exact ht.1; exact ht.2.1; exact ht.2.2]
      refine ((hpar_idx.trans hpar_eq).trans (hev1.trans hbr)).trans ?_
      rw [ht3]
    apply Bool.eq_iff_iff.mpr
    rw [balancedBoolTreeCircuit_eval, if_pos rfl]
    dsimp only [wireW]
    constructor
    · rintro ⟨k, hk⟩
      rw [hbranch_eval k] at hk
      split_ifs at hk
      exact hk
    · intro hS
      let k0Fin : Fin (balancedBoolTreeCircuit K true).numInputs :=
        ⟨k0.1, by simpa only [balancedBoolTreeCircuit_numInputs] using k0.2⟩
      refine ⟨k0Fin, ?_⟩
      rw [hbranch_eval k0Fin, if_pos hk0]
      exact hS


section
set_option linter.unusedVariables false
/-- Correctness and logspace-uniform `NC²` preservation for `wrapByHeader`:
any schema family `(N, d, m, B) ↦ S N d m B` with `HasParamDirectCircuitGen 3`, polynomial
size in `N`, and `O(log² N)` depth lifts via `wrapByHeader` to an `IsLogspaceUniformNC2`
circuit family agreeing with `S N d m B` on every valid `encodeRatInput d m B P`.
*Proof hint*: Use `encodeRatInput_length_and_bounds` (unique matching triple in `matchingTriples N`
so all other branches output `false`), and the circuit composition lemmas. Here
`matchingTriples N` has `≤ N^3` triples and `encLen` is in `IsLogspaceComputableFn`. -/
lemma wrapByHeader_isLogspaceUniformNC2 (outLen : ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → BoolCircuit)
    (hIn : ∀ N d m B, (S N d m B).numInputs = m * d * d * (2 * B + 1))
    (hOut : ∀ N d m B, (S N d m B).numOutputs = outLen N)
    (hgen : HasParamDirectCircuitGen 3 (fun N p => S N (p 0) (p 1) (p 2)))
    (hpolyOut : IsLogspaceComputableFn 0 (fun N _ => outLen N) ∧
      ∃ pOut : Polynomial ℕ, ∀ N, outLen N ≤ pOut.eval N)
    (hsize : ∃ pS : Polynomial ℕ, ∀ N d m B,
      1 ≤ d → 1 ≤ m → 1 ≤ B → encLen d m B = N → (S N d m B).size ≤ pS.eval N)
    (hdepth : ∃ dS : ℕ, ∀ N d m B,
      1 ≤ d → 1 ≤ m → 1 ≤ B → encLen d m B = N →
      (S N d m B).circuitDepth ≤ dS * (Nat.log 2 (N + 2)) ^ 2) :
    IsLogspaceUniformNC2 (wrapByHeader outLen S hIn hOut) ∧
    ∀ (d m B : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B)
      (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
      (hin : Fin (encLen d m B) → Bool)
      (henc : ∀ i : Fin (encLen d m B), hin i = (encodeRatInput d m B P)[i.1]'(by
        rw [(encodeRatInput_length_and_bounds d m B hd hm hB P).1]; exact i.2))
      (hpay : Fin (S (encLen d m B) d m B).numInputs → Bool)
      (hpay_eq : ∀ i, hpay i = (encodePayload d m B P)[i.1]'(by
        have hlen := (encodeRatInput_length_and_bounds d m B hd hm hB P).1
        dsimp only [encodeRatInput, encLen] at hlen
        rw [List.length_append, add_left_cancel_iff] at hlen
        have hi : i.1 < m * d * d * (2 * B + 1) := by rw [← hIn]; exact i.2
        omega)),
      (wrapByHeader outLen S hIn hOut (encLen d m B)).eval hin =
        fun o => (S (encLen d m B) d m B).eval hpay
          ⟨o.1, by
            have ho : o.1 < outLen (encLen d m B) := by
              rw [← wrapByHeader_numOutputs outLen S hIn hOut (encLen d m B)]; exact o.2
            rw [hOut]; exact ho⟩ := by
  exact wrapByHeader_isLogspaceUniformNC2_aux outLen S hIn hOut hgen hpolyOut hsize hdepth
end

end BinaryRatEncodingAndHeaderWrapper

end RealCorankOneMonoids
