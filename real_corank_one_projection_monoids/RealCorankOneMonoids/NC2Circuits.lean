module

public import RealCorankOneMonoids.NC2OptRankAndWord
public import RealCorankOneMonoids.NC2TestIrreducible
public import RealCorankOneMonoids.NC2TestFinite

@[expose] public section


set_option autoImplicit false

open scoped Matrix

namespace RealCorankOneMonoids

section Section5NC2CircuitsAndTheorem1

/-- Logspace-uniform `NC²` circuit family computing `(optRank, optWord)` on binary-encoded
rational corank-one projections. -/
def nc2OptRankAndWordCircuit : ℕ → BoolCircuit :=
  wrapByHeader optOutputBits schemaOptRankAndWordCircuit
    schemaOptRankAndWordCircuit_numInputs schemaOptRankAndWordCircuit_numOutputs

/-- Logspace-uniform `NC²` circuit family deciding `testIrreducible` without a finiteness promise. -/
def nc2TestIrreducibleCircuit : ℕ → BoolCircuit :=
  wrapByHeader (fun _ => 1) schemaTestIrreducibleCircuit
    schemaTestIrreducibleCircuit_numInputs schemaTestIrreducibleCircuit_numOutputs

/-- Logspace-uniform `NC²` circuit family deciding `testFiniteIfIrreducible` on irreducible inputs
without a finiteness promise. -/
def nc2TestFiniteIfIrreducibleCircuit : ℕ → BoolCircuit :=
  wrapByHeader (fun _ => 1) schemaTestFiniteIfIrreducibleCircuit
    schemaTestFiniteIfIrreducibleCircuit_numInputs schemaTestFiniteIfIrreducibleCircuit_numOutputs

@[simp] lemma nc2OptRankAndWordCircuit_numInputs (N : ℕ) :
    (nc2OptRankAndWordCircuit N).numInputs = N := by
  simp [nc2OptRankAndWordCircuit]

@[simp] lemma nc2OptRankAndWordCircuit_numOutputs (N : ℕ) :
    (nc2OptRankAndWordCircuit N).numOutputs = optOutputBits N := by
  simp [nc2OptRankAndWordCircuit]

@[simp] lemma nc2TestIrreducibleCircuit_numInputs (N : ℕ) :
    (nc2TestIrreducibleCircuit N).numInputs = N := by
  simp [nc2TestIrreducibleCircuit]

@[simp] lemma nc2TestIrreducibleCircuit_numOutputs (N : ℕ) :
    (nc2TestIrreducibleCircuit N).numOutputs = 1 := by
  simp [nc2TestIrreducibleCircuit]

@[simp] lemma nc2TestFiniteIfIrreducibleCircuit_numInputs (N : ℕ) :
    (nc2TestFiniteIfIrreducibleCircuit N).numInputs = N := by
  simp [nc2TestFiniteIfIrreducibleCircuit]

@[simp] lemma nc2TestFiniteIfIrreducibleCircuit_numOutputs (N : ℕ) :
    (nc2TestFiniteIfIrreducibleCircuit N).numOutputs = 1 := by
  simp [nc2TestFiniteIfIrreducibleCircuit]

/-! ### Correctness & Uniformity Lemmas for Section 5 Circuits and Theorem 1 -/


/-- Lift `schemaOptRankAndWordCircuit` to the uniform `N`-indexed family `nc2OptRankAndWordCircuit`.
*Proof hint*: Apply `wrapByHeader_isLogspaceUniformNC2` to `schemaOptRankAndWordCircuit_correct_and_uniform`. -/
lemma nc2OptRankAndWordCircuit_uniform_and_correct :
    IsLogspaceUniformNC2 nc2OptRankAndWordCircuit ∧
    ∀ d m B (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B)
      (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
      (hvalid : IsValidRatInput d m P) (hbnd : ∀ i r c, IsBoundedRat B (P i r c))
      (hfin : Set.Finite (GenMonoid (ratGenSet P) : Set (Module.End ℝ (Fin d → ℝ))))
      (hin : Fin (encLen d m B) → Bool),
      (∀ i : Fin (encLen d m B), hin i = (encodeRatInput d m B P)[i.1]'(by
        rw [(encodeRatInput_length_and_bounds d m B hd hm hB P).1]; exact i.2)) →
      letI : NeZero d := ⟨by omega⟩
      decodeOptOutput (encLen d m B) ((nc2OptRankAndWordCircuit (encLen d m B)).eval hin) =
        (optRank P, (optWord P).map Fin.val) := by
  have hpolyOut : IsLogspaceComputableFn 0 (fun N _ => optOutputBits N) ∧
      ∃ pOut : Polynomial ℕ, ∀ N, optOutputBits N ≤ pOut.eval N := by
    let cl := isLogspaceComputableFn_closure
    refine ⟨?_, ?_⟩
    · have hN : IsLogspaceComputableFn 0 (fun N _ => N) := cl.2.2.1 0
      have h2N : IsLogspaceComputableFn 0 (fun N _ => 2 + N) :=
        cl.2.2.2.1 0 _ _ (cl.1 0 2) hN
      have hlog : IsLogspaceComputableFn 0 (fun N _ => Nat.log 2 (N + 2) + 1) :=
        cl.2.2.2.1 0 _ _
          (cl.2.2.2.2.2.2.2.2.1 0 _ (cl.2.2.2.1 0 _ _ hN (cl.1 0 2)))
          (cl.1 0 1)
      exact cl.2.2.2.2.2.1 0 _ _ h2N hlog
    · refine ⟨(Polynomial.X + Polynomial.C 2) * (Polynomial.X + Polynomial.C 3), fun N => ?_⟩
      simp only [optOutputBits, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      have hlog : Nat.log 2 (N + 2) ≤ N + 2 := le_trans (Nat.log_le_self 2 (N + 2)) le_rfl
      have h1 : 2 + N = N + 2 := by omega
      have h2 : Nat.log 2 (N + 2) + 1 ≤ N + 3 := by omega
      rw [h1]
      exact Nat.mul_le_mul_left (N + 2) h2
  have hwrap := wrapByHeader_isLogspaceUniformNC2 optOutputBits schemaOptRankAndWordCircuit
    schemaOptRankAndWordCircuit_numInputs schemaOptRankAndWordCircuit_numOutputs
    schemaOptRankAndWordCircuit_correct_and_uniform.2.1
    hpolyOut
    schemaOptRankAndWordCircuit_correct_and_uniform.2.2.1
    schemaOptRankAndWordCircuit_correct_and_uniform.2.2.2
  refine ⟨hwrap.1, ?_⟩
  intro d m B hd hm hB P hvalid hbnd hfin hin henc
  letI : NeZero d := ⟨by omega⟩
  let hpay : Fin (schemaOptRankAndWordCircuit (encLen d m B) d m B).numInputs → Bool :=
    fun i => (encodePayload d m B P)[i.1]'(by
      have hlen := (encodeRatInput_length_and_bounds d m B hd hm hB P).1
      dsimp only [encodeRatInput, encLen] at hlen
      rw [List.length_append, add_left_cancel_iff] at hlen
      have hi : i.1 < m * d * d * (2 * B + 1) := by
        rw [← schemaOptRankAndWordCircuit_numInputs]; exact i.2
      omega)
  have hev := hwrap.2 d m B hd hm hB P hin henc hpay (fun _ => rfl)
  change decodeOptOutput (encLen d m B)
      ((wrapByHeader optOutputBits schemaOptRankAndWordCircuit
        schemaOptRankAndWordCircuit_numInputs schemaOptRankAndWordCircuit_numOutputs
        (encLen d m B)).eval hin) =
    (optRank P, (optWord P).map Fin.val)
  rw [hev]
  exact schemaOptRankAndWordCircuit_correct_and_uniform.1 d m B hd hm hB P hvalid hbnd hfin
    (fun k => hpay ⟨k.1, Nat.lt_of_lt_of_eq k.2 (schemaOptRankAndWordCircuit_numInputs _ d m B).symm⟩)
    (fun _ => rfl)

/-- Lift `schemaTestIrreducibleCircuit` to the uniform `N`-indexed family `nc2TestIrreducibleCircuit`.
*Proof hint*: Apply `wrapByHeader_isLogspaceUniformNC2` to `schemaTestIrreducibleCircuit_correct_and_uniform`. -/
lemma nc2TestIrreducibleCircuit_uniform_and_correct :
    IsLogspaceUniformNC2 nc2TestIrreducibleCircuit ∧
    ∀ d m B (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B)
      (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
      (hvalid : IsValidRatInput d m P) (hbnd : ∀ i r c, IsBoundedRat B (P i r c))
      (hin : Fin (encLen d m B) → Bool),
      (∀ i : Fin (encLen d m B), hin i = (encodeRatInput d m B P)[i.1]'(by
        rw [(encodeRatInput_length_and_bounds d m B hd hm hB P).1]; exact i.2)) →
      letI : NeZero d := ⟨by omega⟩
      (nc2TestIrreducibleCircuit (encLen d m B)).eval hin ⟨0, by simp⟩ = testIrreducible P := by
  have hpolyOut : IsLogspaceComputableFn 0 (fun _ _ => (1 : ℕ)) ∧
      ∃ pOut : Polynomial ℕ, ∀ N, (1 : ℕ) ≤ pOut.eval N :=
    ⟨isLogspaceComputableFn_closure.1 0 1, ⟨Polynomial.C 1, fun N => by simp⟩⟩
  have hwrap := wrapByHeader_isLogspaceUniformNC2 (fun _ => 1) schemaTestIrreducibleCircuit
    schemaTestIrreducibleCircuit_numInputs schemaTestIrreducibleCircuit_numOutputs
    schemaTestIrreducibleCircuit_correct_and_uniform.2.1
    hpolyOut
    schemaTestIrreducibleCircuit_correct_and_uniform.2.2.1
    schemaTestIrreducibleCircuit_correct_and_uniform.2.2.2
  refine ⟨hwrap.1, ?_⟩
  intro d m B hd hm hB P hvalid hbnd hin henc
  letI : NeZero d := ⟨by omega⟩
  let hpay : Fin (schemaTestIrreducibleCircuit (encLen d m B) d m B).numInputs → Bool :=
    fun i => (encodePayload d m B P)[i.1]'(by
      have hlen := (encodeRatInput_length_and_bounds d m B hd hm hB P).1
      dsimp only [encodeRatInput, encLen] at hlen
      rw [List.length_append, add_left_cancel_iff] at hlen
      have hi : i.1 < m * d * d * (2 * B + 1) := by
        rw [← schemaTestIrreducibleCircuit_numInputs]; exact i.2
      omega)
  have hev := hwrap.2 d m B hd hm hB P hin henc hpay (fun _ => rfl)
  change (wrapByHeader (fun _ => 1) schemaTestIrreducibleCircuit
      schemaTestIrreducibleCircuit_numInputs schemaTestIrreducibleCircuit_numOutputs
      (encLen d m B)).eval hin ⟨0, by simp⟩ = testIrreducible P
  rw [hev]
  exact schemaTestIrreducibleCircuit_correct_and_uniform.1 d m B hd hm hB P hvalid hbnd
    (fun k => hpay ⟨k.1, Nat.lt_of_lt_of_eq k.2 (schemaTestIrreducibleCircuit_numInputs _ d m B).symm⟩)
    (fun _ => rfl)

/-- Lift `schemaTestFiniteIfIrreducibleCircuit` to the uniform `N`-indexed family
`nc2TestFiniteIfIrreducibleCircuit`.
*Proof hint*: Apply `wrapByHeader_isLogspaceUniformNC2` to `schemaTestFiniteIfIrreducibleCircuit_correct_and_uniform`. -/
lemma nc2TestFiniteIfIrreducibleCircuit_uniform_and_correct :
    IsLogspaceUniformNC2 nc2TestFiniteIfIrreducibleCircuit ∧
    ∀ d m B (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B)
      (P : Fin m → Matrix (Fin d) (Fin d) ℚ)
      (hvalid : IsValidRatInput d m P) (hbnd : ∀ i r c, IsBoundedRat B (P i r c))
      (hirr : IsIrreducibleAct (ratGenSet P))
      (hin : Fin (encLen d m B) → Bool),
      (∀ i : Fin (encLen d m B), hin i = (encodeRatInput d m B P)[i.1]'(by
        rw [(encodeRatInput_length_and_bounds d m B hd hm hB P).1]; exact i.2)) →
      letI : NeZero d := ⟨by omega⟩
      (nc2TestFiniteIfIrreducibleCircuit (encLen d m B)).eval hin ⟨0, by simp⟩ =
        testFiniteIfIrreducible P := by
  have hpolyOut : IsLogspaceComputableFn 0 (fun _ _ => (1 : ℕ)) ∧
      ∃ pOut : Polynomial ℕ, ∀ N, (1 : ℕ) ≤ pOut.eval N :=
    ⟨isLogspaceComputableFn_closure.1 0 1, ⟨Polynomial.C 1, fun N => by simp⟩⟩
  have hwrap := wrapByHeader_isLogspaceUniformNC2 (fun _ => 1) schemaTestFiniteIfIrreducibleCircuit
    schemaTestFiniteIfIrreducibleCircuit_numInputs schemaTestFiniteIfIrreducibleCircuit_numOutputs
    schemaTestFiniteIfIrreducibleCircuit_correct_and_uniform.2.1
    hpolyOut
    schemaTestFiniteIfIrreducibleCircuit_correct_and_uniform.2.2.1
    schemaTestFiniteIfIrreducibleCircuit_correct_and_uniform.2.2.2
  refine ⟨hwrap.1, ?_⟩
  intro d m B hd hm hB P hvalid hbnd hirr hin henc
  letI : NeZero d := ⟨by omega⟩
  let hpay : Fin (schemaTestFiniteIfIrreducibleCircuit (encLen d m B) d m B).numInputs → Bool :=
    fun i => (encodePayload d m B P)[i.1]'(by
      have hlen := (encodeRatInput_length_and_bounds d m B hd hm hB P).1
      dsimp only [encodeRatInput, encLen] at hlen
      rw [List.length_append, add_left_cancel_iff] at hlen
      have hi : i.1 < m * d * d * (2 * B + 1) := by
        rw [← schemaTestFiniteIfIrreducibleCircuit_numInputs]; exact i.2
      omega)
  have hev := hwrap.2 d m B hd hm hB P hin henc hpay (fun _ => rfl)
  change (wrapByHeader (fun _ => 1) schemaTestFiniteIfIrreducibleCircuit
      schemaTestFiniteIfIrreducibleCircuit_numInputs schemaTestFiniteIfIrreducibleCircuit_numOutputs
      (encLen d m B)).eval hin ⟨0, by simp⟩ = testFiniteIfIrreducible P
  rw [hev]
  exact schemaTestFiniteIfIrreducibleCircuit_correct_and_uniform.1 d m B hd hm hB P hvalid hbnd hirr
    (fun k => hpay ⟨k.1, Nat.lt_of_lt_of_eq k.2
      (schemaTestFiniteIfIrreducibleCircuit_numInputs _ d m B).symm⟩)
    (fun _ => rfl)

/-- **Theorem 1 Item 3**:
Deterministic logspace-uniform Boolean `NC²` circuit families (`nc2OptRankAndWordCircuit`,
`nc2TestIrreducibleCircuit`, `nc2TestFiniteIfIrreducibleCircuit`) solve:
1. under a finiteness promise, computing `minRank` and an optimal word as input-letter indices;
2. without a finiteness promise, deciding irreducibility;
3. without a finiteness promise, deciding finiteness on inputs found irreducible. -/
theorem theorem_1_part_3_nc2 :
    IsLogspaceUniformNC2 nc2OptRankAndWordCircuit ∧
    IsLogspaceUniformNC2 nc2TestIrreducibleCircuit ∧
    IsLogspaceUniformNC2 nc2TestFiniteIfIrreducibleCircuit ∧
    (∀ d m B (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B)
      (P : Fin m → Matrix (Fin d) (Fin d) ℚ),
      IsValidRatInput d m P → (∀ i r c, IsBoundedRat B (P i r c)) →
      Set.Finite (GenMonoid (ratGenSet P) : Set (Module.End ℝ (Fin d → ℝ))) →
      ∀ (hin : Fin (encLen d m B) → Bool),
      (∀ i : Fin (encLen d m B), hin i = (encodeRatInput d m B P)[i.1]'(by
        rw [(encodeRatInput_length_and_bounds d m B hd hm hB P).1]; exact i.2)) →
      let (s, idxList) := decodeOptOutput (encLen d m B) ((nc2OptRankAndWordCircuit (encLen d m B)).eval hin)
      s = minRank (ratGenSet P) ∧
      (∀ idx ∈ idxList, idx < m) ∧
      idxList.length + minRank (ratGenSet P) = d ∧
      linRank (evalWord (idxList.map fun idx =>
        if hidx : idx < m then ratMatToEnd (P ⟨idx, hidx⟩) else 1)) = minRank (ratGenSet P)) ∧
    (∀ d m B (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B)
      (P : Fin m → Matrix (Fin d) (Fin d) ℚ),
      IsValidRatInput d m P → (∀ i r c, IsBoundedRat B (P i r c)) →
      ∀ (hin : Fin (encLen d m B) → Bool),
      (∀ i : Fin (encLen d m B), hin i = (encodeRatInput d m B P)[i.1]'(by
        rw [(encodeRatInput_length_and_bounds d m B hd hm hB P).1]; exact i.2)) →
      ((nc2TestIrreducibleCircuit (encLen d m B)).eval hin ⟨0, by simp⟩ = true ↔
        IsIrreducibleAct (ratGenSet P))) ∧
    (∀ d m B (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B)
      (P : Fin m → Matrix (Fin d) (Fin d) ℚ),
      IsValidRatInput d m P → (∀ i r c, IsBoundedRat B (P i r c)) →
      IsIrreducibleAct (ratGenSet P) →
      ∀ (hin : Fin (encLen d m B) → Bool),
      (∀ i : Fin (encLen d m B), hin i = (encodeRatInput d m B P)[i.1]'(by
        rw [(encodeRatInput_length_and_bounds d m B hd hm hB P).1]; exact i.2)) →
      ((nc2TestFiniteIfIrreducibleCircuit (encLen d m B)).eval hin ⟨0, by simp⟩ = true ↔
        Set.Finite (GenMonoid (ratGenSet P) : Set (Module.End ℝ (Fin d → ℝ))))) := by
  refine ⟨nc2OptRankAndWordCircuit_uniform_and_correct.1,
    nc2TestIrreducibleCircuit_uniform_and_correct.1,
    nc2TestFiniteIfIrreducibleCircuit_uniform_and_correct.1, ?_, ?_, ?_⟩
  · intro d m B hd hm hB P hvalid hbnd hfin hin henc
    have : NeZero d := ⟨by omega⟩
    have hdec := nc2OptRankAndWordCircuit_uniform_and_correct.2 d m B hd hm hB P hvalid hbnd hfin hin henc
    have hopt := optWord_correct_and_optimal hvalid hfin
    rw [hdec]
    refine ⟨hopt.2.1, ?_, ?_, ?_⟩
    · intro idx hidx
      rcases List.mem_map.mp hidx with ⟨k, _, rfl⟩
      exact k.2
    · simp [hopt.1]
    · have hmap : ((optWord P).map Fin.val).map (fun idx =>
          if hidx : idx < m then ratMatToEnd (P ⟨idx, hidx⟩) else 1) =
          (optWord P).map (fun i => ratMatToEnd (P i)) := by
        rw [List.map_map]
        refine List.map_congr_left fun k _ => ?_
        simp [k.2]
      rw [hmap]
      exact hopt.2.2
  · intro d m B hd hm hB P hvalid hbnd hin henc
    have : NeZero d := ⟨by omega⟩
    rw [nc2TestIrreducibleCircuit_uniform_and_correct.2 d m B hd hm hB P hvalid hbnd hin henc]
    exact testIrreducible_iff hvalid
  · intro d m B hd hm hB P hvalid hbnd hirr hin henc
    have : NeZero d := ⟨by omega⟩
    rw [nc2TestFiniteIfIrreducibleCircuit_uniform_and_correct.2 d m B hd hm hB P hvalid hbnd hirr hin henc]
    exact testFiniteIfIrreducible_iff hvalid hirr

/-- **Complete Theorem 1**:
bundles optimal word length & idempotent attainment (Item 1), irreducible signed-rescaling
classification into Models A and B₂ (Item 2), and deterministic logspace-uniform Boolean `NC²`
parallel algorithms (Item 3). -/
theorem theorem_1_complete :
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      {G : Set (Module.End ℝ V)},
      (∀ P ∈ G, IsAllowedGen P) →
      Set.Finite (GenMonoid G : Set (Module.End ℝ V)) →
      1 ≤ Module.finrank ℝ V →
      (∃ w : List (Module.End ℝ V),
        (∀ P ∈ w, P ∈ G) ∧
        linRank (evalWord w) = minRank G ∧
        w.length + minRank G = Module.finrank ℝ V) ∧
      (∀ w : List (Module.End ℝ V),
        (∀ P ∈ w, P ∈ G) → linRank (evalWord w) = minRank G →
        Module.finrank ℝ V - minRank G ≤ w.length) ∧
      (∀ t : ℕ, minRank G ≤ t → t ≤ Module.finrank ℝ V →
        ∃ w : List (Module.End ℝ V),
          (∀ P ∈ w, P ∈ G) ∧
          w.length + t = Module.finrank ℝ V ∧
          IsProjection (evalWord w) ∧
          linRank (evalWord w) = t ∧
          ∀ w' : List (Module.End ℝ V),
            (∀ P ∈ w', P ∈ G) → linRank (evalWord w') ≤ t → w.length ≤ w'.length)) ∧
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      {G : Set (Module.End ℝ V)},
      (∀ P ∈ G, IsAllowedGen P) →
      Set.Finite (GenMonoid G : Set (Module.End ℝ V)) →
      IsIrreducibleAct G →
      IsSubmonoidEquivalent G (ModelA (Module.finrank ℝ V)) ∨
      IsSubmonoidEquivalent G (ModelB2 (Module.finrank ℝ V)) ∨
      IsSubmonoidEquivalent (dualSet G) (ModelA (Module.finrank ℝ V)) ∨
      IsSubmonoidEquivalent (dualSet G) (ModelB2 (Module.finrank ℝ V))) ∧
    (IsLogspaceUniformNC2 nc2OptRankAndWordCircuit ∧
      IsLogspaceUniformNC2 nc2TestIrreducibleCircuit ∧
      IsLogspaceUniformNC2 nc2TestFiniteIfIrreducibleCircuit ∧
      (∀ d m B (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B)
        (P : Fin m → Matrix (Fin d) (Fin d) ℚ),
        IsValidRatInput d m P → (∀ i r c, IsBoundedRat B (P i r c)) →
        Set.Finite (GenMonoid (ratGenSet P) : Set (Module.End ℝ (Fin d → ℝ))) →
        ∀ (hin : Fin (encLen d m B) → Bool),
        (∀ i : Fin (encLen d m B), hin i = (encodeRatInput d m B P)[i.1]'(by
          rw [(encodeRatInput_length_and_bounds d m B hd hm hB P).1]; exact i.2)) →
        let (s, idxList) := decodeOptOutput (encLen d m B) ((nc2OptRankAndWordCircuit (encLen d m B)).eval hin)
        s = minRank (ratGenSet P) ∧
        (∀ idx ∈ idxList, idx < m) ∧
        idxList.length + minRank (ratGenSet P) = d ∧
        linRank (evalWord (idxList.map fun idx =>
          if hidx : idx < m then ratMatToEnd (P ⟨idx, hidx⟩) else 1)) = minRank (ratGenSet P)) ∧
      (∀ d m B (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B)
        (P : Fin m → Matrix (Fin d) (Fin d) ℚ),
        IsValidRatInput d m P → (∀ i r c, IsBoundedRat B (P i r c)) →
        ∀ (hin : Fin (encLen d m B) → Bool),
        (∀ i : Fin (encLen d m B), hin i = (encodeRatInput d m B P)[i.1]'(by
          rw [(encodeRatInput_length_and_bounds d m B hd hm hB P).1]; exact i.2)) →
        ((nc2TestIrreducibleCircuit (encLen d m B)).eval hin ⟨0, by simp⟩ = true ↔
          IsIrreducibleAct (ratGenSet P))) ∧
      (∀ d m B (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 1 ≤ B)
        (P : Fin m → Matrix (Fin d) (Fin d) ℚ),
        IsValidRatInput d m P → (∀ i r c, IsBoundedRat B (P i r c)) →
        IsIrreducibleAct (ratGenSet P) →
        ∀ (hin : Fin (encLen d m B) → Bool),
        (∀ i : Fin (encLen d m B), hin i = (encodeRatInput d m B P)[i.1]'(by
          rw [(encodeRatInput_length_and_bounds d m B hd hm hB P).1]; exact i.2)) →
        ((nc2TestFiniteIfIrreducibleCircuit (encLen d m B)).eval hin ⟨0, by simp⟩ = true ↔
          Set.Finite (GenMonoid (ratGenSet P) : Set (Module.End ℝ (Fin d → ℝ)))))) := by
  refine ⟨?_, ?_, theorem_1_part_3_nc2⟩
  · intro V _ _ _ G hG hfin hdim
    exact theorem_1_part_1_optimal_length_and_idempotents hG hfin hdim
  · intro V _ _ _ G hG hfin hirr
    exact theorem_1_part_2_irreducible_classification hG hfin hirr


end Section5NC2CircuitsAndTheorem1

end RealCorankOneMonoids
