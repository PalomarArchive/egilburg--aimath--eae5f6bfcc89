module

public import RealCorankOneMonoids

@[expose] public section

set_option autoImplicit false

namespace CorankOnePalomar

open RealCorankOneMonoids

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Theorem 1(1). The minimum-rank word is shortest at length `d - s`, and every intermediate rank has an optimal idempotent word. -/
theorem optimal_word_and_idempotents
    {G : Set (Module.End ℝ V)}
    (hG : ∀ P ∈ G, IsAllowedGen P)
    (hfin : Set.Finite (GenMonoid G : Set (Module.End ℝ V)))
    (_hdim : 1 ≤ Module.finrank ℝ V) :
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
          (∀ P ∈ w', P ∈ G) → linRank (evalWord w') ≤ t → w.length ≤ w'.length) := by
  exact theorem_1_part_1_optimal_length_and_idempotents hG hfin _hdim

/-- Theorem 1(2). An irreducible finite real action embeds into a model, up to conjugacy and duality. -/
theorem irreducible_classification
    {G : Set (Module.End ℝ V)}
    (hG : ∀ P ∈ G, IsAllowedGen P)
    (hfin : Set.Finite (GenMonoid G : Set (Module.End ℝ V)))
    (hirr : IsIrreducibleAct G) :
    IsSubmonoidEquivalent G (ModelA (Module.finrank ℝ V)) ∨
    IsSubmonoidEquivalent G (ModelB2 (Module.finrank ℝ V)) ∨
    IsSubmonoidEquivalent (dualSet G) (ModelA (Module.finrank ℝ V)) ∨
    IsSubmonoidEquivalent (dualSet G) (ModelB2 (Module.finrank ℝ V)) := by
  exact theorem_1_part_2_irreducible_classification hG hfin hirr

/-- Lemma 2. At least one side of the transverse graph has all degrees at most two. -/
theorem one_side_degree_le_two
    {G : Set (Module.End ℝ V)}
    (hG : ∀ P ∈ G, IsAllowedGen P)
    (hfin : Set.Finite (GenMonoid G : Set (Module.End ℝ V)))
    (hirr : IsIrreducibleAct G)
    (hdim : 2 ≤ Module.finrank ℝ V)
    {T : TransverseGraph V} (hT : IsTransverseGraphOf T G) :
    (∀ i : T.KerIdx, T.kerDeg i ≤ 2) ∨ (∀ j : T.ImgIdx, T.imgDeg j ≤ 2) := by
  exact lemma_2_one_side_degree_le_two hG hfin hirr hdim hT

end

/-- A Boolean circuit family with exactly `n` input bits and the specified
number of output bits at each input length `n`. -/
structure FixedCircuitFamily (width : ℕ → ℕ) where
  circuit : ℕ → BoolCircuit
  inputs (n : ℕ) : (circuit n).numInputs = n
  outputs (n : ℕ) : (circuit n).numOutputs = width n

/-- Evaluate on the prescribed input and output bit vectors. The casts only
identify equal arities. -/
def FixedCircuitFamily.eval {width : ℕ → ℕ} (F : FixedCircuitFamily width)
    (n : ℕ) (x : Fin n → Bool) : Fin (width n) → Bool :=
  fun i => (F.circuit n).eval (fun j => x (j.cast (F.inputs n))) (i.cast (F.outputs n).symm)

/-- Theorem 1(3). Three deterministic logspace-uniform Boolean `NC²` families
find rank and an optimal supplied-letter word under the finiteness promise,
test irreducibility on valid inputs, and test finiteness on irreducible inputs.
Here rational tuples are nonempty and the bit-width bound may grow with input. -/
theorem parallel_algorithms :
    ∃ (opt : FixedCircuitFamily optOutputBits)
      (irred finite : FixedCircuitFamily (fun _ => 1)),
      IsLogspaceUniformNC2 opt.circuit ∧
      IsLogspaceUniformNC2 irred.circuit ∧
      IsLogspaceUniformNC2 finite.circuit ∧
      (∀ d m B, 1 ≤ d → 1 ≤ m → 1 ≤ B →
        ∀ (P : Fin m → Matrix (Fin d) (Fin d) ℚ),
          IsValidRatInput d m P → (∀ i r c, IsBoundedRat B (P i r c)) →
          Set.Finite (GenMonoid (ratGenSet P) : Set (Module.End ℝ (Fin d → ℝ))) →
          ∀ (x : Fin (encLen d m B) → Bool), List.ofFn x = encodeRatInput d m B P →
            let (s, idxList) := decodeOptOutput (encLen d m B) (opt.eval (encLen d m B) x)
            s = minRank (ratGenSet P) ∧
            (∀ idx ∈ idxList, idx < m) ∧
            idxList.length + minRank (ratGenSet P) = d ∧
            linRank (evalWord (idxList.map fun idx =>
              if hidx : idx < m then ratMatToEnd (P ⟨idx, hidx⟩) else 1)) = minRank (ratGenSet P)) ∧
      (∀ d m B, 1 ≤ d → 1 ≤ m → 1 ≤ B →
        ∀ (P : Fin m → Matrix (Fin d) (Fin d) ℚ),
          IsValidRatInput d m P → (∀ i r c, IsBoundedRat B (P i r c)) →
          ∀ (x : Fin (encLen d m B) → Bool), List.ofFn x = encodeRatInput d m B P →
            (irred.eval (encLen d m B) x 0 = true ↔ IsIrreducibleAct (ratGenSet P))) ∧
      (∀ d m B, 1 ≤ d → 1 ≤ m → 1 ≤ B →
        ∀ (P : Fin m → Matrix (Fin d) (Fin d) ℚ),
          IsValidRatInput d m P → (∀ i r c, IsBoundedRat B (P i r c)) →
          IsIrreducibleAct (ratGenSet P) →
          ∀ (x : Fin (encLen d m B) → Bool), List.ofFn x = encodeRatInput d m B P →
            (finite.eval (encLen d m B) x 0 = true ↔
              Set.Finite (GenMonoid (ratGenSet P) : Set (Module.End ℝ (Fin d → ℝ))))) := by
  have wordBits {N : ℕ} {bits : List Bool} {x : Fin N → Bool} (hx : List.ofFn x = bits)
      (i : Fin N) (hi : i.val < bits.length) : x i = bits[i.val]'hi := by
    subst bits
    simp
  let opt : FixedCircuitFamily optOutputBits :=
    ⟨nc2OptRankAndWordCircuit, nc2OptRankAndWordCircuit_numInputs, nc2OptRankAndWordCircuit_numOutputs⟩
  let irred : FixedCircuitFamily (fun _ => 1) :=
    ⟨nc2TestIrreducibleCircuit, nc2TestIrreducibleCircuit_numInputs,
      nc2TestIrreducibleCircuit_numOutputs⟩
  let finite : FixedCircuitFamily (fun _ => 1) :=
    ⟨nc2TestFiniteIfIrreducibleCircuit, nc2TestFiniteIfIrreducibleCircuit_numInputs,
      nc2TestFiniteIfIrreducibleCircuit_numOutputs⟩
  obtain ⟨ho, hi, hf, hOpt, hIrred, hFinite⟩ := theorem_1_part_3_nc2
  refine ⟨opt, irred, finite, ho, hi, hf, ?_, ?_, ?_⟩
  · intro d m B hd hm hB P hP hBound hFiniteMonoid x hx
    have h := hOpt d m B hd hm hB P hP hBound hFiniteMonoid x (fun i => wordBits hx i (by rw [← hx, List.length_ofFn]; exact i.isLt))
    exact h
  · intro d m B hd hm hB P hP hBound x hx
    have h := hIrred d m B hd hm hB P hP hBound x (fun i => wordBits hx i (by rw [← hx, List.length_ofFn]; exact i.isLt))
    exact h
  · intro d m B hd hm hB P hP hBound hIrreducible x hx
    have h := hFinite d m B hd hm hB P hP hBound hIrreducible x (fun i => wordBits hx i (by rw [← hx, List.length_ofFn]; exact i.isLt))
    exact h

end CorankOnePalomar
