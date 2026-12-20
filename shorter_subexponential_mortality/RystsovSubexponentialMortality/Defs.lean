module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

/-!
# Core Definitions for `RystsovSubexponentialMortality`

Frozen Stage 1 load-bearing definitions for the self-contained Lean 4 formalization of
*A subexponential bound for finite rational matrix mortality*:

1. Matrix word evaluation `matrixWord`, finiteness/mortality predicate `IsMortalMonoid`,
   shortest zero-word length `shortestZeroLen`, least positive rank `leastPosRank`,
   rational word-trace hypothesis `HasRationalWordTraces`, entrywise nonnegativity
   `IsNonnegMatrix`, and logarithmic parameters `logDim`, `logLogDim`, `subexpExponent`.
2. Equivalence between finite matrix monoid generation and existence of a finite invariant
   spanning set (`finite_monoid_iff_exists_finite_invariant_spanning`).
3. Euclidean lattice definitions: `latticeSpan`, `latticeRank`, `IsRationalSubspace`,
   `projLattice`, `scaleLattice`, `dualLattice`, `latticeDet`, `IsWeaklyStable`,
   `frobeniusNormSq`, and canonical cut functionals `cutObjective`, `cutMinObj`,
   `cutMaxDim`, `cutSubspace`.
-/

set_option autoImplicit false

namespace RystsovSubexponentialMortality

/-! ## Section 1: Matrix Words, Mortality, and Subexponential Scale -/

/-- Chronological matrix product `M_{a₁} * ⋯ * M_{aₖ}` (`1` for `[]`). -/
def matrixWord {R A : Type*} [Semiring R] {d : ℕ}
    (M : A → Matrix (Fin d) (Fin d) R) (w : List A) : Matrix (Fin d) (Fin d) R :=
  (w.map M).prod

@[simp]
lemma matrixWord_nil {R A : Type*} [Semiring R] {d : ℕ}
    (M : A → Matrix (Fin d) (Fin d) R) :
    matrixWord M [] = 1 := rfl

@[simp]
lemma matrixWord_singleton {R A : Type*} [Semiring R] {d : ℕ}
    (M : A → Matrix (Fin d) (Fin d) R) (a : A) :
    matrixWord M [a] = M a := by
  simp [matrixWord]

@[simp]
lemma matrixWord_cons {R A : Type*} [Semiring R] {d : ℕ}
    (M : A → Matrix (Fin d) (Fin d) R) (a : A) (w : List A) :
    matrixWord M (a :: w) = M a * matrixWord M w := by
  simp [matrixWord]

@[simp]
lemma matrixWord_append {R A : Type*} [Semiring R] {d : ℕ}
    (M : A → Matrix (Fin d) (Fin d) R) (u v : List A) :
    matrixWord M (u ++ v) = matrixWord M u * matrixWord M v := by
  simp [matrixWord, List.map_append, List.prod_append]

/-- A generator family `M` generates a finite mortal monoid when its word range is
finite and contains `0`. -/
def IsMortalMonoid {R A : Type*} [Semiring R] {d : ℕ}
    (M : A → Matrix (Fin d) (Fin d) R) : Prop :=
  (Set.range (matrixWord M)).Finite ∧ ∃ w : List A, matrixWord M w = 0

/-- Length `ℓ₀` of the shortest zero word in `M` (`0` if non-mortal). -/
noncomputable def shortestZeroLen {R A : Type*} [Semiring R] {d : ℕ}
    (M : A → Matrix (Fin d) (Fin d) R) : ℕ :=
  sInf {k : ℕ | ∃ w : List A, w.length = k ∧ matrixWord M w = 0}

lemma shortestZeroLen_le_of_eq_zero {R A : Type*} [Semiring R] {d : ℕ}
    {M : A → Matrix (Fin d) (Fin d) R} {w : List A} (hw : matrixWord M w = 0) :
    shortestZeroLen M ≤ w.length :=
  Nat.sInf_le ⟨w, rfl, hw⟩

lemma exists_zero_word_of_mortal {R A : Type*} [Semiring R] {d : ℕ}
    {M : A → Matrix (Fin d) (Fin d) R} (hm : IsMortalMonoid M) :
    ∃ w : List A, w.length = shortestZeroLen M ∧ matrixWord M w = 0 := by
  rcases hm.2 with ⟨w₀, hw₀⟩
  exact Nat.sInf_mem (s := {k : ℕ | ∃ w : List A, w.length = k ∧ matrixWord M w = 0})
    ⟨w₀.length, w₀, rfl, hw₀⟩

lemma shortestZeroLen_pos {R A : Type*} [Semiring R] [Nontrivial R] {d : ℕ} (hd : 1 ≤ d)
    {M : A → Matrix (Fin d) (Fin d) R} (hm : IsMortalMonoid M) :
    1 ≤ shortestZeroLen M := by
  obtain ⟨w, hlen, hw⟩ := exists_zero_word_of_mortal hm
  cases w with
  | nil =>
    exfalso
    have h10 : (1 : Matrix (Fin d) (Fin d) R) = 0 := by simpa using hw
    have h0 : (1 : R) = 0 := by
      have := congrFun (congrFun h10 ⟨0, hd⟩) ⟨0, hd⟩
      simp at this
    exact one_ne_zero h0
  | cons _ _ =>
    simp at hlen
    omega

/-- Least positive rank `r` among nonzero word products of `M`. -/
noncomputable def leastPosRank {K A : Type*} [Field K] {d : ℕ}
    (M : A → Matrix (Fin d) (Fin d) K) : ℕ :=
  sInf {r : ℕ | 0 < r ∧ ∃ w : List A, (matrixWord M w).rank = r}

lemma leastPosRank_mem {K A : Type*} [Field K] {d : ℕ} (hd : 1 ≤ d)
    (M : A → Matrix (Fin d) (Fin d) K) :
    0 < leastPosRank M ∧ ∃ w : List A, (matrixWord M w).rank = leastPosRank M := by
  have hne : {r : ℕ | 0 < r ∧ ∃ w : List A, (matrixWord M w).rank = r}.Nonempty := by
    refine ⟨d, hd, [], ?_⟩
    simp [matrixWord, Matrix.rank_one]
  exact Nat.sInf_mem hne

lemma leastPosRank_le_of_pos_rank {K A : Type*} [Field K] {d : ℕ}
    (M : A → Matrix (Fin d) (Fin d) K) {w : List A} (hw : 0 < (matrixWord M w).rank) :
    leastPosRank M ≤ (matrixWord M w).rank :=
  Nat.sInf_le ⟨hw, w, rfl⟩

lemma leastPosRank_le_dim {K A : Type*} [Field K] {d : ℕ} (hd : 1 ≤ d)
    (M : A → Matrix (Fin d) (Fin d) K) :
    leastPosRank M ≤ d := by
  have hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  have h := leastPosRank_le_of_pos_rank M (w := []) (by simpa [Matrix.rank_one] using hd0)
  simpa [Matrix.rank_one] using h

/-- Every word matrix has rational trace. -/
def HasRationalWordTraces {A : Type*} {d : ℕ}
    (M : A → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ w : List A, ∃ q : ℚ, (matrixWord M w).trace = (q : ℂ)

/-- Entrywise nonnegativity of real generator matrices. -/
def IsNonnegMatrix {A : Type*} {d : ℕ}
    (M : A → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ (a : A) (i j : Fin d), 0 ≤ M a i j

/-- `L = log(2d)`. -/
noncomputable def logDim (d : ℕ) : ℝ :=
  Real.log (2 * (d : ℝ))

/-- `J = log(2 + L)`. -/
noncomputable def logLogDim (d : ℕ) : ℝ :=
  Real.log (2 + logDim d)

/-- `d^{2/3} L^{2/3} J^{1/3}` appearing in Theorem 1 and Corollary 2. -/
noncomputable def subexpExponent (d : ℕ) : ℝ :=
  (d : ℝ) ^ ((2 : ℝ) / 3) * (logDim d) ^ ((2 : ℝ) / 3) * (logLogDim d) ^ ((1 : ℝ) / 3)

lemma logDim_pos {d : ℕ} (hd : 1 ≤ d) : 0 < logDim d := by
  unfold logDim
  apply Real.log_pos
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

lemma logLogDim_pos {d : ℕ} (hd : 1 ≤ d) : 0 < logLogDim d := by
  unfold logLogDim
  apply Real.log_pos
  have h := logDim_pos hd
  linarith

lemma subexpExponent_pos {d : ℕ} (hd : 1 ≤ d) : 0 < subexpExponent d := by
  unfold subexpExponent
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  exact mul_pos
    (mul_pos (Real.rpow_pos_of_pos hd' _) (Real.rpow_pos_of_pos (logDim_pos hd) _))
    (Real.rpow_pos_of_pos (logLogDim_pos hd) _)

/-- **PRE-03 (`.tex:85-88`)**: A matrix family generates a finite monoid iff there exists
a finite spanning set of `Fin d → K` invariant under all generators. -/
theorem finite_monoid_iff_exists_finite_invariant_spanning {K A : Type*} [Field K] {d : ℕ}
    (M : A → Matrix (Fin d) (Fin d) K) :
    (Set.range (matrixWord M)).Finite ↔
      ∃ T : Set (Fin d → K), T.Finite ∧ Submodule.span K T = ⊤ ∧
        ∀ (a : A), ∀ v ∈ T, Matrix.mulVec (M a) v ∈ T := by
  constructor
  · intro hfin
    let e : Fin d → (Fin d → K) := fun i => Pi.single i (1 : K)
    let T : Set (Fin d → K) :=
      {v | ∃ X ∈ Set.range (matrixWord M), ∃ i : Fin d, v = Matrix.mulVec X (e i)}
    refine ⟨T, ?_, ?_, ?_⟩
    · have himg : T = (fun p : Matrix (Fin d) (Fin d) K × Fin d => Matrix.mulVec p.1 (e p.2)) ''
          (Set.range (matrixWord M) ×ˢ Set.univ) := by
        ext v
        simp [T, eq_comm]
      rw [himg]
      exact (hfin.prod Set.finite_univ).image _
    · rw [eq_top_iff]
      intro v _
      have hv : v = ∑ i : Fin d, v i • e i := by
        ext j
        simp [e, Pi.single_apply]
      rw [hv]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨1, ⟨[], rfl⟩, i, ?_⟩
      simp
    · rintro a v ⟨X, ⟨w, rfl⟩, i, rfl⟩
      refine ⟨M a * matrixWord M w, ⟨a :: w, rfl⟩, i, ?_⟩
      simp [Matrix.mulVec_mulVec]
  · rintro ⟨T, hTfin, hTspan, hTinv⟩
    have hTword : ∀ (w : List A) (v : Fin d → K), v ∈ T → Matrix.mulVec (matrixWord M w) v ∈ T := by
      intro w
      induction w with
      | nil => intro v hv; simpa using hv
      | cons a ws ih =>
        intro v hv
        simpa [Matrix.mulVec_mulVec] using hTinv a _ (ih v hv)
    let φ : Set.range (matrixWord M) → (T → T) :=
      fun X v => ⟨Matrix.mulVec X.1 v.1, by
        rcases X.2 with ⟨w, hw⟩
        rw [← hw]
        exact hTword w v.1 v.2⟩
    have hinj : Function.Injective φ := by
      intro X Y hXY
      apply Subtype.ext
      have hmul : ∀ v ∈ T, Matrix.mulVec X.1 v = Matrix.mulVec Y.1 v := fun v hv =>
        congrArg Subtype.val (congrFun hXY ⟨v, hv⟩)
      have hall : ∀ v : Fin d → K, Matrix.mulVec X.1 v = Matrix.mulVec Y.1 v := by
        intro v
        have hv : v ∈ Submodule.span K T := by rw [hTspan]; trivial
        refine Submodule.span_induction
          (p := fun u _ => Matrix.mulVec X.1 u = Matrix.mulVec Y.1 u)
          (fun u hu => hmul u hu) (by simp)
          (fun u₁ u₂ _ _ h₁ h₂ => by simp [Matrix.mulVec_add, h₁, h₂])
          (fun c u _ hu => by simp [Matrix.mulVec_smul, hu]) hv
      ext i j
      have h := congrFun (hall (Pi.single j (1 : K))) i
      simpa [Matrix.mulVec_single] using h
    have : Finite T := hTfin.to_subtype
    have : Finite (T → T) := inferInstance
    have : Finite (Set.range (matrixWord M)) := Finite.of_injective φ hinj
    exact Set.finite_coe_iff.mp inferInstance

/-! ## Section 2: Euclidean Lattice Definitions and Canonical Cuts -/

/-- Ambient real linear span of a `ℤ`-submodule `L`. -/
noncomputable def latticeSpan {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) : Submodule ℝ E :=
  Submodule.span ℝ (L : Set E)

/-- Rank `N` of a lattice `L`, defined as the real dimension of its span. -/
noncomputable def latticeRank {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) : ℕ :=
  Module.finrank ℝ (latticeSpan L)

/-- Subspace `U` is rational for `L` when `L ∩ U` spans `U` over `ℝ`. -/
def IsRationalSubspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (U : Submodule ℝ E) : Prop :=
  Submodule.span ℝ ((L ⊓ U.restrictScalars ℤ : Submodule ℤ E) : Set E) = U

/-- Orthogonal projection of `L` onto `Uᗮ`. -/
noncomputable def projLattice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) (U : Submodule ℝ E) : Submodule ℤ E :=
  L.map (Uᗮ.starProjection.toLinearMap.restrictScalars ℤ)

/-- Rescaled lattice `c • L`. -/
noncomputable def scaleLattice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (L : Submodule ℤ E) : Submodule ℤ E :=
  L.map ((c • (LinearMap.id : E →ₗ[ℝ] E)).restrictScalars ℤ)

/-- Dual lattice `L^*` inside `span_ℝ(L)`. -/
noncomputable def dualLattice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) : Submodule ℤ E where
  carrier := {y ∈ latticeSpan L | ∀ x ∈ L, ∃ z : ℤ, inner ℝ x y = (z : ℝ)}
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨(latticeSpan L).add_mem ha1 hb1, fun x hx => ?_⟩
    obtain ⟨za, hza⟩ := ha2 x hx
    obtain ⟨zb, hzb⟩ := hb2 x hx
    exact ⟨za + zb, by simp [inner_add_right, hza, hzb]⟩
  zero_mem' := ⟨(latticeSpan L).zero_mem, fun _ _ => ⟨0, by simp⟩⟩
  smul_mem' := by
    rintro r a ⟨ha1, ha2⟩
    refine ⟨?_, fun x hx => ?_⟩
    · rw [← Int.cast_smul_eq_zsmul ℝ r a]
      exact (latticeSpan L).smul_mem (r : ℝ) ha1
    · obtain ⟨za, hza⟩ := ha2 x hx
      refine ⟨r * za, ?_⟩
      rw [← Int.cast_smul_eq_zsmul ℝ r a, real_inner_smul_right, hza]
      push_cast
      ring

/-- Covolume `det(L)` of `L` in its span (`1` in rank `0`, `0` if non-discrete). -/
noncomputable def latticeDet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) : ℝ := by
  classical
  exact if h : ∃ _ : Module.Basis (Fin (latticeRank L)) ℤ L, True then
    Real.sqrt (Matrix.gram ℝ (fun i => ((h.choose i : L) : E))).det
  else 0

/-- Weak stability: every nonzero sublattice `Γ ≤ L` has `det(Γ) ≥ 1`. -/
def IsWeaklyStable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) : Prop :=
  ∀ Γ : Submodule ℤ E, Γ ≤ L → Γ ≠ ⊥ → 1 ≤ latticeDet Γ

/-- Squared Frobenius norm of an endomorphism `T : E →ₗ[ℝ] E`. -/
noncomputable def frobeniusNormSq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E) : ℝ :=
  LinearMap.trace ℝ E (LinearMap.adjoint T ∘ₗ T)

/-- Cut objective `det(L ∩ U) * g^{-dim U}`. -/
noncomputable def cutObjective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) (g : ℝ) (U : Submodule ℝ E) : ℝ :=
  latticeDet (L ⊓ U.restrictScalars ℤ) * g ^ (-(Module.finrank ℝ U : ℝ))

/-- Minimum cut objective over rational subspaces of `L`. -/
noncomputable def cutMinObj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) (g : ℝ) : ℝ :=
  sInf {x : ℝ | ∃ U : Submodule ℝ E, IsRationalSubspace L U ∧ cutObjective L g U = x}

/-- Maximum dimension among rational subspaces attaining `cutMinObj`. -/
noncomputable def cutMaxDim {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) (g : ℝ) : ℕ :=
  sSup {k : ℕ | ∃ U : Submodule ℝ E, IsRationalSubspace L U ∧
    cutObjective L g U = cutMinObj L g ∧ Module.finrank ℝ U = k}

/-- Canonical lattice cut `U_g`: rational subspace minimizing `cutObjective L g U`
of greatest dimension. -/
noncomputable def cutSubspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) (g : ℝ) : Submodule ℝ E := by
  classical
  exact if h : ∃ U : Submodule ℝ E, IsRationalSubspace L U ∧
      cutObjective L g U = cutMinObj L g ∧ Module.finrank ℝ U = cutMaxDim L g then
    h.choose
  else ⊥


lemma matrixWord_replicate_flatten {R A : Type*} [Semiring R] {d : ℕ}
    (M : A → Matrix (Fin d) (Fin d) R) (k : ℕ) (w : List A) :
    matrixWord M (List.replicate k w).flatten = (matrixWord M w) ^ k := by
  induction k with
  | zero => simp [matrixWord]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, matrixWord_append, ih, pow_succ']

end RystsovSubexponentialMortality
