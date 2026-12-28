module

public import Tensorization.ChiSquare.DPI
public import Tensorization.Core.SDPI
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

namespace Tensorization

noncomputable section

open scoped ComplexOrder MatrixOrder Matrix InnerProductSpace

/-- The state ratio set is contained in the Hermitian traceless ratio set. -/
private theorem chiSq_state_ratio_mem_rayleigh {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) {σ : CMatrix n} (hσ : IsFullRankDensity σ) {r : ℝ}
    (hr : ∃ ρ : CMatrix n, IsDensity ρ ∧ ρ ≠ σ ∧
      r = chiSqForm κ.toFun (E.apply σ) (E.apply (ρ - σ)) /
        chiSqForm κ.toFun σ (ρ - σ)) :
    ∃ A : CMatrix n, A.IsHermitian ∧ Matrix.trace A = 0 ∧ A ≠ 0 ∧
      r = chiSqForm κ.toFun (E.apply σ) (E.apply A) / chiSqForm κ.toFun σ A := by
  obtain ⟨ρ, hρ, hne, rfl⟩ := hr
  refine ⟨ρ - σ, hρ.1.isHermitian.sub hσ.2.isHermitian, ?_, sub_ne_zero_of_ne hne, rfl⟩
  rw [Matrix.trace_sub, hρ.2, hσ.1.2, sub_self]

/-- Every Hermitian traceless ratio is realized by a nearby density-state
perturbation, with the same quotient after quadratic rescaling. -/
private theorem chiSq_rayleigh_ratio_mem_state {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) {σ : CMatrix n} (hσ : IsFullRankDensity σ) {r : ℝ}
    (hr : ∃ A : CMatrix n, A.IsHermitian ∧ Matrix.trace A = 0 ∧ A ≠ 0 ∧
      r = chiSqForm κ.toFun (E.apply σ) (E.apply A) / chiSqForm κ.toFun σ A) :
    ∃ ρ : CMatrix n, IsDensity ρ ∧ ρ ≠ σ ∧
      r = chiSqForm κ.toFun (E.apply σ) (E.apply (ρ - σ)) /
        chiSqForm κ.toFun σ (ρ - σ) := by
  obtain ⟨A, hA, htr, hne, rfl⟩ := hr
  obtain ⟨t, ht, hρ, hρne⟩ := exists_density_add_smul hσ hA htr hne
  refine ⟨σ + t • A, hρ, hρne, ?_⟩
  have hdiff : σ + t • A - σ = t • A := by abel
  rw [hdiff, QuantumChannel.map_smul, chiSqForm_smul, chiSqForm_smul]
  exact (mul_div_mul_left _ _ (pow_ne_zero 2 ht.ne')).symm

/-- Exact equality of the original state ratio set and the Hermitian traceless
Rayleigh ratio set, for arbitrary rectangular channels. -/
theorem chiSq_state_ratio_set_eq_rayleigh {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) {σ : CMatrix n} (hσ : IsFullRankDensity σ) :
    {r : ℝ | ∃ ρ : CMatrix n, IsDensity ρ ∧ ρ ≠ σ ∧
      r = chiSqForm κ.toFun (E.apply σ) (E.apply (ρ - σ)) /
        chiSqForm κ.toFun σ (ρ - σ)} =
    {r : ℝ | ∃ A : CMatrix n, A.IsHermitian ∧ Matrix.trace A = 0 ∧ A ≠ 0 ∧
      r = chiSqForm κ.toFun (E.apply σ) (E.apply A) / chiSqForm κ.toFun σ A} := by
  ext r
  exact ⟨chiSq_state_ratio_mem_rayleigh κ E hσ, chiSq_rayleigh_ratio_mem_state κ E hσ⟩

/-- Equality of the original state coefficient and its Hermitian Rayleigh
formulation. The output full-rank hypothesis is retained for the common
interface used by the bounds, although set equality itself needs only `hσ`. -/
theorem chiSqStateSDPI_eq_chiSqRayleighSDPI {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) {σ : CMatrix n} (hσ : IsFullRankDensity σ)
    (_hEσ : (E.apply σ).PosDef) :
    chiSqStateSDPI κ E σ = chiSqRayleighSDPI κ E σ := by
  unfold chiSqStateSDPI chiSqRayleighSDPI
  rw [chiSq_state_ratio_set_eq_rayleigh κ E hσ]

/-- Every Rayleigh ratio is nonnegative on the positive-definite regime. -/
theorem chiSq_rayleigh_ratio_nonneg {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) {σ : CMatrix n} (hσ : σ.PosDef)
    (hEσ : (E.apply σ).PosDef) {r : ℝ}
    (hr : ∃ A : CMatrix n, A.IsHermitian ∧ Matrix.trace A = 0 ∧ A ≠ 0 ∧
      r = chiSqForm κ.toFun (E.apply σ) (E.apply A) / chiSqForm κ.toFun σ A) : 0 ≤ r := by
  obtain ⟨A, hA, _, hne, rfl⟩ := hr
  exact div_nonneg (chiSqForm_nonneg κ hEσ) (chiSqForm_pos κ hσ hA hne).le

/-- Every Rayleigh ratio is at most one, by the general chi-square DPI theorem
`chiSqForm_dpi`. -/
theorem chiSq_rayleigh_ratio_le_one {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) {σ : CMatrix n} (hσ : σ.PosDef)
    (hEσ : (E.apply σ).PosDef) {r : ℝ}
    (hr : ∃ A : CMatrix n, A.IsHermitian ∧ Matrix.trace A = 0 ∧ A ≠ 0 ∧
      r = chiSqForm κ.toFun (E.apply σ) (E.apply A) / chiSqForm κ.toFun σ A) : r ≤ 1 := by
  obtain ⟨A, hA, _, hne, rfl⟩ := hr
  exact (div_le_one (chiSqForm_pos κ hσ hA hne)).mpr (chiSqForm_dpi κ E σ hσ hEσ A)

/-- The Rayleigh ratio set is bounded above by one. -/
theorem chiSq_rayleigh_ratioSet_bddAbove {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) {σ : CMatrix n} (hσ : σ.PosDef)
    (hEσ : (E.apply σ).PosDef) :
    BddAbove {r : ℝ | ∃ A : CMatrix n, A.IsHermitian ∧ Matrix.trace A = 0 ∧ A ≠ 0 ∧
      r = chiSqForm κ.toFun (E.apply σ) (E.apply A) / chiSqForm κ.toFun σ A} :=
  ⟨1, fun _ hr => chiSq_rayleigh_ratio_le_one κ E hσ hEσ hr⟩

/-- The original state ratio set is bounded above by one. -/
theorem chiSq_state_ratioSet_bddAbove {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) {σ : CMatrix n} (hσ : IsFullRankDensity σ)
    (hEσ : (E.apply σ).PosDef) :
    BddAbove {r : ℝ | ∃ ρ : CMatrix n, IsDensity ρ ∧ ρ ≠ σ ∧
      r = chiSqForm κ.toFun (E.apply σ) (E.apply (ρ - σ)) /
        chiSqForm κ.toFun σ (ρ - σ)} := by
  rw [chiSq_state_ratio_set_eq_rayleigh κ E hσ]
  exact chiSq_rayleigh_ratioSet_bddAbove κ E hσ.2 hEσ

/-- Nonnegativity of the Rayleigh coefficient, with `sSup ∅ = 0`. -/
theorem chiSqRayleighSDPI_nonneg {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) {σ : CMatrix n} (hσ : σ.PosDef)
    (hEσ : (E.apply σ).PosDef) : 0 ≤ chiSqRayleighSDPI κ E σ := by
  unfold chiSqRayleighSDPI
  by_cases hne : {r : ℝ | ∃ A : CMatrix n, A.IsHermitian ∧ Matrix.trace A = 0 ∧ A ≠ 0 ∧
      r = chiSqForm κ.toFun (E.apply σ) (E.apply A) / chiSqForm κ.toFun σ A}.Nonempty
  · obtain ⟨r, hr⟩ := hne
    exact (chiSq_rayleigh_ratio_nonneg κ E hσ hEσ hr).trans
      (le_csSup (chiSq_rayleigh_ratioSet_bddAbove κ E hσ hEσ) hr)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- The Rayleigh coefficient is at most one, separately from its definition. -/
theorem chiSqRayleighSDPI_le_one {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) {σ : CMatrix n} (hσ : σ.PosDef)
    (hEσ : (E.apply σ).PosDef) : chiSqRayleighSDPI κ E σ ≤ 1 := by
  unfold chiSqRayleighSDPI
  by_cases hne : {r : ℝ | ∃ A : CMatrix n, A.IsHermitian ∧ Matrix.trace A = 0 ∧ A ≠ 0 ∧
      r = chiSqForm κ.toFun (E.apply σ) (E.apply A) / chiSqForm κ.toFun σ A}.Nonempty
  · exact csSup_le hne fun _ hr => chiSq_rayleigh_ratio_le_one κ E hσ hEσ hr
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    norm_num

/-- Nonnegativity of the original state coefficient. -/
theorem chiSqStateSDPI_nonneg {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) {σ : CMatrix n} (hσ : IsFullRankDensity σ)
    (hEσ : (E.apply σ).PosDef) : 0 ≤ chiSqStateSDPI κ E σ := by
  rw [chiSqStateSDPI_eq_chiSqRayleighSDPI κ E hσ hEσ]
  exact chiSqRayleighSDPI_nonneg κ E hσ.2 hEσ

/-- The original state coefficient is at most one. -/
theorem chiSqStateSDPI_le_one {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) {σ : CMatrix n} (hσ : IsFullRankDensity σ)
    (hEσ : (E.apply σ).PosDef) : chiSqStateSDPI κ E σ ≤ 1 := by
  rw [chiSqStateSDPI_eq_chiSqRayleighSDPI κ E hσ hEσ]
  exact chiSqRayleighSDPI_le_one κ E hσ.2 hEσ

private def chiSqOffDiagonalWitness {n : ℕ} (i j : Fin n) : CMatrix n :=
  Matrix.single i j 1 + Matrix.single j i 1

private theorem chiSqOffDiagonalWitness_isHermitian {n : ℕ} (i j : Fin n) :
    (chiSqOffDiagonalWitness i j).IsHermitian := by
  change (Matrix.single i j (1 : ℂ) + Matrix.single j i 1)ᴴ =
    Matrix.single i j 1 + Matrix.single j i 1
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_single, Matrix.conjTranspose_single]
  simp [add_comm]

private theorem chiSqOffDiagonalWitness_trace {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Matrix.trace (chiSqOffDiagonalWitness i j) = 0 := by
  rw [chiSqOffDiagonalWitness, Matrix.trace_add,
    Matrix.trace_single_eq_of_ne i j (1 : ℂ) hij,
    Matrix.trace_single_eq_of_ne j i (1 : ℂ) hij.symm, add_zero]

private theorem chiSqOffDiagonalWitness_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    chiSqOffDiagonalWitness i j ≠ 0 := by
  intro hzero
  have hentry := congr_fun (congr_fun hzero i) j
  simp [chiSqOffDiagonalWitness, hij, hij.symm] at hentry

/-- An explicit Rayleigh ratio exists in dimension at least two. -/
theorem chiSq_rayleigh_ratio_set_nonempty {n m : ℕ} (hn : 2 ≤ n)
    (κ : WeightFunction) (E : QuantumChannel n m) (σ : CMatrix n) :
    {r : ℝ | ∃ A : CMatrix n, A.IsHermitian ∧ Matrix.trace A = 0 ∧ A ≠ 0 ∧
      r = chiSqForm κ.toFun (E.apply σ) (E.apply A) / chiSqForm κ.toFun σ A}.Nonempty := by
  let i : Fin n := ⟨0, lt_of_lt_of_le (by norm_num) hn⟩
  let j : Fin n := ⟨1, lt_of_lt_of_le (by norm_num) hn⟩
  have hij : i ≠ j := by
    intro heq
    have hval := congrArg Fin.val heq
    norm_num [i, j] at hval
  refine ⟨chiSqForm κ.toFun (E.apply σ) (E.apply (chiSqOffDiagonalWitness i j)) /
    chiSqForm κ.toFun σ (chiSqOffDiagonalWitness i j), ?_⟩
  exact ⟨chiSqOffDiagonalWitness i j, chiSqOffDiagonalWitness_isHermitian i j,
    chiSqOffDiagonalWitness_trace hij, chiSqOffDiagonalWitness_ne_zero hij, rfl⟩

/-- The original state ratio set is nonempty in dimension at least two. -/
theorem chiSq_state_ratio_set_nonempty {n m : ℕ} (hn : 2 ≤ n)
    (κ : WeightFunction) (E : QuantumChannel n m) {σ : CMatrix n}
    (hσ : IsFullRankDensity σ) :
    {r : ℝ | ∃ ρ : CMatrix n, IsDensity ρ ∧ ρ ≠ σ ∧
      r = chiSqForm κ.toFun (E.apply σ) (E.apply (ρ - σ)) /
        chiSqForm κ.toFun σ (ρ - σ)}.Nonempty := by
  rw [chiSq_state_ratio_set_eq_rayleigh κ E hσ]
  exact chiSq_rayleigh_ratio_set_nonempty hn κ E σ

/-- Dimension zero has no nonzero matrix direction, so the Rayleigh coefficient
uses the explicit `sSup ∅ = 0` convention. -/
theorem chiSqRayleighSDPI_zero {m : ℕ} (κ : WeightFunction) (E : QuantumChannel 0 m)
    (σ : CMatrix 0) : chiSqRayleighSDPI κ E σ = 0 := by
  unfold chiSqRayleighSDPI
  have hempty : {r : ℝ | ∃ A : CMatrix 0, A.IsHermitian ∧ Matrix.trace A = 0 ∧ A ≠ 0 ∧
      r = chiSqForm κ.toFun (E.apply σ) (E.apply A) / chiSqForm κ.toFun σ A} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨A, _, _, hne, _⟩
    exact hne (Subsingleton.elim _ _)
  rw [hempty, Real.sSup_empty]

/-- In dimension zero all density-state ratios are absent because every matrix
is equal to the reference matrix. -/
theorem chiSqStateSDPI_zero {m : ℕ} (κ : WeightFunction) (E : QuantumChannel 0 m)
    (σ : CMatrix 0) : chiSqStateSDPI κ E σ = 0 := by
  unfold chiSqStateSDPI
  have hempty : {r : ℝ | ∃ ρ : CMatrix 0, IsDensity ρ ∧ ρ ≠ σ ∧
      r = chiSqForm κ.toFun (E.apply σ) (E.apply (ρ - σ)) /
        chiSqForm κ.toFun σ (ρ - σ)} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨ρ, _, hne, _⟩
    exact hne (Subsingleton.elim _ _)
  rw [hempty, Real.sSup_empty]

/-- Dimension one has no nonzero Hermitian traceless direction. -/
theorem chiSqRayleighSDPI_one {m : ℕ} (κ : WeightFunction) (E : QuantumChannel 1 m)
    (σ : CMatrix 1) : chiSqRayleighSDPI κ E σ = 0 := by
  unfold chiSqRayleighSDPI
  have hempty : {r : ℝ | ∃ A : CMatrix 1, A.IsHermitian ∧ Matrix.trace A = 0 ∧ A ≠ 0 ∧
      r = chiSqForm κ.toFun (E.apply σ) (E.apply A) / chiSqForm κ.toFun σ A} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨A, _, htr, hne, _⟩
    apply hne
    have h00 : A 0 0 = 0 := by simpa [Matrix.trace, Fin.sum_univ_one] using htr
    ext i j
    fin_cases i
    fin_cases j
    exact h00
  rw [hempty, Real.sSup_empty]

/-- In dimension one there is no density state distinct from a given density
state, so the original coefficient is also zero for rectangular outputs. -/
theorem chiSqStateSDPI_one {m : ℕ} (κ : WeightFunction) (E : QuantumChannel 1 m)
    {σ : CMatrix 1} (hσ : IsDensity σ) : chiSqStateSDPI κ E σ = 0 := by
  unfold chiSqStateSDPI
  have hempty: {r : ℝ | ∃ ρ : CMatrix 1, IsDensity ρ ∧ ρ ≠ σ ∧
      r = chiSqForm κ.toFun (E.apply σ) (E.apply (ρ - σ)) /
        chiSqForm κ.toFun σ (ρ - σ)} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨ρ, hρ, hne, _⟩
    apply hne
    have hρ00 : ρ 0 0 = 1 := by simpa [Matrix.trace, Fin.sum_univ_one] using hρ.2
    have hσ00 : σ 0 0 = 1 := by simpa [Matrix.trace, Fin.sum_univ_one] using hσ.2
    ext i j
    fin_cases i
    fin_cases j
    exact hρ00.trans hσ00.symm
  rw [hempty, Real.sSup_empty]

namespace QuantumChannel

/-- The channel action bundled as a complex-linear map. -/
def toLinearMap {n m : ℕ} (E : QuantumChannel n m) : CMatrix n →ₗ[ℂ] CMatrix m where
  toFun := E.apply
  map_add' := E.map_add
  map_smul' := E.map_smul

@[simp] theorem toLinearMap_apply {n m : ℕ} (E : QuantumChannel n m) (A : CMatrix n) :
    E.toLinearMap A = E.apply A := rfl

end QuantumChannel

/-- `Upsilon = Omega_sigma⁻¹ ∘ E.adjoint ∘ Omega_Esigma ∘ E`, bundled as a
complex-linear map on the input matrix algebra. -/
noncomputable def Upsilon {n m : ℕ} (κ : ℝ → ℝ) (E : QuantumChannel n m)
    (σ : CMatrix n) : CMatrix n →ₗ[ℂ] CMatrix n :=
  OmegaInverse κ σ ∘ₗ E.adjoint ∘ₗ Omega κ (E.apply σ) ∘ₗ E.toLinearMap

@[simp] theorem Upsilon_apply {n m : ℕ} (κ : ℝ → ℝ) (E : QuantumChannel n m)
    (σ A : CMatrix n) :
    Upsilon κ E σ A = OmegaInverse κ σ (E.adjoint (Omega κ (E.apply σ) (E.apply A))) := rfl

/-- The real weighted pairing on matrix directions. -/
noncomputable def weightedPair {n : ℕ} (κ : ℝ → ℝ) (σ A B : CMatrix n) : ℝ :=
  (Matrix.trace (Aᴴ * Omega κ σ B)).re

/-- The weighted pairing is symmetric for every real spectral multiplier. -/
theorem weightedPair_comm {n : ℕ} (κ : ℝ → ℝ) {σ : CMatrix n} (hσ : σ.PosDef)
    (A B : CMatrix n) : weightedPair κ σ A B = weightedPair κ σ B A := by
  unfold weightedPair
  rw [Omega_apply_of_posDef _ hσ, Omega_apply_of_posDef _ hσ]
  change (Matrix.trace (Aᴴ * unitaryEntrywise
    (fun i j => κ (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) /
      hσ.isHermitian.eigenvalues j) hσ.isHermitian.eigenvectorUnitary B)).re =
    (Matrix.trace (Bᴴ * unitaryEntrywise
    (fun i j => κ (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) /
      hσ.isHermitian.eigenvalues j) hσ.isHermitian.eigenvectorUnitary A)).re
  have h := unitaryEntrywise_pair_conj
    (fun i j => κ (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) /
      hσ.isHermitian.eigenvalues j) hσ.isHermitian.eigenvectorUnitary A B
  have hre := congrArg Complex.re h
  simpa using hre

/-- The diagonal weighted pairing is exactly the shared `chiSqForm`. -/
theorem weightedPair_self {n : ℕ} (κ : ℝ → ℝ) {σ A : CMatrix n} (hσ : σ.PosDef) :
    weightedPair κ σ A A = chiSqForm κ σ A := by
  unfold weightedPair
  rw [chiSqForm_eq_trace_Omega _ hσ]

/-- The weighted metric is nonnegative on every direction. -/
theorem weightedPair_nonneg {n : ℕ} (κ : WeightFunction) {σ A : CMatrix n}
    (hσ : σ.PosDef) : 0 ≤ weightedPair κ.toFun σ A A := by
  rw [weightedPair_self _ hσ]
  exact chiSqForm_nonneg κ hσ

/-- The weighted metric is strictly positive on every nonzero Hermitian
direction. -/
theorem weightedPair_pos {n : ℕ} (κ : WeightFunction) {σ A : CMatrix n}
    (hσ : σ.PosDef) (hA : A.IsHermitian) (hne : A ≠ 0) :
    0 < weightedPair κ.toFun σ A A := by
  rw [weightedPair_self _ hσ]
  exact chiSqForm_pos κ hσ hA hne

/-- Pairing with the reference direction computes the real part of the trace. -/
theorem weightedPair_sigma {n : ℕ} (κ : WeightFunction) {σ A : CMatrix n}
    (hσ : σ.PosDef) : weightedPair κ.toFun σ σ A = (Matrix.trace A).re := by
  rw [weightedPair_comm _ hσ]
  unfold weightedPair
  rw [Omega_apply_sigma κ hσ, Matrix.mul_one, Matrix.trace_conjTranspose]
  simp

/-- The inverse metric cancels in its own weighted pairing. -/
theorem weightedPair_OmegaInverse {n : ℕ} (κ : WeightFunction) {σ A B : CMatrix n}
    (hσ : σ.PosDef) :
    weightedPair κ.toFun σ A (OmegaInverse κ.toFun σ B) = (Matrix.trace (Aᴴ * B)).re := by
  unfold weightedPair
  rw [Omega_OmegaInverse κ hσ]

/-- Upsilon is the Petz pullback in the weighted pairing. -/
theorem weightedPair_Upsilon {n m : ℕ} (κ : WeightFunction) (E : QuantumChannel n m)
    {σ : CMatrix n} (hσ : σ.PosDef) (A B : CMatrix n) :
    weightedPair κ.toFun σ A (Upsilon κ.toFun E σ B) =
      weightedPair κ.toFun (E.apply σ) (E.apply A) (E.apply B) := by
  rw [weightedPair]
  change (Matrix.trace (Aᴴ * Omega κ.toFun σ
    (OmegaInverse κ.toFun σ (E.adjoint (Omega κ.toFun (E.apply σ) (E.apply B)))))).re = _
  rw [Omega_OmegaInverse κ hσ, ← E.adjoint_hs]
  rfl

/-- Weighted self-adjointness of Upsilon in the form used by the real spectral
theorem. -/
theorem Upsilon_pair_comm {n m : ℕ} (κ : WeightFunction) (E : QuantumChannel n m)
    {σ : CMatrix n} (hσ : σ.PosDef) (hEσ : (E.apply σ).PosDef) (A B : CMatrix n) :
    weightedPair κ.toFun σ A (Upsilon κ.toFun E σ B) =
      weightedPair κ.toFun σ B (Upsilon κ.toFun E σ A) := by
  rw [weightedPair_Upsilon κ E hσ, weightedPair_Upsilon κ E hσ]
  exact weightedPair_comm _ hEσ _ _

/-- Upsilon fixes the reference state; the eigenvalue-one direction is handled
explicitly and is not confused with a traceless eigenvalue. -/
theorem Upsilon_apply_sigma {n m : ℕ} (κ : WeightFunction) (E : QuantumChannel n m)
    {σ : CMatrix n} (hσ : σ.PosDef) (hEσ : (E.apply σ).PosDef) :
    Upsilon κ.toFun E σ σ = σ := by
  calc
    Upsilon κ.toFun E σ σ = OmegaInverse κ.toFun σ
        (E.adjoint (Omega κ.toFun (E.apply σ) (E.apply σ))) := rfl
    _ = OmegaInverse κ.toFun σ 1 := by rw [Omega_apply_sigma κ hEσ, E.adjoint_unital]
    _ = OmegaInverse κ.toFun σ (Omega κ.toFun σ σ) := by rw [Omega_apply_sigma κ hσ]
    _ = σ := OmegaInverse_Omega κ hσ

/-- Upsilon preserves Hermitian directions on the positive-definite regime. -/
theorem Upsilon_isHermitian {n m : ℕ} (κ : WeightFunction) (E : QuantumChannel n m)
    {σ A : CMatrix n} (hσ : σ.PosDef) (hEσ : (E.apply σ).PosDef)
    (hA : A.IsHermitian) : (Upsilon κ.toFun E σ A).IsHermitian := by
  have hEA : (E.apply A).IsHermitian := by
    change (E.apply A)ᴴ = E.apply A
    rw [← E.apply_conjTranspose, hA.eq]
  exact OmegaInverse_isHermitian κ hσ
    (E.adjoint_isHermitian (Omega_isHermitian κ hEσ hEA))

/-- The weighted Upsilon quadratic form is nonnegative. -/
theorem Upsilon_form_nonneg {n m : ℕ} (κ : WeightFunction) (E : QuantumChannel n m)
    {σ : CMatrix n} (hσ : σ.PosDef) (hEσ : (E.apply σ).PosDef) (A : CMatrix n) :
    0 ≤ weightedPair κ.toFun σ A (Upsilon κ.toFun E σ A) := by
  rw [weightedPair_Upsilon κ E hσ, weightedPair_self _ hEσ]
  exact chiSqForm_nonneg κ hEσ

/-- Weighted `Upsilon ≤ I`, using the general chi-square DPI theorem
`chiSqForm_dpi`. -/
theorem Upsilon_form_le {n m : ℕ} (κ : WeightFunction) (E : QuantumChannel n m)
    {σ : CMatrix n} (hσ : σ.PosDef) (hEσ : (E.apply σ).PosDef) (A : CMatrix n) :
    weightedPair κ.toFun σ A (Upsilon κ.toFun E σ A) ≤ chiSqForm κ.toFun σ A := by
  calc
    weightedPair κ.toFun σ A (Upsilon κ.toFun E σ A) =
        chiSqForm κ.toFun (E.apply σ) (E.apply A) := by
      rw [weightedPair_Upsilon κ E hσ, weightedPair_self _ hEσ]
    _ ≤ chiSqForm κ.toFun σ A := chiSqForm_dpi κ E σ hσ hEσ A

private theorem hermitian_trace_eq_zero_iff {n : ℕ} {A : CMatrix n}
    (hA : A.IsHermitian) : Matrix.trace A = 0 ↔ (Matrix.trace A).re = 0 := by
  have hconj := congrArg Matrix.trace hA.eq
  rw [Matrix.trace_conjTranspose] at hconj
  constructor
  · intro h
    rw [h]
    rfl
  · intro hre
    apply Complex.ext
    · exact hre
    · have him := congrArg Complex.im hconj
      simp only [RCLike.star_def, Complex.conj_im] at him
      change (Matrix.trace A).im = 0
      linarith

/-- The weighted traceless condition is exactly orthogonality to the separated
reference direction `σ`. -/
theorem traceless_iff_weightedPair_sigma {n : ℕ} (κ : WeightFunction) {σ A : CMatrix n}
    (hσ : σ.PosDef) (hA : A.IsHermitian) :
    Matrix.trace A = 0 ↔ weightedPair κ.toFun σ σ A = 0 := by
  rw [hermitian_trace_eq_zero_iff hA, weightedPair_sigma κ hσ]

/-- Upsilon preserves ordinary tracelessness, via weighted orthogonality to its
fixed reference direction. -/
theorem Upsilon_traceless {n m : ℕ} (κ : WeightFunction) (E : QuantumChannel n m)
    {σ A : CMatrix n} (hσ : σ.PosDef) (hEσ : (E.apply σ).PosDef)
    (hA : A.IsHermitian) (htr : Matrix.trace A = 0) :
    Matrix.trace (Upsilon κ.toFun E σ A) = 0 := by
  have hUA := Upsilon_isHermitian κ E hσ hEσ hA
  apply (hermitian_trace_eq_zero_iff hUA).mpr
  calc
    (Matrix.trace (Upsilon κ.toFun E σ A)).re =
        weightedPair κ.toFun σ σ (Upsilon κ.toFun E σ A) := (weightedPair_sigma κ hσ).symm
    _ = weightedPair κ.toFun σ A (Upsilon κ.toFun E σ σ) := Upsilon_pair_comm κ E hσ hEσ σ A
    _ = weightedPair κ.toFun σ A σ := by rw [Upsilon_apply_sigma κ E hσ hEσ]
    _ = weightedPair κ.toFun σ σ A := weightedPair_comm _ hσ _ _
    _ = (Matrix.trace A).re := weightedPair_sigma κ hσ
    _ = 0 := (hermitian_trace_eq_zero_iff hA).mp htr

/-- The real submodule of Hermitian traceless matrices. -/
def hermitianTracelessSubmodule (n : ℕ) : Submodule ℝ (CMatrix n) where
  carrier := {A | A.IsHermitian ∧ Matrix.trace A = 0}
  zero_mem' := by simp [Matrix.IsHermitian]
  add_mem' := by
    intro A B hA hB
    exact ⟨hA.1.add hB.1, by rw [Matrix.trace_add, hA.2, hB.2, add_zero]⟩
  smul_mem' := by
    intro r A hA
    refine ⟨?_, ?_⟩
    · change (r • A)ᴴ = r • A
      simp [Matrix.conjTranspose_smul, hA.1.eq]
    · rw [Matrix.trace_smul, hA.2, smul_zero]

/-- The carrier type used for the real weighted spectral theorem. -/
abbrev HermitianTraceless (n : ℕ) : Type _ := hermitianTracelessSubmodule n

/-- The positive-definite real inner-product core induced by `Omega` on
Hermitian traceless matrices. -/
@[instance_reducible] noncomputable def hermitianTracelessInnerCore {n : ℕ} (κ : WeightFunction)
    {σ : CMatrix n} (hσ : σ.PosDef) : InnerProductSpace.Core ℝ (HermitianTraceless n) where
  inner A B := weightedPair κ.toFun σ A B
  conj_inner_symm A B := by
    simpa using weightedPair_comm κ.toFun hσ (B : CMatrix n) (A : CMatrix n)
  re_inner_nonneg A := by
    change 0 ≤ weightedPair κ.toFun σ (A : CMatrix n) A
    rw [weightedPair_self _ hσ]
    exact chiSqForm_nonneg κ hσ
  add_left A B C := by
    simp [weightedPair, Matrix.add_mul, Matrix.trace_add]
  smul_left A B r := by
    simp [weightedPair, Matrix.trace_smul, Complex.real_smul]
  definite A h := by
    change weightedPair κ.toFun σ (A : CMatrix n) A = 0 at h
    rw [weightedPair_self _ hσ] at h
    apply Subtype.ext
    by_contra hne
    have hp := chiSqForm_pos κ hσ A.property.1 hne
    rw [h] at hp
    exact (lt_irrefl 0 hp)

/-- The norm generated by the weighted inner-product core. This is intended for
local instantiation in spectral arguments. -/
@[instance_reducible] noncomputable def hermitianTracelessNormedAddCommGroup {n : ℕ}
    (κ : WeightFunction) {σ : CMatrix n} (hσ : σ.PosDef) :
    NormedAddCommGroup (HermitianTraceless n) := by
  letI : InnerProductSpace.Core ℝ (HermitianTraceless n) := hermitianTracelessInnerCore κ hσ
  exact InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

/-- The weighted real inner-product space on Hermitian traceless matrices. -/
@[instance_reducible] noncomputable def hermitianTracelessInnerProductSpace {n : ℕ}
    (κ : WeightFunction) {σ : CMatrix n} (hσ : σ.PosDef) :
    @InnerProductSpace ℝ (HermitianTraceless n) _
      (hermitianTracelessNormedAddCommGroup κ hσ).toSeminormedAddCommGroup := by
  letI : InnerProductSpace.Core ℝ (HermitianTraceless n) := hermitianTracelessInnerCore κ hσ
  exact InnerProductSpace.ofCore (𝕜 := ℝ)
    (inferInstance : PreInnerProductSpace.Core ℝ (HermitianTraceless n))

/-- Restriction of Upsilon to the real Hermitian traceless submodule. -/
noncomputable def upsilonTraceless {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) {σ : CMatrix n} (hσ : σ.PosDef)
    (hEσ : (E.apply σ).PosDef) : HermitianTraceless n →ₗ[ℝ] HermitianTraceless n where
  toFun A := ⟨Upsilon κ.toFun E σ A,
    Upsilon_isHermitian κ E hσ hEσ A.property.1,
    Upsilon_traceless κ E hσ hEσ A.property.1 A.property.2⟩
  map_add' A B := by
    apply Subtype.ext
    exact (Upsilon κ.toFun E σ).map_add A B
  map_smul' r A := by
    apply Subtype.ext
    change Upsilon κ.toFun E σ (r • (A : CMatrix n)) =
      r • Upsilon κ.toFun E σ A
    simp

/-- Symmetry of the restricted real Upsilon operator relative to the weighted
pairing, without fixing a second norm/module structure in the statement. -/
theorem upsilonTraceless_pair {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) {σ : CMatrix n} (hσ : σ.PosDef)
    (hEσ : (E.apply σ).PosDef) (A B : HermitianTraceless n) :
    weightedPair κ.toFun σ (upsilonTraceless κ E hσ hEσ A) B =
      weightedPair κ.toFun σ A (upsilonTraceless κ E hσ hEσ B) := by
  change weightedPair κ.toFun σ (Upsilon κ.toFun E σ A) B =
    weightedPair κ.toFun σ A (Upsilon κ.toFun E σ B)
  calc
    weightedPair κ.toFun σ (Upsilon κ.toFun E σ A) B =
        weightedPair κ.toFun σ B (Upsilon κ.toFun E σ A) := weightedPair_comm _ hσ _ _
    _ = weightedPair κ.toFun σ A (Upsilon κ.toFun E σ B) :=
      (Upsilon_pair_comm κ E hσ hEσ A B).symm

/-- Real scalar multiplication in the second weighted-pairing argument. -/
theorem weightedPair_smul_right {n : ℕ} (κ : ℝ → ℝ) (σ A B : CMatrix n) (r : ℝ) :
    weightedPair κ σ A (r • B) = r * weightedPair κ σ A B := by
  have hreal : r • B = (r : ℂ) • B := by
    ext i j
    simp [Complex.real_smul]
  unfold weightedPair
  rw [hreal, map_smul, Matrix.mul_smul, Matrix.trace_smul]
  simp

/-- Every nonzero Hermitian traceless eigen-direction of Upsilon has eigenvalue
in `[0,1]`; this quantifies over directions rather than assuming sorted
multiplicity or a globally second eigenvalue. -/
theorem Upsilon_eigenvalue_mem_Icc {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) {σ A : CMatrix n} (hσ : σ.PosDef)
    (hEσ : (E.apply σ).PosDef) (hA : A.IsHermitian) (_htr : Matrix.trace A = 0)
    (hne : A ≠ 0) {η : ℝ} (heig : Upsilon κ.toFun E σ A = η • A) :
    0 ≤ η ∧ η ≤ 1 := by
  have hden : 0 < chiSqForm κ.toFun σ A := chiSqForm_pos κ hσ hA hne
  have heq : chiSqForm κ.toFun (E.apply σ) (E.apply A) = η * chiSqForm κ.toFun σ A := by
    rw [← weightedPair_self _ hEσ, ← weightedPair_Upsilon κ E hσ, heig,
      weightedPair_smul_right, weightedPair_self _ hσ]
  have hnon : 0 ≤ chiSqForm κ.toFun (E.apply σ) (E.apply A) := chiSqForm_nonneg κ hEσ
  have hle := chiSqForm_dpi κ E σ hσ hEσ A
  rw [heq] at hnon hle
  constructor <;> nlinarith

/-- Explicit upper bound for every nonzero Hermitian traceless direction in
terms of the original state-based coefficient. -/
theorem chiSqForm_le_chiSqStateSDPI_mul {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) {σ A : CMatrix n} (hσ : IsFullRankDensity σ)
    (hEσ : (E.apply σ).PosDef) (hA : A.IsHermitian) (htr : Matrix.trace A = 0)
    (hne : A ≠ 0) :
    chiSqForm κ.toFun (E.apply σ) (E.apply A) ≤
      chiSqStateSDPI κ E σ * chiSqForm κ.toFun σ A := by
  have hden := chiSqForm_pos κ hσ.2 hA hne
  have hmem : chiSqForm κ.toFun (E.apply σ) (E.apply A) / chiSqForm κ.toFun σ A ∈
      {r : ℝ | ∃ B : CMatrix n, B.IsHermitian ∧ Matrix.trace B = 0 ∧ B ≠ 0 ∧
        r = chiSqForm κ.toFun (E.apply σ) (E.apply B) / chiSqForm κ.toFun σ B} :=
    ⟨A, hA, htr, hne, rfl⟩
  have hle := le_csSup (chiSq_rayleigh_ratioSet_bddAbove κ E hσ.2 hEσ) hmem
  change chiSqForm κ.toFun (E.apply σ) (E.apply A) / chiSqForm κ.toFun σ A ≤
    chiSqRayleighSDPI κ E σ at hle
  rw [← chiSqStateSDPI_eq_chiSqRayleighSDPI κ E hσ hEσ] at hle
  exact (div_le_iff₀ hden).mp hle

/-- The real Rayleigh supremum over the Hermitian traceless subtype. The empty
index type uses the standard real `iSup`/`sSup` zero convention. -/
noncomputable def chiSqRayleighSup {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) (σ : CMatrix n) : ℝ :=
  ⨆ A : {A : HermitianTraceless n // A ≠ 0},
    chiSqForm κ.toFun (E.apply σ) (E.apply A.1.1) / chiSqForm κ.toFun σ A.1.1

/-- The state coefficient equals the real Hermitian-traceless Rayleigh
supremum; the proof passes through exact ratio sets, not state maximizers. -/
theorem chiSqStateSDPI_eq_rayleighSup {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) {σ : CMatrix n} (hσ : IsFullRankDensity σ)
    (hEσ : (E.apply σ).PosDef) : chiSqStateSDPI κ E σ = chiSqRayleighSup κ E σ := by
  rw [chiSqStateSDPI_eq_chiSqRayleighSDPI κ E hσ hEσ]
  unfold chiSqRayleighSDPI chiSqRayleighSup
  rw [← sSup_range]
  congr 1
  ext r
  constructor
  · rintro ⟨A, hA, htr, hne, rfl⟩
    let X : {A : HermitianTraceless n // A ≠ 0} :=
      ⟨⟨A, hA, htr⟩, by
        intro h
        apply hne
        exact congrArg Subtype.val h⟩
    exact ⟨X, rfl⟩
  · rintro ⟨X, rfl⟩
    refine ⟨X.1.1, X.1.2.1, X.1.2.2, ?_, rfl⟩
    intro h
    apply X.2
    apply Subtype.ext
    exact h

/-- In dimension at least two, the original state SDPI coefficient is attained
by a nonzero Hermitian traceless Upsilon eigen-direction. This is finite-
dimensional spectral attainment, not an assertion of a density-state maximizer. -/
theorem exists_chiSqStateSDPI_eigendirection {n m : ℕ} (hn : 2 ≤ n)
    (κ : WeightFunction) (E : QuantumChannel n m) {σ : CMatrix n}
    (hσ : IsFullRankDensity σ) (hEσ : (E.apply σ).PosDef) :
    ∃ A : CMatrix n, A.IsHermitian ∧ Matrix.trace A = 0 ∧ A ≠ 0 ∧
      Upsilon κ.toFun E σ A = chiSqStateSDPI κ E σ • A ∧
      chiSqForm κ.toFun (E.apply σ) (E.apply A) / chiSqForm κ.toFun σ A =
        chiSqStateSDPI κ E σ := by
  let i : Fin n := ⟨0, lt_of_lt_of_le (by norm_num) hn⟩
  let j : Fin n := ⟨1, lt_of_lt_of_le (by norm_num) hn⟩
  have hij : i ≠ j := by
    intro heq
    have hval := congrArg Fin.val heq
    norm_num [i, j] at hval
  let X : HermitianTraceless n := ⟨chiSqOffDiagonalWitness i j,
    chiSqOffDiagonalWitness_isHermitian i j, chiSqOffDiagonalWitness_trace hij⟩
  have hX : X ≠ 0 := by
    intro h
    exact chiSqOffDiagonalWitness_ne_zero hij (congrArg Subtype.val h)
  let _ : Nontrivial (HermitianTraceless n) := nontrivial_of_ne X 0 hX
  let _ := hermitianTracelessNormedAddCommGroup κ hσ.2
  let _ := hermitianTracelessInnerProductSpace κ hσ.2
  let T : HermitianTraceless n →ₗ[ℝ] HermitianTraceless n :=
    { toFun := fun A => upsilonTraceless κ E hσ.2 hEσ A
      map_add' := by
        intro A B
        apply Subtype.ext
        exact (Upsilon κ.toFun E σ).map_add A B
      map_smul' := by
        intro r A
        apply Subtype.ext
        change Upsilon κ.toFun E σ (r • (A : CMatrix n)) = r • Upsilon κ.toFun E σ A
        simp }
  have hT : T.IsSymmetric := by
    intro A B
    change weightedPair κ.toFun σ (Upsilon κ.toFun E σ A) B =
      weightedPair κ.toFun σ A (Upsilon κ.toFun E σ B)
    exact upsilonTraceless_pair κ E hσ.2 hEσ A B
  obtain ⟨V, hV⟩ := hT.hasEigenvalue_iSup_of_finiteDimensional.exists_hasEigenvector
  have hsup : (⨆ A : {A : HermitianTraceless n // A ≠ 0},
      RCLike.re (inner ℝ (T A.1) A.1) / ‖(A.1 : HermitianTraceless n)‖ ^ 2) =
      chiSqStateSDPI κ E σ := by
    rw [chiSqStateSDPI_eq_rayleighSup κ E hσ hEσ]
    unfold chiSqRayleighSup
    apply iSup_congr
    intro A
    have hnum : RCLike.re (inner ℝ (T A.1) A.1) =
        chiSqForm κ.toFun (E.apply σ) (E.apply A.1.1) := by
      change weightedPair κ.toFun σ (Upsilon κ.toFun E σ A.1.1) A.1.1 = _
      calc
        weightedPair κ.toFun σ (Upsilon κ.toFun E σ A.1.1) A.1.1 =
            weightedPair κ.toFun σ A.1.1 (Upsilon κ.toFun E σ A.1.1) :=
          weightedPair_comm _ hσ.2 _ _
        _ = weightedPair κ.toFun (E.apply σ) (E.apply A.1.1) (E.apply A.1.1) :=
          weightedPair_Upsilon κ E hσ.2 _ _
        _ = _ := weightedPair_self _ hEσ
    have hden : ‖(A.1 : HermitianTraceless n)‖ ^ 2 = chiSqForm κ.toFun σ A.1.1 := by
      rw [← real_inner_self_eq_norm_sq]
      change weightedPair κ.toFun σ A.1.1 A.1.1 = _
      exact weightedPair_self _ hσ.2
    rw [hnum, hden]
  rw [hsup] at hV
  have hVne : (V : CMatrix n) ≠ 0 := by
    intro h
    exact hV.2 (Subtype.ext h)
  have hU : Upsilon κ.toFun E σ V = chiSqStateSDPI κ E σ • (V : CMatrix n) := by
    have h := congrArg (fun A : HermitianTraceless n => (A : CMatrix n)) hV.apply_eq_smul
    exact h
  have hpairpos : 0 < weightedPair κ.toFun σ (V : CMatrix n) V := by
    rw [weightedPair_self _ hσ.2]
    exact chiSqForm_pos κ hσ.2 V.property.1 hVne
  refine ⟨V, V.property.1, V.property.2, hVne, hU, ?_⟩
  rw [← weightedPair_self _ hEσ, ← weightedPair_Upsilon κ E hσ.2,
    ← weightedPair_self _ hσ.2, hU, weightedPair_smul_right]
  exact mul_div_cancel_right₀ _ hpairpos.ne'

end

end Tensorization
