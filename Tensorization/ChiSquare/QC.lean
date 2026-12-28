module

public import Tensorization.ChiSquare.Recovery
public import Mathlib.LinearAlgebra.Matrix.Basis

@[expose] public section

namespace Tensorization

noncomputable section

open scoped ComplexOrder MatrixOrder Matrix

/-- Orthonormality of output vectors in the standard complex inner product,
written explicitly as finite sums. -/
def IsOrthonormalOutput {m : ℕ} (ψ : Fin m → Fin m → ℂ) : Prop :=
  ∀ i j, ∑ k, (starRingEnd ℂ) (ψ i k) * ψ j k = if i = j then 1 else 0

/-- The pure state `|ψ⟩⟨ψ|`. -/
def qcPureState {m : ℕ} (ψ : Fin m → ℂ) : CMatrix m :=
  Matrix.vecMulVec ψ (star ψ)

/-- A faithful finite quantum-classical representation of an existing Kraus
channel. Zero POVM effects are allowed. -/
structure QCRepresentation {n m : ℕ} (E : QuantumChannel n m) where
  effects : Fin m → CMatrix n
  vectors : Fin m → Fin m → ℂ
  effects_posSemidef : ∀ j, (effects j).PosSemidef
  effects_sum : ∑ j, effects j = 1
  vectors_orthonormal : IsOrthonormalOutput vectors
  apply_eq : ∀ A, E.apply A =
    ∑ j, Matrix.trace (effects j * A) • qcPureState (vectors j)

/-- A channel is quantum-classical when it has the paper's POVM/pure-output
representation. -/
def IsQuantumClassical {n m : ℕ} (E : QuantumChannel n m) : Prop :=
  Nonempty (QCRepresentation E)

/-- The unitary matrix whose columns are the output vectors. -/
def qcBasisMatrix {m : ℕ} (ψ : Fin m → Fin m → ℂ) : CMatrix m :=
  Matrix.of fun i j => ψ j i

private theorem qcBasis_conjTranspose_mul {m : ℕ} {ψ : Fin m → Fin m → ℂ}
    (hψ : IsOrthonormalOutput ψ) : (qcBasisMatrix ψ)ᴴ * qcBasisMatrix ψ = 1 := by
  ext i j
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, qcBasisMatrix,
    Matrix.of_apply, RCLike.star_def, Matrix.one_apply] using hψ i j

/-- The output orthonormal family bundles as a unitary. -/
def qcUnitary {m : ℕ} {ψ : Fin m → Fin m → ℂ}
    (hψ : IsOrthonormalOutput ψ) : unitary (CMatrix m) where
  val := qcBasisMatrix ψ
  property := by
    rw [Unitary.mem_iff]
    have hleft := qcBasis_conjTranspose_mul hψ
    exact ⟨hleft, mul_eq_one_comm.mp hleft⟩

private theorem qcBasis_conjTranspose_mulVec {m : ℕ} {ψ : Fin m → Fin m → ℂ}
    (hψ : IsOrthonormalOutput ψ) (j : Fin m) :
    (qcBasisMatrix ψ)ᴴ *ᵥ ψ j = Pi.single j 1 := by
  ext i
  simpa only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, qcBasisMatrix,
    Matrix.of_apply, RCLike.star_def, Pi.single_apply] using hψ i j

private theorem qcBasis_vecMul {m : ℕ} {ψ : Fin m → Fin m → ℂ}
    (hψ : IsOrthonormalOutput ψ) (j : Fin m) :
    (star (ψ j)) ᵥ* qcBasisMatrix ψ = Pi.single j 1 := by
  ext i
  simpa only [Matrix.vecMul, dotProduct, qcBasisMatrix, Matrix.of_apply,
    Pi.star_apply, RCLike.star_def, Pi.single_apply, eq_comm] using hψ j i

private theorem qcUnitary_pureState {m : ℕ} {ψ : Fin m → Fin m → ℂ}
    (hψ : IsOrthonormalOutput ψ) (j : Fin m) :
    star (qcUnitary hψ : CMatrix m) * qcPureState (ψ j) * (qcUnitary hψ : CMatrix m) =
      Matrix.single j j 1 := by
  change (qcBasisMatrix ψ)ᴴ * Matrix.vecMulVec (ψ j) (star (ψ j)) * qcBasisMatrix ψ = _
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, qcBasis_conjTranspose_mulVec hψ,
    qcBasis_vecMul hψ, ← Matrix.single_eq_single_vecMulVec_single]

namespace QCRepresentation

/-- Every QC output is diagonal in the supplied orthonormal output basis. -/
theorem output_diagonal {n m : ℕ} {E : QuantumChannel n m} (R : QCRepresentation E)
    (A : CMatrix n) :
    star (qcUnitary R.vectors_orthonormal : CMatrix m) * E.apply A *
        (qcUnitary R.vectors_orthonormal : CMatrix m) =
      Matrix.diagonal (fun j => Matrix.trace (R.effects j * A)) := by
  rw [R.apply_eq]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    qcUnitary_pureState]
  simpa using Matrix.sum_single_eq_diagonal
    (fun j => Matrix.trace (R.effects j * A))

/-- Outcome probability as a real number. -/
def probability {n m : ℕ} {E : QuantumChannel n m} (R : QCRepresentation E)
    (σ : CMatrix n) (j : Fin m) : ℝ :=
  (Matrix.trace (R.effects j * σ)).re

/-- Full-rank output forces every outcome probability to be a positive real,
including outcomes whose effect was allowed to be zero in the representation. -/
theorem probability_pos {n m : ℕ} {E : QuantumChannel n m} (R : QCRepresentation E)
    {σ : CMatrix n} (hEσ : (E.apply σ).PosDef) (j : Fin m) : 0 < R.probability σ j := by
  have hpos : (star (qcUnitary R.vectors_orthonormal : CMatrix m) * E.apply σ *
      (qcUnitary R.vectors_orthonormal : CMatrix m)).PosDef :=
    (Matrix.IsUnit.posDef_star_left_conjugate_iff
      (Unitary.isUnit_coe (U := qcUnitary R.vectors_orthonormal))).mpr hEσ
  rw [R.output_diagonal] at hpos
  have hp : 0 < Matrix.trace (R.effects j * σ) := Matrix.posDef_diagonal_iff.mp hpos j
  exact (RCLike.pos_iff.mp hp).1

/-- The complex outcome trace is the embedding of its real probability. -/
theorem probability_eq {n m : ℕ} {E : QuantumChannel n m} (R : QCRepresentation E)
    {σ : CMatrix n} (hEσ : (E.apply σ).PosDef) (j : Fin m) :
    Matrix.trace (R.effects j * σ) = (R.probability σ j : ℂ) := by
  have hpos : (star (qcUnitary R.vectors_orthonormal : CMatrix m) * E.apply σ *
      (qcUnitary R.vectors_orthonormal : CMatrix m)).PosDef :=
    (Matrix.IsUnit.posDef_star_left_conjugate_iff
      (Unitary.isUnit_coe (U := qcUnitary R.vectors_orthonormal))).mpr hEσ
  rw [R.output_diagonal] at hpos
  have hp : 0 < Matrix.trace (R.effects j * σ) := Matrix.posDef_diagonal_iff.mp hpos j
  apply Complex.ext
  · rfl
  · exact (RCLike.pos_iff.mp hp).2

/-- Nonzero effects follow from full-rank output; this is not an additional
hypothesis of the QC representation. -/
theorem effect_ne_zero {n m : ℕ} {E : QuantumChannel n m} (R : QCRepresentation E)
    {σ : CMatrix n} (hEσ : (E.apply σ).PosDef) (j : Fin m) : R.effects j ≠ 0 := by
  intro hzero
  have hp := R.probability_pos hEσ j
  simp [probability, hzero] at hp

end QCRepresentation

/-- Evaluate the weighted form in any unitary diagonalization of its reference
matrix. This is the basis-invariance bridge used for QC outputs. -/
theorem chiSqForm_eq_sum_of_diagonalization {m : ℕ} (κ : ℝ → ℝ) {σ A : CMatrix m}
    (hσ : σ.PosDef) (U : unitary (CMatrix m)) (d : Fin m → ℝ)
    (hU : star (U : CMatrix m) * σ * U = Matrix.diagonal (fun i => (d i : ℂ))) :
    chiSqForm κ σ A = ∑ i, ∑ j, κ (d i / d j) *
      Complex.normSq (((star U : CMatrix m) * A * U) i j) / d j := by
  rw [chiSqForm_eq_trace_Omega _ hσ, Omega_apply_of_posDef κ hσ,
    spectralOmega_eq_of_diagonalization κ hσ U d hU, unitaryEntrywise_trace_pair]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Complex.conj_re]
  simp [Complex.normSq_apply]
  ring

namespace QCRepresentation

/-- The QC output quadratic form is independent of κ, with every denominator
proved positive from the full-rank output. -/
theorem output_form {n m : ℕ} {E : QuantumChannel n m} (R : QCRepresentation E)
    (κ : WeightFunction) {σ A : CMatrix n} (hEσ : (E.apply σ).PosDef) :
    chiSqForm κ.toFun (E.apply σ) (E.apply A) =
      ∑ j, Complex.normSq (Matrix.trace (R.effects j * A)) / R.probability σ j := by
  classical
  let U := qcUnitary R.vectors_orthonormal
  let p : Fin m → ℝ := R.probability σ
  let q : Fin m → ℂ := fun j => Matrix.trace (R.effects j * A)
  have hdiag : star (U : CMatrix m) * E.apply σ * U =
      Matrix.diagonal (fun j => (p j : ℂ)) := by
    change star (qcUnitary R.vectors_orthonormal : CMatrix m) * E.apply σ *
      (qcUnitary R.vectors_orthonormal : CMatrix m) = _
    rw [R.output_diagonal]
    congr 1
    funext j
    exact R.probability_eq hEσ j
  have hA : star (U : CMatrix m) * E.apply A * U =
      Matrix.diagonal (fun j => q j) := R.output_diagonal A
  rw [chiSqForm_eq_sum_of_diagonalization κ.toFun hEσ U p hdiag, hA]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · have hp : p i ≠ 0 := (R.probability_pos hEσ i).ne'
    simp [p, q, div_self hp, κ.normalized]
  · intro j _ hji
    have hij : i ≠ j := Ne.symm hji
    simp [Matrix.diagonal, hij]
  · simp

/-- κ-independence of the QC output form as a standalone statement. -/
theorem output_form_independent {n m : ℕ} {E : QuantumChannel n m}
    (R : QCRepresentation E) (κ ν : WeightFunction) {σ A : CMatrix n}
    (hEσ : (E.apply σ).PosDef) :
    chiSqForm κ.toFun (E.apply σ) (E.apply A) =
      chiSqForm ν.toFun (E.apply σ) (E.apply A) := by
  rw [R.output_form κ hEσ, R.output_form ν hEσ]

end QCRepresentation

/-- Increasing the weight pointwise increases the input spectral denominator. -/
theorem chiSqForm_half_le_of_pointwise {n : ℕ} (κ : WeightFunction)
    (hκ : ∀ {x : ℝ}, 0 < x → kappaHalf x ≤ κ.toFun x) {σ A : CMatrix n}
    (hσ : σ.PosDef) : chiSqForm kappaHalf σ A ≤ chiSqForm κ.toFun σ A := by
  rw [chiSqForm_eq_spectral _ hσ, chiSqForm_eq_spectral _ hσ]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (hκ (div_pos (hσ.eigenvalues_pos i) (hσ.eigenvalues_pos j)))
      (Complex.normSq_nonneg _)) (hσ.eigenvalues_pos j).le

namespace QCRepresentation

/-- Pointwise Hermitian-traceless Rayleigh monotonicity for QC channels; the
larger κ is on the left. -/
theorem rayleigh_ratio_le_half {n m : ℕ} {E : QuantumChannel n m}
    (R : QCRepresentation E) (κ : WeightFunction)
    (hκ : ∀ {x : ℝ}, 0 < x → kappaHalf x ≤ κ.toFun x)
    {σ A : CMatrix n} (hσ : IsFullRankDensity σ) (hEσ : (E.apply σ).PosDef)
    (hA : A.IsHermitian) (_htr : Matrix.trace A = 0) (hne : A ≠ 0) :
    chiSqForm κ.toFun (E.apply σ) (E.apply A) / chiSqForm κ.toFun σ A ≤
      chiSqForm kappaHalf (E.apply σ) (E.apply A) / chiSqForm kappaHalf σ A := by
  have hnum : chiSqForm κ.toFun (E.apply σ) (E.apply A) =
      chiSqForm kappaHalf (E.apply σ) (E.apply A) := by
    simpa only [kappaHalfWeight_toFun] using R.output_form_independent κ kappaHalfWeight hEσ
  have hDhalf : 0 < chiSqForm kappaHalf σ A := chiSqForm_pos kappaHalfWeight hσ.2 hA hne
  have hDκ : 0 < chiSqForm κ.toFun σ A := chiSqForm_pos κ hσ.2 hA hne
  have hN : 0 ≤ chiSqForm kappaHalf (E.apply σ) (E.apply A) :=
    chiSqForm_nonneg kappaHalfWeight hEσ
  have hden := chiSqForm_half_le_of_pointwise κ hκ hσ.2 (A := A)
  rw [hnum, div_le_div_iff₀ hDκ hDhalf]
  exact mul_le_mul_of_nonneg_left hden hN

/-- Monotonicity of the original state-based coefficient for QC channels. The
empty zero/one-dimensional ratio sets are handled by the `sSup ∅ = 0` rule. -/
theorem stateSDPI_le_half {n m : ℕ} {E : QuantumChannel n m}
    (R : QCRepresentation E) (κ : WeightFunction)
    (hκ : ∀ {x : ℝ}, 0 < x → kappaHalf x ≤ κ.toFun x)
    {σ : CMatrix n} (hσ : IsFullRankDensity σ) (hEσ : (E.apply σ).PosDef) :
    chiSqStateSDPI κ E σ ≤ chiSqStateSDPI kappaHalfWeight E σ := by
  rw [chiSqStateSDPI_eq_chiSqRayleighSDPI κ E hσ hEσ,
    chiSqStateSDPI_eq_chiSqRayleighSDPI kappaHalfWeight E hσ hEσ]
  unfold chiSqRayleighSDPI
  by_cases hne : {r : ℝ | ∃ A : CMatrix n, A.IsHermitian ∧ Matrix.trace A = 0 ∧ A ≠ 0 ∧
      r = chiSqForm κ.toFun (E.apply σ) (E.apply A) / chiSqForm κ.toFun σ A}.Nonempty
  · apply csSup_le hne
    rintro r ⟨A, hA, htr, hAne, rfl⟩
    exact (R.rayleigh_ratio_le_half κ hκ hσ hEσ hA htr hAne).trans
      (le_csSup (chiSq_rayleigh_ratioSet_bddAbove kappaHalfWeight E hσ.2 hEσ)
        ⟨A, hA, htr, hAne, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact chiSqRayleighSDPI_nonneg kappaHalfWeight E hσ.2 hEσ

end QCRepresentation

/-- State-coefficient monotonicity using only the faithful QC predicate. -/
theorem chiSquareStateSDPI_QC_le_half {n m : ℕ} {E : QuantumChannel n m}
    (κ : WeightFunction) (hQC : IsQuantumClassical E)
    (hκ : ∀ {x : ℝ}, 0 < x → kappaHalf x ≤ κ.toFun x)
    {σ : CMatrix n} (hσ : IsFullRankDensity σ) (hEσ : (E.apply σ).PosDef) :
    chiSqStateSDPI κ E σ ≤ chiSqStateSDPI kappaHalfWeight E σ := by
  obtain ⟨R⟩ := hQC
  exact R.stateSDPI_le_half κ hκ hσ hEσ

theorem tensorMatrix_sum_left {ι : Type*} {n₁ n₂ : ℕ} (s : Finset ι)
    (f : ι → CMatrix n₁) (B : CMatrix n₂) :
    tensorMatrix (∑ i ∈ s, f i) B = ∑ i ∈ s, tensorMatrix (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih, tensorMatrix_add_left]

theorem tensorMatrix_sum_right {ι : Type*} {n₁ n₂ : ℕ} (A : CMatrix n₁)
    (s : Finset ι) (f : ι → CMatrix n₂) :
    tensorMatrix A (∑ i ∈ s, f i) = ∑ i ∈ s, tensorMatrix A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih, tensorMatrix_add_right]

/-- Product output vectors under the existing flattened-product reindexing. -/
def tensorOutputVector {m₁ m₂ : ℕ} (ψ : Fin m₁ → Fin m₁ → ℂ)
    (φ : Fin m₂ → Fin m₂ → ℂ) (j : Fin (m₁ * m₂)) : Fin (m₁ * m₂) → ℂ :=
  fun k => ψ ((tensorFinEquiv m₁ m₂) j).1 ((tensorFinEquiv m₁ m₂) k).1 *
    φ ((tensorFinEquiv m₁ m₂) j).2 ((tensorFinEquiv m₁ m₂) k).2

theorem tensorOutputVector_orthonormal {m₁ m₂ : ℕ}
    {ψ : Fin m₁ → Fin m₁ → ℂ} {φ : Fin m₂ → Fin m₂ → ℂ}
    (hψ : IsOrthonormalOutput ψ) (hφ : IsOrthonormalOutput φ) :
    IsOrthonormalOutput (tensorOutputVector ψ φ) := by
  intro i j
  let e := tensorFinEquiv m₁ m₂
  calc
    ∑ k, (starRingEnd ℂ) (tensorOutputVector ψ φ i k) * tensorOutputVector ψ φ j k =
        ∑ p : Fin m₁ × Fin m₂,
          (starRingEnd ℂ) (ψ (e i).1 p.1 * φ (e i).2 p.2) *
            (ψ (e j).1 p.1 * φ (e j).2 p.2) :=
      e.sum_comp (fun p : Fin m₁ × Fin m₂ =>
        (starRingEnd ℂ) (ψ (e i).1 p.1 * φ (e i).2 p.2) *
          (ψ (e j).1 p.1 * φ (e j).2 p.2))
    _ = ∑ a, ∑ b,
        ((starRingEnd ℂ) (ψ (e i).1 a) * ψ (e j).1 a) *
          ((starRingEnd ℂ) (φ (e i).2 b) * φ (e j).2 b) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp only [map_mul]
      ring
    _ = (∑ a, (starRingEnd ℂ) (ψ (e i).1 a) * ψ (e j).1 a) *
        (∑ b, (starRingEnd ℂ) (φ (e i).2 b) * φ (e j).2 b) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
    _ = (if (e i).1 = (e j).1 then 1 else 0) *
        (if (e i).2 = (e j).2 then 1 else 0) := by rw [hψ, hφ]
    _ = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst j
        simp
      · have hpairs : e i ≠ e j := fun h => hij (e.injective h)
        by_cases h₁ : (e i).1 = (e j).1 <;> by_cases h₂ : (e i).2 = (e j).2
        · exact (hpairs (Prod.ext h₁ h₂)).elim
        · simp [hij, h₁, h₂]
        · simp [hij, h₁, h₂]
        · simp [hij, h₁, h₂]

theorem qcPureState_tensor {m₁ m₂ : ℕ}
    (ψ : Fin m₁ → Fin m₁ → ℂ) (φ : Fin m₂ → Fin m₂ → ℂ) (j : Fin (m₁ * m₂)) :
    qcPureState (tensorOutputVector ψ φ j) =
      tensorMatrix (qcPureState (ψ ((tensorFinEquiv m₁ m₂) j).1))
        (qcPureState (φ ((tensorFinEquiv m₁ m₂) j).2)) := by
  ext a b
  simp only [qcPureState, Matrix.vecMulVec_apply, tensorOutputVector,
    tensorMatrix_apply, Pi.star_apply, RCLike.star_def, map_mul]
  ring

namespace QCRepresentation

/-- The actual Kraus tensor channel has the product POVM/pure-state QC
representation; no general-κ Upsilon tensor law is used. -/
def tensor {n₁ m₁ n₂ m₂ : ℕ} {E₁ : QuantumChannel n₁ m₁} {E₂ : QuantumChannel n₂ m₂}
    (R₁ : QCRepresentation E₁) (R₂ : QCRepresentation E₂) :
    QCRepresentation (E₁.tensor E₂) where
  effects := fun j => tensorMatrix
    (R₁.effects ((tensorFinEquiv m₁ m₂) j).1)
    (R₂.effects ((tensorFinEquiv m₁ m₂) j).2)
  vectors := tensorOutputVector R₁.vectors R₂.vectors
  effects_posSemidef := fun j => tensorMatrix_posSemidef
    (R₁.effects_posSemidef _) (R₂.effects_posSemidef _)
  effects_sum := by
    let e := tensorFinEquiv m₁ m₂
    calc
      ∑ j, tensorMatrix (R₁.effects (e j).1) (R₂.effects (e j).2) =
          ∑ ij : Fin m₁ × Fin m₂, tensorMatrix (R₁.effects ij.1) (R₂.effects ij.2) :=
        e.sum_comp (fun ij : Fin m₁ × Fin m₂ =>
          tensorMatrix (R₁.effects ij.1) (R₂.effects ij.2))
      _ = ∑ i, ∑ j, tensorMatrix (R₁.effects i) (R₂.effects j) := Fintype.sum_prod_type _
      _ = ∑ i, tensorMatrix (R₁.effects i) (∑ j, R₂.effects j) := by
        apply Finset.sum_congr rfl
        intro i _
        symm
        simpa using tensorMatrix_sum_right (R₁.effects i) Finset.univ
          (fun j => R₂.effects j)
      _ = tensorMatrix (∑ i, R₁.effects i) (∑ j, R₂.effects j) := by
        symm
        simpa using tensorMatrix_sum_left Finset.univ (fun i => R₁.effects i)
          (∑ j, R₂.effects j)
      _ = 1 := by rw [R₁.effects_sum, R₂.effects_sum, tensorMatrix_one]
  vectors_orthonormal := tensorOutputVector_orthonormal
    R₁.vectors_orthonormal R₂.vectors_orthonormal
  apply_eq := by
    intro C
    obtain ⟨X, rfl⟩ := (tensorMatrixLinearEquiv n₁ n₂).surjective C
    induction X using TensorProduct.inductionOn with
    | add X Y hX hY =>
        simp only [map_add, QuantumChannel.map_add, Matrix.mul_add, Matrix.trace_add,
          add_smul, Finset.sum_add_distrib]
        rw [hX, hY]
    | tmul A B =>
        simp only [tensorMatrixLinearEquiv_tmul, QuantumChannel.apply_tensor]
        let eout := tensorFinEquiv m₁ m₂
        calc
          tensorMatrix (E₁.apply A) (E₂.apply B) =
              tensorMatrix (∑ i, Matrix.trace (R₁.effects i * A) • qcPureState (R₁.vectors i))
                (∑ j, Matrix.trace (R₂.effects j * B) • qcPureState (R₂.vectors j)) := by
            rw [R₁.apply_eq, R₂.apply_eq]
          _ = ∑ i, ∑ j, tensorMatrix
              (Matrix.trace (R₁.effects i * A) • qcPureState (R₁.vectors i))
              (Matrix.trace (R₂.effects j * B) • qcPureState (R₂.vectors j)) := by
            rw [show (∑ i, Matrix.trace (R₁.effects i * A) • qcPureState (R₁.vectors i)) =
                ∑ i ∈ Finset.univ, Matrix.trace (R₁.effects i * A) • qcPureState (R₁.vectors i)
              from rfl]
            rw [tensorMatrix_sum_left]
            apply Finset.sum_congr rfl
            intro i _
            simpa using tensorMatrix_sum_right
              (Matrix.trace (R₁.effects i * A) • qcPureState (R₁.vectors i)) Finset.univ
              (fun j => Matrix.trace (R₂.effects j * B) • qcPureState (R₂.vectors j))
          _ = ∑ ij : Fin m₁ × Fin m₂, tensorMatrix
              (Matrix.trace (R₁.effects ij.1 * A) • qcPureState (R₁.vectors ij.1))
              (Matrix.trace (R₂.effects ij.2 * B) • qcPureState (R₂.vectors ij.2)) :=
            (Fintype.sum_prod_type (fun ij : Fin m₁ × Fin m₂ => tensorMatrix
              (Matrix.trace (R₁.effects ij.1 * A) • qcPureState (R₁.vectors ij.1))
              (Matrix.trace (R₂.effects ij.2 * B) • qcPureState (R₂.vectors ij.2)))).symm
          _ = ∑ j : Fin (m₁ * m₂),
              Matrix.trace (tensorMatrix (R₁.effects (eout j).1) (R₂.effects (eout j).2) *
                tensorMatrix A B) • qcPureState (tensorOutputVector R₁.vectors R₂.vectors j) := by
            rw [← eout.sum_comp (fun ij : Fin m₁ × Fin m₂ => tensorMatrix
              (Matrix.trace (R₁.effects ij.1 * A) • qcPureState (R₁.vectors ij.1))
              (Matrix.trace (R₂.effects ij.2 * B) • qcPureState (R₂.vectors ij.2)))]
            apply Finset.sum_congr rfl
            intro j _
            rw [tensorMatrix_mul, tensorMatrix_trace, qcPureState_tensor,
              tensorMatrix_smul_left, tensorMatrix_smul_right, smul_smul]

end QCRepresentation

/-- Predicate-level closure is an immediate consequence of the explicit tensor
representation of `E₁.tensor E₂`. -/
theorem IsQuantumClassical.tensor {n₁ m₁ n₂ m₂ : ℕ}
    {E₁ : QuantumChannel n₁ m₁} {E₂ : QuantumChannel n₂ m₂}
    (h₁ : IsQuantumClassical E₁) (h₂ : IsQuantumClassical E₂) :
    IsQuantumClassical (E₁.tensor E₂) := by
  obtain ⟨R₁⟩ := h₁
  obtain ⟨R₂⟩ := h₂
  exact ⟨R₁.tensor R₂⟩

end

end Tensorization
