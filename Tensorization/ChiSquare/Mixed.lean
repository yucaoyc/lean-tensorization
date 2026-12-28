module

public import Tensorization.ChiSquare.QC

@[expose] public section

namespace Tensorization

noncomputable section

open scoped ComplexOrder MatrixOrder Matrix Kronecker InnerProductSpace

/-- On a direction supported only in the second tensor factor, general-weight
`Upsilon` reduces to the second local operator, as used in the mixed-direction
argument of `thm::chisq_tensorize` in arXiv:1904.06562. -/
theorem Upsilon_tensor_right {n₁ m₁ n₂ m₂ : ℕ} (κ : WeightFunction)
    (E₁ : QuantumChannel n₁ m₁) (E₂ : QuantumChannel n₂ m₂)
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    (hEσ₁ : (E₁.apply σ₁).PosDef) (hEσ₂ : (E₂.apply σ₂).PosDef)
    (A : CMatrix n₂) :
    Upsilon κ.toFun (E₁.tensor E₂) (tensorMatrix σ₁ σ₂) (tensorMatrix σ₁ A) =
      tensorMatrix σ₁ (Upsilon κ.toFun E₂ σ₂ A) := by
  simp only [Upsilon_apply, QuantumChannel.apply_tensor]
  rw [Omega_tensor_right κ.toFun hEσ₁ hEσ₂, QuantumChannel.adjoint_tensor,
    E₁.adjoint_unital]
  let X := E₂.adjoint (Omega κ.toFun (E₂.apply σ₂) (E₂.apply A))
  calc
    OmegaInverse κ.toFun (tensorMatrix σ₁ σ₂) (tensorMatrix 1 X) =
        OmegaInverse κ.toFun (tensorMatrix σ₁ σ₂)
          (Omega κ.toFun (tensorMatrix σ₁ σ₂)
            (tensorMatrix σ₁ (OmegaInverse κ.toFun σ₂ X))) := by
      rw [Omega_tensor_right κ.toFun hσ₁ hσ₂, Omega_OmegaInverse κ hσ₂]
    _ = tensorMatrix σ₁ (OmegaInverse κ.toFun σ₂ X) :=
      OmegaInverse_Omega κ (tensorMatrix_posDef hσ₁ hσ₂)

/-- Symmetric partial `Upsilon` identity for a direction supported only in the
first tensor factor. No full general-weight tensor law is asserted. -/
theorem Upsilon_tensor_left {n₁ m₁ n₂ m₂ : ℕ} (κ : WeightFunction)
    (E₁ : QuantumChannel n₁ m₁) (E₂ : QuantumChannel n₂ m₂)
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    (hEσ₁ : (E₁.apply σ₁).PosDef) (hEσ₂ : (E₂.apply σ₂).PosDef)
    (A : CMatrix n₁) :
    Upsilon κ.toFun (E₁.tensor E₂) (tensorMatrix σ₁ σ₂) (tensorMatrix A σ₂) =
      tensorMatrix (Upsilon κ.toFun E₁ σ₁ A) σ₂ := by
  simp only [Upsilon_apply, QuantumChannel.apply_tensor]
  rw [Omega_tensor_left κ.toFun hEσ₁ hEσ₂, QuantumChannel.adjoint_tensor,
    E₂.adjoint_unital]
  let X := E₁.adjoint (Omega κ.toFun (E₁.apply σ₁) (E₁.apply A))
  calc
    OmegaInverse κ.toFun (tensorMatrix σ₁ σ₂) (tensorMatrix X 1) =
        OmegaInverse κ.toFun (tensorMatrix σ₁ σ₂)
          (Omega κ.toFun (tensorMatrix σ₁ σ₂)
            (tensorMatrix (OmegaInverse κ.toFun σ₁ X) σ₂)) := by
      rw [Omega_tensor_left κ.toFun hσ₁ hσ₂, Omega_OmegaInverse κ hσ₁]
    _ = tensorMatrix (OmegaInverse κ.toFun σ₁ X) σ₂ :=
      OmegaInverse_Omega κ (tensorMatrix_posDef hσ₁ hσ₂)

namespace SeparatedUpsilonBasis

/-- The first separated single-system direction obtained from the full tensor
basis expansion of `A`. -/
noncomputable def leftDirection {n₁ m₁ n₂ m₂ : ℕ}
    {E₁ : QuantumChannel n₁ m₁} {E₂ : QuantumChannel n₂ m₂}
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (b₁ : SeparatedUpsilonBasis kappaHalfWeight E₁ σ₁)
    (b₂ : SeparatedUpsilonBasis kappaHalfWeight E₂ σ₂)
    (A : CMatrix (n₁ * n₂)) : CMatrix n₁ :=
  ∑ i : Fin b₁.dimension,
    weightedPair kappaHalf (tensorMatrix σ₁ σ₂)
      (b₁.tensorBasis b₂ (Sum.inr i, Sum.inl ())) A • b₁.basis (Sum.inr i)

/-- The second separated single-system direction obtained from the full tensor
basis expansion of `A`. -/
noncomputable def rightDirection {n₁ m₁ n₂ m₂ : ℕ}
    {E₁ : QuantumChannel n₁ m₁} {E₂ : QuantumChannel n₂ m₂}
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (b₁ : SeparatedUpsilonBasis kappaHalfWeight E₁ σ₁)
    (b₂ : SeparatedUpsilonBasis kappaHalfWeight E₂ σ₂)
    (A : CMatrix (n₁ * n₂)) : CMatrix n₂ :=
  ∑ j : Fin b₂.dimension,
    weightedPair kappaHalf (tensorMatrix σ₁ σ₂)
      (b₁.tensorBasis b₂ (Sum.inl (), Sum.inr j)) A • b₂.basis (Sum.inr j)

/-- The traceless/traceless spectral sector of a global matrix direction. -/
noncomputable def mixedPart {n₁ m₁ n₂ m₂ : ℕ}
    {E₁ : QuantumChannel n₁ m₁} {E₂ : QuantumChannel n₂ m₂}
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (b₁ : SeparatedUpsilonBasis kappaHalfWeight E₁ σ₁)
    (b₂ : SeparatedUpsilonBasis kappaHalfWeight E₂ σ₂)
    (A : CMatrix (n₁ * n₂)) : CMatrix (n₁ * n₂) :=
  ∑ i : Fin b₁.dimension, ∑ j : Fin b₂.dimension,
    weightedPair kappaHalf (tensorMatrix σ₁ σ₂)
      (b₁.tensorBasis b₂ (Sum.inr i, Sum.inr j)) A •
        b₁.tensorBasis b₂ (Sum.inr i, Sum.inr j)

end SeparatedUpsilonBasis

/-- A direction is mixed when every tensor-basis coordinate with either local
index fixed to its reference state vanishes. -/
def IsMixedTensorDirection {n₁ m₁ n₂ m₂ : ℕ}
    {E₁ : QuantumChannel n₁ m₁} {E₂ : QuantumChannel n₂ m₂}
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (b₁ : SeparatedUpsilonBasis kappaHalfWeight E₁ σ₁)
    (b₂ : SeparatedUpsilonBasis kappaHalfWeight E₂ σ₂)
    (A : CMatrix (n₁ * n₂)) : Prop :=
  (∀ j, Matrix.trace ((b₁.tensorBasis b₂ (Sum.inl (), j))ᴴ *
    Omega kappaHalf (tensorMatrix σ₁ σ₂) A) = 0) ∧
  (∀ i, Matrix.trace ((b₁.tensorBasis b₂ (i, Sum.inl ()))ᴴ *
    Omega kappaHalf (tensorMatrix σ₁ σ₂) A) = 0)

namespace SeparatedUpsilonBasis

/-- Real form of the half-weight tensor-basis orthonormality identity. -/
theorem tensor_weightedPair {n₁ m₁ n₂ m₂ : ℕ}
    {E₁ : QuantumChannel n₁ m₁} {E₂ : QuantumChannel n₂ m₂}
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (b₁ : SeparatedUpsilonBasis kappaHalfWeight E₁ σ₁)
    (b₂ : SeparatedUpsilonBasis kappaHalfWeight E₂ σ₂)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) (i j) :
    weightedPair kappaHalf (tensorMatrix σ₁ σ₂) (b₁.tensorBasis b₂ i)
        (b₁.tensorBasis b₂ j) = if i = j then 1 else 0 := by
  have h := b₁.tensor_orthonormal b₂ hσ₁ hσ₂ i j
  unfold weightedPair
  rw [h]
  by_cases hij : i = j <;> simp [hij]

end SeparatedUpsilonBasis

set_option maxHeartbeats 800000 in
/-- Every Hermitian traceless global direction decomposes into its two
single-system sectors and the full mixed spectral sector. In particular, no
nontrivial-dimensional or nonzero-direction hypothesis is needed. -/
theorem exists_mixed_direction_decomposition {n₁ m₁ n₂ m₂ : ℕ}
    {E₁ : QuantumChannel n₁ m₁} {E₂ : QuantumChannel n₂ m₂}
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (b₁ : SeparatedUpsilonBasis kappaHalfWeight E₁ σ₁)
    (b₂ : SeparatedUpsilonBasis kappaHalfWeight E₂ σ₂)
    (hσ₁ : IsFullRankDensity σ₁) (hσ₂ : IsFullRankDensity σ₂)
    {A : CMatrix (n₁ * n₂)} (hA : A.IsHermitian) (htr : Matrix.trace A = 0) :
    ∃ A₁ A₂ M, A = tensorMatrix σ₁ A₂ + tensorMatrix A₁ σ₂ + M ∧
      A₁.IsHermitian ∧ Matrix.trace A₁ = 0 ∧
      A₂.IsHermitian ∧ Matrix.trace A₂ = 0 ∧
      M.IsHermitian ∧ Matrix.trace M = 0 ∧
      IsMixedTensorDirection b₁ b₂ M := by
  let σ := tensorMatrix σ₁ σ₂
  have hσ : σ.PosDef := tensorMatrix_posDef hσ₁.2 hσ₂.2
  let _ := weightedMatrixNormedAddCommGroup kappaHalfWeight hσ
  let _ := weightedMatrixInnerProductSpace kappaHalfWeight hσ
  have hON : Orthonormal ℂ (b₁.tensorBasis b₂) := by
    rw [orthonormal_iff_ite]
    exact b₁.tensor_orthonormal b₂ hσ₁.2 hσ₂.2
  let B := (b₁.tensorBasis b₂).toOrthonormalBasis hON
  have hB (i) : B i = b₁.tensorBasis b₂ i := by simp [B]
  let c : ((Unit ⊕ Fin b₁.dimension) × (Unit ⊕ Fin b₂.dimension)) → ℝ :=
    fun i => weightedPair kappaHalf σ (B i) A
  have hc (i) : inner ℂ (B i) A = (c i : ℂ) := by
    change Matrix.trace ((B i)ᴴ * Omega kappaHalfWeight.toFun σ A) = _
    dsimp [c]
    exact weightedInner_hermitian_eq kappaHalfWeight hσ (by
      rw [hB]
      exact b₁.tensor_basis_hermitian b₂ i) hA
  have hreal (r : ℝ) (X : CMatrix (n₁ * n₂)) : r • X = (r : ℂ) • X := by
    ext p q
    simp [Complex.real_smul]
  have hsmul (i) (X : CMatrix (n₁ * n₂)) : (c i : ℂ) • X = c i • X := (hreal _ _).symm
  have hrepr : ∑ i, c i • B i = A := by
    rw [← B.sum_repr' A]
    apply Finset.sum_congr rfl
    intro i _
    rw [hc, hsmul]
  have hfixed : c (Sum.inl (), Sum.inl ()) = 0 := by
    change weightedPair kappaHalf σ (B (Sum.inl (), Sum.inl ())) A = 0
    rw [hB, SeparatedUpsilonBasis.tensorBasis_apply, b₁.basis_fixed, b₂.basis_fixed]
    change weightedPair kappaHalfWeight.toFun σ σ A = 0
    rw [weightedPair_sigma kappaHalfWeight hσ, htr]
    rfl
  have hfixed' : weightedPair kappaHalf σ (tensorMatrix σ₁ σ₂) A = 0 := by
    change weightedPair kappaHalfWeight.toFun σ σ A = 0
    rw [weightedPair_sigma kappaHalfWeight hσ, htr]
    rfl
  let A₁ := b₁.leftDirection b₂ A
  let A₂ := b₁.rightDirection b₂ A
  let M := b₁.mixedPart b₂ A
  have hdecomp : A = tensorMatrix σ₁ A₂ + tensorMatrix A₁ σ₂ + M := by
    rw [← hrepr]
    simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [hB, c, A₁, A₂, M, SeparatedUpsilonBasis.leftDirection,
      SeparatedUpsilonBasis.rightDirection, SeparatedUpsilonBasis.mixedPart,
      SeparatedUpsilonBasis.tensorBasis_apply, b₁.basis_fixed, b₂.basis_fixed]
    simp only [hfixed', zero_smul, zero_add]
    rw [tensorMatrix_sum_right, tensorMatrix_sum_left]
    simp_rw [tensorMatrix_smul_right, tensorMatrix_smul_left]
    simp only [σ, Finset.sum_add_distrib]
    abel
  have hA₁ : A₁.IsHermitian := by
    change (∑ i : Fin b₁.dimension,
      weightedPair kappaHalf σ (b₁.tensorBasis b₂ (Sum.inr i, Sum.inl ())) A •
        b₁.basis (Sum.inr i))ᴴ = _
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
    simp_rw [(b₁.basis_hermitian _).eq]
    rfl
  have hA₂ : A₂.IsHermitian := by
    change (∑ j : Fin b₂.dimension,
      weightedPair kappaHalf σ (b₁.tensorBasis b₂ (Sum.inl (), Sum.inr j)) A •
        b₂.basis (Sum.inr j))ᴴ = _
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
    simp_rw [(b₂.basis_hermitian _).eq]
    rfl
  have htrA₁ : Matrix.trace A₁ = 0 := by
    simp [A₁, SeparatedUpsilonBasis.leftDirection, Matrix.trace_sum,
      b₁.basis_traceless]
  have htrA₂ : Matrix.trace A₂ = 0 := by
    simp [A₂, SeparatedUpsilonBasis.rightDirection, Matrix.trace_sum,
      b₂.basis_traceless]
  have hMherm : M.IsHermitian := by
    have heq : M = A - (tensorMatrix σ₁ A₂ + tensorMatrix A₁ σ₂) := by
      rw [hdecomp]
      abel
    rw [heq]
    exact hA.sub ((tensorMatrix_isHermitian hσ₁.2.isHermitian hA₂).add
      (tensorMatrix_isHermitian hA₁ hσ₂.2.isHermitian))
  have hMtr : Matrix.trace M = 0 := by
    rw [hdecomp, Matrix.trace_add, Matrix.trace_add, tensorMatrix_trace,
      tensorMatrix_trace, hσ₁.1.2, hσ₂.1.2, htrA₁, htrA₂] at htr
    simpa using htr
  refine ⟨A₁, A₂, M, hdecomp, hA₁, htrA₁, hA₂, htrA₂, hMherm, hMtr, ?_, ?_⟩
  · intro j
    change inner ℂ (b₁.tensorBasis b₂ (Sum.inl (), j)) M = 0
    rw [← hB]
    change inner ℂ (B (Sum.inl (), j))
      (∑ i : Fin b₁.dimension, ∑ k : Fin b₂.dimension,
        weightedPair kappaHalf σ (b₁.tensorBasis b₂ (Sum.inr i, Sum.inr k)) A •
          b₁.tensorBasis b₂ (Sum.inr i, Sum.inr k)) = 0
    simp only [inner_sum]
    simp_rw [hreal, inner_smul_right, ← hB]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro k _
    rw [B.inner_eq_zero]
    · simp
    · intro heq
      have h : (Sum.inl () : Unit ⊕ Fin b₁.dimension) = Sum.inr i :=
        congrArg Prod.fst heq
      cases h
  · intro i
    change inner ℂ (b₁.tensorBasis b₂ (i, Sum.inl ())) M = 0
    rw [← hB]
    change inner ℂ (B (i, Sum.inl ()))
      (∑ k : Fin b₁.dimension, ∑ j : Fin b₂.dimension,
        weightedPair kappaHalf σ (b₁.tensorBasis b₂ (Sum.inr k, Sum.inr j)) A •
          b₁.tensorBasis b₂ (Sum.inr k, Sum.inr j)) = 0
    simp only [inner_sum]
    simp_rw [hreal, inner_smul_right, ← hB]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro j _
    rw [B.inner_eq_zero]
    · simp
    · intro heq
      have h : (Sum.inl () : Unit ⊕ Fin b₂.dimension) = Sum.inr j :=
        congrArg Prod.snd heq
      cases h

/-- A mixed direction is precisely the sum of its traceless/traceless tensor
basis coordinates. -/
theorem IsMixedTensorDirection.eq_sum_mixed {n₁ m₁ n₂ m₂ : ℕ}
    {E₁ : QuantumChannel n₁ m₁} {E₂ : QuantumChannel n₂ m₂}
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    {b₁ : SeparatedUpsilonBasis kappaHalfWeight E₁ σ₁}
    {b₂ : SeparatedUpsilonBasis kappaHalfWeight E₂ σ₂}
    {M : CMatrix (n₁ * n₂)} (hM : IsMixedTensorDirection b₁ b₂ M)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) :
    M = ∑ i : Fin b₁.dimension, ∑ j : Fin b₂.dimension,
      Matrix.trace ((b₁.tensorBasis b₂ (Sum.inr i, Sum.inr j))ᴴ *
        Omega kappaHalf (tensorMatrix σ₁ σ₂) M) •
          b₁.tensorBasis b₂ (Sum.inr i, Sum.inr j) := by
  let σ := tensorMatrix σ₁ σ₂
  have hσ : σ.PosDef := tensorMatrix_posDef hσ₁ hσ₂
  let _ := weightedMatrixNormedAddCommGroup kappaHalfWeight hσ
  let _ := weightedMatrixInnerProductSpace kappaHalfWeight hσ
  have hON : Orthonormal ℂ (b₁.tensorBasis b₂) := by
    rw [orthonormal_iff_ite]
    exact b₁.tensor_orthonormal b₂ hσ₁ hσ₂
  let B := (b₁.tensorBasis b₂).toOrthonormalBasis hON
  have hB (i) : B i = b₁.tensorBasis b₂ i := by simp [B]
  have hm₁ (j) : inner ℂ (B (Sum.inl (), j)) M = 0 := by
    rw [hB]
    exact hM.1 j
  have hm₂ (i) : inner ℂ (B (i, Sum.inl ())) M = 0 := by
    rw [hB]
    exact hM.2 i
  calc
    M = ∑ i, inner ℂ (B i) M • B i := (B.sum_repr' M).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_unique]
      simp only [hm₁, hm₂, zero_smul, zero_add, Finset.sum_const_zero, add_zero]
      simp only [hB]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rfl

/-- Additivity in the second argument of the real weighted pairing. -/
theorem weightedPair_add_right {n : ℕ} (κ : ℝ → ℝ) (σ A B C : CMatrix n) :
    weightedPair κ σ A (B + C) = weightedPair κ σ A B + weightedPair κ σ A C := by
  simp [weightedPair, Matrix.mul_add]

/-- Additivity in the first argument of the real weighted pairing. -/
theorem weightedPair_add_left {n : ℕ} (κ : ℝ → ℝ) (σ A B C : CMatrix n) :
    weightedPair κ σ (A + B) C = weightedPair κ σ A C + weightedPair κ σ B C := by
  simp [weightedPair, Matrix.conjTranspose_add, Matrix.add_mul]

/-- The weighted quadratic form expands with its symmetric cross term. -/
theorem chiSqForm_add {n : ℕ} (κ : ℝ → ℝ) {σ : CMatrix n} (hσ : σ.PosDef)
    (A B : CMatrix n) :
    chiSqForm κ σ (A + B) = chiSqForm κ σ A + chiSqForm κ σ B +
      2 * weightedPair κ σ A B := by
  rw [chiSqForm_eq_trace_Omega _ hσ, chiSqForm_eq_trace_Omega _ hσ,
    chiSqForm_eq_trace_Omega _ hσ]
  have hcomm := weightedPair_comm κ hσ A B
  unfold weightedPair at hcomm ⊢
  simp only [Matrix.conjTranspose_add, Matrix.add_mul, map_add, Matrix.mul_add,
    Matrix.trace_add, Complex.add_re]
  rw [hcomm]
  ring

private theorem weightedPair_right_left {n₁ n₂ : ℕ} (κ : WeightFunction)
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂} (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    {A₁ : CMatrix n₁} {A₂ : CMatrix n₂}
    (_htr₁ : Matrix.trace A₁ = 0) (htr₂ : Matrix.trace A₂ = 0) :
    weightedPair κ.toFun (tensorMatrix σ₁ σ₂) (tensorMatrix σ₁ A₂)
      (tensorMatrix A₁ σ₂) = 0 := by
  unfold weightedPair
  rw [Omega_tensor_left κ.toFun hσ₁ hσ₂, tensorMatrix_conjTranspose,
    tensorMatrix_mul, tensorMatrix_trace]
  simp [Matrix.trace_conjTranspose, htr₂]

private theorem weightedPair_mixed_right {n₁ m₁ n₂ m₂ : ℕ} (κ : WeightFunction)
    {E₁ : QuantumChannel n₁ m₁} {E₂ : QuantumChannel n₂ m₂}
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    {b₁ : SeparatedUpsilonBasis kappaHalfWeight E₁ σ₁}
    {b₂ : SeparatedUpsilonBasis kappaHalfWeight E₂ σ₂}
    {M : CMatrix (n₁ * n₂)} (hM : IsMixedTensorDirection b₁ b₂ M)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) (A₂ : CMatrix n₂) :
    weightedPair κ.toFun (tensorMatrix σ₁ σ₂) M (tensorMatrix σ₁ A₂) = 0 := by
  rw [hM.eq_sum_mixed hσ₁ hσ₂]
  unfold weightedPair
  rw [Omega_tensor_right κ.toFun hσ₁ hσ₂]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
    Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  simp only [SeparatedUpsilonBasis.tensorBasis_apply, tensorMatrix_conjTranspose,
    Matrix.smul_mul, tensorMatrix_mul, tensorMatrix_trace, Matrix.trace_smul]
  have htr : Matrix.trace ((b₁.basis (Sum.inr i))ᴴ * 1) = 0 := by
    rw [Matrix.mul_one, Matrix.trace_conjTranspose, b₁.basis_traceless]
    simp
  rw [htr]
  simp

private theorem weightedPair_mixed_left {n₁ m₁ n₂ m₂ : ℕ} (κ : WeightFunction)
    {E₁ : QuantumChannel n₁ m₁} {E₂ : QuantumChannel n₂ m₂}
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    {b₁ : SeparatedUpsilonBasis kappaHalfWeight E₁ σ₁}
    {b₂ : SeparatedUpsilonBasis kappaHalfWeight E₂ σ₂}
    {M : CMatrix (n₁ * n₂)} (hM : IsMixedTensorDirection b₁ b₂ M)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) (A₁ : CMatrix n₁) :
    weightedPair κ.toFun (tensorMatrix σ₁ σ₂) M (tensorMatrix A₁ σ₂) = 0 := by
  rw [hM.eq_sum_mixed hσ₁ hσ₂]
  unfold weightedPair
  rw [Omega_tensor_left κ.toFun hσ₁ hσ₂]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
    Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  simp only [SeparatedUpsilonBasis.tensorBasis_apply, tensorMatrix_conjTranspose,
    Matrix.smul_mul, tensorMatrix_mul, tensorMatrix_trace, Matrix.trace_smul]
  have htr : Matrix.trace ((b₂.basis (Sum.inr j))ᴴ * 1) = 0 := by
    rw [Matrix.mul_one, Matrix.trace_conjTranspose, b₂.basis_traceless]
    simp
  rw [htr, mul_zero]
  simp

private theorem weightedPair_apply_right_left {n₁ m₁ n₂ m₂ : ℕ}
    (κ : WeightFunction) (E₁ : QuantumChannel n₁ m₁) (E₂ : QuantumChannel n₂ m₂)
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    (hEσ₁ : (E₁.apply σ₁).PosDef) (hEσ₂ : (E₂.apply σ₂).PosDef)
    {A₁ : CMatrix n₁} {A₂ : CMatrix n₂} (hA₁ : A₁.IsHermitian)
    (htr₁ : Matrix.trace A₁ = 0) (htr₂ : Matrix.trace A₂ = 0) :
    weightedPair κ.toFun ((E₁.tensor E₂).apply (tensorMatrix σ₁ σ₂))
      ((E₁.tensor E₂).apply (tensorMatrix σ₁ A₂))
      ((E₁.tensor E₂).apply (tensorMatrix A₁ σ₂)) = 0 := by
  rw [← weightedPair_Upsilon κ (E₁.tensor E₂) (tensorMatrix_posDef hσ₁ hσ₂)]
  rw [Upsilon_tensor_left κ E₁ E₂ hσ₁ hσ₂ hEσ₁ hEσ₂]
  exact weightedPair_right_left κ hσ₁ hσ₂
    (Upsilon_traceless κ E₁ hσ₁ hEσ₁ hA₁ htr₁) htr₂

private theorem weightedPair_apply_right_mixed {n₁ m₁ n₂ m₂ : ℕ}
    (κ : WeightFunction) (E₁ : QuantumChannel n₁ m₁) (E₂ : QuantumChannel n₂ m₂)
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    {b₁ : SeparatedUpsilonBasis kappaHalfWeight E₁ σ₁}
    {b₂ : SeparatedUpsilonBasis kappaHalfWeight E₂ σ₂}
    {M : CMatrix (n₁ * n₂)} (hM : IsMixedTensorDirection b₁ b₂ M)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    (hEσ₁ : (E₁.apply σ₁).PosDef) (hEσ₂ : (E₂.apply σ₂).PosDef)
    (A₂ : CMatrix n₂) :
    weightedPair κ.toFun ((E₁.tensor E₂).apply (tensorMatrix σ₁ σ₂))
      ((E₁.tensor E₂).apply (tensorMatrix σ₁ A₂))
      ((E₁.tensor E₂).apply M) = 0 := by
  rw [← weightedPair_Upsilon κ (E₁.tensor E₂) (tensorMatrix_posDef hσ₁ hσ₂)]
  rw [Upsilon_pair_comm κ (E₁.tensor E₂) (tensorMatrix_posDef hσ₁ hσ₂)
    (by rw [QuantumChannel.apply_tensor]; exact tensorMatrix_posDef hEσ₁ hEσ₂)]
  rw [Upsilon_tensor_right κ E₁ E₂ hσ₁ hσ₂ hEσ₁ hEσ₂]
  exact weightedPair_mixed_right κ hM hσ₁ hσ₂ _

private theorem weightedPair_apply_left_mixed {n₁ m₁ n₂ m₂ : ℕ}
    (κ : WeightFunction) (E₁ : QuantumChannel n₁ m₁) (E₂ : QuantumChannel n₂ m₂)
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    {b₁ : SeparatedUpsilonBasis kappaHalfWeight E₁ σ₁}
    {b₂ : SeparatedUpsilonBasis kappaHalfWeight E₂ σ₂}
    {M : CMatrix (n₁ * n₂)} (hM : IsMixedTensorDirection b₁ b₂ M)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    (hEσ₁ : (E₁.apply σ₁).PosDef) (hEσ₂ : (E₂.apply σ₂).PosDef)
    (A₁ : CMatrix n₁) :
    weightedPair κ.toFun ((E₁.tensor E₂).apply (tensorMatrix σ₁ σ₂))
      ((E₁.tensor E₂).apply (tensorMatrix A₁ σ₂))
      ((E₁.tensor E₂).apply M) = 0 := by
  rw [← weightedPair_Upsilon κ (E₁.tensor E₂) (tensorMatrix_posDef hσ₁ hσ₂)]
  rw [Upsilon_pair_comm κ (E₁.tensor E₂) (tensorMatrix_posDef hσ₁ hσ₂)
    (by rw [QuantumChannel.apply_tensor]; exact tensorMatrix_posDef hEσ₁ hEσ₂)]
  rw [Upsilon_tensor_left κ E₁ E₂ hσ₁ hσ₂ hEσ₁ hEσ₂]
  exact weightedPair_mixed_left κ hM hσ₁ hσ₂ _

/-- All denominator cross terms vanish, and the separated denominator identities
are exact for arbitrary admissible weights. -/
theorem chiSqForm_separated_decomposition {n₁ m₁ n₂ m₂ : ℕ} (κ : WeightFunction)
    {E₁ : QuantumChannel n₁ m₁} {E₂ : QuantumChannel n₂ m₂}
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (b₁ : SeparatedUpsilonBasis kappaHalfWeight E₁ σ₁)
    (b₂ : SeparatedUpsilonBasis kappaHalfWeight E₂ σ₂)
    (hσ₁ : IsFullRankDensity σ₁) (hσ₂ : IsFullRankDensity σ₂)
    {A₁ : CMatrix n₁} {A₂ : CMatrix n₂} {M : CMatrix (n₁ * n₂)}
    (htr₁ : Matrix.trace A₁ = 0) (htr₂ : Matrix.trace A₂ = 0)
    (hM : IsMixedTensorDirection b₁ b₂ M) :
    chiSqForm κ.toFun (tensorMatrix σ₁ σ₂)
        (tensorMatrix σ₁ A₂ + tensorMatrix A₁ σ₂ + M) =
      chiSqForm κ.toFun σ₂ A₂ + chiSqForm κ.toFun σ₁ A₁ +
        chiSqForm κ.toFun (tensorMatrix σ₁ σ₂) M := by
  have hσ := tensorMatrix_posDef hσ₁.2 hσ₂.2
  have hXY := weightedPair_right_left κ hσ₁.2 hσ₂.2 htr₁ htr₂
  have hXM : weightedPair κ.toFun (tensorMatrix σ₁ σ₂) (tensorMatrix σ₁ A₂) M = 0 := by
    rw [weightedPair_comm κ.toFun hσ]
    exact weightedPair_mixed_right κ hM hσ₁.2 hσ₂.2 A₂
  have hYM : weightedPair κ.toFun (tensorMatrix σ₁ σ₂) (tensorMatrix A₁ σ₂) M = 0 := by
    rw [weightedPair_comm κ.toFun hσ]
    exact weightedPair_mixed_left κ hM hσ₁.2 hσ₂.2 A₁
  rw [chiSqForm_add κ.toFun hσ, chiSqForm_add κ.toFun hσ,
    weightedPair_add_left, hXY, hXM, hYM]
  rw [chiSqForm_tensor_right κ.toFun hσ₁.2 hσ₂.2 hσ₁.1.2,
    chiSqForm_tensor_left κ.toFun hσ₁.2 hσ₂.2 hσ₂.1.2]
  ring

/-- All numerator cross terms vanish after the tensor channel, again for general
κ. The mixed argument is never subjected to a general-κ tensorization law. -/
theorem chiSqForm_separated_decomposition_apply {n₁ m₁ n₂ m₂ : ℕ}
    (κ : WeightFunction) (E₁ : QuantumChannel n₁ m₁) (E₂ : QuantumChannel n₂ m₂)
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (b₁ : SeparatedUpsilonBasis kappaHalfWeight E₁ σ₁)
    (b₂ : SeparatedUpsilonBasis kappaHalfWeight E₂ σ₂)
    (hσ₁ : IsFullRankDensity σ₁) (hσ₂ : IsFullRankDensity σ₂)
    (hEσ₁ : (E₁.apply σ₁).PosDef) (hEσ₂ : (E₂.apply σ₂).PosDef)
    {A₁ : CMatrix n₁} {A₂ : CMatrix n₂} {M : CMatrix (n₁ * n₂)}
    (hA₁ : A₁.IsHermitian) (htr₁ : Matrix.trace A₁ = 0)
    (_hA₂ : A₂.IsHermitian) (htr₂ : Matrix.trace A₂ = 0)
    (hM : IsMixedTensorDirection b₁ b₂ M) :
    chiSqForm κ.toFun ((E₁.tensor E₂).apply (tensorMatrix σ₁ σ₂))
        ((E₁.tensor E₂).apply
          (tensorMatrix σ₁ A₂ + tensorMatrix A₁ σ₂ + M)) =
      chiSqForm κ.toFun (E₂.apply σ₂) (E₂.apply A₂) +
        chiSqForm κ.toFun (E₁.apply σ₁) (E₁.apply A₁) +
          chiSqForm κ.toFun ((E₁.tensor E₂).apply (tensorMatrix σ₁ σ₂))
            ((E₁.tensor E₂).apply M) := by
  have hσ := tensorMatrix_posDef hσ₁.2 hσ₂.2
  have hEσ : ((E₁.tensor E₂).apply (tensorMatrix σ₁ σ₂)).PosDef := by
    rw [QuantumChannel.apply_tensor]
    exact tensorMatrix_posDef hEσ₁ hEσ₂
  have hXY := weightedPair_apply_right_left κ E₁ E₂ hσ₁.2 hσ₂.2 hEσ₁ hEσ₂
    hA₁ htr₁ htr₂
  have hXM := weightedPair_apply_right_mixed κ E₁ E₂ hM hσ₁.2 hσ₂.2 hEσ₁ hEσ₂ A₂
  have hYM := weightedPair_apply_left_mixed κ E₁ E₂ hM hσ₁.2 hσ₂.2 hEσ₁ hEσ₂ A₁
  have hEσ' : (tensorMatrix (E₁.apply σ₁) (E₂.apply σ₂)).PosDef :=
    tensorMatrix_posDef hEσ₁ hEσ₂
  have hEtr₁ : Matrix.trace (E₁.apply σ₁) = 1 := by rw [E₁.trace_apply, hσ₁.1.2]
  have hEtr₂ : Matrix.trace (E₂.apply σ₂) = 1 := by rw [E₂.trace_apply, hσ₂.1.2]
  simp only [QuantumChannel.map_add, QuantumChannel.apply_tensor]
  simp only [QuantumChannel.apply_tensor] at hXY hXM hYM
  rw [chiSqForm_add κ.toFun hEσ', chiSqForm_add κ.toFun hEσ',
    weightedPair_add_left, hXY, hXM, hYM]
  rw [chiSqForm_tensor_right κ.toFun hEσ₁ hEσ₂ hEtr₁,
    chiSqForm_tensor_left κ.toFun hEσ₁ hEσ₂ hEtr₂]
  ring

set_option maxHeartbeats 800000 in
/-- The half-weight mixed spectral estimate has the product of the two local
coefficients, not their maximum. Fixed-direction coordinates vanish by
hypothesis; on the remaining coordinates both local eigenvalue bounds apply. -/
theorem chiSqForm_tensor_le_mul_mixed {n₁ m₁ n₂ m₂ : ℕ}
    (E₁ : QuantumChannel n₁ m₁) (E₂ : QuantumChannel n₂ m₂)
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (b₁ : SeparatedUpsilonBasis kappaHalfWeight E₁ σ₁)
    (b₂ : SeparatedUpsilonBasis kappaHalfWeight E₂ σ₂)
    (hσ₁ : IsFullRankDensity σ₁) (hσ₂ : IsFullRankDensity σ₂)
    (hEσ₁ : IsFullRankDensity (E₁.apply σ₁))
    (hEσ₂ : IsFullRankDensity (E₂.apply σ₂))
    {M : CMatrix (n₁ * n₂)} (hM : IsMixedTensorDirection b₁ b₂ M) :
    chiSqForm kappaHalf ((E₁.tensor E₂).apply (tensorMatrix σ₁ σ₂))
        ((E₁.tensor E₂).apply M) ≤
      (chiSqStateSDPI kappaHalfWeight E₁ σ₁ *
        chiSqStateSDPI kappaHalfWeight E₂ σ₂) *
          chiSqForm kappaHalf (tensorMatrix σ₁ σ₂) M := by
  let σ := tensorMatrix σ₁ σ₂
  let E := E₁.tensor E₂
  let P := chiSqStateSDPI kappaHalfWeight E₁ σ₁ *
    chiSqStateSDPI kappaHalfWeight E₂ σ₂
  have hσ : σ.PosDef := tensorMatrix_posDef hσ₁.2 hσ₂.2
  have hEσ : (E.apply σ).PosDef := by
    dsimp [E, σ]
    rw [QuantumChannel.apply_tensor]
    exact tensorMatrix_posDef hEσ₁.2 hEσ₂.2
  let _ := weightedMatrixNormedAddCommGroup kappaHalfWeight hσ
  let _ := weightedMatrixInnerProductSpace kappaHalfWeight hσ
  have hON : Orthonormal ℂ (b₁.tensorBasis b₂) := by
    rw [orthonormal_iff_ite]
    exact b₁.tensor_orthonormal b₂ hσ₁.2 hσ₂.2
  let B := (b₁.tensorBasis b₂).toOrthonormalBasis hON
  have hB (i) : B i = b₁.tensorBasis b₂ i := by simp [B]
  let T := Upsilon kappaHalf E σ
  have hT : T.IsSymmetric := by
    intro X Y
    change Matrix.trace ((Upsilon kappaHalf E σ X)ᴴ * Omega kappaHalf σ Y) =
      Matrix.trace (Xᴴ * Omega kappaHalf σ (Upsilon kappaHalf E σ Y))
    exact Upsilon_inner_comm kappaHalfWeight E hσ hEσ X Y
  have hBeig (i) : T (B i) = b₁.tensorEigenvalue b₂ i • B i := by
    rw [hB]
    exact b₁.tensor_eigen b₂ hσ₁.2 hσ₂.2 hEσ₁.2 hEσ₂.2 i
  have hBeigC (i) : T (B i) = (b₁.tensorEigenvalue b₂ i : ℂ) • B i := by
    rw [hBeig]
    ext p q
    simp [Complex.real_smul]
  have hden : Matrix.trace (Mᴴ * Omega kappaHalf σ M) =
      ∑ i, (Complex.normSq (inner ℂ (B i) M) : ℂ) := by
    change inner ℂ M M = _
    rw [← B.sum_inner_mul_inner M M]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℂ M (B i) * inner ℂ (B i) M = _
    rw [← inner_conj_symm M (B i)]
    exact Complex.normSq_eq_conj_mul_self.symm
  have hnum : Matrix.trace (Mᴴ * Omega kappaHalf σ (T M)) =
      ∑ i, ((b₁.tensorEigenvalue b₂ i *
        Complex.normSq (inner ℂ (B i) M) : ℝ) : ℂ) := by
    change inner ℂ M (T M) = _
    rw [← B.sum_inner_mul_inner M (T M)]
    apply Finset.sum_congr rfl
    intro i _
    calc
      inner ℂ M (B i) * inner ℂ (B i) (T M) =
          inner ℂ M (B i) * inner ℂ (T (B i)) M := by rw [← hT (B i) M]
      _ = inner ℂ M (B i) * (b₁.tensorEigenvalue b₂ i : ℂ) * inner ℂ (B i) M := by
        rw [hBeigC, inner_smul_left]
        simp [mul_assoc]
      _ = ((b₁.tensorEigenvalue b₂ i *
          Complex.normSq (inner ℂ (B i) M) : ℝ) : ℂ) := by
        rw [← inner_conj_symm M (B i)]
        push_cast
        rw [Complex.normSq_eq_conj_mul_self]
        ring
  have hsum : (∑ i, b₁.tensorEigenvalue b₂ i * Complex.normSq (inner ℂ (B i) M)) ≤
      P * ∑ i, Complex.normSq (inner ℂ (B i) M) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ij _
    rcases ij with ⟨i, j⟩
    cases i with
    | inl u =>
        cases u
        have hz : inner ℂ (B (Sum.inl (), j)) M = 0 := by
          rw [hB]
          exact hM.1 j
        simp [hz]
    | inr i =>
        cases j with
        | inl u =>
            cases u
            have hz : inner ℂ (B (Sum.inr i, Sum.inl ())) M = 0 := by
              rw [hB]
              exact hM.2 (Sum.inr i)
            simp [hz]
        | inr j =>
            have hprod : b₁.tensorEigenvalue b₂ (Sum.inr i, Sum.inr j) ≤ P := by
              exact mul_le_mul (b₁.eigenvalue_le i) (b₂.eigenvalue_le j)
                (b₂.eigenvalue_nonneg j)
                (chiSqStateSDPI_nonneg kappaHalfWeight E₁ hσ₁ hEσ₁.2)
            exact mul_le_mul_of_nonneg_right hprod (Complex.normSq_nonneg _)
  have hout : chiSqForm kappaHalf (E.apply σ) (E.apply M) =
      ∑ i, b₁.tensorEigenvalue b₂ i * Complex.normSq (inner ℂ (B i) M) := by
    rw [← weightedPair_self kappaHalf hEσ]
    change weightedPair kappaHalfWeight.toFun (E.apply σ) (E.apply M) (E.apply M) = _
    rw [← weightedPair_Upsilon kappaHalfWeight E hσ]
    change (Matrix.trace (Mᴴ * Omega kappaHalf σ (T M))).re = _
    rw [hnum]
    simp
  change chiSqForm kappaHalf (E.apply σ) (E.apply M) ≤ P * chiSqForm kappaHalf σ M
  rw [hout, chiSqForm_eq_trace_Omega _ hσ, hden]
  simpa using hsum

/-- General-weight quadratic-form bound for every global Hermitian traceless
direction of a tensor product of QC channels. -/
private theorem chiSqForm_QC_tensor_le_max {n₁ m₁ n₂ m₂ : ℕ}
    (κ : WeightFunction)
    (hκ : ∀ {x : ℝ}, 0 < x → kappaHalf x ≤ κ.toFun x)
    (E₁ : QuantumChannel n₁ m₁) (E₂ : QuantumChannel n₂ m₂)
    (hQC₁ : IsQuantumClassical E₁) (hQC₂ : IsQuantumClassical E₂)
    {σ₁ : CMatrix n₁} {σ₂ : CMatrix n₂}
    (hσ₁ : IsFullRankDensity σ₁) (hσ₂ : IsFullRankDensity σ₂)
    (hEσ₁ : IsFullRankDensity (E₁.apply σ₁))
    (hEσ₂ : IsFullRankDensity (E₂.apply σ₂))
    {A : CMatrix (n₁ * n₂)} (hA : A.IsHermitian) (htr : Matrix.trace A = 0) :
    chiSqForm κ.toFun ((E₁.tensor E₂).apply (tensorMatrix σ₁ σ₂))
        ((E₁.tensor E₂).apply A) ≤
      max (chiSqStateSDPI κ E₁ σ₁) (chiSqStateSDPI κ E₂ σ₂) *
        chiSqForm κ.toFun (tensorMatrix σ₁ σ₂) A := by
  let b₁ := separatedUpsilonBasis kappaHalfWeight E₁ hσ₁ hEσ₁.2
  let b₂ := separatedUpsilonBasis kappaHalfWeight E₂ hσ₂ hEσ₂.2
  obtain ⟨A₁, A₂, M, hdecomp, hA₁, htr₁, hA₂, htr₂, _hMherm, _hMtr, hM⟩ :=
    exists_mixed_direction_decomposition b₁ b₂ hσ₁ hσ₂ hA htr
  let η₁ := chiSqStateSDPI κ E₁ σ₁
  let η₂ := chiSqStateSDPI κ E₂ σ₂
  let K := max η₁ η₂
  let a := chiSqStateSDPI kappaHalfWeight E₁ σ₁
  let b := chiSqStateSDPI kappaHalfWeight E₂ σ₂
  have hN := chiSqForm_separated_decomposition_apply κ E₁ E₂ b₁ b₂ hσ₁ hσ₂
    hEσ₁.2 hEσ₂.2 hA₁ htr₁ hA₂ htr₂ hM
  have hD := chiSqForm_separated_decomposition κ b₁ b₂ hσ₁ hσ₂ htr₁ htr₂ hM
  have hright : chiSqForm κ.toFun (E₂.apply σ₂) (E₂.apply A₂) ≤
      K * chiSqForm κ.toFun σ₂ A₂ := by
    by_cases hzero : A₂ = 0
    · subst A₂
      simp
    · calc
        _ ≤ η₂ * chiSqForm κ.toFun σ₂ A₂ :=
          chiSqForm_le_chiSqStateSDPI_mul κ E₂ hσ₂ hEσ₂.2 hA₂ htr₂ hzero
        _ ≤ K * chiSqForm κ.toFun σ₂ A₂ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (chiSqForm_nonneg κ hσ₂.2)
  have hleft : chiSqForm κ.toFun (E₁.apply σ₁) (E₁.apply A₁) ≤
      K * chiSqForm κ.toFun σ₁ A₁ := by
    by_cases hzero : A₁ = 0
    · subst A₁
      simp
    · calc
        _ ≤ η₁ * chiSqForm κ.toFun σ₁ A₁ :=
          chiSqForm_le_chiSqStateSDPI_mul κ E₁ hσ₁ hEσ₁.2 hA₁ htr₁ hzero
        _ ≤ K * chiSqForm κ.toFun σ₁ A₁ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (chiSqForm_nonneg κ hσ₁.2)
  obtain ⟨R₁⟩ := hQC₁
  obtain ⟨R₂⟩ := hQC₂
  let R := R₁.tensor R₂
  have hout : ((E₁.tensor E₂).apply (tensorMatrix σ₁ σ₂)).PosDef := by
    rw [QuantumChannel.apply_tensor]
    exact tensorMatrix_posDef hEσ₁.2 hEσ₂.2
  have hNindep : chiSqForm κ.toFun ((E₁.tensor E₂).apply (tensorMatrix σ₁ σ₂))
        ((E₁.tensor E₂).apply M) =
      chiSqForm kappaHalf ((E₁.tensor E₂).apply (tensorMatrix σ₁ σ₂))
        ((E₁.tensor E₂).apply M) := by
    simpa only [kappaHalfWeight_toFun] using R.output_form_independent κ kappaHalfWeight hout
  have hprod : chiSqForm kappaHalf ((E₁.tensor E₂).apply (tensorMatrix σ₁ σ₂))
        ((E₁.tensor E₂).apply M) ≤
      (a * b) * chiSqForm kappaHalf (tensorMatrix σ₁ σ₂) M := by
    exact chiSqForm_tensor_le_mul_mixed E₁ E₂ b₁ b₂ hσ₁ hσ₂ hEσ₁ hEσ₂ hM
  have hDhalf : chiSqForm kappaHalf (tensorMatrix σ₁ σ₂) M ≤
      chiSqForm κ.toFun (tensorMatrix σ₁ σ₂) M :=
    chiSqForm_half_le_of_pointwise κ hκ (tensorMatrix_posDef hσ₁.2 hσ₂.2)
  have ha0 : 0 ≤ a := chiSqStateSDPI_nonneg kappaHalfWeight E₁ hσ₁ hEσ₁.2
  have hb0 : 0 ≤ b := chiSqStateSDPI_nonneg kappaHalfWeight E₂ hσ₂ hEσ₂.2
  have hsq₁ : a ^ 2 ≤ η₁ := chiSquareHalf_sq_le_chiSquare κ E₁ hσ₁ hEσ₁.2
  have hsq₂ : b ^ 2 ≤ η₂ := chiSquareHalf_sq_le_chiSquare κ E₂ hσ₂ hEσ₂.2
  have hprodK : a * b ≤ K := by
    rcases le_total a b with hab | hba
    · calc
        a * b ≤ b * b := mul_le_mul_of_nonneg_right hab hb0
        _ = b ^ 2 := by ring
        _ ≤ η₂ := hsq₂
        _ ≤ K := le_max_right _ _
    · calc
        a * b ≤ a * a := mul_le_mul_of_nonneg_left hba ha0
        _ = a ^ 2 := by ring
        _ ≤ η₁ := hsq₁
        _ ≤ K := le_max_left _ _
  have hmixed : chiSqForm κ.toFun ((E₁.tensor E₂).apply (tensorMatrix σ₁ σ₂))
        ((E₁.tensor E₂).apply M) ≤
      K * chiSqForm κ.toFun (tensorMatrix σ₁ σ₂) M := by
    calc
      _ = chiSqForm kappaHalf ((E₁.tensor E₂).apply (tensorMatrix σ₁ σ₂))
          ((E₁.tensor E₂).apply M) := hNindep
      _ ≤ (a * b) * chiSqForm kappaHalf (tensorMatrix σ₁ σ₂) M := hprod
      _ ≤ (a * b) * chiSqForm κ.toFun (tensorMatrix σ₁ σ₂) M :=
        mul_le_mul_of_nonneg_left hDhalf (mul_nonneg ha0 hb0)
      _ ≤ K * chiSqForm κ.toFun (tensorMatrix σ₁ σ₂) M :=
        mul_le_mul_of_nonneg_right hprodK
          (chiSqForm_nonneg κ (tensorMatrix_posDef hσ₁.2 hσ₂.2))
  change chiSqForm κ.toFun ((E₁.tensor E₂).apply (tensorMatrix σ₁ σ₂))
      ((E₁.tensor E₂).apply A) ≤ K * chiSqForm κ.toFun (tensorMatrix σ₁ σ₂) A
  rw [hdecomp, hN, hD]
  calc
    _ ≤ K * chiSqForm κ.toFun σ₂ A₂ + K * chiSqForm κ.toFun σ₁ A₁ +
        K * chiSqForm κ.toFun (tensorMatrix σ₁ σ₂) M :=
      add_le_add (add_le_add hright hleft) hmixed
    _ = _ := by ring

/-- Upper bound for binary QC tensorization with the original state-based
coefficients. The empty Rayleigh index type in low dimensions is handled by the
same `iSup` argument as in case (i). -/
theorem chiSquareQC_tensorization_two_upper_bound {n₁ m₁ n₂ m₂ : ℕ}
    (κ : WeightFunction)
    (hκ : ∀ {x : ℝ}, 0 < x → kappaHalf x ≤ κ.toFun x)
    (E₁ : QuantumChannel n₁ m₁) (E₂ : QuantumChannel n₂ m₂)
    (hQC₁ : IsQuantumClassical E₁) (hQC₂ : IsQuantumClassical E₂)
    (σ₁ : CMatrix n₁) (σ₂ : CMatrix n₂)
    (hσ₁ : IsFullRankDensity σ₁) (hσ₂ : IsFullRankDensity σ₂)
    (hEσ₁ : IsFullRankDensity (E₁.apply σ₁))
    (hEσ₂ : IsFullRankDensity (E₂.apply σ₂)) :
    chiSqStateSDPI κ (E₁.tensor E₂) (tensorMatrix σ₁ σ₂) ≤
      max (chiSqStateSDPI κ E₁ σ₁) (chiSqStateSDPI κ E₂ σ₂) := by
  have hin := isFullRankDensity_tensor hσ₁ hσ₂
  have hout : IsFullRankDensity ((E₁.tensor E₂).apply (tensorMatrix σ₁ σ₂)) := by
    rw [QuantumChannel.apply_tensor]
    exact isFullRankDensity_tensor hEσ₁ hEσ₂
  rw [chiSqStateSDPI_eq_rayleighSup κ (E₁.tensor E₂) hin hout.2]
  unfold chiSqRayleighSup
  refine Real.iSup_le (fun X => ?_) ?_
  · have hne : (X.1.1 : CMatrix (n₁ * n₂)) ≠ 0 := by
      intro hzero
      apply X.2
      apply Subtype.ext
      exact hzero
    apply (div_le_iff₀ (chiSqForm_pos κ hin.2 X.1.2.1 hne)).mpr
    exact chiSqForm_QC_tensor_le_max κ hκ E₁ E₂ hQC₁ hQC₂ hσ₁ hσ₂ hEσ₁ hEσ₂
      X.1.2.1 X.1.2.2
  · exact (chiSqStateSDPI_nonneg κ E₁ hσ₁ hEσ₁.2).trans (le_max_left _ _)

/-- Binary case (ii) of `thm::chisq_tensorize` in arXiv:1904.06562: for arbitrary
rectangular QC channels and any admissible `κ ≥ κ₁/₂`, the product coefficient
is exactly the maximum of the local state-based coefficients. -/
theorem chiSquareQC_tensorization_two {n₁ m₁ n₂ m₂ : ℕ}
    (κ : WeightFunction)
    (hκ : ∀ {x : ℝ}, 0 < x → kappaHalf x ≤ κ.toFun x)
    (E₁ : QuantumChannel n₁ m₁) (E₂ : QuantumChannel n₂ m₂)
    (hQC₁ : IsQuantumClassical E₁) (hQC₂ : IsQuantumClassical E₂)
    (σ₁ : CMatrix n₁) (σ₂ : CMatrix n₂)
    (hσ₁ : IsFullRankDensity σ₁) (hσ₂ : IsFullRankDensity σ₂)
    (hEσ₁ : IsFullRankDensity (E₁.apply σ₁))
    (hEσ₂ : IsFullRankDensity (E₂.apply σ₂)) :
    chiSqStateSDPI κ (E₁.tensor E₂) (tensorMatrix σ₁ σ₂) =
      max (chiSqStateSDPI κ E₁ σ₁) (chiSqStateSDPI κ E₂ σ₂) :=
  le_antisymm
    (chiSquareQC_tensorization_two_upper_bound κ hκ E₁ E₂ hQC₁ hQC₂
      σ₁ σ₂ hσ₁ hσ₂ hEσ₁ hEσ₂)
    (max_le
      (chiSqStateSDPI_tensor_left_le κ E₁ E₂ hσ₁ hσ₂ hEσ₁ hEσ₂)
      (chiSqStateSDPI_tensor_right_le κ E₁ E₂ hσ₁ hσ₂ hEσ₁ hEσ₂))

end

end Tensorization
