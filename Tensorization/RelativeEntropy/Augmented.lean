module

public import Tensorization.RelativeEntropy.Block
public import Tensorization.RelativeEntropy.SDPI

import Mathlib.Tactic

@[expose] public section

namespace Tensorization

noncomputable section

open scoped BigOperators ComplexOrder Kronecker _root_.Matrix

/-- The extra Kraus operator `N⁻¹ᐟ² |j⟩⟨0|` in the augmented construction. -/
def augmentationKraus (N : ℕ) (j : Fin N) : Matrix (Fin N) (Fin (N + 1)) ℂ :=
  (Real.sqrt (N : ℝ))⁻¹ • Matrix.single j (blockTop N) (1 : ℂ)

private theorem augmentation_scalar_sq (N : ℕ) :
    (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹ = (N : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]

private theorem augmentationKraus_complete_one {N : ℕ} (j : Fin N) :
    (augmentationKraus N j)ᴴ * augmentationKraus N j =
      (N : ℝ)⁻¹ • Matrix.single (blockTop N) (blockTop N) (1 : ℂ) := by
  rw [augmentationKraus, Matrix.conjTranspose_smul, Matrix.conjTranspose_single]
  simp only [star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.single_mul_single_same]
  rw [augmentation_scalar_sq N]
  simp

private theorem augmentationKraus_completeness {N : ℕ} (hN : 0 < N) :
    ∑ j, (augmentationKraus N j)ᴴ * augmentationKraus N j =
      Matrix.single (blockTop N) (blockTop N) (1 : ℂ) := by
  simp only [augmentationKraus_complete_one]
  rw [← Finset.sum_smul]
  simp [Nat.cast_ne_zero.mpr hN.ne']

private theorem lowerKraus_completeness {N : ℕ} (E : QuantumChannel N N) :
    ((E.kraus.map fun K => K * restriction N).map fun T => Tᴴ * T).sum =
      (restriction N)ᴴ * restriction N := by
  have hterm (K : Matrix (Fin N) (Fin N) ℂ) :
      (K * restriction N)ᴴ * (K * restriction N) =
        (restriction N)ᴴ * (Kᴴ * K) * restriction N := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp only [List.map_map, Function.comp_def, hterm]
  calc
    (E.kraus.map fun K => (restriction N)ᴴ * (Kᴴ * K) * restriction N).sum =
        (restriction N)ᴴ * (E.kraus.map fun K => Kᴴ * K).sum * restriction N := by
      generalize E.kraus = l
      induction l with
      | nil => simp
      | cons K l ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih]
          simp only [Matrix.add_mul, Matrix.mul_add]
    _ = (restriction N)ᴴ * restriction N := by
      rw [E.tracePreserving, Matrix.mul_one]

/-- The augmented Kraus channel from the proof of `prop::kl` in arXiv:2608.13204.
No unitality or uniform-reference preservation hypothesis is needed for the construction. -/
def augmentedChannel {N : ℕ} (E : QuantumChannel N N) (hN : 0 < N) :
    QuantumChannel (N + 1) N where
  kraus := List.ofFn (augmentationKraus N) ++ E.kraus.map (fun K => K * restriction N)
  tracePreserving := by
    simp only [List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
      Function.comp_def]
    rw [augmentationKraus_completeness hN, lowerKraus_completeness]
    exact block_completeness N

@[simp] theorem augmentedChannel_kraus {N : ℕ} (E : QuantumChannel N N) (hN : 0 < N) :
    (augmentedChannel E hN).kraus =
      List.ofFn (augmentationKraus N) ++ E.kraus.map (fun K => K * restriction N) := rfl

private theorem augmentationKraus_action {N : ℕ} (j : Fin N)
    (a : ℂ) (v : Fin N → ℂ) (B : CMatrix N) :
    augmentationKraus N j * blockMatrix N a v B * (augmentationKraus N j)ᴴ =
      (N : ℝ)⁻¹ • Matrix.single j j a := by
  rw [augmentationKraus, Matrix.conjTranspose_smul, Matrix.conjTranspose_single]
  simp only [star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.single_mul_mul_single, blockMatrix_top_top, one_mul]
  rw [augmentation_scalar_sq N]
  simp

private theorem augmentation_action_sum {N : ℕ}
    (a : ℂ) (v : Fin N → ℂ) (B : CMatrix N) :
    ∑ j, augmentationKraus N j * blockMatrix N a v B * (augmentationKraus N j)ᴴ =
      a • maximallyMixed N := by
  simp only [augmentationKraus_action]
  rw [← Finset.smul_sum, Matrix.sum_single_eq_diagonal]
  have hdiag : Matrix.diagonal (fun _ : Fin N => a) = a • (1 : CMatrix N) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal, h]
  rw [hdiag]
  simp only [maximallyMixed]
  rw [smul_comm]

private theorem lowerKraus_action {N : ℕ} (E : QuantumChannel N N) (X : CMatrix (N + 1)) :
    ((E.kraus.map fun K => K * restriction N).map fun T => T * X * Tᴴ).sum =
      E.apply (restriction N * X * (restriction N)ᴴ) := by
  have hterm (K : Matrix (Fin N) (Fin N) ℂ) :
      (K * restriction N) * X * (K * restriction N)ᴴ =
        K * (restriction N * X * (restriction N)ᴴ) * Kᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp only [List.map_map, Function.comp_def, hterm, QuantumChannel.apply]

/-- The exact augmented action `[a,v;vᴴ,B] ↦ aπ_N + E(B)`. -/
@[simp] theorem augmentedChannel_apply_blockMatrix {N : ℕ}
    (E : QuantumChannel N N) (hN : 0 < N) (a : ℂ) (v : Fin N → ℂ) (B : CMatrix N) :
    (augmentedChannel E hN).apply (blockMatrix N a v B) =
      a • maximallyMixed N + E.apply B := by
  simp only [QuantumChannel.apply, augmentedChannel_kraus, List.map_append,
    List.sum_append, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  rw [augmentation_action_sum, lowerKraus_action, restriction_blockMatrix]
  rfl

@[simp] theorem matrixConj_restriction (N : ℕ) :
    matrixConj (restriction N) = restriction N := by
  ext i j
  simp [restriction, matrixConj, apply_ite]

@[simp] theorem matrixConj_augmentationKraus {N : ℕ} (j : Fin N) :
    matrixConj (augmentationKraus N j) = augmentationKraus N j := by
  rw [augmentationKraus, matrixConj_smul]
  congr 1
  ext i k
  by_cases hi : i = j <;> by_cases hk : k = blockTop N <;>
    simp [Matrix.single, hi, hk]

/-- Augmentation commutes with entrywise channel conjugation. -/
@[simp] theorem augmentedChannel_conjugate {N : ℕ} (E : QuantumChannel N N) (hN : 0 < N) :
    (augmentedChannel E hN).conjugate = augmentedChannel E.conjugate hN := by
  cases E
  simp [augmentedChannel, QuantumChannel.conjugate, List.map_append, List.map_map,
    Function.comp_def]

/-- The real diagonal values of `sigmaHat`: `1-ε` on the auxiliary index and `ε/N` below. -/
def sigmaHatValue (N : ℕ) (ε : ℝ) (i : Fin (N + 1)) : ℝ :=
  Sum.elim (fun _ => 1 - ε) (fun _ => ε / N) ((augmentedFinEquiv N).symm i)

@[simp] theorem sigmaHatValue_top (N : ℕ) (ε : ℝ) :
    sigmaHatValue N ε (blockTop N) = 1 - ε := by
  simp [sigmaHatValue]

@[simp] theorem sigmaHatValue_lower {N : ℕ} (ε : ℝ) (j : Fin N) :
    sigmaHatValue N ε (blockLower j) = ε / N := by
  simp [sigmaHatValue]

/-- The reference `diag(1-ε, επ_N)` from the proof of `prop::kl` in arXiv:2608.13204. -/
def sigmaHat (N : ℕ) (ε : ℝ) : CMatrix (N + 1) :=
  Matrix.diagonal fun i => (sigmaHatValue N ε i : ℂ)

/-- The block form of `sigmaHat`. -/
@[simp] theorem sigmaHat_eq_blockMatrix (N : ℕ) (ε : ℝ) :
    sigmaHat N ε = blockMatrix N (1 - ε) 0 (ε • maximallyMixed N) := by
  apply eq_blockMatrix_of_apply
  · simp [sigmaHat]
  · intro j
    simp [sigmaHat, Matrix.diagonal]
  · intro i
    simp [sigmaHat, Matrix.diagonal]
  · intro i j
    simp [sigmaHat, maximallyMixed, Matrix.diagonal, Matrix.one_apply,
      div_eq_mul_inv]

private theorem sum_sigmaHatValue (N : ℕ) (ε : ℝ) (hN : 0 < N) :
    ∑ i, sigmaHatValue N ε i = 1 := by
  rw [← (augmentedFinEquiv N).sum_comp (sigmaHatValue N ε), Fintype.sum_sum_type]
  simp [sigmaHatValue, div_eq_mul_inv]
  field_simp [Nat.cast_ne_zero.mpr hN.ne'] ; ring

private theorem complex_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨by simpa using hr, by simp⟩

private theorem complex_ofReal_pos {r : ℝ} (hr : 0 < r) : (0 : ℂ) < (r : ℂ) := by
  exact lt_of_le_of_ne (complex_ofReal_nonneg hr.le)
    (Ne.symm (Complex.ofReal_ne_zero.mpr hr.ne'))

/-- `sigmaHat` is a density matrix on the closed unit interval. -/
theorem isDensity_sigmaHat {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsDensity (sigmaHat N ε) := by
  refine ⟨Matrix.PosSemidef.diagonal ?_, ?_⟩
  · intro i
    change (0 : ℂ) ≤ (sigmaHatValue N ε i : ℂ)
    rcases h : (augmentedFinEquiv N).symm i with t | j
    · have ht : t = 0 := Subsingleton.elim _ _
      subst t
      have hi : i = blockTop N := by
        rw [← (augmentedFinEquiv N).apply_symm_apply i, h]
        rfl
      subst i
      simpa only [sigmaHatValue_top] using complex_ofReal_nonneg (sub_nonneg.mpr hε1)
    · have hi : i = blockLower j := by
        rw [← (augmentedFinEquiv N).apply_symm_apply i, h]
        rfl
      subst i
      simpa only [sigmaHatValue_lower] using
        complex_ofReal_nonneg (div_nonneg hε0 (Nat.cast_nonneg N))
  · rw [sigmaHat, Matrix.trace_diagonal]
    have h := sum_sigmaHatValue N ε hN
    exact_mod_cast h

/-- `sigmaHat` is full rank on the open unit interval. -/
theorem isFullRankDensity_sigmaHat {N : ℕ} (hN : 0 < N) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) : IsFullRankDensity (sigmaHat N ε) := by
  refine ⟨isDensity_sigmaHat hN hε0.le hε1.le, Matrix.PosDef.diagonal ?_⟩
  intro i
  rcases h : (augmentedFinEquiv N).symm i with t | j
  · have ht : t = 0 := Subsingleton.elim _ _
    subst t
    have hi : i = blockTop N := by
      rw [← (augmentedFinEquiv N).apply_symm_apply i, h]
      rfl
    subst i
    simpa only [sigmaHatValue_top] using complex_ofReal_pos (sub_pos.mpr hε1)
  · have hi : i = blockLower j := by
      rw [← (augmentedFinEquiv N).apply_symm_apply i, h]
      rfl
    subst i
    have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    simpa only [sigmaHatValue_lower] using complex_ofReal_pos (div_pos hε0 hNR)

@[simp] theorem matrixConj_sigmaHat (N : ℕ) (ε : ℝ) :
    matrixConj (sigmaHat N ε) = sigmaHat N ε := by
  ext i j
  by_cases h : i = j <;> simp [sigmaHat, matrixConj, Matrix.diagonal, h]

/-- The spectral logarithm is block diagonal with lower scalar `log (ε/N)`. -/
@[simp] theorem matrixLog_sigmaHat (N : ℕ) (ε : ℝ) :
    matrixLog (sigmaHat N ε) =
      blockMatrix N (Real.log (1 - ε)) 0 (Real.log (ε / N) • (1 : CMatrix N)) := by
  rw [sigmaHat, matrixLog_diagonal]
  apply eq_blockMatrix_of_apply
  · simp
  · intro j
    simp [Matrix.diagonal]
  · intro i
    simp [Matrix.diagonal]
  · intro i j
    simp [Matrix.diagonal, Matrix.one_apply]

@[simp] theorem blockDephase_sigmaHat (N : ℕ) (ε : ℝ) :
    blockDephase N (sigmaHat N ε) = sigmaHat N ε := by
  rw [sigmaHat_eq_blockMatrix, blockDephase_blockMatrix]

@[simp] theorem matrixConj_maximallyMixed (N : ℕ) :
    matrixConj (maximallyMixed N) = maximallyMixed N := by
  rw [maximallyMixed, matrixConj_smul, matrixConj_one]

/-- The original augmented channel sends `sigmaHat` to `π_N` using only `E(π_N)=π_N`. -/
@[simp] theorem augmentedChannel_apply_sigmaHat {N : ℕ}
    (E : QuantumChannel N N) (hN : 0 < N) (ε : ℝ)
    (hE : E.apply (maximallyMixed N) = maximallyMixed N) :
    (augmentedChannel E hN).apply (sigmaHat N ε) = maximallyMixed N := by
  rw [sigmaHat_eq_blockMatrix, augmentedChannel_apply_blockMatrix, E.map_smul, hE]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  ring

/-- The conjugate augmented channel has the same reference output. -/
@[simp] theorem augmentedChannel_conjugate_apply_sigmaHat {N : ℕ}
    (E : QuantumChannel N N) (hN : 0 < N) (ε : ℝ)
    (hE : E.apply (maximallyMixed N) = maximallyMixed N) :
    (augmentedChannel E hN).conjugate.apply (sigmaHat N ε) = maximallyMixed N := by
  have hEc : E.conjugate.apply (maximallyMixed N) = maximallyMixed N := by
    calc
      E.conjugate.apply (maximallyMixed N) =
          E.conjugate.apply (matrixConj (maximallyMixed N)) := by rw [matrixConj_maximallyMixed]
      _ = matrixConj (E.apply (maximallyMixed N)) := E.conjugate_apply _
      _ = maximallyMixed N := by rw [hE, matrixConj_maximallyMixed]
  rw [augmentedChannel_conjugate]
  exact augmentedChannel_apply_sigmaHat E.conjugate hN ε hEc

/-- Conjugation invariance of the augmented local SDPI, as used in the proof of
`lem::eta_kl` in arXiv:2608.13204. -/
theorem klStateSDPI_augmented_conjugate {N : ℕ}
    (E : QuantumChannel N N) (hN : 0 < N) (ε : ℝ) :
    klStateSDPI (augmentedChannel E hN) (sigmaHat N ε) =
      klStateSDPI (augmentedChannel E hN).conjugate (sigmaHat N ε) :=
  klStateSDPI_eq_conjugate_of_matrixConj_eq (augmentedChannel E hN)
    (matrixConj_sigmaHat N ε)

private theorem tensorRect_conjTranspose_augmented {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) :
    (QuantumChannel.tensorRect A B)ᴴ = QuantumChannel.tensorRect Aᴴ Bᴴ := by
  rw [QuantumChannel.tensorRect, QuantumChannel.tensorRect,
    Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker]

private theorem tensorRect_mul_augmented {m₁ n₁ p₁ m₂ n₂ p₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (C : Matrix (Fin n₁) (Fin p₁) ℂ)
    (B : Matrix (Fin m₂) (Fin n₂) ℂ) (D : Matrix (Fin n₂) (Fin p₂) ℂ) :
    QuantumChannel.tensorRect A B * QuantumChannel.tensorRect C D =
      QuantumChannel.tensorRect (A * C) (B * D) := by
  change (Matrix.reindexLinearEquiv ℂ ℂ (tensorFinEquiv m₁ m₂).symm
      (tensorFinEquiv n₁ n₂).symm) (A ⊗ₖ B) *
    (Matrix.reindexLinearEquiv ℂ ℂ (tensorFinEquiv n₁ n₂).symm
      (tensorFinEquiv p₁ p₂).symm) (C ⊗ₖ D) =
    (Matrix.reindexLinearEquiv ℂ ℂ (tensorFinEquiv m₁ m₂).symm
      (tensorFinEquiv p₁ p₂).symm) ((A * C) ⊗ₖ (B * D))
  rw [Matrix.reindexLinearEquiv_mul, Matrix.mul_kronecker_mul]

private theorem tensorMatrix_single_augmented {N : ℕ}
    (i₁ j₁ i₂ j₂ : Fin N) (a b : ℂ) :
    tensorMatrix (Matrix.single i₁ j₁ a) (Matrix.single i₂ j₂ b) =
      Matrix.single ((tensorFinEquiv N N).symm (i₁, i₂))
        ((tensorFinEquiv N N).symm (j₁, j₂)) (a * b) := by
  rw [tensorMatrix, Matrix.single_kronecker_single]
  ext i j
  simp [Matrix.reindex_apply, Matrix.single, Equiv.symm_apply_eq]

/-- The two-system isometry embedding each lower block. -/
def lowerTensorIsometry (N : ℕ) :
    Matrix (Fin ((N + 1) * (N + 1))) (Fin (N * N)) ℂ :=
  QuantumChannel.tensorRect (restriction N)ᴴ (restriction N)ᴴ

@[simp] theorem lowerTensorIsometry_conjTranspose_mul (N : ℕ) :
    (lowerTensorIsometry N)ᴴ * lowerTensorIsometry N = 1 := by
  rw [lowerTensorIsometry, tensorRect_conjTranspose_augmented,
    Matrix.conjTranspose_conjTranspose, tensorRect_mul_augmented, restriction_mul_conjTranspose]
  exact tensorMatrix_one N N

/-- Embed a two-system matrix through the lower-block isometry on both factors. -/
def lowerTensorEmbed {N : ℕ} (X : CMatrix (N * N)) : CMatrix ((N + 1) * (N + 1)) :=
  lowerTensorIsometry N * X * (lowerTensorIsometry N)ᴴ

@[simp] theorem lowerTensorEmbed_mul {N : ℕ} (X Y : CMatrix (N * N)) :
    lowerTensorEmbed X * lowerTensorEmbed Y = lowerTensorEmbed (X * Y) := by
  unfold lowerTensorEmbed
  calc
    (lowerTensorIsometry N * X * (lowerTensorIsometry N)ᴴ) *
        (lowerTensorIsometry N * Y * (lowerTensorIsometry N)ᴴ) =
      lowerTensorIsometry N *
        (X * ((lowerTensorIsometry N)ᴴ * lowerTensorIsometry N) * Y) *
          (lowerTensorIsometry N)ᴴ := by simp only [Matrix.mul_assoc]
    _ = lowerTensorIsometry N * (X * Y) * (lowerTensorIsometry N)ᴴ := by
      rw [lowerTensorIsometry_conjTranspose_mul]
      simp

@[simp] theorem lowerTensorEmbed_tensorMatrix {N : ℕ} (A B : CMatrix N) :
    lowerTensorEmbed (tensorMatrix A B) = tensorMatrix (lowerEmbed A) (lowerEmbed B) := by
  unfold lowerTensorEmbed lowerTensorIsometry lowerEmbed
  change QuantumChannel.tensorRect (restriction N)ᴴ (restriction N)ᴴ *
      QuantumChannel.tensorRect A B * (QuantumChannel.tensorRect (restriction N)ᴴ (restriction N)ᴴ)ᴴ =
    QuantumChannel.tensorRect ((restriction N)ᴴ * A * restriction N)
      ((restriction N)ᴴ * B * restriction N)
  rw [tensorRect_conjTranspose_augmented, Matrix.conjTranspose_conjTranspose,
    tensorRect_mul_augmented, tensorRect_mul_augmented]

@[simp] theorem augmentedChannel_apply_lowerEmbed {N : ℕ}
    (E : QuantumChannel N N) (hN : 0 < N) (X : CMatrix N) :
    (augmentedChannel E hN).apply (lowerEmbed X) = E.apply X := by
  rw [lowerEmbed_eq_blockMatrix, augmentedChannel_apply_blockMatrix]
  simp

/-- The tensor augmented channel restricts exactly to the original tensor channel. -/
theorem augmentedChannel_tensor_apply_lowerTensorEmbed {N : ℕ}
    (E F : QuantumChannel N N) (hN : 0 < N) (X : CMatrix (N * N)) :
    ((augmentedChannel E hN).tensor (augmentedChannel F hN)).apply (lowerTensorEmbed X) =
      (E.tensor F).apply X := by
  induction X using Matrix.induction_on' with
  | h_zero => simp [lowerTensorEmbed]
  | h_add X Y hX hY =>
      have hadd : lowerTensorEmbed (X + Y) = lowerTensorEmbed X + lowerTensorEmbed Y := by
        simp [lowerTensorEmbed, Matrix.mul_add, Matrix.add_mul]
      rw [hadd, QuantumChannel.map_add, QuantumChannel.map_add, hX, hY]
  | h_std_basis i j a =>
      obtain ⟨⟨i₁, i₂⟩, rfl⟩ := (tensorFinEquiv N N).symm.surjective i
      obtain ⟨⟨j₁, j₂⟩, rfl⟩ := (tensorFinEquiv N N).symm.surjective j
      have hs := tensorMatrix_single_augmented i₁ j₁ i₂ j₂ a 1
      simp only [mul_one] at hs
      rw [← hs, lowerTensorEmbed_tensorMatrix, QuantumChannel.apply_tensor,
        QuantumChannel.apply_tensor, augmentedChannel_apply_lowerEmbed,
        augmentedChannel_apply_lowerEmbed]

/-- The maximally entangled state embedded in the two lower blocks. -/
def psiHat (N : ℕ) : CMatrix ((N + 1) * (N + 1)) :=
  lowerTensorEmbed (maximallyEntangled N)

@[simp] theorem psiHat_mul_self {N : ℕ} (hN : 0 < N) : psiHat N * psiHat N = psiHat N := by
  rw [psiHat, lowerTensorEmbed_mul, maximallyEntangled_mul_self hN]

theorem isDensity_psiHat {N : ℕ} (hN : 0 < N) : IsDensity (psiHat N) := by
  have hΨ := isDensity_maximallyEntangled hN
  refine ⟨hΨ.1.mul_mul_conjTranspose_same (lowerTensorIsometry N), ?_⟩
  rw [psiHat, lowerTensorEmbed, Matrix.trace_mul_cycle,
    lowerTensorIsometry_conjTranspose_mul, Matrix.one_mul, hΨ.2]

@[simp] theorem vonNeumannEntropy_psiHat {N : ℕ} (hN : 0 < N) :
    vonNeumannEntropy (psiHat N) = 0 :=
  vonNeumannEntropy_of_idempotent (isDensity_psiHat hN) (psiHat_mul_self hN)

/-- The augmented tensor channel sends the embedded witness to the original entangled output. -/
@[simp] theorem augmentedChannel_tensor_apply_psiHat {N : ℕ}
    (E : QuantumChannel N N) (hN : 0 < N) :
    ((augmentedChannel E hN).tensor (augmentedChannel E hN).conjugate).apply (psiHat N) =
      (E.tensor E.conjugate).apply (maximallyEntangled N) := by
  rw [psiHat, augmentedChannel_conjugate]
  exact augmentedChannel_tensor_apply_lowerTensorEmbed E E.conjugate hN _

/-- The exact tensor reference output is `π_N ⊗ π_N`. -/
@[simp] theorem augmentedChannel_tensor_apply_tensor_sigmaHat {N : ℕ}
    (E : QuantumChannel N N) (hN : 0 < N) (ε : ℝ)
    (hE : E.apply (maximallyMixed N) = maximallyMixed N) :
    ((augmentedChannel E hN).tensor (augmentedChannel E hN).conjugate).apply
      (tensorMatrix (sigmaHat N ε) (sigmaHat N ε)) =
        tensorMatrix (maximallyMixed N) (maximallyMixed N) := by
  rw [QuantumChannel.apply_tensor, augmentedChannel_apply_sigmaHat E hN ε hE,
    augmentedChannel_conjugate_apply_sigmaHat E hN ε hE]

/-- A pair of lower indices in the augmented flattened tensor basis. -/
def lowerPair {N : ℕ} (p : Fin N × Fin N) : Fin ((N + 1) * (N + 1)) :=
  (tensorFinEquiv (N + 1) (N + 1)).symm (blockLower p.1, blockLower p.2)

@[simp] theorem lowerTensorIsometry_apply {N : ℕ}
    (i : Fin ((N + 1) * (N + 1))) (a : Fin (N * N)) :
    lowerTensorIsometry N i a =
      (if blockLower ((tensorFinEquiv N N a).1) =
          ((tensorFinEquiv (N + 1) (N + 1) i).1) then 1 else 0) *
      (if blockLower ((tensorFinEquiv N N a).2) =
          ((tensorFinEquiv (N + 1) (N + 1) i).2) then 1 else 0) := by
  by_cases h₁ : blockLower ((tensorFinEquiv N N a).1) =
      ((tensorFinEquiv (N + 1) (N + 1) i).1) <;>
    by_cases h₂ : blockLower ((tensorFinEquiv N N a).2) =
      ((tensorFinEquiv (N + 1) (N + 1) i).2) <;>
    simp [lowerTensorIsometry, QuantumChannel.tensorRect, Matrix.reindex_apply,
      restriction, Matrix.conjTranspose_apply, h₁, h₂]

private theorem lowerTensorIsometry_apply_eq_zero {N : ℕ}
    {i : Fin ((N + 1) * (N + 1))} (hi : ∀ p, i ≠ lowerPair p) (a : Fin (N * N)) :
    lowerTensorIsometry N i a = 0 := by
  rw [lowerTensorIsometry_apply]
  by_cases h₁ : blockLower ((tensorFinEquiv N N a).1) =
      ((tensorFinEquiv (N + 1) (N + 1) i).1)
  · by_cases h₂ : blockLower ((tensorFinEquiv N N a).2) =
        ((tensorFinEquiv (N + 1) (N + 1) i).2)
    · exfalso
      apply hi ((tensorFinEquiv N N a).1, (tensorFinEquiv N N a).2)
      apply (tensorFinEquiv (N + 1) (N + 1)).injective
      simp only [lowerPair, Equiv.apply_symm_apply]
      exact Prod.ext h₁.symm h₂.symm
    · simp [h₂]
  · simp [h₁]

private theorem lowerTensorEmbed_apply_of_not_lowerPair {N : ℕ}
    (X : CMatrix (N * N)) {i : Fin ((N + 1) * (N + 1))}
    (hi : ∀ p, i ≠ lowerPair p) (j : Fin ((N + 1) * (N + 1))) :
    lowerTensorEmbed X i j = 0 := by
  have hT : ∀ a, lowerTensorIsometry N i a = 0 :=
    fun a => lowerTensorIsometry_apply_eq_zero hi a
  simp only [lowerTensorEmbed, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  have hinner : (∑ a, lowerTensorIsometry N i a * X a k) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    rw [hT a, zero_mul]
  rw [hinner, zero_mul]

private theorem tensor_sigmaHat_diagonal (N : ℕ) (ε : ℝ) :
    tensorMatrix (sigmaHat N ε) (sigmaHat N ε) =
      Matrix.diagonal fun i =>
        ((sigmaHatValue N ε ((tensorFinEquiv (N + 1) (N + 1) i).1) *
          sigmaHatValue N ε ((tensorFinEquiv (N + 1) (N + 1) i).2) : ℝ) : ℂ) := by
  ext i j
  by_cases hi : ((tensorFinEquiv (N + 1) (N + 1)) i).1 =
      ((tensorFinEquiv (N + 1) (N + 1)) j).1
  · by_cases hj : ((tensorFinEquiv (N + 1) (N + 1)) i).2 =
        ((tensorFinEquiv (N + 1) (N + 1)) j).2
    · have hij : i = j := (tensorFinEquiv (N + 1) (N + 1)).injective (Prod.ext hi hj)
      subst j
      simp [sigmaHat, tensorMatrix, Matrix.diagonal]
    · have hij : i ≠ j := by
        intro h
        exact hj (congrArg (fun k => ((tensorFinEquiv (N + 1) (N + 1)) k).2) h)
      simp [sigmaHat, tensorMatrix, Matrix.diagonal, hi, hj, hij]
  · have hij : i ≠ j := by
      intro h
      exact hi (congrArg (fun k => ((tensorFinEquiv (N + 1) (N + 1)) k).1) h)
    simp [sigmaHat, tensorMatrix, Matrix.diagonal, hi, hij]

/-- The exact input denominator for the embedded maximally entangled witness. -/
theorem quantumRelativeEntropy_psiHat {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    quantumRelativeEntropy (psiHat N) (tensorMatrix (sigmaHat N ε) (sigmaHat N ε)) =
      2 * Real.log N + 2 * Real.log (1 / ε) := by
  rw [tensor_sigmaHat_diagonal]
  have hsupp : ∀ i, psiHat N i i ≠ 0 →
      sigmaHatValue N ε ((tensorFinEquiv (N + 1) (N + 1) i).1) *
        sigmaHatValue N ε ((tensorFinEquiv (N + 1) (N + 1) i).2) =
          (ε / N) * (ε / N) := by
    intro i hi
    have hex : ∃ p, i = lowerPair p := by
      by_contra h
      push Not at h
      apply hi
      simpa only [psiHat] using
        lowerTensorEmbed_apply_of_not_lowerPair (maximallyEntangled N) h i
    obtain ⟨p, rfl⟩ := hex
    simp [lowerPair]
  rw [quantumRelativeEntropy_diagonal_right_eq_neg_log_of_support
    (isDensity_psiHat hN) (vonNeumannEntropy_psiHat hN) hsupp]
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Real.log_mul (div_pos hε hNR).ne' (div_pos hε hNR).ne',
    Real.log_div hε.ne' hNR.ne', one_div, Real.log_inv]
  ring

/-- Positivity of the embedded input denominator in the unit-interval regime. -/
theorem embedded_denominator_pos {N : ℕ} (hN : 0 < N) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < 2 * Real.log N + 2 * Real.log (1 / ε) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hone : (1 : ℝ) < 1 / ε := by
    rw [lt_div_iff₀ hε0]
    simpa using hε1
  have hlogε : 0 < Real.log (1 / ε) := Real.log_pos hone
  nlinarith

/-- A positive exact denominator forces the embedded witness to differ from its reference. -/
theorem psiHat_ne_tensor_sigmaHat {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    (hden : 0 < 2 * Real.log N + 2 * Real.log (1 / ε)) :
    psiHat N ≠ tensorMatrix (sigmaHat N ε) (sigmaHat N ε) := by
  intro heq
  have hzero : quantumRelativeEntropy (psiHat N)
      (tensorMatrix (sigmaHat N ε) (sigmaHat N ε)) = 0 := by
    rw [← heq]
    exact quantumRelativeEntropy_self (isDensity_psiHat hN).1.isHermitian
  rw [quantumRelativeEntropy_psiHat hN hε] at hzero
  linarith

end

end Tensorization
