module

public import Tensorization.RelativeEntropy.PureState
public import Tensorization.RelativeEntropy.RandomUnitary
public import Tensorization.RelativeEntropy.RectangularSpectrum

import Mathlib.Tactic

@[expose] public section

namespace Tensorization

noncomputable section

open scoped BigOperators ComplexOrder _root_.Matrix

/-- Transposition preserves the canonical eigenvalues and entropy of a Hermitian matrix. -/
theorem vonNeumannEntropy_transpose {n : ℕ} (A : CMatrix n)
    (hA : A.IsHermitian) : vonNeumannEntropy Aᵀ = vonNeumannEntropy A := by
  have heig : hA.transpose.eigenvalues = hA.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hA.transpose hA).mpr
      (Matrix.charpoly_transpose A)
  rw [vonNeumannEntropy_eq_sum_negMulLog_eigenvalues Aᵀ hA.transpose,
    vonNeumannEntropy_eq_sum_negMulLog_eigenvalues A hA, heig]

namespace RandomUnitaryData

/-- The rectangular output factor whose columns are the weighted unitary images of `χ`. -/
def outputMatrix {N : ℕ} (d : RandomUnitaryData N) (χ : Fin N → ℂ) :
    Matrix (Fin N) (Fin d.D) ℂ :=
  fun a i => Real.sqrt (d.p i) • ((d.U i : CMatrix N) *ᵥ χ) a

/-- The environment Gram matrix of a pure input vector. -/
def complementGram {N : ℕ} (d : RandomUnitaryData N) (χ : Fin N → ℂ) :
    CMatrix d.D := (d.outputMatrix χ)ᴴ * d.outputMatrix χ

/-- The original channel output factors through the rectangular output matrix. -/
@[simp] theorem channel_apply_vectorProjector {N : ℕ}
    (d : RandomUnitaryData N) (χ : Fin N → ℂ) :
    d.channel.apply (vectorProjector χ) = d.outputMatrix χ * (d.outputMatrix χ)ᴴ := by
  classical
  rw [channel_apply]
  simp_rw [← vectorProjector_unitary_mulVec]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, vectorProjector_apply, outputMatrix,
    Complex.real_smul, RCLike.star_def, map_mul, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro i _
  have hp : (d.p i : ℂ) = (Real.sqrt (d.p i) : ℂ) * (Real.sqrt (d.p i) : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt (d.p_nonneg i)).symm
  rw [hp]
  ring

/-- Entries of the environment Gram matrix are weighted overlaps of the output vectors. -/
@[simp] theorem complementGram_apply {N : ℕ}
    (d : RandomUnitaryData N) (χ : Fin N → ℂ) (i j : Fin d.D) :
    d.complementGram χ i j =
      (Real.sqrt (d.p i) * Real.sqrt (d.p j) : ℝ) •
        (star ((d.U i : CMatrix N) *ᵥ χ) ⬝ᵥ ((d.U j : CMatrix N) *ᵥ χ)) := by
  classical
  simp only [complementGram, Matrix.mul_apply, Matrix.conjTranspose_apply,
    outputMatrix, Complex.real_smul, Pi.star_apply, RCLike.star_def,
    map_mul, Complex.conj_ofReal, dotProduct, Complex.ofReal_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Normalization of `χ` makes its environment Gram matrix a density matrix. -/
theorem isDensity_complementGram {N : ℕ} {χ : Fin N → ℂ}
    (hχ : IsNormalizedVector χ) (d : RandomUnitaryData N) :
    IsDensity (d.complementGram χ) := by
  refine ⟨Matrix.posSemidef_conjTranspose_mul_self _, ?_⟩
  unfold complementGram
  rw [Matrix.trace_mul_comm, ← d.channel_apply_vectorProjector, d.channel.trace_apply]
  exact (isDensity_vectorProjector hχ).2

/-- The environment Gram matrix and original channel output have equal entropy. -/
theorem vonNeumannEntropy_complementGram {N : ℕ}
    (d : RandomUnitaryData N) (χ : Fin N → ℂ) :
    vonNeumannEntropy (d.complementGram χ) =
      vonNeumannEntropy (d.channel.apply (vectorProjector χ)) := by
  unfold complementGram
  rw [← vonNeumannEntropy_mul_conjTranspose_comm (d.outputMatrix χ),
    ← d.channel_apply_vectorProjector]

/-- The finite Kraus operators of the complementary channel. -/
def complementKraus {N : ℕ} (d : RandomUnitaryData N) (a : Fin N) :
    Matrix (Fin d.D) (Fin N) ℂ :=
  fun i b => (Real.sqrt (d.p i) • (d.U i : CMatrix N)) a b

/-- The complementary random-unitary channel, with a finite Kraus presentation. -/
def complementChannel {N : ℕ} (d : RandomUnitaryData N) : QuantumChannel N d.D where
  kraus := List.ofFn d.complementKraus
  tracePreserving := by
    classical
    have h := d.channel.tracePreserving
    simp only [channel, List.map_ofFn, List.sum_ofFn, Function.comp_def] at h
    simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def]
    ext b c
    have hbc := congr_fun (congr_fun h b) c
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, RCLike.star_def] at hbc ⊢
    simp only [complementKraus]
    rw [Finset.sum_comm]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hbc

@[simp] theorem complementChannel_kraus {N : ℕ} (d : RandomUnitaryData N) :
    d.complementChannel.kraus = List.ofFn d.complementKraus := rfl

/-- Entrywise formula for the complementary channel. -/
@[simp] theorem complementChannel_apply_entry {N : ℕ}
    (d : RandomUnitaryData N) (ρ : CMatrix N) (i j : Fin d.D) :
    d.complementChannel.apply ρ i j =
      Matrix.trace ((Real.sqrt (d.p i) • (d.U i : CMatrix N)) * ρ *
        (Real.sqrt (d.p j) • (d.U j : CMatrix N))ᴴ) := by
  classical
  simp only [complementChannel, QuantumChannel.apply, List.map_ofFn, List.sum_ofFn,
    Function.comp_def, Matrix.sum_apply, Matrix.trace, Matrix.diag_apply]
  apply Finset.sum_congr rfl
  intro a _
  rfl

private theorem trace_smul_mul_vectorProjector {N : ℕ}
    (s t : ℝ) (U V : CMatrix N) (χ : Fin N → ℂ) :
    Matrix.trace ((s • U) * vectorProjector χ * (t • V)ᴴ) =
      (s * t : ℝ) • ((U *ᵥ χ) ⬝ᵥ star (V *ᵥ χ)) := by
  rw [Matrix.conjTranspose_smul]
  simp only [star_trivial, Matrix.mul_smul, vectorProjector, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.star_mulVec, Matrix.smul_mulVec, Matrix.trace_smul,
    Matrix.trace_vecMulVec, smul_dotProduct, Complex.real_smul, Complex.ofReal_mul]
  ring

/-- On a vector projector, the complementary output is the transpose of the Gram matrix. -/
@[simp] theorem complementChannel_apply_vectorProjector {N : ℕ}
    (d : RandomUnitaryData N) (χ : Fin N → ℂ) :
    d.complementChannel.apply (vectorProjector χ) = (d.complementGram χ)ᵀ := by
  classical
  ext i j
  change d.complementChannel.apply (vectorProjector χ) i j = d.complementGram χ j i
  rw [d.complementChannel_apply_entry, d.complementGram_apply,
    trace_smul_mul_vectorProjector]
  rw [dotProduct_comm, mul_comm]

/-- Complementing a pure vector input preserves output entropy. -/
theorem vonNeumannEntropy_complementChannel_apply_vectorProjector {N : ℕ}
    (d : RandomUnitaryData N) (χ : Fin N → ℂ) :
    vonNeumannEntropy (d.complementChannel.apply (vectorProjector χ)) =
      vonNeumannEntropy (d.channel.apply (vectorProjector χ)) := by
  rw [d.complementChannel_apply_vectorProjector]
  have hG : (d.complementGram χ).IsHermitian :=
    Matrix.isHermitian_conjTranspose_mul_self _
  calc
    vonNeumannEntropy (d.complementGram χ)ᵀ =
        vonNeumannEntropy (matrixConj (d.complementGram χ)) := by
      rw [matrixConj_eq_conjTranspose_transpose, hG.eq]
    _ = vonNeumannEntropy (d.complementGram χ) := vonNeumannEntropy_matrixConj _
    _ = vonNeumannEntropy (d.channel.apply (vectorProjector χ)) :=
      d.vonNeumannEntropy_complementGram χ

/-- Complementing a positive-dimensional random-unitary channel preserves minimum output entropy. -/
theorem minOutputEntropy_complementChannel {N : ℕ}
    (hN : 0 < N) (d : RandomUnitaryData N) :
    minOutputEntropy d.complementChannel = minOutputEntropy d.channel := by
  rw [minOutputEntropy_eq_sInf_pure hN d.complementChannel,
    minOutputEntropy_eq_sInf_pure hN d.channel]
  congr 1
  ext s
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨χ, hχ, rfl⟩ := (isPureState_iff_exists_normalized_vectorProjector ρ).mp hρ
    exact ⟨vectorProjector χ, isPureState_vectorProjector hχ,
      d.vonNeumannEntropy_complementChannel_apply_vectorProjector χ⟩
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨χ, hχ, rfl⟩ := (isPureState_iff_exists_normalized_vectorProjector ρ).mp hρ
    exact ⟨vectorProjector χ, isPureState_vectorProjector hχ,
      (d.vonNeumannEntropy_complementChannel_apply_vectorProjector χ).symm⟩

end RandomUnitaryData

end

end Tensorization
