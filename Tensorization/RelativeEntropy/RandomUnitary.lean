module

public import Tensorization.RelativeEntropy.MinOutput

import Mathlib.Tactic

@[expose] public section

namespace Tensorization

noncomputable section

open scoped BigOperators ComplexOrder _root_.Matrix

/-- A finite ensemble of probabilities and unitary matrices on an `N`-dimensional system. -/
structure RandomUnitaryData (N : ℕ) where
  D : ℕ
  p : Fin D → ℝ
  p_nonneg : ∀ i, 0 ≤ p i
  p_sum : ∑ i, p i = 1
  U : Fin D → unitary (CMatrix N)

namespace RandomUnitaryData

private theorem unitary_conjTranspose_mul {N : ℕ} (U : unitary (CMatrix N)) :
    (U : CMatrix N)ᴴ * (U : CMatrix N) = 1 := by
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
    Unitary.coe_star_mul_self U

private theorem unitary_mul_conjTranspose {N : ℕ} (U : unitary (CMatrix N)) :
    (U : CMatrix N) * (U : CMatrix N)ᴴ = 1 := by
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
    Unitary.coe_mul_star_self U

/-- The random-unitary channel with Kraus operators `sqrt(p_i) • U_i`. -/
def channel {N : ℕ} (d : RandomUnitaryData N) : QuantumChannel N N where
  kraus := List.ofFn fun i => Real.sqrt (d.p i) • (d.U i : CMatrix N)
  tracePreserving := by
    simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def]
    calc
      (∑ i, ((Real.sqrt (d.p i) • (d.U i : CMatrix N))ᴴ *
          Real.sqrt (d.p i) • (d.U i : CMatrix N))) =
          ∑ i, d.p i • (1 : CMatrix N) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Matrix.conjTranspose_smul]
        simp only [star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Real.mul_self_sqrt (d.p_nonneg i), unitary_conjTranspose_mul]
      _ = 1 := by rw [← Finset.sum_smul, d.p_sum, one_smul]

@[simp] theorem channel_kraus {N : ℕ} (d : RandomUnitaryData N) :
    d.channel.kraus = List.ofFn (fun i =>
      Real.sqrt (d.p i) • (d.U i : CMatrix N)) := rfl

/-- The exact action of a random-unitary channel as its finite unitary mixture. -/
@[simp] theorem channel_apply {N : ℕ} (d : RandomUnitaryData N) (ρ : CMatrix N) :
    d.channel.apply ρ = ∑ i, d.p i •
      ((d.U i : CMatrix N) * ρ * (d.U i : CMatrix N)ᴴ) := by
  simp only [channel, QuantumChannel.apply, List.map_ofFn, List.sum_ofFn,
    Function.comp_def]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.conjTranspose_smul]
  simp only [star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt (d.p_nonneg i)]

/-- A random-unitary channel is unital, including in zero matrix dimension. -/
@[simp] theorem channel_apply_one {N : ℕ} (d : RandomUnitaryData N) :
    d.channel.apply 1 = 1 := by
  rw [channel_apply]
  calc
    (∑ i, d.p i • ((d.U i : CMatrix N) * 1 * (d.U i : CMatrix N)ᴴ)) =
        ∑ i, d.p i • (1 : CMatrix N) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.mul_one, unitary_mul_conjTranspose]
    _ = 1 := by rw [← Finset.sum_smul, d.p_sum, one_smul]

/-- A random-unitary channel preserves the maximally mixed matrix. -/
@[simp] theorem channel_apply_maximallyMixed {N : ℕ} (d : RandomUnitaryData N) :
    d.channel.apply (maximallyMixed N) = maximallyMixed N := by
  rw [maximallyMixed, d.channel.map_smul, d.channel_apply_one]

/-- The same probability ensemble with every unitary conjugated entrywise. -/
def conjugate {N : ℕ} (d : RandomUnitaryData N) : RandomUnitaryData N where
  D := d.D
  p := d.p
  p_nonneg := d.p_nonneg
  p_sum := d.p_sum
  U := fun i => ⟨matrixConj (d.U i : CMatrix N),
    Unitary.map_mem (matrixConjStarAlgEquiv N).toStarAlgHom (d.U i).prop⟩

@[simp] theorem conjugate_U {N : ℕ} (d : RandomUnitaryData N) (i : Fin d.D) :
    (d.conjugate.U i : CMatrix N) = matrixConj (d.U i : CMatrix N) := rfl

/-- Entrywise conjugation of the ensemble agrees with conjugating its Kraus channel. -/
@[simp] theorem conjugate_channel {N : ℕ} (d : RandomUnitaryData N) :
    d.conjugate.channel = d.channel.conjugate := by
  cases d with
  | mk D p hp₀ hp U =>
      simp [conjugate, channel, QuantumChannel.conjugate, List.map_ofFn,
        Function.comp_def]

/-- The conjugate channel acts by conjugating the original channel's input and output. -/
@[simp] theorem conjugate_channel_apply {N : ℕ} (d : RandomUnitaryData N)
    (X : CMatrix N) :
    d.channel.conjugate.apply (matrixConj X) = matrixConj (d.channel.apply X) :=
  QuantumChannel.conjugate_apply d.channel X

@[simp] theorem conjugate_channel_apply_one {N : ℕ} (d : RandomUnitaryData N) :
    d.channel.conjugate.apply 1 = 1 := by
  rw [← d.conjugate_channel]
  exact d.conjugate.channel_apply_one

@[simp] theorem conjugate_channel_apply_maximallyMixed {N : ℕ}
    (d : RandomUnitaryData N) :
    d.channel.conjugate.apply (maximallyMixed N) = maximallyMixed N := by
  rw [← d.conjugate_channel]
  exact d.conjugate.channel_apply_maximallyMixed

private theorem isDensity_unitary_conjugate {N : ℕ} {ρ : CMatrix N}
    (hρ : IsDensity ρ) (U : unitary (CMatrix N)) :
    IsDensity ((U : CMatrix N) * ρ * (U : CMatrix N)ᴴ) := by
  refine ⟨hρ.1.mul_mul_conjTranspose_same (U : CMatrix N), ?_⟩
  rw [Matrix.trace_mul_cycle, unitary_conjTranspose_mul, Matrix.one_mul, hρ.2]

/-- Random-unitary action increases entropy, by finite entropy concavity and
unitary invariance of entropy. -/
theorem entropy_le_channel {N : ℕ} (d : RandomUnitaryData N) {ρ : CMatrix N}
    (hρ : IsDensity ρ) :
    vonNeumannEntropy ρ ≤ vonNeumannEntropy (d.channel.apply ρ) := by
  let ρU : Fin d.D → CMatrix N := fun i =>
    (d.U i : CMatrix N) * ρ * (d.U i : CMatrix N)ᴴ
  have hρU : ∀ i, IsDensity (ρU i) := fun i =>
    isDensity_unitary_conjugate hρ (d.U i)
  have hconc : (∑ i, d.p i * vonNeumannEntropy (ρU i)) ≤
      vonNeumannEntropy (∑ i, d.p i • ρU i) :=
    entropy_concave d.p ρU d.p_nonneg d.p_sum hρU
  calc
    vonNeumannEntropy ρ = ∑ i, d.p i * vonNeumannEntropy ρ := by
      rw [← Finset.sum_mul, d.p_sum, one_mul]
    _ = ∑ i, d.p i * vonNeumannEntropy (ρU i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show vonNeumannEntropy (ρU i) = vonNeumannEntropy ρ by
        simpa only [ρU, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
          vonNeumannEntropy_unitary_conjugate hρ.1.isHermitian (d.U i)]
    _ ≤ vonNeumannEntropy (∑ i, d.p i • ρU i) := hconc
    _ = vonNeumannEntropy (d.channel.apply ρ) := by rw [d.channel_apply]

/-- Special contraction for a random-unitary channel against the uniform
reference.  This uses only entropy concavity and unitary entropy invariance. -/
theorem quantumRelativeEntropy_maximallyMixed_le {N : ℕ}
    (d : RandomUnitaryData N) {ρ : CMatrix N} (hρ : IsDensity ρ) :
    quantumRelativeEntropy (d.channel.apply ρ) (maximallyMixed N) ≤
      quantumRelativeEntropy ρ (maximallyMixed N) := by
  have hN : 0 < N := hρ.pos_dimension
  have hout : IsDensity (d.channel.apply ρ) := d.channel.apply_isDensity hρ
  rw [quantumRelativeEntropy_maximallyMixed hN hout,
    quantumRelativeEntropy_maximallyMixed hN hρ]
  linarith [d.entropy_le_channel hρ]

/-- Entropy increase for the entrywise-conjugate random-unitary channel. -/
theorem entropy_le_conjugate_channel {N : ℕ} (d : RandomUnitaryData N)
    {ρ : CMatrix N} (hρ : IsDensity ρ) :
    vonNeumannEntropy ρ ≤ vonNeumannEntropy (d.channel.conjugate.apply ρ) := by
  rw [← d.conjugate_channel]
  exact d.conjugate.entropy_le_channel hρ

/-- Uniform-reference contraction for the entrywise-conjugate channel. -/
theorem conjugate_quantumRelativeEntropy_maximallyMixed_le {N : ℕ}
    (d : RandomUnitaryData N) {ρ : CMatrix N} (hρ : IsDensity ρ) :
    quantumRelativeEntropy (d.channel.conjugate.apply ρ) (maximallyMixed N) ≤
      quantumRelativeEntropy ρ (maximallyMixed N) := by
  rw [← d.conjugate_channel]
  exact d.conjugate.quantumRelativeEntropy_maximallyMixed_le hρ

end RandomUnitaryData

end

end Tensorization
