module

public import Tensorization.External.Hastings
public import Tensorization.RelativeEntropy.SDPI

import Mathlib.Tactic

@[expose] public section

namespace Tensorization

noncomputable section

open scoped BigOperators ComplexOrder ComplexStarModule

namespace HastingsWitness

/-- The random-unitary channel in a Hastings witness is unital. This is proved
from its Kraus representation, as required by the downstream argument in
arXiv:2608.13204, rather than added to the witness structure. -/
theorem channel_unital (h : HastingsWitness) : h.data.channel.apply 1 = 1 :=
  h.data.channel_apply_one

/-- The entrywise-conjugate channel in a Hastings witness is unital. -/
theorem conjugate_unital (h : HastingsWitness) : h.data.channel.conjugate.apply 1 = 1 :=
  h.data.conjugate_channel_apply_one

@[simp] theorem channel_maximallyMixed (h : HastingsWitness) :
    h.data.channel.apply (maximallyMixed h.N) = maximallyMixed h.N :=
  h.data.channel_apply_maximallyMixed

@[simp] theorem conjugate_maximallyMixed (h : HastingsWitness) :
    h.data.channel.conjugate.apply (maximallyMixed h.N) = maximallyMixed h.N :=
  h.data.conjugate_channel_apply_maximallyMixed

/-- Conjugation preserves the minimum-output-entropy value set. -/
theorem minOutputEntropy_conjugate (h : HastingsWitness) :
    minOutputEntropy h.data.channel.conjugate = minOutputEntropy h.data.channel :=
  Tensorization.minOutputEntropy_conjugate h.data.channel

end HastingsWitness

namespace RelativeEntropy

/-- The state-indexed set of divergences from the uniform reference whose real
supremum is the constant `C` in `eqn::C` of arXiv:2608.13204. -/
noncomputable def uniformDivergenceSet {N : ℕ} (E : QuantumChannel N N) : Set ℝ :=
  {r : ℝ | ∃ ρ : CMatrix N, IsDensity ρ ∧
    r = quantumRelativeEntropy (E.apply ρ) (maximallyMixed N)}

/-- The real supremum over all density inputs, with no bound built into the definition. -/
noncomputable def uniformDivergenceSup {N : ℕ} (E : QuantumChannel N N) : ℝ :=
  sSup (uniformDivergenceSet E)

/-- Positive dimension makes the uniform-divergence value set nonempty. -/
theorem uniformDivergenceSet_nonempty {N : ℕ} (hN : 0 < N) (E : QuantumChannel N N) :
    (uniformDivergenceSet E).Nonempty := by
  exact ⟨quantumRelativeEntropy (E.apply (maximallyMixed N)) (maximallyMixed N),
    maximallyMixed N, isDensity_maximallyMixed hN, rfl⟩

/-- The uniform-reference entropy formula and nonnegativity of output entropy
bound every divergence above by `log N`. -/
theorem uniformDivergenceSet_bddAbove {N : ℕ} (hN : 0 < N) (E : QuantumChannel N N) :
    BddAbove (uniformDivergenceSet E) := by
  refine ⟨Real.log N, ?_⟩
  rintro r ⟨ρ, hρ, rfl⟩
  rw [quantumRelativeEntropy_maximallyMixed hN (E.apply_isDensity hρ)]
  linarith [vonNeumannEntropy_nonneg (E.apply_isDensity hρ)]

/-- Compact attainment for minimum output entropy, established in
`exists_minOutputEntropy`, gives compact attainment for the uniform-divergence
supremum and identifies it with `log N - Hmin(E)`. -/
theorem uniformDivergenceSup_eq_log_sub_minOutputEntropy {N : ℕ}
    (hN : 0 < N) (E : QuantumChannel N N) :
    uniformDivergenceSup E = Real.log N - minOutputEntropy E := by
  obtain ⟨ρ, hρ, hmin, hleast⟩ := exists_minOutputEntropy hN E
  apply le_antisymm
  · apply csSup_le (uniformDivergenceSet_nonempty hN E)
    rintro r ⟨σ, hσ, rfl⟩
    rw [quantumRelativeEntropy_maximallyMixed hN (E.apply_isDensity hσ), hmin]
    linarith [hleast σ hσ]
  · calc
      Real.log N - minOutputEntropy E =
          quantumRelativeEntropy (E.apply ρ) (maximallyMixed N) := by
        rw [quantumRelativeEntropy_maximallyMixed hN (E.apply_isDensity hρ), hmin]
      _ ≤ uniformDivergenceSup E :=
        le_csSup (uniformDivergenceSet_bddAbove hN E) ⟨ρ, hρ, rfl⟩

/-- The uniform-divergence supremum is attained at a density input. -/
theorem exists_uniformDivergence_eq_sup {N : ℕ} (hN : 0 < N) (E : QuantumChannel N N) :
    ∃ ρ : CMatrix N, IsDensity ρ ∧
      uniformDivergenceSup E = quantumRelativeEntropy (E.apply ρ) (maximallyMixed N) ∧
      ∀ σ : CMatrix N, IsDensity σ →
        quantumRelativeEntropy (E.apply σ) (maximallyMixed N) ≤
          quantumRelativeEntropy (E.apply ρ) (maximallyMixed N) := by
  obtain ⟨ρ, hρ, hmin, hleast⟩ := exists_minOutputEntropy hN E
  refine ⟨ρ, hρ, ?_, ?_⟩
  · rw [uniformDivergenceSup_eq_log_sub_minOutputEntropy hN E,
      quantumRelativeEntropy_maximallyMixed hN (E.apply_isDensity hρ), hmin]
  · intro σ hσ
    rw [quantumRelativeEntropy_maximallyMixed hN (E.apply_isDensity hσ),
      quantumRelativeEntropy_maximallyMixed hN (E.apply_isDensity hρ)]
    linarith [hleast σ hσ]

/-- Conjugate channels have the same uniform-divergence supremum, proved through
minimum output entropy rather than assumed in the Hastings interface. -/
theorem uniformDivergenceSup_conjugate {N : ℕ} (hN : 0 < N) (E : QuantumChannel N N) :
    uniformDivergenceSup E.conjugate = uniformDivergenceSup E := by
  rw [uniformDivergenceSup_eq_log_sub_minOutputEntropy hN E.conjugate,
    uniformDivergenceSup_eq_log_sub_minOutputEntropy hN E,
    minOutputEntropy_conjugate]

/-- The bounded, nonempty divergence value set has nonnegative supremum. -/
theorem uniformDivergenceSup_nonneg {N : ℕ} (hN : 0 < N) (E : QuantumChannel N N) :
    0 ≤ uniformDivergenceSup E := by
  have hρ : IsDensity (maximallyMixed N) := isDensity_maximallyMixed hN
  have hle := le_csSup (uniformDivergenceSet_bddAbove hN E)
    (show quantumRelativeEntropy (E.apply (maximallyMixed N)) (maximallyMixed N) ∈
      uniformDivergenceSet E from ⟨maximallyMixed N, hρ, rfl⟩)
  exact (quantumRelativeEntropy_nonneg (E.apply_isDensity hρ)
    (isFullRankDensity_maximallyMixed hN)).trans hle

/-- The constant `C` from arXiv:2608.13204 `eqn::C`, as the real supremum of
`D(Eρ || π_N)` over all density matrices. -/
noncomputable def C (h : HastingsWitness) : ℝ := uniformDivergenceSup h.data.channel

/-- The joint divergence in arXiv:2608.13204 `lem::hastings_coro`. -/
noncomputable def Djoint (h : HastingsWitness) : ℝ :=
  quantumRelativeEntropy
    ((h.data.channel.tensor h.data.channel.conjugate).apply (maximallyEntangled h.N))
    (tensorMatrix (maximallyMixed h.N) (maximallyMixed h.N))

@[simp] theorem C_eq_log_sub_minOutputEntropy (h : HastingsWitness) :
    C h = Real.log h.N - minOutputEntropy h.data.channel :=
  uniformDivergenceSup_eq_log_sub_minOutputEntropy h.N_pos h.data.channel

@[simp] theorem Djoint_eq (h : HastingsWitness) :
    Djoint h = 2 * Real.log h.N - vonNeumannEntropy
      ((h.data.channel.tensor h.data.channel.conjugate).apply (maximallyEntangled h.N)) := by
  rw [Djoint, quantumRelativeEntropy_tensor_maximallyMixed h.N_pos]
  exact (h.data.channel.tensor h.data.channel.conjugate).apply_isDensity
    (isDensity_maximallyEntangled h.N_pos)

/-- The strict divergence comparison of `lem::hastings_coro` in arXiv:2608.13204,
derived from the witness's strict maximally entangled output-entropy inequality
(`h.strict`). -/
theorem Djoint_gt_two_mul_C (h : HastingsWitness) : Djoint h > 2 * C h := by
  rw [Djoint_eq, C_eq_log_sub_minOutputEntropy]
  linarith [h.strict]

theorem C_nonneg (h : HastingsWitness) : 0 ≤ C h :=
  uniformDivergenceSup_nonneg h.N_pos h.data.channel

theorem Djoint_pos (h : HastingsWitness) : 0 < Djoint h := by
  linarith [Djoint_gt_two_mul_C h, C_nonneg h]

/-- If the uniform-divergence supremum vanishes, faithfulness against the
full-rank maximally mixed reference forces the channel to be a replacer on every
density input. -/
theorem apply_eq_maximallyMixed_of_uniformDivergenceSup_eq_zero {N : ℕ}
    (hN : 0 < N) (E : QuantumChannel N N) (hC : uniformDivergenceSup E = 0)
    {ρ : CMatrix N} (hρ : IsDensity ρ) : E.apply ρ = maximallyMixed N := by
  have hle : quantumRelativeEntropy (E.apply ρ) (maximallyMixed N) ≤
      uniformDivergenceSup E :=
    le_csSup (uniformDivergenceSet_bddAbove hN E) ⟨ρ, hρ, rfl⟩
  have hnonneg := quantumRelativeEntropy_nonneg (E.apply_isDensity hρ)
    (isFullRankDensity_maximallyMixed hN)
  have hzero : quantumRelativeEntropy (E.apply ρ) (maximallyMixed N) = 0 := by
    rw [hC] at hle
    exact le_antisymm hle hnonneg
  exact (quantumRelativeEntropy_eq_zero_iff (E.apply_isDensity hρ)
    (isFullRankDensity_maximallyMixed hN)).mp hzero

/-- A density-state replacer action extends to every Hermitian matrix.  A small
full-rank perturbation in the traceless direction makes both endpoints density
matrices; linearity and the positive perturbation scale then kill that direction. -/
private theorem apply_hermitian_eq_trace_smul_of_uniformDivergenceSup_eq_zero {N : ℕ}
    (hN : 0 < N) (E : QuantumChannel N N) (hC : uniformDivergenceSup E = 0)
    {H : CMatrix N} (hH : H.IsHermitian) :
    E.apply H = Matrix.trace H • maximallyMixed N := by
  let π : CMatrix N := maximallyMixed N
  let A : CMatrix N := H - (Matrix.trace H).re • π
  have hπ : IsFullRankDensity π := isFullRankDensity_maximallyMixed hN
  have htr_im : (Matrix.trace H).im = 0 := by
    rw [hH.trace_eq_sum_eigenvalues]
    simp
  have htr : Matrix.trace H = ((Matrix.trace H).re : ℂ) := by
    apply Complex.ext <;> simp [htr_im]
  have hA : A.IsHermitian :=
    hH.sub (hπ.1.1.isHermitian.smul (IsSelfAdjoint.all _))
  have htrA : Matrix.trace A = 0 := by
    simp only [A, Matrix.trace_sub, Matrix.trace_smul, hπ.1.2,
      Complex.real_smul, mul_one]
    rw [htr]
    exact sub_self _
  obtain ⟨t, ht, hpos⟩ := exists_pos_add_smul_posSemidef hπ hA
  have hρ : IsDensity (π + t • A) := by
    refine ⟨hpos, ?_⟩
    rw [Matrix.trace_add, Matrix.trace_smul, hπ.1.2, htrA]
    simp
  have hπout : E.apply π = π :=
    apply_eq_maximallyMixed_of_uniformDivergenceSup_eq_zero hN E hC hπ.1
  have hρout := apply_eq_maximallyMixed_of_uniformDivergenceSup_eq_zero hN E hC hρ
  rw [E.map_add, E.map_smul, hπout] at hρout
  change π + t • E.apply A = π at hρout
  have htEA : t • E.apply A = 0 := by
    apply add_left_cancel (a := π)
    exact hρout.trans (add_zero π).symm
  have hEA : E.apply A = 0 := (smul_eq_zero.mp htEA).resolve_left ht.ne'
  calc
    E.apply H = E.apply (A + (Matrix.trace H).re • π) := by
      congr 1
      dsimp [A]
      abel
    _ = ((Matrix.trace H).re : ℂ) • π := by
      rw [E.map_add, E.map_smul, hEA, hπout, zero_add]
      exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
    _ = Matrix.trace H • maximallyMixed N := by rw [← htr]

/-- The local replacer action extends from density matrices to arbitrary complex
matrices via the self-adjoint real and imaginary parts. -/
theorem apply_eq_trace_smul_maximallyMixed_of_uniformDivergenceSup_eq_zero {N : ℕ}
    (hN : 0 < N) (E : QuantumChannel N N) (hC : uniformDivergenceSup E = 0)
    (X : CMatrix N) : E.apply X = Matrix.trace X • maximallyMixed N := by
  let A : CMatrix N := (realPart X : CMatrix N)
  let B : CMatrix N := (imaginaryPart X : CMatrix N)
  have hA : A.IsHermitian := by
    have h := (realPart X).property
    change IsSelfAdjoint (realPart X : CMatrix N) at h
    exact h.isHermitian
  have hB : B.IsHermitian := by
    have h := (imaginaryPart X).property
    change IsSelfAdjoint (imaginaryPart X : CMatrix N) at h
    exact h.isHermitian
  have hdecomp : A + Complex.I • B = X := realPart_add_I_smul_imaginaryPart X
  calc
    E.apply X = E.apply (A + Complex.I • B) := by rw [hdecomp]
    _ = E.apply A + Complex.I • E.apply B := by rw [E.map_add, E.map_smul]
    _ = Matrix.trace A • maximallyMixed N +
        Complex.I • (Matrix.trace B • maximallyMixed N) := by
      rw [apply_hermitian_eq_trace_smul_of_uniformDivergenceSup_eq_zero hN E hC hA,
        apply_hermitian_eq_trace_smul_of_uniformDivergenceSup_eq_zero hN E hC hB]
    _ = Matrix.trace (A + Complex.I • B) • maximallyMixed N := by
      rw [Matrix.trace_add, Matrix.trace_smul, add_smul, smul_smul]
      rfl
    _ = Matrix.trace X • maximallyMixed N := by rw [hdecomp]

private theorem tensorMatrix_single' {N : ℕ} (i₁ j₁ i₂ j₂ : Fin N) (a b : ℂ) :
    tensorMatrix (Matrix.single i₁ j₁ a) (Matrix.single i₂ j₂ b) =
      Matrix.single ((tensorFinEquiv N N).symm (i₁, i₂))
        ((tensorFinEquiv N N).symm (j₁, j₂)) (a * b) := by
  rw [tensorMatrix, Matrix.single_kronecker_single]
  ext i j
  simp [Matrix.reindex_apply, Matrix.single, Equiv.symm_apply_eq]

/-- Tensor extensionality for two local replacers: on every global matrix the
output is the trace times the tensor product of the two replacement states. -/
private theorem tensor_apply_eq_trace_smul_maximallyMixed {N : ℕ}
    (E F : QuantumChannel N N)
    (hE : ∀ X : CMatrix N, E.apply X = Matrix.trace X • maximallyMixed N)
    (hF : ∀ X : CMatrix N, F.apply X = Matrix.trace X • maximallyMixed N)
    (X : CMatrix (N * N)) :
    (E.tensor F).apply X = Matrix.trace X •
      tensorMatrix (maximallyMixed N) (maximallyMixed N) := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hX hY => simp [hX, hY, add_smul]
  | h_std_basis i j x =>
      obtain ⟨⟨i₁, i₂⟩, rfl⟩ := (tensorFinEquiv N N).symm.surjective i
      obtain ⟨⟨j₁, j₂⟩, rfl⟩ := (tensorFinEquiv N N).symm.surjective j
      have hs := tensorMatrix_single' i₁ j₁ i₂ j₂ x 1
      simp only [mul_one] at hs
      rw [← hs, QuantumChannel.apply_tensor, hE, hF,
        tensorMatrix_smul_left, tensorMatrix_smul_right, smul_smul]
      by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;>
        simp [h₁, h₂]

/-- In the repaired proof of the `C = 0` case, both the channel and its conjugate
are local replacers, so their tensor sends the maximally entangled state to
`π_N ⊗ π_N`. -/
theorem joint_apply_eq_tensor_maximallyMixed_of_C_eq_zero (h : HastingsWitness)
    (hC : C h = 0) :
    (h.data.channel.tensor h.data.channel.conjugate).apply (maximallyEntangled h.N) =
      tensorMatrix (maximallyMixed h.N) (maximallyMixed h.N) := by
  have hE : ∀ X : CMatrix h.N,
      h.data.channel.apply X = Matrix.trace X • maximallyMixed h.N :=
    apply_eq_trace_smul_maximallyMixed_of_uniformDivergenceSup_eq_zero
      h.N_pos h.data.channel hC
  have hCbar : uniformDivergenceSup h.data.channel.conjugate = 0 := by
    rw [uniformDivergenceSup_conjugate h.N_pos h.data.channel]
    exact hC
  have hEbar : ∀ X : CMatrix h.N,
      h.data.channel.conjugate.apply X = Matrix.trace X • maximallyMixed h.N :=
    apply_eq_trace_smul_maximallyMixed_of_uniformDivergenceSup_eq_zero
      h.N_pos h.data.channel.conjugate hCbar
  have hout := tensor_apply_eq_trace_smul_maximallyMixed
    h.data.channel h.data.channel.conjugate hE hEbar (maximallyEntangled h.N)
  rw [(isDensity_maximallyEntangled h.N_pos).2, one_smul] at hout
  exact hout

/-- Repair of the positivity step needed for `eqn::beta` in arXiv:2608.13204.
If `C = 0`, faithfulness makes both conjugate channels replacers onto `π_N`.
Linear extension and tensor extensionality then give `Djoint = 0`, contradicting
the strict joint entropy inequality. -/
theorem C_pos (h : HastingsWitness) : 0 < C h := by
  by_contra hnot
  have hC : C h = 0 := le_antisymm (le_of_not_gt hnot) (C_nonneg h)
  have hjoint := joint_apply_eq_tensor_maximallyMixed_of_C_eq_zero h hC
  have hzero : Djoint h = 0 := by
    rw [Djoint, hjoint]
    exact quantumRelativeEntropy_self
      (tensorMatrix_isDensity (isDensity_maximallyMixed h.N_pos)
        (isDensity_maximallyMixed h.N_pos)).1.isHermitian
  exact (Djoint_pos h).ne' hzero

/-- The ratio `β` from arXiv:2608.13204 `eqn::beta`, defined only after
`C_pos` has established a positive denominator. -/
noncomputable def beta (h : HastingsWitness) : ℝ := Djoint h / (2 * C h)

theorem beta_eq (h : HastingsWitness) : beta h = Djoint h / (2 * C h) := rfl

theorem beta_gt_one (h : HastingsWitness) : 1 < beta h := by
  rw [beta_eq, lt_div_iff₀ (mul_pos (by norm_num) (C_pos h))]
  simpa only [one_mul] using Djoint_gt_two_mul_C h

/-- The intermediate slope `q` used in the later asymptotic comparison. -/
noncomputable def q (h : HastingsWitness) : ℝ := (1 + beta h) / 2

theorem q_eq (h : HastingsWitness) : q h = (1 + beta h) / 2 := rfl

theorem one_lt_q (h : HastingsWitness) : 1 < q h := by
  rw [q_eq]
  linarith [beta_gt_one h]

theorem q_lt_beta (h : HastingsWitness) : q h < beta h := by
  rw [q_eq]
  linarith [beta_gt_one h]

end RelativeEntropy

end

end Tensorization
