module

public import Tensorization.Core.Kraus
public import Tensorization.Core.Qubit

@[expose] public section

namespace Tensorization

noncomputable section

open scoped ComplexOrder Matrix

/-- The no-jump Kraus operator of the qubit amplitude-damping channel. -/
def dampingK0 (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, Real.sqrt (1 - γ)]

/-- The jump Kraus operator of the qubit amplitude-damping channel. -/
def dampingK1 (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Real.sqrt γ; 0, 0]

/-- The amplitude-damping channel from arXiv:2608.13204, `prop::chisq`, Step 1. -/
def amplitudeDamping (γ : ℝ) (hγ : 0 ≤ γ ∧ γ ≤ 1) : QuantumChannel 2 2 where
  kraus := [dampingK0 γ, dampingK1 γ]
  tracePreserving := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dampingK0, dampingK1, Matrix.mul_apply, Fin.sum_univ_two,
        ← Complex.ofReal_mul, Real.mul_self_sqrt hγ.1,
        Real.mul_self_sqrt (sub_nonneg.mpr hγ.2)]

/-- The action on the identity used in `prop::chisq`, Step 1, in arXiv:2608.13204. -/
theorem amplitudeDamping_apply_one (γ : ℝ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    (amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩).apply 1 =
      !![(((1 + γ : ℝ)) : ℂ), 0; 0, (((1 - γ : ℝ)) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [QuantumChannel.apply, amplitudeDamping, dampingK0, dampingK1,
      Fin.sum_univ_two, Matrix.vecMul, dotProduct, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hγ₀.le, Real.mul_self_sqrt (sub_nonneg.mpr hγ₁.le)]

/-- The amplitude-damping action on the Pauli `X` matrix. -/
theorem amplitudeDamping_apply_X_of_bounds (γ : ℝ) (hγ : 0 ≤ γ ∧ γ ≤ 1) :
    (amplitudeDamping γ hγ).apply pauliX =
      (Real.sqrt (1 - γ) : ℂ) • pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [QuantumChannel.apply, amplitudeDamping, dampingK0, dampingK1, pauliX,
      Fin.sum_univ_two, Matrix.vecMul, dotProduct]

/-- The amplitude-damping action on the Pauli `Y` matrix. -/
theorem amplitudeDamping_apply_Y (γ : ℝ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    (amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩).apply pauliY =
      (Real.sqrt (1 - γ) : ℂ) • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [QuantumChannel.apply, amplitudeDamping, dampingK0, dampingK1, pauliY,
      Fin.sum_univ_two, Matrix.vecMul, dotProduct];
    ring

/-- The amplitude-damping action on the Pauli `Z` matrix. -/
theorem amplitudeDamping_apply_Z (γ : ℝ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    (amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩).apply pauliZ =
      (((1 - γ : ℝ)) : ℂ) • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [QuantumChannel.apply, amplitudeDamping, dampingK0, dampingK1, pauliZ,
      Fin.sum_univ_two, Matrix.vecMul, dotProduct, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hγ₀.le, Real.mul_self_sqrt (sub_nonneg.mpr hγ₁.le)];
    ring

def amplitudeDamping_apply_X_spec : Prop :=
  ∀ (γ : ℝ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1),
    (amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩).apply pauliX =
      (Real.sqrt (1 - γ) : ℂ) • pauliX

def amplitudeDamping_reference_spec : Prop :=
  ∀ (γ s : ℝ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1),
    (amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩).apply (qubitSigma s) =
      qubitSigma (γ + s - γ * s)

/-- Proved export of `amplitudeDamping_apply_X_spec`. -/
theorem amplitudeDamping_apply_X : amplitudeDamping_apply_X_spec := by
  intro γ hγ₀ hγ₁
  exact amplitudeDamping_apply_X_of_bounds γ ⟨hγ₀.le, hγ₁.le⟩

/-- The reference-state action in arXiv:2608.13204, `prop::chisq`, Step 1. -/
theorem amplitudeDamping_reference : amplitudeDamping_reference_spec := by
  intro γ s hγ₀ hγ₁
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [QuantumChannel.apply, amplitudeDamping, dampingK0, dampingK1, qubitSigma,
      Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  all_goals ring_nf
  all_goals simp [← Complex.ofReal_pow, Real.sq_sqrt hγ₀.le,
    Real.sq_sqrt (sub_nonneg.mpr hγ₁.le)]
  ring

/-- Amplitude damping keeps the reference family full-rank for interior parameters. -/
theorem amplitudeDamping_reference_isFullRankDensity {γ s : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hs₀ : -1 < s) (hs₁ : s < 1) :
    IsFullRankDensity ((amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩).apply (qubitSigma s)) := by
  rw [amplitudeDamping_reference γ s hγ₀ hγ₁]
  apply qubitSigma_isFullRankDensity
  · have hpos : 0 < γ * (1 - s) := mul_pos hγ₀ (by linarith)
    nlinarith
  · have hpos : 0 < (1 - γ) * (1 - s) := mul_pos (by linarith) (by linarith)
    nlinarith

end

end Tensorization
