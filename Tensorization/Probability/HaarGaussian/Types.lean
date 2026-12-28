module

public import Tensorization.RelativeEntropy.PureState
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.HaarGaussian

open scoped BigOperators

noncomputable section

abbrev MatrixUnitary (N : ℕ) := unitary (CMatrix N)

abbrev CVector (N : ℕ) := EuclideanSpace ℂ (Fin N)

abbrev CSphere (N : ℕ) := Metric.sphere (0 : CVector N) 1

abbrev NormalizedVector (N : ℕ) :=
  {χ : Fin N → ℂ // IsNormalizedVector χ}

abbrev ProbabilitySimplex (D : ℕ) :=
  {p : Fin D → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

theorem isNormalizedVector_iff_norm_eq_one {N : ℕ} (χ : Fin N → ℂ) :
    IsNormalizedVector χ ↔ ‖WithLp.toLp 2 χ‖ = 1 := by
  have hdot : χ ⬝ᵥ star χ = ((∑ i, ‖χ i‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  change χ ⬝ᵥ star χ = 1 ↔ _
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity : (0 : ℝ) ≤ 1)]
  simp only [one_pow, EuclideanSpace.norm_sq_eq]
  rw [hdot]
  norm_cast

noncomputable def normalizedVectorEquiv (N : ℕ) : NormalizedVector N ≃ᵐ CSphere N where
  toFun χ := ⟨WithLp.toLp 2 χ.1, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact (isNormalizedVector_iff_norm_eq_one χ.1).mp χ.2⟩
  invFun χ := ⟨WithLp.ofLp χ.1, by
    rw [isNormalizedVector_iff_norm_eq_one]
    have hχ : ‖(χ.1 : CVector N)‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using χ.2
    simpa only [WithLp.toLp_ofLp] using hχ⟩
  left_inv χ := by
    apply Subtype.ext
    exact WithLp.ofLp_toLp 2 χ.1
  right_inv χ := by
    apply Subtype.ext
    exact WithLp.toLp_ofLp 2 χ.1
  measurable_toFun :=
    ((WithLp.measurable_toLp 2 (Fin N → ℂ)).comp measurable_subtype_coe).subtype_mk
  measurable_invFun :=
    ((WithLp.measurable_ofLp 2 (Fin N → ℂ)).comp measurable_subtype_coe).subtype_mk

theorem finrank_real_CVector (N : ℕ) : Module.finrank ℝ (CVector N) = 2 * N := by
  rw [finrank_real_of_complex, finrank_euclideanSpace_fin]

end

end Tensorization.HaarGaussian
