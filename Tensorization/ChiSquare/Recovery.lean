module

public import Tensorization.ChiSquare.Half
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace Tensorization

noncomputable section

open scoped ComplexOrder MatrixOrder Matrix

/-- The inverse half-weight metric is square-root conjugation. -/
theorem OmegaInverse_kappaHalf_apply {n : ℕ} {σ A : CMatrix n} (hσ : σ.PosDef) :
    OmegaInverse kappaHalf σ A = CFC.sqrt σ * A * CFC.sqrt σ := by
  let S := CFC.sqrt σ
  have hSunit : IsUnit S := CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr hσ.isStrictlyPositive
  have hdet := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  apply (show Function.Injective (Omega kappaHalf σ) from
    fun X Y h => by
      have h' := congrArg (fun Z => OmegaInverse kappaHalf σ Z) h
      change OmegaInverse kappaHalfWeight.toFun σ (Omega kappaHalfWeight.toFun σ X) =
        OmegaInverse kappaHalfWeight.toFun σ (Omega kappaHalfWeight.toFun σ Y) at h'
      simpa only [OmegaInverse_Omega kappaHalfWeight hσ] using h')
  change Omega kappaHalfWeight.toFun σ (OmegaInverse kappaHalfWeight.toFun σ A) = _
  rw [Omega_OmegaInverse kappaHalfWeight hσ, Omega_kappaHalf hσ]
  change A = S⁻¹ * (S * A * S) * S⁻¹
  calc
    A = 1 * A * 1 := by simp
    _ = (S⁻¹ * S) * A * (S * S⁻¹) := by
      rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet]
    _ = S⁻¹ * (S * A * S) * S⁻¹ := by simp only [Matrix.mul_assoc]

/-- At the half weight, `Upsilon` is exactly the Petz recovery channel composed
with the original channel. -/
theorem Upsilon_kappaHalf_eq_petzRecovery {n m : ℕ} (E : QuantumChannel n m)
    {σ : CMatrix n} (hσ : σ.PosDef) (hEσ : (E.apply σ).PosDef) (A : CMatrix n) :
    Upsilon kappaHalf E σ A =
      (E.petzRecovery hσ hEσ).apply (E.apply A) := by
  let S := CFC.sqrt σ
  let T := (CFC.sqrt (E.apply σ))⁻¹
  have hS : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian
  have hT : T.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (E.apply σ))).isHermitian.inv
  change (CFC.sqrt σ).IsHermitian at hS
  change ((CFC.sqrt (E.apply σ))⁻¹).IsHermitian at hT
  rw [Upsilon_apply, Omega_kappaHalf hEσ, OmegaInverse_kappaHalf_apply hσ,
    QuantumChannel.petzRecovery_apply]
  change S * E.adjoint (T * E.apply A * T) * S = _
  rw [QuantumChannel.adjoint_apply]
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro K _
  simp only [QuantumChannel.petzRecoveryKraus, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hT.eq, hS.eq]
  change S * (Kᴴ * (T * E.apply A * T) * K) * S =
    S * Kᴴ * T * E.apply A * (T * (K * S))
  simp only [Matrix.mul_assoc]

/-- The recovery coefficient is at most one by the internally proved general
chi-square DPI; this does not use adjoint unitality as trace preservation. -/
theorem chiSquareStateSDPI_recovery_le_one {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) {σ : CMatrix n} (hσ : IsFullRankDensity σ)
    (hEσ : (E.apply σ).PosDef) :
    chiSqStateSDPI κ (E.petzRecovery hσ.2 hEσ) (E.apply σ) ≤ 1 := by
  let R := E.petzRecovery hσ.2 hEσ
  have hRσ : R.apply (E.apply σ) = σ := E.petzRecovery_apply_output hσ.2 hEσ
  have hRin : IsFullRankDensity (E.apply σ) := by
    refine ⟨⟨E.apply_posSemidef hσ.1.1, ?_⟩, hEσ⟩
    rw [E.trace_apply, hσ.1.2]
  apply chiSqStateSDPI_le_one κ R hRin
  rw [hRσ]
  exact hσ.2

/-- The Petz comparison from arXiv:1904.06562. In dimension at least two the
half-weight spectral direction supplies the mixed-weight Rayleigh estimates;
zero and one are handled without any division. -/
theorem chiSquareHalf_sq_le_mul_recovery {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) {σ : CMatrix n} (hσ : IsFullRankDensity σ)
    (hEσ : (E.apply σ).PosDef) :
    (chiSqStateSDPI kappaHalfWeight E σ)^2 ≤
      chiSqStateSDPI κ E σ *
        chiSqStateSDPI κ (E.petzRecovery hσ.2 hEσ) (E.apply σ) := by
  let R := E.petzRecovery hσ.2 hEσ
  have hRσ : R.apply (E.apply σ) = σ := E.petzRecovery_apply_output hσ.2 hEσ
  have hRin : IsFullRankDensity (E.apply σ) := by
    refine ⟨⟨E.apply_posSemidef hσ.1.1, ?_⟩, hEσ⟩
    rw [E.trace_apply, hσ.1.2]
  have hRout : (R.apply (E.apply σ)).PosDef := by rw [hRσ]; exact hσ.2
  have hRnonneg : 0 ≤ chiSqStateSDPI κ R (E.apply σ) :=
    chiSqStateSDPI_nonneg κ R hRin hRout
  have hEnonneg : 0 ≤ chiSqStateSDPI κ E σ :=
    chiSqStateSDPI_nonneg κ E hσ hEσ
  by_cases hn : 2 ≤ n
  · obtain ⟨V, hV, htr, hVne, heig, _⟩ :=
      exists_chiSqStateSDPI_eigendirection hn kappaHalfWeight E hσ hEσ
    have hηnonneg : 0 ≤ chiSqStateSDPI kappaHalfWeight E σ :=
      chiSqStateSDPI_nonneg kappaHalfWeight E hσ hEσ
    by_cases hη : chiSqStateSDPI kappaHalfWeight E σ = 0
    · rw [hη]
      norm_num
      exact mul_nonneg hEnonneg hRnonneg
    · have hηpos : 0 < chiSqStateSDPI kappaHalfWeight E σ :=
        lt_of_le_of_ne hηnonneg (Ne.symm hη)
      have hrec : R.apply (E.apply V) = chiSqStateSDPI kappaHalfWeight E σ • V := by
        rw [← Upsilon_kappaHalf_eq_petzRecovery E hσ.2 hEσ]
        exact heig
      have hEVne : E.apply V ≠ 0 := by
        intro hEV
        have hscale : chiSqStateSDPI kappaHalfWeight E σ • V = 0 := by
          calc
            _ = R.apply (E.apply V) := hrec.symm
            _ = 0 := by rw [hEV]; exact R.map_zero
        rcases smul_eq_zero.mp hscale with hzero | hzero
        · exact hη hzero
        · exact hVne hzero
      have hEV : (E.apply V).IsHermitian := by
        change (E.apply V)ᴴ = E.apply V
        rw [← E.apply_conjTranspose, hV.eq]
      have hEVtr : Matrix.trace (E.apply V) = 0 := by rw [E.trace_apply, htr]
      have hfirst := chiSqForm_le_chiSqStateSDPI_mul κ E hσ hEσ hV htr hVne
      have hsecond := chiSqForm_le_chiSqStateSDPI_mul κ R hRin hRout hEV hEVtr hEVne
      rw [hRσ, hrec, chiSqForm_smul] at hsecond
      have hD : 0 < chiSqForm κ.toFun σ V := chiSqForm_pos κ hσ.2 hV hVne
      have hmul := mul_le_mul_of_nonneg_left hfirst hRnonneg
      have hchain :
          (chiSqStateSDPI kappaHalfWeight E σ)^2 * chiSqForm κ.toFun σ V ≤
            (chiSqStateSDPI κ E σ * chiSqStateSDPI κ R (E.apply σ)) *
              chiSqForm κ.toFun σ V := by
        calc
          _ ≤ chiSqStateSDPI κ R (E.apply σ) *
              chiSqForm κ.toFun (E.apply σ) (E.apply V) := hsecond
          _ ≤ chiSqStateSDPI κ R (E.apply σ) *
              (chiSqStateSDPI κ E σ * chiSqForm κ.toFun σ V) := hmul
          _ = _ := by ring
      exact le_of_mul_le_mul_right hchain hD
  · have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl
    · have htrace := hσ.1.2
      simp [Matrix.trace] at htrace
    · rw [chiSqStateSDPI_one kappaHalfWeight E hσ.1]
      norm_num
      exact mul_nonneg hEnonneg hRnonneg

/-- The squared half-weight coefficient is bounded by every other admissible
weight's coefficient, using the recovery comparison and general DPI. -/
theorem chiSquareHalf_sq_le_chiSquare {n m : ℕ} (κ : WeightFunction)
    (E : QuantumChannel n m) {σ : CMatrix n} (hσ : IsFullRankDensity σ)
    (hEσ : (E.apply σ).PosDef) :
    (chiSqStateSDPI kappaHalfWeight E σ)^2 ≤ chiSqStateSDPI κ E σ := by
  have hcomp := chiSquareHalf_sq_le_mul_recovery κ E hσ hEσ
  have hrec := chiSquareStateSDPI_recovery_le_one κ E hσ hEσ
  have hEnonneg := chiSqStateSDPI_nonneg κ E hσ hEσ
  have hmul := mul_le_mul_of_nonneg_left hrec hEnonneg
  rw [mul_one] at hmul
  exact hcomp.trans hmul

end

end Tensorization
