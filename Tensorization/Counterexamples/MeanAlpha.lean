module

public import Tensorization.Core.MeanAlpha
public import Tensorization.Counterexamples.Kappa0
public import Tensorization.Counterexamples.Arithmetic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Tensorization.Counterexamples

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder

/-- The explicit admissible alpha endpoint from the proof of `corollary`
in arXiv:2608.13204, with `ε = 3/40` and `δ = 1/40`. -/
noncomputable def alphaStar : ℝ :=
  Real.log (1 - 3 / 40) / Real.log ((1 / 40 : ℝ) ^ 2)

private theorem log_delta_sq_neg {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    Real.log (δ ^ 2) < 0 := by
  apply Real.log_neg (sq_pos_of_pos hδ₀)
  nlinarith [sq_nonneg δ]

theorem alphaStar_pos : 0 < alphaStar := by
  unfold alphaStar
  apply div_pos_of_neg_of_neg
  · apply Real.log_neg <;> norm_num
  · exact log_delta_sq_neg (by norm_num) (by norm_num)

/-- The explicit endpoint lies inside the paper's range `[0,1/2]`. -/
theorem alphaStar_le_half : alphaStar ≤ 1 / 2 := by
  have hden : Real.log ((1 / 40 : ℝ) ^ 2) < 0 :=
    log_delta_sq_neg (by norm_num) (by norm_num)
  unfold alphaStar
  apply (div_le_iff_of_neg hden).mpr
  rw [Real.log_pow]
  calc
    (1 / 2 : ℝ) * (2 * Real.log (1 / 40)) = Real.log (1 / 40) := by ring
    _ ≤ Real.log (1 - 3 / 40) := Real.log_le_log (by norm_num) (by norm_num)

private theorem rpow_bounds_on_squared_interval {α ε δ z : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hε₀ : 0 < 1 - ε) (hε₁ : 1 - ε < 1)
    (hα : α ∈ Set.Icc 0 (Real.log (1 - ε) / Real.log (δ ^ 2)))
    (hz : z ∈ Set.Icc (δ ^ 2) (δ⁻¹ ^ 2)) :
    1 - ε ≤ z ^ α ∧ 1 - ε ≤ z ^ (-α) := by
  have hden := log_delta_sq_neg hδ₀ hδ₁
  have hbase : Real.log (1 - ε) ≤ α * Real.log (δ ^ 2) :=
    (le_div_iff_of_neg hden).mp hα.2
  have hlogc : Real.log (1 - ε) < 0 := Real.log_neg hε₀ hε₁
  have hzpos : 0 < z := (sq_pos_of_pos hδ₀).trans_le hz.1
  have hzlog_low : Real.log (δ ^ 2) ≤ Real.log z :=
    Real.log_le_log (sq_pos_of_pos hδ₀) hz.1
  have huplog : Real.log (δ⁻¹ ^ 2) = -Real.log (δ ^ 2) := by
    rw [inv_pow, Real.log_inv]
  by_cases hz1 : z ≤ 1
  · have hzlog_nonpos : Real.log z ≤ 0 := Real.log_nonpos hzpos.le hz1
    constructor
    · apply Real.le_rpow_of_log_le hzpos
      exact hbase.trans (mul_le_mul_of_nonneg_left hzlog_low hα.1)
    · apply Real.le_rpow_of_log_le hzpos
      have hnonneg : 0 ≤ (-α) * Real.log z :=
        mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hα.1) hzlog_nonpos
      exact hlogc.le.trans hnonneg
  · have hz1' : 1 ≤ z := le_of_not_ge hz1
    have hzlog_nonneg : 0 ≤ Real.log z := Real.log_nonneg hz1'
    have hzlog_upp : Real.log z ≤ -Real.log (δ ^ 2) := by
      calc
        Real.log z ≤ Real.log (δ⁻¹ ^ 2) := Real.log_le_log hzpos hz.2
        _ = -Real.log (δ ^ 2) := huplog
    constructor
    · apply Real.le_rpow_of_log_le hzpos
      have hnonneg : 0 ≤ α * Real.log z := mul_nonneg hα.1 hzlog_nonneg
      exact hlogc.le.trans hnonneg
    · apply Real.le_rpow_of_log_le hzpos
      have hmul := mul_le_mul_of_nonpos_left hzlog_upp (neg_nonpos.mpr hα.1)
      have hmul' : α * Real.log (δ ^ 2) ≤ (-α) * Real.log z := by
        simpa only [neg_mul_neg] using hmul
      exact hbase.trans hmul'

/-- The two `rpow` lower bounds used uniformly on the paper's explicit
spectral interval. -/
theorem rpow_bounds_alphaStar {α z : ℝ}
    (hα : α ∈ Set.Icc 0 alphaStar)
    (hz : z ∈ Set.Icc ((1 / 40 : ℝ) ^ 2) ((1 / 40 : ℝ)⁻¹ ^ 2)) :
    1 - 3 / 40 ≤ z ^ α ∧ 1 - 3 / 40 ≤ z ^ (-α) := by
  exact rpow_bounds_on_squared_interval (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hα hz

/-- Uniform weight-ratio bounds on the explicit two-copy interval. -/
theorem meanAlphaWeightRatio_mem_Icc_alphaStar {α z : ℝ}
    (hα : α ∈ Set.Icc 0 alphaStar)
    (hz : z ∈ Set.Icc ((1 / 40 : ℝ) ^ 2) ((1 / 40 : ℝ)⁻¹ ^ 2)) :
    meanAlphaWeightRatio α z ∈ Set.Icc (1 - 3 / 40) 1 := by
  have hzpos : 0 < z := (sq_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 40)).trans_le hz.1
  have hrpow := rpow_bounds_alphaStar hα hz
  have hαhalf : α ∈ Set.Icc 0 (1 / 2) := ⟨hα.1, hα.2.trans alphaStar_le_half⟩
  have hw0 := meanAlphaWeight_zero_pos hzpos
  constructor
  · rw [meanAlphaWeightRatio]
    apply (le_div_iff₀ hw0).mpr
    rw [meanAlphaWeight_zero, meanAlphaWeight]
    have hexp : z ^ (α - 1) = z⁻¹ * z ^ α := by
      calc
        z ^ (α - 1) = z ^ (-1 + α) := by ring_nf
        _ = z ^ (-1 : ℝ) * z ^ α := Real.rpow_add hzpos _ _
        _ = z⁻¹ * z ^ α := by rw [Real.rpow_neg_one]
    have hsecond : (1 - 3 / 40) * z⁻¹ ≤ z ^ (α - 1) := by
      rw [hexp]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hrpow.1 (inv_nonneg.mpr hzpos.le)
    nlinarith [hrpow.2]
  · rw [meanAlphaWeightRatio]
    apply (div_le_iff₀ hw0).mpr
    simpa using meanAlphaWeight_le_zero hαhalf hzpos

/-- Diagonal lower bounds for the qubit reference family in Loewner order. -/
theorem algebraMap_le_qubitSigma {δ s : ℝ}
    (hδplus : δ ≤ (1 + s) / 2) (hδminus : δ ≤ (1 - s) / 2) :
    algebraMap ℝ (CMatrix 2) δ ≤ qubitSigma s := by
  have hmap : algebraMap ℝ (CMatrix 2) δ = Matrix.diagonal (fun _ => (δ : ℂ)) := by
    ext i j
    simp [Algebra.algebraMap_eq_smul_one, Matrix.diagonal, Matrix.one_apply]
  rw [Matrix.le_iff, qubitSigma_eq_diagonal, hmap, Matrix.diagonal_sub]
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i
  · change (0 : ℂ) ≤ (((1 + s) / 2 : ℝ) : ℂ) - (δ : ℂ)
    rw [← Complex.ofReal_sub]
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr hδplus)
  · change (0 : ℂ) ≤ (((1 - s) / 2 : ℝ) : ℂ) - (δ : ℂ)
    rw [← Complex.ofReal_sub]
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr hδminus)

theorem explicit_delta_le_state :
    algebraMap ℝ (CMatrix 2) (1 / 40) ≤ qubitSigma (1 / 2 : ℝ) := by
  apply algebraMap_le_qubitSigma <;> norm_num

theorem explicit_delta_le_output :
    algebraMap ℝ (CMatrix 2) (1 / 40) ≤
      (amplitudeDamping (9 / 10 : ℝ) (by norm_num)).apply (qubitSigma (1 / 2 : ℝ)) := by
  rw [amplitudeDamping_reference (9 / 10) (1 / 2) (by norm_num) (by norm_num)]
  apply algebraMap_le_qubitSigma <;> norm_num

/-- The mean-alpha corollary in arXiv:2608.13204, `corollary`: one fixed
amplitude-damping channel and reference state violate tensorization throughout
the explicit interval `[0,alphaStar)`. -/
theorem meanAlpha_tensorization_counterexample_near_zero :
    ∃ a : ℝ, 0 < a ∧ ∀ α ∈ Set.Ico 0 a,
      stateSDPIAlpha α
        ((amplitudeDamping (9 / 10 : ℝ) (by norm_num)).tensor
          (amplitudeDamping (9 / 10 : ℝ) (by norm_num)))
        (tensorMatrix (qubitSigma (1 / 2 : ℝ)) (qubitSigma (1 / 2 : ℝ))) >
      stateSDPIAlpha α (amplitudeDamping (9 / 10 : ℝ) (by norm_num))
        (qubitSigma (1 / 2 : ℝ)) := by
  refine ⟨alphaStar, alphaStar_pos, ?_⟩
  intro α hα
  let E : QuantumChannel 2 2 := amplitudeDamping (9 / 10 : ℝ) (by norm_num)
  let σ : CMatrix 2 := qubitSigma (1 / 2 : ℝ)
  change stateSDPIAlpha α (E.tensor E) (tensorMatrix σ σ) > stateSDPIAlpha α E σ
  have hαIcc : α ∈ Set.Icc 0 alphaStar := ⟨hα.1, hα.2.le⟩
  have hσ : IsFullRankDensity σ := by
    dsimp [σ]
    exact qubitSigma_isFullRankDensity (by norm_num) (by norm_num)
  have hout : IsFullRankDensity (E.apply σ) := by
    dsimp [E, σ]
    exact amplitudeDamping_reference_isFullRankDensity
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hδσ : algebraMap ℝ (CMatrix 2) (1 / 40) ≤ σ := by
    dsimp [σ]
    exact explicit_delta_le_state
  have hδout : algebraMap ℝ (CMatrix 2) (1 / 40) ≤ E.apply σ := by
    dsimp [E, σ]
    exact explicit_delta_le_output
  have hrTensor : ∀ z ∈ Set.Icc ((1 / 40 : ℝ) ^ 2) ((1 / 40 : ℝ)⁻¹ ^ 2),
      meanAlphaWeightRatio α z ∈ Set.Icc (1 - 3 / 40) 1 := by
    intro z hz
    exact meanAlphaWeightRatio_mem_Icc_alphaStar hαIcc hz
  have hrLocal : ∀ z ∈ Set.Icc (1 / 40 : ℝ) (1 / 40 : ℝ)⁻¹,
      meanAlphaWeightRatio α z ∈ Set.Icc (1 - 3 / 40) 1 := by
    intro z hz
    exact meanAlphaWeightRatio_local_of_tensor (α := α) (ε := 3 / 40) (δ := 1 / 40)
      (by norm_num) (by norm_num) hrTensor hz
  have hlocal : stateSDPIAlpha α E σ ≤ (1 - 3 / 40)⁻¹ * stateSDPI E σ := by
    apply stateSDPIAlpha_le_of_interval α E (δ := 1 / 40) (ε := 3 / 40)
      (by norm_num) hσ hout (by norm_num) (by norm_num) hδσ hδout
    exact hrLocal
  have htensor : (1 - 3 / 40) * stateSDPI (E.tensor E) (tensorMatrix σ σ) ≤
      stateSDPIAlpha α (E.tensor E) (tensorMatrix σ σ) := by
    apply stateSDPIAlpha_tensor_ge_of_interval α E (δ := 1 / 40) (ε := 3 / 40)
      (by norm_num) hσ hout (by norm_num) (by norm_num) hδσ hδout
    exact hrTensor
  have hc : (0 : ℝ) < 1 - 3 / 40 := by norm_num
  have hmarginQ := corollary_margin_pos
  rw [breakFactor_explicit] at hmarginQ
  have hmarginR : (((1 - (3 / 40 : ℚ)) ^ 2 * (761 / 650) : ℚ) : ℝ) >
      (((1 : ℚ) : ℝ)) := (Rat.cast_lt).mpr hmarginQ
  push_cast at hmarginR
  have hmargin : (1 - 3 / 40 : ℝ) ^ 2 * (761 / 650) > 1 := hmarginR
  have hfactor : (1 - 3 / 40 : ℝ) ^ 2 * (761 / 650) =
      ((1 - 3 / 40) * (761 / 845)) / ((1 - 3 / 40)⁻¹ * (10 / 13)) := by
    field_simp [hc.ne']
    ring
  have hlt : (1 - 3 / 40 : ℝ)⁻¹ * (10 / 13) < (1 - 3 / 40) * (761 / 845) := by
    have hden : 0 < (1 - 3 / 40 : ℝ)⁻¹ * (10 / 13) := by positivity
    have hm := hmargin
    rw [hfactor] at hm
    simpa using (lt_div_iff₀ hden).mp hm
  calc
    stateSDPIAlpha α E σ ≤ (1 - 3 / 40)⁻¹ * stateSDPI E σ := hlocal
    _ = (1 - 3 / 40)⁻¹ * (10 / 13) := by rw [oneCopy_eta_exact]
    _ < (1 - 3 / 40) * (761 / 845) := hlt
    _ ≤ (1 - 3 / 40) * stateSDPI (E.tensor E) (tensorMatrix σ σ) :=
      mul_le_mul_of_nonneg_left twoCopy_eta_exact_lowerBound hc.le
    _ ≤ stateSDPIAlpha α (E.tensor E) (tensorMatrix σ σ) := htensor

end

end Tensorization.Counterexamples
