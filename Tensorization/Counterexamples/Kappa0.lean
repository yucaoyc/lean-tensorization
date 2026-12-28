module

public import Tensorization.Core.SDPI
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Tensorization

noncomputable section

open scoped ComplexOrder Matrix

/-- A real Pauli coordinate vector, regarded as a Hermitian qubit matrix. -/
def pauliCombo (rx ry rz : ℝ) : CMatrix 2 :=
  rx • pauliX + ry • pauliY + rz • pauliZ

/-- Every Hermitian traceless qubit matrix has real Pauli coordinates, as used
in arXiv:2608.13204, `prop::chisq`, Step 1. -/
theorem exists_pauli_coordinates {H : CMatrix 2}
    (hH : H.IsHermitian) (htr : Matrix.trace H = 0) :
    ∃ rx ry rz : ℝ, H = pauliCombo rx ry rz := by
  have h00 := congr_fun (congr_fun hH (0 : Fin 2)) (0 : Fin 2)
  have h10 := congr_fun (congr_fun hH (1 : Fin 2)) (0 : Fin 2)
  simp only [Matrix.conjTranspose_apply] at h00 h10
  have h00re : ((H 0 0).re : ℂ) = H 0 0 := Complex.conj_eq_iff_re.mp h00
  have htrace : H 0 0 + H 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using htr
  refine ⟨(H 0 1).re, -(H 0 1).im, (H 0 0).re, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · change H 0 0 = _
    simpa [pauliCombo, pauliX, pauliY, pauliZ] using h00re.symm
  · change H 0 1 = _
    apply Complex.ext <;> simp [pauliCombo, pauliX, pauliY, pauliZ]
  · change H 1 0 = _
    rw [← h10]
    apply Complex.ext <;> simp [pauliCombo, pauliX, pauliY, pauliZ]
  · change H 1 1 = _
    have hlast : H 1 1 = -((H 0 0).re : ℂ) := by
      calc
        H 1 1 = -H 0 0 := eq_neg_of_add_eq_zero_right htrace
        _ = -((H 0 0).re : ℂ) := congrArg (fun z : ℂ => -z) h00re.symm
    rw [hlast]
    simp [pauliCombo, pauliX, pauliY, pauliZ]

@[simp] theorem pauliCombo_zero_iff (rx ry rz : ℝ) :
    pauliCombo rx ry rz = 0 ↔ rx = 0 ∧ ry = 0 ∧ rz = 0 := by
  constructor
  · intro h
    have h00 := congr_fun (congr_fun h (0 : Fin 2)) (0 : Fin 2)
    have h01 := congr_fun (congr_fun h (0 : Fin 2)) (1 : Fin 2)
    have hre := congrArg Complex.re h01
    have him := congrArg Complex.im h01
    norm_num [pauliCombo, pauliX, pauliY, pauliZ] at h00 hre him
    exact ⟨hre, by linarith, h00⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp [pauliCombo]

theorem pauliCombo_isHermitian (rx ry rz : ℝ) :
    (pauliCombo rx ry rz).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliCombo, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]

@[simp] theorem pauliCombo_trace (rx ry rz : ℝ) :
    Matrix.trace (pauliCombo rx ry rz) = 0 := by
  norm_num [pauliCombo, pauliX, pauliY, pauliZ, Matrix.trace, Fin.sum_univ_two]

theorem pauliCombo_sq_sum_pos {rx ry rz : ℝ} (hne : pauliCombo rx ry rz ≠ 0) :
    0 < rx ^ 2 + ry ^ 2 + rz ^ 2 := by
  have hcoords : ¬(rx = 0 ∧ ry = 0 ∧ rz = 0) := by
    intro hzero
    exact hne ((pauliCombo_zero_iff rx ry rz).mpr hzero)
  have hnonneg : 0 ≤ rx ^ 2 + ry ^ 2 + rz ^ 2 := by positivity
  rcases hnonneg.lt_or_eq with hpos | hzero
  · exact hpos
  · exfalso
    apply hcoords
    have hx : rx ^ 2 = 0 := by nlinarith [sq_nonneg ry, sq_nonneg rz]
    have hy : ry ^ 2 = 0 := by nlinarith [sq_nonneg rx, sq_nonneg rz]
    have hz : rz ^ 2 = 0 := by nlinarith [sq_nonneg rx, sq_nonneg ry]
    exact ⟨sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp hy, sq_eq_zero_iff.mp hz⟩

theorem qubitSigma_inv {s : ℝ} (hs₀ : -1 < s) (hs₁ : s < 1) :
    (qubitSigma s)⁻¹ =
      !![((((1 + s) / 2 : ℝ)⁻¹ : ℝ) : ℂ), 0;
        0, ((((1 - s) / 2 : ℝ)⁻¹ : ℝ) : ℂ)] := by
  have hsum : 1 + s ≠ 0 := by linarith
  have hdiff : 1 - s ≠ 0 := by linarith
  have hplus : (1 + s) / 2 ≠ 0 := div_ne_zero hsum (by norm_num)
  have hminus : (1 - s) / 2 ≠ 0 := div_ne_zero hdiff (by norm_num)
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [qubitSigma, Matrix.mul_apply, Fin.sum_univ_two,
      ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_div,
      ← Complex.ofReal_inv, hplus, hminus]
  all_goals
    norm_cast
    field_simp [hsum, hdiff]

/-- The input quadratic-form formula in arXiv:2608.13204, `prop::chisq`,
Step 1. -/
theorem kappa0Form_qubitSigma_pauliCombo {s : ℝ}
    (hs₀ : -1 < s) (hs₁ : s < 1) (rx ry rz : ℝ) :
    kappa0Form (qubitSigma s) (pauliCombo rx ry rz) =
      (rx ^ 2 + ry ^ 2 + rz ^ 2) * (4 / (1 - s ^ 2)) := by
  unfold kappa0Form
  rw [qubitSigma_inv hs₀ hs₁]
  have hsum : 1 + s ≠ 0 := by linarith
  have hdiff : 1 - s ≠ 0 := by linarith
  have hsq : 1 - s ^ 2 ≠ 0 := by
    have hpos : 0 < (1 - s) * (1 + s) := mul_pos (by linarith) (by linarith)
    nlinarith
  simp [pauliCombo, pauliX, pauliY, pauliZ, Matrix.trace,
    Fin.sum_univ_two, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  field_simp [hsum, hdiff, hsq]
  ring

theorem amplitudeDamping_apply_pauliCombo (γ : ℝ)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (rx ry rz : ℝ) :
    (amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩).apply (pauliCombo rx ry rz) =
      pauliCombo (Real.sqrt (1 - γ) * rx) (Real.sqrt (1 - γ) * ry)
        ((1 - γ) * rz) := by
  simp only [pauliCombo, QuantumChannel.map_add, QuantumChannel.map_smul]
  rw [amplitudeDamping_apply_X_of_bounds γ ⟨hγ₀.le, hγ₁.le⟩,
    amplitudeDamping_apply_Y γ hγ₀ hγ₁, amplitudeDamping_apply_Z γ hγ₀ hγ₁]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, ← Complex.ofReal_mul] <;> push_cast <;> ring

/-- The output quadratic-form formula in arXiv:2608.13204, `prop::chisq`,
Step 1. -/
theorem amplitudeDamping_kappa0Form_pauliCombo {γ s : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hs₀ : -1 < s) (hs₁ : s < 1)
    (rx ry rz : ℝ) :
    kappa0Form
        ((amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩).apply (qubitSigma s))
        ((amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩).apply (pauliCombo rx ry rz)) =
      ((1 - γ) * (rx ^ 2 + ry ^ 2) + (1 - γ) ^ 2 * rz ^ 2) *
        (4 / (1 - (γ + s - γ * s) ^ 2)) := by
  have hf₀ : -1 < γ + s - γ * s := by
    have hpos : 0 < γ * (1 - s) := mul_pos hγ₀ (by linarith)
    nlinarith
  have hf₁ : γ + s - γ * s < 1 := by
    have hpos : 0 < (1 - γ) * (1 - s) := mul_pos (by linarith) (by linarith)
    nlinarith
  rw [amplitudeDamping_reference γ s hγ₀ hγ₁,
    amplitudeDamping_apply_pauliCombo γ hγ₀ hγ₁,
    kappa0Form_qubitSigma_pauliCombo hf₀ hf₁]
  simp only [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hγ₁.le)]
  ring

/-- The exact amplitude-damping Rayleigh quotient in Pauli coordinates. -/
theorem amplitudeDamping_kappa0_ratio_pauliCombo {γ s : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hs₀ : -1 < s) (hs₁ : s < 1)
    {rx ry rz : ℝ} (hne : pauliCombo rx ry rz ≠ 0) :
    kappa0Form
        ((amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩).apply (qubitSigma s))
        ((amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩).apply (pauliCombo rx ry rz)) /
      kappa0Form (qubitSigma s) (pauliCombo rx ry rz) =
    (1 - s ^ 2) / (1 - (γ + s - γ * s) ^ 2) *
      (((1 - γ) * (rx ^ 2 + ry ^ 2) + (1 - γ) ^ 2 * rz ^ 2) /
        (rx ^ 2 + ry ^ 2 + rz ^ 2)) := by
  rw [amplitudeDamping_kappa0Form_pauliCombo hγ₀ hγ₁ hs₀ hs₁,
    kappa0Form_qubitSigma_pauliCombo hs₀ hs₁]
  have hsum : 0 < rx ^ 2 + ry ^ 2 + rz ^ 2 := pauliCombo_sq_sum_pos hne
  have hsq : 1 - s ^ 2 ≠ 0 := by
    have hpos : 0 < (1 - s) * (1 + s) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hf₀ : -1 < γ + s - γ * s := by
    have hpos : 0 < γ * (1 - s) := mul_pos hγ₀ (by linarith)
    nlinarith
  have hf₁ : γ + s - γ * s < 1 := by
    have hpos : 0 < (1 - γ) * (1 - s) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hfq : 1 - (γ + s - γ * s) ^ 2 ≠ 0 := by
    have hpos : 0 < (1 - (γ + s - γ * s)) * (1 + (γ + s - γ * s)) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  field_simp [hsum.ne', hsq, hfq]

/-- The exact one-copy Rayleigh coefficient from arXiv:2608.13204,
`prop::chisq`, Step 1. The `X` direction attains the
supremum, and `0 < γ < 1` bounds every Pauli-coordinate quotient above. -/
theorem amplitudeDamping_kappa0_rayleighSDPI {γ s : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hs₀ : -1 < s) (hs₁ : s < 1) :
    rayleighSDPI (amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩) (qubitSigma s) =
      (1 - γ) * (1 - s ^ 2) / (1 - (γ + s - γ * s) ^ 2) := by
  unfold rayleighSDPI
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨pauliCombo 1 0 0, pauliCombo_isHermitian 1 0 0,
      pauliCombo_trace 1 0 0, by simp, ?_⟩
    rw [amplitudeDamping_kappa0_ratio_pauliCombo hγ₀ hγ₁ hs₀ hs₁ (by simp)]
    norm_num
    ring
  · rintro r ⟨H, hH, htr, hne, rfl⟩
    obtain ⟨rx, ry, rz, rfl⟩ := exists_pauli_coordinates hH htr
    rw [amplitudeDamping_kappa0_ratio_pauliCombo hγ₀ hγ₁ hs₀ hs₁ hne]
    have hsum : 0 < rx ^ 2 + ry ^ 2 + rz ^ 2 := pauliCombo_sq_sum_pos hne
    have hfrac :
        ((1 - γ) * (rx ^ 2 + ry ^ 2) + (1 - γ) ^ 2 * rz ^ 2) /
          (rx ^ 2 + ry ^ 2 + rz ^ 2) ≤ 1 - γ := by
      apply (div_le_iff₀ hsum).mpr
      nlinarith [mul_nonneg (mul_nonneg hγ₀.le (sub_nonneg.mpr hγ₁.le))
        (sq_nonneg rz)]
    have hsq : 0 < 1 - s ^ 2 := by
      have hpos : 0 < (1 - s) * (1 + s) := mul_pos (by linarith) (by linarith)
      nlinarith
    have hf₀ : -1 < γ + s - γ * s := by
      have hpos : 0 < γ * (1 - s) := mul_pos hγ₀ (by linarith)
      nlinarith
    have hf₁ : γ + s - γ * s < 1 := by
      have hpos : 0 < (1 - γ) * (1 - s) := mul_pos (by linarith) (by linarith)
      nlinarith
    have hfq : 0 < 1 - (γ + s - γ * s) ^ 2 := by
      have hpos : 0 < (1 - (γ + s - γ * s)) * (1 + (γ + s - γ * s)) :=
        mul_pos (by linarith) (by linarith)
      nlinarith
    calc
      (1 - s ^ 2) / (1 - (γ + s - γ * s) ^ 2) *
          (((1 - γ) * (rx ^ 2 + ry ^ 2) + (1 - γ) ^ 2 * rz ^ 2) /
            (rx ^ 2 + ry ^ 2 + rz ^ 2)) ≤
        (1 - s ^ 2) / (1 - (γ + s - γ * s) ^ 2) * (1 - γ) :=
          mul_le_mul_of_nonneg_left hfrac (div_nonneg hsq.le hfq.le)
      _ = (1 - γ) * (1 - s ^ 2) / (1 - (γ + s - γ * s) ^ 2) := by ring

/-- The paper's state-based one-copy coefficient, transferred through the
proved state/Rayleigh equality without changing the state supremum. -/
theorem amplitudeDamping_kappa0_stateSDPI {γ s : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hs₀ : -1 < s) (hs₁ : s < 1) :
    stateSDPI (amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩) (qubitSigma s) =
      (1 - γ) * (1 - s ^ 2) / (1 - (γ + s - γ * s) ^ 2) := by
  rw [stateSDPI_eq_rayleighSDPI _ (qubitSigma_isFullRankDensity hs₀ hs₁)
    (amplitudeDamping_reference_isFullRankDensity hγ₀ hγ₁ hs₀ hs₁),
    amplitudeDamping_kappa0_rayleighSDPI hγ₀ hγ₁ hs₀ hs₁]

/-- The exact parameter specialization used by the one-copy term in
arXiv:2608.13204, `prop::chisq`. -/
theorem oneCopy_eta_exact :
    stateSDPI (amplitudeDamping (9 / 10 : ℝ) (by norm_num)) (qubitSigma (1 / 2 : ℝ)) =
      (10 / 13 : ℝ) := by
  rw [amplitudeDamping_kappa0_stateSDPI (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num

namespace Counterexamples

/-- Tensor products preserve full-rank density matrices under the shared
flattened Kronecker-product indexing. -/
theorem tensorMatrix_isFullRankDensity {m n : ℕ} {σ : CMatrix m} {τ : CMatrix n}
    (hσ : IsFullRankDensity σ) (hτ : IsFullRankDensity τ) :
    IsFullRankDensity (tensorMatrix σ τ) := by
  have hsemi : (tensorMatrix σ τ).PosSemidef := by
    simpa [tensorMatrix, Matrix.reindex_apply] using
      (hσ.1.1.kronecker hτ.1.1).submatrix (tensorFinEquiv m n)
  have hpos : (tensorMatrix σ τ).PosDef := by
    simpa [tensorMatrix, Matrix.reindex_apply] using
      (hσ.2.kronecker hτ.2).submatrix (tensorFinEquiv m n).injective
  refine ⟨⟨hsemi, ?_⟩, hpos⟩
  rw [tensorMatrix_trace, hσ.1.2, hτ.1.2, mul_one]

theorem trace_qubitSigma_inv {s : ℝ} (hs₀ : -1 < s) (hs₁ : s < 1) :
    Matrix.trace (qubitSigma s)⁻¹ = ((4 / (1 - s ^ 2) : ℝ) : ℂ) := by
  have hsum : 1 + s ≠ 0 := by linarith
  have hdiff : 1 - s ≠ 0 := by linarith
  have hsq : 1 - s ^ 2 ≠ 0 := by
    have hpos : 0 < (1 - s) * (1 + s) := mul_pos (by linarith) (by linarith)
    nlinarith
  rw [qubitSigma_inv hs₀ hs₁]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.ofReal_add]
  norm_cast
  field_simp [hsum, hdiff, hsq]; ring

theorem trace_pauliZ_mul_qubitSigma_inv {s : ℝ} (hs₀ : -1 < s) (hs₁ : s < 1) :
    Matrix.trace (pauliZ * (qubitSigma s)⁻¹) =
      ((-4 * s / (1 - s ^ 2) : ℝ) : ℂ) := by
  have hsum : 1 + s ≠ 0 := by linarith
  have hdiff : 1 - s ≠ 0 := by linarith
  have hsq : 1 - s ^ 2 ≠ 0 := by
    have hpos : 0 < (1 - s) * (1 + s) := mul_pos (by linarith) (by linarith)
    nlinarith
  rw [qubitSigma_inv hs₀ hs₁]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliZ,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, one_mul,
    add_zero, zero_add, neg_mul, ← Complex.ofReal_add, ← Complex.ofReal_neg]
  norm_cast
  field_simp [hsum, hdiff, hsq]; ring

/-- The bipartite witness quadratic form for a tensor reference state. -/
theorem kappa0Form_tensor_qubitSigma_bipartiteWitness {s : ℝ}
    (hs₀ : -1 < s) (hs₁ : s < 1) :
    kappa0Form (tensorMatrix (qubitSigma s) (qubitSigma s)) bipartiteWitness =
      32 * (1 + s ^ 2) / (1 - s ^ 2) ^ 2 := by
  unfold kappa0Form
  rw [bipartiteWitness_sq, tensorMatrix_inv, Matrix.smul_mul, Matrix.trace_smul,
    add_mul, Matrix.one_mul, tensorMatrix_mul, Matrix.trace_add, tensorMatrix_trace,
    tensorMatrix_trace, trace_qubitSigma_inv hs₀ hs₁,
    trace_pauliZ_mul_qubitSigma_inv hs₀ hs₁]
  simp only [nsmul_eq_mul, Complex.natCast_re, Complex.natCast_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero]
  have hsq : 1 - s ^ 2 ≠ 0 := by
    have hpos : 0 < (1 - s) * (1 + s) := mul_pos (by linarith) (by linarith)
    nlinarith
  field_simp [hsq]
  ring

/-- The amplitude-damped tensor channel scales the bipartite witness by the
real factor `1 - γ`. -/
theorem amplitudeDamping_tensor_apply_bipartiteWitness {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ((amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩).tensor
      (amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩)).apply bipartiteWitness =
        (1 - γ) • bipartiteWitness := by
  rw [bipartiteWitness, QuantumChannel.map_sub, QuantumChannel.apply_tensor,
    QuantumChannel.apply_tensor, amplitudeDamping_apply_X_of_bounds,
    amplitudeDamping_apply_Y γ hγ₀ hγ₁, tensorMatrix_smul_left, tensorMatrix_smul_right,
    tensorMatrix_smul_left, tensorMatrix_smul_right, smul_smul, smul_smul,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hγ₁.le)]
  ext i j
  simp [smul_sub]

/-- The exact Rayleigh-quotient lower bound from arXiv:2608.13204,
`prop::chisq`, Step 2. -/
theorem twoCopy_rayleighSDPI_lowerBound {γ s : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hs₀ : -1 < s) (hs₁ : s < 1) :
    rayleighSDPI
      ((amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩).tensor
        (amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩))
      (tensorMatrix (qubitSigma s) (qubitSigma s)) ≥
      (1 - γ) ^ 2 * (1 + (γ + s - γ * s) ^ 2) * (1 - s ^ 2) ^ 2 /
        ((1 + s ^ 2) * (1 - (γ + s - γ * s) ^ 2) ^ 2) := by
  have hσ := qubitSigma_isFullRankDensity hs₀ hs₁
  have hσσ := tensorMatrix_isFullRankDensity hσ hσ
  apply le_csSup (rayleigh_ratioSet_bddAbove _ hσσ.2)
  refine ⟨bipartiteWitness, bipartiteWitness_isHermitian, bipartiteWitness_trace,
    bipartiteWitness_ne_zero, ?_⟩
  rw [amplitudeDamping_tensor_apply_bipartiteWitness hγ₀ hγ₁, kappa0Form_smul,
    QuantumChannel.apply_tensor, amplitudeDamping_reference γ s hγ₀ hγ₁,
    kappa0Form_tensor_qubitSigma_bipartiteWitness hs₀ hs₁]
  have hf₀ : -1 < γ + s - γ * s := by
    have hpos : 0 < γ * (1 - s) := mul_pos hγ₀ (by linarith)
    nlinarith
  have hf₁ : γ + s - γ * s < 1 := by
    have hpos : 0 < (1 - γ) * (1 - s) := mul_pos (by linarith) (by linarith)
    nlinarith
  rw [kappa0Form_tensor_qubitSigma_bipartiteWitness hf₀ hf₁]
  have hsq : 1 - s ^ 2 ≠ 0 := by
    have hpos : 0 < (1 - s) * (1 + s) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hfq : 1 - (γ + s - γ * s) ^ 2 ≠ 0 := by
    have hpos : 0 < (1 - (γ + s - γ * s)) * (1 + (γ + s - γ * s)) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  have hspos : 1 + s ^ 2 ≠ 0 := by positivity
  field_simp [hsq, hfq, hspos]

/-- The state-based two-copy lower bound used in the proof of `prop::chisq`
in arXiv:2608.13204. -/
theorem twoCopy_eta_lowerBound {γ s : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hs₀ : -1 < s) (hs₁ : s < 1) :
    stateSDPI
      ((amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩).tensor
        (amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩))
      (tensorMatrix (qubitSigma s) (qubitSigma s)) ≥
      (1 - γ) ^ 2 * (1 + (γ + s - γ * s) ^ 2) * (1 - s ^ 2) ^ 2 /
        ((1 + s ^ 2) * (1 - (γ + s - γ * s) ^ 2) ^ 2) := by
  have hσ := qubitSigma_isFullRankDensity hs₀ hs₁
  have hout := amplitudeDamping_reference_isFullRankDensity hγ₀ hγ₁ hs₀ hs₁
  rw [stateSDPI_eq_rayleighSDPI _ (tensorMatrix_isFullRankDensity hσ hσ) (by
    rw [QuantumChannel.apply_tensor]
    exact tensorMatrix_isFullRankDensity hout hout)]
  exact twoCopy_rayleighSDPI_lowerBound hγ₀ hγ₁ hs₀ hs₁

/-- The exact rational lower bound used by the explicit counterexample in
arXiv:2608.13204, `prop::chisq`. -/
theorem twoCopy_eta_exact_lowerBound :
    stateSDPI
      ((amplitudeDamping (9 / 10 : ℝ) (by norm_num)).tensor
        (amplitudeDamping (9 / 10 : ℝ) (by norm_num)))
      (tensorMatrix (qubitSigma (1 / 2 : ℝ)) (qubitSigma (1 / 2 : ℝ))) ≥
      (761 / 845 : ℝ) := by
  refine le_trans ?_ (twoCopy_eta_lowerBound (by norm_num) (by norm_num)
    (by norm_num) (by norm_num))
  norm_num

/-- The explicit strict violation of tensorization in arXiv:2608.13204,
`prop::chisq`: the two-copy state-based coefficient exceeds the shared
one-copy coefficient. -/
theorem kappa0_tensorization_counterexample :
    stateSDPI
      ((amplitudeDamping (9 / 10 : ℝ) (by norm_num)).tensor
        (amplitudeDamping (9 / 10 : ℝ) (by norm_num)))
      (tensorMatrix (qubitSigma (1 / 2 : ℝ)) (qubitSigma (1 / 2 : ℝ))) >
    stateSDPI (amplitudeDamping (9 / 10 : ℝ) (by norm_num)) (qubitSigma (1 / 2 : ℝ)) := by
  rw [oneCopy_eta_exact]
  exact lt_of_lt_of_le (by norm_num) twoCopy_eta_exact_lowerBound

end Counterexamples

end

end Tensorization
