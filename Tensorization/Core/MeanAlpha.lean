module

public import Tensorization.Core.SDPI
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Tensorization

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder

/-- The mean-alpha function in arXiv:2608.13204.
The `^` notation on the right is real `rpow`. -/
noncomputable def meanAlphaWeight (α z : ℝ) : ℝ :=
  (z ^ (-α) + z ^ (α - 1)) / 2

/-- The pointwise ratio `κ_α / κ_0` used in the corollary estimates. -/
noncomputable def meanAlphaWeightRatio (α z : ℝ) : ℝ :=
  meanAlphaWeight α z / meanAlphaWeight 0 z

@[simp] theorem meanAlphaWeight_zero (z : ℝ) :
    meanAlphaWeight 0 z = (1 + z⁻¹) / 2 := by
  simp [meanAlphaWeight, Real.rpow_neg_one]

@[simp] theorem meanAlphaWeight_half (z : ℝ) :
    meanAlphaWeight (1 / 2) z = z ^ (-(1 / 2) : ℝ) := by
  unfold meanAlphaWeight
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by ring]
  ring

/-- The mean-alpha family is symmetric about `α = 1/2`. -/
theorem meanAlphaWeight_one_sub (α z : ℝ) :
    meanAlphaWeight (1 - α) z = meanAlphaWeight α z := by
  unfold meanAlphaWeight
  rw [show -(1 - α) = α - 1 by ring, show 1 - α - 1 = -α by ring, add_comm]

/-- The inversion symmetry required for membership in the paper's class `𝒦`. -/
theorem meanAlphaWeight_mul_self (α : ℝ) {z : ℝ} (hz : 0 < z) :
    z * meanAlphaWeight α z = meanAlphaWeight α z⁻¹ := by
  rw [meanAlphaWeight, meanAlphaWeight]
  have h₁ : z * z ^ (-α) = z ^ (1 - α) := by
    calc
      z * z ^ (-α) = z ^ (1 : ℝ) * z ^ (-α) := by simp
      _ = z ^ (1 + -α) := (Real.rpow_add hz _ _).symm
      _ = z ^ (1 - α) := by ring_nf
  have h₂ : z * z ^ (α - 1) = z ^ α := by
    calc
      z * z ^ (α - 1) = z ^ (1 : ℝ) * z ^ (α - 1) := by simp
      _ = z ^ (1 + (α - 1)) := (Real.rpow_add hz _ _).symm
      _ = z ^ α := by ring_nf
  have h₃ : (z⁻¹) ^ (-α) = z ^ α := by
    rw [← Real.rpow_neg_eq_inv_rpow]
    simp
  have h₄ : (z⁻¹) ^ (α - 1) = z ^ (1 - α) := by
    rw [show α - 1 = -(1 - α) by ring, ← Real.rpow_neg_eq_inv_rpow]
    ring_nf
  calc
    z * ((z ^ (-α) + z ^ (α - 1)) / 2) =
        (z * z ^ (-α) + z * z ^ (α - 1)) / 2 := by ring
    _ = (z ^ (1 - α) + z ^ α) / 2 := by rw [h₁, h₂]
    _ = ((z⁻¹) ^ (-α) + (z⁻¹) ^ (α - 1)) / 2 := by rw [h₃, h₄, add_comm]

theorem meanAlphaWeight_pos (α : ℝ) {z : ℝ} (hz : 0 < z) :
    0 < meanAlphaWeight α z := by
  unfold meanAlphaWeight
  positivity

theorem meanAlphaWeight_zero_pos {z : ℝ} (hz : 0 < z) :
    0 < meanAlphaWeight 0 z := meanAlphaWeight_pos 0 hz

/-- Exact hyperbolic-cosine form, useful for monotonicity on `[0,1/2]`. -/
theorem meanAlphaWeight_eq_cosh (α : ℝ) {z : ℝ} (hz : 0 < z) :
    meanAlphaWeight α z =
      z ^ (-(1 / 2) : ℝ) * Real.cosh ((α - 1 / 2) * Real.log z) := by
  rw [meanAlphaWeight, Real.cosh_eq]
  simp only [Real.rpow_def_of_pos hz]
  have h₁ : Real.log z * -α =
      Real.log z * -(1 / 2) + -((α - 1 / 2) * Real.log z) := by ring
  have h₂ : Real.log z * (α - 1) =
      Real.log z * -(1 / 2) + (α - 1 / 2) * Real.log z := by ring
  rw [h₁, h₂, Real.exp_add, Real.exp_add]
  ring

/-- On the paper's parameter range, larger alpha gives a smaller weight. -/
theorem meanAlphaWeight_antitoneOn {z : ℝ} (hz : 0 < z) :
    AntitoneOn (fun α => meanAlphaWeight α z) (Set.Icc 0 (1 / 2)) := by
  intro α hα β hβ hαβ
  change meanAlphaWeight β z ≤ meanAlphaWeight α z
  rw [meanAlphaWeight_eq_cosh α hz, meanAlphaWeight_eq_cosh β hz]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hz.le _)
  have hαabs : |α - 1 / 2| = 1 / 2 - α := by
    rw [abs_of_nonpos (sub_nonpos.mpr hα.2)]
    ring
  have hβabs : |β - 1 / 2| = 1 / 2 - β := by
    rw [abs_of_nonpos (sub_nonpos.mpr hβ.2)]
    ring
  rw [Real.cosh_le_cosh, abs_mul, abs_mul, hαabs, hβabs]
  have hnonneg := mul_nonneg (sub_nonneg.mpr hαβ) (abs_nonneg (Real.log z))
  nlinarith

theorem meanAlphaWeight_le_zero {α : ℝ} (hα : α ∈ Set.Icc 0 (1 / 2))
    {z : ℝ} (hz : 0 < z) : meanAlphaWeight α z ≤ meanAlphaWeight 0 z := by
  exact meanAlphaWeight_antitoneOn hz ⟨le_rfl, by norm_num⟩ hα hα.1

noncomputable def spectralMeanAlphaForm {n : ℕ} (α : ℝ) (σ H : CMatrix n)
    (hσ : σ.PosDef) : ℝ :=
  let U := hσ.isHermitian.eigenvectorUnitary
  let A := (star U : CMatrix n) * H * U
  ∑ i, ∑ j, meanAlphaWeight α
      (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) *
    Complex.normSq (A i j) / hσ.isHermitian.eigenvalues j

/-- The spectral quadratic form associated with `meanAlphaWeight`, following
arXiv:2608.13204. It is zero outside the positive-definite
regime in which the paper defines it. -/
noncomputable def meanAlphaForm {n : ℕ} (α : ℝ) (σ H : CMatrix n) : ℝ := by
  classical
  exact if hσ : σ.PosDef then spectralMeanAlphaForm α σ H hσ else 0

theorem meanAlphaForm_eq_spectral {n : ℕ} (α : ℝ) {σ H : CMatrix n}
    (hσ : σ.PosDef) :
    meanAlphaForm α σ H = spectralMeanAlphaForm α σ H hσ := by
  classical
  rw [meanAlphaForm, dite_eq_left hσ]

private theorem unitary_inv_eq_star {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : CMatrix n)⁻¹ = star U :=
  Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self U)

private theorem unitary_star_inv_eq {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (star U : CMatrix n)⁻¹ = U :=
  Matrix.inv_eq_right_inv (Unitary.coe_star_mul_self U)

private theorem spectral_inv {n : ℕ} {σ : CMatrix n} (hσ : σ.PosDef) :
    let U := hσ.isHermitian.eigenvectorUnitary
    σ⁻¹ = U * Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ)⁻¹) * star U := by
  dsimp only
  conv_lhs => rw [hσ.isHermitian.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    unitary_inv_eq_star, unitary_star_inv_eq]
  have hdiag_inv : (Matrix.diagonal (RCLike.ofReal ∘ hσ.isHermitian.eigenvalues))⁻¹ =
      Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.diagonal, (hσ.eigenvalues_pos i).ne']
    · simp [Matrix.diagonal, hij]
  rw [hdiag_inv, Matrix.mul_assoc]

private theorem kappa0_trace_spectral {n : ℕ} {σ H : CMatrix n}
    (hσ : σ.PosDef) (_hH : H.IsHermitian) :
    let U := hσ.isHermitian.eigenvectorUnitary
    let A := (star U : CMatrix n) * H * U
    Matrix.trace (H * H * σ⁻¹) =
      ∑ i, ∑ j, A i j * A j i * (hσ.isHermitian.eigenvalues i : ℂ)⁻¹ := by
  let U := hσ.isHermitian.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (hσ.isHermitian.eigenvalues i : ℂ)⁻¹)
  let A := (star U : CMatrix n) * H * U
  change Matrix.trace (H * H * σ⁻¹) =
    ∑ i, ∑ j, A i j * A j i * (hσ.isHermitian.eigenvalues i : ℂ)⁻¹
  have hU : (U : CMatrix n) * (star U : CMatrix n) = 1 := Unitary.coe_mul_star_self U
  have hUs : (star U : CMatrix n) * (U : CMatrix n) = 1 := Unitary.coe_star_mul_self U
  have hcycle : Matrix.trace (H * H * σ⁻¹) =
      Matrix.trace ((star U : CMatrix n) * (H * H * σ⁻¹ * (U : CMatrix n))) := by
    calc
      Matrix.trace (H * H * σ⁻¹) =
          Matrix.trace ((H * H * σ⁻¹ * (U : CMatrix n)) * (star U : CMatrix n)) := by
        rw [Matrix.mul_assoc (H * H * σ⁻¹) (U : CMatrix n) (star U : CMatrix n),
          hU, Matrix.mul_one]
      _ = _ := Matrix.trace_mul_comm _ _
  rw [hcycle, spectral_inv hσ]
  change Matrix.trace ((star U : CMatrix n) *
    (H * H * ((U : CMatrix n) * D * (star U : CMatrix n)) * (U : CMatrix n))) = _
  have hmatrix : (star U : CMatrix n) *
      (H * H * ((U : CMatrix n) * D * (star U : CMatrix n)) * (U : CMatrix n)) = A * A * D := by
    dsimp only [A]
    calc
      (star U : CMatrix n) *
          (H * H * ((U : CMatrix n) * D * (star U : CMatrix n)) * (U : CMatrix n)) =
          (star U : CMatrix n) * (H * (H * ((U : CMatrix n) * D))) := by
        simp only [Matrix.mul_assoc, hUs, Matrix.mul_one]
      _ = (star U : CMatrix n) *
          (H * ((U : CMatrix n) * ((star U : CMatrix n) * (H * ((U : CMatrix n) * D))))) := by
        have hinsert : (U : CMatrix n) * ((star U : CMatrix n) * (H * ((U : CMatrix n) * D))) =
            H * ((U : CMatrix n) * D) := by
          rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
        rw [hinsert]
      _ = ((star U : CMatrix n) * H * U) * ((star U : CMatrix n) * H * U) * D := by
        simp only [Matrix.mul_assoc]
  rw [hmatrix]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, D, Matrix.diagonal,
    Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    mul_assoc]

private theorem kappa0Form_spectral {n : ℕ} {σ H : CMatrix n}
    (hσ : σ.PosDef) (hH : H.IsHermitian) :
    let U := hσ.isHermitian.eigenvectorUnitary
    let A := (star U : CMatrix n) * H * U
    kappa0Form σ H =
      ∑ i, ∑ j, Complex.normSq (A i j) / hσ.isHermitian.eigenvalues i := by
  let U := hσ.isHermitian.eigenvectorUnitary
  let A := (star U : CMatrix n) * H * U
  have hA : A.IsHermitian := by
    exact Matrix.isHermitian_conjTranspose_mul_mul (U : CMatrix n) hH
  change kappa0Form σ H =
    ∑ i, ∑ j, Complex.normSq (A i j) / hσ.isHermitian.eigenvalues i
  have hterm (i j : Fin n) :
      (A i j * A j i * (hσ.isHermitian.eigenvalues i : ℂ)⁻¹).re =
        Complex.normSq (A i j) / hσ.isHermitian.eigenvalues i := by
    rw [← hA.apply j i]
    change (A i j * (starRingEnd ℂ) (A i j) *
      (hσ.isHermitian.eigenvalues i : ℂ)⁻¹).re = _
    rw [Complex.mul_conj, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re, div_eq_mul_inv]
  have htrace := kappa0_trace_spectral hσ hH
  change Matrix.trace (H * H * σ⁻¹) =
    ∑ i, ∑ j, A i j * A j i * (hσ.isHermitian.eigenvalues i : ℂ)⁻¹ at htrace
  unfold kappa0Form
  rw [htrace]
  simp only [Complex.re_sum, hterm]

/-- At `α = 0`, the spectral mean-alpha form is exactly the shared `kappa_0`
form on Hermitian perturbations. -/
theorem meanAlphaForm_zero {n : ℕ} {σ H : CMatrix n}
    (hσ : σ.PosDef) (hH : H.IsHermitian) :
    meanAlphaForm 0 σ H = kappa0Form σ H := by
  rw [meanAlphaForm_eq_spectral 0 hσ, kappa0Form_spectral hσ hH]
  let U := hσ.isHermitian.eigenvectorUnitary
  let A := (star U : CMatrix n) * H * U
  change (∑ i, ∑ j, meanAlphaWeight 0
      (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) *
    Complex.normSq (A i j) / hσ.isHermitian.eigenvalues j) =
      ∑ i, ∑ j, Complex.normSq (A i j) / hσ.isHermitian.eigenvalues i
  have hterm (i j : Fin n) : meanAlphaWeight 0
      (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) *
      Complex.normSq (A i j) / hσ.isHermitian.eigenvalues j =
      (Complex.normSq (A i j) / hσ.isHermitian.eigenvalues i +
        Complex.normSq (A i j) / hσ.isHermitian.eigenvalues j) / 2 := by
    rw [meanAlphaWeight_zero]
    have hi := (hσ.eigenvalues_pos i).ne'
    have hj := (hσ.eigenvalues_pos j).ne'
    field_simp [hi, hj]
    ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, ← Finset.sum_div]
  have hA : A.IsHermitian := by
    exact Matrix.isHermitian_conjTranspose_mul_mul (U : CMatrix n) hH
  have hsymm (i j : Fin n) : Complex.normSq (A j i) = Complex.normSq (A i j) := by
    rw [← hA.apply j i]
    simp [Complex.normSq_apply]
  have hswap : (∑ i, ∑ j, Complex.normSq (A i j) / hσ.isHermitian.eigenvalues j) =
      ∑ i, ∑ j, Complex.normSq (A i j) / hσ.isHermitian.eigenvalues i := by
    calc
      (∑ i, ∑ j, Complex.normSq (A i j) / hσ.isHermitian.eigenvalues j) =
          ∑ i, ∑ j, Complex.normSq (A j i) / hσ.isHermitian.eigenvalues i :=
        Finset.sum_comm
      _ = _ := by simp_rw [hsymm]
  rw [hswap]
  simp only [Finset.sum_div]
  ring

/-- Pointwise spectral-ratio bounds give two-sided quadratic-form bounds. -/
theorem meanAlphaForm_bounds_of_ratio {n : ℕ} {σ H : CMatrix n} {α c : ℝ}
    (hσ : σ.PosDef) (hH : H.IsHermitian)
    (hr : ∀ i j, meanAlphaWeightRatio α
      (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) ∈ Set.Icc c 1) :
    c * kappa0Form σ H ≤ meanAlphaForm α σ H ∧
      meanAlphaForm α σ H ≤ kappa0Form σ H := by
  rw [meanAlphaForm_eq_spectral α hσ, ← meanAlphaForm_zero hσ hH,
    meanAlphaForm_eq_spectral 0 hσ]
  let U := hσ.isHermitian.eigenvectorUnitary
  let A := (star U : CMatrix n) * H * U
  change c * (∑ i, ∑ j, meanAlphaWeight 0
      (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) *
      Complex.normSq (A i j) / hσ.isHermitian.eigenvalues j) ≤
    (∑ i, ∑ j, meanAlphaWeight α
      (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) *
      Complex.normSq (A i j) / hσ.isHermitian.eigenvalues j) ∧
    (∑ i, ∑ j, meanAlphaWeight α
      (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) *
      Complex.normSq (A i j) / hσ.isHermitian.eigenvalues j) ≤
    ∑ i, ∑ j, meanAlphaWeight 0
      (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) *
      Complex.normSq (A i j) / hσ.isHermitian.eigenvalues j
  have hterm (i j : Fin n) :
      c * (meanAlphaWeight 0
        (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) *
        Complex.normSq (A i j) / hσ.isHermitian.eigenvalues j) ≤
      meanAlphaWeight α
        (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) *
        Complex.normSq (A i j) / hσ.isHermitian.eigenvalues j ∧
      meanAlphaWeight α
        (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) *
        Complex.normSq (A i j) / hσ.isHermitian.eigenvalues j ≤
      meanAlphaWeight 0
        (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) *
        Complex.normSq (A i j) / hσ.isHermitian.eigenvalues j := by
    have hz : 0 < hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j :=
      div_pos (hσ.eigenvalues_pos i) (hσ.eigenvalues_pos j)
    have hw0 := meanAlphaWeight_zero_pos hz
    have hr' := hr i j
    rw [meanAlphaWeightRatio] at hr'
    have hlow : c * meanAlphaWeight 0
        (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) ≤
        meanAlphaWeight α
          (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) :=
      (le_div_iff₀ hw0).mp hr'.1
    have hupp : meanAlphaWeight α
        (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) ≤
        meanAlphaWeight 0
          (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) := by
      simpa using (div_le_iff₀ hw0).mp hr'.2
    constructor
    · calc
        c * (meanAlphaWeight 0
          (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j) *
          Complex.normSq (A i j) / hσ.isHermitian.eigenvalues j) =
          (c * meanAlphaWeight 0
            (hσ.isHermitian.eigenvalues i / hσ.isHermitian.eigenvalues j)) *
            Complex.normSq (A i j) / hσ.isHermitian.eigenvalues j := by ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hlow (Complex.normSq_nonneg _))
          (hσ.eigenvalues_pos j).le
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hupp (Complex.normSq_nonneg _))
        (hσ.eigenvalues_pos j).le
  constructor
  · simp_rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hterm i j).1
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hterm i j).2

private theorem quotient_comparisons_of_form_bounds
    {Aα A₀ Bα B₀ c : ℝ} (hc : 0 < c) (hA₀ : 0 ≤ A₀) (hB₀ : 0 < B₀)
    (hAlow : c * A₀ ≤ Aα) (hAupp : Aα ≤ A₀)
    (hBlow : c * B₀ ≤ Bα) (hBupp : Bα ≤ B₀) :
    Aα / Bα ≤ c⁻¹ * (A₀ / B₀) ∧ c * (A₀ / B₀) ≤ Aα / Bα := by
  have hAα : 0 ≤ Aα := (mul_nonneg hc.le hA₀).trans hAlow
  have hBα : 0 < Bα := (mul_pos hc hB₀).trans_le hBlow
  have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
  constructor
  · have hrhs : c⁻¹ * (A₀ / B₀) = (c⁻¹ * A₀) / B₀ := by ring
    rw [hrhs, div_le_div_iff₀ hBα hB₀]
    calc
      Aα * B₀ ≤ A₀ * B₀ := mul_le_mul_of_nonneg_right hAupp hB₀.le
      _ = (c⁻¹ * A₀) * (c * B₀) := by field_simp [hc.ne']
      _ ≤ (c⁻¹ * A₀) * Bα :=
        mul_le_mul_of_nonneg_left hBlow (mul_nonneg hcinv.le hA₀)
  · have hrhs : c * (A₀ / B₀) = (c * A₀) / B₀ := by ring
    rw [hrhs, div_le_div_iff₀ hB₀ hBα]
    calc
      (c * A₀) * Bα ≤ Aα * Bα := mul_le_mul_of_nonneg_right hAlow hBα.le
      _ ≤ Aα * B₀ := mul_le_mul_of_nonneg_left hBupp hAα

/-- The state-based mean-alpha SDPI coefficient, using the same density-matrix
supremum as `stateSDPI` and the mean-alpha spectral form from arXiv:2608.13204. -/
noncomputable def stateSDPIAlpha {n : ℕ} (α : ℝ)
    (E : QuantumChannel n n) (σ : CMatrix n) : ℝ :=
  sSup {r : ℝ | ∃ ρ : CMatrix n,
    IsDensity ρ ∧ ρ ≠ σ ∧
    r = meanAlphaForm α (E.apply σ) (E.apply (ρ - σ)) /
      meanAlphaForm α σ (ρ - σ)}

private theorem state_ratio_comparisons {n : ℕ} (E : QuantumChannel n n)
    {σ ρ : CMatrix n} {α ε : ℝ}
    (hσ : IsFullRankDensity σ) (hEσ : IsFullRankDensity (E.apply σ))
    (hε : 0 < 1 - ε) (hρ : IsDensity ρ) (hne : ρ ≠ σ)
    (hrσ : ∀ i j, meanAlphaWeightRatio α
      (hσ.2.isHermitian.eigenvalues i / hσ.2.isHermitian.eigenvalues j) ∈
        Set.Icc (1 - ε) 1)
    (hrE : ∀ i j, meanAlphaWeightRatio α
      (hEσ.2.isHermitian.eigenvalues i / hEσ.2.isHermitian.eigenvalues j) ∈
        Set.Icc (1 - ε) 1) :
    meanAlphaForm α (E.apply σ) (E.apply (ρ - σ)) /
        meanAlphaForm α σ (ρ - σ) ≤
      (1 - ε)⁻¹ * (kappa0Form (E.apply σ) (E.apply (ρ - σ)) /
        kappa0Form σ (ρ - σ)) ∧
    (1 - ε) * (kappa0Form (E.apply σ) (E.apply (ρ - σ)) /
        kappa0Form σ (ρ - σ)) ≤
      meanAlphaForm α (E.apply σ) (E.apply (ρ - σ)) /
        meanAlphaForm α σ (ρ - σ) := by
  have hdiff : (ρ - σ).IsHermitian := hρ.1.isHermitian.sub hσ.1.1.isHermitian
  have hEρ : IsDensity (E.apply ρ) := by
    refine ⟨E.apply_posSemidef hρ.1, ?_⟩
    rw [E.trace_apply, hρ.2]
  have hEdiff : (E.apply (ρ - σ)).IsHermitian := by
    rw [E.map_sub]
    exact hEρ.1.isHermitian.sub hEσ.1.1.isHermitian
  have hIn := meanAlphaForm_bounds_of_ratio hσ.2 hdiff hrσ
  have hOut := meanAlphaForm_bounds_of_ratio hEσ.2 hEdiff hrE
  exact quotient_comparisons_of_form_bounds hε
    (kappa0Form_nonneg hEσ.2 hEdiff)
    (kappa0Form_pos hσ.2 hdiff (sub_ne_zero_of_ne hne))
    hOut.1 hOut.2 hIn.1 hIn.2

/-- The upper comparison used in the proof of `corollary` in arXiv:2608.13204. -/
theorem stateSDPIAlpha_le_of_ratio {n : ℕ} (α : ℝ) (E : QuantumChannel n n)
    {σ : CMatrix n} {ε : ℝ}
    (hσ : IsFullRankDensity σ) (hEσ : IsFullRankDensity (E.apply σ))
    (hε : 0 < 1 - ε)
    (hrσ : ∀ i j, meanAlphaWeightRatio α
      (hσ.2.isHermitian.eigenvalues i / hσ.2.isHermitian.eigenvalues j) ∈
        Set.Icc (1 - ε) 1)
    (hrE : ∀ i j, meanAlphaWeightRatio α
      (hEσ.2.isHermitian.eigenvalues i / hEσ.2.isHermitian.eigenvalues j) ∈
        Set.Icc (1 - ε) 1) :
    stateSDPIAlpha α E σ ≤ (1 - ε)⁻¹ * stateSDPI E σ := by
  by_cases hex : ∃ ρ : CMatrix n, IsDensity ρ ∧ ρ ≠ σ
  · obtain ⟨ρ₀, hρ₀, hne₀⟩ := hex
    unfold stateSDPIAlpha
    refine csSup_le (s := {r : ℝ | ∃ ρ : CMatrix n,
      IsDensity ρ ∧ ρ ≠ σ ∧
      r = meanAlphaForm α (E.apply σ) (E.apply (ρ - σ)) /
        meanAlphaForm α σ (ρ - σ)}) ?_ ?_
    · exact ⟨meanAlphaForm α (E.apply σ) (E.apply (ρ₀ - σ)) /
        meanAlphaForm α σ (ρ₀ - σ), ⟨ρ₀, hρ₀, hne₀, rfl⟩⟩
    · rintro r ⟨ρ, hρ, hne, rfl⟩
      have hcomp := state_ratio_comparisons E hσ hEσ hε hρ hne hrσ hrE
      calc
        meanAlphaForm α (E.apply σ) (E.apply (ρ - σ)) /
            meanAlphaForm α σ (ρ - σ) ≤
          (1 - ε)⁻¹ * (kappa0Form (E.apply σ) (E.apply (ρ - σ)) /
            kappa0Form σ (ρ - σ)) := hcomp.1
        _ ≤ (1 - ε)⁻¹ * stateSDPI E σ :=
          mul_le_mul_of_nonneg_left
            (le_csSup (state_ratioSet_bddAbove E hσ) ⟨ρ, hρ, hne, rfl⟩)
            (inv_nonneg.mpr hε.le)
  · have hA : {r : ℝ | ∃ ρ : CMatrix n,
        IsDensity ρ ∧ ρ ≠ σ ∧
        r = meanAlphaForm α (E.apply σ) (E.apply (ρ - σ)) /
          meanAlphaForm α σ (ρ - σ)} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨ρ, hρ, hne, _⟩
      exact hex ⟨ρ, hρ, hne⟩
    have h0 : {r : ℝ | ∃ ρ : CMatrix n,
        IsDensity ρ ∧ ρ ≠ σ ∧
        r = kappa0Form (E.apply σ) (E.apply (ρ - σ)) /
          kappa0Form σ (ρ - σ)} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨ρ, hρ, hne, _⟩
      exact hex ⟨ρ, hρ, hne⟩
    unfold stateSDPIAlpha stateSDPI
    rw [hA, h0]
    simp

/-- The lower comparison for the same fixed channel and reference state. -/
theorem stateSDPIAlpha_ge_of_ratio {n : ℕ} (α : ℝ) (E : QuantumChannel n n)
    {σ : CMatrix n} {ε : ℝ}
    (hσ : IsFullRankDensity σ) (hEσ : IsFullRankDensity (E.apply σ))
    (hε : 0 < 1 - ε)
    (hrσ : ∀ i j, meanAlphaWeightRatio α
      (hσ.2.isHermitian.eigenvalues i / hσ.2.isHermitian.eigenvalues j) ∈
        Set.Icc (1 - ε) 1)
    (hrE : ∀ i j, meanAlphaWeightRatio α
      (hEσ.2.isHermitian.eigenvalues i / hEσ.2.isHermitian.eigenvalues j) ∈
        Set.Icc (1 - ε) 1) :
    (1 - ε) * stateSDPI E σ ≤ stateSDPIAlpha α E σ := by
  by_cases hex : ∃ ρ : CMatrix n, IsDensity ρ ∧ ρ ≠ σ
  · obtain ⟨ρ₀, hρ₀, hne₀⟩ := hex
    have hbdd : BddAbove {r : ℝ | ∃ ρ : CMatrix n,
        IsDensity ρ ∧ ρ ≠ σ ∧
        r = meanAlphaForm α (E.apply σ) (E.apply (ρ - σ)) /
          meanAlphaForm α σ (ρ - σ)} := by
      obtain ⟨M, hM⟩ := state_ratioSet_bddAbove E hσ
      refine ⟨(1 - ε)⁻¹ * M, ?_⟩
      rintro r ⟨ρ, hρ, hne, rfl⟩
      have hcomp := state_ratio_comparisons E hσ hEσ hε hρ hne hrσ hrE
      exact hcomp.1.trans (mul_le_mul_of_nonneg_left
        (hM ⟨ρ, hρ, hne, rfl⟩) (inv_nonneg.mpr hε.le))
    unfold stateSDPIAlpha stateSDPI
    rw [mul_comm (1 - ε), ← le_div_iff₀ hε]
    refine csSup_le (s := {r : ℝ | ∃ ρ : CMatrix n,
      IsDensity ρ ∧ ρ ≠ σ ∧
      r = kappa0Form (E.apply σ) (E.apply (ρ - σ)) /
        kappa0Form σ (ρ - σ)}) ?_ ?_
    · exact ⟨kappa0Form (E.apply σ) (E.apply (ρ₀ - σ)) /
        kappa0Form σ (ρ₀ - σ), ⟨ρ₀, hρ₀, hne₀, rfl⟩⟩
    · rintro r ⟨ρ, hρ, hne, rfl⟩
      have hcomp := state_ratio_comparisons E hσ hEσ hε hρ hne hrσ hrE
      calc
        kappa0Form (E.apply σ) (E.apply (ρ - σ)) / kappa0Form σ (ρ - σ) ≤
            (meanAlphaForm α (E.apply σ) (E.apply (ρ - σ)) /
              meanAlphaForm α σ (ρ - σ)) / (1 - ε) := by
          apply (le_div_iff₀ hε).mpr
          simpa [mul_comm] using hcomp.2
        _ ≤ (sSup {r : ℝ | ∃ ρ : CMatrix n,
            IsDensity ρ ∧ ρ ≠ σ ∧
            r = meanAlphaForm α (E.apply σ) (E.apply (ρ - σ)) /
              meanAlphaForm α σ (ρ - σ)}) / (1 - ε) :=
          div_le_div_of_nonneg_right (le_csSup hbdd ⟨ρ, hρ, hne, rfl⟩) hε.le
  · have hA : {r : ℝ | ∃ ρ : CMatrix n,
        IsDensity ρ ∧ ρ ≠ σ ∧
        r = meanAlphaForm α (E.apply σ) (E.apply (ρ - σ)) /
          meanAlphaForm α σ (ρ - σ)} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨ρ, hρ, hne, _⟩
      exact hex ⟨ρ, hρ, hne⟩
    have h0 : {r : ℝ | ∃ ρ : CMatrix n,
        IsDensity ρ ∧ ρ ≠ σ ∧
        r = kappa0Form (E.apply σ) (E.apply (ρ - σ)) /
          kappa0Form σ (ρ - σ)} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨ρ, hρ, hne, _⟩
      exact hex ⟨ρ, hρ, hne⟩
    unfold stateSDPIAlpha stateSDPI
    rw [hA, h0]
    simp

private theorem eigenvalue_le_one_of_density {n : ℕ} {σ : CMatrix n}
    (hσ : IsDensity σ) (i : Fin n) : hσ.1.isHermitian.eigenvalues i ≤ 1 := by
  have hsumC : (∑ j, (hσ.1.isHermitian.eigenvalues j : ℂ)) = 1 := by
    calc
      (∑ j, (hσ.1.isHermitian.eigenvalues j : ℂ)) = Matrix.trace σ :=
        hσ.1.isHermitian.trace_eq_sum_eigenvalues.symm
      _ = 1 := hσ.2
  have hsum : ∑ j, hσ.1.isHermitian.eigenvalues j = 1 := by
    exact_mod_cast hsumC
  calc
    hσ.1.isHermitian.eigenvalues i ≤ ∑ j, hσ.1.isHermitian.eigenvalues j :=
      Finset.single_le_sum (fun j _ => hσ.1.eigenvalues_nonneg j) (Finset.mem_univ i)
    _ = 1 := hsum

private theorem eigenvalue_ge_of_algebraMap_le {n : ℕ} {σ : CMatrix n} {δ : ℝ}
    (hσ : σ.IsHermitian) (hδ : algebraMap ℝ (CMatrix n) δ ≤ σ) (i : Fin n) :
    δ ≤ hσ.eigenvalues i := by
  exact (algebraMap_le_iff_le_spectrum (a := σ) (r := δ) hσ.isSelfAdjoint).mp hδ
    (hσ.eigenvalues i) (hσ.eigenvalues_mem_spectrum_real i)

/-- Local spectral ratios lie in `[δ,δ⁻¹]` when `δI` is below the reference
state. The upper eigenvalue bound comes from unit trace. -/
theorem spectralRatio_mem_Icc {n : ℕ} {σ : CMatrix n} {δ : ℝ}
    (hδ : 0 < δ) (hσ : IsFullRankDensity σ)
    (hδσ : algebraMap ℝ (CMatrix n) δ ≤ σ) (i j : Fin n) :
    hσ.2.isHermitian.eigenvalues i / hσ.2.isHermitian.eigenvalues j ∈
      Set.Icc δ δ⁻¹ := by
  have hiδ := eigenvalue_ge_of_algebraMap_le hσ.2.isHermitian hδσ i
  have hjδ := eigenvalue_ge_of_algebraMap_le hσ.2.isHermitian hδσ j
  have hi1 := eigenvalue_le_one_of_density hσ.1 i
  have hj1 := eigenvalue_le_one_of_density hσ.1 j
  have hjpos := hσ.2.eigenvalues_pos j
  constructor
  · apply (le_div_iff₀ hjpos).mpr
    calc
      δ * hσ.2.isHermitian.eigenvalues j ≤ δ * 1 :=
        mul_le_mul_of_nonneg_left hj1 hδ.le
      _ = δ := mul_one δ
      _ ≤ hσ.2.isHermitian.eigenvalues i := hiδ
  · apply (div_le_iff₀ hjpos).mpr
    calc
      hσ.2.isHermitian.eigenvalues i ≤ 1 := hi1
      _ = δ⁻¹ * δ := by field_simp [hδ.ne']
      _ ≤ δ⁻¹ * hσ.2.isHermitian.eigenvalues j :=
        mul_le_mul_of_nonneg_left hjδ (inv_nonneg.mpr hδ.le)

private theorem tensorMatrix_posSemidef {m n : ℕ} {σ : CMatrix m} {τ : CMatrix n}
    (hσ : σ.PosSemidef) (hτ : τ.PosSemidef) : (tensorMatrix σ τ).PosSemidef := by
  simpa [tensorMatrix, Matrix.reindex_apply] using
    (hσ.kronecker hτ).submatrix (tensorFinEquiv m n)

private theorem tensorMatrix_fullRankDensity {m n : ℕ} {σ : CMatrix m} {τ : CMatrix n}
    (hσ : IsFullRankDensity σ) (hτ : IsFullRankDensity τ) :
    IsFullRankDensity (tensorMatrix σ τ) := by
  have hpos : (tensorMatrix σ τ).PosDef := by
    simpa [tensorMatrix, Matrix.reindex_apply] using
      (hσ.2.kronecker hτ.2).submatrix (tensorFinEquiv m n).injective
  refine ⟨⟨tensorMatrix_posSemidef hσ.1.1 hτ.1.1, ?_⟩, hpos⟩
  rw [tensorMatrix_trace, hσ.1.2, hτ.1.2, mul_one]

private theorem tensorMatrix_le_of_le {m n : ℕ} {A B : CMatrix m} {C D : CMatrix n}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hAB : A ≤ B) (hCD : C ≤ D) :
    tensorMatrix A C ≤ tensorMatrix B D := by
  have hD : 0 ≤ D := hC.trans hCD
  have h₁ := tensorMatrix_posSemidef (Matrix.le_iff.mp hAB)
    (Matrix.nonneg_iff_posSemidef.mp hD)
  have h₂ := tensorMatrix_posSemidef (Matrix.nonneg_iff_posSemidef.mp hA)
    (Matrix.le_iff.mp hCD)
  rw [Matrix.le_iff]
  have heq : tensorMatrix (B - A) D + tensorMatrix A (D - C) =
      tensorMatrix B D - tensorMatrix A C := by
    rw [tensorMatrix_sub_left, tensorMatrix_sub_right]
    abel
  rw [← heq]
  exact h₁.add h₂

private theorem algebraMap_sq_le_tensorMatrix {m n : ℕ}
    {σ : CMatrix m} {τ : CMatrix n} {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hδσ : algebraMap ℝ (CMatrix m) δ ≤ σ)
    (hδτ : algebraMap ℝ (CMatrix n) δ ≤ τ) :
    algebraMap ℝ (CMatrix (m * n)) (δ ^ 2) ≤ tensorMatrix σ τ := by
  have hmap : tensorMatrix (algebraMap ℝ (CMatrix m) δ) (algebraMap ℝ (CMatrix n) δ) =
      algebraMap ℝ (CMatrix (m * n)) (δ ^ 2) := by
    simp only [Algebra.algebraMap_eq_smul_one, tensorMatrix_smul_left,
      tensorMatrix_smul_right, tensorMatrix_one, pow_two]
    rw [smul_smul]
  rw [← hmap]
  apply tensorMatrix_le_of_le _ _ hδσ hδτ
  · rw [Matrix.nonneg_iff_posSemidef, Algebra.algebraMap_eq_smul_one]
    exact Matrix.PosSemidef.one.smul hδ
  · rw [Matrix.nonneg_iff_posSemidef, Algebra.algebraMap_eq_smul_one]
    exact Matrix.PosSemidef.one.smul hδ

/-- Two-copy spectral ratios lie in the squared interval `[δ²,(δ⁻¹)²]`. -/
theorem tensor_spectralRatio_mem_Icc {m n : ℕ}
    {σ : CMatrix m} {τ : CMatrix n} {δ : ℝ}
    (hδ : 0 < δ) (hστ : IsFullRankDensity (tensorMatrix σ τ))
    (hδσ : algebraMap ℝ (CMatrix m) δ ≤ σ)
    (hδτ : algebraMap ℝ (CMatrix n) δ ≤ τ) (i j : Fin (m * n)) :
    hστ.2.isHermitian.eigenvalues i / hστ.2.isHermitian.eigenvalues j ∈
      Set.Icc (δ ^ 2) (δ⁻¹ ^ 2) := by
  have hlow : algebraMap ℝ (CMatrix (m * n)) (δ ^ 2) ≤ tensorMatrix σ τ :=
    algebraMap_sq_le_tensorMatrix hδ.le hδσ hδτ
  simpa only [inv_pow] using
    spectralRatio_mem_Icc (sq_pos_of_pos hδ) hστ hlow i j

/-- Upper SDPI comparison using the local spectral-ratio interval directly. -/
theorem stateSDPIAlpha_le_of_interval {n : ℕ} (α : ℝ) (E : QuantumChannel n n)
    {σ : CMatrix n} {δ ε : ℝ}
    (hδ : 0 < δ) (hσ : IsFullRankDensity σ) (hEσ : IsFullRankDensity (E.apply σ))
    (_hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hδσ : algebraMap ℝ (CMatrix n) δ ≤ σ)
    (hδEσ : algebraMap ℝ (CMatrix n) δ ≤ E.apply σ)
    (hr : ∀ z ∈ Set.Icc δ δ⁻¹, meanAlphaWeightRatio α z ∈ Set.Icc (1 - ε) 1) :
    stateSDPIAlpha α E σ ≤ (1 - ε)⁻¹ * stateSDPI E σ := by
  apply stateSDPIAlpha_le_of_ratio α E hσ hEσ (sub_pos.mpr hε₁)
  · intro i j
    exact hr _ (spectralRatio_mem_Icc hδ hσ hδσ i j)
  · intro i j
    exact hr _ (spectralRatio_mem_Icc hδ hEσ hδEσ i j)

/-- Lower SDPI comparison for two copies, using the squared spectral-ratio
interval and the same fixed channel and state as the local estimate. -/
theorem stateSDPIAlpha_tensor_ge_of_interval {n : ℕ} (α : ℝ) (E : QuantumChannel n n)
    {σ : CMatrix n} {δ ε : ℝ}
    (hδ : 0 < δ) (hσ : IsFullRankDensity σ) (hEσ : IsFullRankDensity (E.apply σ))
    (_hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hδσ : algebraMap ℝ (CMatrix n) δ ≤ σ)
    (hδEσ : algebraMap ℝ (CMatrix n) δ ≤ E.apply σ)
    (hr : ∀ z ∈ Set.Icc (δ ^ 2) (δ⁻¹ ^ 2),
      meanAlphaWeightRatio α z ∈ Set.Icc (1 - ε) 1) :
    (1 - ε) * stateSDPI (E.tensor E) (tensorMatrix σ σ) ≤
      stateSDPIAlpha α (E.tensor E) (tensorMatrix σ σ) := by
  have hσσ := tensorMatrix_fullRankDensity hσ hσ
  have hout' := tensorMatrix_fullRankDensity hEσ hEσ
  have hout : IsFullRankDensity ((E.tensor E).apply (tensorMatrix σ σ)) := by
    rw [QuantumChannel.apply_tensor]
    exact hout'
  apply stateSDPIAlpha_ge_of_ratio α (E.tensor E) hσσ hout (sub_pos.mpr hε₁)
  · intro i j
    exact hr _ (tensor_spectralRatio_mem_Icc hδ hσσ hδσ hδσ i j)
  · intro i j
    have hz := tensor_spectralRatio_mem_Icc hδ hout' hδEσ hδEσ i j
    simpa only [QuantumChannel.apply_tensor] using hr _ hz

/-- The stronger two-copy interval hypothesis implies the local one. -/
theorem meanAlphaWeightRatio_local_of_tensor {α ε δ z : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h : ∀ w ∈ Set.Icc (δ ^ 2) (δ⁻¹ ^ 2),
      meanAlphaWeightRatio α w ∈ Set.Icc (1 - ε) 1)
    (hz : z ∈ Set.Icc δ δ⁻¹) : meanAlphaWeightRatio α z ∈ Set.Icc (1 - ε) 1 := by
  apply h z
  have hlow : δ ^ 2 ≤ δ := by
    have := mul_le_mul_of_nonneg_left hδ1 hδ.le
    simpa [pow_two] using this
  have hinv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
  have hupp : δ⁻¹ ≤ δ⁻¹ ^ 2 := by
    have hnonneg := mul_nonneg (inv_nonneg.mpr hδ.le) (sub_nonneg.mpr hinv)
    nlinarith
  exact ⟨hlow.trans hz.1, hz.2.trans hupp⟩

end

end Tensorization
