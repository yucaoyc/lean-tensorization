module

public import Tensorization.RelativeEntropy.Basic
public import Tensorization.RelativeEntropy.Scalar

import Mathlib.Tactic

@[expose] public section

namespace Tensorization

noncomputable section

open scoped BigOperators ComplexOrder Kronecker Matrix.Norms.Frobenius
open InformationTheory

/-- The squared inner-product overlap between two unitary eigenbases. -/
noncomputable def unitaryOverlap {n : ℕ}
    (U V : unitary (CMatrix n)) (i j : Fin n) : ℝ :=
  Complex.normSq ((((star U : unitary (CMatrix n)) : CMatrix n) * V) i j)

theorem unitaryOverlap_nonneg {n : ℕ} (U V : unitary (CMatrix n)) (i j : Fin n) :
    0 ≤ unitaryOverlap U V i j := Complex.normSq_nonneg _

private theorem unitaryOverlap_mul_star {n : ℕ} (U V : unitary (CMatrix n)) :
    (((star U : unitary (CMatrix n)) : CMatrix n) * V) *
      star (((star U : unitary (CMatrix n)) : CMatrix n) * V) = 1 := by
  exact Unitary.mul_star_self_of_mem (star U * V).prop

private theorem unitaryOverlap_star_mul {n : ℕ} (U V : unitary (CMatrix n)) :
    star (((star U : unitary (CMatrix n)) : CMatrix n) * V) *
      (((star U : unitary (CMatrix n)) : CMatrix n) * V) = 1 := by
  exact Unitary.star_mul_self_of_mem (star U * V).prop

/-- Every overlap row sums to one. -/
theorem sum_unitaryOverlap_row {n : ℕ} (U V : unitary (CMatrix n)) (i : Fin n) :
    ∑ j, unitaryOverlap U V i j = 1 := by
  let W : CMatrix n := ((star U : unitary (CMatrix n)) : CMatrix n) * V
  have h := congr_fun (congr_fun (unitaryOverlap_mul_star U V) i) i
  change (W * star W) i i = (1 : CMatrix n) i i at h
  have hre := congrArg Complex.re h
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, RCLike.star_def,
    Complex.re_sum] at hre
  rw [show (∑ j, (W i j * (starRingEnd ℂ) (W i j)).re) =
      ∑ j, unitaryOverlap U V i j by
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self]
    rfl] at hre
  exact hre

/-- Every overlap column sums to one. -/
theorem sum_unitaryOverlap_col {n : ℕ} (U V : unitary (CMatrix n)) (j : Fin n) :
    ∑ i, unitaryOverlap U V i j = 1 := by
  let W : CMatrix n := ((star U : unitary (CMatrix n)) : CMatrix n) * V
  have h := congr_fun (congr_fun (unitaryOverlap_star_mul U V) j) j
  change (star W * W) j j = (1 : CMatrix n) j j at h
  have hre := congrArg Complex.re h
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, RCLike.star_def,
    Complex.re_sum] at hre
  rw [show (∑ i, ((starRingEnd ℂ) (W i j) * W i j).re) =
      ∑ i, unitaryOverlap U V i j by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.normSq_eq_conj_mul_self]
    rfl] at hre
  exact hre

theorem sum_unitaryOverlap_mul_left {n : ℕ} (U V : unitary (CMatrix n))
    (f : Fin n → ℝ) : (∑ i, ∑ j, unitaryOverlap U V i j * f i) = ∑ i, f i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul, sum_unitaryOverlap_row, one_mul]

theorem sum_unitaryOverlap_mul_right {n : ℕ} (U V : unitary (CMatrix n))
    (f : Fin n → ℝ) : (∑ i, ∑ j, unitaryOverlap U V i j * f j) = ∑ j, f j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, sum_unitaryOverlap_col, one_mul]

/-- A mixed trace in two arbitrary unitary eigenbases. -/
theorem trace_unitary_diagonal_mul_re {n : ℕ} (U V : unitary (CMatrix n))
    (r s : Fin n → ℝ) :
    (Matrix.trace (((U : CMatrix n) * Matrix.diagonal (fun i => (r i : ℂ)) *
        ((star U : unitary (CMatrix n)) : CMatrix n)) *
      ((V : CMatrix n) * Matrix.diagonal (fun j => (s j : ℂ)) *
        ((star V : unitary (CMatrix n)) : CMatrix n)))).re =
      ∑ i, ∑ j, unitaryOverlap U V i j * r i * s j := by
  let W : CMatrix n := ((star U : unitary (CMatrix n)) : CMatrix n) * V
  have htrace : Matrix.trace (((U : CMatrix n) * Matrix.diagonal (fun i => (r i : ℂ)) *
        ((star U : unitary (CMatrix n)) : CMatrix n)) *
      ((V : CMatrix n) * Matrix.diagonal (fun j => (s j : ℂ)) *
        ((star V : unitary (CMatrix n)) : CMatrix n))) =
      Matrix.trace (Matrix.diagonal (fun i => (r i : ℂ)) * W *
        Matrix.diagonal (fun j => (s j : ℂ)) * star W) := by
    calc
      _ = Matrix.trace ((U : CMatrix n) * (Matrix.diagonal (fun i => (r i : ℂ)) * W *
          Matrix.diagonal (fun j => (s j : ℂ)) *
          ((star V : unitary (CMatrix n)) : CMatrix n))) := by
            simp only [W, Matrix.mul_assoc]
      _ = Matrix.trace ((Matrix.diagonal (fun i => (r i : ℂ)) * W *
          Matrix.diagonal (fun j => (s j : ℂ)) *
          ((star V : unitary (CMatrix n)) : CMatrix n)) * (U : CMatrix n)) :=
            Matrix.trace_mul_comm _ _
      _ = _ := by
            simp only [W, Matrix.mul_assoc]
            simp
  rw [htrace]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, RCLike.star_def, Complex.re_sum]
  simp [Matrix.diagonal]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change _ = Complex.normSq (W i j) * r i * s j
  rw [Complex.normSq_apply]
  ring

/-- Mixed traces against a spectral function, with no commutation assumption. -/
theorem trace_mul_hermitianCFC_re {n : ℕ} {ρ σ : CMatrix n}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (f : ℝ → ℝ) :
    (Matrix.trace (ρ * hermitianCFC f σ)).re =
      ∑ i, ∑ j, unitaryOverlap hρ.eigenvectorUnitary hσ.eigenvectorUnitary i j *
        hρ.eigenvalues i * f (hσ.eigenvalues j) := by
  rw [hermitianCFC_eq f hσ]
  conv_lhs => rw [hρ.spectral_theorem]
  exact trace_unitary_diagonal_mul_re hρ.eigenvectorUnitary hσ.eigenvectorUnitary
    hρ.eigenvalues (fun j => f (hσ.eigenvalues j))

/-- Squared Frobenius norm as the real part of `trace (A* A)`. -/
theorem frobenius_norm_sq_eq_trace_star_mul {n : ℕ} (A : CMatrix n) :
    ‖A‖ ^ 2 = (Matrix.trace (star A * A)).re := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]
  rw [Real.sq_sqrt (by positivity)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, RCLike.star_def,
    Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.sq_norm, ← Complex.normSq_eq_conj_mul_self]
  exact Complex.ofReal_re _

/-- Squared Frobenius norm as `trace (A²)` for Hermitian `A`. -/
theorem frobenius_norm_sq_eq_trace_mul_self {n : ℕ} {A : CMatrix n}
    (hA : A.IsHermitian) : ‖A‖ ^ 2 = (Matrix.trace (A * A)).re := by
  rw [frobenius_norm_sq_eq_trace_star_mul, Matrix.star_eq_conjTranspose, hA.eq]

/-- Squared trace in the canonical eigenbasis. -/
theorem trace_mul_self_re {n : ℕ} {A : CMatrix n} (hA : A.IsHermitian) :
    (Matrix.trace (A * A)).re = ∑ i, hA.eigenvalues i ^ 2 := by
  conv_lhs => rw [hA.spectral_theorem, ← map_mul]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal]
  simp [pow_two]

/-- The total functional calculus of the identity is the original Hermitian matrix. -/
theorem hermitianCFC_id {n : ℕ} {A : CMatrix n} (hA : A.IsHermitian) :
    hermitianCFC id A = A := by
  rw [hermitianCFC_eq _ hA, ← hA.cfc_eq, cfc_id ℝ A hA.isSelfAdjoint]

/-- Mixed spectral expansion of a squared difference. -/
theorem sum_unitaryOverlap_mul_sq_sub {n : ℕ} (U V : unitary (CMatrix n))
    (r s : Fin n → ℝ) :
    (∑ i, ∑ j, unitaryOverlap U V i j * (r i - s j) ^ 2) =
      (∑ i, r i ^ 2) + (∑ j, s j ^ 2) -
        2 * (∑ i, ∑ j, unitaryOverlap U V i j * r i * s j) := by
  have hr : (∑ i, ∑ j, unitaryOverlap U V i j * r i ^ 2) = ∑ i, r i ^ 2 := by
    exact sum_unitaryOverlap_mul_left U V (fun i => r i ^ 2)
  have hs : (∑ i, ∑ j, unitaryOverlap U V i j * s j ^ 2) = ∑ j, s j ^ 2 := by
    exact sum_unitaryOverlap_mul_right U V (fun j => s j ^ 2)
  have htwo : (∑ i, ∑ j, unitaryOverlap U V i j * (2 * r i * s j)) =
      2 * (∑ i, ∑ j, unitaryOverlap U V i j * r i * s j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hr, hs, htwo]
  abel

/-- The joint spectral Frobenius formula for arbitrary density and full-rank reference matrices. -/
theorem frobenius_norm_sq_joint_spectral {n : ℕ} {ρ σ : CMatrix n}
    (hρ : IsDensity ρ) (hσ : IsFullRankDensity σ) :
    ‖ρ - σ‖ ^ 2 =
      ∑ i, ∑ j, unitaryOverlap hρ.1.isHermitian.eigenvectorUnitary
        hσ.1.1.isHermitian.eigenvectorUnitary i j *
        (hρ.1.isHermitian.eigenvalues i - hσ.1.1.isHermitian.eigenvalues j) ^ 2 := by
  let U := hρ.1.isHermitian.eigenvectorUnitary
  let V := hσ.1.1.isHermitian.eigenvectorUnitary
  have hmixed := trace_mul_hermitianCFC_re hρ.1.isHermitian hσ.1.1.isHermitian id
  rw [hermitianCFC_id hσ.1.1.isHermitian] at hmixed
  simp only [id_eq] at hmixed
  have hexpand : (ρ - σ) * (ρ - σ) = ρ * ρ - ρ * σ - σ * ρ + σ * σ := by
    noncomm_ring
  have hdiff : (Matrix.trace ((ρ - σ) * (ρ - σ))).re =
      (Matrix.trace (ρ * ρ)).re - 2 * (Matrix.trace (ρ * σ)).re +
        (Matrix.trace (σ * σ)).re := by
    rw [hexpand]
    simp only [Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re]
    rw [Matrix.trace_mul_comm σ ρ]
    ring
  rw [frobenius_norm_sq_eq_trace_mul_self (hρ.1.isHermitian.sub hσ.1.1.isHermitian),
    hdiff, trace_mul_self_re hρ.1.isHermitian, trace_mul_self_re hσ.1.1.isHermitian,
    hmixed, sum_unitaryOverlap_mul_sq_sub]
  ring

/-- Expansion of `s * klFun (r/s)`; the `r = 0` branch uses `klFun 0 = 1`. -/
theorem mul_klFun_div {r s : ℝ} (hs : 0 < s) :
    s * klFun (r / s) = r * Real.log r - r * Real.log s + s - r := by
  by_cases hr : r = 0
  · subst r
    simp [klFun_zero]
  · rw [klFun_apply, Real.log_div hr hs.ne']
    field_simp [hs.ne']

/-- The joint spectral KL formula, with independent eigenbases and no commutation assumption. -/
theorem quantumRelativeEntropy_joint_spectral {n : ℕ} {ρ σ : CMatrix n}
    (hρ : IsDensity ρ) (hσ : IsFullRankDensity σ) :
    quantumRelativeEntropy ρ σ =
      ∑ i, ∑ j, unitaryOverlap hρ.1.isHermitian.eigenvectorUnitary
        hσ.1.1.isHermitian.eigenvectorUnitary i j *
        hσ.1.1.isHermitian.eigenvalues j *
        klFun (hρ.1.isHermitian.eigenvalues i / hσ.1.1.isHermitian.eigenvalues j) := by
  let U := hρ.1.isHermitian.eigenvectorUnitary
  let V := hσ.1.1.isHermitian.eigenvectorUnitary
  let r := hρ.1.isHermitian.eigenvalues
  let s := hσ.1.1.isHermitian.eigenvalues
  have hfirst : (Matrix.trace (hermitianCFC (fun x : ℝ => x * Real.log x) ρ)).re =
      ∑ i, ∑ j, unitaryOverlap U V i j * r i * Real.log (r i) := by
    rw [hermitianCFC_trace_re hρ.1.isHermitian]
    simpa only [mul_assoc] using
      (sum_unitaryOverlap_mul_left U V (fun i => r i * Real.log (r i))).symm
  have hnorm : (∑ i, ∑ j, unitaryOverlap U V i j * (s j - r i)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [sum_unitaryOverlap_mul_right U V s, sum_unitaryOverlap_mul_left U V r,
      IsDensity.sum_eigenvalues hσ.1, hρ.sum_eigenvalues, sub_self]
  have hRHS : (∑ i, ∑ j, unitaryOverlap U V i j * s j * klFun (r i / s j)) =
      (∑ i, ∑ j, unitaryOverlap U V i j * r i * Real.log (r i)) -
        ∑ i, ∑ j, unitaryOverlap U V i j * r i * Real.log (s j) := by
    calc
      _ = ∑ i, ∑ j, (unitaryOverlap U V i j *
          (r i * Real.log (r i) - r i * Real.log (s j)) +
            unitaryOverlap U V i j * (s j - r i)) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [mul_assoc, mul_klFun_div (hσ.2.eigenvalues_pos j)]
          ring
      _ = (∑ i, ∑ j, unitaryOverlap U V i j *
          (r i * Real.log (r i) - r i * Real.log (s j))) +
            ∑ i, ∑ j, unitaryOverlap U V i j * (s j - r i) := by
          simp only [Finset.sum_add_distrib]
      _ = (∑ i, ∑ j, unitaryOverlap U V i j *
          (r i * Real.log (r i) - r i * Real.log (s j))) := by rw [hnorm, add_zero]
      _ = _ := by simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc]
  rw [quantumRelativeEntropy, matrixLog, hfirst,
    trace_mul_hermitianCFC_re hρ.1.isHermitian hσ.1.1.isHermitian]
  exact hRHS.symm

private theorem weighted_klFun_quad_bounds {q r s a : ℝ}
    (hq : 0 ≤ q) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (has : a ≤ s) :
    (a / 2) * (q * (r - s) ^ 2) ≤ q * s * klFun (r / s) ∧
      q * s * klFun (r / s) ≤ a⁻¹ * (q * (r - s) ^ 2) := by
  have hratio0 : 0 ≤ r / s := div_nonneg hr0 hs0.le
  have haInv : 1 ≤ a⁻¹ := (one_le_inv₀ ha0).mpr ha1
  have hratio1 : r / s ≤ a⁻¹ := by
    apply (div_le_iff₀ hs0).mpr
    calc
      r ≤ 1 := hr1
      _ = a⁻¹ * a := (inv_mul_cancel₀ ha0.ne').symm
      _ ≤ a⁻¹ * s := mul_le_mul_of_nonneg_left has (inv_nonneg.mpr ha0.le)
  have hscalarLower := sq_sub_one_div_le_klFun haInv hratio0 hratio1
  have hlower0 := mul_le_mul_of_nonneg_left hscalarLower hs0.le
  have hlower : a / (2 * s) * (r - s) ^ 2 ≤ s * klFun (r / s) := by
    calc
      _ = s * ((r / s - 1) ^ 2 / (2 * a⁻¹)) := by
        field_simp [hs0.ne', ha0.ne']
      _ ≤ _ := hlower0
  have hcoef : a / 2 ≤ a / (2 * s) := by
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (mul_pos (by norm_num) hs0)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hs1 ha0.le]
  have hupper0 := klFun_le_sq_sub_one hratio0
  have hupper : s * klFun (r / s) ≤ s⁻¹ * (r - s) ^ 2 := by
    calc
      _ ≤ s * (r / s - 1) ^ 2 := mul_le_mul_of_nonneg_left hupper0 hs0.le
      _ = _ := by field_simp [hs0.ne']
  have hinv : s⁻¹ ≤ a⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le ha0 has
  constructor
  · calc
      (a / 2) * (q * (r - s) ^ 2) = q * ((a / 2) * (r - s) ^ 2) := by ring
      _ ≤ q * ((a / (2 * s)) * (r - s) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)) hq
      _ ≤ q * (s * klFun (r / s)) := mul_le_mul_of_nonneg_left hlower hq
      _ = q * s * klFun (r / s) := by ring
  · calc
      q * s * klFun (r / s) = q * (s * klFun (r / s)) := by ring
      _ ≤ q * (s⁻¹ * (r - s) ^ 2) := mul_le_mul_of_nonneg_left hupper hq
      _ ≤ q * (a⁻¹ * (r - s) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hinv (sq_nonneg _)) hq
      _ = a⁻¹ * (q * (r - s) ^ 2) := by ring

/-- Uniform squared-Frobenius equivalence for every `0 < a ≤ 1` below the reference spectrum. -/
theorem quantumRelativeEntropy_frobenius_bounds {n : ℕ} {ρ σ : CMatrix n}
    (hρ : IsDensity ρ) (hσ : IsFullRankDensity σ) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1)
    (ha : ∀ j, a ≤ hσ.1.1.isHermitian.eigenvalues j) :
    (a / 2) * ‖ρ - σ‖ ^ 2 ≤ quantumRelativeEntropy ρ σ ∧
      quantumRelativeEntropy ρ σ ≤ a⁻¹ * ‖ρ - σ‖ ^ 2 := by
  let U := hρ.1.isHermitian.eigenvectorUnitary
  let V := hσ.1.1.isHermitian.eigenvectorUnitary
  let r := hρ.1.isHermitian.eigenvalues
  let s := hσ.1.1.isHermitian.eigenvalues
  rw [quantumRelativeEntropy_joint_spectral hρ hσ, frobenius_norm_sq_joint_spectral hρ hσ]
  change (a / 2) * (∑ i, ∑ j, unitaryOverlap U V i j * (r i - s j) ^ 2) ≤
      (∑ i, ∑ j, unitaryOverlap U V i j * s j * klFun (r i / s j)) ∧
    (∑ i, ∑ j, unitaryOverlap U V i j * s j * klFun (r i / s j)) ≤
      a⁻¹ * (∑ i, ∑ j, unitaryOverlap U V i j * (r i - s j) ^ 2)
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    exact (weighted_klFun_quad_bounds (unitaryOverlap_nonneg U V i j)
      (hρ.1.eigenvalues_nonneg i) (hρ.eigenvalues_le_one i)
      (hσ.2.eigenvalues_pos j) (IsDensity.eigenvalues_le_one hσ.1 j)
      ha0 ha1 (ha j)).1
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    exact (weighted_klFun_quad_bounds (unitaryOverlap_nonneg U V i j)
      (hρ.1.eigenvalues_nonneg i) (hρ.eigenvalues_le_one i)
      (hσ.2.eigenvalues_pos j) (IsDensity.eigenvalues_le_one hσ.1 j)
      ha0 ha1 (ha j)).2

/-- A positive modulus bounded by one and by every reference eigenvalue exists. -/
theorem exists_quantumRelativeEntropy_frobenius_bounds {n : ℕ} {σ : CMatrix n}
    (hσ : IsFullRankDensity σ) : ∃ a : ℝ,
      0 < a ∧ a ≤ 1 ∧ (∀ j, a ≤ hσ.1.1.isHermitian.eigenvalues j) ∧
        ∀ {ρ : CMatrix n}, IsDensity ρ →
          (a / 2) * ‖ρ - σ‖ ^ 2 ≤ quantumRelativeEntropy ρ σ ∧
            quantumRelativeEntropy ρ σ ≤ a⁻¹ * ‖ρ - σ‖ ^ 2 := by
  let i0 : Fin n := ⟨0, hσ.1.pos_dimension⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ hσ.1.1.isHermitian.eigenvalues
    ⟨i0, Finset.mem_univ i0⟩
  let a := min 1 (hσ.1.1.isHermitian.eigenvalues i)
  refine ⟨a, lt_min zero_lt_one (hσ.2.eigenvalues_pos i), min_le_left _ _, ?_, ?_⟩
  · intro j
    exact (min_le_right _ _).trans (hi j (Finset.mem_univ j))
  · intro ρ hρ
    exact quantumRelativeEntropy_frobenius_bounds hρ hσ
      (lt_min zero_lt_one (hσ.2.eigenvalues_pos i)) (min_le_left _ _)
      (fun j => (min_le_right _ _).trans (hi j (Finset.mem_univ j)))

/-- Relative entropy is nonnegative for every density and full-rank reference. -/
theorem quantumRelativeEntropy_nonneg {n : ℕ} {ρ σ : CMatrix n}
    (hρ : IsDensity ρ) (hσ : IsFullRankDensity σ) : 0 ≤ quantumRelativeEntropy ρ σ := by
  obtain ⟨a, ha0, _, _, hb⟩ := exists_quantumRelativeEntropy_frobenius_bounds hσ
  have h := (hb hρ).1
  nlinarith [sq_nonneg ‖ρ - σ‖]

/-- Faithfulness of relative entropy in the full-rank-reference regime. -/
theorem quantumRelativeEntropy_eq_zero_iff {n : ℕ} {ρ σ : CMatrix n}
    (hρ : IsDensity ρ) (hσ : IsFullRankDensity σ) :
    quantumRelativeEntropy ρ σ = 0 ↔ ρ = σ := by
  constructor
  · intro hzero
    obtain ⟨a, ha0, _, _, hb⟩ := exists_quantumRelativeEntropy_frobenius_bounds hσ
    have h := (hb hρ).1
    rw [hzero] at h
    have hsquare : ‖ρ - σ‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖ρ - σ‖]
    have hnorm : ‖ρ - σ‖ = 0 := (sq_eq_zero_iff).mp hsquare
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · rintro rfl
    exact quantumRelativeEntropy_self hρ.1.isHermitian

/-- Spectral logarithm of a real diagonal matrix. -/
theorem matrixLog_diagonal {n : ℕ} (d : Fin n → ℝ) :
    matrixLog (Matrix.diagonal fun i => (d i : ℂ)) =
      Matrix.diagonal fun i => (Real.log (d i) : ℂ) := by
  have h : (Matrix.diagonal fun i => (d i : ℂ)).IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    simp [IsSelfAdjoint]
  rw [matrixLog, hermitianCFC_eq _ h, ← h.cfc_eq, cfc_diagonal]

/-- Relative entropy against a real diagonal reference, without commuting `ρ` with it. -/
theorem quantumRelativeEntropy_diagonal_right {n : ℕ} {ρ : CMatrix n}
    (hρ : IsDensity ρ) {d : Fin n → ℝ} :
    quantumRelativeEntropy ρ (Matrix.diagonal fun i => (d i : ℂ)) =
      -vonNeumannEntropy ρ - ∑ i, (ρ i i).re * Real.log (d i) := by
  rw [quantumRelativeEntropy_eq_neg_entropy_sub hρ.1.isHermitian, matrixLog_diagonal]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp

/-- On a zero-entropy state, only diagonal reference values on its diagonal support contribute. -/
theorem quantumRelativeEntropy_diagonal_right_eq_neg_log_of_support {n : ℕ}
    {ρ : CMatrix n} (hρ : IsDensity ρ) (hS : vonNeumannEntropy ρ = 0)
    {d : Fin n → ℝ} {c : ℝ} (hsupp : ∀ i, ρ i i ≠ 0 → d i = c) :
    quantumRelativeEntropy ρ (Matrix.diagonal fun i => (d i : ℂ)) = -Real.log c := by
  rw [quantumRelativeEntropy_diagonal_right hρ, hS]
  have hsum : (∑ i, (ρ i i).re * Real.log (d i)) = Real.log c := by
    calc
      _ = ∑ i, (ρ i i).re * Real.log c := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : ρ i i = 0
        · simp [hi]
        · rw [hsupp i hi]
      _ = Real.log c := by rw [← Finset.sum_mul, hρ.sum_diag_re, one_mul]
  rw [hsum]
  ring

/-- An idempotent density matrix has zero von Neumann entropy. -/
theorem vonNeumannEntropy_of_idempotent {n : ℕ} {ρ : CMatrix n}
    (hρ : IsDensity ρ) (hproj : ρ * ρ = ρ) : vonNeumannEntropy ρ = 0 := by
  rw [vonNeumannEntropy_eq_sum_negMulLog_eigenvalues ρ hρ.1.isHermitian]
  apply Finset.sum_eq_zero
  intro i _
  have hfc : cfc (fun x : ℝ => x ^ 2) ρ = cfc (id : ℝ → ℝ) ρ := by
    rw [cfc_pow_id ρ 2 hρ.1.isHermitian.isSelfAdjoint,
      cfc_id ℝ ρ hρ.1.isHermitian.isSelfAdjoint]
    simpa [pow_two] using hproj
  have heq := eqOn_of_cfc_eq_cfc hfc (continuousOn_matrix_spectrum ρ _)
    (continuousOn_matrix_spectrum ρ _) hρ.1.isHermitian.isSelfAdjoint
  have hi := heq (hρ.1.isHermitian.eigenvalues_mem_spectrum_real i)
  simp only [id_eq] at hi
  have hfactor : hρ.1.isHermitian.eigenvalues i *
      (hρ.1.isHermitian.eigenvalues i - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfactor with hi0 | hi1
  · simp [hi0]
  · have hi1' : hρ.1.isHermitian.eigenvalues i = 1 := sub_eq_zero.mp hi1
    simp [hi1']

/-- The unnormalized maximally entangled vector in the canonical flattened tensor basis. -/
def maximallyEntangledVector (N : ℕ) : Fin (N * N) → ℂ :=
  fun i => if ((tensorFinEquiv N N i).1 = (tensorFinEquiv N N i).2) then 1 else 0

/-- The normalized maximally entangled density on `Fin (N * N)`, using the exact
quotient/remainder tensor reindexing. -/
noncomputable def maximallyEntangled (N : ℕ) : CMatrix (N * N) :=
  (N : ℝ)⁻¹ • Matrix.vecMulVec (maximallyEntangledVector N) (star (maximallyEntangledVector N))

private theorem maximallyEntangledVector_dot_star (N : ℕ) :
    maximallyEntangledVector N ⬝ᵥ star (maximallyEntangledVector N) = (N : ℂ) := by
  classical
  calc
    _ = ∑ i : Fin (N * N),
        (if ((tensorFinEquiv N N i).1 = (tensorFinEquiv N N i).2) then (1 : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : ((tensorFinEquiv N N i).1 = (tensorFinEquiv N N i).2) <;>
        simp [maximallyEntangledVector, hi]
    _ = ∑ p : Fin N × Fin N, (if p.1 = p.2 then (1 : ℂ) else 0) := by
      exact (tensorFinEquiv N N).sum_comp
        (fun p : Fin N × Fin N => if p.1 = p.2 then (1 : ℂ) else 0)
    _ = (N : ℂ) := by rw [Fintype.sum_prod_type]; simp

@[simp] theorem maximallyEntangled_zero : maximallyEntangled 0 = 0 := by
  simp [maximallyEntangled]

/-- Diagonal entries of the normalized maximally entangled state. -/
theorem maximallyEntangled_diag_apply (N : ℕ) (i : Fin (N * N)) :
    maximallyEntangled N i i =
      if ((tensorFinEquiv N N i).1 = (tensorFinEquiv N N i).2) then (N : ℂ)⁻¹ else 0 := by
  by_cases hi : ((tensorFinEquiv N N i).1 = (tensorFinEquiv N N i).2) <;>
    simp [maximallyEntangled, Matrix.vecMulVec_apply, maximallyEntangledVector,
      Complex.real_smul, hi]

/-- Cross entries between paired basis vectors of the maximally entangled state. -/
theorem maximallyEntangled_paired_apply (N : ℕ) (k l : Fin N) :
    maximallyEntangled N ((tensorFinEquiv N N).symm (k, k))
      ((tensorFinEquiv N N).symm (l, l)) = (N : ℂ)⁻¹ := by
  simp [maximallyEntangled, Matrix.vecMulVec_apply, maximallyEntangledVector,
    Complex.real_smul]

/-- The normalized maximally entangled matrix is a density matrix for positive `N`. -/
theorem isDensity_maximallyEntangled {N : ℕ} (hN : 0 < N) :
    IsDensity (maximallyEntangled N) := by
  refine ⟨(Matrix.posSemidef_vecMulVec_self_star _).smul
    (inv_nonneg.mpr (Nat.cast_nonneg N)), ?_⟩
  rw [maximallyEntangled, Matrix.trace_smul, Matrix.trace_vecMulVec,
    maximallyEntangledVector_dot_star]
  simp [Complex.real_smul, Nat.cast_ne_zero.mpr hN.ne']

/-- The normalized maximally entangled state is idempotent for positive `N`. -/
theorem maximallyEntangled_mul_self {N : ℕ} (hN : 0 < N) :
    maximallyEntangled N * maximallyEntangled N = maximallyEntangled N := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [maximallyEntangled, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.vecMulVec_mul_vecMulVec, dotProduct_comm, maximallyEntangledVector_dot_star]
  simp only [Matrix.vecMulVec_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  apply congrArg (fun r : ℂ => r • Matrix.vecMulVec (maximallyEntangledVector N)
    (star (maximallyEntangledVector N)))
  push_cast
  field_simp

/-- The normalized maximally entangled state has entropy zero. -/
theorem vonNeumannEntropy_maximallyEntangled {N : ℕ} (hN : 0 < N) :
    vonNeumannEntropy (maximallyEntangled N) = 0 :=
  vonNeumannEntropy_of_idempotent (isDensity_maximallyEntangled hN)
    (maximallyEntangled_mul_self hN)

/-- The entangled-state support formula for an arbitrary real diagonal reference. -/
theorem quantumRelativeEntropy_maximallyEntangled_diagonal_of_support {N : ℕ}
    (hN : 0 < N) {d : Fin (N * N) → ℝ} {c : ℝ}
    (hsupp : ∀ i, maximallyEntangled N i i ≠ 0 → d i = c) :
    quantumRelativeEntropy (maximallyEntangled N) (Matrix.diagonal fun i => (d i : ℂ)) =
      -Real.log c :=
  quantumRelativeEntropy_diagonal_right_eq_neg_log_of_support
    (isDensity_maximallyEntangled hN) (vonNeumannEntropy_maximallyEntangled hN) hsupp

private theorem tensorMatrix_diagonal_const {N : ℕ} (c : ℝ) :
    tensorMatrix (Matrix.diagonal fun _ : Fin N => (c : ℂ))
      (Matrix.diagonal fun _ : Fin N => (c : ℂ)) =
        Matrix.diagonal fun _ : Fin (N * N) => ((c * c : ℝ) : ℂ) := by
  ext i j
  by_cases hi : ((tensorFinEquiv N N) i).1 = ((tensorFinEquiv N N) j).1
  · by_cases hj : ((tensorFinEquiv N N) i).2 = ((tensorFinEquiv N N) j).2
    · have hij : i = j := (tensorFinEquiv N N).injective (Prod.ext hi hj)
      subst j
      simp [Matrix.diagonal]
    · have hij : i ≠ j := by
        intro h
        exact hj (congrArg (fun k => ((tensorFinEquiv N N) k).2) h)
      simp [tensorMatrix, Matrix.diagonal, hi, hj, hij]
  · have hij : i ≠ j := by
      intro h
      exact hi (congrArg (fun k => ((tensorFinEquiv N N) k).1) h)
    simp [tensorMatrix, Matrix.diagonal, hi, hij]

/-- The constant diagonal tensor reference used by the embedded entangled witness. -/
theorem quantumRelativeEntropy_maximallyEntangled_tensor_diagonal_const {N : ℕ}
    (hN : 0 < N) {c : ℝ} (hc : 0 < c) :
    quantumRelativeEntropy (maximallyEntangled N)
      (tensorMatrix (Matrix.diagonal fun _ : Fin N => (c : ℂ))
        (Matrix.diagonal fun _ : Fin N => (c : ℂ))) = -2 * Real.log c := by
  rw [tensorMatrix_diagonal_const]
  rw [quantumRelativeEntropy_maximallyEntangled_diagonal_of_support hN (fun _ _ => rfl)]
  rw [Real.log_mul hc.ne' hc.ne']
  ring

/-- The exact entangled denominator for local diagonal value `ε / N`. -/
theorem quantumRelativeEntropy_maximallyEntangled_tensor_diagonal_div {N : ℕ}
    (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    quantumRelativeEntropy (maximallyEntangled N)
      (tensorMatrix (Matrix.diagonal fun _ : Fin N => ((ε / N : ℝ) : ℂ))
        (Matrix.diagonal fun _ : Fin N => ((ε / N : ℝ) : ℂ))) =
      2 * Real.log N + 2 * Real.log (1 / ε) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [quantumRelativeEntropy_maximallyEntangled_tensor_diagonal_const hN (div_pos hε hNR),
    Real.log_div hε.ne' hNR.ne', one_div, Real.log_inv]
  ring

end

end Tensorization
