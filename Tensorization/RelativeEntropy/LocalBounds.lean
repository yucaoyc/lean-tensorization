module

public import Tensorization.RelativeEntropy.Dephasing
public import Tensorization.RelativeEntropy.HastingsConsequences

import Mathlib.Tactic

@[expose] public section

namespace Tensorization

noncomputable section

open scoped BigOperators ComplexOrder _root_.Matrix

private theorem density_sum_eigenvalues_sq_pos {N : ℕ} {ρ : CMatrix N} (hρ : IsDensity ρ) :
    0 < ∑ i, hρ.1.isHermitian.eigenvalues i ^ 2 := by
  have hexists : ∃ i, 0 < hρ.1.isHermitian.eigenvalues i := by
    by_contra h
    push Not at h
    have hzero : ∀ i, hρ.1.isHermitian.eigenvalues i = 0 := by
      intro i
      exact le_antisymm (h i) (hρ.1.eigenvalues_nonneg i)
    have hsum := hρ.sum_eigenvalues
    simp [hzero] at hsum
  obtain ⟨i, hi⟩ := hexists
  exact lt_of_lt_of_le (sq_pos_of_pos hi)
    (Finset.single_le_sum (fun j _ => sq_nonneg (hρ.1.isHermitian.eigenvalues j))
      (Finset.mem_univ i))

private theorem sum_eigenvalue_mul_log_le_log_sum_sq {N : ℕ} {ρ : CMatrix N}
    (hρ : IsDensity ρ) :
    (∑ i, hρ.1.isHermitian.eigenvalues i * Real.log (hρ.1.isHermitian.eigenvalues i)) ≤
      Real.log (∑ i, hρ.1.isHermitian.eigenvalues i ^ 2) := by
  let r := hρ.1.isHermitian.eigenvalues
  let S := ∑ i, r i ^ 2
  have hS : 0 < S := density_sum_eigenvalues_sq_pos hρ
  have hpoint (i : Fin N) : r i * Real.log (r i) ≤
      r i * Real.log S + (r i ^ 2 / S - r i) := by
    by_cases hi : r i = 0
    · simp [hi]
    have hri : 0 < r i := lt_of_le_of_ne (hρ.1.eigenvalues_nonneg i) (Ne.symm hi)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hri hS)
    rw [Real.log_div hi hS.ne'] at hlog
    calc
      r i * Real.log (r i) = r i * Real.log S + r i * (Real.log (r i) - Real.log S) := by ring
      _ ≤ r i * Real.log S + r i * (r i / S - 1) := by
        gcongr
      _ = r i * Real.log S + (r i ^ 2 / S - r i) := by
        field_simp [hS.ne']
  calc
    (∑ i, r i * Real.log (r i)) ≤ ∑ i, (r i * Real.log S + (r i ^ 2 / S - r i)) :=
      Finset.sum_le_sum fun i _ => hpoint i
    _ = Real.log S := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.sum_div]
      have hrsum : ∑ i, r i = 1 := hρ.sum_eigenvalues
      rw [hrsum]
      change 1 * Real.log S + (S / S - 1) = Real.log S
      rw [div_self hS.ne']
      ring

/-- The commuting order-two Rényi comparison against `π_N`, proved directly from the
density eigenvalues and the scalar logarithm inequality. -/
theorem quantumRelativeEntropy_maximallyMixed_le_log_trace_mul_self {N : ℕ} (hN : 0 < N)
    {τ : CMatrix N} (hτ : IsDensity τ) :
    quantumRelativeEntropy τ (maximallyMixed N) ≤
      Real.log ((N : ℝ) * (Matrix.trace (τ * τ)).re) := by
  let S := ∑ i, hτ.1.isHermitian.eigenvalues i ^ 2
  have hS : 0 < S := density_sum_eigenvalues_sq_pos hτ
  have hJ := sum_eigenvalue_mul_log_le_log_sum_sq hτ
  have htrace : (Matrix.trace (τ * τ)).re = S := trace_mul_self_re hτ.1.isHermitian
  rw [quantumRelativeEntropy_maximallyMixed hN hτ,
    vonNeumannEntropy_eq_sum_negMulLog_eigenvalues τ hτ.1.isHermitian, htrace]
  simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  rw [sub_neg_eq_add]
  change Real.log N + (∑ i, hτ.1.isHermitian.eigenvalues i *
    Real.log (hτ.1.isHermitian.eigenvalues i)) ≤ Real.log ((N : ℝ) * S)
  change (∑ i, hτ.1.isHermitian.eigenvalues i *
    Real.log (hτ.1.isHermitian.eigenvalues i)) ≤ Real.log S at hJ
  rw [Real.log_mul (Nat.cast_ne_zero.mpr hN.ne') hS.ne']
  gcongr

private theorem quantumRelativeEntropy_maximallyMixed_eq_klFin {N : ℕ} (hN : 0 < N)
    {ρ : CMatrix N} (hρ : IsDensity ρ) :
    quantumRelativeEntropy ρ (maximallyMixed N) =
      klFin hρ.1.isHermitian.eigenvalues (fun _ => (N : ℝ)⁻¹) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hq : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr hNR
  rw [quantumRelativeEntropy_maximallyMixed hN hρ,
    vonNeumannEntropy_eq_sum_negMulLog_eigenvalues ρ hρ.1.isHermitian]
  simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  simp_rw [klFin, mul_klFun_div hq]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul]
  have hsum : ∑ i, hρ.1.isHermitian.eigenvalues i = 1 := hρ.sum_eigenvalues
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.log_inv]
  field_simp [hNR.ne']
  ring

private theorem trace_sub_maximallyMixed_sq {N : ℕ} (hN : 0 < N) {ρ : CMatrix N}
    (hρ : IsDensity ρ) :
    (Matrix.trace ((ρ - maximallyMixed N) * (ρ - maximallyMixed N))).re =
      ∑ i, (hρ.1.isHermitian.eigenvalues i - (N : ℝ)⁻¹) ^ 2 := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hπ : (maximallyMixed N).IsHermitian := (isDensity_maximallyMixed hN).1.isHermitian
  have hdiff : (ρ - maximallyMixed N).IsHermitian := hρ.1.isHermitian.sub hπ
  have htrace := hdiff.trace_eq_sum_eigenvalues
  have hformula : (Matrix.trace ((ρ - maximallyMixed N) * (ρ - maximallyMixed N))).re =
      (Matrix.trace (ρ * ρ)).re - 2 * (N : ℝ)⁻¹ + (N : ℝ) * (N : ℝ)⁻¹ ^ 2 := by
    have hmul : (ρ - maximallyMixed N) * (ρ - maximallyMixed N) =
        ρ * ρ - (N : ℝ)⁻¹ • ρ - (N : ℝ)⁻¹ • ρ +
          ((N : ℝ)⁻¹ ^ 2) • (1 : CMatrix N) := by
      simp only [maximallyMixed, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_smul]
      module
    rw [hmul]
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, hρ.2,
      Matrix.trace_one, Complex.add_re, Complex.sub_re, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.one_re, Complex.natCast_re, Fintype.card_fin]
    ring
  rw [hformula, trace_mul_self_re hρ.1.isHermitian]
  have hsum : ∑ i, hρ.1.isHermitian.eigenvalues i = 1 := hρ.sum_eigenvalues
  have hcancel : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hNR.ne'
  calc
    (∑ i, hρ.1.isHermitian.eigenvalues i ^ 2) - 2 * (N : ℝ)⁻¹ +
        (N : ℝ) * (N : ℝ)⁻¹ ^ 2 =
      (∑ i, hρ.1.isHermitian.eigenvalues i ^ 2) - (N : ℝ)⁻¹ := by
        field_simp [hNR.ne']
        ring
    _ = ∑ i, (hρ.1.isHermitian.eigenvalues i - (N : ℝ)⁻¹) ^ 2 := by
      have htwo : ∑ i, 2 * hρ.1.isHermitian.eigenvalues i = 2 := by
        rw [← Finset.mul_sum, hsum]
        norm_num
      simp_rw [sub_sq]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, htwo]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNR.ne']
      ring

/-- The repaired intermediate in the proof of `lem::eta_kl` in arXiv:2608.13204:
`tr Δ² ≤ D(ρ||π_N)`, with no extra factor `N` on the left. -/
theorem trace_mul_sub_maximallyMixed_re_le_quantumRelativeEntropy {N : ℕ} (hN : 0 < N)
    {ρ : CMatrix N} (hρ : IsDensity ρ) :
    (Matrix.trace ((ρ - maximallyMixed N) * (ρ - maximallyMixed N))).re ≤
      quantumRelativeEntropy ρ (maximallyMixed N) := by
  rw [trace_sub_maximallyMixed_sq hN hρ,
    quantumRelativeEntropy_maximallyMixed_eq_klFin hN hρ]
  exact sum_sq_sub_le_klFin _ _ (fun i => hρ.1.eigenvalues_nonneg i)
    (fun _ => inv_pos.mpr (Nat.cast_pos.mpr hN)) hρ.sum_eigenvalues (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'))

private theorem isDensity_uniform_mixture {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {σ : CMatrix N} (hσ : IsDensity σ) :
    IsDensity ((1 - x) • maximallyMixed N + x • σ) := by
  have hπ := isDensity_maximallyMixed hN
  refine ⟨(hπ.1.smul (sub_nonneg.mpr hx1)).add (hσ.1.smul hx0), ?_⟩
  simp only [Matrix.trace_add, Matrix.trace_smul, hπ.2, hσ.2, Complex.real_smul, mul_one]
  exact_mod_cast (show (1 - x) + x = (1 : ℝ) by ring)

private theorem normalized_trace_sub_sq {N : ℕ} (hN : 0 < N) {ρ : CMatrix N}
    (hρ : IsDensity ρ) :
    (N : ℝ) * (Matrix.trace ((ρ - maximallyMixed N) * (ρ - maximallyMixed N))).re =
      (N : ℝ) * (Matrix.trace (ρ * ρ)).re - 1 := by
  rw [trace_sub_maximallyMixed_sq hN hρ, trace_mul_self_re hρ.1.isHermitian]
  have hsum : ∑ i, hρ.1.isHermitian.eigenvalues i = 1 := hρ.sum_eigenvalues
  have htwo : ∑ i, 2 * hρ.1.isHermitian.eigenvalues i = 2 := by
    rw [← Finset.mul_sum, hsum]
    norm_num
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, htwo]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNR]
  ring

private theorem normalized_trace_uniform_mixture {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {σ : CMatrix N} (hσ : IsDensity σ) :
    (N : ℝ) * (Matrix.trace (((1 - x) • maximallyMixed N + x • σ) *
      ((1 - x) • maximallyMixed N + x • σ))).re =
    1 + x ^ 2 * (N : ℝ) *
      (Matrix.trace ((σ - maximallyMixed N) * (σ - maximallyMixed N))).re := by
  let τ := (1 - x) • maximallyMixed N + x • σ
  let Δ := σ - maximallyMixed N
  have hτ : IsDensity τ := isDensity_uniform_mixture hN hx0 hx1 hσ
  have hτtrace := normalized_trace_sub_sq hN hτ
  have hdiff : τ - maximallyMixed N = x • Δ := by
    dsimp [τ, Δ]
    module
  rw [hdiff] at hτtrace
  have hscale : (Matrix.trace ((x • Δ) * (x • Δ))).re = x ^ 2 * (Matrix.trace (Δ * Δ)).re := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  rw [hscale] at hτtrace
  change (N : ℝ) * (Matrix.trace (τ * τ)).re = _
  dsimp [Δ] at hτtrace
  nlinarith [hτtrace]

/-- Quadratic small-perturbation estimate. The repaired trace-zero/finite-Pinsker chain
precedes the final weakening by `2*log 2`. -/
theorem quantumRelativeEntropy_uniform_perturbation_le {N : ℕ} (hN : 0 < N)
    (E : QuantumChannel N N) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {ρ : CMatrix N} (hρ : IsDensity ρ) :
    quantumRelativeEntropy
        ((1 - x) • maximallyMixed N + x • E.apply ρ) (maximallyMixed N) ≤
      (2 * Real.log 2) * x ^ 2 * (N : ℝ) *
        quantumRelativeEntropy (E.apply ρ) (maximallyMixed N) := by
  let σ := E.apply ρ
  let Δ := σ - maximallyMixed N
  have hσ : IsDensity σ := E.apply_isDensity hρ
  have hΔtrace : 0 ≤ (Matrix.trace (Δ * Δ)).re := by
    rw [trace_sub_maximallyMixed_sq hN hσ]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hpinsker := trace_mul_sub_maximallyMixed_re_le_quantumRelativeEntropy hN hσ
  have hD : 0 ≤ quantumRelativeEntropy σ (maximallyMixed N) :=
    quantumRelativeEntropy_nonneg hσ (isFullRankDensity_maximallyMixed hN)
  have hweak : (Matrix.trace (Δ * Δ)).re ≤
      (2 * Real.log 2) * quantumRelativeEntropy σ (maximallyMixed N) := by
    calc
      _ ≤ quantumRelativeEntropy σ (maximallyMixed N) := hpinsker
      _ = 1 * quantumRelativeEntropy σ (maximallyMixed N) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right one_lt_two_mul_log_two.le hD
  calc
    quantumRelativeEntropy ((1 - x) • maximallyMixed N + x • σ) (maximallyMixed N) ≤
        Real.log ((N : ℝ) * (Matrix.trace (((1 - x) • maximallyMixed N + x • σ) *
          ((1 - x) • maximallyMixed N + x • σ))).re) :=
      quantumRelativeEntropy_maximallyMixed_le_log_trace_mul_self hN
        (isDensity_uniform_mixture hN hx0 hx1 hσ)
    _ = Real.log (1 + x ^ 2 * (N : ℝ) * (Matrix.trace (Δ * Δ)).re) := by
      rw [normalized_trace_uniform_mixture hN hx0 hx1 hσ]
    _ ≤ x ^ 2 * (N : ℝ) * (Matrix.trace (Δ * Δ)).re := by
      have hy : 0 ≤ x ^ 2 * (N : ℝ) * (Matrix.trace (Δ * Δ)).re := by positivity
      have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + x ^ 2 * (N : ℝ) *
        (Matrix.trace (Δ * Δ)).re by positivity)
      ring_nf at hlog ⊢
      exact hlog
    _ ≤ x ^ 2 * (N : ℝ) * ((2 * Real.log 2) *
        quantumRelativeEntropy σ (maximallyMixed N)) := by
      exact mul_le_mul_of_nonneg_left hweak (by positivity)
    _ = (2 * Real.log 2) * x ^ 2 * (N : ℝ) *
        quantumRelativeEntropy σ (maximallyMixed N) := by ring

private theorem binaryKL_nonneg {x ε : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) : 0 ≤ binaryKL x ε := by
  have h := two_mul_sq_sub_le_binaryKL hx0 hx1 hε0 hε1
  nlinarith [sq_nonneg (x - ε)]

/-- The full small-x ratio bound, including zero numerator and zero denominator cases. -/
theorem small_x_ratio_le {N : ℕ} (hN : 0 < N) (d : RandomUnitaryData N)
    {ε x : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxstar : x ≤ (Real.log (1 / ε) ^ 2)⁻¹) {ρ : CMatrix N} (hρ : IsDensity ρ) :
    quantumRelativeEntropy
        ((1 - x) • maximallyMixed N + x • d.channel.apply ρ) (maximallyMixed N) /
        (binaryKL x ε + x * quantumRelativeEntropy ρ (maximallyMixed N)) ≤
      (2 * Real.log 2) * (N : ℝ) / (Real.log (1 / ε) ^ 2) := by
  have ha : (0 : ℝ) ≤ 2 * Real.log 2 := by positivity
  have hNR : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hB : (0 : ℝ) ≤ (2 * Real.log 2) * (N : ℝ) / (Real.log (1 / ε) ^ 2) :=
    div_nonneg (mul_nonneg ha hNR) (sq_nonneg _)
  by_cases hx : x = 0
  · subst x
    simp only [sub_zero, zero_smul, add_zero, one_smul]
    rw [quantumRelativeEntropy_self (isDensity_maximallyMixed hN).1.isHermitian, zero_div]
    exact hB
  by_cases hρπ : ρ = maximallyMixed N
  · subst ρ
    rw [d.channel_apply_maximallyMixed]
    have hzero : (1 - x) • maximallyMixed N + x • maximallyMixed N = maximallyMixed N := by
      module
    rw [hzero, quantumRelativeEntropy_self (isDensity_maximallyMixed hN).1.isHermitian, zero_div]
    exact hB
  have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
  have hDpos : 0 < quantumRelativeEntropy ρ (maximallyMixed N) := by
    have hnonneg := quantumRelativeEntropy_nonneg hρ (isFullRankDensity_maximallyMixed hN)
    exact lt_of_le_of_ne hnonneg (Ne.symm (fun hzero => hρπ
      ((quantumRelativeEntropy_eq_zero_iff hρ (isFullRankDensity_maximallyMixed hN)).mp hzero)))
  have hbin : 0 ≤ binaryKL x ε := binaryKL_nonneg hx0 hx1 hε0 hε1
  have hden : 0 < binaryKL x ε + x * quantumRelativeEntropy ρ (maximallyMixed N) := by
    nlinarith [mul_pos hxpos hDpos]
  have hsmall := quantumRelativeEntropy_uniform_perturbation_le hN d.channel hx0 hx1 hρ
  have hcontract := d.quantumRelativeEntropy_maximallyMixed_le hρ
  have hnum : quantumRelativeEntropy
      ((1 - x) • maximallyMixed N + x • d.channel.apply ρ) (maximallyMixed N) ≤
      (2 * Real.log 2) * x ^ 2 * (N : ℝ) *
        quantumRelativeEntropy ρ (maximallyMixed N) := by
    exact hsmall.trans (mul_le_mul_of_nonneg_left hcontract (by positivity))
  have hax : (2 * Real.log 2) * x * (N : ℝ) ≤
      (2 * Real.log 2) * (N : ℝ) / (Real.log (1 / ε) ^ 2) := by
    calc
      (2 * Real.log 2) * x * (N : ℝ) = x * ((2 * Real.log 2) * (N : ℝ)) := by ring
      _ ≤ (Real.log (1 / ε) ^ 2)⁻¹ * ((2 * Real.log 2) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hxstar (mul_nonneg ha hNR)
      _ = (2 * Real.log 2) * (N : ℝ) / (Real.log (1 / ε) ^ 2) := by
        field_simp
  rw [div_le_iff₀ hden]
  calc
    _ ≤ (2 * Real.log 2) * x ^ 2 * (N : ℝ) *
        quantumRelativeEntropy ρ (maximallyMixed N) := hnum
    _ = ((2 * Real.log 2) * x * (N : ℝ)) *
        (x * quantumRelativeEntropy ρ (maximallyMixed N)) := by ring
    _ ≤ ((2 * Real.log 2) * x * (N : ℝ)) *
        (binaryKL x ε + x * quantumRelativeEntropy ρ (maximallyMixed N)) := by
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hbin) (by positivity)
    _ ≤ ((2 * Real.log 2) * (N : ℝ) / (Real.log (1 / ε) ^ 2)) *
        (binaryKL x ε + x * quantumRelativeEntropy ρ (maximallyMixed N)) :=
      mul_le_mul_of_nonneg_right hax hden.le

/-- Entropy concavity gives the numerator bound used for large `x`. -/
theorem quantumRelativeEntropy_uniform_mixture_le {N : ℕ} (hN : 0 < N)
    (E : QuantumChannel N N) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {ρ : CMatrix N} (hρ : IsDensity ρ) :
    quantumRelativeEntropy
        ((1 - x) • maximallyMixed N + x • E.apply ρ) (maximallyMixed N) ≤
      x * quantumRelativeEntropy (E.apply ρ) (maximallyMixed N) := by
  let states : Fin 2 → CMatrix N := ![maximallyMixed N, E.apply ρ]
  let p : Fin 2 → ℝ := ![1 - x, x]
  have hstates : ∀ i, IsDensity (states i) := by
    intro i
    fin_cases i
    · exact isDensity_maximallyMixed hN
    · exact E.apply_isDensity hρ
  have hp0 : ∀ i, 0 ≤ p i := by
    intro i
    fin_cases i
    · exact sub_nonneg.mpr hx1
    · exact hx0
  have hpsum : ∑ i, p i = 1 := by
    simp only [p, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hc := entropy_concave p states hp0 hpsum hstates
  have hmean : (∑ i, p i • states i) = (1 - x) • maximallyMixed N + x • E.apply ρ := by
    simp [p, states, Fin.sum_univ_two]
  rw [hmean] at hc
  simp only [p, states, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  rw [quantumRelativeEntropy_maximallyMixed hN (isDensity_uniform_mixture hN hx0 hx1
    (E.apply_isDensity hρ)), quantumRelativeEntropy_maximallyMixed hN (E.apply_isDensity hρ),
    vonNeumannEntropy_maximallyMixed hN] at *
  nlinarith [hc]

private theorem binaryKL_expansion_local {x ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    binaryKL x ε = x * Real.log x - x * Real.log ε +
      (1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - ε) := by
  rw [binaryKL, mul_klFun_div hε0, mul_klFun_div (sub_pos.mpr hε1)]
  ring

private theorem neg_le_one_sub_mul_log_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    -x ≤ (1 - x) * Real.log (1 - x) := by
  by_cases hx : x = 1
  · subst x
    norm_num
  have hy : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne hx1 hx)
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hy.le
  have hyinv : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ hy.ne'
  nlinarith

/-- Binary KL lower bound at both endpoints, using `0*log 0 = 0`. -/
theorem binaryKL_ge_mul_log_sub_one_add {x ε : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    x * (Real.log x - 1 + Real.log (1 / ε)) ≤ binaryKL x ε := by
  have hlogε : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
  have hlast : 0 ≤ -(1 - x) * Real.log (1 - ε) := by
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sub_nonneg.mpr hx1))
      (Real.log_nonpos (sub_nonneg.mpr hε1.le) (by linarith))
  have hmid := neg_le_one_sub_mul_log_one_sub hx0 hx1
  rw [binaryKL_expansion_local hε0 hε1, hlogε]
  nlinarith

/-- The large-x scalar bound with `M = L-1-2*log L`. -/
theorem binaryKL_ge_mul_large_x_cutoff {x ε : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hxstar : (Real.log (1 / ε) ^ 2)⁻¹ < x) :
    x * (Real.log (1 / ε) - 1 - 2 * Real.log (Real.log (1 / ε))) ≤ binaryKL x ε := by
  let L := Real.log (1 / ε)
  have hL : 0 < L := by
    dsimp [L]
    rw [one_div, Real.log_inv]
    exact neg_pos.mpr (Real.log_neg hε0 hε1)
  have hcut : 0 < (L ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hL)
  have hlogcut : Real.log ((L ^ 2)⁻¹) = -2 * Real.log L := by
    rw [Real.log_inv, Real.log_pow]
    norm_num
  have hlogx : -2 * Real.log L < Real.log x := by
    calc
      -2 * Real.log L = Real.log ((L ^ 2)⁻¹) := hlogcut.symm
      _ < Real.log x := Real.log_lt_log hcut hxstar
  have hM : L - 1 - 2 * Real.log L ≤ Real.log x - 1 + L := by linarith
  exact (mul_le_mul_of_nonneg_left hM hx0).trans
    (binaryKL_ge_mul_log_sub_one_add hx0 hx1 hε0 hε1)

namespace RelativeEntropy

/-- The full large-x ratio bound. Denominator positivity and both quotient directions are
proved explicitly; the argument never divides by a local coefficient. -/
theorem large_x_ratio_le (h : HastingsWitness) {ε x : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hxstar : (Real.log (1 / ε) ^ 2)⁻¹ < x)
    (hM : 0 < Real.log (1 / ε) - 1 - 2 * Real.log (Real.log (1 / ε)))
    {ρ : CMatrix h.N} (hρ : IsDensity ρ) :
    quantumRelativeEntropy
        ((1 - x) • maximallyMixed h.N + x • h.data.channel.apply ρ) (maximallyMixed h.N) /
        (binaryKL x ε + x * quantumRelativeEntropy ρ (maximallyMixed h.N)) ≤
      C h / (Real.log (1 / ε) - 1 - 2 * Real.log (Real.log (1 / ε))) := by
  let M := Real.log (1 / ε) - 1 - 2 * Real.log (Real.log (1 / ε))
  have hxpos : 0 < x := lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hxstar
  have hDρ : 0 ≤ quantumRelativeEntropy ρ (maximallyMixed h.N) :=
    quantumRelativeEntropy_nonneg hρ (isFullRankDensity_maximallyMixed h.N_pos)
  have hbin := binaryKL_ge_mul_large_x_cutoff hx0 hx1 hε0 hε1 hxstar
  have hxM : 0 < x * M := mul_pos hxpos hM
  have hdenlower : x * M ≤ binaryKL x ε + x * quantumRelativeEntropy ρ (maximallyMixed h.N) :=
    hbin.trans (le_add_of_nonneg_right (mul_nonneg hx0 hDρ))
  have hden : 0 < binaryKL x ε + x * quantumRelativeEntropy ρ (maximallyMixed h.N) :=
    hxM.trans_le hdenlower
  have hC : quantumRelativeEntropy (h.data.channel.apply ρ) (maximallyMixed h.N) ≤ C h := by
    have hle := le_csSup (uniformDivergenceSet_bddAbove h.N_pos h.data.channel)
      (show quantumRelativeEntropy (h.data.channel.apply ρ) (maximallyMixed h.N) ∈
        uniformDivergenceSet h.data.channel from ⟨ρ, hρ, rfl⟩)
    exact hle
  have hnum := quantumRelativeEntropy_uniform_mixture_le h.N_pos h.data.channel hx0 hx1 hρ
  have hnumC : quantumRelativeEntropy
      ((1 - x) • maximallyMixed h.N + x • h.data.channel.apply ρ) (maximallyMixed h.N) ≤
      x * C h := hnum.trans (mul_le_mul_of_nonneg_left hC hx0)
  have hCM : 0 ≤ C h / M := div_nonneg (C_pos h).le hM.le
  rw [div_le_iff₀ hden]
  calc
    _ ≤ x * C h := hnumC
    _ = (C h / M) * (x * M) := by
      rw [div_eq_mul_inv]
      calc
        x * C h = C h * x * (M * M⁻¹) := by rw [mul_inv_cancel₀ hM.ne']; ring
        _ = C h * M⁻¹ * (x * M) := by ring
    _ ≤ (C h / M) * (binaryKL x ε + x * quantumRelativeEntropy ρ (maximallyMixed h.N)) :=
      mul_le_mul_of_nonneg_left hdenlower hCM

private theorem blockDephase_eq_sigmaHat_iff {N : ℕ} {x ε : ℝ} (hε0 : 0 < ε)
    {ρ : CMatrix N} (v : Fin N → ℂ) :
    blockDephase N (blockMatrix N (1 - x) v (x • ρ)) = sigmaHat N ε ↔
      x = ε ∧ ρ = maximallyMixed N := by
  constructor
  · intro heq
    rw [blockDephase_blockMatrix, sigmaHat_eq_blockMatrix] at heq
    have htop := congr_fun (congr_fun heq (blockTop N)) (blockTop N)
    simp only [blockMatrix_top_top] at htop
    have hx : x = ε := by
      have hre := congrArg Complex.re htop
      simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hre
      linarith
    subst x
    have hlower : (ε : ℝ) • ρ = ε • maximallyMixed N := by
      ext i j
      have hij := congr_fun (congr_fun heq (blockLower i)) (blockLower j)
      simpa only [blockMatrix_lower_lower] using hij
    have hρ : ρ = maximallyMixed N :=
      (smul_right_injective (CMatrix N) hε0.ne') hlower
    exact ⟨rfl, hρ⟩
  · rintro ⟨rfl, rfl⟩
    rw [blockDephase_blockMatrix, sigmaHat_eq_blockMatrix]

private theorem binaryKL_pos_of_ne {x ε : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hxε : x ≠ ε) : 0 < binaryKL x ε := by
  have htwo := two_mul_sq_sub_le_binaryKL hx0 hx1 hε0 hε1
  have hsq : 0 < 2 * (x - ε) ^ 2 :=
    mul_pos zero_lt_two (sq_pos_of_ne_zero (sub_ne_zero.mpr hxε))
  exact hsq.trans_le htwo

private theorem block_denominator_pos_of_dephase_ne {N : ℕ} {x ε : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    {ρ : CMatrix N} (hρ : IsDensity ρ) (v : Fin N → ℂ)
    (hP : blockDephase N (blockMatrix N (1 - x) v (x • ρ)) ≠ sigmaHat N ε) :
    0 < binaryKL x ε + x * quantumRelativeEntropy ρ (maximallyMixed N) := by
  have hDρ : 0 ≤ quantumRelativeEntropy ρ (maximallyMixed N) :=
    quantumRelativeEntropy_nonneg hρ (isFullRankDensity_maximallyMixed hρ.pos_dimension)
  have hpairs : ¬(x = ε ∧ ρ = maximallyMixed N) := by
    intro h
    exact hP ((blockDephase_eq_sigmaHat_iff hε0 v).mpr h)
  rcases not_and_or.mp hpairs with hxε | hρπ
  · exact (binaryKL_pos_of_ne hx0 hx1 hε0 hε1 hxε).trans_le
      (le_add_of_nonneg_right (mul_nonneg hx0 hDρ))
  · by_cases hx : x = 0
    · subst x
      have hbin := binaryKL_pos_of_ne (x := 0) le_rfl zero_le_one hε0 hε1
        (Ne.symm hε0.ne')
      simpa using hbin
    · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
      have hDpos : 0 < quantumRelativeEntropy ρ (maximallyMixed N) := by
        exact lt_of_le_of_ne hDρ (Ne.symm (fun hzero => hρπ
          ((quantumRelativeEntropy_eq_zero_iff hρ
            (isFullRankDensity_maximallyMixed hρ.pos_dimension)).mp hzero)))
      exact add_pos_of_nonneg_of_pos (binaryKL_nonneg hx0 hx1 hε0 hε1) (mul_pos hxpos hDpos)

/-- Original augmented state-SDPI upper bound from the proof of `lem::eta_kl`
in arXiv:2608.13204, with a repaired Pinsker step. The supremum is over the full
original ratio set, with nonemptiness and boundedness established before applying
`csSup_le_iff`. -/
theorem klStateSDPI_le_max_local_bound (h : HastingsWitness) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hM : 0 < Real.log (1 / ε) - 1 - 2 * Real.log (Real.log (1 / ε))) :
    klStateSDPI (augmentedChannel h.data.channel h.N_pos) (sigmaHat h.N ε) ≤
      max ((2 * Real.log 2) * (h.N : ℝ) / (Real.log (1 / ε) ^ 2))
        (C h / (Real.log (1 / ε) - 1 - 2 * Real.log (Real.log (1 / ε)))) := by
  let A := augmentedChannel h.data.channel h.N_pos
  let σ := sigmaHat h.N ε
  have hσ : IsFullRankDensity σ := isFullRankDensity_sigmaHat h.N_pos hε0 hε1
  have hAσ : A.apply σ = maximallyMixed h.N :=
    augmentedChannel_apply_sigmaHat h.data.channel h.N_pos ε h.channel_maximallyMixed
  have hAσfull : IsFullRankDensity (A.apply σ) := by
    rw [hAσ]
    exact isFullRankDensity_maximallyMixed h.N_pos
  have hnonempty : (klRatioSet A σ).Nonempty := by
    have hNpos := h.N_pos
    apply kl_ratioSet_nonempty (by omega) A hσ
  have hbdd : BddAbove (klRatioSet A σ) := kl_ratioSet_bddAbove A hσ hAσfull
  have hsmall0 : 0 ≤ (2 * Real.log 2) * (h.N : ℝ) / (Real.log (1 / ε) ^ 2) :=
    div_nonneg (by positivity) (sq_nonneg _)
  have hB0 : 0 ≤ max ((2 * Real.log 2) * (h.N : ℝ) / (Real.log (1 / ε) ^ 2))
      (C h / (Real.log (1 / ε) - 1 - 2 * Real.log (Real.log (1 / ε)))) :=
    le_max_of_le_left hsmall0
  change klStateSDPI A σ ≤ _
  rw [klStateSDPI_eq_sSup]
  apply (csSup_le_iff hbdd hnonempty).2
  intro r hr
  rcases hr with ⟨X, hX, hXne, rfl⟩
  obtain ⟨x, ρ, v, hx0, hx1, hρ, rfl⟩ := exists_block_decomposition h.N_pos hX
  have houtput : A.apply (blockMatrix h.N (1 - x) v (x • ρ)) =
      (1 - x) • maximallyMixed h.N + x • h.data.channel.apply ρ := by
    dsimp [A]
    rw [augmentedChannel_apply_blockMatrix, h.data.channel.map_smul]
    congr 1
    ext i j
    simp [Complex.real_smul]
  have hDorig : 0 < quantumRelativeEntropy
      (blockMatrix h.N (1 - x) v (x • ρ)) σ := by
    have hnonneg := quantumRelativeEntropy_nonneg hX hσ
    exact lt_of_le_of_ne hnonneg (Ne.symm (fun hzero =>
      hXne ((quantumRelativeEntropy_eq_zero_iff hX hσ).mp hzero)))
  rw [hAσ, houtput]
  by_cases hP : blockDephase h.N (blockMatrix h.N (1 - x) v (x • ρ)) = σ
  · obtain ⟨hxε, hρπ⟩ := (blockDephase_eq_sigmaHat_iff hε0 v).mp hP
    subst x
    subst ρ
    rw [h.data.channel_apply_maximallyMixed]
    have hout : (1 - ε) • maximallyMixed h.N + ε • maximallyMixed h.N =
        maximallyMixed h.N := by module
    rw [hout, quantumRelativeEntropy_self (isDensity_maximallyMixed h.N_pos).1.isHermitian,
      div_le_iff₀ hDorig]
    exact mul_nonneg hB0 hDorig.le
  · have hden := block_denominator_pos_of_dephase_ne hx0 hx1 hε0 hε1 hρ v hP
    have hformula := quantumRelativeEntropy_blockDephase_sigmaHat_block h.N_pos
      hx0 hx1 hε0 hε1 hρ v
    have hdeph := quantumRelativeEntropy_blockDephase_sigmaHat_le ε hX
    have hdephpos : 0 < quantumRelativeEntropy
        (blockDephase h.N (blockMatrix h.N (1 - x) v (x • ρ))) σ := by
      rw [hformula]
      exact hden
    have houtdensity : IsDensity ((1 - x) • maximallyMixed h.N +
        x • h.data.channel.apply ρ) :=
      isDensity_uniform_mixture h.N_pos hx0 hx1 (h.data.channel.apply_isDensity hρ)
    have hnum : 0 ≤ quantumRelativeEntropy
        ((1 - x) • maximallyMixed h.N + x • h.data.channel.apply ρ) (maximallyMixed h.N) :=
      quantumRelativeEntropy_nonneg houtdensity (isFullRankDensity_maximallyMixed h.N_pos)
    calc
      _ ≤ _ / quantumRelativeEntropy
          (blockDephase h.N (blockMatrix h.N (1 - x) v (x • ρ))) σ :=
        div_le_div_of_nonneg_left hnum hdephpos hdeph
      _ = _ / (binaryKL x ε + x * quantumRelativeEntropy ρ (maximallyMixed h.N)) := by
        rw [hformula]
      _ ≤ max ((2 * Real.log 2) * (h.N : ℝ) / (Real.log (1 / ε) ^ 2))
          (C h / (Real.log (1 / ε) - 1 - 2 * Real.log (Real.log (1 / ε)))) := by
        by_cases hxsmall : x ≤ (Real.log (1 / ε) ^ 2)⁻¹
        · exact (small_x_ratio_le h.N_pos h.data hε0 hε1 hx0 hx1 hxsmall hρ).trans
            (le_max_left _ _)
        · exact (large_x_ratio_le h hε0 hε1 hx0 hx1 (lt_of_not_ge hxsmall) hM hρ).trans
            (le_max_right _ _)

end RelativeEntropy

end

end Tensorization
