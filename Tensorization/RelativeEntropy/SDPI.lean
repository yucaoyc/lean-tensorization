module

public import Tensorization.RelativeEntropy.MinOutput
public import Tensorization.Core.SDPI

import Mathlib.Tactic

@[expose] public section

namespace Tensorization

noncomputable section

open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius

/-- The real state-ratio set whose supremum defines `klStateSDPI`. -/
noncomputable def klRatioSet {n m : ℕ} (E : QuantumChannel n m) (σ : CMatrix n) : Set ℝ :=
  {r : ℝ | ∃ ρ : CMatrix n,
    IsDensity ρ ∧ ρ ≠ σ ∧
    r = quantumRelativeEntropy (E.apply ρ) (E.apply σ) / quantumRelativeEntropy ρ σ}

/-- The original definition is the supremum of `klRatioSet`, with no bound baked in. -/
theorem klStateSDPI_eq_sSup {n m : ℕ} (E : QuantumChannel n m) (σ : CMatrix n) :
    klStateSDPI E σ = sSup (klRatioSet E σ) := rfl

namespace QuantumChannel

/-- An explicit finite Frobenius-norm bound for a Kraus channel. -/
noncomputable def frobeniusBound {n m : ℕ} (E : QuantumChannel n m) : ℝ :=
  (E.kraus.map fun K => ‖K‖ * ‖K‖).sum

/-- The explicit channel bound is nonnegative. -/
theorem frobeniusBound_nonneg {n m : ℕ} (E : QuantumChannel n m) :
    0 ≤ E.frobeniusBound := by
  unfold frobeniusBound
  apply List.sum_nonneg
  intro x hx
  obtain ⟨K, _, rfl⟩ := List.mem_map.mp hx
  positivity

/-- Kraus application has the explicit finite Frobenius-norm bound `frobeniusBound`. -/
theorem norm_apply_le_frobeniusBound {n m : ℕ} (E : QuantumChannel n m) (X : CMatrix n) :
    ‖E.apply X‖ ≤ E.frobeniusBound * ‖X‖ := by
  unfold QuantumChannel.apply frobeniusBound
  generalize E.kraus = l
  induction l with
  | nil => simp
  | cons K l ih =>
      simp only [List.map_cons, List.sum_cons]
      calc
        ‖K * X * K.conjTranspose +
            (l.map fun (K : Matrix (Fin m) (Fin n) ℂ) => K * X * K.conjTranspose).sum‖ ≤
            ‖K * X * K.conjTranspose‖ +
              ‖(l.map fun (K : Matrix (Fin m) (Fin n) ℂ) => K * X * K.conjTranspose).sum‖ := norm_add_le _ _
        _ ≤ ‖K‖ * ‖X‖ * ‖K.conjTranspose‖ +
              (l.map fun K => ‖K‖ * ‖K‖).sum * ‖X‖ := by
          apply add_le_add _ ih
          exact (Matrix.frobenius_norm_mul (K * X) K.conjTranspose).trans
            (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul K X) (norm_nonneg _))
        _ = (‖K‖ * ‖K‖ + (l.map fun K => ‖K‖ * ‖K‖).sum) * ‖X‖ := by
          rw [Matrix.frobenius_norm_conjTranspose]
          ring

end QuantumChannel

/-- Output relative entropy has the explicit quadratic bound obtained from the spectral
upper estimate and the constructed channel norm bound. -/
theorem quantumRelativeEntropy_apply_frobenius_upper {n m : ℕ}
    (E : QuantumChannel n m) {ρ σ : CMatrix n}
    (hρ : IsDensity ρ) (hEσ : IsFullRankDensity (E.apply σ))
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (ha : ∀ j, a ≤ hEσ.1.1.isHermitian.eigenvalues j) :
    quantumRelativeEntropy (E.apply ρ) (E.apply σ) ≤
      a⁻¹ * E.frobeniusBound ^ 2 * ‖ρ - σ‖ ^ 2 := by
  have hspectral := (quantumRelativeEntropy_frobenius_bounds
    (E.apply_isDensity hρ) hEσ ha0 ha1 ha).2
  have hnorm := E.norm_apply_le_frobeniusBound (ρ - σ)
  have hsquare : ‖E.apply (ρ - σ)‖ ^ 2 ≤
      (E.frobeniusBound * ‖ρ - σ‖) ^ 2 := by
    nlinarith [norm_nonneg (E.apply (ρ - σ)), norm_nonneg (ρ - σ),
      E.frobeniusBound_nonneg]
  calc
    quantumRelativeEntropy (E.apply ρ) (E.apply σ) ≤
        a⁻¹ * ‖E.apply ρ - E.apply σ‖ ^ 2 := hspectral
    _ = a⁻¹ * ‖E.apply (ρ - σ)‖ ^ 2 := by rw [E.map_sub]
    _ ≤ a⁻¹ * (E.frobeniusBound * ‖ρ - σ‖) ^ 2 :=
      mul_le_mul_of_nonneg_left hsquare (inv_nonneg.mpr ha0.le)
    _ = a⁻¹ * E.frobeniusBound ^ 2 * ‖ρ - σ‖ ^ 2 := by ring

/-- Every original state ratio has the explicit bound `2*K²/(a_in*a_out)` whenever
`a_in` and `a_out` are positive spectral lower moduli for the two reference states. -/
theorem kl_ratio_le_two_mul_frobeniusBound_sq {n m : ℕ}
    (E : QuantumChannel n m) {ρ σ : CMatrix n}
    (hρ : IsDensity ρ) (hσ : IsFullRankDensity σ)
    (hEσ : IsFullRankDensity (E.apply σ)) (hne : ρ ≠ σ)
    {a_in a_out : ℝ} (ha_in0 : 0 < a_in) (ha_in1 : a_in ≤ 1)
    (ha_in : ∀ j, a_in ≤ hσ.1.1.isHermitian.eigenvalues j)
    (ha_out0 : 0 < a_out) (ha_out1 : a_out ≤ 1)
    (ha_out : ∀ j, a_out ≤ hEσ.1.1.isHermitian.eigenvalues j) :
    quantumRelativeEntropy (E.apply ρ) (E.apply σ) / quantumRelativeEntropy ρ σ ≤
      2 * E.frobeniusBound ^ 2 / (a_in * a_out) := by
  have hlower := (quantumRelativeEntropy_frobenius_bounds hρ hσ ha_in0 ha_in1 ha_in).1
  have hupper := quantumRelativeEntropy_apply_frobenius_upper E hρ hEσ
    ha_out0 ha_out1 ha_out
  have hnorm : 0 < ‖ρ - σ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hden : 0 < quantumRelativeEntropy ρ σ := by
    have hsquare : 0 < ‖ρ - σ‖ ^ 2 := sq_pos_of_pos hnorm
    exact lt_of_lt_of_le (mul_pos (half_pos ha_in0) hsquare) hlower
  have hbound0 : 0 ≤ 2 * E.frobeniusBound ^ 2 / (a_in * a_out) := by
    positivity
  rw [div_le_iff₀ hden]
  calc
    quantumRelativeEntropy (E.apply ρ) (E.apply σ) ≤
        a_out⁻¹ * E.frobeniusBound ^ 2 * ‖ρ - σ‖ ^ 2 := hupper
    _ = (2 * E.frobeniusBound ^ 2 / (a_in * a_out)) *
        ((a_in / 2) * ‖ρ - σ‖ ^ 2) := by
      field_simp [ha_in0.ne', ha_out0.ne']
    _ ≤ (2 * E.frobeniusBound ^ 2 / (a_in * a_out)) *
        quantumRelativeEntropy ρ σ := mul_le_mul_of_nonneg_left hlower hbound0

/-- The real state-ratio set is bounded above using only spectral quadratic bounds and
finite-dimensional linear analysis of the channel. -/
theorem kl_ratioSet_bddAbove {n m : ℕ} (E : QuantumChannel n m) {σ : CMatrix n}
    (hσ : IsFullRankDensity σ) (hEσ : IsFullRankDensity (E.apply σ)) :
    BddAbove (klRatioSet E σ) := by
  obtain ⟨a_in, ha_in0, ha_in1, ha_in, _⟩ := exists_quantumRelativeEntropy_frobenius_bounds hσ
  obtain ⟨a_out, ha_out0, ha_out1, ha_out, _⟩ :=
    exists_quantumRelativeEntropy_frobenius_bounds hEσ
  refine ⟨2 * E.frobeniusBound ^ 2 / (a_in * a_out), ?_⟩
  rintro r ⟨ρ, hρ, hne, rfl⟩
  exact kl_ratio_le_two_mul_frobeniusBound_sq E hρ hσ hEσ hne
    ha_in0 ha_in1 ha_in ha_out0 ha_out1 ha_out

/-- A nonempty state-ratio set and a bound on every ratio bound the original state SDPI. -/
theorem klStateSDPI_le_of_forall_ratio_le {n m : ℕ}
    (E : QuantumChannel n m) (σ : CMatrix n) {B : ℝ}
    (hnonempty : (klRatioSet E σ).Nonempty) (hbound : ∀ r ∈ klRatioSet E σ, r ≤ B) :
    klStateSDPI E σ ≤ B := by
  rw [klStateSDPI_eq_sSup]
  exact csSup_le hnonempty hbound

private def offDiagonalDirection {n : ℕ} (i j : Fin n) : CMatrix n :=
  Matrix.single i j 1 + Matrix.single j i 1

private theorem offDiagonalDirection_isHermitian {n : ℕ} (i j : Fin n) :
    (offDiagonalDirection i j).IsHermitian := by
  change (Matrix.single i j (1 : ℂ) + Matrix.single j i 1).conjTranspose =
    Matrix.single i j 1 + Matrix.single j i 1
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_single, Matrix.conjTranspose_single]
  simp [add_comm]

private theorem offDiagonalDirection_trace {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Matrix.trace (offDiagonalDirection i j) = 0 := by
  rw [offDiagonalDirection, Matrix.trace_add,
    Matrix.trace_single_eq_of_ne i j (1 : ℂ) hij,
    Matrix.trace_single_eq_of_ne j i (1 : ℂ) hij.symm, add_zero]

private theorem offDiagonalDirection_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    offDiagonalDirection i j ≠ 0 := by
  intro hzero
  have hentry := congr_fun (congr_fun hzero i) j
  simp [offDiagonalDirection, hij, hij.symm] at hentry

/-- In input dimension at least two, a small full-rank density perturbation makes the
original state-ratio set nonempty for every output dimension and every channel. -/
theorem kl_ratioSet_nonempty {n m : ℕ} (hn : 2 ≤ n)
    (E : QuantumChannel n m) {σ : CMatrix n} (hσ : IsFullRankDensity σ) :
    (klRatioSet E σ).Nonempty := by
  let i : Fin n := ⟨0, lt_of_lt_of_le (by norm_num) hn⟩
  let j : Fin n := ⟨1, lt_of_lt_of_le (by norm_num) hn⟩
  have hij : i ≠ j := by
    intro heq
    have hval := congrArg Fin.val heq
    norm_num [i, j] at hval
  obtain ⟨t, ht, hρ, hρne⟩ := exists_density_add_smul hσ
    (offDiagonalDirection_isHermitian i j) (offDiagonalDirection_trace hij)
    (offDiagonalDirection_ne_zero hij)
  refine ⟨quantumRelativeEntropy (E.apply (σ + t • offDiagonalDirection i j))
    (E.apply σ) / quantumRelativeEntropy (σ + t • offDiagonalDirection i j) σ, ?_⟩
  exact ⟨σ + t • offDiagonalDirection i j, hρ, hρne, rfl⟩

/-- In input dimension one there is only one density matrix, so the state-ratio set is empty. -/
theorem kl_ratioSet_one_empty {m : ℕ} (E : QuantumChannel 1 m) {σ : CMatrix 1}
    (hσ : IsDensity σ) : klRatioSet E σ = ∅ := by
  ext r
  simp only [klRatioSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨ρ, hρ, hne, _⟩
  apply hne
  have hρ00 : ρ 0 0 = 1 := by
    simpa [Matrix.trace, Fin.sum_univ_one] using hρ.2
  have hσ00 : σ 0 0 = 1 := by
    simpa [Matrix.trace, Fin.sum_univ_one] using hσ.2
  ext i j
  fin_cases i
  fin_cases j
  exact hρ00.trans hσ00.symm

/-- In input dimension one the empty state-ratio set gives `klStateSDPI = 0`. -/
theorem klStateSDPI_one {m : ℕ} (E : QuantumChannel 1 m) {σ : CMatrix 1}
    (hσ : IsDensity σ) : klStateSDPI E σ = 0 := by
  rw [klStateSDPI_eq_sSup, kl_ratioSet_one_empty E hσ, Real.sSup_empty]

/-- Entrywise conjugation gives an exact equality of the original state-ratio sets. -/
theorem klRatioSet_conjugate {n m : ℕ} (E : QuantumChannel n m) (σ : CMatrix n) :
    klRatioSet E.conjugate (matrixConj σ) = klRatioSet E σ := by
  ext r
  constructor
  · rintro ⟨τ, hτ, hne, rfl⟩
    obtain ⟨ρ, rfl⟩ := matrixConj_surjective τ
    have hρ : IsDensity ρ := by
      have h := matrixConj_isDensity hτ
      simpa only [matrixConj_matrixConj] using h
    have hρne : ρ ≠ σ := by
      intro heq
      apply hne
      rw [heq]
    refine ⟨ρ, hρ, hρne, ?_⟩
    simp only [QuantumChannel.conjugate_apply, quantumRelativeEntropy_matrixConj]
  · rintro ⟨ρ, hρ, hne, rfl⟩
    refine ⟨matrixConj ρ, matrixConj_isDensity hρ, matrixConj_injective.ne hne, ?_⟩
    simp only [QuantumChannel.conjugate_apply, quantumRelativeEntropy_matrixConj]

/-- The state SDPI is exactly invariant under channel and reference-state conjugation. -/
theorem klStateSDPI_conjugate {n m : ℕ} (E : QuantumChannel n m) (σ : CMatrix n) :
    klStateSDPI E.conjugate (matrixConj σ) = klStateSDPI E σ := by
  rw [klStateSDPI_eq_sSup, klStateSDPI_eq_sSup, klRatioSet_conjugate]

/-- For a conjugation-invariant reference state, the original and conjugate channels have
exactly the same state SDPI coefficient. -/
theorem klStateSDPI_eq_conjugate_of_matrixConj_eq {n m : ℕ}
    (E : QuantumChannel n m) {σ : CMatrix n} (hσ : matrixConj σ = σ) :
    klStateSDPI E σ = klStateSDPI E.conjugate σ := by
  have h := klStateSDPI_conjugate E σ
  rw [hσ] at h
  exact h.symm

end

end Tensorization
