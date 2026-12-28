module

public import Tensorization.Core.Kappa0
public import Tensorization.Examples.AmplitudeDamping
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Tensorization

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder

/-- The state-based `kappa_0` SDPI coefficient in arXiv:2608.13204,
`prop::chisq`, using the paper's supremum over density matrices. -/
noncomputable def stateSDPI {n : ℕ}
    (E : QuantumChannel n n) (σ : CMatrix n) : ℝ :=
  sSup {r : ℝ | ∃ ρ : CMatrix n,
    IsDensity ρ ∧ ρ ≠ σ ∧
    r = kappa0Form (E.apply σ) (E.apply (ρ - σ)) /
      kappa0Form σ (ρ - σ)}

/-- The Hermitian traceless Rayleigh formulation of the `kappa_0` SDPI
coefficient used in `prop::chisq` in arXiv:2608.13204. -/
noncomputable def rayleighSDPI {n : ℕ}
    (E : QuantumChannel n n) (σ : CMatrix n) : ℝ :=
  sSup {r : ℝ | ∃ H : CMatrix n,
    H.IsHermitian ∧ Matrix.trace H = 0 ∧ H ≠ 0 ∧
    r = kappa0Form (E.apply σ) (E.apply H) / kappa0Form σ H}

private theorem nonempty_fin_of_density {n : ℕ} {σ : CMatrix n}
    (hσ : IsDensity σ) : Nonempty (Fin n) := by
  cases n with
  | zero =>
      have htr := hσ.2
      norm_num [Matrix.trace] at htr
  | succ n => infer_instance

section L2

open scoped Matrix.Norms.L2Operator

private theorem exists_pos_algebraMap_le_of_posDef {n : ℕ} {σ : CMatrix n}
    [Nonempty (Fin n)] (hσ : IsFullRankDensity σ) :
    ∃ δ > 0, algebraMap ℝ (CMatrix n) δ ≤ σ := by
  apply (CFC.exists_pos_algebraMap_le_iff σ hσ.2.isHermitian).mpr
  exact (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos σ
    hσ.2.isHermitian).mp hσ.2.isStrictlyPositive

/-- A full-rank density matrix admits a small positive perturbation in every
Hermitian direction while remaining positive semidefinite. -/
theorem exists_pos_add_smul_posSemidef {n : ℕ} {σ A : CMatrix n}
    (hσ : IsFullRankDensity σ) (hA : A.IsHermitian) :
    ∃ t : ℝ, 0 < t ∧ (σ + t • A).PosSemidef := by
  obtain ⟨δ, hδ, hδσ⟩ := @exists_pos_algebraMap_le_of_posDef n σ
    (nonempty_fin_of_density hσ.1) hσ
  let t := δ / (‖A‖ + 1)
  have hden : 0 < ‖A‖ + 1 := by positivity
  have ht : 0 < t := div_pos hδ hden
  have htδ : t * ‖A‖ ≤ δ := by
    dsimp [t]
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith [norm_nonneg A]
  have hmap : t • algebraMap ℝ (CMatrix n) ‖A‖ ≤ algebraMap ℝ (CMatrix n) δ := by
    simp only [Algebra.algebraMap_eq_smul_one, smul_smul]
    exact smul_le_smul_of_nonneg_right htδ Matrix.PosSemidef.one.nonneg
  have hleft : -(algebraMap ℝ (CMatrix n) δ) ≤ t • A := by
    calc
      -(algebraMap ℝ (CMatrix n) δ) ≤ t • (-(algebraMap ℝ (CMatrix n) ‖A‖)) := by
        simpa using neg_le_neg hmap
      _ ≤ t • A := smul_le_smul_of_nonneg_left
        (IsSelfAdjoint.neg_algebraMap_norm_le_self A hA) ht.le
  refine ⟨t, ht, Matrix.nonneg_iff_posSemidef.mp ?_⟩
  have hsum := add_le_add hδσ hleft
  simpa using hsum

end L2

/-- A nonzero Hermitian traceless direction occurs as the difference between a
nearby density matrix and `σ`, with an explicitly nonzero scale. -/
theorem exists_density_add_smul {n : ℕ} {σ A : CMatrix n}
    (hσ : IsFullRankDensity σ) (hA : A.IsHermitian)
    (htr : Matrix.trace A = 0) (hne : A ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ IsDensity (σ + t • A) ∧ σ + t • A ≠ σ := by
  obtain ⟨t, ht, hpos⟩ := exists_pos_add_smul_posSemidef hσ hA
  refine ⟨t, ht, ⟨hpos, ?_⟩, ?_⟩
  · rw [Matrix.trace_add, Matrix.trace_smul, hσ.1.2, htr]
    simp
  · intro heq
    apply hne
    have hzero : t • A = 0 := by
      apply add_left_cancel (a := σ)
      simpa using heq
    exact (smul_eq_zero.mp hzero).resolve_left ht.ne'

private theorem state_ratio_mem_rayleigh {n : ℕ} {E : QuantumChannel n n}
    {σ : CMatrix n} (hσ : IsFullRankDensity σ) {r : ℝ}
    (hr : ∃ ρ : CMatrix n,
      IsDensity ρ ∧ ρ ≠ σ ∧
      r = kappa0Form (E.apply σ) (E.apply (ρ - σ)) /
        kappa0Form σ (ρ - σ)) :
    ∃ H : CMatrix n,
      H.IsHermitian ∧ Matrix.trace H = 0 ∧ H ≠ 0 ∧
      r = kappa0Form (E.apply σ) (E.apply H) / kappa0Form σ H := by
  obtain ⟨ρ, hρ, hne, rfl⟩ := hr
  refine ⟨ρ - σ, hρ.1.isHermitian.sub hσ.2.isHermitian, ?_,
    sub_ne_zero_of_ne hne, rfl⟩
  rw [Matrix.trace_sub, hρ.2, hσ.1.2, sub_self]

private theorem rayleigh_ratio_mem_state {n : ℕ} {E : QuantumChannel n n}
    {σ : CMatrix n} (hσ : IsFullRankDensity σ) {r : ℝ}
    (hr : ∃ A : CMatrix n,
      A.IsHermitian ∧ Matrix.trace A = 0 ∧ A ≠ 0 ∧
      r = kappa0Form (E.apply σ) (E.apply A) / kappa0Form σ A) :
    ∃ ρ : CMatrix n,
      IsDensity ρ ∧ ρ ≠ σ ∧
      r = kappa0Form (E.apply σ) (E.apply (ρ - σ)) /
        kappa0Form σ (ρ - σ) := by
  obtain ⟨A, hA, htr, hne, rfl⟩ := hr
  obtain ⟨t, ht, hρ, hρne⟩ := exists_density_add_smul hσ hA htr hne
  refine ⟨σ + t • A, hρ, hρne, ?_⟩
  have hdiff : σ + t • A - σ = t • A := by abel
  rw [hdiff, QuantumChannel.map_smul, kappa0Form_smul, kappa0Form_smul]
  exact (mul_div_mul_left _ _ (pow_ne_zero 2 ht.ne')).symm

/-- The state and Rayleigh ratio sets are exactly equal; no supremum
boundedness convention is needed for this identification. -/
theorem state_ratio_set_eq_rayleigh {n : ℕ} (E : QuantumChannel n n)
    {σ : CMatrix n} (hσ : IsFullRankDensity σ) :
    {r : ℝ | ∃ ρ : CMatrix n,
      IsDensity ρ ∧ ρ ≠ σ ∧
      r = kappa0Form (E.apply σ) (E.apply (ρ - σ)) /
        kappa0Form σ (ρ - σ)} =
    {r : ℝ | ∃ H : CMatrix n,
      H.IsHermitian ∧ Matrix.trace H = 0 ∧ H ≠ 0 ∧
      r = kappa0Form (E.apply σ) (E.apply H) / kappa0Form σ H} := by
  ext r
  exact ⟨state_ratio_mem_rayleigh hσ, rayleigh_ratio_mem_state hσ⟩

/-- In dimension one the state ratio set is empty, so its real `sSup` uses
Mathlib's empty-set value `0`. This is outside the paper's implicit nontrivial
system regime. -/
theorem stateSDPI_one (E : QuantumChannel 1 1) {σ : CMatrix 1}
    (hσ : IsFullRankDensity σ) : stateSDPI E σ = 0 := by
  unfold stateSDPI
  have hempty : {r : ℝ | ∃ ρ : CMatrix 1,
      IsDensity ρ ∧ ρ ≠ σ ∧
      r = kappa0Form (E.apply σ) (E.apply (ρ - σ)) /
        kappa0Form σ (ρ - σ)} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨ρ, hρ, hne, _⟩
    apply hne
    have hρ00 : ρ 0 0 = 1 := by
      simpa [Matrix.trace, Fin.sum_univ_one] using hρ.2
    have hσ00 : σ 0 0 = 1 := by
      simpa [Matrix.trace, Fin.sum_univ_one] using hσ.1.2
    ext i j
    fin_cases i
    fin_cases j
    exact hρ00.trans hσ00.symm
  rw [hempty, Real.sSup_empty]

/-- In dimension one every traceless Hermitian matrix is zero, so the Rayleigh
ratio set is empty and its real `sSup` is `0`. -/
theorem rayleighSDPI_one (E : QuantumChannel 1 1) (σ : CMatrix 1) :
    rayleighSDPI E σ = 0 := by
  unfold rayleighSDPI
  have hempty : {r : ℝ | ∃ H : CMatrix 1,
      H.IsHermitian ∧ Matrix.trace H = 0 ∧ H ≠ 0 ∧
      r = kappa0Form (E.apply σ) (E.apply H) / kappa0Form σ H} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨H, _, htr, hne, _⟩
    apply hne
    have h00 : H 0 0 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_one] using htr
    ext i j
    fin_cases i
    fin_cases j
    exact h00
  rw [hempty, Real.sSup_empty]

/-- Equality of the paper's state-based coefficient and the Hermitian Rayleigh
coefficient. Dimension one is handled by the explicit empty-set convention;
otherwise the proof identifies the ratio sets using small density
perturbations and quadratic scale invariance. -/
theorem stateSDPI_eq_rayleighSDPI {n : ℕ} (E : QuantumChannel n n)
    {σ : CMatrix n} (hσ : IsFullRankDensity σ)
    (_hEσ : IsFullRankDensity (E.apply σ)) :
    stateSDPI E σ = rayleighSDPI E σ := by
  by_cases hn : n = 1
  · subst n
    rw [stateSDPI_one E hσ, rayleighSDPI_one]
  · unfold stateSDPI rayleighSDPI
    rw [state_ratio_set_eq_rayleigh E hσ]

section Frobenius

open scoped Matrix.Norms.Frobenius

private theorem continuous_kappa0Form {n : ℕ} (σ : CMatrix n) :
    Continuous (fun H => kappa0Form σ H) := by
  simp only [kappa0Form, Matrix.trace]
  fun_prop

/-- Finite-dimensional compactness bounds every Hermitian Rayleigh quotient by
a constant depending only on the channel and positive-definite reference state.
Normalizing to the unit sphere is the norm-equivalence argument; it does not
assert any DPI upper bound such as `1`. -/
theorem rayleigh_ratioSet_bddAbove {n : ℕ} (E : QuantumChannel n n)
    {σ : CMatrix n} (hσ : σ.PosDef) :
    BddAbove {r : ℝ | ∃ H : CMatrix n,
      H.IsHermitian ∧ Matrix.trace H = 0 ∧ H ≠ 0 ∧
      r = kappa0Form (E.apply σ) (E.apply H) / kappa0Form σ H} := by
  let K : Set (CMatrix n) := Metric.sphere 0 1 ∩ {H | H.IsHermitian}
  let q : CMatrix n → ℝ := fun H =>
    kappa0Form (E.apply σ) (E.apply H) / kappa0Form σ H
  have hK : IsCompact K := by
    exact (isCompact_sphere 0 1).inter_right Matrix.isClosed_setOfPred_isHermitian
  have hq : ContinuousOn q K := by
    dsimp [q]
    apply ContinuousOn.div
    · exact ((continuous_kappa0Form (E.apply σ)).comp
        E.continuous_apply).continuousOn
    · exact (continuous_kappa0Form σ).continuousOn
    · intro H hH
      have hnorm : ‖H‖ = 1 := mem_sphere_zero_iff_norm.mp hH.1
      have hne : H ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
      exact (kappa0Form_pos hσ hH.2 hne).ne'
  obtain ⟨C, hC⟩ := hK.bddAbove_image hq
  refine ⟨C, ?_⟩
  rintro r ⟨H, hH, _htr, hne, rfl⟩
  let t := ‖H‖⁻¹
  let A := t • H
  have hnorm : 0 < ‖H‖ := norm_pos_iff.mpr hne
  have ht : 0 < t := inv_pos.mpr hnorm
  have hAnorm : ‖A‖ = 1 := by
    dsimp [A, t]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, inv_mul_cancel₀ hnorm.ne']
  have hAherm : A.IsHermitian := hH.smul (IsSelfAdjoint.of_nonneg ht.le)
  have hAmem : A ∈ K := ⟨mem_sphere_zero_iff_norm.mpr hAnorm, hAherm⟩
  have hscale : q A = kappa0Form (E.apply σ) (E.apply H) / kappa0Form σ H := by
    dsimp [q, A]
    rw [QuantumChannel.map_smul, kappa0Form_smul, kappa0Form_smul]
    exact mul_div_mul_left _ _ (pow_ne_zero 2 ht.ne')
  calc
    kappa0Form (E.apply σ) (E.apply H) / kappa0Form σ H = q A := hscale.symm
    _ ≤ C := hC ⟨A, hAmem, rfl⟩

/-- The state ratios are bounded above by the same finite-dimensional
compactness argument, transferred through exact ratio-set equality. -/
theorem state_ratioSet_bddAbove {n : ℕ} (E : QuantumChannel n n)
    {σ : CMatrix n} (hσ : IsFullRankDensity σ) :
    BddAbove {r : ℝ | ∃ ρ : CMatrix n,
      IsDensity ρ ∧ ρ ≠ σ ∧
      r = kappa0Form (E.apply σ) (E.apply (ρ - σ)) /
        kappa0Form σ (ρ - σ)} := by
  rw [state_ratio_set_eq_rayleigh E hσ]
  exact rayleigh_ratioSet_bddAbove E hσ.2

end Frobenius

private def offDiagonalWitness {n : ℕ} (i j : Fin n) : CMatrix n :=
  Matrix.single i j 1 + Matrix.single j i 1

private theorem offDiagonalWitness_isHermitian {n : ℕ} (i j : Fin n) :
    (offDiagonalWitness i j).IsHermitian := by
  change (Matrix.single i j (1 : ℂ) + Matrix.single j i 1)ᴴ =
    Matrix.single i j 1 + Matrix.single j i 1
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_single,
    Matrix.conjTranspose_single]
  simp [add_comm]

private theorem offDiagonalWitness_trace {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Matrix.trace (offDiagonalWitness i j) = 0 := by
  rw [offDiagonalWitness, Matrix.trace_add,
    Matrix.trace_single_eq_of_ne i j (1 : ℂ) hij,
    Matrix.trace_single_eq_of_ne j i (1 : ℂ) hij.symm, add_zero]

private theorem offDiagonalWitness_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    offDiagonalWitness i j ≠ 0 := by
  intro hzero
  have hentry := congr_fun (congr_fun hzero i) j
  simp [offDiagonalWitness, hij, hij.symm] at hentry

/-- Dimension at least two supplies an explicit Hermitian traceless nonzero
Rayleigh direction. -/
theorem rayleigh_ratio_set_nonempty {n : ℕ} (hn : 2 ≤ n)
    (E : QuantumChannel n n) (σ : CMatrix n) :
    {r : ℝ | ∃ H : CMatrix n,
      H.IsHermitian ∧ Matrix.trace H = 0 ∧ H ≠ 0 ∧
      r = kappa0Form (E.apply σ) (E.apply H) / kappa0Form σ H}.Nonempty := by
  let i : Fin n := ⟨0, lt_of_lt_of_le (by norm_num) hn⟩
  let j : Fin n := ⟨1, lt_of_lt_of_le (by norm_num) hn⟩
  have hij : i ≠ j := by
    intro heq
    have hval := congrArg Fin.val heq
    norm_num [i, j] at hval
  refine ⟨kappa0Form (E.apply σ) (E.apply (offDiagonalWitness i j)) /
    kappa0Form σ (offDiagonalWitness i j), ?_⟩
  exact ⟨offDiagonalWitness i j, offDiagonalWitness_isHermitian i j,
    offDiagonalWitness_trace hij, offDiagonalWitness_ne_zero hij, rfl⟩

/-- The state ratio set is nonempty in dimension at least two for a full-rank
reference state. -/
theorem state_ratio_set_nonempty {n : ℕ} (hn : 2 ≤ n)
    (E : QuantumChannel n n) {σ : CMatrix n} (hσ : IsFullRankDensity σ) :
    {r : ℝ | ∃ ρ : CMatrix n,
      IsDensity ρ ∧ ρ ≠ σ ∧
      r = kappa0Form (E.apply σ) (E.apply (ρ - σ)) /
        kappa0Form σ (ρ - σ)}.Nonempty := by
  rw [state_ratio_set_eq_rayleigh E hσ]
  exact rayleigh_ratio_set_nonempty hn E σ

/-- The explicit qubit amplitude-damping Rayleigh ratio set is nonempty for
interior channel and reference-state parameters. -/
theorem amplitudeDamping_rayleigh_ratioSet_nonempty {γ s : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (_hs₀ : -1 < s) (_hs₁ : s < 1) :
    {r : ℝ | ∃ H : CMatrix 2,
      H.IsHermitian ∧ Matrix.trace H = 0 ∧ H ≠ 0 ∧
      r = kappa0Form
        ((amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩).apply (qubitSigma s))
        ((amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩).apply H) /
        kappa0Form (qubitSigma s) H}.Nonempty :=
  rayleigh_ratio_set_nonempty (by norm_num) _ _

/-- The explicit qubit amplitude-damping state ratio set is nonempty. -/
theorem amplitudeDamping_state_ratioSet_nonempty {γ s : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hs₀ : -1 < s) (hs₁ : s < 1) :
    {r : ℝ | ∃ ρ : CMatrix 2,
      IsDensity ρ ∧ ρ ≠ qubitSigma s ∧
      r = kappa0Form
        ((amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩).apply (qubitSigma s))
        ((amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩).apply (ρ - qubitSigma s)) /
        kappa0Form (qubitSigma s) (ρ - qubitSigma s)}.Nonempty :=
  state_ratio_set_nonempty (by norm_num) _ (qubitSigma_isFullRankDensity hs₀ hs₁)

/-- The explicit qubit amplitude-damping Rayleigh ratios are bounded above. -/
theorem amplitudeDamping_rayleigh_ratioSet_bddAbove {γ s : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hs₀ : -1 < s) (hs₁ : s < 1) :
    BddAbove {r : ℝ | ∃ H : CMatrix 2,
      H.IsHermitian ∧ Matrix.trace H = 0 ∧ H ≠ 0 ∧
      r = kappa0Form
        ((amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩).apply (qubitSigma s))
        ((amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩).apply H) /
        kappa0Form (qubitSigma s) H} :=
  rayleigh_ratioSet_bddAbove _ (qubitSigma_isFullRankDensity hs₀ hs₁).2

/-- The explicit qubit amplitude-damping state ratios are bounded above. -/
theorem amplitudeDamping_state_ratioSet_bddAbove {γ s : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hs₀ : -1 < s) (hs₁ : s < 1) :
    BddAbove {r : ℝ | ∃ ρ : CMatrix 2,
      IsDensity ρ ∧ ρ ≠ qubitSigma s ∧
      r = kappa0Form
        ((amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩).apply (qubitSigma s))
        ((amplitudeDamping γ ⟨hγ₀.le, hγ₁.le⟩).apply (ρ - qubitSigma s)) /
        kappa0Form (qubitSigma s) (ρ - qubitSigma s)} :=
  state_ratioSet_bddAbove _ (qubitSigma_isFullRankDensity hs₀ hs₁)

end

end Tensorization
