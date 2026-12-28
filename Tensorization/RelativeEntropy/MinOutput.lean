module

public import Tensorization.RelativeEntropy.Concavity

import Mathlib.Tactic

@[expose] public section

namespace Tensorization

noncomputable section

open scoped BigOperators ComplexOrder Topology

/-- A pure state in finite dimension is a density matrix that is a projection;
trace one then forces rank one. -/
def IsPureState {n : ℕ} (ρ : CMatrix n) : Prop := IsDensity ρ ∧ ρ * ρ = ρ

theorem IsPureState.isDensity {n : ℕ} {ρ : CMatrix n} (hρ : IsPureState ρ) : IsDensity ρ :=
  hρ.1

namespace QuantumChannel

/-- Kraus channels map density matrices to density matrices. -/
theorem apply_isDensity {n m : ℕ} (E : QuantumChannel n m) {ρ : CMatrix n}
    (hρ : IsDensity ρ) : IsDensity (E.apply ρ) := by
  refine ⟨E.apply_posSemidef hρ.1, ?_⟩
  rw [E.trace_apply, hρ.2]

/-- Channel application commutes with finite sums. -/
theorem apply_sum {ι : Type} {n m : ℕ} (E : QuantumChannel n m)
    (s : Finset ι) (X : ι → CMatrix n) :
    E.apply (∑ i ∈ s, X i) = ∑ i ∈ s, E.apply (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

end QuantumChannel

/-- Minimum output entropy as the infimum over all input density matrices,
as in arXiv:2608.13204, `eqn::Hmin`. -/
noncomputable def minOutputEntropy {n m : ℕ} (E : QuantumChannel n m) : ℝ :=
  sInf {s : ℝ | ∃ ρ : CMatrix n, IsDensity ρ ∧ s = vonNeumannEntropy (E.apply ρ)}

/-- Positive input dimension makes the all-state output-entropy value set nonempty. -/
theorem minOutputEntropy_valueSet_nonempty {n m : ℕ} (hn : 0 < n)
    (E : QuantumChannel n m) :
    {s : ℝ | ∃ ρ : CMatrix n, IsDensity ρ ∧
      s = vonNeumannEntropy (E.apply ρ)}.Nonempty := by
  exact ⟨vonNeumannEntropy (E.apply (maximallyMixed n)),
    ⟨maximallyMixed n, isDensity_maximallyMixed hn, rfl⟩⟩

/-- Output entropy is nonnegative, uniformly over all input states. -/
theorem minOutputEntropy_valueSet_bddBelow {n m : ℕ} (E : QuantumChannel n m) :
    BddBelow {s : ℝ | ∃ ρ : CMatrix n, IsDensity ρ ∧
      s = vonNeumannEntropy (E.apply ρ)} := by
  refine ⟨0, ?_⟩
  rintro s ⟨ρ, hρ, rfl⟩
  exact vonNeumannEntropy_nonneg (E.apply_isDensity hρ)

/-- The all-state infimum defining minimum output entropy is attained on the
compact state set. -/
theorem exists_minOutputEntropy {n m : ℕ} (hn : 0 < n) (E : QuantumChannel n m) :
    ∃ ρ : CMatrix n, IsDensity ρ ∧ minOutputEntropy E = vonNeumannEntropy (E.apply ρ) ∧
      ∀ σ : CMatrix n, IsDensity σ →
        vonNeumannEntropy (E.apply ρ) ≤ vonNeumannEntropy (E.apply σ) := by
  have hcont : ContinuousOn (fun ρ : CMatrix n => vonNeumannEntropy (E.apply ρ))
      (stateSet n) :=
    (continuousOn_vonNeumannEntropy m).comp E.continuous_apply.continuousOn
      (fun _ hρ => E.apply_isDensity hρ)
  obtain ⟨ρ, hρ, hmin⟩ := (isCompact_stateSet n).exists_isMinOn
    ⟨maximallyMixed n, isDensity_maximallyMixed hn⟩ hcont
  refine ⟨ρ, hρ, ?_, fun σ hσ => hmin hσ⟩
  apply le_antisymm
  · exact csInf_le (minOutputEntropy_valueSet_bddBelow E) ⟨ρ, hρ, rfl⟩
  · exact le_csInf (minOutputEntropy_valueSet_nonempty hn E) (by
      rintro s ⟨σ, hσ, rfl⟩
      exact hmin hσ)

/-- Minimum output entropy is nonnegative in positive input dimension. -/
theorem minOutputEntropy_nonneg {n m : ℕ} (hn : 0 < n) (E : QuantumChannel n m) :
    0 ≤ minOutputEntropy E := by
  obtain ⟨ρ, hρ, hmin, _⟩ := exists_minOutputEntropy hn E
  rw [hmin]
  exact vonNeumannEntropy_nonneg (E.apply_isDensity hρ)

def spectralProjection {n : ℕ} (U : unitary (CMatrix n)) (i : Fin n) : CMatrix n :=
  (U : CMatrix n) * Matrix.single i i 1 * ((star U : unitary (CMatrix n)) : CMatrix n)

private theorem single_one_posSemidef {n : ℕ} (i : Fin n) :
    (Matrix.single i i (1 : ℂ)).PosSemidef := by
  have hstar : star ((Pi.single i (1 : ℂ)) : Fin n → ℂ) = Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  rw [Matrix.single_eq_single_vecMulVec_single]
  simpa only [hstar] using Matrix.posSemidef_vecMulVec_self_star (Pi.single i (1 : ℂ))

theorem isPureState_spectralProjection {n : ℕ}
    (U : unitary (CMatrix n)) (i : Fin n) : IsPureState (spectralProjection U i) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (single_one_posSemidef i).mul_mul_conjTranspose_same (U : CMatrix n)
  · simp [spectralProjection, Matrix.trace_mul_cycle]
  · change ((U : CMatrix n) * Matrix.single i i 1 *
        ((star U : unitary (CMatrix n)) : CMatrix n)) *
      ((U : CMatrix n) * Matrix.single i i 1 *
        ((star U : unitary (CMatrix n)) : CMatrix n)) = _
    calc
      _ = (U : CMatrix n) * Matrix.single i i 1 *
          (((star U : unitary (CMatrix n)) : CMatrix n) * (U : CMatrix n)) *
          Matrix.single i i 1 * ((star U : unitary (CMatrix n)) : CMatrix n) := by
        noncomm_ring
      _ = _ := by simp [spectralProjection, Matrix.mul_assoc]

theorem spectral_eq_sum_projection {n : ℕ} {ρ : CMatrix n} (hρ : ρ.IsHermitian) :
    ρ = ∑ i, hρ.eigenvalues i • spectralProjection hρ.eigenvectorUnitary i := by
  conv_lhs => rw [hρ.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, Function.comp_def]
  conv_lhs =>
    lhs
    rhs
    rw [← Matrix.sum_single_eq_diagonal
      (fun i => RCLike.ofReal (hρ.eigenvalues i) : Fin n → ℂ)]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [show Matrix.single i i (RCLike.ofReal (hρ.eigenvalues i) : ℂ) =
      hρ.eigenvalues i • Matrix.single i i (1 : ℂ) by
    ext a b
    by_cases ha : a = i <;> by_cases hb : b = i <;>
      simp [Matrix.single, ha, hb, RCLike.ofReal_alg, Complex.real_smul]]
  simp only [spectralProjection, Matrix.mul_smul, Matrix.smul_mul, Unitary.coe_star]

private theorem pureOutputEntropy_valueSet_nonempty {n m : ℕ} (hn : 0 < n)
    (E : QuantumChannel n m) :
    {s : ℝ | ∃ ρ : CMatrix n, IsPureState ρ ∧
      s = vonNeumannEntropy (E.apply ρ)}.Nonempty := by
  let i : Fin n := ⟨0, hn⟩
  exact ⟨vonNeumannEntropy (E.apply (spectralProjection 1 i)),
    ⟨spectralProjection 1 i, isPureState_spectralProjection 1 i, rfl⟩⟩

private theorem pureOutputEntropy_valueSet_bddBelow {n m : ℕ} (E : QuantumChannel n m) :
    BddBelow {s : ℝ | ∃ ρ : CMatrix n, IsPureState ρ ∧
      s = vonNeumannEntropy (E.apply ρ)} := by
  refine ⟨0, ?_⟩
  rintro s ⟨ρ, hρ, rfl⟩
  exact vonNeumannEntropy_nonneg (E.apply_isDensity hρ.isDensity)

/-- The pure-state and all-state infimum formulations of `eqn::Hmin` agree.
The nontrivial direction uses spectral decomposition and finite entropy concavity. -/
theorem minOutputEntropy_eq_sInf_pure {n m : ℕ} (hn : 0 < n) (E : QuantumChannel n m) :
    minOutputEntropy E = sInf {s : ℝ | ∃ ρ : CMatrix n,
      IsPureState ρ ∧ s = vonNeumannEntropy (E.apply ρ)} := by
  apply le_antisymm
  · exact le_csInf (pureOutputEntropy_valueSet_nonempty hn E) (by
      rintro s ⟨ρ, hρ, rfl⟩
      exact csInf_le (minOutputEntropy_valueSet_bddBelow E) ⟨ρ, hρ.isDensity, rfl⟩)
  · exact le_csInf (minOutputEntropy_valueSet_nonempty hn E) (by
      rintro s ⟨ρ, hρ, rfl⟩
      let r := hρ.1.isHermitian.eigenvalues
      let P : Fin n → CMatrix n := fun i => spectralProjection hρ.1.isHermitian.eigenvectorUnitary i
      have hr₀ : ∀ i, 0 ≤ r i := hρ.1.eigenvalues_nonneg
      have hr : ∑ i, r i = 1 := hρ.sum_eigenvalues
      have hP : ∀ i, IsPureState (P i) := fun i => isPureState_spectralProjection _ i
      have hspec : ρ = ∑ i, r i • P i := spectral_eq_sum_projection hρ.1.isHermitian
      have happly : E.apply (∑ i, r i • P i) = ∑ i, r i • E.apply (P i) := by
        rw [E.apply_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [E.map_smul]
      have hconc : (∑ i, r i * vonNeumannEntropy (E.apply (P i))) ≤
          vonNeumannEntropy (∑ i, r i • E.apply (P i)) := by
        apply entropy_concave r (fun i => E.apply (P i)) hr₀ hr
        exact fun i => E.apply_isDensity (hP i).isDensity
      calc
        sInf {s : ℝ | ∃ ρ : CMatrix n, IsPureState ρ ∧
            s = vonNeumannEntropy (E.apply ρ)} = ∑ i, r i * sInf {s : ℝ |
              ∃ ρ : CMatrix n, IsPureState ρ ∧ s = vonNeumannEntropy (E.apply ρ)} := by
          rw [← Finset.sum_mul, hr, one_mul]
        _ ≤ ∑ i, r i * vonNeumannEntropy (E.apply (P i)) := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_left
            (csInf_le (pureOutputEntropy_valueSet_bddBelow E) ⟨P i, hP i, rfl⟩) (hr₀ i)
        _ ≤ vonNeumannEntropy (∑ i, r i • E.apply (P i)) := hconc
        _ = vonNeumannEntropy (E.apply ρ) := by rw [← happly, ← hspec])

/-- Entrywise conjugation identifies the output-entropy value sets of a channel
and its conjugate, hence their minimum output entropies agree. -/
theorem minOutputEntropy_conjugate {n m : ℕ} (E : QuantumChannel n m) :
    minOutputEntropy E.conjugate = minOutputEntropy E := by
  unfold minOutputEntropy
  congr 1
  ext s
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨τ, rfl⟩ := matrixConj_surjective ρ
    have hτ : IsDensity τ := by
      have := matrixConj_isDensity hρ
      simpa only [matrixConj_matrixConj] using this
    refine ⟨τ, hτ, ?_⟩
    rw [E.conjugate_apply, vonNeumannEntropy_matrixConj]
  · rintro ⟨ρ, hρ, rfl⟩
    refine ⟨matrixConj ρ, matrixConj_isDensity hρ, ?_⟩
    rw [E.conjugate_apply, vonNeumannEntropy_matrixConj]

end

end Tensorization
