module

public import Tensorization.RelativeEntropy.PureState

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section

namespace Tensorization

noncomputable section

open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open Filter

private theorem trace_mul_re_nonneg_of_posSemidef {n : ℕ} {ρ A : CMatrix n}
    (hρ : ρ.PosSemidef) (hA : A.PosSemidef) :
    0 ≤ (Matrix.trace (ρ * A)).re := by
  let S := CFC.sqrt ρ
  have hSpsd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hS : S.IsHermitian := hSpsd.isHermitian
  have hprod : (S * A * S).PosSemidef := by
    simpa only [hS.eq] using hA.conjTranspose_mul_mul_same S
  have htr := hprod.trace_nonneg
  have heq : Matrix.trace (ρ * A) = Matrix.trace (S * A * S) := by
    calc
      Matrix.trace (ρ * A) = Matrix.trace ((S * S) * A) := by
        rw [CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
      _ = Matrix.trace (S * (S * A)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((S * A) * S) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (S * A * S) := rfl
  rw [heq]
  exact (Complex.nonneg_iff.mp htr).1

/-- Positive-semidefinite trace pairing preserves the Löwner order. -/
theorem trace_mul_re_le_of_posSemidef {n : ℕ} {ρ A B : CMatrix n}
    (hρ : ρ.PosSemidef) (hAB : A ≤ B) :
    (Matrix.trace (ρ * A)).re ≤ (Matrix.trace (ρ * B)).re := by
  have hnon := trace_mul_re_nonneg_of_posSemidef hρ hAB
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hnon
  linarith

private theorem trace_mul_matrixLog_eq_neg_entropy {n : ℕ} {ρ : CMatrix n}
    (hρ : IsDensity ρ) :
    (Matrix.trace (ρ * matrixLog ρ)).re = -vonNeumannEntropy ρ := by
  have hzero := quantumRelativeEntropy_self hρ.1.isHermitian
  rw [quantumRelativeEntropy_eq_neg_entropy_sub hρ.1.isHermitian] at hzero
  linarith

private theorem vonNeumannEntropy_mixture_le_of_fullRank {ι : Type} [Fintype ι]
    {n : ℕ} (q : ι → ℝ) (ρ : ι → CMatrix n)
    (hq₀ : ∀ i, 0 ≤ q i) (_hq : ∑ i, q i = 1)
    (hρ : ∀ i, IsFullRankDensity (ρ i))
    (hmean : IsFullRankDensity (∑ i, q i • ρ i)) :
    vonNeumannEntropy (∑ i, q i • ρ i) ≤
      (∑ i, Real.negMulLog (q i)) + ∑ i, q i * vonNeumannEntropy (ρ i) := by
  classical
  have hlog (i : ι) (hi : q i ≠ 0) :
      (Matrix.trace (ρ i * matrixLog (q i • ρ i))).re ≤
        (Matrix.trace (ρ i * matrixLog (∑ j, q j • ρ j))).re := by
    have hqi : 0 < q i := lt_of_le_of_ne (hq₀ i) (Ne.symm hi)
    have hscaled : (q i • ρ i).PosDef := (hρ i).2.smul hqi
    have hle : q i • ρ i ≤ ∑ j, q j • ρ j :=
      Finset.single_le_sum (f := fun j => q j • ρ j)
        (fun j _ => ((hρ j).1.1.smul (hq₀ j)).nonneg) (Finset.mem_univ i)
    have hlogle : CFC.log (q i • ρ i) ≤ CFC.log (∑ j, q j • ρ j) :=
      CFC.log_monotoneOn hscaled.isStrictlyPositive hmean.2.isStrictlyPositive hle
    rw [matrixLog_eq_cfc_log hscaled, matrixLog_eq_cfc_log hmean.2]
    exact trace_mul_re_le_of_posSemidef (hρ i).1.1 hlogle
  have hweighted :
      (∑ i, q i * (Matrix.trace (ρ i * matrixLog (q i • ρ i))).re) ≤
        (Matrix.trace ((∑ i, q i • ρ i) * matrixLog (∑ i, q i • ρ i))).re := by
    calc
      _ ≤ ∑ i, q i * (Matrix.trace (ρ i * matrixLog (∑ j, q j • ρ j))).re := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : q i = 0
        · simp [hi]
        · exact mul_le_mul_of_nonneg_left (hlog i hi) (hq₀ i)
      _ = ∑ i, (Matrix.trace ((q i • ρ i) * matrixLog (∑ j, q j • ρ j))).re := by
        apply Finset.sum_congr rfl
        intro i _
        simp [Matrix.trace_smul, Complex.real_smul]
      _ = _ := by rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  have hexpand (i : ι) :
      q i * (Matrix.trace (ρ i * matrixLog (q i • ρ i))).re =
        q i * (Matrix.trace (ρ i * matrixLog (ρ i))).re + q i * Real.log (q i) := by
    by_cases hi : q i = 0
    · simp [hi]
    · have hqi : 0 < q i := lt_of_le_of_ne (hq₀ i) (Ne.symm hi)
      have hscaled : (q i • ρ i).PosDef := (hρ i).2.smul hqi
      rw [matrixLog_eq_cfc_log hscaled,
        CFC.log_smul' (ρ i) hqi (ha := (hρ i).2.isStrictlyPositive),
        ← matrixLog_eq_cfc_log (hρ i).2, Algebra.algebraMap_eq_smul_one]
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, (hρ i).1.2, Complex.real_smul, mul_one, Complex.add_re,
        Complex.ofReal_re]
      ring
  have hexpand_sum :
      (∑ i, q i * (Matrix.trace (ρ i * matrixLog (q i • ρ i))).re) =
        (∑ i, q i * (Matrix.trace (ρ i * matrixLog (ρ i))).re) +
          ∑ i, q i * Real.log (q i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hexpand i
  rw [hexpand_sum, trace_mul_matrixLog_eq_neg_entropy hmean.1] at hweighted
  have hcomponents :
      (∑ i, q i * (Matrix.trace (ρ i * matrixLog (ρ i))).re) =
        -(∑ i, q i * vonNeumannEntropy (ρ i)) := by
    calc
      _ = ∑ i, q i * -vonNeumannEntropy (ρ i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [trace_mul_matrixLog_eq_neg_entropy (hρ i).1]
      _ = _ := by simp only [mul_neg, Finset.sum_neg_distrib]
  rw [hcomponents] at hweighted
  simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  linarith

/-- The finite mixture entropy bound for arbitrary density inputs. Singular inputs are
handled by positive regularization followed by the entropy-continuity limit. -/
theorem vonNeumannEntropy_mixture_le {ι : Type} [Fintype ι] {n : ℕ}
    (q : ι → ℝ) (ρ : ι → CMatrix n)
    (hq₀ : ∀ i, 0 ≤ q i) (hq : ∑ i, q i = 1)
    (hρ : ∀ i, IsDensity (ρ i)) :
    vonNeumannEntropy (∑ i, q i • ρ i) ≤
      (∑ i, Real.negMulLog (q i)) + ∑ i, q i * vonNeumannEntropy (ρ i) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hι => simp at hq
  | inr hι =>
      let i₀ : ι := Classical.choice hι
      have hn : 0 < n := (hρ i₀).pos_dimension
      let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
      have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hδpos (k : ℕ) : 0 < δ k := by
        dsimp [δ]
        positivity
      have hδle (k : ℕ) : δ k ≤ 1 := by
        dsimp [δ]
        rw [one_div, inv_le_one₀ (by positivity)]
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      have hreg_density (τ : CMatrix n) (hτ : IsDensity τ) (k : ℕ) :
          regularizeState (δ k) τ ∈ stateSet n :=
        isDensity_regularizeState hτ (hδpos k).le (hδle k)
      have hreg_tendsto (τ : CMatrix n) :
          Tendsto (fun k => regularizeState (δ k) τ) atTop (𝓝 τ) := by
        have hcont : Continuous (fun ε : ℝ => regularizeState ε τ) := by
          unfold regularizeState
          fun_prop
        have h := hcont.continuousAt.tendsto.comp hδlim
        simpa only [Function.comp_def, regularizeState_zero] using h
      have hentropy_tendsto (τ : CMatrix n) (hτ : IsDensity τ) :
          Tendsto (fun k => vonNeumannEntropy (regularizeState (δ k) τ)) atTop
            (𝓝 (vonNeumannEntropy τ)) := by
        have hwithin : Tendsto (fun k => regularizeState (δ k) τ) atTop
            (𝓝[stateSet n] τ) :=
          tendsto_nhdsWithin_iff.mpr ⟨hreg_tendsto τ,
            Eventually.of_forall (hreg_density τ hτ)⟩
        exact (continuousOn_vonNeumannEntropy n τ hτ).tendsto.comp hwithin
      have hmean : IsDensity (∑ i, q i • ρ i) := isDensity_mixture q ρ hq₀ hq hρ
      have hrhs_lim : Tendsto
          (fun k => (∑ i, Real.negMulLog (q i)) +
            ∑ i, q i * vonNeumannEntropy (regularizeState (δ k) (ρ i))) atTop
          (𝓝 ((∑ i, Real.negMulLog (q i)) + ∑ i, q i * vonNeumannEntropy (ρ i))) := by
        apply Tendsto.const_add
        exact tendsto_finsetSum Finset.univ fun i _ =>
          (hentropy_tendsto (ρ i) (hρ i)).const_mul (q i)
      have hmean_lim : Tendsto
          (fun k => vonNeumannEntropy (∑ i, q i • regularizeState (δ k) (ρ i))) atTop
          (𝓝 (vonNeumannEntropy (∑ i, q i • ρ i))) := by
        simp_rw [regularizeState_sum q ρ hq]
        exact hentropy_tendsto _ hmean
      apply le_of_tendsto_of_tendsto' hmean_lim hrhs_lim
      intro k
      apply vonNeumannEntropy_mixture_le_of_fullRank q
        (fun i => regularizeState (δ k) (ρ i)) hq₀ hq
        (fun i => ⟨isDensity_regularizeState (hρ i) (hδpos k).le (hδle k),
          (isFullRankDensity_regularizeState hn (hρ i) (hδpos k) (hδle k)).2⟩)
      rw [regularizeState_sum q ρ hq]
      exact isFullRankDensity_regularizeState hn hmean (hδpos k) (hδle k)

/-- Hastings' supplemental Lemma 1 mixture bound, specialized to pure inputs. -/
theorem vonNeumannEntropy_pureMixture_le {ι : Type} [Fintype ι] {n : ℕ}
    (q : ι → ℝ) (ρ : ι → CMatrix n)
    (hq₀ : ∀ i, 0 ≤ q i) (hq : ∑ i, q i = 1)
    (hρ : ∀ i, IsPureState (ρ i)) :
    vonNeumannEntropy (∑ i, q i • ρ i) ≤ ∑ i, Real.negMulLog (q i) := by
  have h := vonNeumannEntropy_mixture_le q ρ hq₀ hq (fun i => (hρ i).1)
  have hzero : (∑ i, q i * vonNeumannEntropy (ρ i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [vonNeumannEntropy_of_idempotent (hρ i).1 (hρ i).2, mul_zero]
  rwa [hzero, add_zero] at h

end

end Tensorization
