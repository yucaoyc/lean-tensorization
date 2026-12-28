module

public import Tensorization.RelativeEntropy.Spectral

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section

namespace Tensorization

noncomputable section

open scoped BigOperators ComplexOrder Topology
open Filter

/-- The exact finite-mixture identity for a full-rank mean.  No positivity of the
weights is needed for the algebraic identity. -/
theorem quantumRelativeEntropy_mixture_identity {ι : Type} [Fintype ι] {n : ℕ}
    (p : ι → ℝ) (ρ : ι → CMatrix n) (ρbar : CMatrix n)
    (hρ : ∀ i, IsDensity (ρ i)) (hρbar : IsFullRankDensity ρbar)
    (_hp : ∑ i, p i = 1) (hmean : ∑ i, p i • ρ i = ρbar) :
    (∑ i, p i * quantumRelativeEntropy (ρ i) ρbar) =
      vonNeumannEntropy ρbar - ∑ i, p i * vonNeumannEntropy (ρ i) := by
  have htr : (Matrix.trace (ρbar * matrixLog ρbar)).re =
      ∑ i, p i * (Matrix.trace (ρ i * matrixLog ρbar)).re := by
    rw [← hmean]
    simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
      Complex.re_sum, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hself : -vonNeumannEntropy ρbar - (Matrix.trace (ρbar * matrixLog ρbar)).re = 0 := by
    rw [← quantumRelativeEntropy_eq_neg_entropy_sub hρbar.1.1.isHermitian]
    exact quantumRelativeEntropy_self hρbar.1.1.isHermitian
  have hbartr : (Matrix.trace (ρbar * matrixLog ρbar)).re = -vonNeumannEntropy ρbar := by
    linarith
  calc
    (∑ i, p i * quantumRelativeEntropy (ρ i) ρbar) =
        ∑ i, (-(p i * vonNeumannEntropy (ρ i)) -
          p i * (Matrix.trace (ρ i * matrixLog ρbar)).re) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [quantumRelativeEntropy_eq_neg_entropy_sub (hρ i).1.isHermitian]
      ring
    _ = -(∑ i, p i * vonNeumannEntropy (ρ i)) -
        ∑ i, p i * (Matrix.trace (ρ i * matrixLog ρbar)).re := by
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    _ = -(∑ i, p i * vonNeumannEntropy (ρ i)) -
        (Matrix.trace (ρbar * matrixLog ρbar)).re := by rw [htr]
    _ = vonNeumannEntropy ρbar - ∑ i, p i * vonNeumannEntropy (ρ i) := by
      rw [hbartr]
      ring

/-- Nonnegative weights with sum one give a density-matrix mixture. -/
theorem isDensity_mixture {ι : Type} [Fintype ι] {n : ℕ}
    (p : ι → ℝ) (ρ : ι → CMatrix n) (hp₀ : ∀ i, 0 ≤ p i)
    (hp : ∑ i, p i = 1) (hρ : ∀ i, IsDensity (ρ i)) :
    IsDensity (∑ i, p i • ρ i) := by
  refine ⟨Matrix.posSemidef_sum Finset.univ ?_, ?_⟩
  · intro i _
    exact (hρ i).1.smul (hp₀ i)
  · rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_smul, (hρ _).2, Complex.real_smul, mul_one]
    exact_mod_cast hp

/-- Entropy concavity when the mean has full rank, obtained from nonnegativity
of each relative entropy against the mean. -/
theorem entropy_concave_of_fullRank {ι : Type} [Fintype ι] {n : ℕ}
    (p : ι → ℝ) (ρ : ι → CMatrix n) (hp₀ : ∀ i, 0 ≤ p i)
    (hp : ∑ i, p i = 1) (hρ : ∀ i, IsDensity (ρ i))
    (hmean : IsFullRankDensity (∑ i, p i • ρ i)) :
    (∑ i, p i * vonNeumannEntropy (ρ i)) ≤
      vonNeumannEntropy (∑ i, p i • ρ i) := by
  have hnonneg : 0 ≤ ∑ i, p i * quantumRelativeEntropy (ρ i) (∑ i, p i • ρ i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp₀ i)
      (quantumRelativeEntropy_nonneg (hρ i) hmean)
  rw [quantumRelativeEntropy_mixture_identity p ρ _ hρ hmean hp rfl] at hnonneg
  linarith

/-- The depolarizing regularization used to remove full-rank hypotheses. -/
noncomputable def regularizeState {n : ℕ} (δ : ℝ) (ρ : CMatrix n) : CMatrix n :=
  (1 - δ) • ρ + δ • maximallyMixed n

@[simp] theorem regularizeState_zero {n : ℕ} (ρ : CMatrix n) :
    regularizeState 0 ρ = ρ := by
  simp [regularizeState]

/-- Regularization by a maximally mixed state preserves density for `0 ≤ δ ≤ 1`. -/
theorem isDensity_regularizeState {n : ℕ} {δ : ℝ} {ρ : CMatrix n}
    (hρ : IsDensity ρ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    IsDensity (regularizeState δ ρ) := by
  have hn : 0 < n := hρ.pos_dimension
  have hπ : IsDensity (maximallyMixed n) := isDensity_maximallyMixed hn
  refine ⟨?_, ?_⟩
  · exact (hρ.1.smul (sub_nonneg.mpr hδ₁)).add (hπ.1.smul hδ₀)
  · simp only [regularizeState, Matrix.trace_add, Matrix.trace_smul, hρ.2, hπ.2,
      Complex.real_smul, mul_one]
    exact_mod_cast (show (1 - δ) + δ = (1 : ℝ) by ring)

/-- A positive depolarizing weight makes the regularized state full rank. -/
theorem isFullRankDensity_regularizeState {n : ℕ} {δ : ℝ} {ρ : CMatrix n}
    (hn : 0 < n) (hρ : IsDensity ρ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    IsFullRankDensity (regularizeState δ ρ) := by
  refine ⟨isDensity_regularizeState hρ hδ₀.le hδ₁, ?_⟩
  exact Matrix.PosDef.posSemidef_add (hρ.1.smul (sub_nonneg.mpr hδ₁))
    ((isFullRankDensity_maximallyMixed hn).2.smul hδ₀)

/-- Regularization commutes with finite real linear mixtures. -/
theorem regularizeState_sum {ι : Type} [Fintype ι] {n : ℕ}
    (p : ι → ℝ) (ρ : ι → CMatrix n) (hp : ∑ i, p i = 1) (δ : ℝ) :
    (∑ i, p i • regularizeState δ (ρ i)) =
      regularizeState δ (∑ i, p i • ρ i) := by
  simp only [regularizeState, smul_add, smul_smul, Finset.sum_add_distrib]
  calc
    _ = (1 - δ) • (∑ i, p i • ρ i) + (∑ i, p i) • (δ • maximallyMixed n) := by
      congr 1
      · rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        module
      · rw [Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro i _
        module
    _ = _ := by rw [hp]; module

/-- Finite-mixture concavity of von Neumann entropy.  The proof regularizes every
input by `(1 - δ)ρ + δπₙ`, applies the full-rank identity, and lets `δ` tend to zero. -/
theorem entropy_concave {ι : Type} [Fintype ι] {n : ℕ}
    (p : ι → ℝ) (ρ : ι → CMatrix n) (hp₀ : ∀ i, 0 ≤ p i)
    (hp : ∑ i, p i = 1) (hρ : ∀ i, IsDensity (ρ i)) :
    (∑ i, p i * vonNeumannEntropy (ρ i)) ≤
      vonNeumannEntropy (∑ i, p i • ρ i) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hι => simp at hp
  | inr hι =>
      let i₀ : ι := Classical.choice hι
      have hn : 0 < n := (hρ i₀).pos_dimension
      let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
      have hδlim : Tendsto δ atTop (𝓝 0) := by
        exact tendsto_one_div_add_atTop_nhds_zero_nat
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
      have hmean : IsDensity (∑ i, p i • ρ i) := isDensity_mixture p ρ hp₀ hp hρ
      have hsum_lim : Tendsto
          (fun k => ∑ i, p i * vonNeumannEntropy (regularizeState (δ k) (ρ i))) atTop
          (𝓝 (∑ i, p i * vonNeumannEntropy (ρ i))) := by
        exact tendsto_finsetSum Finset.univ fun i _ =>
          (hentropy_tendsto (ρ i) (hρ i)).const_mul (p i)
      have hmean_lim : Tendsto
          (fun k => vonNeumannEntropy (∑ i, p i • regularizeState (δ k) (ρ i))) atTop
          (𝓝 (vonNeumannEntropy (∑ i, p i • ρ i))) := by
        simp_rw [regularizeState_sum p ρ hp]
        exact hentropy_tendsto _ hmean
      apply le_of_tendsto_of_tendsto' hsum_lim hmean_lim
      intro k
      apply entropy_concave_of_fullRank p (fun i => regularizeState (δ k) (ρ i))
        hp₀ hp (fun i => isDensity_regularizeState (hρ i) (hδpos k).le (hδle k))
      rw [regularizeState_sum p ρ hp]
      exact isFullRankDensity_regularizeState hn hmean (hδpos k) (hδle k)

end

end Tensorization
