module

public import Tensorization.RelativeEntropy.Asymptotics

import Mathlib.Tactic

@[expose] public section

namespace Tensorization

noncomputable section

namespace RelativeEntropy

/-- The embedded maximally entangled state gives the global lower bound
`β*C/(log N + L)` at `ε = exp (-L)`. Both ratio-set boundedness and the exact
positive input denominator are proved before applying `le_csSup`. -/
theorem beta_mul_C_div_le_klStateSDPI_tensor (h : HastingsWitness) {L : ℝ}
    (hL : 0 < L) :
    beta h * C h / (Real.log h.N + L) ≤
      klStateSDPI
        ((augmentedChannel h.data.channel h.N_pos).tensor
          (augmentedChannel h.data.channel h.N_pos).conjugate)
        (tensorMatrix (sigmaHat h.N (Real.exp (-L))) (sigmaHat h.N (Real.exp (-L)))) := by
  let A := augmentedChannel h.data.channel h.N_pos
  let σ := sigmaHat h.N (Real.exp (-L))
  have hε0 : 0 < Real.exp (-L) := Real.exp_pos _
  have hε1 : Real.exp (-L) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hL)
  have hinv : 1 / Real.exp (-L) = Real.exp L := by
    rw [Real.exp_neg]
    simp
  have hlog : Real.log (1 / Real.exp (-L)) = L := by rw [hinv, Real.log_exp]
  have hlogN : 0 ≤ Real.log (h.N : ℝ) := Real.log_nonneg (by exact_mod_cast h.N_pos)
  have hden : 0 < Real.log (h.N : ℝ) + L := add_pos_of_nonneg_of_pos hlogN hL
  have hden2 : 0 < 2 * Real.log (h.N : ℝ) + 2 * L := by nlinarith
  have hσ : IsFullRankDensity σ := isFullRankDensity_sigmaHat h.N_pos hε0 hε1
  have hσσ : IsFullRankDensity (tensorMatrix σ σ) := tensorMatrix_isFullRankDensity hσ hσ
  have hAσ : (A.tensor A.conjugate).apply (tensorMatrix σ σ) =
      tensorMatrix (maximallyMixed h.N) (maximallyMixed h.N) := by
    simpa only [A, σ] using augmentedChannel_tensor_apply_tensor_sigmaHat
      h.data.channel h.N_pos (Real.exp (-L)) h.channel_maximallyMixed
  have hAσfull : IsFullRankDensity ((A.tensor A.conjugate).apply (tensorMatrix σ σ)) := by
    rw [hAσ]
    exact tensorMatrix_isFullRankDensity
      (isFullRankDensity_maximallyMixed h.N_pos) (isFullRankDensity_maximallyMixed h.N_pos)
  have hbdd : BddAbove (klRatioSet (A.tensor A.conjugate) (tensorMatrix σ σ)) :=
    kl_ratioSet_bddAbove (A.tensor A.conjugate) hσσ hAσfull
  have hne : psiHat h.N ≠ tensorMatrix σ σ := by
    apply psiHat_ne_tensor_sigmaHat h.N_pos hε0
    simpa only [σ, hlog] using hden2
  have hnum : quantumRelativeEntropy ((A.tensor A.conjugate).apply (psiHat h.N))
      ((A.tensor A.conjugate).apply (tensorMatrix σ σ)) = Djoint h := by
    rw [show (A.tensor A.conjugate).apply (psiHat h.N) =
      (h.data.channel.tensor h.data.channel.conjugate).apply (maximallyEntangled h.N) by
        simpa only [A] using augmentedChannel_tensor_apply_psiHat h.data.channel h.N_pos,
      hAσ]
    rfl
  have hinput : quantumRelativeEntropy (psiHat h.N) (tensorMatrix σ σ) =
      2 * Real.log (h.N : ℝ) + 2 * L := by
    simpa only [σ, hlog] using quantumRelativeEntropy_psiHat h.N_pos hε0
  have hbeta : Djoint h = beta h * (2 * C h) := by
    rw [beta_eq]
    exact (div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (C_pos h).ne')).symm
  change beta h * C h / (Real.log h.N + L) ≤
    klStateSDPI (A.tensor A.conjugate) (tensorMatrix σ σ)
  rw [klStateSDPI_eq_sSup]
  apply le_csSup hbdd
  refine ⟨psiHat h.N, isDensity_psiHat h.N_pos, hne, ?_⟩
  rw [hnum, hinput, hbeta]
  field_simp [hden.ne', hden2.ne']

/-- The strict quotient comparison follows from `(β-q)*L > q*log N`.
All denominator positivity side conditions are explicit. -/
theorem q_mul_C_div_lt_beta_mul_C_div (h : HastingsWitness) {L : ℝ}
    (hL : 0 < L) (hstrict : q h * Real.log h.N < (beta h - q h) * L) :
    q h * C h / L < beta h * C h / (Real.log h.N + L) := by
  have hlogN : 0 ≤ Real.log (h.N : ℝ) := Real.log_nonneg (by exact_mod_cast h.N_pos)
  have hden : 0 < Real.log (h.N : ℝ) + L := add_pos_of_nonneg_of_pos hlogN hL
  apply (div_lt_div_iff₀ hL hden).2
  have hmul := mul_lt_mul_of_pos_left hstrict (C_pos h)
  nlinarith

/-- Epsilon-explicit constructed counterexample from one Hastings witness.
The local coefficient may be zero; the strict comparison is obtained by the
chain `η_global ≥ β*C/(log N+L) > q*C/L ≥ η_local`. -/
theorem exists_epsilon_counterexample (h : HastingsWitness) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      let A := augmentedChannel h.data.channel h.N_pos
      let σ := sigmaHat h.N ε
      IsFullRankDensity σ ∧
        klStateSDPI (A.tensor A.conjugate) (tensorMatrix σ σ) > klStateSDPI A σ ∧
        klStateSDPI A σ = klStateSDPI A.conjugate σ := by
  obtain ⟨L, hL, hsmall, hlarge, hstrict⟩ :=
    exists_log_threshold h.N (C_pos h) (one_lt_q h) (q_lt_beta h)
  have hε0 : 0 < Real.exp (-L) := Real.exp_pos _
  have hε1 : Real.exp (-L) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hL)
  refine ⟨Real.exp (-L), ⟨hε0, hε1⟩, ?_⟩
  let A := augmentedChannel h.data.channel h.N_pos
  let σ := sigmaHat h.N (Real.exp (-L))
  have hσ : IsFullRankDensity σ := isFullRankDensity_sigmaHat h.N_pos hε0 hε1
  have hlocal : klStateSDPI A σ ≤ q h * C h / L :=
    klStateSDPI_exp_neg_le h hL hsmall hlarge
  have hglobal : beta h * C h / (Real.log h.N + L) ≤
      klStateSDPI (A.tensor A.conjugate) (tensorMatrix σ σ) :=
    beta_mul_C_div_le_klStateSDPI_tensor h hL
  have hquot : q h * C h / L < beta h * C h / (Real.log h.N + L) :=
    q_mul_C_div_lt_beta_mul_C_div h hL hstrict
  have hgt : klStateSDPI (A.tensor A.conjugate) (tensorMatrix σ σ) > klStateSDPI A σ :=
    lt_of_le_of_lt hlocal (hquot.trans_le hglobal)
  exact ⟨hσ, hgt, klStateSDPI_augmented_conjugate h.data.channel h.N_pos (Real.exp (-L))⟩

/-- The exact existential proposition `prop::kl` in arXiv:2608.13204: two channels
from `N+1` to `N`, one full-rank reference state, strict two-copy inequality, and
equality of the one-copy coefficients. -/
def PropKL : Prop :=
  ∃ (N : ℕ) (E Ebar : QuantumChannel (N + 1) N) (σ : CMatrix (N + 1)),
    IsFullRankDensity σ ∧
    klStateSDPI (E.tensor Ebar) (tensorMatrix σ σ) > klStateSDPI E σ ∧
    klStateSDPI E σ = klStateSDPI Ebar σ

/-- Witness-parameterized form of `prop::kl`. The internally proved Hastings
existence theorem is used separately to obtain the closed target below. -/
theorem prop_kl_of_hastings (h : HastingsWitness) : PropKL := by
  obtain ⟨ε, hε, hσ, hstrict, heq⟩ := exists_epsilon_counterexample h
  exact ⟨h.N, augmentedChannel h.data.channel h.N_pos,
    (augmentedChannel h.data.channel h.N_pos).conjugate, sigmaHat h.N ε,
    hσ, hstrict, heq⟩

/-- Closed form of arXiv:2608.13204 `prop::kl`, using
the internally proved Hastings minimum-output-entropy nonadditivity theorem. -/
theorem prop_kl : PropKL :=
  Tensorization.External.Hastings.hastings_nonadditivity.elim prop_kl_of_hastings

end RelativeEntropy

end

end Tensorization
