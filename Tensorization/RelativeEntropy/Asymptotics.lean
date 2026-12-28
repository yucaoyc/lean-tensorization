module

public import Tensorization.RelativeEntropy.LocalBounds
public import Tensorization.RelativeEntropy.HastingsConsequences

import Mathlib.Tactic

@[expose] public section

namespace Tensorization

noncomputable section

open Filter
open scoped Topology

namespace RelativeEntropy

/-- Explicit eventual logarithmic thresholds for the final comparison in the proof
of `prop::kl` in arXiv:2608.13204. The only analytic input about growth is
Mathlib's `Real.isLittleO_log_id_atTop`; the remaining bounds are linear growth. -/
theorem eventually_log_threshold (N : ℕ) {C β q : ℝ}
    (hC : 0 < C) (hq : 1 < q) (hqβ : q < β) :
    ∀ᶠ L : ℝ in atTop,
      0 < L ∧
      2 * Real.log 2 * (N : ℝ) ≤ q * C * L ∧
      L ≤ q * (L - 1 - 2 * Real.log L) ∧
      q * Real.log N < (β - q) * L := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hδ : 0 < q - 1 := sub_pos.mpr hq
  have hβq : 0 < β - q := sub_pos.mpr hqβ
  have hc : 0 < (q - 1) / (4 * q) := div_pos hδ (by positivity)
  have hlog := Real.isLittleO_log_id_atTop.bound hc
  have hloglin : ∀ᶠ L : ℝ in atTop,
      2 * q * Real.log L ≤ (q - 1) / 2 * L := by
    filter_upwards [hlog, eventually_gt_atTop (1 : ℝ)] with L hlog hL
    have hL0 : 0 ≤ L := zero_le_one.trans hL.le
    rw [Real.norm_of_nonneg (Real.log_nonneg hL.le)] at hlog
    change Real.log L ≤ (q - 1) / (4 * q) * ‖L‖ at hlog
    rw [Real.norm_of_nonneg hL0] at hlog
    calc
      2 * q * Real.log L ≤ 2 * q * ((q - 1) / (4 * q) * L) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (q - 1) / 2 * L := by
        field_simp [hq0.ne'] ; ring
  have hsmall : Tendsto (fun L : ℝ => q * C * L) atTop atTop := by
    simpa only [id_eq] using tendsto_id.const_mul_atTop (mul_pos hq0 hC)
  have hlinear : Tendsto (fun L : ℝ => (q - 1) / 2 * L) atTop atTop := by
    simpa only [id_eq] using tendsto_id.const_mul_atTop (half_pos hδ)
  have hstrict : Tendsto (fun L : ℝ => (β - q) * L) atTop atTop := by
    simpa only [id_eq] using tendsto_id.const_mul_atTop hβq
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hsmall.eventually_ge_atTop (2 * Real.log 2 * (N : ℝ)), hloglin,
    hlinear.eventually_ge_atTop q, hstrict.eventually_gt_atTop (q * Real.log N)] with
      L hL hsmall hlog hlin hstrict
  exact ⟨hL, hsmall, by nlinarith, hstrict⟩

/-- A concrete threshold exists for every positive `C` and `1 < q < β`. -/
theorem exists_log_threshold (N : ℕ) {C β q : ℝ}
    (hC : 0 < C) (hq : 1 < q) (hqβ : q < β) :
    ∃ L : ℝ,
      0 < L ∧
      2 * Real.log 2 * (N : ℝ) ≤ q * C * L ∧
      L ≤ q * (L - 1 - 2 * Real.log L) ∧
      q * Real.log N < (β - q) * L :=
  (eventually_log_threshold N hC hq hqβ).exists

/-- At `ε = exp (-L)`, the original augmented local coefficient is at most
`q*C/L`. The proof uses the exact denominator and never divides by the local
coefficient, so the case in which that coefficient is zero is included. -/
theorem klStateSDPI_exp_neg_le (h : HastingsWitness) {L : ℝ}
    (hL : 0 < L)
    (hsmall : 2 * Real.log 2 * (h.N : ℝ) ≤ q h * C h * L)
    (hlarge : L ≤ q h * (L - 1 - 2 * Real.log L)) :
    klStateSDPI (augmentedChannel h.data.channel h.N_pos)
      (sigmaHat h.N (Real.exp (-L))) ≤ q h * C h / L := by
  have hq0 : 0 < q h := zero_lt_one.trans (one_lt_q h)
  have hM : 0 < L - 1 - 2 * Real.log L := by
    have hqM : 0 < q h * (L - 1 - 2 * Real.log L) := hL.trans_le hlarge
    exact pos_of_mul_pos_right hqM hq0.le
  have hε0 : 0 < Real.exp (-L) := Real.exp_pos _
  have hε1 : Real.exp (-L) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hL)
  have hinv : 1 / Real.exp (-L) = Real.exp L := by
    rw [Real.exp_neg]
    simp
  have hlog : Real.log (1 / Real.exp (-L)) = L := by
    rw [hinv, Real.log_exp]
  have hmax := klStateSDPI_le_max_local_bound h hε0 hε1 (by simpa only [hlog] using hM)
  rw [hlog] at hmax
  apply hmax.trans
  apply max_le
  · rw [div_le_iff₀ (sq_pos_of_pos hL)]
    calc
      2 * Real.log 2 * (h.N : ℝ) ≤ q h * C h * L := hsmall
      _ = (q h * C h / L) * L ^ 2 := by
        field_simp [hL.ne']
  · apply (div_le_div_iff₀ hM hL).2
    have hmul := mul_le_mul_of_nonneg_left hlarge (C_pos h).le
    nlinarith

/-- Eventual-at-zero form of the paper's logarithmic local bound, using the
actual right-hand neighborhood filter and `log (1/ε) → atTop`. -/
theorem eventually_klStateSDPI_le_log (h : HastingsWitness) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 < ε ∧ ε < 1 ∧
      klStateSDPI (augmentedChannel h.data.channel h.N_pos) (sigmaHat h.N ε) ≤
        q h * C h / Real.log (1 / ε) := by
  have htend : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Function.comp_def] using
      Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hthreshold := htend.eventually
    (eventually_log_threshold h.N (C_pos h) (one_lt_q h) (q_lt_beta h))
  have hε1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono inf_le_left
  filter_upwards [hthreshold, self_mem_nhdsWithin, hε1] with ε hthreshold hε0 hε1
  rcases hthreshold with ⟨hL, hsmall, hlarge, -⟩
  have hexp : Real.exp (-Real.log (1 / ε)) = ε := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε0]
  have hbound := klStateSDPI_exp_neg_le h hL hsmall hlarge
  rw [hexp] at hbound
  exact ⟨hε0, hε1, hbound⟩

end RelativeEntropy

end

end Tensorization
