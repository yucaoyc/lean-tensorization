module

public import Tensorization.Analysis.Fannes

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.FKM

open Filter Set
open scoped BigOperators Topology

noncomputable section

/-- The eventual exponential comparison used in FKM's probability comparison.  The fixed
logarithmic term is dominated by the positive linear rate, while the eventual
lower bound on `L` only makes the negative exponent smaller. -/
theorem eventually_fkm_upper_lt {d D : ℕ} {L : ℕ → ℝ} {γ b₀ L₀ : ℝ}
    (_hγ0 : 0 < γ) (hγ1 : γ < 1) (hb₀ : 0 < b₀) (_hL₀ : 0 < L₀)
    (hgap : 0 < L₀ + Real.log (1 - γ))
    (hL : ∀ᶠ n in atTop, L₀ ≤ L n) :
    ∀ᶠ n in atTop, d < n ∧
      Real.exp ((d : ℝ) ^ 2 * Real.log n - ((n - d : ℕ) : ℝ) * L n) /
          (Nat.factorial D : ℝ) <
        b₀ * (1 - γ) ^ (n - 1) / 2 := by
  have hr : 0 < 1 - γ := sub_pos.mpr hγ1
  have hb : 0 < b₀ / 2 := div_pos hb₀ (by norm_num)
  have hfac : (0 : ℝ) < Nat.factorial D := by
    exact_mod_cast Nat.factorial_pos D
  let C : ℝ := (d : ℝ) * L₀ + Real.log (1 - γ) -
    Real.log (Nat.factorial D : ℝ) - Real.log (b₀ / 2)
  have hreal : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [id_eq] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hnat : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    hreal.comp tendsto_natCast_atTop_atTop
  have hscaled : Tendsto
      (fun n : ℕ => (d : ℝ) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)))
      atTop (𝓝 0) := by
    simpa using hnat.const_mul ((d : ℝ) ^ 2)
  have hconst : Tendsto (fun _ : ℕ => L₀ + Real.log (1 - γ)) atTop
      (𝓝 (L₀ + Real.log (1 - γ))) := tendsto_const_nhds
  have hC : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C
  have hgrowth : Tendsto
      (fun n : ℕ => (d : ℝ) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) -
        (L₀ + Real.log (1 - γ)) + C / (n : ℝ))
      atTop (𝓝 (-(L₀ + Real.log (1 - γ)))) := by
    simpa using (hscaled.sub hconst).add hC
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (d : ℝ) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) -
        (L₀ + Real.log (1 - γ)) + C / (n : ℝ) < 0 :=
    (tendsto_order.mp hgrowth).2 0 (neg_lt_zero.mpr hgap)
  filter_upwards [eventually_gt_atTop d, hL, hsmall] with n hnd hnL hn
  have hn0 : 0 < n := by omega
  have hn1 : 1 ≤ n := hn0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hqmul :
      ((d : ℝ) ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) -
          (L₀ + Real.log (1 - γ)) + C / (n : ℝ)) * (n : ℝ) =
        (d : ℝ) ^ 2 * Real.log n - (L₀ + Real.log (1 - γ)) * n + C := by
    field_simp [hnR.ne']
  have hE : (d : ℝ) ^ 2 * Real.log n -
      (L₀ + Real.log (1 - γ)) * n + C < 0 := by
    have hmul := mul_lt_mul_of_pos_right hn hnR
    rw [hqmul, zero_mul] at hmul
    exact hmul
  have hsub : (((n - d : ℕ) : ℝ)) = (n : ℝ) - (d : ℝ) :=
    Nat.cast_sub hnd.le
  have hone : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
    simpa using (Nat.cast_sub hn1 : (((n - 1 : ℕ) : ℝ)) =
      (n : ℝ) - ((1 : ℕ) : ℝ))
  have hmul : ((n - d : ℕ) : ℝ) * L₀ ≤ ((n - d : ℕ) : ℝ) * L n :=
    mul_le_mul_of_nonneg_left hnL (by positivity)
  have hexponent :
      (d : ℝ) ^ 2 * Real.log n - ((n - d : ℕ) : ℝ) * L n -
          Real.log (Nat.factorial D : ℝ) <
        Real.log (b₀ / 2) + ((n - 1 : ℕ) : ℝ) * Real.log (1 - γ) := by
    rw [hsub, hone]
    rw [hsub] at hmul
    dsimp [C] at hE
    nlinarith
  refine ⟨hnd, ?_⟩
  calc
    Real.exp ((d : ℝ) ^ 2 * Real.log n - ((n - d : ℕ) : ℝ) * L n) /
          (Nat.factorial D : ℝ) =
        Real.exp ((d : ℝ) ^ 2 * Real.log n - ((n - d : ℕ) : ℝ) * L n -
          Real.log (Nat.factorial D : ℝ)) := by
      conv_rhs => rw [Real.exp_sub, Real.exp_log hfac]
    _ < Real.exp (Real.log (b₀ / 2) +
          ((n - 1 : ℕ) : ℝ) * Real.log (1 - γ)) :=
      Real.exp_lt_exp.mpr hexponent
    _ = b₀ * (1 - γ) ^ (n - 1) / 2 := by
      rw [Real.exp_add, Real.exp_log hb, Real.exp_nat_mul, Real.exp_log hr]
      ring

end

end Tensorization.FKM
