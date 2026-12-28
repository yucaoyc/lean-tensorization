module

public import Tensorization.RelativeEntropy.FKM.Tube
public import Tensorization.Analysis.Fannes

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.FKM

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace
  _root_.Matrix ComplexOrder Matrix.Norms.L2Operator Topology
open Tensorization Tensorization.HaarGaussian Tensorization.WishartLaw

noncomputable section

set_option maxHeartbeats 1000000

/-- Compatibility name for Lemma 11's tube constant. -/
abbrev tubeBeta := lemma11Beta

/-- Compatibility name for its limiting value. -/
abbrev tubeBetaLimit := lemma11BetaLimit

/-- Exact limit of Lemma 11's tube constant. -/
theorem tendsto_tubeBeta (d : ℕ) :
    Tendsto (tubeBeta d) atTop (𝓝 (tubeBetaLimit d)) :=
  tendsto_lemma11Beta d

/-- Positivity of the limiting Lemma 11's tube constant for `d ≥ 8`, using the
sharper positivity theorem available for every `d ≥ 5`. -/
theorem tubeBetaLimit_pos {d : ℕ} (hd : 8 ≤ d) : 0 < tubeBetaLimit d :=
  lemma11BetaLimit_pos (by omega)

/-- A uniform positive lower bound on Lemma 11's tube constant eventually in
`n`, with the explicit choice `β∞ / 2`. -/
theorem eventually_tubeBeta_lower {d : ℕ} (hd : 8 ≤ d) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ᶠ n in atTop, b₀ ≤ tubeBeta d n := by
  let b₀ := tubeBetaLimit d / 2
  have hpos : 0 < tubeBetaLimit d := tubeBetaLimit_pos hd
  have hb₀ : 0 < b₀ := by dsimp [b₀]; positivity
  refine ⟨b₀, hb₀, ?_⟩
  have hlt : b₀ < tubeBetaLimit d := by dsimp [b₀]; linarith
  exact (tendsto_order.mp (tendsto_tubeBeta d)).1 _ hlt |>.mono fun _ => le_of_lt

/-- Limit of FKM's typicality exponent `α`. -/
theorem tendsto_typicalityAlpha (b : ℝ) (d : ℕ) :
    Tendsto (fun n : ℕ => typicalityAlpha b n d) atTop
      (𝓝 (b ^ 2 / 3 - 1)) := by
  have hdiv : Tendsto (fun n : ℕ => (d : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)
  have hone : Tendsto (fun n : ℕ => 1 - (d : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  have h := (hone.const_mul (b ^ 2 / 3)).sub_const 1
  have heq : (fun n : ℕ => b ^ 2 / 3 * (1 - (d : ℝ) / (n : ℝ)) - 1) =ᶠ[atTop]
      (fun n : ℕ => typicalityAlpha b n d) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    rw [typicalityAlpha]
    field_simp [hnR]
  simpa using h.congr' heq

/-- The explicit envelope appearing in the typicality bound. -/
def typicalityDelta (b : ℝ) (D n : ℕ) : ℝ :=
  2 * (D + 1) / (Nat.factorial D : ℝ) *
    Real.exp (-typicalityAlpha b n (D + 1) * ((D + 1 : ℕ) : ℝ) ^ 2 * Real.log n)

/-- The typicality envelope tends to zero whenever `b > √3`. -/
theorem tendsto_typicalityDelta {b : ℝ} (hb : Real.sqrt 3 < b) (D : ℕ) :
    Tendsto (typicalityDelta b D) atTop (𝓝 0) := by
  let d := D + 1
  let L := b ^ 2 / 3 - 1
  have hb0 : 0 ≤ b := (Real.sqrt_nonneg 3).trans hb.le
  have hb2 : 3 < b ^ 2 := by
    have hs := (sq_lt_sq₀ (Real.sqrt_nonneg 3) hb0).mpr hb
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hs
  have hL : 0 < L := by dsimp [L]; linarith
  let κ := L / 2
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hα := tendsto_typicalityAlpha b d
  have hακ : ∀ᶠ n in atTop, κ ≤ typicalityAlpha b n d := by
    have hlt : κ < L := by dsimp [κ, L]; linarith
    exact (tendsto_order.mp hα).1 _ hlt |>.mono fun _ => le_of_lt
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hcoef : -κ * (d : ℝ) ^ 2 < 0 := by
    have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    have hdsq : 0 < (d : ℝ) ^ 2 := by
      have hdpos : 0 < d := by dsimp [d]; omega
      have : (0 : ℝ) < d := by exact_mod_cast hdpos
      positivity
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hκ) hdsq
  have htop : Tendsto (fun n : ℕ => -κ * (d : ℝ) ^ 2 * Real.log n) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg hcoef).mpr hlog
  have hcomp : (fun n : ℕ => -typicalityAlpha b n d * (d : ℝ) ^ 2 * Real.log n) ≤ᶠ[atTop]
      (fun n : ℕ => -κ * (d : ℝ) ^ 2 * Real.log n) := by
    filter_upwards [hακ, eventually_ge_atTop 1] with n hn hn1
    have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1R
    have hsquare : κ * (d : ℝ) ^ 2 ≤ typicalityAlpha b n d * (d : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hn (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right hsquare hlog0
    nlinarith
  have hexponent : Tendsto (fun n : ℕ =>
      -typicalityAlpha b n d * (d : ℝ) ^ 2 * Real.log n) atTop atBot :=
    tendsto_atBot_mono' atTop hcomp htop
  have hexp := Real.tendsto_exp_atBot.comp hexponent
  have hconst := hexp.const_mul (2 * (D + 1) / (Nat.factorial D : ℝ))
  change Tendsto (fun n => typicalityDelta b D n) atTop (𝓝 0)
  simpa only [typicalityDelta, d, Nat.cast_add, Nat.cast_one, mul_zero,
    Function.comp_def] using hconst

/-- Eventual nonnegativity and the `1/2` bound used by the comparison. -/
theorem eventually_typicalityDelta_half {b : ℝ} (hb : Real.sqrt 3 < b) (D : ℕ) :
    ∀ᶠ n in atTop, 0 ≤ typicalityDelta b D n ∧ typicalityDelta b D n ≤ 1 / 2 := by
  have hlt : ∀ᶠ n in atTop, typicalityDelta b D n < 1 / 2 :=
    (tendsto_order.mp (tendsto_typicalityDelta hb D)).2 _ (by norm_num)
  filter_upwards [hlt] with n hn
  have hpos : 0 < typicalityDelta b D n := by
    dsimp [typicalityDelta]
    positivity
  exact ⟨hpos.le, hn.le⟩

/-- FKM's parameter threshold from §4.5. -/
def fkmHMin (γ : ℝ) : ℝ :=
  (2 * Real.exp 2 - γ) / ((1 - γ) * f (1 - γ))

/-- The low-entropy segment parameter has `0 < f(1-γ) < 1`. -/
theorem f_one_sub_pos_lt_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < f (1 - γ) ∧ f (1 - γ) < 1 := by
  have hx0 : 0 < 1 - γ := by linarith
  have hx1 : 1 - γ < 1 := by linarith
  have hlog : Real.log (1 - γ) < 0 := Real.log_neg hx0 hx1
  have hmul : (1 - γ) * Real.log (1 - γ) < 0 := mul_neg_of_pos_of_neg hx0 hlog
  refine ⟨f_pos_of_ne_one hx0.le (by linarith), ?_⟩
  dsimp [f]
  nlinarith

/-- The two scalar consequences of `h > h_min`: feasibility away from `2e²`,
and the strict exponential-rate gap. -/
theorem fkmHMin_spec {γ h : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hh : fkmHMin γ < h) :
    0 < h ∧ 2 * Real.exp 2 < h * f (1 - γ) ∧
      0 < Real.log (h * f (1 - γ) - 1) - Real.log (2 * Real.exp 2 - 1) +
        Real.log (1 - γ) := by
  let C := 2 * Real.exp 2 - 1
  let a := 1 - γ
  let F0 := f a
  let A := h * F0
  have he : 1 < Real.exp 2 := by
    simp
  have hC : 0 < C := by dsimp [C]; linarith
  have ha : 0 < a := by dsimp [a]; linarith
  have hF : 0 < F0 := by dsimp [F0, a]; exact (f_one_sub_pos_lt_one hγ0 hγ1).1
  have hF0ne : f (1 - γ) ≠ 0 := (f_one_sub_pos_lt_one hγ0 hγ1).1.ne'
  have hnum : 0 < 2 * Real.exp 2 - γ := by linarith
  have hmin : 0 < fkmHMin γ := by
    dsimp [fkmHMin]
    exact div_pos hnum (mul_pos ha hF)
  have hhpos : 0 < h := hmin.trans hh
  have hid : fkmHMin γ * F0 = (2 * Real.exp 2 - γ) / a := by
    dsimp [fkmHMin, F0, a]
    field_simp [hF.ne', ha.ne']
  have hmul := mul_lt_mul_of_pos_right hh hF
  rw [hid] at hmul
  have hA0 : 2 * Real.exp 2 < (2 * Real.exp 2 - γ) / a := by
    have hid2 : (2 * Real.exp 2 - γ) / a - 2 * Real.exp 2 = γ * C / a := by
      dsimp [C, a]
      field_simp [ha.ne']
      ring
    have hpos : 0 < γ * C / a := div_pos (mul_pos hγ0 hC) ha
    linarith
  have hA : 2 * Real.exp 2 < A := hA0.trans hmul
  have hA0minus : (2 * Real.exp 2 - γ) / a - 1 = C / a := by
    dsimp [C, a]
    field_simp [ha.ne']
    ring
  have hCa : C / a < A - 1 := by
    rw [← hA0minus]
    linarith
  have hratio : 1 / a < (A - 1) / C := by
    apply (div_lt_div_iff₀ ha hC).mpr
    have hmulA := (div_lt_iff₀ ha).mp hCa
    simpa using hmulA
  have hlog := Real.log_lt_log (by positivity : 0 < 1 / a) hratio
  have hA1 : A - 1 ≠ 0 := by dsimp [A] at hA ⊢; linarith
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) ha.ne',
    Real.log_div hA1 hC.ne'] at hlog
  simp only [Real.log_one, zero_sub] at hlog
  refine ⟨hhpos, ?_, ?_⟩
  · exact hA
  · dsimp [A, C, a] at hlog ⊢
    linarith

/-- The uniform Fannes error envelope associated with the tube scale. -/
def fkmUpperEta (d : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  fkmEta d (fkmTubeScale d t n)

/-- The scalar feasibility parameter used in the upper probability bound. -/
def fkmUpperX (γ h t : ℝ) (d n : ℕ) : ℝ :=
  h * f (1 - γ) - fkmUpperEta d t n

/-- The logarithmic lower bound supplied by FKM Lemma 13. -/
def fkmUpperL (γ h t : ℝ) (d n : ℕ) : ℝ :=
  Real.log (fkmUpperX γ h t d n - 1) - Real.log (2 * Real.exp 2 - 1)

theorem tendsto_fkmUpperEta (d : ℕ) (t : ℝ) :
    Tendsto (fkmUpperEta d t) atTop (𝓝 0) := by
  exact tendsto_fkmEta (tendsto_fkmTubeScale d t)

theorem tendsto_fkmUpperX (γ h t : ℝ) (d : ℕ) :
    Tendsto (fkmUpperX γ h t d) atTop (𝓝 (h * f (1 - γ))) := by
  have ht := (tendsto_const_nhds (x := h * f (1 - γ))).sub (tendsto_fkmUpperEta d t)
  change Tendsto (fun n => fkmUpperX γ h t d n) atTop (𝓝 (h * f (1 - γ)))
  simpa only [fkmUpperX, sub_zero] using ht

theorem tendsto_fkmUpperL {γ h t : ℝ} (d : ℕ)
    (hA : 1 < h * f (1 - γ)) :
    Tendsto (fkmUpperL γ h t d) atTop
      (𝓝 (Real.log (h * f (1 - γ) - 1) - Real.log (2 * Real.exp 2 - 1))) := by
  have hx := (tendsto_fkmUpperX γ h t d).sub_const 1
  have hlog := (Real.continuousAt_log (by linarith : h * f (1 - γ) - 1 ≠ 0)).tendsto.comp hx
  have ht := hlog.sub_const (Real.log (2 * Real.exp 2 - 1))
  change Tendsto (fun n => fkmUpperL γ h t d n) atTop
    (𝓝 (Real.log (h * f (1 - γ) - 1) - Real.log (2 * Real.exp 2 - 1)))
  simpa only [fkmUpperL, fkmUpperX, Function.comp_def] using ht

end

end Tensorization.FKM
