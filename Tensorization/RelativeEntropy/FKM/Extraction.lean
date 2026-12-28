module

public import Tensorization.RelativeEntropy.FKM.ProbabilityBounds
public import Tensorization.RelativeEntropy.FKM.Asymptotics
public import Tensorization.RelativeEntropy.FKM.Rate
public import Tensorization.RelativeEntropy.HastingsOutput

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.FKM

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace
  _root_.Matrix ComplexOrder Matrix.Norms.L2Operator Topology
open Tensorization Tensorization.HaarGaussian Tensorization.WishartLaw

noncomputable section

/-- A good random-unitary realization gives the exact strict entangled-output
inequality required by the existing `HastingsWitness` structure. -/
theorem exists_randomUnitaryData_strict_of_badChannels_lt_one {n D : ℕ}
    (hn : 0 < n) {h : ℝ}
    (hμ : randomUnitaryMeasure n D (BadChannels h) < 1)
    (hdim : 2 * h < Real.log (D + 1)) :
    ∃ data : RandomUnitaryData n,
      vonNeumannEntropy
        ((data.channel.tensor data.channel.conjugate).apply (maximallyEntangled n)) <
          2 * minOutputEntropy data.channel := by
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hcomp : 0 < randomUnitaryMeasure n D (BadChannels h)ᶜ := by
    rw [measure_compl (measurableSet_BadChannels hn h) (measure_ne_top _ _), measure_univ]
    exact tsub_pos_of_lt hμ
  obtain ⟨q, hq⟩ := nonempty_of_measure_ne_zero hcomp.ne'
  let data : RandomUnitaryData n := randomDataOf q.1 q.2
  have hgood : Real.log (D + 1) - h / (D + 1) < minOutputEntropy data.channel := by
    exact lt_of_not_ge hq
  refine ⟨data, ?_⟩
  have hout := data.vonNeumannEntropy_entangledOutput_le
  have hD : data.D = D + 1 := rfl
  rw [hD] at hout
  simp only [Nat.cast_add, Nat.cast_one] at hout
  have hdR : (0 : ℝ) < D + 1 := by positivity
  have hdiv : 2 * h / (D + 1) < Real.log (D + 1) / (D + 1) :=
    (div_lt_div_iff_of_pos_right hdR).mpr hdim
  calc
    _ ≤ 2 * Real.log (D + 1) - Real.log (D + 1) / (D + 1) := hout
    _ < 2 * Real.log (D + 1) - 2 * h / (D + 1) := by linarith
    _ = 2 * (Real.log (D + 1) - h / (D + 1)) := by ring
    _ < 2 * minOutputEntropy data.channel := by nlinarith

/-- Fixed FKM parameters used only for existence; no numerical dimension
optimization is involved. -/
def extractionGamma : ℝ := 1 / 2

def extractionH : ℝ := fkmHMin extractionGamma + 1

/-- Thus `D + 1 = ⌈exp(2h)⌉ + 8`. -/
def extractionD : ℕ := Nat.ceil (Real.exp (2 * extractionH)) + 7

theorem extractionGamma_pos : 0 < extractionGamma := by norm_num [extractionGamma]

theorem extractionGamma_lt_one : extractionGamma < 1 := by norm_num [extractionGamma]

theorem extractionH_gt_min : fkmHMin extractionGamma < extractionH := by
  dsimp [extractionH]
  linarith

theorem extractionD_large : 8 ≤ extractionD + 1 := by
  dsimp [extractionD]
  omega

theorem extraction_log_gt : 2 * extractionH < Real.log (extractionD + 1) := by
  have hle : Real.exp (2 * extractionH) ≤ (Nat.ceil (Real.exp (2 * extractionH)) : ℝ) :=
    Nat.le_ceil _
  have hnat : Nat.ceil (Real.exp (2 * extractionH)) < extractionD + 1 := by
    dsimp [extractionD]
    omega
  have hlt : Real.exp (2 * extractionH) < ((extractionD + 1 : ℕ) : ℝ) :=
    hle.trans_lt (by exact_mod_cast hnat)
  have hlog := Real.log_lt_log (Real.exp_pos (2 * extractionH)) hlt
  rw [Real.log_exp] at hlog
  simpa only [Nat.cast_add, Nat.cast_one] using hlog

theorem extraction_objective_lt_dimension_log :
    extractionH * f (1 - extractionGamma) <
      ((extractionD + 1 : ℕ) : ℝ) * Real.log (extractionD + 1) := by
  have hh := (fkmHMin_spec extractionGamma_pos extractionGamma_lt_one extractionH_gt_min).1
  have hF := f_one_sub_pos_lt_one extractionGamma_pos extractionGamma_lt_one
  have hmul := mul_lt_mul_of_pos_left hF.2 hh
  have hA : extractionH * f (1 - extractionGamma) < 2 * extractionH := by
    nlinarith
  have hlog := extraction_log_gt
  have hlog0 : 0 ≤ Real.log (extractionD + 1) := by linarith
  have hd1 : (1 : ℝ) ≤ ((extractionD + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le extractionD))
  have hle : Real.log (extractionD + 1) ≤
      ((extractionD + 1 : ℕ) : ℝ) * Real.log (extractionD + 1) := by
    have h := mul_le_mul_of_nonneg_right hd1 hlog0
    simpa only [Nat.cast_add, Nat.cast_one, one_mul] using h
  exact (hA.trans hlog).trans_le hle

/-- Assemble the probability comparison and extract a strict channel from an
eventual tube bound. The hypothesis uses the same `tubeBeta` as the asymptotic
lower bound. -/
theorem exists_strict_of_eventual_tube {D : ℕ} {γ h : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hh : fkmHMin γ < h)
    (hd : 8 ≤ D + 1) (hdim : 2 * h < Real.log (D + 1))
    (hDlog : h * f (1 - γ) < ((D + 1 : ℕ) : ℝ) * Real.log (D + 1))
    (hD5 : ∀ᶠ n in atTop, ∀ (q : ChannelPoint n D), q ∈ Typical 2 → ∀ χ : CSphere n,
      ENNReal.ofReal (tubeBeta (D + 1) n * (1 - γ) ^ (n - 1)) ≤
        complexSphereMeasure n {θ | randomComplementOutput (q, θ) ∈
          Tube γ 2 6 n (randomComplementOutputFixedInput χ q)}) :
    ∃ N : ℕ, 0 < N ∧ ∃ data : RandomUnitaryData N,
      vonNeumannEntropy
        ((data.channel.tensor data.channel.conjugate).apply (maximallyEntangled N)) <
          2 * minOutputEntropy data.channel := by
  obtain ⟨hhpos, hA, hgap⟩ := fkmHMin_spec hγ0 hγ1 hh
  let A := h * f (1 - γ)
  let L := Real.log (A - 1) - Real.log (2 * Real.exp 2 - 1)
  let m := max 0 (-Real.log (1 - γ))
  let L₀ := (m + L) / 2
  have hC : 0 < 2 * Real.exp 2 - 1 := by
    have he : 1 < Real.exp 2 := by
      simp
    linarith
  have hLpos : 0 < L := by
    have hlt : 2 * Real.exp 2 - 1 < A - 1 := by dsimp [A] at hA ⊢; linarith
    have hlog := Real.log_lt_log hC hlt
    dsimp [L]
    linarith
  have hmL : m < L := by
    have hmneg : -Real.log (1 - γ) < L := by
      dsimp [L, A] at hgap ⊢
      linarith
    exact max_lt hLpos hmneg
  have hL₀pos : 0 < L₀ := by
    have hm0 : 0 ≤ m := le_max_left _ _
    dsimp [L₀]
    linarith
  have hL₀L : L₀ < L := by dsimp [L₀]; linarith
  have hL₀gap : 0 < L₀ + Real.log (1 - γ) := by
    have hm : -Real.log (1 - γ) ≤ m := le_max_right _ _
    dsimp [L₀]
    linarith
  have hA1 : 1 < h * f (1 - γ) := by
    have he := Real.exp_pos 2
    linarith
  have hLt : Tendsto (fkmUpperL γ h 6 (D + 1)) atTop (𝓝 L) := by
    exact tendsto_fkmUpperL (D + 1) hA1
  have hLevent : ∀ᶠ n in atTop, L₀ ≤ fkmUpperL γ h 6 (D + 1) n :=
    (tendsto_order.mp hLt).1 _ hL₀L |>.mono fun _ => le_of_lt
  obtain ⟨b₀, hb₀, hβ⟩ := eventually_tubeBeta_lower hd
  have hRate := eventually_fkm_upper_lt (d := D + 1) (D := D)
    (L := fkmUpperL γ h 6 (D + 1)) (γ := γ) (b₀ := b₀) (L₀ := L₀)
    hγ0 hγ1 hb₀ hL₀pos hL₀gap hLevent
  have hXt := tendsto_fkmUpperX γ h 6 (D + 1)
  have hxLower : ∀ᶠ n in atTop, 2 * Real.exp 2 < fkmUpperX γ h 6 (D + 1) n :=
    (tendsto_order.mp hXt).1 _ hA
  have hxUpper : ∀ᶠ n in atTop,
      fkmUpperX γ h 6 (D + 1) n < ((D + 1 : ℕ) : ℝ) * Real.log (D + 1) :=
    (tendsto_order.mp hXt).2 _ hDlog
  have hscale : ∀ᶠ n in atTop, fkmTubeScale (D + 1) 6 n ≤ 1 / Real.exp 1 :=
    (tendsto_order.mp (tendsto_fkmTubeScale (D + 1) 6)).2 _ (by positivity) |>.mono
      fun _ => le_of_lt
  have htypN : ∀ᶠ n in atTop, typicalityThreshold 2 (D + 1) ≤ n :=
    eventually_ge_atTop _
  have hb : Real.sqrt 3 < 2 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)
  have hδ := eventually_typicalityDelta_half hb D
  have hall : ∀ᶠ N in atTop, 0 < N ∧ ∃ data : RandomUnitaryData N,
      vonNeumannEntropy
        ((data.channel.tensor data.channel.conjugate).apply (maximallyEntangled N)) <
          2 * minOutputEntropy data.channel := by
    filter_upwards [hRate, hxLower, hxUpper, hscale, htypN, hδ, hβ, hD5]
      with N hRateN hxLowN hxHighN hscaleN htypNN hδN hβN hD5N
    have hn : 0 < N := by omega
    have hnormal : wishartNormalizationThreshold (D + 1) ≤ N :=
      (Nat.le_max_left _ _).trans htypNN
    have hupper0 := jointLowEntropy_measure_le_log (γ := γ) (b := 2) (h := h) (t := 6)
      hRateN.1 hnormal hγ0 hγ1 (by norm_num) hscaleN hxLowN.le hxHighN.le
    have hupper : randomUnitaryInputMeasure N D (JointLowEntropy γ 2 h 6) ≤
        ENNReal.ofReal (Real.exp (((D + 1 : ℕ) : ℝ) ^ 2 * Real.log N -
          ((N - (D + 1) : ℕ) : ℝ) * fkmUpperL γ h 6 (D + 1) N) /
            (Nat.factorial D : ℝ)) := by
      simpa only [fkmUpperL, fkmUpperX, fkmUpperEta, Nat.cast_add, Nat.cast_one] using hupper0
    have hlower := jointLowEntropy_measure_ge (γ := γ) (b := 2) (h := h) (t := 6)
      hn (ENNReal.ofReal (tubeBeta (D + 1) N * (1 - γ) ^ (N - 1))) hD5N
    have hμ0 := typicality_bound (n := N) (D := D) hb htypNN
    have hμ : randomUnitaryMeasure N D (Typical 2)ᶜ ≤
        ENNReal.ofReal (typicalityDelta 2 D N) := by
      simpa only [typicalityDelta, Nat.cast_add, Nat.cast_one] using hμ0
    have hbad := badChannels_measure_lt_one_of_comparison (γ := γ) (b := 2) (h := h) (t := 6)
      hn hupper hlower hμ hδN.1 hδN.2 hb₀ hβN
        (pow_pos (by linarith : 0 < 1 - γ) _) hRateN.2
    obtain ⟨data, hdata⟩ := exists_randomUnitaryData_strict_of_badChannels_lt_one hn hbad hdim
    exact ⟨hn, data, hdata⟩
  obtain ⟨N, hn, data, hdata⟩ := hall.exists
  exact ⟨N, hn, data, hdata⟩

/-- The tube bound in the section-wise form used by the probability comparison. -/
theorem eventually_extraction_tube_bound :
    ∀ᶠ n in atTop, ∀ (q : ChannelPoint n extractionD), q ∈ Typical 2 →
      ∀ χ : CSphere n,
        ENNReal.ofReal (tubeBeta (extractionD + 1) n *
          (1 - extractionGamma) ^ (n - 1)) ≤
          complexSphereMeasure n {θ | randomComplementOutput (q, θ) ∈
            Tube extractionGamma 2 6 n (randomComplementOutputFixedInput χ q)} := by
  have h := eventually_lemma11_tube_bound (D := extractionD) (γ := extractionGamma)
    (b := 2) (t := 6) extractionGamma_pos.le extractionGamma_lt_one
    (by norm_num) (by norm_num) (by have hd := extractionD_large; omega : 5 ≤ extractionD + 1)
  filter_upwards [h] with n hn q hq χ
  exact hn q hq (randomComplementOutputFixedInput χ q) ⟨χ, rfl⟩

/-- Closed internal existence of the strict random-unitary data needed for
Hastings nonadditivity.  No external Hastings assumption is used. -/
theorem exists_hastings_data :
    ∃ N : ℕ, 0 < N ∧ ∃ data : RandomUnitaryData N,
      vonNeumannEntropy
        ((data.channel.tensor data.channel.conjugate).apply (maximallyEntangled N)) <
          2 * minOutputEntropy data.channel :=
  exists_strict_of_eventual_tube (D := extractionD) (γ := extractionGamma)
    (h := extractionH) extractionGamma_pos extractionGamma_lt_one extractionH_gt_min
    extractionD_large extraction_log_gt extraction_objective_lt_dimension_log
    eventually_extraction_tube_bound

end

end Tensorization.FKM
