module

public import Tensorization.Probability.HaarGaussian.Types
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import Mathlib.Tactic

@[expose] public section

namespace Tensorization

open scoped BigOperators Topology
open Filter Set

noncomputable section

/-- Shannon entropy of a finite real vector, in nats and with `0 * log 0 = 0`. -/
noncomputable def finiteEntropy {d : ℕ} (p : Fin d → ℝ) : ℝ :=
  ∑ i, Real.negMulLog (p i)

/-- The unnormalised `ℓ¹` distance used in FKM (4.22). -/
noncomputable def probabilityL1 {d : ℕ} (p q : Fin d → ℝ) : ℝ :=
  ∑ i, |p i - q i|

/-- The scalar `ε log(1/ε) + ε log d` error scale in FKM (4.23). -/
noncomputable def fkmEta (d : ℕ) (ε : ℝ) : ℝ :=
  (d : ℝ) * ε * (Real.log d + Real.log (1 / ε))

/-- The midpoint/common-part binary entropy used in the elementary Fannes proof. -/
noncomputable def finiteBinaryEntropy (δ : ℝ) : ℝ :=
  Real.negMulLog δ + Real.negMulLog (1 - δ)

private theorem finiteEntropy_nonneg {d : ℕ} {p : Fin d → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    0 ≤ finiteEntropy p := by
  apply Finset.sum_nonneg
  intro i hi
  apply Real.negMulLog_nonneg (hp0 i)
  rw [← hp1]
  exact Finset.single_le_sum (fun j _ => hp0 j) (Finset.mem_univ i)

/-- The non-sharp entropy upper bound `H(p) ≤ log d`, including zero coordinates. -/
theorem finiteEntropy_le_log {d : ℕ} {p : Fin d → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    finiteEntropy p ≤ Real.log d := by
  have hd : 0 < d := by
    by_contra h
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h
    subst d
    simp at hp1
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hcoord (i : Fin d) :
      Real.negMulLog (p i) ≤ p i * Real.log d + (d : ℝ)⁻¹ - p i := by
    have h := Real.negMulLog_le_one_sub_self
      (mul_nonneg hdR.le (hp0 i) : 0 ≤ (d : ℝ) * p i)
    rw [Real.negMulLog_mul] at h
    have hlog : Real.negMulLog (d : ℝ) = -(d : ℝ) * Real.log d := by
      simp [Real.negMulLog]
    rw [hlog] at h
    have hmul : p i * (-(d : ℝ) * Real.log d) +
        (d : ℝ) * Real.negMulLog (p i) ≤ 1 - (d : ℝ) * p i := h
    refine le_of_mul_le_mul_left (a := (d : ℝ)) ?_ hdR
    calc
      (d : ℝ) * Real.negMulLog (p i) ≤
          1 - (d : ℝ) * p i + (d : ℝ) * (p i * Real.log d) := by
            nlinarith
      _ = (d : ℝ) * (p i * Real.log d + (d : ℝ)⁻¹ - p i) := by
            field_simp [hdR.ne'] ; ring
  calc
    finiteEntropy p = ∑ i, Real.negMulLog (p i) := rfl
    _ ≤ ∑ i, (p i * Real.log d + (d : ℝ)⁻¹ - p i) :=
      Finset.sum_le_sum (fun i _ => hcoord i)
    _ = Real.log d := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, hp1, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hdR.ne'] ; ring

private theorem negMulLog_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.negMulLog (x + y) ≤ Real.negMulLog x + Real.negMulLog y := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hy0 : y = 0
  · simp [hy0]
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
  have hxlog : Real.log x ≤ Real.log (x + y) :=
    Real.log_le_log hxpos (by linarith)
  have hylog : Real.log y ≤ Real.log (x + y) :=
    Real.log_le_log hypos (by linarith)
  have hx' := mul_le_mul_of_nonneg_left hxlog hx
  have hy' := mul_le_mul_of_nonneg_left hylog hy
  simp only [Real.negMulLog]
  nlinarith

private theorem finiteEntropy_mixture_lower {d : ℕ} {p m a : Fin d → ℝ}
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hm : ∀ i, 0 ≤ m i) (ha : ∀ i, 0 ≤ a i)
    (hp : ∀ i, p i = (1 - δ) * m i + δ * a i) :
    (1 - δ) * finiteEntropy m + δ * finiteEntropy a ≤ finiteEntropy p := by
  rw [finiteEntropy, finiteEntropy, finiteEntropy, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hconc := Real.concaveOn_negMulLog.2 (show m i ∈ Set.Ici (0 : ℝ) from hm i)
    (show a i ∈ Set.Ici (0 : ℝ) from ha i) (sub_nonneg.mpr hδ1) hδ0
    (by ring : (1 - δ) + δ = 1)
  simpa only [smul_eq_mul, hp i, add_comm] using hconc

private theorem finiteEntropy_mixture_upper {d : ℕ} {p m a : Fin d → ℝ}
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hm : ∀ i, 0 ≤ m i) (ha : ∀ i, 0 ≤ a i)
    (hmsum : ∑ i, m i = 1) (hasum : ∑ i, a i = 1)
    (hp : ∀ i, p i = (1 - δ) * m i + δ * a i) :
    finiteEntropy p ≤ (1 - δ) * finiteEntropy m + δ * finiteEntropy a +
      finiteBinaryEntropy δ := by
  have hcoord (i : Fin d) : Real.negMulLog (p i) ≤
      ((1 - δ) * Real.negMulLog (m i) + m i * Real.negMulLog (1 - δ)) +
        (δ * Real.negMulLog (a i) + a i * Real.negMulLog δ) := by
    rw [hp i]
    calc
      Real.negMulLog ((1 - δ) * m i + δ * a i) ≤
          Real.negMulLog ((1 - δ) * m i) + Real.negMulLog (δ * a i) :=
        negMulLog_add_le (mul_nonneg (sub_nonneg.mpr hδ1) (hm i))
          (mul_nonneg hδ0 (ha i))
      _ = _ := by rw [Real.negMulLog_mul, Real.negMulLog_mul]; ring
  calc
    finiteEntropy p = ∑ i, Real.negMulLog (p i) := rfl
    _ ≤ ∑ i, (((1 - δ) * Real.negMulLog (m i) +
          m i * Real.negMulLog (1 - δ)) +
        (δ * Real.negMulLog (a i) + a i * Real.negMulLog δ)) :=
      Finset.sum_le_sum (fun i _ => hcoord i)
    _ = (1 - δ) * finiteEntropy m + δ * finiteEntropy a +
        finiteBinaryEntropy δ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        hmsum, hasum, one_mul, finiteEntropy, finiteBinaryEntropy]
      ring

/-- Finite Fannes inequality with the unnormalised `ℓ¹` distance. This is the
non-sharp scalar estimate used at FKM (4.23), arXiv:0905.3697 §4.3.
The proof uses the common part of the two probability vectors and entropy of a
two-component mixture, so zero coordinates need no regularisation. -/
theorem finiteEntropy_sub_abs_le {d : ℕ} {p q : Fin d → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1)
    (hq0 : ∀ i, 0 ≤ q i) (hqsum : ∑ i, q i = 1)
    (hsmall : probabilityL1 p q ≤ 1 / Real.exp 1) :
    |finiteEntropy p - finiteEntropy q| ≤
      probabilityL1 p q * (Real.log d + Real.log (1 / probabilityL1 p q)) := by
  classical
  have hε0 : 0 ≤ probabilityL1 p q :=
    Finset.sum_nonneg (fun i _ => abs_nonneg _)
  by_cases hε : probabilityL1 p q = 0
  · have hpq : p = q := by
      funext i
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j (_ : j ∈ Finset.univ) => abs_nonneg (p j - q j))).mp hε i
        (Finset.mem_univ i)
      exact sub_eq_zero.mp (abs_eq_zero.mp hz)
    subst q
    simp [probabilityL1]
  have hεpos : 0 < probabilityL1 p q := lt_of_le_of_ne hε0 (Ne.symm hε)
  have hd : 0 < d := by
    by_contra h
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h
    subst d
    simp at hpsum
  by_cases hd1 : d = 1
  · subst d
    have hp : p = fun _ => 1 := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simpa using hpsum
    have hq : q = fun _ => 1 := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simpa using hqsum
    subst p
    subst q
    simp [probabilityL1] at hε
  have hd2 : 2 ≤ d := by omega
  let δ : ℝ := probabilityL1 p q / 2
  let m : Fin d → ℝ := fun i => min (p i) (q i)
  let ap : Fin d → ℝ := fun i => (p i - m i) / δ
  let aq : Fin d → ℝ := fun i => (q i - m i) / δ
  let u : Fin d → ℝ := fun i => m i / (1 - δ)
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδ0 : 0 ≤ δ := hδpos.le
  have hδ1 : δ ≤ 1 := by
    have hexp : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    dsimp [δ]
    have he : 1 / Real.exp 1 < 1 := by
      rw [div_lt_one (Real.exp_pos 1)]
      exact hexp
    linarith
  have h1δ : 0 < 1 - δ := by
    have hexp : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have he : 1 / Real.exp 1 < 1 := by
      rw [div_lt_one (Real.exp_pos 1)]
      exact hexp
    dsimp [δ]
    linarith
  have hm0 (i : Fin d) : 0 ≤ m i := le_min (hp0 i) (hq0 i)
  have hap0 (i : Fin d) : 0 ≤ p i - m i := sub_nonneg.mpr (min_le_left _ _)
  have haq0 (i : Fin d) : 0 ≤ q i - m i := sub_nonneg.mpr (min_le_right _ _)
  have habs (i : Fin d) : |p i - q i| = (p i - m i) + (q i - m i) := by
    rcases le_total (p i) (q i) with hpq | hpq
    · simp [m, min_eq_left hpq, abs_of_nonpos (sub_nonpos.mpr hpq)]
    · simp [m, min_eq_right hpq, abs_of_nonneg (sub_nonneg.mpr hpq)]
  have hraw_sum : (∑ i, (p i - m i)) = δ := by
    have hεeq : probabilityL1 p q =
        (∑ i, (p i - m i)) + (∑ i, (q i - m i)) := by
      simp only [probabilityL1, habs, Finset.sum_add_distrib]
    have hps : (∑ i, (p i - m i)) = 1 - ∑ i, m i := by
      rw [Finset.sum_sub_distrib, hpsum]
    have hqs : (∑ i, (q i - m i)) = 1 - ∑ i, m i := by
      rw [Finset.sum_sub_distrib, hqsum]
    dsimp [δ]
    rw [hps, hqs] at hεeq
    linarith
  have hqraw_sum : (∑ i, (q i - m i)) = δ := by
    have hps : (∑ i, (p i - m i)) = 1 - ∑ i, m i := by
      rw [Finset.sum_sub_distrib, hpsum]
    have hqs : (∑ i, (q i - m i)) = 1 - ∑ i, m i := by
      rw [Finset.sum_sub_distrib, hqsum]
    linarith
  have hmsum : ∑ i, m i = 1 - δ := by
    have hps : (∑ i, (p i - m i)) = 1 - ∑ i, m i := by
      rw [Finset.sum_sub_distrib, hpsum]
    linarith
  have hap_sum : ∑ i, ap i = 1 := by
    simp only [ap, ← Finset.sum_div, hraw_sum]
    exact div_self hδpos.ne'
  have haq_sum : ∑ i, aq i = 1 := by
    simp only [aq, ← Finset.sum_div]
    rw [hqraw_sum]
    exact div_self hδpos.ne'
  have hu_sum : ∑ i, u i = 1 := by
    simp only [u, ← Finset.sum_div, hmsum]
    exact div_self h1δ.ne'
  have hp_decomp (i : Fin d) : p i = (1 - δ) * u i + δ * ap i := by
    dsimp [u, ap]
    field_simp [hδpos.ne', h1δ.ne']
    dsimp [m]
    rcases le_total (p i) (q i) with hpq | hpq
    · simp [min_eq_left hpq]
    · simp [min_eq_right hpq]
  have hq_decomp (i : Fin d) : q i = (1 - δ) * u i + δ * aq i := by
    dsimp [u, aq]
    field_simp [hδpos.ne', h1δ.ne']
    dsimp [m]
    rcases le_total (p i) (q i) with hpq | hpq
    · simp [min_eq_left hpq]
    · simp [min_eq_right hpq]
  have hu0 (i : Fin d) : 0 ≤ u i := div_nonneg (hm0 i) h1δ.le
  have hp_lower := finiteEntropy_mixture_lower δ hδ0 hδ1 hu0
    (fun i => div_nonneg (hap0 i) hδ0) hp_decomp
  have hp_upper := finiteEntropy_mixture_upper δ hδ0 hδ1 hu0
    (fun i => div_nonneg (hap0 i) hδ0) hu_sum hap_sum hp_decomp
  have hq_lower := finiteEntropy_mixture_lower δ hδ0 hδ1 hu0
    (fun i => div_nonneg (haq0 i) hδ0) hq_decomp
  have hq_upper := finiteEntropy_mixture_upper δ hδ0 hδ1 hu0
    (fun i => div_nonneg (haq0 i) hδ0) hu_sum haq_sum hq_decomp
  have hap_log : finiteEntropy ap ≤ Real.log d := finiteEntropy_le_log
    (fun i => div_nonneg (hap0 i) hδ0) hap_sum
  have haq_log : finiteEntropy aq ≤ Real.log d := finiteEntropy_le_log
    (fun i => div_nonneg (haq0 i) hδ0) haq_sum
  have hap_nonneg : 0 ≤ finiteEntropy ap := finiteEntropy_nonneg
    (fun i => div_nonneg (hap0 i) hδ0) hap_sum
  have haq_nonneg : 0 ≤ finiteEntropy aq := finiteEntropy_nonneg
    (fun i => div_nonneg (haq0 i) hδ0) haq_sum
  have hfannes : |finiteEntropy p - finiteEntropy q| ≤
      δ * Real.log d + finiteBinaryEntropy δ := by
    rw [abs_le]
    constructor <;> dsimp only [finiteBinaryEntropy] at * <;> nlinarith
  have hlogδ : Real.negMulLog δ = δ * Real.log (1 / δ) := by
    simp [Real.negMulLog, Real.log_inv]
  have honeδ : Real.negMulLog (1 - δ) ≤ δ := by
    simpa using Real.negMulLog_le_one_sub_self (show 0 ≤ 1 - δ from h1δ.le)
  have hδε : δ * 2 = probabilityL1 p q := by dsimp [δ]; ring
  have hlog_invδ : Real.log (1 / δ) =
      Real.log 2 + Real.log (1 / probabilityL1 p q) := by
    have h2δ : (2 : ℝ) * δ = probabilityL1 p q := by dsimp [δ]; ring
    rw [← h2δ]
    have h2 : (0 : ℝ) < 2 := by norm_num
    rw [show 1 / (2 * δ) = (1 / 2) * (1 / δ) by field_simp]
    rw [Real.log_mul (by norm_num : (1 : ℝ) / 2 ≠ 0) (one_div_ne_zero hδpos.ne')]
    simp
  have hL : 1 ≤ Real.log (1 / probabilityL1 p q) := by
    have hinv : Real.exp 1 ≤ 1 / probabilityL1 p q := by
      apply (le_div_iff₀ hεpos).mpr
      have he : 0 < Real.exp 1 := Real.exp_pos 1
      have := mul_le_mul_of_nonneg_right hsmall he.le
      field_simp [he.ne'] at this ⊢
      simpa [mul_comm] using this
    have := Real.log_le_log (Real.exp_pos 1) hinv
    simpa using this
  have hlogd : Real.log 2 ≤ Real.log d := by
    apply Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    exact_mod_cast hd2
  have hfinal : δ * Real.log d + finiteBinaryEntropy δ ≤
      probabilityL1 p q * (Real.log d + Real.log (1 / probabilityL1 p q)) := by
    rw [finiteBinaryEntropy, hlogδ, hlog_invδ]
    have hδeq : probabilityL1 p q = 2 * δ := by dsimp [δ]; ring
    calc
      δ * Real.log d + (δ * (Real.log 2 +
          Real.log (1 / probabilityL1 p q)) + Real.negMulLog (1 - δ)) ≤
          2 * δ * (Real.log d + Real.log (1 / probabilityL1 p q)) := by
        nlinarith [mul_nonneg hδ0 (sub_nonneg.mpr hL),
          mul_nonneg hδ0 (sub_nonneg.mpr hlogd)]
      _ = probabilityL1 p q *
          (Real.log d + Real.log (1 / probabilityL1 p q)) := by rw [hδeq]
  exact hfannes.trans hfinal

/-- Subtype form of `finiteEntropy_sub_abs_le`. -/
theorem finiteEntropy_sub_abs_le_simplex {d : ℕ}
    (p q : HaarGaussian.ProbabilitySimplex d)
    (hsmall : probabilityL1 p.1 q.1 ≤ 1 / Real.exp 1) :
    |finiteEntropy p.1 - finiteEntropy q.1| ≤
      probabilityL1 p.1 q.1 *
        (Real.log d + Real.log (1 / probabilityL1 p.1 q.1)) :=
  finiteEntropy_sub_abs_le p.2.1 p.2.2 q.2.1 q.2.2 hsmall

/-- FKM's `ε_m = Σ_i |z_i - q_i|`, exactly as at (4.22). -/
noncomputable def fkmEpsilonM {d : ℕ} (z q : Fin d → ℝ) : ℝ :=
  probabilityL1 z q

@[simp] theorem fkmEpsilonM_eq_sum {d : ℕ} (z q : Fin d → ℝ) :
    fkmEpsilonM z q = ∑ i, |z i - q i| := rfl

/-- FKM's scaled entropy error `η = d * ε_m * (log d + log (1/ε_m))`. -/
noncomputable def fkmEtaM {d : ℕ} (z q : Fin d → ℝ) : ℝ :=
  fkmEta d (fkmEpsilonM z q)

@[simp] theorem fkmEtaM_eq {d : ℕ} (z q : Fin d → ℝ) :
    fkmEtaM z q = (d : ℝ) * fkmEpsilonM z q *
      (Real.log d + Real.log (1 / fkmEpsilonM z q)) := rfl

/-- The upper envelope for `ε_m` supplied by a coordinatewise tube bound. -/
noncomputable def fkmTubeScale (d : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  t * (d : ℝ) * Real.sqrt ((d : ℝ) * Real.log n / n)

/-- Summing the Weyl/tube coordinate estimate gives exactly the factor `t*d`
in FKM (4.22); no operator-to-Frobenius norm replacement is involved here. -/
theorem fkmEpsilonM_le_tubeScale {d : ℕ} {z q : Fin d → ℝ} {t : ℝ} {n : ℕ}
    (hcoord : ∀ i, |z i - q i| ≤
      t * Real.sqrt ((d : ℝ) * Real.log n / n)) :
    fkmEpsilonM z q ≤ fkmTubeScale d t n := by
  calc
    fkmEpsilonM z q = ∑ i, |z i - q i| := rfl
    _ ≤ ∑ _i : Fin d, t * Real.sqrt ((d : ℝ) * Real.log n / n) :=
      Finset.sum_le_sum (fun i _ => hcoord i)
    _ = fkmTubeScale d t n := by
      simp [fkmTubeScale, Finset.sum_const, nsmul_eq_mul]
      ring

/-- The totalized `ε ↦ d*ε*(log d + log(1/ε))` is continuous even at zero:
after multiplication by `ε`, the singular logarithm is `ε * log ε`. -/
theorem continuous_fkmEta (d : ℕ) : Continuous (fkmEta d) := by
  have heq : fkmEta d = fun ε : ℝ =>
      (d : ℝ) * (ε * Real.log d - ε * Real.log ε) := by
    funext ε
    by_cases hε : ε = 0
    · simp [fkmEta, hε]
    · rw [fkmEta, Real.log_div (by norm_num : (1 : ℝ) ≠ 0) hε]
      simp only [Real.log_one, zero_sub]
      ring
  rw [heq]
  exact continuous_const.mul
    ((continuous_id.mul continuous_const).sub Real.continuous_mul_log)

/-- Continuity form of `η → 0` as `ε_m → 0`; the value at zero is exactly zero. -/
theorem tendsto_fkmEta {ι : Type*} {l : Filter ι} {ε : ι → ℝ}
    (hε : Tendsto ε l (𝓝 0)) : Tendsto (fun i => fkmEta d (ε i)) l (𝓝 0) := by
  have h := (continuous_fkmEta d).continuousAt.tendsto.comp hε
  have hz : fkmEta d 0 = 0 := by simp [fkmEta]
  rw [← hz]
  simpa only [Function.comp_def] using h

/-- The explicit FKM square-root tube scale tends to zero for fixed `d,t`. -/
theorem tendsto_fkmTubeScale (d : ℕ) (t : ℝ) :
    Tendsto (fun n : ℕ => fkmTubeScale d t n) atTop (𝓝 0) := by
  have hreal : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [id_eq] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hnat : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    hreal.comp tendsto_natCast_atTop_atTop
  have hscaled : Tendsto (fun n : ℕ => (d : ℝ) * Real.log n / n) atTop (𝓝 0) := by
    have h := hnat.const_mul (d : ℝ)
    simpa [mul_div_assoc] using h
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hscaled
  have hmul := hsqrt.const_mul (t * (d : ℝ))
  simpa [fkmTubeScale, mul_assoc] using hmul

/-- The eventual small-distance side condition needed by finite Fannes is a
consequence of the tube-scale bound, not a global extra assumption. -/
theorem eventually_fkmEpsilonM_le_exp_neg_one {d : ℕ} {t : ℝ}
    {ε : ℕ → ℝ} (hbound : ∀ n, ε n ≤ fkmTubeScale d t n) :
    ∀ᶠ n in atTop, ε n ≤ 1 / Real.exp 1 := by
  have hlt : ∀ᶠ n in atTop, fkmTubeScale d t n < 1 / Real.exp 1 :=
    (tendsto_order.mp (tendsto_fkmTubeScale d t)).2 _ (by positivity)
  filter_upwards [hlt] with n hn
  exact (hbound n).trans hn.le

/-- Applied limit bound: nonnegative distances bounded by the FKM tube scale tend
to zero, and hence their exact `η` errors also tend to zero. -/
theorem tendsto_fkmEta_of_le_tubeScale {d : ℕ} {t : ℝ} {ε : ℕ → ℝ}
    (hε0 : ∀ n, 0 ≤ ε n) (hbound : ∀ n, ε n ≤ fkmTubeScale d t n) :
    Tendsto (fun n => fkmEta d (ε n)) atTop (𝓝 0) :=
  tendsto_fkmEta (squeeze_zero hε0 hbound (tendsto_fkmTubeScale d t))

/-- Direct `ε_m` form of the eventual small-distance hypothesis. -/
theorem eventually_fkmEpsilonM_le_exp_neg_one_of_tube {d : ℕ} {t : ℝ}
    {z q : ℕ → Fin d → ℝ}
    (hcoord : ∀ n i, |z n i - q n i| ≤
      t * Real.sqrt ((d : ℝ) * Real.log n / n)) :
    ∀ᶠ n in atTop, fkmEpsilonM (z n) (q n) ≤ 1 / Real.exp 1 :=
  eventually_fkmEpsilonM_le_exp_neg_one
    (fun n => fkmEpsilonM_le_tubeScale (hcoord n))

/-- Direct `η` limit from the exact coordinatewise FKM tube bound. -/
theorem tendsto_fkmEtaM_of_tube {d : ℕ} {t : ℝ} {z q : ℕ → Fin d → ℝ}
    (hcoord : ∀ n i, |z n i - q n i| ≤
      t * Real.sqrt ((d : ℝ) * Real.log n / n)) :
    Tendsto (fun n => fkmEtaM (z n) (q n)) atTop (𝓝 0) := by
  apply tendsto_fkmEta_of_le_tubeScale
  · intro n
    change 0 ≤ ∑ i, |z n i - q n i|
    exact Finset.sum_nonneg (fun i _ => abs_nonneg _)
  · intro n
    exact fkmEpsilonM_le_tubeScale (hcoord n)

/-!
The selected §4.3 upper-bound route uses only the finite Fannes estimate above,
after the sorted-spectral Weyl estimate and Lemma 12. It does not invoke the
quadratic entropy/Taylor estimate used elsewhere in FKM. Consequently no
quadratic entropy theorem is a dependency of this module or of the scalar
estimates; in particular, this route does not silently replace that estimate by
the opposite (and generally false) quadratic direction.
-/

end

end Tensorization
