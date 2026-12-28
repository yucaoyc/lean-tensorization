module

public import Tensorization.Core.Matrix
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Jensen

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

@[expose] public section

namespace Tensorization

open scoped BigOperators
open InformationTheory Set

/-- The elementary upper quadratic bound for `InformationTheory.klFun`, including `x = 0`. -/
theorem klFun_le_sq_sub_one {x : ℝ} (hx : 0 ≤ x) : klFun x ≤ (x - 1) ^ 2 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [klFun_zero]
  · have hlog := Real.log_le_sub_one_of_pos hx
    have hmul := mul_le_mul_of_nonneg_left hlog hx.le
    rw [klFun_apply]
    nlinarith

private lemma isMinOn_Icc_of_convexOn_of_hasDerivAt_eq_zero {a b c : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) (hc : c ∈ Icc a b)
    (hfc : HasDerivAt f 0 c) : IsMinOn f (Icc a b) c := by
  intro x hx
  rcases lt_trichotomy x c with hxc | rfl | hcx
  · have hs := hf.slope_le_of_hasDerivAt hx hc hxc hfc
    rw [slope_def_field] at hs
    have hden : 0 < c - x := sub_pos.mpr hxc
    have hnum := mul_nonpos_of_nonpos_of_nonneg hs hden.le
    rw [div_mul_cancel₀ _ hden.ne'] at hnum
    exact sub_nonpos.mp hnum
  · exact le_rfl
  · have hs := hf.le_slope_of_hasDerivAt hc hx hcx hfc
    rw [slope_def_field] at hs
    have hden : 0 < x - c := sub_pos.mpr hcx
    have hnum := mul_nonneg hs hden.le
    rw [div_mul_cancel₀ _ hden.ne'] at hnum
    exact sub_nonneg.mp hnum

/-- The range-dependent lower quadratic bound for `klFun` on `0 ≤ x ≤ R`.

The proof minimizes `klFun x - (x - 1)² / (2R)` on `[0,R]`; its second
derivative is `1 / x - 1 / R`, and its derivative at one is zero. -/
theorem sq_sub_one_div_le_klFun {R x : ℝ} (hR : 1 ≤ R) (hx : 0 ≤ x) (hxR : x ≤ R) :
    (x - 1) ^ 2 / (2 * R) ≤ klFun x := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  let g : ℝ → ℝ := fun y => klFun y - (y - 1) ^ 2 / (2 * R)
  let g' : ℝ → ℝ := fun y => Real.log y - (y - 1) / R
  let g'' : ℝ → ℝ := fun y => 1 / y - 1 / R
  have hg : ContinuousOn g (Icc 0 R) := by
    exact (continuous_klFun.continuousOn).sub (by fun_prop)
  have hg' : ∀ y ∈ interior (Icc (0 : ℝ) R),
      HasDerivWithinAt g (g' y) (interior (Icc 0 R)) y := by
    intro y hy
    rw [interior_Icc] at hy
    have hderiv : HasDerivAt g (g' y) y := by
      have hquad := (((hasDerivAt_id y).sub_const 1).pow 2).div_const (2 * R)
      have hsub := (hasDerivAt_klFun hy.1.ne').sub hquad
      convert hsub using 1
      · ext z
        rfl
      · simp only [g', Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, id_eq]
        field_simp [hR0.ne']
    exact hderiv.hasDerivWithinAt
  have hg'' : ∀ y ∈ interior (Icc (0 : ℝ) R),
      HasDerivWithinAt g' (g'' y) (interior (Icc 0 R)) y := by
    intro y hy
    rw [interior_Icc] at hy
    have hderiv : HasDerivAt g' (g'' y) y := by
      have hdiv := ((hasDerivAt_id y).sub_const 1).div_const R
      have hsub := (Real.hasDerivAt_log hy.1.ne').sub hdiv
      convert hsub using 1
      · ext z
        rfl
      · simp [g'', one_div]
    exact hderiv.hasDerivWithinAt
  have hg''0 : ∀ y ∈ interior (Icc (0 : ℝ) R), 0 ≤ g'' y := by
    intro y hy
    rw [interior_Icc] at hy
    dsimp [g'']
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hy.1 hy.2.le)
  have hgconv : ConvexOn ℝ (Icc 0 R) g :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 R) hg hg' hg'' hg''0
  have h1 : (1 : ℝ) ∈ Icc 0 R := ⟨zero_le_one, hR⟩
  have hg1 : HasDerivAt g 0 1 := by
    have hderiv : HasDerivAt g (g' 1) 1 := by
      have hquad := (((hasDerivAt_id 1).sub_const 1).pow 2).div_const (2 * R)
      have hsub := (hasDerivAt_klFun one_ne_zero).sub hquad
      convert hsub using 1
      · ext z
        rfl
      · simp only [g', Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, id_eq]
        field_simp [hR0.ne']
    simpa [g', Real.log_one, hR0.ne'] using hderiv
  have hmin := isMinOn_Icc_of_convexOn_of_hasDerivAt_eq_zero hgconv h1 hg1
    (show x ∈ Icc 0 R from ⟨hx, hxR⟩)
  have hg_one : g 1 = 0 := by simp [g, klFun_one]
  rw [hg_one] at hmin
  dsimp [g] at hmin
  linarith

/-- Binary KL divergence, written with `klFun` so that the endpoints `a = 0` and `a = 1`
use the convention `0 * log 0 = 0`. The denominator hypotheses are stated by its lemmas. -/
noncomputable def binaryKL (a b : ℝ) : ℝ :=
  b * klFun (a / b) + (1 - b) * klFun ((1 - a) / (1 - b))

/-- Finite classical KL divergence with the explicit positive-denominator convention. -/
noncomputable def klFin {ι : Type} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i, q i * klFun (p i / q i)

private lemma klFin_term_nonneg {ι : Type} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (i : ι) :
    0 ≤ q i * klFun (p i / q i) :=
  mul_nonneg (hq i).le (klFun_nonneg (div_nonneg (hp i) (hq i).le))

theorem klFin_nonneg {ι : Type} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) : 0 ≤ klFin p q := by
  exact Finset.sum_nonneg fun i _ => klFin_term_nonneg hp hq i

theorem klFin_eq_zero_iff {ι : Type} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) : klFin p q = 0 ↔ p = q := by
  constructor
  · intro h
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => klFin_term_nonneg hp hq i)).mp h
    funext i
    have hi := hterms i (Finset.mem_univ i)
    have hzero : klFun (p i / q i) = 0 := (mul_eq_zero.mp hi).resolve_left (hq i).ne'
    exact (div_eq_one_iff_eq (hq i).ne').mp
      ((klFun_eq_zero_iff (div_nonneg (hp i) (hq i).le)).mp hzero)
  · rintro rfl
    simp [klFin, klFun_one, (fun i => (hq i).ne')]

private lemma hasDerivAt_binaryKL_first {a b : ℝ} (hab : a / b ≠ 0) (hb : b ≠ 0) :
    HasDerivAt (fun x => b * klFun (x / b)) (Real.log (a / b)) a := by
  have hinner := (hasDerivAt_id a).div_const b
  have hcomp := (hasDerivAt_klFun hab).comp a hinner
  convert hcomp.const_mul b using 1
  · rfl
  · field_simp [hb]

private lemma hasDerivAt_binaryKL_second {a b : ℝ}
    (hab : (1 - a) / (1 - b) ≠ 0) (hb : 1 - b ≠ 0) :
    HasDerivAt (fun x => (1 - b) * klFun ((1 - x) / (1 - b)))
      (-Real.log ((1 - a) / (1 - b))) a := by
  have hinner := ((hasDerivAt_const a 1).sub (hasDerivAt_id a)).div_const (1 - b)
  have hcomp := (hasDerivAt_klFun hab).comp a hinner
  convert hcomp.const_mul (1 - b) using 1
  · rfl
  · field_simp [hb]
    ring

private lemma hasDerivAt_log_div_const {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    HasDerivAt (fun x => Real.log (x / b)) (1 / a) a := by
  have hcomp := (Real.hasDerivAt_log (div_ne_zero ha hb)).comp a ((hasDerivAt_id a).div_const b)
  convert hcomp using 1
  · rfl
  · field_simp [ha, hb]

private lemma hasDerivAt_log_one_sub_div_const {a b : ℝ}
    (ha : 1 - a ≠ 0) (hb : 1 - b ≠ 0) :
    HasDerivAt (fun x => Real.log ((1 - x) / (1 - b))) (-(1 / (1 - a))) a := by
  have hinner := ((hasDerivAt_const a 1).sub (hasDerivAt_id a)).div_const (1 - b)
  have hcomp := (Real.hasDerivAt_log (div_ne_zero ha hb)).comp a hinner
  convert hcomp using 1
  · rfl
  · field_simp [ha, hb]
    ring

/-- Binary classical Pinsker with natural logarithms. The proof includes `a = 0` and `a = 1`. -/
theorem two_mul_sq_sub_le_binaryKL {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b < 1) :
    2 * (a - b) ^ 2 ≤ binaryKL a b := by
  let g : ℝ → ℝ := fun x => binaryKL x b - 2 * (x - b) ^ 2
  let g' : ℝ → ℝ := fun x =>
    Real.log (x / b) - Real.log ((1 - x) / (1 - b)) - 4 * (x - b)
  let g'' : ℝ → ℝ := fun x => 1 / x + 1 / (1 - x) - 4
  have hb1' : 1 - b ≠ 0 := sub_ne_zero.mpr hb1.ne'
  have hg : ContinuousOn g (Icc 0 1) := by
    dsimp [g, binaryKL]
    fun_prop
  have hg' : ∀ x ∈ interior (Icc (0 : ℝ) 1),
      HasDerivWithinAt g (g' x) (interior (Icc 0 1)) x := by
    intro x hx
    rw [interior_Icc] at hx
    have hx1' : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
    have hfirst := hasDerivAt_binaryKL_first (div_ne_zero hx.1.ne' hb0.ne') hb0.ne'
    have hsecond := hasDerivAt_binaryKL_second (div_ne_zero hx1' hb1') hb1'
    have hbin : HasDerivAt (fun y => binaryKL y b)
        (Real.log (x / b) - Real.log ((1 - x) / (1 - b))) x := by
      convert hfirst.add hsecond using 1
      · rfl
    have hquad := (((hasDerivAt_id x).sub_const b).pow 2).const_mul 2
    have hsub := hbin.sub hquad
    have hderiv : HasDerivAt g (g' x) x := by
      convert hsub using 1
      · rfl
      · simp only [g', Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, id_eq]
        ring
    exact hderiv.hasDerivWithinAt
  have hg'' : ∀ x ∈ interior (Icc (0 : ℝ) 1),
      HasDerivWithinAt g' (g'' x) (interior (Icc 0 1)) x := by
    intro x hx
    rw [interior_Icc] at hx
    have hx1' : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
    have hfirst := hasDerivAt_log_div_const hx.1.ne' hb0.ne'
    have hsecond := hasDerivAt_log_one_sub_div_const hx1' hb1'
    have hlinear := ((hasDerivAt_id x).sub_const b).const_mul 4
    have hderiv : HasDerivAt g' (g'' x) x := by
      convert (hfirst.sub hsecond).sub hlinear using 1
      · rfl
      · simp only [g'', one_div]
        ring
    exact hderiv.hasDerivWithinAt
  have hg''0 : ∀ x ∈ interior (Icc (0 : ℝ) 1), 0 ≤ g'' x := by
    intro x hx
    rw [interior_Icc] at hx
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hid : g'' x = (2 * x - 1) ^ 2 / (x * (1 - x)) := by
      dsimp [g'']
      field_simp [hx.1.ne', hx1.ne']
      ring
    rw [hid]
    exact div_nonneg (sq_nonneg _) (mul_pos hx.1 hx1).le
  have hgconv : ConvexOn ℝ (Icc 0 1) g :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) hg hg' hg'' hg''0
  have hgb' : HasDerivAt g 0 b := by
    have hfirst := hasDerivAt_binaryKL_first (div_ne_zero hb0.ne' hb0.ne') hb0.ne'
    have hsecond := hasDerivAt_binaryKL_second (div_ne_zero hb1' hb1') hb1'
    have hbin : HasDerivAt (fun y => binaryKL y b)
        (Real.log (b / b) - Real.log ((1 - b) / (1 - b))) b := by
      convert hfirst.add hsecond using 1
      · rfl
    have hquad := (((hasDerivAt_id b).sub_const b).pow 2).const_mul 2
    have hderiv : HasDerivAt g (g' b) b := by
      convert hbin.sub hquad using 1
      · rfl
      · simp only [g', Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, id_eq]
        ring
    simpa [g', hb0.ne', hb1', Real.log_one] using hderiv
  have hmin := isMinOn_Icc_of_convexOn_of_hasDerivAt_eq_zero hgconv
    (show b ∈ Icc 0 1 from ⟨hb0.le, hb1.le⟩) hgb'
    (show a ∈ Icc 0 1 from ⟨ha0, ha1⟩)
  have hgb : g b = 0 := by simp [g, binaryKL, hb0.ne', hb1', klFun_one]
  rw [hgb] at hmin
  dsimp [g] at hmin
  linarith

private lemma klFin_filter_lower {ι : Type} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (s : Finset ι)
    (hs : 0 < ∑ i ∈ s, q i) :
    (∑ i ∈ s, q i) * klFun ((∑ i ∈ s, p i) / (∑ i ∈ s, q i)) ≤
      ∑ i ∈ s, q i * klFun (p i / q i) := by
  let Q := ∑ i ∈ s, q i
  have hweights : ∀ i ∈ s, 0 ≤ q i / Q := fun i _ => div_nonneg (hq i).le hs.le
  have hsum : ∑ i ∈ s, q i / Q = 1 := by
    dsimp [Q]
    rw [← Finset.sum_div, div_self hs.ne']
  have hmem : ∀ i ∈ s, p i / q i ∈ Ici (0 : ℝ) :=
    fun i _ => div_nonneg (hp i) (hq i).le
  have hJ := convexOn_klFun.map_sum_le hweights hsum hmem
  simp only [smul_eq_mul] at hJ
  have hleft : (∑ i ∈ s, q i / Q * (p i / q i)) = (∑ i ∈ s, p i) / Q := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    field_simp [hs.ne', (hq i).ne']
  have hright : (∑ i ∈ s, q i / Q * klFun (p i / q i)) =
      (∑ i ∈ s, q i * klFun (p i / q i)) / Q := by
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
  rw [hleft, hright] at hJ
  calc
    Q * klFun ((∑ i ∈ s, p i) / Q) ≤
        Q * ((∑ i ∈ s, q i * klFun (p i / q i)) / Q) :=
      mul_le_mul_of_nonneg_left hJ hs.le
    _ = ∑ i ∈ s, q i * klFun (p i / q i) := by
      rw [← mul_div_assoc]
      exact mul_div_cancel_left₀ _ hs.ne'

/-- Finite classical Pinsker, proved by finite convex Jensen aggregation and binary Pinsker. -/
theorem sq_sum_abs_sub_le_two_mul_klFin {ι : Type} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hps : (∑ i, p i) = 1) (hqs : (∑ i, q i) = 1) :
    (∑ i, |p i - q i|) ^ 2 ≤ 2 * klFin p q := by
  classical
  let S := Finset.univ.filter fun i => q i ≤ p i
  let T := Finset.univ.filter fun i => ¬q i ≤ p i
  let P := ∑ i ∈ S, p i
  let Q := ∑ i ∈ S, q i
  let Pc := ∑ i ∈ T, p i
  let Qc := ∑ i ∈ T, q i
  have hp_split : P + Pc = 1 := by
    dsimp [P, Pc, S, T]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => q i ≤ p i) p).trans hps
  have hq_split : Q + Qc = 1 := by
    dsimp [Q, Qc, S, T]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => q i ≤ p i) q).trans hqs
  by_cases hS : S = ∅
  · have hnot : ∀ i, ¬q i ≤ p i := by
      intro i hi
      have himem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      exact (Finset.eq_empty_iff_forall_notMem.mp hS) i himem
    have hL1 : (∑ i, |p i - q i|) = 0 := by
      calc
        (∑ i, |p i - q i|) = ∑ i, (q i - p i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (lt_of_not_ge (hnot i)))), neg_sub]
        _ = 0 := by rw [Finset.sum_sub_distrib, hqs, hps, sub_self]
    rw [hL1]
    nlinarith [klFin_nonneg p q hp hq]
  by_cases hT : T = ∅
  · have hle : ∀ i, q i ≤ p i := by
      intro i
      by_contra hi
      have himem : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      exact (Finset.eq_empty_iff_forall_notMem.mp hT) i himem
    have hL1 : (∑ i, |p i - q i|) = 0 := by
      calc
        (∑ i, |p i - q i|) = ∑ i, (p i - q i) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact abs_of_nonneg (sub_nonneg.mpr (hle i))
        _ = 0 := by rw [Finset.sum_sub_distrib, hps, hqs, sub_self]
    rw [hL1]
    nlinarith [klFin_nonneg p q hp hq]
  have hQ0 : 0 < Q := by
    dsimp [Q]
    exact Finset.sum_pos (fun i _ => hq i) (Finset.nonempty_of_ne_empty hS)
  have hQc0 : 0 < Qc := by
    dsimp [Qc]
    exact Finset.sum_pos (fun i _ => hq i) (Finset.nonempty_of_ne_empty hT)
  have hQ1 : Q < 1 := by linarith
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun i _ => hp i
  have hPc0 : 0 ≤ Pc := Finset.sum_nonneg fun i _ => hp i
  have hP1 : P ≤ 1 := by linarith
  have hPc : Pc = 1 - P := by linarith
  have hQc : Qc = 1 - Q := by linarith
  have hfirst := klFin_filter_lower hp hq S hQ0
  have hsecond := klFin_filter_lower hp hq T hQc0
  change Q * klFun (P / Q) ≤ ∑ i ∈ S, q i * klFun (p i / q i) at hfirst
  change Qc * klFun (Pc / Qc) ≤ ∑ i ∈ T, q i * klFun (p i / q i) at hsecond
  rw [hPc, hQc] at hsecond
  have hbinary : binaryKL P Q ≤ klFin p q := by
    have hsplit : klFin p q =
        (∑ i ∈ S, q i * klFun (p i / q i)) + ∑ i ∈ T, q i * klFun (p i / q i) := by
      dsimp [klFin, S, T]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => q i ≤ p i)
        (fun i => q i * klFun (p i / q i))).symm
    rw [hsplit]
    dsimp [binaryKL]
    linarith
  have hbin := (two_mul_sq_sub_le_binaryKL hP0 hP1 hQ0 hQ1).trans hbinary
  have hL1S : (∑ i ∈ S, |p i - q i|) = P - Q := by
    calc
      (∑ i ∈ S, |p i - q i|) = ∑ i ∈ S, (p i - q i) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hi).2)
      _ = P - Q := by dsimp [P, Q]; rw [Finset.sum_sub_distrib]
  have hL1T : (∑ i ∈ T, |p i - q i|) = P - Q := by
    calc
      (∑ i ∈ T, |p i - q i|) = ∑ i ∈ T, (q i - p i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hnot := (Finset.mem_filter.mp hi).2
        rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hnot))), neg_sub]
      _ = Qc - Pc := by dsimp [Qc, Pc]; rw [Finset.sum_sub_distrib]
      _ = P - Q := by rw [hPc, hQc]; ring
  have hL1 : (∑ i, |p i - q i|) = 2 * (P - Q) := by
    calc
      (∑ i, |p i - q i|) = (∑ i ∈ S, |p i - q i|) + ∑ i ∈ T, |p i - q i| := by
        dsimp [S, T]
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => q i ≤ p i)
          (fun i => |p i - q i|)).symm
      _ = 2 * (P - Q) := by rw [hL1S, hL1T]; ring
  rw [hL1]
  nlinarith

/-- Trace-zero finite sequences satisfy the sharp positive/negative-part refinement used in the
repaired proof of `lem::eta_kl` in arXiv:2608.13204. -/
theorem sum_sq_le_half_sq_sum_abs_of_sum_eq_zero {ι : Type} [Fintype ι]
    (lam : ι → ℝ) (hsum : (∑ i, lam i) = 0) :
    (∑ i, lam i ^ 2) ≤ (∑ i, |lam i|) ^ 2 / 2 := by
  classical
  let S := Finset.univ.filter fun i => 0 ≤ lam i
  let T := Finset.univ.filter fun i => ¬0 ≤ lam i
  let P := ∑ i ∈ S, lam i
  let M := ∑ i ∈ T, -lam i
  have hsplit : P + (∑ i ∈ T, lam i) = 0 := by
    dsimp [P, S, T]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 ≤ lam i) lam).trans hsum
  have hM : M = P := by
    dsimp [M]
    rw [Finset.sum_neg_distrib]
    linarith
  have hsqS : (∑ i ∈ S, lam i ^ 2) ≤ P ^ 2 := by
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i hi => (Finset.mem_filter.mp hi).2
  have hsqT : (∑ i ∈ T, lam i ^ 2) ≤ M ^ 2 := by
    have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := T) (f := fun i => -lam i)
      (fun i hi => neg_nonneg.mpr (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2)))
    simpa only [neg_sq] using h
  have hsq : (∑ i, lam i ^ 2) ≤ P ^ 2 + M ^ 2 := by
    calc
      (∑ i, lam i ^ 2) = (∑ i ∈ S, lam i ^ 2) + ∑ i ∈ T, lam i ^ 2 := by
        dsimp [S, T]
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 ≤ lam i)
          (fun i => lam i ^ 2)).symm
      _ ≤ P ^ 2 + M ^ 2 := add_le_add hsqS hsqT
  have habsS : (∑ i ∈ S, |lam i|) = P := by
    apply Finset.sum_congr rfl
    intro i hi
    exact abs_of_nonneg (Finset.mem_filter.mp hi).2
  have habsT : (∑ i ∈ T, |lam i|) = M := by
    apply Finset.sum_congr rfl
    intro i hi
    exact abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hi).2)
  have habs : (∑ i, |lam i|) = P + M := by
    calc
      (∑ i, |lam i|) = (∑ i ∈ S, |lam i|) + ∑ i ∈ T, |lam i| := by
        dsimp [S, T]
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 ≤ lam i)
          (fun i => |lam i|)).symm
      _ = P + M := by rw [habsS, habsT]
  rw [habs]
  calc
    (∑ i, lam i ^ 2) ≤ P ^ 2 + M ^ 2 := hsq
    _ = (P + M) ^ 2 / 2 := by rw [hM]; ring

namespace Matrix.IsHermitian

/-- A Hermitian traceless matrix satisfies the trace-zero eigenvalue refinement. Eigenvalues
are summed with multiplicity, so zero matrices, repeated eigenvalues, and dimension zero are
included. -/
theorem trace_zero_trace_mul_self_re_le {n : ℕ} {A : CMatrix n}
    (hA : A.IsHermitian) (hzero : Matrix.trace A = 0) :
    (Matrix.trace (A * A)).re ≤ (∑ i, |hA.eigenvalues i|) ^ 2 / 2 := by
  classical
  have hsum : (∑ i, hA.eigenvalues i) = 0 := by
    have htrace := hA.trace_eq_sum_eigenvalues
    rw [hzero] at htrace
    simpa using (congrArg Complex.re htrace).symm
  have htrace_sq : (Matrix.trace (A * A)).re = ∑ i, hA.eigenvalues i ^ 2 := by
    conv_lhs => rw [hA.spectral_theorem, ← map_mul]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    simp [pow_two]
  rw [htrace_sq]
  exact sum_sq_le_half_sq_sum_abs_of_sum_eq_zero hA.eigenvalues hsum

end Matrix.IsHermitian

/-- The diagonal finite-classical form of the repaired intermediate in the proof of
`lem::eta_kl` in arXiv:2608.13204. The square sum is at most the KL divergence itself,
with no missing or extra dimension factor. -/
theorem sum_sq_sub_le_klFin {ι : Type} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hps : (∑ i, p i) = 1) (hqs : (∑ i, q i) = 1) :
    (∑ i, (p i - q i) ^ 2) ≤ klFin p q := by
  have hzero : (∑ i, (p i - q i)) = 0 := by
    rw [Finset.sum_sub_distrib, hps, hqs, sub_self]
  have htrace := sum_sq_le_half_sq_sum_abs_of_sum_eq_zero (fun i => p i - q i) hzero
  have hpinsker := sq_sum_abs_sub_le_two_mul_klFin p q hp hq hps hqs
  linarith

/-- An exact library logarithm bound gives the constant used to weaken the repaired Pinsker
comparison in the proof of `lem::eta_kl` in arXiv:2608.13204. -/
theorem one_lt_two_mul_log_two : (1 : ℝ) < 2 * Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- The final weaker constant from the paper is recovered from the repaired comparison,
rather than from the displayed Pinsker step in the proof of `lem::eta_kl`. -/
theorem sum_sq_sub_le_two_mul_log_two_mul_klFin {ι : Type} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hps : (∑ i, p i) = 1) (hqs : (∑ i, q i) = 1) :
    (∑ i, (p i - q i) ^ 2) ≤ 2 * Real.log 2 * klFin p q := by
  calc
    (∑ i, (p i - q i) ^ 2) ≤ klFin p q := sum_sq_sub_le_klFin p q hp hq hps hqs
    _ = 1 * klFin p q := (one_mul _).symm
    _ ≤ (2 * Real.log 2) * klFin p q :=
      mul_le_mul_of_nonneg_right one_lt_two_mul_log_two.le (klFin_nonneg p q hp hq)

end Tensorization
