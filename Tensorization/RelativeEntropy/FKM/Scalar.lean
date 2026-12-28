module

public import Tensorization.Probability.HaarGaussian.Types
public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.FKM

open scoped BigOperators Topology
open Filter Set

noncomputable section

/-- FKM's `f(x) = x log x - x + 1`, with the usual continuous value at zero. -/
noncomputable def f (x : ℝ) : ℝ := x * Real.log x - x + 1

/--
FKM's `F(x) = -log x + x - 1` on positive reals.

The source uses the extended value `F(0) = +∞`. A real-valued `sInf` cannot store
that value, so this development uses the explicit finite boundary proxy `F(0) = 1`.
The proxy is never rewritten as the source value: all scalar estimates below are
proved pointwise from the displayed positive-argument formula, and hence also
bound the source objective on the open simplex. The boundary proxy makes the
real infimum potentially smaller, never larger, and is used so that the endpoint
`x = d * log d` has a well-defined real value.
-/
noncomputable def F (x : ℝ) : ℝ := if x = 0 then 1 else -Real.log x + x - 1

@[simp] theorem f_zero : f 0 = 1 := by simp [f]
@[simp] theorem f_one : f 1 = 0 := by simp [f]
@[simp] theorem F_zero : F 0 = 1 := by simp [F]
@[simp] theorem F_one : F 1 = 0 := by simp [F]

theorem F_of_ne_zero {x : ℝ} (hx : x ≠ 0) : F x = -Real.log x + x - 1 := by
  simp [F, hx]

theorem F_of_pos {x : ℝ} (hx : 0 < x) : F x = -Real.log x + x - 1 :=
  F_of_ne_zero hx.ne'

theorem continuous_f : Continuous f := by
  exact (Real.continuous_mul_log.sub continuous_id).add continuous_const

theorem hasDerivAt_f {x : ℝ} (hx : x ≠ 0) : HasDerivAt f (Real.log x) x := by
  change HasDerivAt (fun x : ℝ => x * Real.log x - x + 1) (Real.log x) x
  have h := ((Real.hasDerivAt_mul_log hx).sub (hasDerivAt_id x)).add_const 1
  convert h using 1
  · funext y
    simp only [Pi.sub_apply, id_eq]
  · ring

theorem differentiableOn_f : DifferentiableOn ℝ f {0}ᶜ := by
  intro x hx
  exact (hasDerivAt_f hx).differentiableAt.differentiableWithinAt

@[simp] theorem deriv_f {x : ℝ} (hx : x ≠ 0) : deriv f x = Real.log x :=
  (hasDerivAt_f hx).deriv

theorem f_pos_of_ne_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≠ 1) : 0 < f x := by
  have h := Real.self_sub_one_lt_mul_log hx0 hx1
  dsimp [f]
  linarith

theorem f_nonneg {x : ℝ} (hx0 : 0 ≤ x) : 0 ≤ f x := by
  by_cases hx1 : x = 1
  · simp [hx1]
  · exact (f_pos_of_ne_one hx0 hx1).le

theorem F_nonneg {x : ℝ} (hx0 : 0 ≤ x) : 0 ≤ F x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [F_of_ne_zero hx]
    have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    linarith [Real.log_le_sub_one_of_pos hxpos]

theorem convexOn_f : ConvexOn ℝ (Set.Ici 0) f := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := Real.convexOn_mul_log.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  calc
    f (a * x + b * y) = (a * x + b * y) * Real.log (a * x + b * y) -
        (a * x + b * y) + 1 := rfl
    _ ≤ (a * (x * Real.log x) + b * (y * Real.log y)) -
        (a * x + b * y) + 1 := by linarith
    _ = a * (x * Real.log x - x) + b * (y * Real.log y - y) + 1 := by ring
    _ = a * (x * Real.log x - x) + b * (y * Real.log y - y) + (a + b) := by
      rw [hab]
    _ = a * f x + b * f y := by dsimp [f]; ring

theorem monotoneOn_f_one : MonotoneOn f (Set.Ici 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 1) continuous_f.continuousOn
    (differentiableOn_f.mono (by
      intro x hx
      simp only [interior_Ici, Set.mem_Ioi] at hx
      simp [(by linarith : x ≠ 0)]))
  intro x hx
  simp only [interior_Ici, Set.mem_Ioi] at hx
  rw [deriv_f (by linarith : x ≠ 0)]
  exact Real.log_nonneg hx.le

theorem antitoneOn_f_zero_one : AntitoneOn f (Set.Icc 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) continuous_f.continuousOn
    (differentiableOn_f.mono (by
      intro x hx
      simp only [interior_Icc, Set.mem_Ioo] at hx
      simp [hx.1.ne']))
  intro x hx
  simp only [interior_Icc, Set.mem_Ioo] at hx
  rw [deriv_f hx.1.ne']
  exact Real.log_nonpos hx.1.le hx.2.le

theorem convexOn_F : ConvexOn ℝ (Set.Ioi 0) F := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have hsum : 0 < a * x + b * y := by
    by_cases ha0 : a = 0
    · subst a
      simp only [zero_add] at hab
      subst b
      simpa using hy
    by_cases hb0 : b = 0
    · subst b
      simp only [add_zero] at hab
      subst a
      simpa using hx
    · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      exact add_pos (mul_pos ha' hx) (mul_pos hb' hy)
  rw [F_of_pos hsum, F_of_pos hx, F_of_pos hy]
  nlinarith

theorem monotoneOn_F_one : MonotoneOn F (Set.Ici 1) := by
  intro x hx y hy hxy
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hypos : 0 < y := zero_lt_one.trans_le hy
  rw [F_of_pos hxpos, F_of_pos hypos]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < y / x by positivity)
  rw [Real.log_div hypos.ne' hxpos.ne'] at hlog
  have hfrac : y / x - 1 = (y - x) / x := by field_simp [hxpos.ne']
  rw [hfrac] at hlog
  have hyx : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hcoef : (y - x) / x ≤ y - x := by
    apply (div_le_iff₀ hxpos).mpr
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ x from hx) hyx]
  linarith

theorem antitoneOn_F_zero_one : AntitoneOn F (Set.Ioc 0 1) := by
  intro x hx y hy hxy
  have hxpos : 0 < x := hx.1
  have hypos : 0 < y := hy.1
  rw [F_of_pos hxpos, F_of_pos hypos]
  have hlog := Real.one_sub_inv_le_log_of_pos (show 0 < y / x by positivity)
  rw [Real.log_div hypos.ne' hxpos.ne'] at hlog
  have hfrac : 1 - (y / x)⁻¹ = (y - x) / y := by
    field_simp [hxpos.ne', hypos.ne']
  rw [hfrac] at hlog
  have hyx : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hcoef : y - x ≤ (y - x) / y := by
    apply (le_div_iff₀ hypos).mpr
    nlinarith [mul_le_mul_of_nonneg_left hy.2 hyx]
  linarith

/-- The affine parametrization in Lemma 12 moves toward one, so the required
monotonicity in `r` follows from the two sides of the minimum of `f` at one. -/
theorem f_comp_segment_mono {x γ r s : ℝ} (hx0 : 0 ≤ x) (hγ0 : 0 ≤ γ)
    (hγr : γ ≤ r) (hrs : r ≤ s) (hs1 : s ≤ 1) :
    f (r * x + 1 - r) ≤ f (s * x + 1 - s) := by
  have hr0 : 0 ≤ r := hγ0.trans hγr
  have hs0 : 0 ≤ s := hr0.trans hrs
  have hr1 : r ≤ 1 := hrs.trans hs1
  by_cases hx1 : 1 ≤ x
  · have hry : 1 ≤ r * x + 1 - r := by
      nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hx1)]
    have hsy : 1 ≤ s * x + 1 - s := by
      nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hx1)]
    have hle : r * x + 1 - r ≤ s * x + 1 - s := by
      nlinarith [mul_le_mul_of_nonneg_right hrs (sub_nonneg.mpr hx1)]
    exact monotoneOn_f_one hry hsy hle
  · have hxle : x ≤ 1 := le_of_not_ge hx1
    have hry : r * x + 1 - r ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · nlinarith [mul_nonneg hr0 hx0, mul_nonneg (sub_nonneg.mpr hr1) hx0]
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hr0 (sub_nonpos.mpr hxle)]
    have hsy : s * x + 1 - s ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · nlinarith [mul_nonneg hs0 hx0, mul_nonneg (sub_nonneg.mpr hs1) hx0]
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hs0 (sub_nonpos.mpr hxle)]
    have hle : s * x + 1 - s ≤ r * x + 1 - r := by
      nlinarith [mul_le_mul_of_nonpos_right hrs (sub_nonpos.mpr hxle)]
    exact antitoneOn_f_zero_one hsy hry hle

private theorem f_le_sq_sub_one {x : ℝ} (hx0 : 0 ≤ x) : f x ≤ (x - 1) ^ 2 := by
  by_cases hx : x = 0
  · subst x
    norm_num [f]
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hxpos) hx0
    dsimp [f]
    nlinarith

private theorem F_ge_sqrt_sub_one_sq {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x - 1) ^ 2 ≤ F x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hlog := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hx.le] at hlog
  rw [F_of_pos hx]
  have hsquare := Real.sq_sqrt hx.le
  nlinarith

private theorem f_le_four_F_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    f x ≤ 4 * F x := by
  by_cases hx : x = 0
  · simp [hx, f, F]
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    have hf := f_le_sq_sub_one hx0
    have hF := F_ge_sqrt_sub_one_sq hxpos
    have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hs1 : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr hx1
    have hsquare := Real.sq_sqrt hx0
    have hid : x - 1 = (Real.sqrt x - 1) * (Real.sqrt x + 1) := by
      nlinarith
    have hcoef : (Real.sqrt x + 1) ^ 2 ≤ 4 := by nlinarith
    have hprod : (x - 1) ^ 2 ≤ 4 * (Real.sqrt x - 1) ^ 2 := by
      rw [hid]
      calc
        ((Real.sqrt x - 1) * (Real.sqrt x + 1)) ^ 2 =
            (Real.sqrt x - 1) ^ 2 * (Real.sqrt x + 1) ^ 2 := by ring
        _ ≤ (Real.sqrt x - 1) ^ 2 * 4 :=
          mul_le_mul_of_nonneg_left hcoef (sq_nonneg _)
        _ = 4 * (Real.sqrt x - 1) ^ 2 := by ring
    linarith

private theorem log_le_half {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < x / 2 by positivity)
  rw [Real.log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  linarith

private theorem exp_cubic_lower {z : ℝ} (hz : 0 ≤ z) :
    z + z ^ 2 / 3 + z ^ 3 / 27 ≤ Real.exp z - 1 := by
  have h := Real.add_one_le_exp (z / 3)
  have he : 1 + z / 3 ≤ Real.exp (z / 3) := by linarith
  have hp : (1 + z / 3) ^ 3 ≤ (Real.exp (z / 3)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) he 3
  have hexp : Real.exp z = (Real.exp (z / 3)) ^ 3 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [hexp]
  nlinarith

private theorem f_le_nine_exp_F_sub_one_of_one_le {x : ℝ} (hx1 : 1 ≤ x) :
    f x ≤ 9 * (Real.exp (F x) - 1) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hxpos : 0 < x := zero_lt_one.trans_le hx1
  by_cases hx4 : x < 4
  · have hf := f_le_sq_sub_one hx0
    have hF := F_ge_sqrt_sub_one_sq hxpos
    have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hs2 : Real.sqrt x ≤ 2 := by
      have h := Real.sqrt_le_sqrt (show x ≤ 4 from hx4.le)
      have hs4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
      rwa [hs4] at h
    have hsquare := Real.sq_sqrt hx0
    have hid : x - 1 = (Real.sqrt x - 1) * (Real.sqrt x + 1) := by
      nlinarith
    have hcoef : (Real.sqrt x + 1) ^ 2 ≤ 9 := by nlinarith
    have hprod : (x - 1) ^ 2 ≤ 9 * (Real.sqrt x - 1) ^ 2 := by
      rw [hid]
      calc
        ((Real.sqrt x - 1) * (Real.sqrt x + 1)) ^ 2 =
            (Real.sqrt x - 1) ^ 2 * (Real.sqrt x + 1) ^ 2 := by ring
        _ ≤ (Real.sqrt x - 1) ^ 2 * 9 :=
          mul_le_mul_of_nonneg_left hcoef (sq_nonneg _)
        _ = 9 * (Real.sqrt x - 1) ^ 2 := by ring
    have hexp := Real.add_one_le_exp (F x)
    linarith
  · have hx4' : 4 ≤ x := le_of_not_gt hx4
    have hlog := log_le_half hxpos
    have hf : f x ≤ x ^ 2 / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hlog hx0
      dsimp [f]
      nlinarith
    let z : ℝ := x / 2 - 1
    have hz : 1 ≤ z := by dsimp [z]; linarith
    have hFz : z ≤ F x := by
      rw [F_of_pos hxpos]
      dsimp [z]
      linarith
    have hez := exp_cubic_lower (show 0 ≤ z by linarith)
    have hexp : Real.exp z ≤ Real.exp (F x) := Real.exp_le_exp.mpr hFz
    have hz2 : 1 ≤ z ^ 2 := one_le_pow₀ hz
    have hz3 : 1 ≤ z ^ 3 := one_le_pow₀ hz
    have hzpoly : 2 * (z + 1) ^ 2 ≤ 9 * (Real.exp z - 1) := by
      nlinarith
    have hxz : x = 2 * (z + 1) := by dsimp [z]; ring
    rw [hxz] at hf hFz hexp ⊢
    nlinarith

/-- A uniform scalar estimate used in the proof of Lemma 13. It is deliberately
proved directly; no unverified `c * log (1 + C*x/d)` variational shortcut is used. -/
theorem f_le_four_F_add_nine_exp_F {x : ℝ} (hx0 : 0 ≤ x) :
    f x ≤ 4 * F x + 9 * (Real.exp (F x) - 1) := by
  by_cases hx1 : x ≤ 1
  · have h := f_le_four_F_of_le_one hx0 hx1
    have he : 0 ≤ Real.exp (F x) - 1 := by
      have := Real.exp_le_exp.mpr (F_nonneg hx0)
      simpa using this
    nlinarith
  · have h := f_le_nine_exp_F_sub_one_of_one_le (le_of_not_ge hx1)
    have hF := F_nonneg hx0
    nlinarith

private theorem sum_sub_one_le_prod_sub_one {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → ℝ) (hu : ∀ i ∈ s, 1 ≤ u i) :
    (∑ i ∈ s, (u i - 1)) ≤ (∏ i ∈ s, u i) - 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      have hua : 1 ≤ u a := hu a (Finset.mem_insert_self a s)
      have hus : ∀ i ∈ s, 1 ≤ u i := fun i hi => hu i (Finset.mem_insert_of_mem hi)
      have hprod : 1 ≤ ∏ i ∈ s, u i := Finset.one_le_prod₀ hus
      have hih := ih hus
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hmul : 0 ≤ (u a - 1) * ((∏ i ∈ s, u i) - 1) :=
        mul_nonneg (sub_nonneg.mpr hua) (sub_nonneg.mpr hprod)
      nlinarith

/-- Finite-sum exponential comparison behind the Lemma 13 lower bound. -/
theorem sum_f_le_four_sum_F_add_nine_exp {d : ℕ} (y : Fin d → ℝ)
    (hy : ∀ i, 0 ≤ y i) :
    (∑ i, f (y i)) ≤ 4 * (∑ i, F (y i)) +
      9 * (Real.exp (∑ i, F (y i)) - 1) := by
  have hpoint : ∀ i, f (y i) ≤
      4 * F (y i) + 9 * (Real.exp (F (y i)) - 1) :=
    fun i => f_le_four_F_add_nine_exp_F (hy i)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  have hu : ∀ i ∈ Finset.univ, 1 ≤ Real.exp (F (y i)) := by
    intro i hi
    have h := Real.exp_le_exp.mpr (F_nonneg (hy i))
    simpa using h
  have hprod := sum_sub_one_le_prod_sub_one Finset.univ
    (fun i => Real.exp (F (y i))) hu
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  rw [← Real.exp_sum] at hprod
  linarith

/-- The feasible values in FKM's variational definition of `M_d`. -/
noncomputable def fkmM (d : ℕ) (x : ℝ) : ℝ :=
  sInf {s : ℝ | ∃ q : HaarGaussian.ProbabilitySimplex d,
    x ≤ ∑ i, f ((d : ℝ) * q.1 i) ∧
    s = ∑ i, F ((d : ℝ) * q.1 i)}

theorem fkmM_bddBelow (d : ℕ) (x : ℝ) : BddBelow {s : ℝ |
    ∃ q : HaarGaussian.ProbabilitySimplex d,
      x ≤ ∑ i, f ((d : ℝ) * q.1 i) ∧
      s = ∑ i, F ((d : ℝ) * q.1 i)} := by
  refine ⟨0, ?_⟩
  rintro s ⟨q, hq, rfl⟩
  apply Finset.sum_nonneg
  intro i hi
  exact F_nonneg (mul_nonneg (Nat.cast_nonneg d) (q.2.1 i))

private def vertexSimplex {d : ℕ} (hd : 0 < d) : HaarGaussian.ProbabilitySimplex d :=
  let i0 : Fin d := ⟨0, hd⟩
  ⟨fun i => if i = i0 then 1 else 0, by
    constructor
    · intro i
      change 0 ≤ if i = i0 then (1 : ℝ) else 0
      split <;> norm_num
    · simp⟩

private theorem sum_f_vertex {d : ℕ} (hd : 0 < d) :
    (∑ i, f ((d : ℝ) * (vertexSimplex hd).1 i)) = (d : ℝ) * Real.log d := by
  let i0 : Fin d := ⟨0, hd⟩
  have hterm (i : Fin d) : f ((d : ℝ) * (vertexSimplex hd).1 i) =
      1 + if i = i0 then f (d : ℝ) - 1 else 0 := by
    by_cases hi : i = i0
    · subst i
      simp [vertexSimplex, i0]
    · simp [vertexSimplex, i0, hi, f]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  dsimp [f]
  ring

theorem fkmM_nonempty {d : ℕ} (hd : 0 < d) {x : ℝ}
    (_hx0 : 0 ≤ x) (hxd : x ≤ (d : ℝ) * Real.log d) :
    {s : ℝ | ∃ q : HaarGaussian.ProbabilitySimplex d,
      x ≤ ∑ i, f ((d : ℝ) * q.1 i) ∧
      s = ∑ i, F ((d : ℝ) * q.1 i)}.Nonempty := by
  refine ⟨∑ i, F ((d : ℝ) * (vertexSimplex hd).1 i), vertexSimplex hd, ?_, rfl⟩
  rw [sum_f_vertex hd]
  exact hxd

theorem fkmM_le_objective {d : ℕ} {x : ℝ}
    (q : HaarGaussian.ProbabilitySimplex d)
    (hq : x ≤ ∑ i, f ((d : ℝ) * q.1 i)) :
    fkmM d x ≤ ∑ i, F ((d : ℝ) * q.1 i) :=
  csInf_le (fkmM_bddBelow d x) ⟨q, hq, rfl⟩

theorem fkmM_nonneg {d : ℕ} (hd : 0 < d) {x : ℝ}
    (hx0 : 0 ≤ x) (hxd : x ≤ (d : ℝ) * Real.log d) : 0 ≤ fkmM d x := by
  apply le_csInf (fkmM_nonempty hd hx0 hxd)
  rintro b ⟨q, hq, rfl⟩
  exact Finset.sum_nonneg (fun i _ => F_nonneg (mul_nonneg (Nat.cast_nonneg d) (q.2.1 i)))

/--
FKM Lemma 13 (arXiv:0905.3697 §5.7). The proof establishes the stronger
pointwise comparison `Σ f ≤ 4 Σ F + 9 (exp (Σ F) - 1)` and then performs exact
logarithmic arithmetic. It does not use Proposition 3 or an asymptotic variational
formula.
-/
theorem fkmM_lower_bound {d : ℕ} (hd : 0 < d) {x : ℝ}
    (hx : 2 * Real.exp 2 ≤ x) (hxd : x ≤ (d : ℝ) * Real.log d) :
    Real.log (x - 1) - Real.log (2 * Real.exp 2 - 1) ≤ fkmM d x := by
  have hx0 : 0 ≤ x := by
    have : 0 < Real.exp 2 := Real.exp_pos 2
    linarith
  apply le_csInf (fkmM_nonempty hd hx0 hxd)
  rintro b ⟨q, hq, rfl⟩
  let S : ℝ := ∑ i, f ((d : ℝ) * q.1 i)
  let A : ℝ := ∑ i, F ((d : ℝ) * q.1 i)
  let C : ℝ := 2 * Real.exp 2 - 1
  let T : ℝ := Real.log (x - 1) - Real.log C
  have hS : S ≤ 4 * A + 9 * (Real.exp A - 1) := by
    exact sum_f_le_four_sum_F_add_nine_exp _
      (fun i => mul_nonneg (Nat.cast_nonneg d) (q.2.1 i))
  have hexp7 : 7 < Real.exp 2 := by
    have he := Real.exp_one_gt_d9
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    rw [he2]
    nlinarith [Real.exp_pos 1]
  have hC : 13 < C := by dsimp [C]; linarith
  have hxm : C ≤ x - 1 := by dsimp [C]; linarith
  have hx1 : 0 < x - 1 := by linarith
  have hz : 1 ≤ (x - 1) / C := (le_div_iff₀ (by linarith : 0 < C)).mpr (by
    nlinarith)
  have hT0 : 0 ≤ T := by
    have hlog : 0 ≤ Real.log ((x - 1) / C) := Real.log_nonneg hz
    rw [Real.log_div hx1.ne' (by linarith : C ≠ 0)] at hlog
    exact hlog
  have hTe : Real.exp T = (x - 1) / C := by
    dsimp [T]
    rw [Real.exp_sub, Real.exp_log hx1, Real.exp_log (by linarith : 0 < C)]
  by_contra hAT
  have hAlt : A < T := lt_of_not_ge hAT
  have hxS : x ≤ S := hq
  have hstrict : x < 4 * T + 9 * (Real.exp T - 1) := by
    have he : Real.exp A < Real.exp T := Real.exp_lt_exp.mpr hAlt
    linarith
  have hlogu : T ≤ (x - 1) / C := by
    rw [← hTe]
    have h := Real.log_le_sub_one_of_pos (show 0 < Real.exp T from Real.exp_pos T)
    rw [Real.log_exp] at h
    linarith
  rw [hTe] at hstrict
  have hdiv : 0 < (x - 1) / C := div_pos hx1 (by linarith)
  have hfinal : 4 * T + 9 * ((x - 1) / C - 1) < x := by
    have hCu : 13 * ((x - 1) / C) < C * ((x - 1) / C) :=
      mul_lt_mul_of_pos_right hC hdiv
    have hCdiv : C * ((x - 1) / C) = x - 1 := by
      field_simp [show C ≠ 0 by linarith]
    nlinarith
  linarith

/-- Auxiliary strictly increasing function in the proof of FKM Lemma 12. -/
private noncomputable def sqrtLogAux (x : ℝ) : ℝ :=
  Real.sqrt x - (Real.sqrt x)⁻¹ - Real.log x

private theorem hasDerivAt_sqrtLogAux {x : ℝ} (hx : 0 < x) :
    HasDerivAt sqrtLogAux
      ((Real.sqrt x - 1) ^ 2 / (2 * x * Real.sqrt x)) x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsqrt := Real.hasDerivAt_sqrt hx.ne'
  have h := (hsqrt.sub (hsqrt.inv hs.ne')).sub (Real.hasDerivAt_log hx.ne')
  change HasDerivAt (fun x : ℝ => Real.sqrt x - (Real.sqrt x)⁻¹ - Real.log x) _ x
  convert h using 1
  have hsquare : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
  field_simp [hx.ne', hs.ne']
  nlinarith

private theorem sqrtLogAux_one : sqrtLogAux 1 = 0 := by
  simp [sqrtLogAux]

private theorem strictMonoOn_sqrtLogAux_one :
    StrictMonoOn sqrtLogAux (Set.Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 1)
  · intro x hx
    exact (hasDerivAt_sqrtLogAux (show 0 < x by
      have : 1 ≤ x := hx
      linarith)).continuousAt.continuousWithinAt
  · intro x hx
    simp only [interior_Ici, Set.mem_Ioi] at hx
    rw [(hasDerivAt_sqrtLogAux (by linarith : 0 < x)).deriv]
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    have hs1 : Real.sqrt x ≠ 1 := by
      intro heq
      have := congrArg (fun t : ℝ => t ^ 2) heq
      rw [Real.sq_sqrt (by linarith : 0 ≤ x)] at this
      norm_num at this
      linarith
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hs1))
      (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (by linarith : 0 < x)) hs)

private theorem strictMonoOn_sqrtLogAux_zero_one :
    StrictMonoOn sqrtLogAux (Set.Ioc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc 0 1)
  · intro x hx
    exact (hasDerivAt_sqrtLogAux (show 0 < x from hx.1)).continuousAt.continuousWithinAt
  · intro x hx
    simp only [interior_Ioc, Set.mem_Ioo] at hx
    rw [(hasDerivAt_sqrtLogAux hx.1).deriv]
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
    have hs1 : Real.sqrt x ≠ 1 := by
      intro heq
      have := congrArg (fun t : ℝ => t ^ 2) heq
      rw [Real.sq_sqrt hx.1.le] at this
      norm_num at this
      linarith [hx.2]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hs1))
      (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hx.1) hs)

private theorem sqrtLogAux_pos_of_one_lt {x : ℝ} (hx : 1 < x) :
    0 < sqrtLogAux x := by
  have h := strictMonoOn_sqrtLogAux_one (Set.mem_Ici.mpr (le_refl 1))
    (Set.mem_Ici.mpr hx.le) hx
  rwa [sqrtLogAux_one] at h

private theorem sqrtLogAux_neg_of_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    sqrtLogAux x < 0 := by
  have h := strictMonoOn_sqrtLogAux_zero_one (Set.mem_Ioc.mpr ⟨hx0, hx1.le⟩)
    (Set.mem_Ioc.mpr ⟨zero_lt_one, le_refl 1⟩) hx1
  rwa [sqrtLogAux_one] at h

private theorem log_sq_lt {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    (Real.log x) ^ 2 < (x - 1) ^ 2 / x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsquare : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
  have hid : (x - 1) ^ 2 / x = (Real.sqrt x - (Real.sqrt x)⁻¹) ^ 2 := by
    calc
      (x - 1) ^ 2 / x = ((Real.sqrt x) ^ 2 - 1) ^ 2 / (Real.sqrt x) ^ 2 := by
        rw [hsquare]
      _ = (Real.sqrt x - (Real.sqrt x)⁻¹) ^ 2 := by
        field_simp [hs.ne']
  rw [hid]
  rcases lt_or_gt_of_ne hx1 with hlt | hgt
  · have haux := sqrtLogAux_neg_of_lt_one hx hlt
    have hlog : Real.log x < 0 := Real.log_neg hx hlt
    have hsqrt : Real.sqrt x < 1 := by
      have h := Real.sqrt_lt_sqrt hx.le hlt
      simpa using h
    have hinv : 1 < (Real.sqrt x)⁻¹ := one_lt_inv₀ hs |>.mpr hsqrt
    have hA : Real.sqrt x - (Real.sqrt x)⁻¹ < 0 := by linarith
    have habs : |Real.log x| < |Real.sqrt x - (Real.sqrt x)⁻¹| := by
      rw [abs_of_neg hlog, abs_of_neg hA]
      dsimp [sqrtLogAux] at haux
      linarith
    have hsq := mul_self_lt_mul_self (abs_nonneg (Real.log x)) habs
    have hsq' : |Real.log x| ^ 2 < |Real.sqrt x - (Real.sqrt x)⁻¹| ^ 2 := by
      simpa only [pow_two] using hsq
    simpa only [sq_abs] using hsq'
  · have haux := sqrtLogAux_pos_of_one_lt hgt
    have hlog : 0 < Real.log x := Real.log_pos hgt
    have hsqrt : 1 < Real.sqrt x := by
      have h := Real.sqrt_lt_sqrt zero_le_one hgt
      simpa using h
    have hinv : (Real.sqrt x)⁻¹ < 1 := inv_lt_one₀ hs |>.mpr hsqrt
    have hA : 0 < Real.sqrt x - (Real.sqrt x)⁻¹ := by linarith
    have habs : |Real.log x| < |Real.sqrt x - (Real.sqrt x)⁻¹| := by
      rw [abs_of_pos hlog, abs_of_pos hA]
      dsimp [sqrtLogAux] at haux
      linarith
    have hsq := mul_self_lt_mul_self (abs_nonneg (Real.log x)) habs
    have hsq' : |Real.log x| ^ 2 < |Real.sqrt x - (Real.sqrt x)⁻¹| ^ 2 := by
      simpa only [pow_two] using hsq
    simpa only [sq_abs] using hsq'

/-- The logarithmic ratio whose strict decrease rules out nonzero critical
points in FKM's proof of Lemma 12. -/
private noncomputable def criticalRatio (x : ℝ) : ℝ :=
  (x - 1) * Real.log x / f x

private theorem hasDerivAt_criticalRatio {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    HasDerivAt criticalRatio
      (((Real.log x) ^ 2 - (x - 1) ^ 2 / x) / (f x) ^ 2) x := by
  have hf : f x ≠ 0 := (f_pos_of_ne_one hx.le hx1).ne'
  have hn := ((hasDerivAt_id x).sub_const 1).mul (Real.hasDerivAt_log hx.ne')
  have h := hn.div (hasDerivAt_f hx.ne') hf
  change HasDerivAt (fun x : ℝ => (x - 1) * Real.log x / f x) _ x
  convert h using 1
  · funext y
    simp only [Pi.div_apply, Pi.mul_apply, id_eq]
  · dsimp [f]
    field_simp [hx.ne', hf]
    ring

private theorem strictAntiOn_criticalRatio_one :
    StrictAntiOn criticalRatio (Set.Ioi 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 1)
  · intro x hx
    have hx' : 1 < x := hx
    exact (hasDerivAt_criticalRatio (by linarith : 0 < x)
      (by linarith : x ≠ 1)).continuousAt.continuousWithinAt
  · intro x hx
    simp only [interior_Ioi, Set.mem_Ioi] at hx
    rw [(hasDerivAt_criticalRatio (by linarith : 0 < x)
      (by linarith : x ≠ 1)).deriv]
    have hnum := log_sq_lt (by linarith : 0 < x) (by linarith : x ≠ 1)
    have hden : 0 < (f x) ^ 2 := sq_pos_of_pos (f_pos_of_ne_one
      (by linarith : 0 ≤ x) (by linarith : x ≠ 1))
    exact div_neg_of_neg_of_pos (sub_neg.mpr hnum) hden

private theorem strictAntiOn_criticalRatio_zero_one :
    StrictAntiOn criticalRatio (Set.Ioo 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
  · intro x hx
    exact (hasDerivAt_criticalRatio hx.1 (by linarith [hx.2] : x ≠ 1)
      ).continuousAt.continuousWithinAt
  · intro x hx
    simp only [interior_Ioo, Set.mem_Ioo] at hx
    rw [(hasDerivAt_criticalRatio hx.1 (by linarith [hx.2] : x ≠ 1)).deriv]
    have hnum := log_sq_lt hx.1 (by linarith [hx.2] : x ≠ 1)
    have hden : 0 < (f x) ^ 2 := sq_pos_of_pos (f_pos_of_ne_one
      hx.1.le (by linarith [hx.2] : x ≠ 1))
    exact div_neg_of_neg_of_pos (sub_neg.mpr hnum) hden

/-- The normalized ratio in FKM Lemma 12, with `γ` fixed. -/
private noncomputable def lemma12Ratio (γ x : ℝ) : ℝ :=
  f x / f (γ * x + 1 - γ)

private theorem hasDerivAt_lemma12Ratio {γ x : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1)
    (hx : 0 < x) (hx1 : x ≠ 1) :
    HasDerivAt (lemma12Ratio γ)
      ((Real.log x * f (γ * x + 1 - γ) -
        γ * Real.log (γ * x + 1 - γ) * f x) /
        (f (γ * x + 1 - γ)) ^ 2) x := by
  have hy1 : γ * x + 1 - γ ≠ 1 := by
    intro h
    have : γ * (x - 1) = 0 := by nlinarith
    exact hx1 (by
      have hg : γ ≠ 0 := hγ.ne'
      have := mul_eq_zero.mp this
      rcases this with hzero | hzero
      · exact (hg hzero).elim
      · linarith)
  have hy0 : 0 < γ * x + 1 - γ := by
    by_cases hxle : x ≤ 1
    · have hsum : 0 < (1 - γ) + γ * x :=
        add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hγ.le hx.le)
      nlinarith
    · have hxge : 1 ≤ x := le_of_not_ge hxle
      nlinarith [mul_le_mul_of_nonneg_left hxge hγ.le]
  have hfy : f (γ * x + 1 - γ) ≠ 0 :=
    (f_pos_of_ne_one hy0.le hy1).ne'
  have hinner : HasDerivAt (fun x : ℝ => γ * x + 1 - γ) γ x := by
    convert ((hasDerivAt_id x).const_mul γ).add_const (1 - γ) using 1
    · funext y
      simp only [id_eq]
      ring
    · ring
  have hden := (hasDerivAt_f hy0.ne').comp x hinner
  have h := (hasDerivAt_f hx.ne').div hden hfy
  change HasDerivAt (fun x : ℝ => f x / f (γ * x + 1 - γ)) _ x
  convert h using 1
  · funext y
    simp only [Function.comp_def, Pi.div_apply]
  · simp only [Function.comp_apply]
    ring

private theorem lemma12Ratio_zero {γ : ℝ} (_hγ : 0 < γ) (_hγ1 : γ < 1) :
    lemma12Ratio γ 0 = (f (1 - γ))⁻¹ := by
  simp [lemma12Ratio]

private theorem strictAntiOn_lemma12Ratio_zero_one {γ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) :
    StrictAntiOn (lemma12Ratio γ) (Set.Ico 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ico 0 1)
  · intro x hx
    by_cases hx0 : x = 0
    · subst x
      have hC : f (1 - γ) ≠ 0 := (f_pos_of_ne_one (by linarith : 0 ≤ 1 - γ)
        (by linarith : 1 - γ ≠ 1)).ne'
      have haff : ContinuousAt (fun x : ℝ => γ * x + 1 - γ) 0 := by fun_prop
      exact (continuous_f.continuousAt.div
        (continuous_f.continuousAt.comp haff)
        (by simpa [Function.comp_def] using hC)).continuousWithinAt
    · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      exact (hasDerivAt_lemma12Ratio hγ hγ1 hxpos
        (by linarith [hx.2] : x ≠ 1)).continuousAt.continuousWithinAt
  · intro x hx
    simp only [interior_Ico, Set.mem_Ioo] at hx
    rw [(hasDerivAt_lemma12Ratio hγ hγ1 hx.1 (by linarith [hx.2] : x ≠ 1)).deriv]
    let y : ℝ := γ * x + 1 - γ
    have hxy : x < y := by dsimp [y]; nlinarith
    have hy1 : y < 1 := by dsimp [y]; nlinarith
    have hy0 : 0 < y := by dsimp [y]; nlinarith [mul_nonneg hγ.le hx.1.le]
    have hk := strictAntiOn_criticalRatio_zero_one
      (Set.mem_Ioo.mpr ⟨hx.1, hx.2⟩) (Set.mem_Ioo.mpr ⟨hy0, hy1⟩) hxy
    have hfx : 0 < f x := f_pos_of_ne_one hx.1.le (by linarith [hx.2] : x ≠ 1)
    have hfy : 0 < f y := f_pos_of_ne_one hy0.le (by linarith : y ≠ 1)
    have hnum : Real.log x * f y - γ * Real.log y * f x < 0 := by
      dsimp [criticalRatio] at hk
      have hyδ : y - 1 = γ * (x - 1) := by dsimp [y]; ring
      rw [hyδ] at hk
      have hxδ : x - 1 < 0 := by linarith [hx.2]
      have hk' := mul_lt_mul_of_pos_right hk hfx
      have hk'' := mul_lt_mul_of_pos_right hk' hfy
      field_simp [hfx.ne', hfy.ne'] at hk''
      have hcross : Real.log x * f y < γ * Real.log y * f x := by
        apply (mul_lt_mul_left_of_neg hxδ).mp
        nlinarith
      linarith
    have hden : 0 < (f (γ * x + 1 - γ)) ^ 2 := by
      exact sq_pos_of_pos hfy
    exact div_neg_of_neg_of_pos hnum hden

/-- The decreasing normalization used on `x > 1` in Lemma 12. -/
private noncomputable def squareRatio (x : ℝ) : ℝ := f x / (x - 1) ^ 2

private noncomputable def logMeanAux (x : ℝ) : ℝ :=
  Real.log x - 2 * (x - 1) / (x + 1)

private theorem hasDerivAt_logMeanAux {x : ℝ} (hx : 0 < x) :
    HasDerivAt logMeanAux ((x - 1) ^ 2 / (x * (x + 1) ^ 2)) x := by
  have h := (Real.hasDerivAt_log hx.ne').sub
    (((hasDerivAt_const x 2).mul ((hasDerivAt_id x).sub_const 1)).div
      ((hasDerivAt_id x).add_const 1) (by linarith : x + 1 ≠ 0))
  change HasDerivAt (fun x : ℝ => Real.log x - 2 * (x - 1) / (x + 1)) _ x
  convert h using 1
  · funext y
    simp only [Pi.div_apply, Pi.sub_apply, Pi.mul_apply, id_eq]
  · simp only [id_eq, Pi.mul_apply] at h ⊢
    field_simp [hx.ne', (by linarith : x + 1 ≠ 0)]
    ring

private theorem logMeanAux_one : logMeanAux 1 = 0 := by
  simp [logMeanAux]

private theorem logMeanAux_pos_of_one_lt {x : ℝ} (hx : 1 < x) : 0 < logMeanAux x := by
  have hmono : StrictMonoOn logMeanAux (Set.Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 1)
    · intro y hy
      exact (hasDerivAt_logMeanAux (by linarith [show 1 ≤ y from hy] : 0 < y)
        ).continuousAt.continuousWithinAt
    · intro y hy
      simp only [interior_Ici, Set.mem_Ioi] at hy
      rw [(hasDerivAt_logMeanAux (by linarith : 0 < y)).deriv]
      have hyn : y - 1 ≠ 0 := by linarith
      positivity
  have h := hmono (Set.mem_Ici.mpr (le_refl 1)) (Set.mem_Ici.mpr hx.le) hx
  rwa [logMeanAux_one] at h

private theorem hasDerivAt_squareRatio {x : ℝ} (hx : 1 < x) :
    HasDerivAt squareRatio
      (((x - 1) * Real.log x - 2 * f x) / (x - 1) ^ 3) x := by
  have hne : (x - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  have hden := ((hasDerivAt_id x).sub_const 1).pow 2
  have h := (hasDerivAt_f (by linarith : x ≠ 0)).div hden hne
  change HasDerivAt (fun x : ℝ => f x / (x - 1) ^ 2) _ x
  convert h using 1
  · funext y
    simp only [Pi.div_apply, Pi.pow_apply, id_eq]
  · simp only [id_eq, Pi.pow_apply] at h ⊢
    field_simp [show x - 1 ≠ 0 by linarith]
    ring

private theorem strictAntiOn_squareRatio_one : StrictAntiOn squareRatio (Set.Ioi 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 1)
  · intro x hx
    exact (hasDerivAt_squareRatio hx).continuousAt.continuousWithinAt
  · intro x hx
    simp only [interior_Ioi, Set.mem_Ioi] at hx
    rw [(hasDerivAt_squareRatio hx).deriv]
    have hm := logMeanAux_pos_of_one_lt hx
    dsimp [logMeanAux] at hm
    have hxp : 0 < x + 1 := by linarith
    have hlog : 2 * (x - 1) < (x + 1) * Real.log x := by
      have hm' := mul_lt_mul_of_pos_right hm hxp
      field_simp [hxp.ne'] at hm'
      nlinarith
    have hnum : (x - 1) * Real.log x - 2 * f x < 0 := by
      dsimp [f]
      nlinarith
    have hden : 0 < (x - 1) ^ 3 := by positivity
    exact div_neg_of_neg_of_pos hnum hden

/-- FKM Lemma 12, arXiv:0905.3697 (4.19) and §5.6. Only the pointwise
inequality required by the extraction proof is asserted; no separate sharp
supremum theorem is needed. -/
theorem f_le_lemma12 {x γ r : ℝ} (hx0 : 0 ≤ x) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hγr : γ ≤ r) (hr1 : r ≤ 1) :
    f x ≤ (f (1 - γ))⁻¹ * f (r * x + 1 - r) := by
  have hC : 0 < f (1 - γ) := f_pos_of_ne_one (by linarith) (by linarith)
  have hbase : f x ≤ (f (1 - γ))⁻¹ * f (γ * x + 1 - γ) := by
    by_cases hxzero : x = 0
    · subst x
      simp [hC.ne']
    by_cases hx1 : x = 1
    · subst x
      simp
    by_cases hxlt : x < 1
    · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxzero)
      have hy0 : 0 < γ * x + 1 - γ := by
        nlinarith [mul_nonneg hγ0.le hx0]
      have hy1 : γ * x + 1 - γ ≠ 1 := by
        intro heq
        have heq' : γ * (x - 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp heq' with hz | hz
        · exact (hγ0.ne' hz).elim
        · exact hx1 (by linarith)
      have hfy : 0 < f (γ * x + 1 - γ) := f_pos_of_ne_one hy0.le hy1
      have hratio := strictAntiOn_lemma12Ratio_zero_one hγ0 hγ1
        (Set.mem_Ico.mpr ⟨le_refl 0, zero_lt_one⟩)
        (Set.mem_Ico.mpr ⟨hx0, hxlt⟩) hxpos
      rw [lemma12Ratio_zero hγ0 hγ1] at hratio
      dsimp [lemma12Ratio] at hratio
      have hle : f x / f (γ * x + 1 - γ) ≤ (f (1 - γ))⁻¹ := hratio.le
      exact (div_le_iff₀ hfy).mp hle
    · have hxgt : 1 < x := lt_of_le_of_ne (le_of_not_gt hxlt) (Ne.symm hx1)
      let y : ℝ := γ * x + 1 - γ
      have hygt : 1 < y := by dsimp [y]; nlinarith
      have hytx : y < x := by dsimp [y]; nlinarith
      have hsquare := strictAntiOn_squareRatio_one (Set.mem_Ioi.mpr hygt)
        (Set.mem_Ioi.mpr hxgt) hytx
      dsimp [squareRatio] at hsquare
      have hyδ : y - 1 = γ * (x - 1) := by dsimp [y]; ring
      rw [hyδ] at hsquare
      have hxδ : 0 < x - 1 := by linarith
      have hγsq : 0 < γ ^ 2 := sq_pos_of_pos hγ0
      have hstrong : γ ^ 2 * f x < f y := by
        have hpos : 0 < (γ * (x - 1)) ^ 2 := by positivity
        have hx2 : 0 < (x - 1) ^ 2 := sq_pos_of_pos hxδ
        have hcross := (div_lt_div_iff₀ hx2 hpos).mp hsquare
        have hcross' : (x - 1) ^ 2 * (γ ^ 2 * f x) < (x - 1) ^ 2 * f y := by
          calc
            (x - 1) ^ 2 * (γ ^ 2 * f x) = f x * (γ * (x - 1)) ^ 2 := by ring
            _ < f y * (x - 1) ^ 2 := hcross
            _ = (x - 1) ^ 2 * f y := by ring
        exact lt_of_mul_lt_mul_left hcross' hx2.le
      have hCsq : f (1 - γ) ≤ γ ^ 2 := by
        have h := f_le_sq_sub_one (show 0 ≤ 1 - γ by linarith)
        nlinarith
      have hfx : 0 ≤ f x := f_nonneg hx0
      rw [show (f (1 - γ))⁻¹ * f (γ * x + 1 - γ) =
        f y / f (1 - γ) by dsimp [y]; ring]
      apply (le_div_iff₀ hC).mpr
      nlinarith
  have hmono := f_comp_segment_mono hx0 hγ0.le (le_refl γ) hγr hr1
  have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hC.le)
  exact hbase.trans hmul

/-- FKM's extended objective value: `+∞` at zero, and `-log x + x - 1` for
positive arguments. This is the exact boundary convention of FKM §5.7. -/
noncomputable def FExtended (x : ℝ) : EReal :=
  if x = 0 then ⊤ else (-Real.log x + x - 1 : ℝ)

/-- The finite proxy is pointwise dominated by FKM's extended objective. -/
theorem F_le_FExtended (x : ℝ) : (F x : EReal) ≤ FExtended x := by
  by_cases hx : x = 0
  · simp [hx, F, FExtended]
  · simp only [FExtended, ite_eq_right hx, F_of_ne_zero hx]
    exact le_rfl

/-- FKM's extended objective is nonnegative on nonnegative arguments. -/
theorem FExtended_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ FExtended x := by
  by_cases hx0 : x = 0
  · simp [FExtended, hx0]
  · rw [FExtended, ite_eq_right hx0]
    have h := F_nonneg hx
    rw [F_of_ne_zero hx0] at h
    exact EReal.coe_le_coe_iff.mpr h

/-- The extended-real variational objective of FKM §5.7, with no real-valued
replacement for `F(0) = +∞`. -/
noncomputable def fkmMExtended (d : ℕ) (x : ℝ) : EReal :=
  sInf {s : EReal | ∃ q : HaarGaussian.ProbabilitySimplex d,
    x ≤ ∑ i, f ((d : ℝ) * q.1 i) ∧
    s = ∑ i, FExtended ((d : ℝ) * q.1 i)}

theorem fkmMExtended_bddBelow (d : ℕ) (x : ℝ) : BddBelow {s : EReal |
    ∃ q : HaarGaussian.ProbabilitySimplex d,
      x ≤ ∑ i, f ((d : ℝ) * q.1 i) ∧
      s = ∑ i, FExtended ((d : ℝ) * q.1 i)} := by
  refine ⟨0, ?_⟩
  rintro s ⟨q, hq, rfl⟩
  apply Finset.sum_nonneg
  intro i hi
  exact FExtended_nonneg (mul_nonneg (Nat.cast_nonneg d) (q.2.1 i))

theorem fkmMExtended_nonempty {d : ℕ} (hd : 0 < d) {x : ℝ}
    (_hx0 : 0 ≤ x) (hxd : x ≤ (d : ℝ) * Real.log d) :
    {s : EReal | ∃ q : HaarGaussian.ProbabilitySimplex d,
      x ≤ ∑ i, f ((d : ℝ) * q.1 i) ∧
      s = ∑ i, FExtended ((d : ℝ) * q.1 i)}.Nonempty := by
  refine ⟨∑ i, FExtended ((d : ℝ) * (vertexSimplex hd).1 i), vertexSimplex hd, ?_, rfl⟩
  rw [sum_f_vertex hd]
  exact hxd

/-- The real-valued proxy infimum is below FKM's extended-real infimum. -/
theorem fkmM_le_fkmMExtended {d : ℕ} (hd : 0 < d) {x : ℝ}
    (hx0 : 0 ≤ x) (hxd : x ≤ (d : ℝ) * Real.log d) :
    (fkmM d x : EReal) ≤ fkmMExtended d x := by
  apply le_csInf (fkmMExtended_nonempty hd hx0 hxd)
  rintro b ⟨q, hq, rfl⟩
  have hreal := fkmM_le_objective (x := x) q hq
  have hcast : (fkmM d x : EReal) ≤
      ((∑ i, F ((d : ℝ) * q.1 i) : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr hreal
  apply hcast.trans
  have hsum : ((∑ i, F ((d : ℝ) * q.1 i) : ℝ) : EReal) =
      ∑ i, (F ((d : ℝ) * q.1 i) : EReal) := by
    change Real.toERealAddHom (∑ i, F ((d : ℝ) * q.1 i)) =
      ∑ i, Real.toERealAddHom (F ((d : ℝ) * q.1 i))
    rw [← map_sum Real.toERealAddHom]
  rw [hsum]
  apply Finset.sum_le_sum
  intro i _
  exact F_le_FExtended _

/-- FKM Lemma 13 in its source extended-real form. The lower bound proved for
the proxy transfers upward to the extended objective; no identification of the
proxy with the extended infimum is claimed. -/
theorem fkmMExtended_lower_bound {d : ℕ} (hd : 0 < d) {x : ℝ}
    (hx : 2 * Real.exp 2 ≤ x) (hxd : x ≤ (d : ℝ) * Real.log d) :
    (Real.log (x - 1) - Real.log (2 * Real.exp 2 - 1) : EReal) ≤
      fkmMExtended d x := by
  have hx0 : 0 ≤ x := by
    have : 0 < Real.exp 2 := Real.exp_pos 2
    linarith
  have hreal := fkmM_lower_bound hd hx hxd
  have hcast : (Real.log (x - 1) - Real.log (2 * Real.exp 2 - 1) : EReal) ≤
      (fkmM d x : EReal) :=
    EReal.coe_le_coe_iff.mpr hreal
  exact hcast.trans (fkmM_le_fkmMExtended hd hx0 hxd)

end

end Tensorization.FKM
