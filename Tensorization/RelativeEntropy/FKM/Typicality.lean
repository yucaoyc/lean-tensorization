module

public import Tensorization.RelativeEntropy.FKM.Events
public import Tensorization.RelativeEntropy.FKM.Scalar

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.FKM

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace
  _root_.Matrix ComplexOrder Matrix.Norms.L2Operator Topology
open Tensorization Tensorization.HaarGaussian Tensorization.WishartLaw

noncomputable section

set_option maxHeartbeats 800000

/-- The operator norm of a Hermitian matrix is the supremum norm of its
real eigenvalue vector. -/
theorem opNorm_hermitian_eq_pi_norm {d : ℕ} {A : CMatrix d} (hA : A.IsHermitian) :
    ‖A‖ = ‖hA.eigenvalues‖ := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  have hmap := ((algebraMap_isometry ℝ ℂ).postcomp_pi).norm_map_of_map_zero
    (by ext; simp) hA.eigenvalues
  simpa only [Function.comp_def, RCLike.ofReal_alg] using hmap

/-- Sup norms on finite function spaces are invariant under reindexing. -/
theorem pi_norm_comp_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ ι) (f : ι → ℝ) : ‖fun i => f (e i)‖ = ‖f‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg f)]
    intro i
    exact norm_le_pi_norm f (e i)
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (fun i => f (e i)))]
    intro i
    have hi := norm_le_pi_norm (fun j => f (e j)) (e.symm i)
    simpa only [Equiv.apply_symm_apply] using hi

/-- Exact centered spectral formula.  In particular no perturbation (Weyl)
estimate is used to identify the typicality event. -/
theorem opNorm_centered_density_eq_pi_norm {d : ℕ} (ρ : DensityState d) :
    ‖ρ.1 - maximallyMixed d‖ =
      ‖fun i => (densitySpectrum ρ).1 i - (d : ℝ)⁻¹‖ := by
  let hρ := ρ.2.1.isHermitian
  let U := hρ.eigenvectorUnitary
  let q : Fin d → ℝ := hρ.eigenvalues
  let c : ℝ := (d : ℝ)⁻¹
  have hmax : maximallyMixed d = (Unitary.conjStarAlgAut ℂ (CMatrix d) U)
      (c • (1 : CMatrix d)) := by
    simp [maximallyMixed, Unitary.conjStarAlgAut_apply, U, c]
  have hshift : ρ.1 - maximallyMixed d =
      (Unitary.conjStarAlgAut ℂ (CMatrix d) U)
        (Matrix.diagonal (fun i => ((q i - c : ℝ) : ℂ))) := by
    dsimp only [U, q]
    conv_lhs => rw [hρ.spectral_theorem]
    rw [hmax, ← map_sub]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.diagonal_apply_eq, c, Complex.real_smul]
    · simp [hij]
  rw [hshift, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  have hreal : ‖fun i => ((q i - c : ℝ) : ℂ)‖ = ‖fun i => q i - c‖ :=
    ((algebraMap_isometry ℝ ℂ).postcomp_pi).norm_map_of_map_zero
      (by ext; simp) (fun i => q i - c)
  rw [hreal]
  let e : Fin d ≃ Fin d := (finCongr (Fintype.card_fin d).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))
  have hdens : (densitySpectrum ρ).1 = fun i => q (e i) := by
    funext i
    simp [q, e, densitySpectrum, spectrumOfHermitian, Matrix.IsHermitian.eigenvalues]
  rw [hdens]
  exact (pi_norm_comp_equiv e (fun i => q i - c)).symm

/-- The atypical operator-norm event is exactly a coordinate spectral event. -/
theorem centered_norm_le_iff {d : ℕ} (ρ : DensityState d) {R : ℝ} (hR : 0 ≤ R) :
    ‖ρ.1 - maximallyMixed d‖ ≤ R ↔
      ∀ i, |(densitySpectrum ρ).1 i - (d : ℝ)⁻¹| ≤ R := by
  rw [opNorm_centered_density_eq_pi_norm]
  simpa only [Real.norm_eq_abs] using
    (pi_norm_le_iff_of_nonneg hR (x := fun i =>
      (densitySpectrum ρ).1 i - (d : ℝ)⁻¹))

/-- Strict bad-event form of the exact centered spectral formula. -/
theorem centered_norm_gt_iff {d : ℕ} (ρ : DensityState d) {R : ℝ} (hR : 0 ≤ R) :
    R < ‖ρ.1 - maximallyMixed d‖ ↔
      ∃ i, R < |(densitySpectrum ρ).1 i - (d : ℝ)⁻¹| := by
  rw [← not_iff_not, not_lt, centered_norm_le_iff ρ hR]
  simp only [not_exists, not_lt]

private noncomputable def taylorF (x : ℝ) : ℝ := -Real.log x + x - 1

private noncomputable def taylorG (x : ℝ) : ℝ :=
  taylorF x - (x - 1) ^ 2 / 2 + (x - 1) ^ 3 / 3

private noncomputable def taylorH (x : ℝ) : ℝ := taylorF x - (x - 1) ^ 2 / 2

private theorem hasDerivAt_taylorF {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt taylorF (1 - x⁻¹) x := by
  unfold taylorF
  convert (Real.hasDerivAt_log hx).neg.add ((hasDerivAt_id x).sub_const 1) using 1
  case e'_8 => ext y; simp [id_eq]; ring
  case e'_9 => ring

private theorem hasDerivAt_taylorG₁ {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt taylorG (-x⁻¹ + x ^ 2 - 3 * x + 3) x := by
  unfold taylorG
  convert ((hasDerivAt_taylorF hx).sub
    (((hasDerivAt_id x).sub_const 1).pow 2 |>.div_const 2)).add
    (((hasDerivAt_id x).sub_const 1).pow 3 |>.div_const 3) using 1
  case e'_8 => ext y; simp [id_eq]
  case e'_9 => simp [id_eq]; ring

private theorem hasDerivAt_taylorG₂ {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => -y⁻¹ + y ^ 2 - 3 * y + 3) (x⁻¹ ^ 2 + 2 * x - 3) x := by
  convert (hasDerivAt_inv hx).neg.add
    (((hasDerivAt_id x).pow 2).sub
      (((hasDerivAt_id x).mul_const 3).sub_const 3)) using 1
  case e'_8 => ext y; simp [id_eq]; ring
  case e'_9 => simp [id_eq]; ring

private theorem hasDerivAt_taylorH₁ {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt taylorH (-x⁻¹ - x + 2) x := by
  unfold taylorH
  convert (hasDerivAt_taylorF hx).sub
    (((hasDerivAt_id x).sub_const 1).pow 2 |>.div_const 2) using 1
  case e'_8 => ext y; simp [id_eq]
  case e'_9 => simp [id_eq]; ring

private theorem hasDerivAt_taylorH₂ {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => -y⁻¹ - y + 2) (x⁻¹ ^ 2 - 1) x := by
  convert (hasDerivAt_inv hx).neg.sub ((hasDerivAt_id x).sub_const 2) using 1
  case e'_8 => ext y; simp [id_eq]; ring
  case e'_9 => simp

private theorem convex_taylorG : ConvexOn ℝ (Set.Ici 1) taylorG := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 1)
    (f' := fun x => -x⁻¹ + x ^ 2 - 3 * x + 3) (f'' := fun x => x⁻¹ ^ 2 + 2 * x - 3)
  · have hlog : ContinuousOn Real.log (Set.Ici 1) := Real.continuousOn_log.mono (by
      intro x hx
      have hx1 : (1 : ℝ) ≤ x := hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith)
    exact (((hlog.neg.add continuousOn_id).sub continuousOn_const).sub
      (((continuousOn_id.sub continuousOn_const).pow 2).div_const 2)).add
      (((continuousOn_id.sub continuousOn_const).pow 3).div_const 3)
  · intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_taylorG₁ (lt_trans zero_lt_one hx).ne').hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_taylorG₂ (lt_trans zero_lt_one hx).ne').hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx1' : 1 < x := hx
    have hx0 : 0 < x := by linarith
    have hx1 : 1 ≤ x := by linarith
    have hpoly : 0 ≤ 1 + 2 * x ^ 3 - 3 * x ^ 2 := by
      rw [show 1 + 2 * x ^ 3 - 3 * x ^ 2 = (x - 1) ^ 2 * (2 * x + 1) by ring]
      positivity
    have hcalc : 0 ≤ x⁻¹ ^ 2 + 2 * x - 3 := by
      have hmul : 0 ≤ (x⁻¹ ^ 2 + 2 * x - 3) * x ^ 2 := by
        convert hpoly using 1
        field_simp [hx0.ne']
      exact (mul_nonneg_iff_of_pos_right (by positivity : 0 < x ^ 2)).mp hmul
    exact hcalc

private theorem convex_taylorH : ConvexOn ℝ (Set.Ioc 0 1) taylorH := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioc 0 1)
    (f' := fun x => -x⁻¹ - x + 2) (f'' := fun x => x⁻¹ ^ 2 - 1)
  · have hlog : ContinuousOn Real.log (Set.Ioc 0 1) := Real.continuousOn_log.mono (by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact hx.1.ne')
    exact ((hlog.neg.add continuousOn_id).sub continuousOn_const).sub
      (((continuousOn_id.sub continuousOn_const).pow 2).div_const 2)
  · intro x hx
    rw [interior_Ioc] at hx
    exact (hasDerivAt_taylorH₁ hx.1.ne').hasDerivWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact (hasDerivAt_taylorH₂ hx.1.ne').hasDerivWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have hsq : x ^ 2 < 1 := by nlinarith
    have hinv : 1 ≤ x⁻¹ ^ 2 := by
      rw [show x⁻¹ ^ 2 = (x ^ 2)⁻¹ by simp]
      exact (one_le_inv₀ (by positivity)).mpr hsq.le
    linarith

/-- Valid Taylor lower bound on `0 < x`.  The cubic coefficient is `1/3`:
`F'''=-2/x³`.  This corrects the `1/6` printed in FKM (3.13); the stronger
range `d*t ≤ 1/2` below gives the same final `α` as FKM (4.4). -/
private theorem taylorF_lower {x : ℝ} (hx : 0 < x) :
    (x - 1) ^ 2 / 2 - |x - 1| ^ 3 / 3 ≤ taylorF x := by
  by_cases hx1 : x = 1
  · subst x
    norm_num [taylorF]
  rcases lt_or_gt_of_ne hx1 with hxlt | hxgt
  · have hslope := convex_taylorH.slope_le_of_hasDerivAt
      (show x ∈ Set.Ioc (0 : ℝ) 1 from ⟨hx, hxlt.le⟩)
      (show (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 from ⟨by norm_num, le_rfl⟩) hxlt
      (hasDerivAt_taylorH₁ (by norm_num : (1 : ℝ) ≠ 0))
    have hder : (-(1 : ℝ)⁻¹ - 1 + 2) = 0 := by norm_num
    rw [hder, slope_def_field] at hslope
    have hH1 : taylorH 1 = 0 := by norm_num [taylorH, taylorF]
    rw [hH1] at hslope
    have hnon : 0 ≤ taylorH x := by
      have hden : 0 < 1 - x := by linarith
      have hs : (0 - taylorH x) / (1 - x) ≤ 0 := hslope
      have hn := (div_le_iff₀ hden).mp hs
      linarith
    have habs : |x - 1| = 1 - x := by rw [abs_of_neg (sub_neg.mpr hxlt)]; ring
    rw [habs]
    have hcubic : 0 ≤ (1 - x) ^ 3 / 3 := by positivity
    dsimp [taylorH] at hnon
    linarith
  · have hslope := convex_taylorG.le_slope_of_hasDerivAt
      (show (1 : ℝ) ∈ Set.Ici (1 : ℝ) from le_rfl)
      (show x ∈ Set.Ici (1 : ℝ) from hxgt.le) hxgt
      (hasDerivAt_taylorG₁ (by norm_num : (1 : ℝ) ≠ 0))
    have hder : (-(1 : ℝ)⁻¹ + 1 ^ 2 - 3 * 1 + 3) = 0 := by norm_num
    rw [hder, slope_def_field] at hslope
    have hG1 : taylorG 1 = 0 := by norm_num [taylorG, taylorF]
    rw [hG1] at hslope
    have hnon : 0 ≤ taylorG x := by
      have hden : 0 < x - 1 := by linarith
      have hs : 0 ≤ (taylorG x - 0) / (x - 1) := hslope
      have hn := (le_div_iff₀ hden).mp hs
      linarith
    have habs : |x - 1| = x - 1 := abs_of_pos (sub_pos.mpr hxgt)
    rw [habs]
    dsimp [taylorG] at hnon
    linarith

private theorem taylorH_nonneg {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : 0 ≤ taylorH x := by
  by_cases heq : x = 1
  · subst x
    norm_num [taylorH, taylorF]
  have hxlt : x < 1 := lt_of_le_of_ne hx1 heq
  have hslope := convex_taylorH.slope_le_of_hasDerivAt
    (show x ∈ Set.Ioc (0 : ℝ) 1 from ⟨hx0, hx1⟩)
    (show (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 from ⟨by norm_num, le_rfl⟩) hxlt
    (hasDerivAt_taylorH₁ (by norm_num : (1 : ℝ) ≠ 0))
  have hder : (-(1 : ℝ)⁻¹ - 1 + 2) = 0 := by norm_num
  rw [hder, slope_def_field] at hslope
  have hH1 : taylorH 1 = 0 := by norm_num [taylorH, taylorF]
  rw [hH1] at hslope
  have hden : 0 < 1 - x := by linarith
  have hn := (div_le_iff₀ hden).mp hslope
  linarith

private theorem taylorF_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ taylorF x := by
  have hlog := Real.log_le_sub_one_of_pos hx
  dsimp [taylorF]
  linarith

private theorem monotoneOn_taylorF : MonotoneOn taylorF (Set.Ici 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
  · have hlog : ContinuousOn Real.log (Set.Ici 1) := Real.continuousOn_log.mono (by
      intro x hx
      have hx1 : (1 : ℝ) ≤ x := hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith)
    exact (hlog.neg.add continuousOn_id).sub continuousOn_const
  · intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_taylorF (lt_trans zero_lt_one hx).ne').differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx1 : 1 < x := hx
    rw [(hasDerivAt_taylorF (by linarith : x ≠ 0)).deriv]
    have hx0 : 0 < x := by linarith
    have hinv : x⁻¹ ≤ 1 := (inv_le_one₀ hx0).mpr hx1.le
    linarith

private theorem taylorF_three_halves_lower : 1 / 12 ≤ taylorF (3 / 2) := by
  have hlog : Real.log (3 / 2) < 5 / 12 := by
    rw [show (3 / 2 : ℝ) = 3 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
    have h2 := Real.log_two_gt_d9
    have h3 := Real.log_three_lt_d9
    norm_num at h2 h3 ⊢
    linarith
  dsimp [taylorF]
  norm_num at hlog ⊢
  linarith

private theorem simplex_coord_le_one {d : ℕ} (p : ProbabilitySimplex d) (i : Fin d) : p.1 i ≤ 1 := by
  calc
    p.1 i ≤ ∑ j, p.1 j := Finset.single_le_sum (fun j _ => p.2.1 j) (Finset.mem_univ i)
    _ = 1 := p.2.2

private theorem vandermondeSquared_le_one {d : ℕ} (p : ProbabilitySimplex d) :
    vandermondeSquared p.1 ≤ 1 := by
  unfold vandermondeSquared
  apply Finset.prod_le_one₀ (fun i _ => Finset.prod_nonneg fun j _ => sq_nonneg _)
  intro i _
  apply Finset.prod_le_one₀ (fun j _ => sq_nonneg _)
  intro j _
  have hi0 := p.2.1 i
  have hj0 := p.2.1 j
  have hi1 := simplex_coord_le_one p i
  have hj1 := simplex_coord_le_one p j
  nlinarith [sq_nonneg (p.1 j - p.1 i)]

private noncomputable def spectralF {d : ℕ} (p : ProbabilitySimplex d) (i : Fin d) : ℝ :=
  taylorF ((d : ℝ) * p.1 i)

private theorem sum_spectralF {d : ℕ} (p : ProbabilitySimplex d) :
    ∑ i, spectralF p i = -∑ i, Real.log ((d : ℝ) * p.1 i) := by
  simp only [spectralF, taylorF, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  rw [← Finset.mul_sum, p.2.2]
  simp

private theorem positive_power_product {d : ℕ} (hd : 0 < d) (p : ProbabilitySimplex d)
    (hp : ∀ i, 0 < p.1 i) (k : ℕ) :
    ∏ i, p.1 i ^ k = Real.exp (-(k : ℝ) * (∑ i, spectralF p i) -
      (k : ℝ) * d * Real.log d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlogmul (i : Fin d) : Real.log ((d : ℝ) * p.1 i) =
      Real.log d + Real.log (p.1 i) := Real.log_mul hdR.ne' (hp i).ne'
  calc
    ∏ i, p.1 i ^ k = ∏ i, Real.exp ((k : ℝ) * Real.log (p.1 i)) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Real.exp_nat_mul, Real.exp_log (hp i)]
    _ = Real.exp (∑ i, (k : ℝ) * Real.log (p.1 i)) := (Real.exp_sum _ _).symm
    _ = Real.exp ((k : ℝ) * ∑ i, Real.log (p.1 i)) := by rw [← Finset.mul_sum]
    _ = Real.exp (-(k : ℝ) * (∑ i, spectralF p i) -
        (k : ℝ) * d * Real.log d) := by
      congr 1
      rw [sum_spectralF]
      simp_rw [hlogmul]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring

private theorem normalized_wishart_density_le {n D : ℕ} (hDn : D + 1 ≤ n)
    (hN : wishartNormalizationThreshold (D + 1) ≤ n)
    (p : ProbabilitySimplex (D + 1)) (hp : ∀ i, 0 < p.1 i) {c : ℝ}
    (hc : c ≤ ∑ i, spectralF p i) :
    (wishartNormalizer n D)⁻¹ * wishartKernelReal n D p ≤
      Real.exp (((D + 1 : ℕ) : ℝ) ^ 2 * Real.log n - (n - (D + 1) : ℕ) * c) := by
  let d := D + 1
  let k := n - d
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hdpos : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hZ := wishartNormalizer_inv_le hN
  have hV := vandermondeSquared_le_one p
  have hprod := positive_power_product hdpos p hp k
  have hprod0 : 0 ≤ ∏ i, p.1 i ^ k := Finset.prod_nonneg fun i _ => pow_nonneg (p.2.1 i) _
  have hZ' : (wishartNormalizer n D)⁻¹ ≤
      (n : ℝ) ^ (d ^ 2) * (d : ℝ) ^ (d * k) := by
    simpa only [d, k, Nat.cast_add, Nat.cast_one] using hZ
  have hfirst : (wishartNormalizer n D)⁻¹ * wishartKernelReal n D p ≤
      ((n : ℝ) ^ (d ^ 2) * (d : ℝ) ^ (d * k)) * ∏ i, p.1 i ^ k := by
    rw [wishartKernelReal]
    calc
      (wishartNormalizer n D)⁻¹ * (vandermondeSquared p.1 * ∏ i, p.1 i ^ k) =
          ((wishartNormalizer n D)⁻¹ * vandermondeSquared p.1) * ∏ i, p.1 i ^ k := by ring
      _ ≤ (((n : ℝ) ^ (d ^ 2) * (d : ℝ) ^ (d * k)) * 1) * ∏ i, p.1 i ^ k := by
        apply mul_le_mul_of_nonneg_right _ hprod0
        exact mul_le_mul hZ' hV (vandermondeSquared_nonneg _) (by positivity)
      _ = _ := by ring
  have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast Nat.zero_le k
  have hexp : Real.exp (-(k : ℝ) * (∑ i, spectralF p i) - (k : ℝ) * d * Real.log d) ≤
      Real.exp (-(k : ℝ) * c - (k : ℝ) * d * Real.log d) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hc hk0
    linarith
  have hnpow : (n : ℝ) ^ (d ^ 2) = Real.exp ((d ^ 2 : ℕ) * Real.log n) := by
    rw [Real.exp_nat_mul, Real.exp_log hnR]
  have hdpow : (d : ℝ) ^ (d * k) = Real.exp ((d * k : ℕ) * Real.log d) := by
    rw [Real.exp_nat_mul, Real.exp_log hdR]
  calc
    _ ≤ ((n : ℝ) ^ (d ^ 2) * (d : ℝ) ^ (d * k)) * ∏ i, p.1 i ^ k := hfirst
    _ = ((n : ℝ) ^ (d ^ 2) * (d : ℝ) ^ (d * k)) *
        Real.exp (-(k : ℝ) * (∑ i, spectralF p i) - (k : ℝ) * d * Real.log d) := by rw [hprod]
    _ ≤ ((n : ℝ) ^ (d ^ 2) * (d : ℝ) ^ (d * k)) *
        Real.exp (-(k : ℝ) * c - (k : ℝ) * d * Real.log d) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = Real.exp (((D + 1 : ℕ) : ℝ) ^ 2 * Real.log n - (n - (D + 1) : ℕ) * c) := by
      rw [hnpow, hdpow, ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [d, k]
      push_cast
      ring

private theorem coordinate_spectralF_lower {d : ℕ} (hd : 0 < d)
    (p : ProbabilitySimplex d) (hp : ∀ i, 0 < p.1 i) (i : Fin d) {t : ℝ}
    (ht0 : 0 ≤ t) (htd : (d : ℝ) * t ≤ 1 / 2)
    (hdev : t < |p.1 i - (d : ℝ)⁻¹|) :
    ((d : ℝ) * t) ^ 2 / 3 ≤ ∑ j, spectralF p j := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hxpos : 0 < (d : ℝ) * p.1 i := mul_pos hdR (hp i)
  have hxdelta : (d : ℝ) * p.1 i - 1 = (d : ℝ) * (p.1 i - (d : ℝ)⁻¹) := by
    field_simp [hdR.ne']
  have habs : |(d : ℝ) * p.1 i - 1| = (d : ℝ) * |p.1 i - (d : ℝ)⁻¹| := by
    rw [hxdelta, abs_mul, abs_of_pos hdR]
  have hdev' : (d : ℝ) * t < |(d : ℝ) * p.1 i - 1| := by
    rw [habs]
    exact mul_lt_mul_of_pos_left hdev hdR
  have hT0 : 0 ≤ (d : ℝ) * t := mul_nonneg hdR.le ht0
  have htarget : ((d : ℝ) * t) ^ 2 / 3 ≤ spectralF p i := by
    change ((d : ℝ) * t) ^ 2 / 3 ≤ taylorF ((d : ℝ) * p.1 i)
    by_cases hx1 : (d : ℝ) * p.1 i < 1
    · have hquad : ((d : ℝ) * p.1 i - 1) ^ 2 / 2 ≤ taylorF ((d : ℝ) * p.1 i) := by
        have hn := taylorH_nonneg hxpos hx1.le
        dsimp [taylorH] at hn
        linarith
      have hsq : ((d : ℝ) * t) ^ 2 ≤ ((d : ℝ) * p.1 i - 1) ^ 2 := by
        have ha := abs_nonneg ((d : ℝ) * p.1 i - 1)
        simpa only [sq_abs] using ((sq_lt_sq₀ hT0 ha).mpr hdev').le
      nlinarith
    · have hxge : 1 ≤ (d : ℝ) * p.1 i := le_of_not_gt hx1
      by_cases hxmid : (d : ℝ) * p.1 i ≤ 3 / 2
      · have htay := taylorF_lower hxpos
        have habs0 : 0 ≤ |(d : ℝ) * p.1 i - 1| := abs_nonneg _
        have habsge : 0 ≤ (d : ℝ) * p.1 i - 1 := sub_nonneg.mpr hxge
        have habsmid : |(d : ℝ) * p.1 i - 1| ≤ 1 / 2 := by
          rw [abs_of_nonneg habsge]
          linarith
        have hTA : (d : ℝ) * t ≤ |(d : ℝ) * p.1 i - 1| := hdev'.le
        have hsq : ((d : ℝ) * t) ^ 2 ≤ |(d : ℝ) * p.1 i - 1| ^ 2 := by
          nlinarith
        have hmul : ((d : ℝ) * t) ^ 2 / 3 ≤
            |(d : ℝ) * p.1 i - 1| ^ 2 *
              (1 / 2 - |(d : ℝ) * p.1 i - 1| / 3) := by
          calc
            ((d : ℝ) * t) ^ 2 / 3 ≤ |(d : ℝ) * p.1 i - 1| ^ 2 / 3 := by gcongr
            _ ≤ |(d : ℝ) * p.1 i - 1| ^ 2 *
                (1 / 2 - |(d : ℝ) * p.1 i - 1| / 3) := by
              apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
              linarith
        calc
          ((d : ℝ) * t) ^ 2 / 3 ≤ |(d : ℝ) * p.1 i - 1| ^ 2 *
              (1 / 2 - |(d : ℝ) * p.1 i - 1| / 3) := hmul
          _ = |(d : ℝ) * p.1 i - 1| ^ 2 / 2 -
              |(d : ℝ) * p.1 i - 1| ^ 3 / 3 := by ring
          _ = ((d : ℝ) * p.1 i - 1) ^ 2 / 2 -
              |(d : ℝ) * p.1 i - 1| ^ 3 / 3 := by rw [sq_abs]
          _ ≤ taylorF ((d : ℝ) * p.1 i) := htay
      · have hxbig : 3 / 2 < (d : ℝ) * p.1 i := by linarith
        have hm := monotoneOn_taylorF
          (show (3 / 2 : ℝ) ∈ Set.Ici 1 by norm_num)
          (show (d : ℝ) * p.1 i ∈ Set.Ici 1 by exact hxge) hxbig.le
        have hmid := taylorF_three_halves_lower
        have hsmall : ((d : ℝ) * t) ^ 2 / 3 ≤ 1 / 12 := by nlinarith [sq_nonneg ((d : ℝ) * t)]
        exact hsmall.trans (hmid.trans hm)
  have hsum : spectralF p i ≤ ∑ j, spectralF p j :=
    Finset.single_le_sum (fun j _ => taylorF_nonneg (mul_pos hdR (hp j))) (Finset.mem_univ i)
  exact htarget.trans hsum

private theorem wishartSpectralMeasure_le_of_lower {n D : ℕ} (hDn : D + 1 < n)
    (hN : wishartNormalizationThreshold (D + 1) ≤ n) {s : Set (ProbabilitySimplex (D + 1))}
    (hs : MeasurableSet s) {c : ℝ}
    (hc : ∀ p ∈ s, (∀ i, 0 < p.1 i) → c ≤ ∑ i, spectralF p i) :
    wishartSpectralMeasure n D s ≤
      ENNReal.ofReal (Real.exp (((D + 1 : ℕ) : ℝ) ^ 2 * Real.log n -
        (n - (D + 1) : ℕ) * c) / (Nat.factorial D : ℝ)) := by
  have hnpos : 0 < n := by omega
  have hle : D + 1 ≤ n := by omega
  rw [wishartSpectralMeasure, withDensity_apply _ hs]
  let C : ℝ := Real.exp (((D + 1 : ℕ) : ℝ) ^ 2 * Real.log n - (n - (D + 1) : ℕ) * c)
  have hpoint (p : ProbabilitySimplex (D + 1)) (hp : p ∈ s) :
      ENNReal.ofReal ((wishartNormalizer n D)⁻¹ * wishartKernelReal n D p) ≤
        ENNReal.ofReal C := by
    by_cases hpos : ∀ i, 0 < p.1 i
    · exact ENNReal.ofReal_le_ofReal (normalized_wishart_density_le hle hN p hpos (hc p hp hpos))
    · push Not at hpos
      obtain ⟨i, hi⟩ := hpos
      have hi0 : p.1 i = 0 := le_antisymm hi (p.2.1 i)
      have hprod : ∏ j, p.1 j ^ (n - (D + 1)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        rw [hi0]
        exact zero_pow (by omega : n - (D + 1) ≠ 0)
      have hk : wishartKernelReal n D p = 0 := by
        rw [wishartKernelReal, hprod, mul_zero]
      rw [hk, mul_zero]
      exact ENNReal.ofReal_le_ofReal (by dsimp [C]; positivity)
  calc
    (∫⁻ p in s, ENNReal.ofReal ((wishartNormalizer n D)⁻¹ * wishartKernelReal n D p)
        ∂simplexReference D) ≤ ∫⁻ _p in s, ENNReal.ofReal C ∂simplexReference D := by
      apply setLIntegral_mono measurable_const
      intro p hp
      exact hpoint p hp
    _ = ENNReal.ofReal C * simplexReference D s := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal C * simplexReference D Set.univ := by
      have hC0 : 0 ≤ ENNReal.ofReal C := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.ofReal_le_ofReal (Real.exp_nonneg _)
      exact mul_le_mul_of_nonneg_left (measure_mono (Set.subset_univ s)) hC0
    _ = ENNReal.ofReal (C / (Nat.factorial D : ℝ)) := by
      rw [simplexReference_univ, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 1
      field_simp
      rfl

/-- Public FKM-`F` interface to the normalized Wishart density estimate.  This
is the form used by the upper probability bound: a uniform lower bound on the
objective over a measurable spectral event bounds its probability. -/
theorem wishartSpectralMeasure_le_of_sum_F_lower {n D : ℕ} (hDn : D + 1 < n)
    (hN : wishartNormalizationThreshold (D + 1) ≤ n) {s : Set (ProbabilitySimplex (D + 1))}
    (hs : MeasurableSet s) {c : ℝ}
    (hc : ∀ p ∈ s, (∀ i, 0 < p.1 i) →
      c ≤ ∑ i, F (((D + 1 : ℕ) : ℝ) * p.1 i)) :
    wishartSpectralMeasure n D s ≤
      ENNReal.ofReal (Real.exp (((D + 1 : ℕ) : ℝ) ^ 2 * Real.log n -
        (n - (D + 1) : ℕ) * c) / (Nat.factorial D : ℝ)) := by
  apply wishartSpectralMeasure_le_of_lower hDn hN hs
  intro p hp hpos
  have h := hc p hp hpos
  have hposd : (0 : ℝ) < (D + 1 : ℕ) := by positivity
  have hsum : (∑ i, spectralF p i) =
      ∑ i, F (((D + 1 : ℕ) : ℝ) * p.1 i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [spectralF, taylorF, F_of_pos (mul_pos hposd (hpos i))]
  rw [hsum]
  exact h

/-- One coordinate deviation event on the unordered probability simplex. -/
def CoordinateDeviation {d : ℕ} (t : ℝ) (i : Fin d) : Set (ProbabilitySimplex d) :=
  {p | t < |p.1 i - (d : ℝ)⁻¹|}

theorem measurableSet_coordinateDeviation {d : ℕ} (t : ℝ) (i : Fin d) :
    MeasurableSet (CoordinateDeviation t i) := by
  change MeasurableSet {p : ProbabilitySimplex d | t < ‖p.1 i - (d : ℝ)⁻¹‖}
  exact measurableSet_lt measurable_const
    (((measurable_pi_apply i).comp measurable_subtype_coe).sub measurable_const).norm

/-- The spectral union corresponding exactly to the complement of `Ball`. -/
def BadSpectrum (b : ℝ) (n d : ℕ) : Set (ProbabilitySimplex d) :=
  ⋃ i, CoordinateDeviation (b * Real.sqrt (Real.log n / n)) i

theorem measurableSet_badSpectrum (b : ℝ) (n d : ℕ) : MeasurableSet (BadSpectrum b n d) := by
  apply MeasurableSet.iUnion
  intro i
  exact measurableSet_coordinateDeviation _ _

theorem badSpectrum_permutationInvariant (b : ℝ) (n d : ℕ) :
    IsPermutationInvariant (BadSpectrum b n d) := by
  intro π p
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨π i, by simpa [CoordinateDeviation] using hi⟩
  · intro h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion.mpr ⟨π.symm i, by simpa [CoordinateDeviation] using hi⟩

/-- FKM Corollary 6 in the integrated Wishart law, with the valid `1/3`
Taylor coefficient and the stronger `d*t ≤ 1/2` range. -/
theorem wishartSpectralMeasure_coordinateDeviation_le {n D : ℕ} (hDn : D + 1 < n)
    (hN : wishartNormalizationThreshold (D + 1) ≤ n) (i : Fin (D + 1)) {t : ℝ}
    (ht0 : 0 ≤ t) (htd : (D + 1 : ℝ) * t ≤ 1 / 2) :
    wishartSpectralMeasure n D (CoordinateDeviation t i) ≤
      ENNReal.ofReal (Real.exp (((D + 1 : ℕ) : ℝ) ^ 2 * Real.log n -
        (n - (D + 1) : ℕ) * (((D + 1 : ℝ) * t) ^ 2 / 3)) / (Nat.factorial D : ℝ)) := by
  apply wishartSpectralMeasure_le_of_lower hDn hN (measurableSet_coordinateDeviation t i)
  intro p hp hpos
  have h := coordinate_spectralF_lower (by omega) p hpos i ht0
    (by simpa only [Nat.cast_add, Nat.cast_one] using htd) hp
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- Bad inputs are the complement of the good-input ball event. -/
def BadInputs (b : ℝ) {n D : ℕ} (q : ChannelPoint n D) : Set (CSphere n) :=
  (GoodInputs b q)ᶜ

theorem measurableSet_badInputs {n D : ℕ} (hn : 0 < n) (b : ℝ)
    (q : ChannelPoint n D) : MeasurableSet (BadInputs b q) :=
  (measurableSet_goodInputs hn b q).compl

/-- Fubini/Markov: the atypical-channel mass is at most twice the joint
bad-output mass. -/
theorem atypical_le_two_joint_bad {n D : ℕ} (hn : 0 < n) (b : ℝ) :
    randomUnitaryMeasure n D (Typical b)ᶜ ≤
      2 * randomUnitaryInputMeasure n D (randomComplementOutput ⁻¹' (Ball b n (D + 1))ᶜ) := by
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let K : Set (ChannelPoint n D × CSphere n) :=
    randomComplementOutput ⁻¹' (Ball b n (D + 1))ᶜ
  have hK : MeasurableSet K := measurable_randomComplementOutput (measurableSet_Ball b n (D + 1)).compl
  have hT : MeasurableSet (Typical b (n := n) (D := D))ᶜ := (measurableSet_Typical hn b).compl
  have hbadmeas : Measurable (fun q : ChannelPoint n D => complexSphereMeasure n (BadInputs b q)) := by
    have hm : Measurable (fun q : ChannelPoint n D => complexSphereMeasure n (Prod.mk q ⁻¹' K)) :=
      measurable_measure_prodMk_left hK
    exact hm
  have hsum (q : ChannelPoint n D) :
      complexSphereMeasure n (GoodInputs b q) + complexSphereMeasure n (BadInputs b q) = 1 := by
    rw [BadInputs, ← measure_union disjoint_compl_right (measurableSet_badInputs hn b q)]
    rw [Set.union_compl_self, complexSphereMeasure_univ hn]
  have hpoint (q : ChannelPoint n D) :
      (Typical b)ᶜ.indicator (1 : ChannelPoint n D → ℝ≥0∞) q ≤
        2 * complexSphereMeasure n (BadInputs b q) := by
    by_cases hq : q ∈ (Typical b)ᶜ
    · rw [Set.indicator_of_mem hq]
      have hgoodlt : complexSphereMeasure n (GoodInputs b q) < 1 / 2 := by
        exact lt_of_not_ge hq
      have hbad : (1 : ℝ≥0∞) / 2 ≤ complexSphereMeasure n (BadInputs b q) := by
        by_contra hn'
        have hbadlt : complexSphereMeasure n (BadInputs b q) < 1 / 2 := lt_of_not_ge hn'
        have hgoodtop : complexSphereMeasure n (GoodInputs b q) ≠ ∞ := measure_ne_top _ _
        have hbadtop : complexSphereMeasure n (BadInputs b q) ≠ ∞ := measure_ne_top _ _
        have hhalf : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
        have hgoodR := (ENNReal.toReal_lt_toReal hgoodtop hhalf).mpr hgoodlt
        have hbadR := (ENNReal.toReal_lt_toReal hbadtop hhalf).mpr hbadlt
        have hsumR := congrArg ENNReal.toReal (hsum q)
        rw [ENNReal.toReal_add hgoodtop hbadtop, ENNReal.toReal_one] at hsumR
        simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat] at hgoodR hbadR hsumR
        norm_num at hgoodR hbadR hsumR
        linarith
      calc
        (1 : ℝ≥0∞) = 2 * (1 / 2) := by
          rw [one_div, ENNReal.mul_inv_cancel] <;> norm_num
        _ ≤ 2 * complexSphereMeasure n (BadInputs b q) :=
          mul_le_mul_of_nonneg_left hbad (by norm_num)
    · rw [Set.indicator_of_notMem hq]
      exact bot_le
  calc
    randomUnitaryMeasure n D (Typical b)ᶜ =
        ∫⁻ q, (Typical b)ᶜ.indicator (1 : ChannelPoint n D → ℝ≥0∞) q
          ∂randomUnitaryMeasure n D := (lintegral_indicator_one hT).symm
    _ ≤ ∫⁻ q, 2 * complexSphereMeasure n (BadInputs b q) ∂randomUnitaryMeasure n D :=
      lintegral_mono hpoint
    _ = 2 * ∫⁻ q, complexSphereMeasure n (BadInputs b q) ∂randomUnitaryMeasure n D :=
      lintegral_const_mul 2 hbadmeas
    _ = 2 * randomUnitaryInputMeasure n D K := by
      rw [randomUnitaryInputMeasure, Measure.prod_apply hK]
      congr 1

/-- The full joint bad-output law, identified with the Wishart spectral law. -/
theorem joint_bad_eq_wishartSpectralMeasure {n D : ℕ} (hDn : D + 1 ≤ n)
    {b : ℝ} (hb : 0 ≤ b) :
    randomUnitaryInputMeasure n D (randomComplementOutput ⁻¹' (Ball b n (D + 1))ᶜ) =
      wishartSpectralMeasure n D (BadSpectrum b n (D + 1)) := by
  have hnpos : 0 < n := by omega
  let e : DensityState (D + 1) ≃ᵐ DensityState (D + 1) :=
    { toFun := densityStateTranspose
      invFun := densityStateTranspose
      left_inv := fun ρ => by apply Subtype.ext; exact Matrix.transpose_transpose ρ.1
      right_inv := fun ρ => by apply Subtype.ext; exact Matrix.transpose_transpose ρ.1
      measurable_toFun := measurable_densityStateTranspose
      measurable_invFun := measurable_densityStateTranspose }
  have houter' : AEMeasurable densitySpectrum
      (Measure.map randomComplementOutput (randomUnitaryInputMeasure n D)) := by
    rw [randomComplementOutput_map hnpos]
    apply e.measurableEmbedding.aemeasurable_map_iff.mpr
    convert aemeasurable_densitySpectrum hDn using 1
    funext ρ
    exact densitySpectrum_transpose ρ
  have houter : AEMeasurable (fun q => densitySpectrum (randomComplementOutput q))
      (randomUnitaryInputMeasure n D) :=
    houter'.comp_aemeasurable measurable_randomComplementOutput.aemeasurable
  have hset : (randomComplementOutput (n := n) (D := D)) ⁻¹' (Ball b n (D + 1))ᶜ =
      (fun q : ChannelPoint n D × CSphere n =>
        densitySpectrum ((randomComplementOutput (n := n) (D := D)) q)) ⁻¹'
        BadSpectrum b n (D + 1) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_compl_iff, Ball, Set.mem_ofPred_eq, not_le,
      BadSpectrum, Set.mem_iUnion, CoordinateDeviation]
    change (b * Real.sqrt (Real.log n / n) <
        ‖((randomComplementOutput (n := n) (D := D)) q).1 - maximallyMixed (D + 1)‖) ↔
      ∃ i, b * Real.sqrt (Real.log n / n) <
        |(densitySpectrum ((randomComplementOutput (n := n) (D := D)) q)).1 i -
          ((D + 1 : ℕ) : ℝ)⁻¹|
    exact centered_norm_gt_iff _ (mul_nonneg hb (Real.sqrt_nonneg _))
  rw [hset, ← Measure.map_apply_of_aemeasurable houter (measurableSet_badSpectrum b n (D + 1))]
  exact randomComplementOutput_spectral_apply hDn (measurableSet_badSpectrum b n (D + 1))
    (badSpectrum_permutationInvariant b n (D + 1))

/-- Union bound for the exact bad spectral event. -/
theorem badSpectrum_le_sum_coordinate {n D : ℕ} (hDn : D + 1 < n)
    (hN : wishartNormalizationThreshold (D + 1) ≤ n) {b : ℝ} (hb : 0 ≤ b)
    (htd : (D + 1 : ℝ) * (b * Real.sqrt (Real.log n / n)) ≤ 1 / 2) :
    wishartSpectralMeasure n D (BadSpectrum b n (D + 1)) ≤
      (D + 1 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (((D + 1 : ℕ) : ℝ) ^ 2 * Real.log n -
        (n - (D + 1) : ℕ) *
          (((D + 1 : ℝ) * (b * Real.sqrt (Real.log n / n))) ^ 2 / 3)) /
        (Nat.factorial D : ℝ)) := by
  let C : ℝ := Real.exp (((D + 1 : ℕ) : ℝ) ^ 2 * Real.log n -
    (n - (D + 1) : ℕ) * (((D + 1 : ℝ) * (b * Real.sqrt (Real.log n / n))) ^ 2 / 3)) /
    (Nat.factorial D : ℝ)
  have hcoord (i : Fin (D + 1)) : wishartSpectralMeasure n D
      (CoordinateDeviation (b * Real.sqrt (Real.log n / n)) i) ≤ ENNReal.ofReal C := by
    apply wishartSpectralMeasure_coordinateDeviation_le hDn hN i
      (mul_nonneg hb (Real.sqrt_nonneg _)) htd
  calc
    wishartSpectralMeasure n D (BadSpectrum b n (D + 1)) ≤
        ∑' i, wishartSpectralMeasure n D
          (CoordinateDeviation (b * Real.sqrt (Real.log n / n)) i) := measure_iUnion_le _
    _ = ∑ i, wishartSpectralMeasure n D
        (CoordinateDeviation (b * Real.sqrt (Real.log n / n)) i) := tsum_fintype _
    _ ≤ ∑ _i : Fin (D + 1), ENNReal.ofReal C := Finset.sum_le_sum fun i _ => hcoord i
    _ = (D + 1 : ℝ≥0∞) * ENNReal.ofReal C := by simp

/-- FKM's `α` in (4.4), written with real subtraction. -/
def typicalityAlpha (b : ℝ) (n d : ℕ) : ℝ :=
  b ^ 2 * ((n : ℝ) - (d : ℝ)) / (3 * (n : ℝ)) - 1

/-- A completely explicit sufficient eventual threshold for Lemma 9. -/
def typicalityThreshold (b : ℝ) (d : ℕ) : ℕ :=
  max (wishartNormalizationThreshold d) <| max (d + 1) <|
    max (Nat.ceil (b ^ 2 * (d : ℝ) / (b ^ 2 - 3)) + 1)
      (Nat.ceil ((4 * b * d) ^ 4) + 1)

private theorem log_le_two_sqrt {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 (zero_lt_one.trans_le hx)
  have hls := Real.log_le_sub_one_of_pos hs
  have hhalf := Real.log_sqrt hx0
  calc
    Real.log x = 2 * Real.log (Real.sqrt x) := by rw [hhalf]; ring
    _ ≤ 2 * (Real.sqrt x - 1) := by linarith
    _ ≤ 2 * Real.sqrt x := by linarith [Real.sqrt_nonneg x]

/-- The threshold implies all dimension and logarithmic side conditions used
in Lemma 9.  No assertion is made below this threshold. -/
theorem typicalityThreshold_spec {b : ℝ} {d n : ℕ} (hb : Real.sqrt 3 < b)
    (hN : typicalityThreshold b d ≤ n) :
    d < n ∧ 0 < typicalityAlpha b n d ∧
      (d : ℝ) * (b * Real.sqrt (Real.log n / n)) ≤ 1 / 2 ∧
      b ^ 2 * (d : ℝ) ^ 2 * Real.log n ≤ n := by
  rw [typicalityThreshold] at hN
  have hb0 : 0 ≤ b := (Real.sqrt_nonneg 3).trans hb.le
  have hb2 : 3 < b ^ 2 := by
    have hs := (sq_lt_sq₀ (Real.sqrt_nonneg 3) hb0).mpr hb
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hs
  have hd1 : d + 1 ≤ n := (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans hN)
  have hnormal : wishartNormalizationThreshold d ≤ n := (Nat.le_max_left _ _).trans hN
  have halphaN : Nat.ceil (b ^ 2 * (d : ℝ) / (b ^ 2 - 3)) + 1 ≤ n :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans hN))
  have hpowN : Nat.ceil ((4 * b * d) ^ 4) + 1 ≤ n :=
    (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans hN))
  have hn1 : 1 ≤ n := by omega
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hden : 0 < b ^ 2 - 3 := by linarith
  have hceilA : Nat.ceil (b ^ 2 * (d : ℝ) / (b ^ 2 - 3)) < n := by omega
  have hAle : b ^ 2 * (d : ℝ) / (b ^ 2 - 3) ≤ ((n - 1 : ℕ) : ℝ) :=
    Nat.ceil_le.mp (show Nat.ceil (b ^ 2 * (d : ℝ) / (b ^ 2 - 3)) ≤ n - 1 by omega)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
  rw [hcast] at hAle
  have hAn : b ^ 2 * (d : ℝ) / (b ^ 2 - 3) < n := by linarith
  have hmul : b ^ 2 * (d : ℝ) < (b ^ 2 - 3) * n := by
    simpa only [mul_comm] using (div_lt_iff₀ hden).mp hAn
  have halpha : 0 < typicalityAlpha b n d := by
    rw [typicalityAlpha]
    have hfrac : 1 < b ^ 2 * ((n : ℝ) - d) / (3 * n) := by
      apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * n)).mpr
      linear_combination hmul
    linarith
  have hceilP : Nat.ceil ((4 * b * d) ^ 4) < n := by omega
  have hPle : (4 * b * d) ^ 4 ≤ ((n - 1 : ℕ) : ℝ) :=
    Nat.ceil_le.mp (show Nat.ceil ((4 * b * d) ^ 4) ≤ n - 1 by omega)
  rw [hcast] at hPle
  have hPn : (4 * b * d) ^ 4 < n := by linarith
  have hX0 : 0 ≤ 4 * b * d := by positivity
  have hXsqrt : (4 * b * d) ^ 2 < Real.sqrt n := by
    have hs := Real.sqrt_lt_sqrt (pow_nonneg hX0 4) hPn
    rw [show (4 * b * d) ^ 4 = ((4 * b * d) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg (4 * b * d))] at hs
    exact hs
  have h16 : 16 * b ^ 2 * (d : ℝ) ^ 2 ≤ Real.sqrt n := by
    have heq : (4 * b * d) ^ 2 = 16 * b ^ 2 * (d : ℝ) ^ 2 := by ring
    rw [heq] at hXsqrt
    exact hXsqrt.le
  have hlog := log_le_two_sqrt hn1R
  have hcoef : 0 ≤ b ^ 2 * (d : ℝ) ^ 2 := by positivity
  have hmulLog := mul_le_mul_of_nonneg_left hlog hcoef
  have hmul16 := mul_le_mul_of_nonneg_right h16 (Real.sqrt_nonneg n)
  have hsqrn : Real.sqrt n ^ 2 = n := Real.sq_sqrt hnR.le
  have hmain : b ^ 2 * (d : ℝ) ^ 2 * Real.log n ≤ n / 8 := by
    nlinarith
  have hlogle : b ^ 2 * (d : ℝ) ^ 2 * Real.log n ≤ n := by nlinarith
  have hR0 : 0 ≤ b * Real.sqrt (Real.log n / n) :=
    mul_nonneg hb0 (Real.sqrt_nonneg _)
  have hdiv0 : 0 ≤ Real.log n / n := div_nonneg (Real.log_nonneg hn1R) hnR.le
  have hsquare : ((d : ℝ) * (b * Real.sqrt (Real.log n / n))) ^ 2 =
      b ^ 2 * (d : ℝ) ^ 2 * (Real.log n / n) := by
    calc
      ((d : ℝ) * (b * Real.sqrt (Real.log n / n))) ^ 2 =
          b ^ 2 * (d : ℝ) ^ 2 * (Real.sqrt (Real.log n / n)) ^ 2 := by ring
      _ = b ^ 2 * (d : ℝ) ^ 2 * (Real.log n / n) := by rw [Real.sq_sqrt hdiv0]
  have hfrac : b ^ 2 * (d : ℝ) ^ 2 * (Real.log n / n) ≤ 1 / 8 := by
    rw [show b ^ 2 * (d : ℝ) ^ 2 * (Real.log n / n) =
      (b ^ 2 * (d : ℝ) ^ 2 * Real.log n) / n by ring]
    apply (div_le_iff₀ hnR).mpr
    nlinarith
  have hscale : (d : ℝ) * (b * Real.sqrt (Real.log n / n)) ≤ 1 / 2 := by
    apply (sq_le_sq₀ (mul_nonneg (by positivity : (0 : ℝ) ≤ d) hR0)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
    rw [hsquare]
    norm_num at hfrac ⊢
    nlinarith
  exact ⟨by omega, halpha, by simpa only [Nat.cast_add, Nat.cast_one] using hscale,
    by simpa only [Nat.cast_add, Nat.cast_one] using hlogle⟩

/-- **FKM Lemma 9 (4.3--4.4)**.  The eventual threshold is explicit, and the
statement makes no small-`n` claim. -/
theorem typicality_bound {n D : ℕ} (hb : Real.sqrt 3 < b)
    (hN : typicalityThreshold b (D + 1) ≤ n) :
    randomUnitaryMeasure n D (Typical b)ᶜ ≤
      ENNReal.ofReal (2 * (D + 1) / (Nat.factorial D : ℝ) *
        Real.exp (-typicalityAlpha b n (D + 1) * ((D + 1 : ℕ) : ℝ) ^ 2 * Real.log n)) := by
  obtain ⟨hDn, halpha, htd, hlogle⟩ := typicalityThreshold_spec hb hN
  have hle : D + 1 ≤ n := by omega
  have hnormal : wishartNormalizationThreshold (D + 1) ≤ n := (Nat.le_max_left _ _).trans hN
  have hb0 : 0 ≤ b := (Real.sqrt_nonneg 3).trans hb.le
  have h₁ := atypical_le_two_joint_bad (n := n) (D := D) (by omega : 0 < n) b
  rw [joint_bad_eq_wishartSpectralMeasure hle hb0] at h₁
  have h₂ := badSpectrum_le_sum_coordinate hDn hnormal hb0
    (by simpa only [Nat.cast_add, Nat.cast_one] using htd)
  let C : ℝ := Real.exp (((D + 1 : ℕ) : ℝ) ^ 2 * Real.log n -
    (n - (D + 1) : ℕ) *
      (((D + 1 : ℝ) * (b * Real.sqrt (Real.log n / n))) ^ 2 / 3)) / (Nat.factorial D : ℝ)
  calc
    randomUnitaryMeasure n D (Typical b)ᶜ ≤
        2 * wishartSpectralMeasure n D (BadSpectrum b n (D + 1)) := h₁
    _ ≤ 2 * ((D + 1 : ℝ≥0∞) * ENNReal.ofReal C) :=
      mul_le_mul_of_nonneg_left h₂ (by norm_num)
    _ = ENNReal.ofReal (2 * (D + 1) * C) := by
      rw [ENNReal.ofReal_mul (by
        have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
        exact mul_nonneg (by norm_num) (add_nonneg hD zero_le_one) : (0 : ℝ) ≤ 2 * (D + 1)),
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat, ENNReal.ofReal_add (Nat.cast_nonneg D) zero_le_one,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      ring
    _ = ENNReal.ofReal (2 * (D + 1) / (Nat.factorial D : ℝ) *
        Real.exp (-typicalityAlpha b n (D + 1) * ((D + 1 : ℕ) : ℝ) ^ 2 * Real.log n)) := by
      congr 1
      dsimp [C, typicalityAlpha]
      have hnpos : 0 < n := by omega
      have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
      have hn1 : 1 ≤ n := by omega
      have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hdiv0 : 0 ≤ Real.log n / n := div_nonneg (Real.log_nonneg hn1R) hnR.le
      simp only [mul_pow, Real.sq_sqrt hdiv0, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
      field_simp [hnR.ne', Nat.factorial_ne_zero]
      ring_nf

end

end Tensorization.FKM
