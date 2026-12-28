module

public import Tensorization.RelativeEntropy.FKM.Typicality
public import Tensorization.Analysis.Fannes
public import Tensorization.Analysis.HermitianPerturbation

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.FKM

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace
  _root_.Matrix ComplexOrder Matrix.Norms.L2Operator Topology
open Tensorization Tensorization.HaarGaussian Tensorization.WishartLaw

noncomputable section

set_option maxHeartbeats 1000000

/-- The exact entropy form of the FKM `f`-objective, including zero simplex
coordinates. -/
theorem sum_f_simplex {d : ℕ} (hd : 0 < d) (q : ProbabilitySimplex d) :
    ∑ i, f ((d : ℝ) * q.1 i) =
      (d : ℝ) * Real.log d - (d : ℝ) * finiteEntropy q.1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hterm (i : Fin d) : f ((d : ℝ) * q.1 i) =
      (d : ℝ) * q.1 i * Real.log d - (d : ℝ) * Real.negMulLog (q.1 i) -
        (d : ℝ) * q.1 i + 1 := by
    by_cases hi : q.1 i = 0
    · simp [hi, f, Real.negMulLog]
    · rw [f, Real.log_mul hdR.ne' hi]
      dsimp [Real.negMulLog]
      ring
  have hlogsum : ∑ i, (d : ℝ) * q.1 i * Real.log d = (d : ℝ) * Real.log d := by
    calc
      (∑ i, (d : ℝ) * q.1 i * Real.log d) =
          ∑ i, ((d : ℝ) * Real.log d) * q.1 i := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ((d : ℝ) * Real.log d) * ∑ i, q.1 i := (Finset.mul_sum _ _ _).symm
      _ = (d : ℝ) * Real.log d := by rw [q.2.2, mul_one]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    q.2.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hlogsum, show (∑ i, Real.negMulLog (q.1 i)) = finiteEntropy q.1 from rfl]
  ring

/-- The reindexing between the public simplex-valued density spectrum and
Mathlib's Hermitian eigenvalue vector. -/
private def spectrumReindex (d : ℕ) : Fin d ≃ Fin d :=
  (finCongr (Fintype.card_fin d).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))

private theorem densitySpectrum_apply_eigenvalues {d : ℕ} (ρ : DensityState d)
    (i : Fin d) : (densitySpectrum ρ).1 i =
      ρ.2.1.isHermitian.eigenvalues (spectrumReindex d i) := by
  simp [densitySpectrum, spectrumOfHermitian, Matrix.IsHermitian.eigenvalues,
    spectrumReindex]

/-- Entropy depends only on the simplex-valued density spectrum. -/
theorem vonNeumannEntropy_eq_finiteEntropy_densitySpectrum {d : ℕ}
    (ρ : DensityState d) :
    vonNeumannEntropy ρ.1 = finiteEntropy (densitySpectrum ρ).1 := by
  rw [vonNeumannEntropy_eq_sum_negMulLog_eigenvalues ρ.1 ρ.2.1.isHermitian]
  let e := spectrumReindex d
  calc
    (∑ i, Real.negMulLog (ρ.2.1.isHermitian.eigenvalues i)) =
        ∑ i, Real.negMulLog (ρ.2.1.isHermitian.eigenvalues (e i)) :=
      (Equiv.sum_comp e fun i => Real.negMulLog (ρ.2.1.isHermitian.eigenvalues i)).symm
    _ = ∑ i, Real.negMulLog ((densitySpectrum ρ).1 i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [densitySpectrum_apply_eigenvalues]
    _ = finiteEntropy (densitySpectrum ρ).1 := rfl

/-- The objective of a density state is `d log d - d S(ρ)`. -/
theorem sum_f_densitySpectrum {d : ℕ} (hd : 0 < d) (ρ : DensityState d) :
    ∑ i, f ((d : ℝ) * (densitySpectrum ρ).1 i) =
      (d : ℝ) * Real.log d - (d : ℝ) * vonNeumannEntropy ρ.1 := by
  rw [sum_f_simplex hd, vonNeumannEntropy_eq_finiteEntropy_densitySpectrum]

/-- FKM's low-entropy condition is exactly a lower bound on the
`f`-objective. -/
theorem le_sum_f_of_mem_lowEntropy {d : ℕ} (hd : 0 < d) {h : ℝ}
    {ρ : DensityState d} (hρ : ρ ∈ LowEntropy h d) :
    h ≤ ∑ i, f ((d : ℝ) * (densitySpectrum ρ).1 i) := by
  rw [sum_f_densitySpectrum hd]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdiv : (d : ℝ) * (h / (d : ℝ)) = h := by field_simp
  have hmul := mul_le_mul_of_nonneg_left hρ hdR.le
  nlinarith

/-- Spectrum of an affine Hermitian transform with a strictly positive linear
coefficient.  The proof uses the same eigenbasis and preserves the descending
order, so no unsorted root-list comparison is involved. -/
private theorem spectrumOfHermitian_affine {d : ℕ} {A : CMatrix d}
    (hA : A.IsHermitian) {r s : ℝ} (hr : 0 < r)
    (hB : (((r : ℂ) • A + (s : ℂ) • (1 : CMatrix d))).IsHermitian) :
    spectrumOfHermitian hB = fun i => r * spectrumOfHermitian hA i + s := by
  let B : CMatrix d := (r : ℂ) • A + (s : ℂ) • (1 : CMatrix d)
  let Φ := Unitary.conjStarAlgAut ℂ (CMatrix d) hA.eigenvectorUnitary
  have hspec : B = Φ (Matrix.diagonal
      (Complex.ofReal ∘ fun i => r * hA.eigenvalues i + s)) := by
    calc
      B = (r : ℂ) • Φ (Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues)) +
          (s : ℂ) • Φ (1 : CMatrix d) := by
        dsimp [B]
        conv_lhs => rw [hA.spectral_theorem]
        simp only [map_one, Φ]
        rfl
      _ = Φ ((r : ℂ) • Matrix.diagonal (Complex.ofReal ∘ hA.eigenvalues) +
          (s : ℂ) • (1 : CMatrix d)) := by rw [map_add, map_smul, map_smul]
      _ = Φ (Matrix.diagonal
          (Complex.ofReal ∘ fun i => r * hA.eigenvalues i + s)) := by
        congr 1
        ext i j
        by_cases hij : i = j
        · subst j
          simp [Matrix.diagonal_apply_eq, Complex.real_smul]
        · simp [hij]
  have hchar : B.charpoly =
      ∏ i, (Polynomial.X - Polynomial.C ((r * hA.eigenvalues i + s : ℝ) : ℂ)) := by
    conv_lhs => rw [hspec, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc]
    simp [Matrix.charpoly_diagonal]
  have hroots : B.charpoly.roots =
      Multiset.map (Complex.ofReal ∘ fun i => r * hA.eigenvalues i + s) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp [Polynomial.roots_X_sub_C, -Complex.ofReal_add, -Complex.ofReal_mul]
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero,
        -Complex.ofReal_add, -Complex.ofReal_mul]
  have hreA : A.charpoly.roots.map RCLike.re =
      Multiset.map hA.eigenvalues Finset.univ.val := by
    rw [hA.roots_charpoly_eq_eigenvalues]
    simp [Function.comp_def]
  have hreB : B.charpoly.roots.map RCLike.re =
      Multiset.map (fun i => r * hA.eigenvalues i + s) Finset.univ.val := by
    rw [hroots]
    simp [Function.comp_def]
  have hsortMap := Multiset.map_sort (fun x : ℝ => r * x + s)
    (A.charpoly.roots.map RCLike.re) (· ≥ ·) (· ≥ ·) (by
      intro a _ha b _hb
      change b ≤ a ↔ r * b + s ≤ r * a + s
      rw [add_le_add_iff_right]
      exact (mul_le_mul_iff_of_pos_left hr).symm)
  rw [hA.sort_roots_charpoly_eq_eigenvalues₀] at hsortMap
  have hmult : Multiset.map (fun x : ℝ => r * x + s) (A.charpoly.roots.map RCLike.re) =
      B.charpoly.roots.map RCLike.re := by
    rw [hreA, hreB]
    simp [Function.comp_def]
  rw [hmult, hB.sort_roots_charpoly_eq_eigenvalues₀] at hsortMap
  have hEig : hB.eigenvalues₀ = fun i => r * hA.eigenvalues₀ i + s := by
    apply List.ofFn_injective
    rw [← hsortMap]
    simp [List.map_ofFn, Function.comp_def]
  funext i
  exact congrFun hEig _

/-- Spectrum along the segment from the maximally mixed state. -/
private theorem densitySpectrum_mixState {d : ℕ} (_hd : 0 < d)
    (ρ : DensityState d) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (densitySpectrum (mixState ρ r hr.le hr1)).1 = fun i =>
      r * (densitySpectrum ρ).1 i + (1 - r) / (d : ℝ) := by
  let s : ℝ := (1 - r) / (d : ℝ)
  let B : CMatrix d := (r : ℂ) • ρ.1 + (s : ℂ) • (1 : CMatrix d)
  have hB : B.IsHermitian := by
    apply Matrix.IsHermitian.add
    · exact ρ.2.1.isHermitian.smul (by
        change (starRingEnd ℂ) (r : ℂ) = (r : ℂ)
        exact Complex.conj_ofReal r)
    · exact Matrix.isHermitian_one.smul (by
        change (starRingEnd ℂ) (s : ℂ) = (s : ℂ)
        exact Complex.conj_ofReal s)
  have hmat : (mixState ρ r hr.le hr1).1 = B := by
    ext i j
    simp [mixState, mixMatrix, maximallyMixed, B, s, Complex.real_smul]
    ring
  let σ : DensityState d := ⟨B, by
    rw [← hmat]
    exact (mixState ρ r hr.le hr1).2⟩
  have hstate : mixState ρ r hr.le hr1 = σ := by
    apply Subtype.ext
    exact hmat
  rw [hstate]
  change spectrumOfHermitian hB = fun i => r * spectrumOfHermitian ρ.2.1.isHermitian i + s
  exact spectrumOfHermitian_affine ρ.2.1.isHermitian hr hB

/-- Sorted Weyl comparison transported to the simplex-valued spectrum. -/
theorem abs_densitySpectrum_sub_le {d : ℕ} {θ σ : DensityState d}
    {δ : ℝ} (hδ : ‖θ.1 - σ.1‖ ≤ δ) (i : Fin d) :
    |(densitySpectrum θ).1 i - (densitySpectrum σ).1 i| ≤ δ := by
  rw [densitySpectrum_apply_eigenvalues, densitySpectrum_apply_eigenvalues]
  exact (abs_eigenvalue_sub_le_opNorm θ.2.1.isHermitian σ.2.1.isHermitian
    (spectrumReindex d i)).trans hδ

/-- On the Fannes range, the totalized entropy error is monotone.  The value
at zero is handled by continuity, not by differentiating the singular
logarithm there. -/
private theorem monotoneOn_fkmEta_small {d : ℕ} (hd : 1 ≤ d) :
    MonotoneOn (fkmEta d) (Set.Icc 0 (1 / Real.exp 1)) := by
  have heq : fkmEta d = fun ε : ℝ =>
      (d : ℝ) * (ε * Real.log d - ε * Real.log ε) := by
    funext ε
    by_cases hε : ε = 0
    · simp [fkmEta, hε]
    · rw [fkmEta, Real.log_div (by norm_num : (1 : ℝ) ≠ 0) hε]
      simp only [Real.log_one, zero_sub]
      ring
  rw [heq]
  have hderiv {x : ℝ} (hx : x ≠ 0) :
      HasDerivAt (fun ε : ℝ => (d : ℝ) * (ε * Real.log d - ε * Real.log ε))
        ((d : ℝ) * (Real.log d - (Real.log x + 1))) x := by
    convert (((hasDerivAt_id x).mul_const (Real.log d)).sub
      (Real.hasDerivAt_mul_log hx)).const_mul (d : ℝ) using 1
    case e'_8 =>
      ext y
      simp only [id_eq, Pi.sub_apply]
    case e'_9 => ring
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / Real.exp 1))
  · exact (continuous_const.mul
      ((continuous_id.mul continuous_const).sub Real.continuous_mul_log)).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (hderiv hx.1.ne').differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hderiv hx.1.ne').deriv]
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hd0 : (0 : ℝ) ≤ d := zero_le_one.trans hdR
    have hlogd : 0 ≤ Real.log d := Real.log_nonneg hdR
    have hloge : Real.log (1 / Real.exp 1) = -1 := by
      rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (Real.exp_pos 1).ne',
        Real.log_one, Real.log_exp]
      ring
    have hlog : Real.log x ≤ -1 := by
      have h := Real.log_le_log hx.1 hx.2.le
      rwa [hloge] at h
    exact mul_nonneg hd0 (by linarith)

/-- Deterministic FKM §4.3 estimate on the union of tubes.  Lemma 12 is applied
to the exact segment spectrum; sorted Weyl and finite Fannes then control the
actual output spectrum. -/
theorem tubeUnion_sum_f_lower {γ b h t : ℝ} {n d : ℕ}
    (hd : 0 < d) (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht : 0 ≤ t)
    (hscale : fkmTubeScale d t n ≤ 1 / Real.exp 1)
    {θ : DensityState d} (hθ : θ ∈ TubeUnion γ b h t n d) :
    h * f (1 - γ) - fkmEta d (fkmTubeScale d t n) ≤
      ∑ i, f ((d : ℝ) * (densitySpectrum θ).1 i) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rcases hθ with ⟨ρ, hρ, r, hr, hr0, hθnorm⟩
  let σ : DensityState d := mixState ρ r hr0 hr.2
  let z : ProbabilitySimplex d := densitySpectrum θ
  let y : ProbabilitySimplex d := densitySpectrum σ
  have hrpos : 0 < r := hγ0.trans_le hr.1
  have hcoord (i : Fin d) : |z.1 i - y.1 i| ≤
      t * Real.sqrt ((d : ℝ) * Real.log n / n) := by
    exact abs_densitySpectrum_sub_le (θ := θ) (σ := σ) hθnorm i
  have hε : fkmEpsilonM z.1 y.1 ≤ fkmTubeScale d t n :=
    fkmEpsilonM_le_tubeScale hcoord
  have hε0 : 0 ≤ fkmEpsilonM z.1 y.1 := by
    change 0 ≤ ∑ i, |z.1 i - y.1 i|
    positivity
  have hscale0 : 0 ≤ fkmTubeScale d t n := by
    dsimp [fkmTubeScale]
    positivity
  have hsmall : fkmEpsilonM z.1 y.1 ≤ 1 / Real.exp 1 := hε.trans hscale
  have heta : fkmEtaM z.1 y.1 ≤ fkmEta d (fkmTubeScale d t n) :=
    monotoneOn_fkmEta_small hd ⟨hε0, hsmall⟩ ⟨hscale0, hscale⟩ hε
  have hC : 0 < f (1 - γ) := f_pos_of_ne_one (by linarith) (by linarith)
  have hy (i : Fin d) : (d : ℝ) * y.1 i =
      r * ((d : ℝ) * (densitySpectrum ρ).1 i) + 1 - r := by
    dsimp [y, σ]
    rw [densitySpectrum_mixState hd ρ hrpos hr.2]
    field_simp [hdR.ne']
    ring
  have hpoint (i : Fin d) : f ((d : ℝ) * (densitySpectrum ρ).1 i) ≤
      (f (1 - γ))⁻¹ * f ((d : ℝ) * y.1 i) := by
    rw [hy i]
    exact f_le_lemma12 (mul_nonneg hdR.le ((densitySpectrum ρ).2.1 i)) hγ0 hγ1 hr.1 hr.2
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  rw [← Finset.mul_sum] at hsum
  have hlow := le_sum_f_of_mem_lowEntropy hd hρ
  have hcenter : h * f (1 - γ) ≤ ∑ i, f ((d : ℝ) * y.1 i) := by
    calc
      h * f (1 - γ) ≤
          (∑ i, f ((d : ℝ) * (densitySpectrum ρ).1 i)) * f (1 - γ) :=
        mul_le_mul_of_nonneg_right hlow hC.le
      _ = f (1 - γ) * ∑ i, f ((d : ℝ) * (densitySpectrum ρ).1 i) := by ring
      _ ≤ f (1 - γ) * ((f (1 - γ))⁻¹ * ∑ i, f ((d : ℝ) * y.1 i)) :=
        mul_le_mul_of_nonneg_left hsum hC.le
      _ = ∑ i, f ((d : ℝ) * y.1 i) := by
        rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
  have hFannes := finiteEntropy_sub_abs_le_simplex z y hsmall
  have hdiff : -(fkmEpsilonM z.1 y.1 *
      (Real.log d + Real.log (1 / fkmEpsilonM z.1 y.1))) ≤
        finiteEntropy y.1 - finiteEntropy z.1 := by
    change -(probabilityL1 z.1 y.1 *
      (Real.log d + Real.log (1 / probabilityL1 z.1 y.1))) ≤
        finiteEntropy y.1 - finiteEntropy z.1
    have h := (abs_le.mp hFannes).2
    linarith
  have hdiffd := mul_le_mul_of_nonneg_left hdiff hdR.le
  have hperturb : (∑ i, f ((d : ℝ) * y.1 i)) - fkmEtaM z.1 y.1 ≤
      ∑ i, f ((d : ℝ) * z.1 i) := by
    rw [sum_f_simplex hd, sum_f_simplex hd, fkmEtaM_eq]
    nlinarith
  change h * f (1 - γ) - fkmEta d (fkmTubeScale d t n) ≤
    ∑ i, f ((d : ℝ) * z.1 i)
  linarith

/-- The permutation-invariant spectral feasibility event for FKM's
variational objective. -/
def ObjectiveSuperlevel (d : ℕ) (x : ℝ) : Set (ProbabilitySimplex d) :=
  {q | x ≤ ∑ i, f ((d : ℝ) * q.1 i)}

theorem isClosed_objectiveSuperlevel (d : ℕ) (x : ℝ) :
    IsClosed (ObjectiveSuperlevel d x) := by
  apply isClosed_le continuous_const
  rw [continuous_iff_continuousAt]
  intro q
  apply tendsto_finsetSum
  intro i _
  exact (continuous_f.comp (continuous_const.mul
    ((continuous_apply i).comp continuous_subtype_val))).continuousAt

theorem measurableSet_objectiveSuperlevel (d : ℕ) (x : ℝ) :
    MeasurableSet (ObjectiveSuperlevel d x) :=
  (isClosed_objectiveSuperlevel d x).measurableSet

theorem objectiveSuperlevel_permutationInvariant (d : ℕ) (x : ℝ) :
    IsPermutationInvariant (ObjectiveSuperlevel d x) := by
  intro π q
  change x ≤ (∑ i, f ((d : ℝ) * q.1 (π i))) ↔
    x ≤ ∑ i, f ((d : ℝ) * q.1 i)
  rw [Equiv.sum_comp π (fun i => f ((d : ℝ) * q.1 i))]

/-- Evaluate a permutation-invariant spectral event directly on the joint
random-unitary/input measure. -/
theorem randomComplementOutput_spectral_preimage {n D : ℕ} (hDn : D + 1 ≤ n)
    {s : Set (ProbabilitySimplex (D + 1))}
    (hs : MeasurableSet s) (hperm : IsPermutationInvariant s) :
    randomUnitaryInputMeasure n D
        ((fun q => densitySpectrum (randomComplementOutput q)) ⁻¹' s) =
      wishartSpectralMeasure n D s := by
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
  rw [← Measure.map_apply_of_aemeasurable houter hs]
  exact randomComplementOutput_spectral_apply hDn hs hperm

/-- The joint tube-union event is contained in one fixed spectral feasibility
event. -/
theorem jointLowEntropy_subset_objectiveSuperlevel {γ b h t : ℝ} {n D : ℕ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht : 0 ≤ t)
    (hscale : fkmTubeScale (D + 1) t n ≤ 1 / Real.exp 1) :
    JointLowEntropy γ b h t (n := n) (D := D) ⊆
      (fun q => densitySpectrum (randomComplementOutput q)) ⁻¹'
        ObjectiveSuperlevel (D + 1)
          (h * f (1 - γ) - fkmEta (D + 1) (fkmTubeScale (D + 1) t n)) := by
  intro p hp
  exact tubeUnion_sum_f_lower (by omega) hγ0 hγ1 ht hscale hp

/-- FKM's upper probability bound (4.29), with the simplex-volume factor kept
explicit and the finite proxy infimum used only in the valid downward
 direction. -/
theorem jointLowEntropy_measure_le {γ b h t : ℝ} {n D : ℕ}
    (hDn : D + 1 < n) (hN : wishartNormalizationThreshold (D + 1) ≤ n)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht : 0 ≤ t)
    (hscale : fkmTubeScale (D + 1) t n ≤ 1 / Real.exp 1) :
    randomUnitaryInputMeasure n D (JointLowEntropy γ b h t) ≤
      ENNReal.ofReal (Real.exp (((D + 1 : ℕ) : ℝ) ^ 2 * Real.log n -
        (n - (D + 1) : ℕ) * fkmM (D + 1)
          (h * f (1 - γ) - fkmEta (D + 1) (fkmTubeScale (D + 1) t n))) /
        (Nat.factorial D : ℝ)) := by
  let x := h * f (1 - γ) - fkmEta (D + 1) (fkmTubeScale (D + 1) t n)
  let s := ObjectiveSuperlevel (D + 1) x
  have hsub := jointLowEntropy_subset_objectiveSuperlevel (γ := γ) (b := b)
    (h := h) (t := t) (n := n) (D := D) hγ0 hγ1 ht hscale
  calc
    randomUnitaryInputMeasure n D (JointLowEntropy γ b h t) ≤
        randomUnitaryInputMeasure n D
          ((fun q => densitySpectrum (randomComplementOutput q)) ⁻¹' s) :=
      measure_mono hsub
    _ = wishartSpectralMeasure n D s :=
      randomComplementOutput_spectral_preimage (by omega)
        (measurableSet_objectiveSuperlevel _ _)
        (objectiveSuperlevel_permutationInvariant _ _)
    _ ≤ ENNReal.ofReal (Real.exp (((D + 1 : ℕ) : ℝ) ^ 2 * Real.log n -
        (n - (D + 1) : ℕ) * fkmM (D + 1) x) / (Nat.factorial D : ℝ)) := by
      apply wishartSpectralMeasure_le_of_sum_F_lower hDn hN
        (measurableSet_objectiveSuperlevel _ _)
      intro q hq _
      exact fkmM_le_objective q hq

/-- Explicit logarithmic form of the upper bound, obtained from FKM Lemma 13
with the stated side conditions. -/
theorem jointLowEntropy_measure_le_log {γ b h t : ℝ} {n D : ℕ}
    (hDn : D + 1 < n) (hN : wishartNormalizationThreshold (D + 1) ≤ n)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht : 0 ≤ t)
    (hscale : fkmTubeScale (D + 1) t n ≤ 1 / Real.exp 1)
    (hx : 2 * Real.exp 2 ≤
      h * f (1 - γ) - fkmEta (D + 1) (fkmTubeScale (D + 1) t n))
    (hxd : h * f (1 - γ) - fkmEta (D + 1) (fkmTubeScale (D + 1) t n) ≤
      ((D + 1 : ℕ) : ℝ) * Real.log (D + 1)) :
    randomUnitaryInputMeasure n D (JointLowEntropy γ b h t) ≤
      ENNReal.ofReal (Real.exp (((D + 1 : ℕ) : ℝ) ^ 2 * Real.log n -
        (n - (D + 1) : ℕ) *
          (Real.log (h * f (1 - γ) - fkmEta (D + 1) (fkmTubeScale (D + 1) t n) - 1) -
            Real.log (2 * Real.exp 2 - 1))) / (Nat.factorial D : ℝ)) := by
  let x := h * f (1 - γ) - fkmEta (D + 1) (fkmTubeScale (D + 1) t n)
  have hupper := jointLowEntropy_measure_le (γ := γ) (b := b) (h := h) (t := t)
    hDn hN hγ0 hγ1 ht hscale
  apply hupper.trans
  apply ENNReal.ofReal_le_ofReal
  have hx' : 2 * Real.exp 2 ≤ x := by exact hx
  have hxd' : x ≤ ((D + 1 : ℕ) : ℝ) * Real.log ((D + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hxd
  have hM := fkmM_lower_bound (d := D + 1) (x := x) (by omega) hx' hxd'
  have hk0 : (0 : ℝ) ≤ (n - (D + 1) : ℕ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hM hk0
  have hexp : Real.exp (((D + 1 : ℕ) : ℝ) ^ 2 * Real.log n -
      (n - (D + 1) : ℕ) * fkmM (D + 1) x) ≤
      Real.exp (((D + 1 : ℕ) : ℝ) ^ 2 * Real.log n -
        (n - (D + 1) : ℕ) * (Real.log (x - 1) - Real.log (2 * Real.exp 2 - 1))) := by
    apply Real.exp_le_exp.mpr
    linarith
  exact div_le_div_of_nonneg_right hexp (by positivity)

/-- Elementary measure identity underlying `Prob(C ∩ T) ≥ Prob(C)-Prob(Tᶜ)`. -/
theorem measure_bad_sub_atypical_le {n D : ℕ} (h : ℝ) (b : ℝ) :
    randomUnitaryMeasure n D (BadChannels h) - randomUnitaryMeasure n D (Typical b)ᶜ ≤
      randomUnitaryMeasure n D (BadChannels h ∩ Typical b) := by
  rw [tsub_le_iff_right]
  have hsub : BadChannels h (n := n) (D := D) ⊆
      (BadChannels h ∩ Typical b) ∪ (Typical b)ᶜ := by
    intro q hq
    by_cases hqT : q ∈ Typical b
    · exact Or.inl ⟨hq, hqT⟩
    · exact Or.inr hqT
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- Fubini lower bound from a uniform lower bound on every bad-typical
section. -/
theorem jointLowEntropy_measure_ge_of_section {γ b h t : ℝ} {n D : ℕ}
    (hn : 0 < n) (c : ℝ≥0∞)
    (hsection : ∀ (q : ChannelPoint n D), q ∈ BadChannels h ∩ Typical b →
      c ≤ complexSphereMeasure n (Prod.mk q ⁻¹' JointLowEntropy γ b h t)) :
    randomUnitaryMeasure n D (BadChannels h ∩ Typical b) * c ≤
      randomUnitaryInputMeasure n D (JointLowEntropy γ b h t) := by
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hE : MeasurableSet (JointLowEntropy γ b h t (n := n) (D := D)) :=
    measurableSet_jointLowEntropy γ b h t
  have hCT : MeasurableSet (BadChannels h ∩ Typical b (n := n) (D := D)) :=
    (measurableSet_BadChannels hn h).inter (measurableSet_Typical hn b)
  calc
    randomUnitaryMeasure n D (BadChannels h ∩ Typical b) * c =
        c * randomUnitaryMeasure n D (BadChannels h ∩ Typical b) := mul_comm _ _
    _ = ∫⁻ _q in BadChannels h ∩ Typical b, c ∂randomUnitaryMeasure n D :=
      (setLIntegral_const _ _).symm
    _ = ∫⁻ q, (BadChannels h ∩ Typical b).indicator
        (fun _ => c) q ∂randomUnitaryMeasure n D := (lintegral_indicator hCT _).symm
    _ ≤ ∫⁻ q, complexSphereMeasure n (Prod.mk q ⁻¹' JointLowEntropy γ b h t)
        ∂randomUnitaryMeasure n D := by
      apply lintegral_mono
      intro q
      by_cases hq : q ∈ BadChannels h ∩ Typical b
      · rw [Set.indicator_of_mem hq]
        exact hsection q hq
      · rw [Set.indicator_of_notMem hq]
        exact bot_le
    _ = randomUnitaryInputMeasure n D (JointLowEntropy γ b h t) := by
      rw [randomUnitaryInputMeasure, Measure.prod_apply hE]

/-- A bad channel supplies a pure low-entropy output.  Any tube bound for
that image center therefore bounds the corresponding joint-event section. -/
theorem jointLowEntropy_section_lower_of_tube {γ b h t : ℝ} {n D : ℕ}
    (hn : 0 < n) (c : ℝ≥0∞)
    (htube : ∀ (q : ChannelPoint n D), q ∈ Typical b → ∀ χ : CSphere n,
      c ≤ complexSphereMeasure n {θ |
        randomComplementOutput (q, θ) ∈ Tube γ b t n (randomComplementOutputFixedInput χ q)}) :
    ∀ (q : ChannelPoint n D), q ∈ BadChannels h ∩ Typical b →
      c ≤ complexSphereMeasure n (Prod.mk q ⁻¹' JointLowEntropy γ b h t) := by
  intro q hq
  obtain ⟨χ, hχ⟩ := (badChannels_iff_exists_output hn h q).mp hq.1
  have hcenter : randomComplementOutputFixedInput χ q ∈ LowEntropy h (D + 1) := by
    simpa only [LowEntropy, Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one] using hχ
  have hsub : {θ | randomComplementOutput (q, θ) ∈
      Tube γ b t n (randomComplementOutputFixedInput χ q)} ⊆
      Prod.mk q ⁻¹' JointLowEntropy γ b h t := by
    intro θ hθ
    exact ⟨randomComplementOutputFixedInput χ q, hcenter, hθ⟩
  exact (htube q hq.2 χ).trans (measure_mono hsub)

/-- FKM's lower probability bound in the bad-minus-atypical form. -/
theorem jointLowEntropy_measure_ge {γ b h t : ℝ} {n D : ℕ}
    (hn : 0 < n) (c : ℝ≥0∞)
    (htube : ∀ (q : ChannelPoint n D), q ∈ Typical b → ∀ χ : CSphere n,
      c ≤ complexSphereMeasure n {θ |
        randomComplementOutput (q, θ) ∈ Tube γ b t n (randomComplementOutputFixedInput χ q)}) :
    (randomUnitaryMeasure n D (BadChannels h) -
      randomUnitaryMeasure n D (Typical b)ᶜ) * c ≤
        randomUnitaryInputMeasure n D (JointLowEntropy γ b h t) := by
  have hinter := jointLowEntropy_measure_ge_of_section (γ := γ) (b := b) (h := h) (t := t)
    hn c (jointLowEntropy_section_lower_of_tube hn c htube)
  exact (mul_le_mul_of_nonneg_right (measure_bad_sub_atypical_le h b) bot_le).trans hinter

/-- Uniform positive tube data and an eventual atypicality bound below `1/2`
give a fixed positive lower factor for a bad channel of full measure. -/
theorem ofReal_target_le_bad_factor {n D : ℕ} {b : ℝ} {δ β g b₀ : ℝ}
    (hμ : randomUnitaryMeasure n D (Typical b)ᶜ ≤ ENNReal.ofReal δ)
    (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (hb₀ : 0 < b₀) (hbβ : b₀ ≤ β) (hg : 0 < g) :
    ENNReal.ofReal (b₀ * g / 2) ≤
      (1 - randomUnitaryMeasure n D (Typical b)ᶜ) * ENNReal.ofReal (β * g) := by
  have hδ1 : δ ≤ 1 := by linarith
  have hβ0 : 0 ≤ β := hb₀.le.trans hbβ
  have hreal : b₀ * g / 2 ≤ (1 - δ) * (β * g) := by
    calc
      b₀ * g / 2 = (1 / 2) * (b₀ * g) := by ring
      _ ≤ (1 - δ) * (b₀ * g) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hb₀.le hg.le)
      _ ≤ (1 - δ) * (β * g) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbβ hg.le) (by linarith)
  calc
    ENNReal.ofReal (b₀ * g / 2) ≤ ENNReal.ofReal ((1 - δ) * (β * g)) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = (1 - ENNReal.ofReal δ) * ENNReal.ofReal (β * g) := by
      rw [ENNReal.ofReal_mul (sub_nonneg.mpr hδ1), ENNReal.ofReal_sub 1 hδ0,
        ENNReal.ofReal_one]
    _ ≤ (1 - randomUnitaryMeasure n D (Typical b)ᶜ) * ENNReal.ofReal (β * g) :=
      mul_le_mul_of_nonneg_right (tsub_le_tsub_left hμ 1) bot_le

/-- The full FKM comparison, reduced to a strict real exponential inequality.
No numerical optimization is hidden in this statement. -/
theorem badChannels_measure_lt_one_of_comparison {γ b h t : ℝ} {n D : ℕ}
    (hn : 0 < n) {U δ β g b₀ : ℝ}
    (hupper : randomUnitaryInputMeasure n D (JointLowEntropy γ b h t) ≤
      ENNReal.ofReal U)
    (hlower : (randomUnitaryMeasure n D (BadChannels h) -
      randomUnitaryMeasure n D (Typical b)ᶜ) * ENNReal.ofReal (β * g) ≤
        randomUnitaryInputMeasure n D (JointLowEntropy γ b h t))
    (hμ : randomUnitaryMeasure n D (Typical b)ᶜ ≤ ENNReal.ofReal δ)
    (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (hb₀ : 0 < b₀) (hbβ : b₀ ≤ β) (hg : 0 < g)
    (hU : U < b₀ * g / 2) :
    randomUnitaryMeasure n D (BadChannels h) < 1 := by
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hfactor := ofReal_target_le_bad_factor (n := n) (D := D) (b := b)
    hμ hδ0 hδhalf hb₀ hbβ hg
  have htarget : ENNReal.ofReal U < ENNReal.ofReal (b₀ * g / 2) :=
    ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨hU, by positivity⟩
  by_contra hnot
  have hCge : 1 ≤ randomUnitaryMeasure n D (BadChannels h) := le_of_not_gt hnot
  have hCle : randomUnitaryMeasure n D (BadChannels h) ≤ 1 := prob_le_one
  have hC : randomUnitaryMeasure n D (BadChannels h) = 1 := le_antisymm hCle hCge
  have hlow := hlower
  rw [hC] at hlow
  exact (not_le_of_gt (htarget.trans_le hfactor)) (hlow.trans hupper)

end

end Tensorization.FKM
