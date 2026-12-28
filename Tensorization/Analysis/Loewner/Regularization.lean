module

public import Tensorization.Analysis.Loewner.Scalar
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.MetricSpace.Sequences

@[expose] public section

noncomputable section

namespace Tensorization

open scoped ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator Topology Convolution ContDiff
open Filter Set Function MeasureTheory Metric ContinuousLinearMap

/-- One-dimensional matrix convexity is scalar convexity on the positive half-line. -/
theorem matrixConvex_one_scalar {f : ℝ → ℝ} (hf : MatrixConvex 1 f) : ConvexOn ℝ PH f := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  let A : CMatrix 1 := algebraMap ℝ (CMatrix 1) x
  let B : CMatrix 1 := algebraMap ℝ (CMatrix 1) y
  let C : CMatrix 1 := a • A + b • B
  have hA : A.PosDef := posDef_algebraMap_real hx
  have hB : B.PosDef := posDef_algebraMap_real hy
  have hC : C.PosDef := (convex_posDef 1) hA hB ha hb hab
  have h := hf.2 hA hB ha hb hab
  have h0 := h.diag_nonneg (i := 0)
  rw [hermitianCFC_eq _ hC.isHermitian, hermitianCFC_eq _ hA.isHermitian,
    hermitianCFC_eq _ hB.isHermitian] at h0
  have hCe : C = algebraMap ℝ (CMatrix 1) (a * x + b * y) := by
    ext i j
    fin_cases i; fin_cases j
    simp [C, A, B, Matrix.algebraMap_matrix_apply]
  rw [← hA.isHermitian.cfc_eq, ← hB.isHermitian.cfc_eq, ← hC.isHermitian.cfc_eq,
    hCe, cfc_algebraMap, cfc_algebraMap, cfc_algebraMap] at h0
  simp [Matrix.algebraMap_matrix_apply] at h0
  exact_mod_cast h0

/-- A positive mollification radius, with an irrelevant total value at nonpositive parameters. -/
def regularizeRadius (ε : ℝ) : ℝ := if 0 < ε then ε else 1

theorem regularizeRadius_pos (ε : ℝ) : 0 < regularizeRadius ε := by
  unfold regularizeRadius
  split_ifs with h
  · exact h
  · exact zero_lt_one

theorem regularizeRadius_of_pos {ε : ℝ} (hε : 0 < ε) : regularizeRadius ε = ε := by
  simp [regularizeRadius, hε]

/-- The centered smooth bump whose outer radius is `regularizeRadius ε`. -/
def regularizeBump (ε : ℝ) : ContDiffBump (0 : ℝ) where
  rIn := regularizeRadius ε / 2
  rOut := regularizeRadius ε
  rIn_pos := half_pos (regularizeRadius_pos ε)
  rIn_lt_rOut := half_lt_self (regularizeRadius_pos ε)

theorem regularizeBump_rOut {ε : ℝ} (hε : 0 < ε) : (regularizeBump ε).rOut = ε := by
  exact regularizeRadius_of_pos hε

theorem regularizeBump_neg (ε : ℝ) (x : ℝ) : regularizeBump ε (-x) = regularizeBump ε x :=
  (regularizeBump ε).neg x

theorem regularizeBump_normed_neg (ε : ℝ) (x : ℝ) :
    (regularizeBump ε).normed volume (-x) = (regularizeBump ε).normed volume x :=
  (regularizeBump ε).normed_neg x

theorem integral_regularizeBump (ε : ℝ) : ∫ x, (regularizeBump ε).normed volume x = 1 :=
  (regularizeBump ε).integral_normed

/-- A globally continuous capped extension once `f` is continuous on `PH`. The cap is
removed by the positive translation and the bump support in all spectral computations. -/
def regularizeExtension (f : ℝ → ℝ) (ε x : ℝ) : ℝ := f (max x (regularizeRadius ε))

theorem continuous_regularizeExtension {f : ℝ → ℝ} (hf : ContinuousOn f PH) (ε : ℝ) :
    Continuous (regularizeExtension f ε) := by
  apply hf.comp_continuous (continuous_id.max continuous_const)
  intro x
  exact (regularizeRadius_pos ε).trans_le (le_max_right x (regularizeRadius ε))

/-- Translated convolution by a normalized smooth even bump. For `ε > 0` and `x > 0`,
its nonzero integrand evaluates `f` only at points greater than `x + ε`. -/
def regularize (f : ℝ → ℝ) (ε : ℝ) : ℝ → ℝ := fun x =>
  ((regularizeBump ε).normed volume ⋆[lsmul ℝ ℝ, volume] regularizeExtension f ε)
    (x + 2 * regularizeRadius ε)

theorem regularize_eq_integral_capped (f : ℝ → ℝ) (ε x : ℝ) :
    regularize f ε x = ∫ y, (regularizeBump ε).normed volume y *
      regularizeExtension f ε (x + 2 * regularizeRadius ε - y) := by
  simp only [regularize, convolution_def, lsmul_apply, smul_eq_mul]

theorem regularize_eq_integral {f : ℝ → ℝ} {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    regularize f ε x = ∫ y, (regularizeBump ε).normed volume y * f (x + 2 * ε - y) := by
  rw [regularize_eq_integral_capped, regularizeRadius_of_pos hε]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : (regularizeBump ε).normed volume y = 0
  · simp [hy]
  have hySupp : y ∈ Function.support ((regularizeBump ε).normed volume) := hy
  have hyBall : y ∈ Metric.ball (0 : ℝ) ε := by
    rwa [(regularizeBump ε).support_normed_eq, regularizeBump_rOut hε] at hySupp
  have hy' : y < ε := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hyBall
    exact hyBall.2
  rw [regularizeExtension, regularizeRadius_of_pos hε, max_eq_left (by linarith)]

/-- Integrability of one uncapped translated value integrand on the positive half-line. -/
theorem integrable_regularize_integrand {f : ℝ → ℝ} (hcont : ContinuousOn f PH)
    {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    Integrable (fun y => (regularizeBump ε).normed volume y * f (x + 2 * ε - y)) volume := by
  have hcap : Integrable (fun y => (regularizeBump ε).normed volume y *
      regularizeExtension f ε (x + 2 * regularizeRadius ε - y)) volume := by
    apply Continuous.integrable_of_hasCompactSupport
      ((regularizeBump ε).continuous_normed.mul
        ((continuous_regularizeExtension hcont ε).comp (by fun_prop)))
    exact (regularizeBump ε).hasCompactSupport_normed.mul_right
  apply (integrable_congr (Eventually.of_forall ?_)).mp hcap
  intro y
  by_cases hy : (regularizeBump ε).normed volume y = 0
  · simp [hy]
  have hysupp : y ∈ Function.support ((regularizeBump ε).normed volume) := hy
  have hyBall : y ∈ Metric.ball (0 : ℝ) ε := by
    rwa [(regularizeBump ε).support_normed_eq, regularizeBump_rOut hε] at hysupp
  have hy' : y < ε := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hyBall
    exact hyBall.2
  rw [regularizeRadius_of_pos hε, regularizeExtension, regularizeRadius_of_pos hε,
    max_eq_left (by linarith)]

/-- Mollification by the normalized compact bump gives ordinary `C∞` smoothness. -/
theorem contDiff_regularize {f : ℝ → ℝ} (hf : ContinuousOn f PH) (ε : ℝ) :
    ContDiff ℝ ∞ (regularize f ε) := by
  have hcompact : HasCompactSupport ((regularizeBump ε).normed volume) :=
    (regularizeBump ε).hasCompactSupport_normed
  have hconv := hcompact.contDiff_convolution_left (n := ⊤) (lsmul ℝ ℝ)
    ((regularizeBump ε).contDiff_normed (μ := volume))
    (continuous_regularizeExtension hf ε).locallyIntegrable (μ := volume)
  have hshift : ContDiff ℝ ∞ (fun x : ℝ => x + 2 * regularizeRadius ε) := by fun_prop
  change ContDiff ℝ ∞ (fun x : ℝ =>
    ((regularizeBump ε).normed volume ⋆[lsmul ℝ ℝ, volume] regularizeExtension f ε)
      (x + 2 * regularizeRadius ε))
  exact hconv.comp hshift

theorem cfc_regularize_with_integrable {n : ℕ} {f : ℝ → ℝ} (hcont : ContinuousOn f PH)
    {ε : ℝ} (hε : 0 < ε) {A : CMatrix n} (hA : A.PosDef) :
    hA.isHermitian.cfc (regularize f ε) =
        ∫ y, (regularizeBump ε).normed volume y •
          hA.isHermitian.cfc (fun x => f (x + 2 * ε - y)) ∧
      Integrable (fun y => (regularizeBump ε).normed volume y •
        hA.isHermitian.cfc (fun x => f (x + 2 * ε - y))) := by
  let r := regularizeRadius ε
  let b := (regularizeBump ε).normed volume
  let g := regularizeExtension f ε
  let K : Set (ℝ × ℝ) := closedBall (0 : ℝ) r ×ˢ spectrum ℝ A
  let T : Set ℝ := (fun p : ℝ × ℝ => p.2 + 2 * r - p.1) '' K
  have hK : IsCompact K := (isCompact_closedBall _ _).prod
    (ContinuousFunctionalCalculus.isCompact_spectrum A)
  have hT : IsCompact T := hK.image (by fun_prop)
  obtain ⟨C, hC⟩ := hT.exists_bound_of_continuousOn
    (continuous_regularizeExtension hcont ε).continuousOn
  let F : ℝ → ℝ → ℝ := fun y x => b y * g (x + 2 * r - y)
  let bound : ℝ → ℝ := fun y => ‖b y‖ * C
  have hF : ContinuousOn (uncurry F) (Set.univ ×ˢ spectrum ℝ A) := by
    apply Continuous.continuousOn
    exact ((regularizeBump ε).continuous_normed.comp continuous_fst).mul
      ((continuous_regularizeExtension hcont ε).comp (by fun_prop))
  have hbound : ∀ᵐ y ∂volume, ∀ z ∈ spectrum ℝ A, ‖F y z‖ ≤ bound y := by
    filter_upwards with y
    intro z hz
    by_cases hy : y ∈ closedBall (0 : ℝ) r
    · have harg : z + 2 * r - y ∈ T := ⟨(y, z), ⟨hy, hz⟩, rfl⟩
      simpa only [F, bound, norm_mul] using
        mul_le_mul_of_nonneg_left (hC _ harg) (norm_nonneg (b y))
    · have hb : b y = 0 := by
        apply notMem_support.mp
        intro hysupp
        have hysupp' : y ∈ Function.support ((regularizeBump ε).normed volume) := hysupp
        rw [(regularizeBump ε).support_normed_eq] at hysupp'
        exact hy (ball_subset_closedBall hysupp')
      simp [F, bound, hb]
  have hbint : Integrable (fun y => ‖b y‖) := by
    apply Continuous.integrable_of_hasCompactSupport
      (regularizeBump ε).continuous_normed.norm
    exact (regularizeBump ε).hasCompactSupport_normed.norm
  have hboundInt : HasFiniteIntegral bound volume := (hbint.mul_const C).hasFiniteIntegral
  have hIntF : Integrable (fun y => cfc (F y) A) :=
    integrable_cfc F bound A hF hbound hboundInt hA.isHermitian.isSelfAdjoint
  have hEqF := cfc_integral F bound A hF hbound hboundInt hA.isHermitian.isSelfAdjoint
  have hCFC (y : ℝ) : cfc (F y) A = b y • cfc (fun x => g (x + 2 * r - y)) A := by
    exact cfc_const_mul (b y) _ A
      ((continuous_regularizeExtension hcont ε).comp (by fun_prop)).continuousOn
  have hpoint (y : ℝ) : b y • cfc (fun x => g (x + 2 * r - y)) A =
      b y • cfc (fun x => f (x + 2 * ε - y)) A := by
    by_cases hy : b y = 0
    · simp [hy]
    have hysupp : y ∈ Function.support ((regularizeBump ε).normed volume) := hy
    have hyBall : y ∈ Metric.ball (0 : ℝ) ε := by
      rwa [(regularizeBump ε).support_normed_eq, regularizeBump_rOut hε] at hysupp
    have hy' : y < ε := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hyBall
      exact hyBall.2
    congr 1
    apply cfc_congr
    intro z hz
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hz
    obtain ⟨i, rfl⟩ := hz
    have hzi := hA.eigenvalues_pos i
    simp only [g, regularizeExtension, r, regularizeRadius_of_pos hε]
    rw [max_eq_left (by linarith)]
  have hIntCapped : Integrable (fun y => b y • cfc (fun x => g (x + 2 * r - y)) A) :=
    (integrable_congr (Eventually.of_forall hCFC)).mp hIntF
  have hInt : Integrable (fun y => b y • cfc (fun x => f (x + 2 * ε - y)) A) :=
    (integrable_congr (Eventually.of_forall hpoint)).mp hIntCapped
  have hleft : cfc (regularize f ε) A = cfc (fun x => ∫ y, F y x) A := by
    apply cfc_congr
    intro z hz
    rw [regularize_eq_integral_capped]
  constructor
  · rw [← hA.isHermitian.cfc_eq]
    calc
      cfc (regularize f ε) A = cfc (fun x => ∫ y, F y x) A := hleft
      _ = ∫ y, cfc (F y) A := hEqF
      _ = ∫ y, b y • cfc (fun x => g (x + 2 * r - y)) A :=
        integral_congr_ae (Eventually.of_forall hCFC)
      _ = ∫ y, b y • cfc (fun x => f (x + 2 * ε - y)) A :=
        integral_congr_ae (Eventually.of_forall hpoint)
      _ = ∫ y, (regularizeBump ε).normed volume y •
          hA.isHermitian.cfc (fun x => f (x + 2 * ε - y)) := by
        simp only [b, hA.isHermitian.cfc_eq]
  · simpa only [b, hA.isHermitian.cfc_eq] using hInt

theorem cfc_regularize {n : ℕ} {f : ℝ → ℝ} (hcont : ContinuousOn f PH)
    {ε : ℝ} (hε : 0 < ε) {A : CMatrix n} (hA : A.PosDef) :
    hA.isHermitian.cfc (regularize f ε) = ∫ y, (regularizeBump ε).normed volume y •
      hA.isHermitian.cfc (fun x => f (x + 2 * ε - y)) :=
  (cfc_regularize_with_integrable hcont hε hA).1

theorem integrable_cfc_regularize {n : ℕ} {f : ℝ → ℝ} (hcont : ContinuousOn f PH)
    {ε : ℝ} (hε : 0 < ε) {A : CMatrix n} (hA : A.PosDef) :
    Integrable (fun y => (regularizeBump ε).normed volume y •
      hA.isHermitian.cfc (fun x => f (x + 2 * ε - y))) :=
  (cfc_regularize_with_integrable hcont hε hA).2

theorem matrixMonotone_regularize {n : ℕ} {f : ℝ → ℝ} (hcont : ContinuousOn f PH)
    (hf : MatrixMonotone n f) {ε : ℝ} (hε : 0 < ε) : MatrixMonotone n (regularize f ε) := by
  intro A B hA hB hAB
  rw [cfc_regularize hcont hε hA, cfc_regularize hcont hε hB]
  apply integral_mono (integrable_cfc_regularize hcont hε hA)
    (integrable_cfc_regularize hcont hε hB)
  intro y
  by_cases hy : (regularizeBump ε).normed volume y = 0
  · simp [hy]
  have hysupp : y ∈ Function.support ((regularizeBump ε).normed volume) := hy
  have hyBall : y ∈ Metric.ball (0 : ℝ) ε := by
    rwa [(regularizeBump ε).support_normed_eq, regularizeBump_rOut hε] at hysupp
  have hy' : y < ε := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hyBall
    exact hyBall.2
  let t := 2 * ε - y
  have ht : 0 < t := by dsimp [t]; linarith
  have hAt : (A + algebraMap ℝ (CMatrix n) t).PosDef := hA.add (posDef_algebraMap_real ht)
  have hBt : (B + algebraMap ℝ (CMatrix n) t).PosDef := hB.add (posDef_algebraMap_real ht)
  have hmono := hf _ _ hAt hBt (by
    simpa only [add_comm] using add_le_add_right hAB (algebraMap ℝ (CMatrix n) t))
  have hAeq : hA.isHermitian.cfc (fun x => f (x + 2 * ε - y)) =
      cfc f (A + algebraMap ℝ (CMatrix n) t) := by
    simpa only [t, sub_eq_add_neg, add_assoc] using (cfc_add_real hA hcont ht).symm
  have hBeq : hB.isHermitian.cfc (fun x => f (x + 2 * ε - y)) =
      cfc f (B + algebraMap ℝ (CMatrix n) t) := by
    simpa only [t, sub_eq_add_neg, add_assoc] using (cfc_add_real hB hcont ht).symm
  dsimp only
  rw [hAeq, hBeq, hAt.isHermitian.cfc_eq, hBt.isHermitian.cfc_eq]
  exact matrix_smul_le_smul_of_nonneg_left hmono
    ((regularizeBump ε).nonneg_normed (μ := volume) y)

theorem matrixConcave_regularize {n : ℕ} {f : ℝ → ℝ} (hcont : ContinuousOn f PH)
    (hf : MatrixConcave n f) {ε : ℝ} (hε : 0 < ε) : MatrixConcave n (regularize f ε) := by
  refine ⟨convex_posDef n, ?_⟩
  intro A hA B hB u v hu hv huv
  let C : CMatrix n := u • A + v • B
  have hC : C.PosDef := (convex_posDef n) hA hB hu hv huv
  change u • hermitianCFC (regularize f ε) A + v • hermitianCFC (regularize f ε) B ≤
    hermitianCFC (regularize f ε) C
  rw [hermitianCFC_eq _ hA.isHermitian, hermitianCFC_eq _ hB.isHermitian,
    hermitianCFC_eq _ hC.isHermitian, cfc_regularize hcont hε hA,
    cfc_regularize hcont hε hB, cfc_regularize hcont hε hC]
  have hIA := integrable_cfc_regularize hcont hε hA
  have hIB := integrable_cfc_regularize hcont hε hB
  have hIC := integrable_cfc_regularize hcont hε hC
  have hIAu : Integrable (fun y => u • (regularizeBump ε).normed volume y •
    hA.isHermitian.cfc (fun x => f (x + 2 * ε - y))) := hIA.smul u
  have hIBv : Integrable (fun y => v • (regularizeBump ε).normed volume y •
    hB.isHermitian.cfc (fun x => f (x + 2 * ε - y))) := hIB.smul v
  rw [← integral_smul, ← integral_smul, ← integral_add hIAu hIBv]
  apply integral_mono (hIAu.add hIBv) hIC
  intro y
  by_cases hy : (regularizeBump ε).normed volume y = 0
  · simp [hy]
  have hysupp : y ∈ Function.support ((regularizeBump ε).normed volume) := hy
  have hyBall : y ∈ Metric.ball (0 : ℝ) ε := by
    rwa [(regularizeBump ε).support_normed_eq, regularizeBump_rOut hε] at hysupp
  have hy' : y < ε := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hyBall
    exact hyBall.2
  let t := 2 * ε - y
  have ht : 0 < t := by dsimp [t]; linarith
  let At := A + algebraMap ℝ (CMatrix n) t
  let Bt := B + algebraMap ℝ (CMatrix n) t
  let Ct := C + algebraMap ℝ (CMatrix n) t
  have hAt : At.PosDef := hA.add (posDef_algebraMap_real ht)
  have hBt : Bt.PosDef := hB.add (posDef_algebraMap_real ht)
  have hCt : Ct.PosDef := hC.add (posDef_algebraMap_real ht)
  have hcomb : u • At + v • Bt = Ct := by
    calc
      u • At + v • Bt = C + (u + v) • algebraMap ℝ (CMatrix n) t := by
        dsimp [At, Bt, Ct, C]
        module
      _ = Ct := by rw [huv, one_smul]
  have hconc := hf.2 hAt hBt hu hv huv
  rw [hermitianCFC_eq _ hAt.isHermitian, hermitianCFC_eq _ hBt.isHermitian,
    hcomb, hermitianCFC_eq _ hCt.isHermitian] at hconc
  have hAeq : hA.isHermitian.cfc (fun x => f (x + 2 * ε - y)) =
      hAt.isHermitian.cfc f := by
    rw [← hAt.isHermitian.cfc_eq]
    simpa only [At, t, sub_eq_add_neg, add_assoc] using (cfc_add_real hA hcont ht).symm
  have hBeq : hB.isHermitian.cfc (fun x => f (x + 2 * ε - y)) =
      hBt.isHermitian.cfc f := by
    rw [← hBt.isHermitian.cfc_eq]
    simpa only [Bt, t, sub_eq_add_neg, add_assoc] using (cfc_add_real hB hcont ht).symm
  have hCeq : hC.isHermitian.cfc (fun x => f (x + 2 * ε - y)) =
      hCt.isHermitian.cfc f := by
    rw [← hCt.isHermitian.cfc_eq]
    simpa only [Ct, t, sub_eq_add_neg, add_assoc] using (cfc_add_real hC hcont ht).symm
  rw [← hAeq, ← hBeq, ← hCeq] at hconc
  dsimp only
  simpa only [Pi.add_apply, smul_add, smul_smul, mul_comm, mul_left_comm] using
    matrix_smul_le_smul_of_nonneg_left hconc
      ((regularizeBump ε).nonneg_normed (μ := volume) y)

/-- Mollification preserves matrix convexity on positive-definite matrices. -/
theorem matrixConvex_regularize {n : ℕ} {f : ℝ → ℝ} (hcont : ContinuousOn f PH)
    (hf : MatrixConvex n f) {ε : ℝ} (hε : 0 < ε) : MatrixConvex n (regularize f ε) := by
  refine ⟨convex_posDef n, ?_⟩
  intro A hA B hB u v hu hv huv
  let C : CMatrix n := u • A + v • B
  have hC : C.PosDef := (convex_posDef n) hA hB hu hv huv
  change hermitianCFC (regularize f ε) C ≤
    u • hermitianCFC (regularize f ε) A + v • hermitianCFC (regularize f ε) B
  rw [hermitianCFC_eq _ hA.isHermitian, hermitianCFC_eq _ hB.isHermitian,
    hermitianCFC_eq _ hC.isHermitian, cfc_regularize hcont hε hA,
    cfc_regularize hcont hε hB, cfc_regularize hcont hε hC]
  have hIA := integrable_cfc_regularize hcont hε hA
  have hIB := integrable_cfc_regularize hcont hε hB
  have hIC := integrable_cfc_regularize hcont hε hC
  have hIAu : Integrable (fun y => u • (regularizeBump ε).normed volume y •
    hA.isHermitian.cfc (fun x => f (x + 2 * ε - y))) := hIA.smul u
  have hIBv : Integrable (fun y => v • (regularizeBump ε).normed volume y •
    hB.isHermitian.cfc (fun x => f (x + 2 * ε - y))) := hIB.smul v
  rw [← integral_smul, ← integral_smul, ← integral_add hIAu hIBv]
  apply integral_mono hIC (hIAu.add hIBv)
  intro y
  by_cases hy : (regularizeBump ε).normed volume y = 0
  · simp [hy]
  have hysupp : y ∈ Function.support ((regularizeBump ε).normed volume) := hy
  have hyBall : y ∈ Metric.ball (0 : ℝ) ε := by
    rwa [(regularizeBump ε).support_normed_eq, regularizeBump_rOut hε] at hysupp
  have hy' : y < ε := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hyBall
    exact hyBall.2
  let t := 2 * ε - y
  have ht : 0 < t := by dsimp [t]; linarith
  let At := A + algebraMap ℝ (CMatrix n) t
  let Bt := B + algebraMap ℝ (CMatrix n) t
  let Ct := C + algebraMap ℝ (CMatrix n) t
  have hAt : At.PosDef := hA.add (posDef_algebraMap_real ht)
  have hBt : Bt.PosDef := hB.add (posDef_algebraMap_real ht)
  have hCt : Ct.PosDef := hC.add (posDef_algebraMap_real ht)
  have hcomb : u • At + v • Bt = Ct := by
    calc
      u • At + v • Bt = C + (u + v) • algebraMap ℝ (CMatrix n) t := by
        dsimp [At, Bt, Ct, C]
        module
      _ = Ct := by rw [huv, one_smul]
  have hconv := hf.2 hAt hBt hu hv huv
  rw [hermitianCFC_eq _ hAt.isHermitian, hermitianCFC_eq _ hBt.isHermitian,
    hcomb, hermitianCFC_eq _ hCt.isHermitian] at hconv
  have hAeq : hA.isHermitian.cfc (fun x => f (x + 2 * ε - y)) =
      hAt.isHermitian.cfc f := by
    rw [← hAt.isHermitian.cfc_eq]
    simpa only [At, t, sub_eq_add_neg, add_assoc] using (cfc_add_real hA hcont ht).symm
  have hBeq : hB.isHermitian.cfc (fun x => f (x + 2 * ε - y)) =
      hBt.isHermitian.cfc f := by
    rw [← hBt.isHermitian.cfc_eq]
    simpa only [Bt, t, sub_eq_add_neg, add_assoc] using (cfc_add_real hB hcont ht).symm
  have hCeq : hC.isHermitian.cfc (fun x => f (x + 2 * ε - y)) =
      hCt.isHermitian.cfc f := by
    rw [← hCt.isHermitian.cfc_eq]
    simpa only [Ct, t, sub_eq_add_neg, add_assoc] using (cfc_add_real hC hcont ht).symm
  rw [← hAeq, ← hBeq, ← hCeq] at hconv
  dsimp only
  simpa only [Pi.add_apply, smul_add, smul_smul, mul_comm, mul_left_comm] using
    matrix_smul_le_smul_of_nonneg_left hconv
      ((regularizeBump ε).nonneg_normed (μ := volume) y)

theorem operatorMonotone_regularize {f : ℝ → ℝ} (hf : OperatorMonotone f)
    {ε : ℝ} (hε : 0 < ε) : OperatorMonotone (regularize f ε) := by
  intro n
  exact matrixMonotone_regularize (matrixMonotone_two_scalar (hf 2)).2 (hf n) hε

theorem tendsto_regularizeRadius : Tendsto regularizeRadius (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply hid.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (regularizeRadius_of_pos hε).symm

theorem tendsto_regularize_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f PH)
    {x : ℝ} (hx : 0 < x) : Tendsto (fun ε => regularize f ε x) (𝓝[>] 0) (𝓝 (f x)) := by
  have hcontAt : ContinuousAt f x := (hf x hx).continuousAt (isOpen_Ioi.mem_nhds hx)
  have hjoint : Tendsto (uncurry (regularizeExtension f)) (𝓝[>] 0 ×ˢ 𝓝 x) (𝓝 (f x)) := by
    have hbase : Tendsto (fun p : ℝ × ℝ => f p.2) (𝓝[>] 0 ×ˢ 𝓝 x) (𝓝 (f x)) :=
      hcontAt.tendsto.comp tendsto_snd
    apply hbase.congr'
    filter_upwards [prod_mem_prod (nhdsGT_basis 0 |>.mem_of_mem (half_pos hx))
      (Ioi_mem_nhds (half_lt_self hx))] with p hp
    have hpε : p.1 < x / 2 := hp.1.2
    have hpx : x / 2 < p.2 := hp.2
    simp only [uncurry, regularizeExtension, regularizeRadius_of_pos hp.1.1]
    rw [max_eq_left (by linarith)]
  have hcenter : Tendsto (fun ε => x + 2 * regularizeRadius ε) (𝓝[>] 0) (𝓝 x) := by
    have hx' : Tendsto (fun _ : ℝ => x) (𝓝[>] 0) (𝓝 x) := tendsto_const_nhds
    have htwo : Tendsto (fun _ : ℝ => (2 : ℝ)) (𝓝[>] 0) (𝓝 2) := tendsto_const_nhds
    simpa using hx'.add (htwo.mul tendsto_regularizeRadius)
  exact ContDiffBump.convolution_tendsto_right (μ := volume) (φ := regularizeBump)
    (g := regularizeExtension f) (k := fun ε => x + 2 * regularizeRadius ε)
    tendsto_regularizeRadius
    (Eventually.of_forall fun ε => (continuous_regularizeExtension hf ε).aestronglyMeasurable)
    hjoint hcenter

/-- Convexity and pointwise value convergence turn a genuine derivative of the limit into
convergence of all mollified derivatives. The proof uses secants on both sides of the point. -/
theorem tendsto_deriv_regularize_of_hasDerivAt {f : ℝ → ℝ} (hcont : ContinuousOn f PH)
    (hreg : ∀ ε > 0, ConvexOn ℝ PH (regularize f ε)) {x L : ℝ} (hx : 0 < x)
    (hder : HasDerivAt f L x) :
    Tendsto (fun ε => deriv (regularize f ε) x) (𝓝[>] 0) (𝓝 L) := by
  have hdiff (ε : ℝ) : DifferentiableAt ℝ (regularize f ε) x :=
    (contDiff_regularize hcont ε).differentiable (by norm_num) x
  have hval {y : ℝ} (hy : 0 < y) : Tendsto (fun ε => regularize f ε y) (𝓝[>] 0)
      (𝓝 (f y)) := tendsto_regularize_of_continuousOn hcont hy
  apply tendsto_order.2
  constructor
  · intro l hl
    have hleft := (tendsto_order.1
      (hder.tendsto_slope.mono_left (nhdsLT_le_nhdsNE x))).1 l hl
    obtain ⟨a, hla, ha⟩ := (hleft.and (Ioo_mem_nhdsLT hx)).exists
    rw [slope_comm] at hla
    have hlow : Tendsto (fun ε => slope (regularize f ε) a x) (𝓝[>] 0)
        (𝓝 (slope f a x)) := by
      simp only [slope_def_field]
      exact ((hval hx).sub (hval ha.1)).div_const (x - a)
    have hev := (tendsto_order.1 hlow).1 l hla
    filter_upwards [hev, self_mem_nhdsWithin] with ε hεl hε
    exact hεl.trans_le ((hreg ε hε).slope_le_deriv ha.1 hx ha.2 (hdiff ε))
  · intro m hm
    have hright := (tendsto_order.1
      (hder.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x))).2 m hm
    obtain ⟨b, hmb, hb⟩ := (hright.and self_mem_nhdsWithin).exists
    have hbpos : 0 < b := hx.trans hb
    have hupp : Tendsto (fun ε => slope (regularize f ε) x b) (𝓝[>] 0)
        (𝓝 (slope f x b)) := by
      simp only [slope_def_field]
      exact ((hval hbpos).sub (hval hx)).div_const (b - x)
    have hev := (tendsto_order.1 hupp).2 m hmb
    filter_upwards [hev, self_mem_nhdsWithin] with ε hεm hε
    exact ((hreg ε hε).deriv_le_slope hx hbpos hb (hdiff ε)).trans_lt hεm

/-- At each positive point, convexity bounds a sequence of mollified derivatives between two
convergent secant sequences. Bolzano–Weierstrass therefore supplies a convergent subsequence. -/
theorem exists_tendsto_subseq_deriv_regularize {f : ℝ → ℝ} (hcont : ContinuousOn f PH)
    (hreg : ∀ ε > 0, ConvexOn ℝ PH (regularize f ε)) {x : ℝ} (hx : 0 < x) :
    ∃ L : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => deriv (regularize f (1 / (φ k + 1 : ℝ))) x) atTop (𝓝 L) := by
  let δ : ℕ → ℝ := fun k => 1 / (k + 1 : ℝ)
  have hδpos (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hδ : Tendsto δ atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => hδpos k⟩
  let a := x / 2
  let b := x + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hax : a < x := by dsimp [a]; linarith
  have hb : x < b := by dsimp [b]; linarith
  have hbpos : 0 < b := hx.trans hb
  have hval {y : ℝ} (hy : 0 < y) : Tendsto (fun ε => regularize f ε y) (𝓝[>] 0)
      (𝓝 (f y)) := tendsto_regularize_of_continuousOn hcont hy
  have hlowNet : Tendsto (fun ε => slope (regularize f ε) a x) (𝓝[>] 0)
      (𝓝 (slope f a x)) := by
    simp only [slope_def_field]
    exact ((hval hx).sub (hval ha)).div_const (x - a)
  have huppNet : Tendsto (fun ε => slope (regularize f ε) x b) (𝓝[>] 0)
      (𝓝 (slope f x b)) := by
    simp only [slope_def_field]
    exact ((hval hbpos).sub (hval hx)).div_const (b - x)
  have hlow : Tendsto (fun k => slope (regularize f (δ k)) a x) atTop
      (𝓝 (slope f a x)) := by simpa only [Function.comp_def] using hlowNet.comp hδ
  have hupp : Tendsto (fun k => slope (regularize f (δ k)) x b) atTop
      (𝓝 (slope f x b)) := by simpa only [Function.comp_def] using huppNet.comp hδ
  have hdiff (k : ℕ) : DifferentiableAt ℝ (regularize f (δ k)) x :=
    (contDiff_regularize hcont (δ k)).differentiable (by norm_num) x
  have hboundBelow (k : ℕ) : slope (regularize f (δ k)) a x ≤
      deriv (regularize f (δ k)) x :=
    (hreg (δ k) (hδpos k)).slope_le_deriv ha hx hax (hdiff k)
  have hboundAbove (k : ℕ) : deriv (regularize f (δ k)) x ≤
      slope (regularize f (δ k)) x b :=
    (hreg (δ k) (hδpos k)).deriv_le_slope hx hbpos hb (hdiff k)
  have hlowB := isBounded_range_of_tendsto _ hlow
  have huppB := isBounded_range_of_tendsto _ hupp
  obtain ⟨l, hl⟩ := hlowB.bddBelow
  obtain ⟨u, hu⟩ := huppB.bddAbove
  have hbounded : Bornology.IsBounded (range (fun k => deriv (regularize f (δ k)) x)) := by
    apply Metric.isBounded_of_bddAbove_of_bddBelow
    · refine ⟨u, ?_⟩
      rintro z ⟨k, rfl⟩
      exact (hboundAbove k).trans (hu (mem_range_self k))
    · refine ⟨l, ?_⟩
      rintro z ⟨k, rfl⟩
      exact (hl (mem_range_self k)).trans (hboundBelow k)
  obtain ⟨L, -, φ, hφ, hL⟩ := tendsto_subseq_of_bounded hbounded (fun k => mem_range_self k)
  refine ⟨L, φ, hφ, ?_⟩
  simpa only [δ, Function.comp_def] using hL

/-- Pointwise, not uniform, convergence of the mollifications on the positive half-line. -/
theorem tendsto_regularize {f : ℝ → ℝ} (hf : MatrixMonotone 2 f) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε => regularize f ε x) (𝓝[>] 0) (𝓝 (f x)) :=
  tendsto_regularize_of_continuousOn (matrixMonotone_two_scalar hf).2 hx

theorem tendsto_regularize_divDiff {f : ℝ → ℝ} (hf : MatrixMonotone 2 f)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (_hts : t ≠ s) :
    Tendsto (fun ε => (regularize f ε t - regularize f ε s) / (t - s)) (𝓝[>] 0)
      (𝓝 ((f t - f s) / (t - s))) :=
  ((tendsto_regularize hf ht).sub (tendsto_regularize hf hs)).div_const (t - s)

theorem regularize_nonneg {f : ℝ → ℝ} (hf : ∀ x ∈ PH, 0 ≤ f x) (ε x : ℝ) :
    0 ≤ regularize f ε x := by
  rw [regularize_eq_integral_capped]
  apply integral_nonneg
  intro y
  exact mul_nonneg ((regularizeBump ε).nonneg_normed (μ := volume) y)
    (hf _ ((regularizeRadius_pos ε).trans_le (le_max_right _ _)))

theorem regularize_pos {f : ℝ → ℝ} (hcont : ContinuousOn f PH)
    (hf : ∀ x ∈ PH, 0 < f x) (ε x : ℝ) : 0 < regularize f ε x := by
  rw [regularize_eq_integral_capped]
  let g : ℝ → ℝ := fun y => (regularizeBump ε).normed volume y *
    regularizeExtension f ε (x + 2 * regularizeRadius ε - y)
  have hgcont : Continuous g := by
    apply Continuous.mul (regularizeBump ε).continuous_normed
    exact (continuous_regularizeExtension hcont ε).comp (by fun_prop)
  have hcompact : HasCompactSupport ((regularizeBump ε).normed volume) :=
    (regularizeBump ε).hasCompactSupport_normed
  have hgint : Integrable g := hgcont.integrable_of_hasCompactSupport hcompact.mul_right
  apply integral_pos_of_integrable_nonneg_ne_zero hgcont hgint
  · intro y
    exact mul_nonneg ((regularizeBump ε).nonneg_normed (μ := volume) y)
      (hf _ ((regularizeRadius_pos ε).trans_le (le_max_right _ _))).le
  · have hbump : 0 < regularizeBump ε 0 :=
      (regularizeBump ε).pos_of_mem_ball (mem_ball_self (regularizeBump ε).rOut_pos)
    have hnormed : 0 < (regularizeBump ε).normed volume 0 := by
      rw [ContDiffBump.normed_def]
      exact div_pos hbump (regularizeBump ε).integral_pos
    exact (mul_pos hnormed
      (hf _ ((regularizeRadius_pos ε).trans_le (le_max_right _ _)))).ne'

end Tensorization
