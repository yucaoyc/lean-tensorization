module

public import Tensorization.Analysis.Loewner.DividedDifferences
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

@[expose] public section

noncomputable section

namespace Tensorization

open scoped ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator Topology ContDiff Convolution
open Filter Set Function MeasureTheory ContinuousLinearMap

/-- Matrix antitonicity on positive-definite matrices, with the reversed Löwner order. -/
def MatrixAntitone (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ (A B : CMatrix n) (hA : A.PosDef) (hB : B.PosDef), A ≤ B →
    hB.isHermitian.cfc f ≤ hA.isHermitian.cfc f

/-- Operator antitonicity in every finite matrix dimension. -/
def OperatorAntitone (f : ℝ → ℝ) : Prop := ∀ n, MatrixAntitone n f

/-- Operator convexity in every finite matrix dimension. -/
def OperatorConvex (f : ℝ → ℝ) : Prop := ∀ n, MatrixConvex n f

/-- Operator concavity in every finite matrix dimension. -/
def OperatorConcave (f : ℝ → ℝ) : Prop := ∀ n, MatrixConcave n f

/-- A smooth cutoff supported in `PH`, equal to one on `Icc a b`. -/
noncomputable def phCutoff {a b : ℝ} (ha : 0 < a) (hab : a < b) : ContDiffBump ((a + b) / 2) where
  rIn := (b - a) / 2
  rOut := (b - a) / 2 + a / 2
  rIn_pos := half_pos (sub_pos.mpr hab)
  rIn_lt_rOut := by linarith

theorem phCutoff_eq_one {a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : x ∈ Icc a b) : phCutoff ha hab x = 1 := by
  apply (phCutoff ha hab).one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  have hleft : -((b - a) / 2) ≤ x - (a + b) / 2 := by linarith [hx.1]
  have hright : x - (a + b) / 2 ≤ (b - a) / 2 := by linarith [hx.2]
  exact abs_le.mpr ⟨hleft, hright⟩

theorem phCutoff_eventually_zero {a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : ¬0 < x) : phCutoff ha hab =ᶠ[𝓝 x] 0 := by
  rw [← notMem_tsupport_iff_eventuallyEq, (phCutoff ha hab).tsupport_eq,
    Metric.mem_closedBall, Real.dist_eq]
  have hx' : x ≤ 0 := le_of_not_gt hx
  have hc : 0 ≤ (a + b) / 2 - x := by linarith
  rw [show x - (a + b) / 2 = -((a + b) / 2 - x) by ring, abs_neg,
    abs_of_nonneg hc]
  change ¬(a + b) / 2 - x ≤ (phCutoff ha hab).rOut
  apply not_le.mpr
  dsimp [phCutoff]
  linarith

/-- Localization of a function smooth on `PH` to a global function of the same smoothness
order, with exact agreement on a prescribed open interval. -/
theorem contDiff_localizePH {n : ℕ∞} {f : ℝ → ℝ} (hf : ContDiffOn ℝ n f PH)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ F : ℝ → ℝ, ContDiff ℝ n F ∧ Set.EqOn F f (Ioo a b) := by
  let χ := phCutoff ha hab
  let F : ℝ → ℝ := fun x => χ x * f x
  refine ⟨F, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : 0 < x
    · exact χ.contDiff.contDiffAt.mul (hf.contDiffAt (isOpen_Ioi.mem_nhds hx))
    · have hzero : F =ᶠ[𝓝 x] 0 := by
        filter_upwards [phCutoff_eventually_zero ha hab hx] with y hy
        change χ y * f y = 0
        have hy' : χ y = 0 := hy
        rw [hy', zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  · intro x hx
    have hχ : χ x = 1 := phCutoff_eq_one ha hab (Ioo_subset_Icc_self hx)
    simp [F, hχ]

/-- A compactly supported localization of a function smooth on `PH`. -/
theorem exists_contDiff_hasCompactSupport_localizePH {n : ℕ∞} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f PH) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ F : ℝ → ℝ, ContDiff ℝ n F ∧ HasCompactSupport F ∧ Set.EqOn F f (Ioo a b) := by
  let χ := phCutoff ha hab
  let F : ℝ → ℝ := fun x => χ x * f x
  refine ⟨F, ?_, χ.hasCompactSupport.mul_right, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : 0 < x
    · exact χ.contDiff.contDiffAt.mul (hf.contDiffAt (isOpen_Ioi.mem_nhds hx))
    · have hzero : F =ᶠ[𝓝 x] 0 := by
        filter_upwards [phCutoff_eventually_zero ha hab hx] with y hy
        change χ y * f y = 0
        have hy' : χ y = 0 := hy
        rw [hy', zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  · intro x hx
    have hχ : χ x = 1 := phCutoff_eq_one ha hab (Ioo_subset_Icc_self hx)
    simp [F, hχ]

/-- A global smooth localization around any finite collection of positive points. The empty
collection is included. -/
theorem exists_contDiff_localizePH {n : ℕ∞} {f : ℝ → ℝ} (hf : ContDiffOn ℝ n f PH)
    {ι : Type*} [Fintype ι] (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ a b, ∃ F : ℝ → ℝ, 0 < a ∧ a < b ∧ ContDiff ℝ n F ∧
      Set.EqOn F f (Ioo a b) ∧ ∀ i, d i ∈ Ioo a b := by
  obtain ⟨M, hM⟩ := Finite.exists_le d
  obtain ⟨N, hN⟩ := Finite.exists_le (fun i => (d i)⁻¹)
  let a : ℝ := (|N| + 1)⁻¹
  let b : ℝ := max M (a + 1) + 1
  have ha : 0 < a := inv_pos.mpr (by positivity)
  have had (i : ι) : a < d i := by
    apply (inv_lt_inv₀ (hd i) ha).mp
    rw [inv_inv]
    exact (hN i).trans_lt (lt_of_le_of_lt (le_abs_self N) (lt_add_one _))
  have hdb (i : ι) : d i < b := by
    have hMi : d i ≤ max M (a + 1) := (hM i).trans (le_max_left _ _)
    dsimp [b]
    linarith
  have hab : a < b := by
    have ha' : a < max M (a + 1) := (lt_add_one a).trans_le (le_max_right _ _)
    dsimp [b]
    linarith
  obtain ⟨F, hF, hFeq⟩ := contDiff_localizePH hf ha hab
  exact ⟨a, b, F, ha, hab, hF, hFeq, fun i => ⟨had i, hdb i⟩⟩

/-- First divided differences depend only on values and derivatives on an open set. -/
theorem divDiff1_eqOn_of_isOpen {f F : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hEq : Set.EqOn F f U) {t s : ℝ} (ht : t ∈ U) (hs : s ∈ U) :
    divDiff1 F t s = divDiff1 f t s := by
  by_cases hts : t = s
  · subst s
    simp only [divDiff1_same]
    exact (hEq.eventuallyEq_of_mem (hU.mem_nhds ht)).deriv_eq
  · simp only [divDiff1_of_ne _ hts, hEq ht, hEq hs]

/-- Second divided differences depend only on the germ on an open convex set. -/
theorem divDiff2_eqOn_of_isOpen_convex {f F : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hEq : Set.EqOn F f U)
    {t s r : ℝ} (ht : t ∈ U) (hs : s ∈ U) (hr : r ∈ U) :
    divDiff2 F t s r = divDiff2 f t s r := by
  have hderiv : Set.EqOn (deriv F) (deriv f) U := fun x hx =>
    (hEq.eventuallyEq_of_mem (hU.mem_nhds hx)).deriv_eq
  rw [divDiff2, divDiff2]
  apply intervalIntegral.integral_congr
  intro u hu
  have hu01 : u ∈ Icc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one] at hu
  have hleft : s + u * (t - s) ∈ U := by
    convert hconv hs ht (sub_nonneg.mpr hu01.2) hu01.1 (by ring) using 1
    ring
  have hright : s + u * (r - s) ∈ U := by
    convert hconv hs hr (sub_nonneg.mpr hu01.2) hu01.1 (by ring) using 1
    ring
  exact congrArg (fun z : ℝ => u * z)
    (divDiff1_eqOn_of_isOpen hU hderiv hleft hright)

/-- Equality on an open neighborhood of the spectrum gives equality of every sufficiently
small Hermitian CFC line. -/
theorem eventuallyEq_hermitianCFC_line {f F : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hEq : Set.EqOn F f U) {A H : CMatrix n}
    (hA : A.IsHermitian) (hH : H.IsHermitian) (hspec : spectrum ℝ A ⊆ U) :
    (fun t : ℝ => hermitianCFC f (A + t • H)) =ᶠ[𝓝 0]
      fun t : ℝ => hermitianCFC F (A + t • H) := by
  have hnear : ∀ᶠ B in 𝓝 A, spectrum ℝ B ⊆ U :=
    upperHemicontinuous_iff_forall_isOpen.mp (upperHemicontinuous_spectrum ℝ (CMatrix n))
      A U hU hspec
  have hline : Tendsto (fun t : ℝ => A + t • H) (𝓝 0) (𝓝 A) := by
    simpa using (by fun_prop : ContinuousAt (fun t : ℝ => A + t • H) 0).tendsto
  filter_upwards [hline.eventually hnear] with t ht
  have hlineH : (A + t • H).IsHermitian := hA.add (hH.smul (IsSelfAdjoint.all t))
  rw [hermitianCFC_eq _ hlineH, hermitianCFC_eq _ hlineH,
    ← hlineH.cfc_eq, ← hlineH.cfc_eq]
  apply cfc_congr
  intro x hx
  exact (hEq (ht hx)).symm

/-- First Daleckiĭ–Kreĭn formula at a positive diagonal matrix for a function merely `C¹`
on `PH`. -/
theorem hasDerivAt_hermitianCFC_diagonal_on {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f PH)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) {H : CMatrix n} (hH : H.IsHermitian) :
    HasDerivAt
      (fun t : ℝ => hermitianCFC f (Matrix.diagonal (fun i => (d i : ℂ)) + t • H))
      (fun i j => (divDiff1 f (d i) (d j) : ℂ) * H i j) 0 := by
  obtain ⟨a, b, F, ha, hab, hF, hEq, hdU⟩ := exists_contDiff_localizePH hf d hd
  have hD : (Matrix.diagonal (fun i => (d i : ℂ)) : CMatrix n).IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    simp [IsSelfAdjoint]
  have hspec : spectrum ℝ (Matrix.diagonal (fun i => (d i : ℂ)) : CMatrix n) ⊆ Ioo a b := by
    rw [spectrum_real_diagonal]
    rintro x ⟨i, rfl⟩
    exact hdU i
  have hline := eventuallyEq_hermitianCFC_line isOpen_Ioo hEq hD hH hspec
  have hder := hasDerivAt_hermitianCFC_diagonal hF (d := d) hH
  have hmat : (fun i j => (divDiff1 F (d i) (d j) : ℂ) * H i j) =
      (fun i j => (divDiff1 f (d i) (d j) : ℂ) * H i j) := by
    ext i j
    rw [divDiff1_eqOn_of_isOpen isOpen_Ioo hEq (hdU i) (hdU j)]
  rw [← hmat]
  exact hder.congr_of_eventuallyEq hline

/-- First CFC derivative at an arbitrary positive-definite base for a function `C¹` on `PH`. -/
theorem hasDerivAt_hermitianCFC_on {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f PH)
    {A H : CMatrix n} (hA : A.PosDef) (hH : H.IsHermitian) :
    HasDerivAt (fun t : ℝ => hermitianCFC f (A + t • H))
      (matrixCFCDerivative f hA.isHermitian H) 0 := by
  let U := hA.isHermitian.eigenvectorUnitary
  let D : CMatrix n := Matrix.diagonal fun i => (hA.isHermitian.eigenvalues i : ℂ)
  let K : CMatrix n := (star U : CMatrix n) * H * (U : CMatrix n)
  have hD : D.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    simp [IsSelfAdjoint]
  have hK : K.IsHermitian := by
    change IsSelfAdjoint K
    have hmap := hH.isSelfAdjoint.map ((Unitary.conjStarAlgAut ℝ (CMatrix n)) (star U))
    simpa only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, star_star, K] using hmap
  have hdiag := hasDerivAt_hermitianCFC_diagonal_on hf hA.eigenvalues_pos hK
  let E : CMatrix n →L[ℂ] CMatrix n :=
    (ContinuousLinearMap.mulLeftRight ℂ (CMatrix n)) (U : CMatrix n) (star U : CMatrix n)
  have hcomp := (E.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hdiag
  have hfun : (fun t : ℝ => hermitianCFC f (A + t • H)) =
      (fun t : ℝ => E (hermitianCFC f (D + t • K))) := by
    funext t
    have hline : A + t • H = (U : CMatrix n) * (D + t • K) * (star U : CMatrix n) := by
      have hAeq : A = (U : CMatrix n) * D * (star U : CMatrix n) := by
        change A = ((Unitary.conjStarAlgAut ℂ (CMatrix n)) U) D
        exact hA.isHermitian.spectral_theorem
      rw [hAeq]
      dsimp [K]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc,
        Unitary.mul_star_self_of_mem U.property, one_mul]
      rw [mul_assoc H (U : CMatrix n) (star U : CMatrix n),
        Unitary.mul_star_self_of_mem U.property, mul_one]
    rw [hline]
    let hlineK := hD.add (hK.smul (IsSelfAdjoint.all t))
    have hleft : ((U : CMatrix n) * (D + t • K) * (star U : CMatrix n)).IsHermitian := by
      rw [← hline]
      exact hA.isHermitian.add (hH.smul (IsSelfAdjoint.all t))
    rw [hermitianCFC_eq _ hleft, hermitianCFC_eq _ hlineK, ← hleft.cfc_eq, ← hlineK.cfc_eq]
    have hcfc := cfc_unitary_conjugate U hlineK f
    rw [← hlineK.cfc_eq] at hcfc
    simpa only [E, ContinuousLinearMap.mulLeftRight_apply, Unitary.coe_star] using hcfc
  rw [hfun]
  exact hcomp

/-- The first quadratic-form derivative at every point of a globally smooth CFC line. -/
theorem hasDerivAt_quadratic_hermitianCFC_at_global {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {A H : CMatrix n} (hA : A.IsHermitian) (hH : H.IsHermitian)
    (xi : Fin n → ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => star xi ⬝ᵥ (hermitianCFC f (A + u • H) *ᵥ xi))
      (star xi ⬝ᵥ (matrixCFCDerivative f
        (hA.add (hH.smul (IsSelfAdjoint.all t))) H *ᵥ xi)) t := by
  let hline : (A + t • H).IsHermitian := hA.add (hH.smul (IsSelfAdjoint.all t))
  have hbase := hasDerivAt_hermitianCFC hf hline hH
  have hbase' : HasDerivAt
      (fun u : ℝ => hermitianCFC f ((A + t • H) + u • H))
      (matrixCFCDerivative f hline H) (id t - t) := by
    simpa only [id_eq, sub_self] using hbase
  have hcomp := hbase'.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => x - t) t
    ((hasDerivAt_id t).sub_const t)
  have hfun : (fun x : ℝ => star xi ⬝ᵥ
      (hermitianCFC f ((A + t • H) + (x - t) • H) *ᵥ xi)) =
      (fun x : ℝ => star xi ⬝ᵥ (hermitianCFC f (A + x • H) *ᵥ xi)) := by
    funext x
    have hmat : (A + t • H) + (x - t) • H = A + x • H := by module
    rw [hmat]
  rw [← hfun]
  have hquad := ((matrixQuadCLM xi).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hcomp
  simpa only [Function.comp_def, matrixQuadCLM_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using! hquad

/-- The first quadratic-form derivative at a point whose base is positive-definite, for a
function merely `C¹` on `PH`. -/
theorem hasDerivAt_quadratic_hermitianCFC_at_on {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f PH) {A H : CMatrix n} (_hA : A.PosDef) (hH : H.IsHermitian)
    (xi : Fin n → ℂ) {t : ℝ} (ht : (A + t • H).PosDef) :
    HasDerivAt (fun u : ℝ => star xi ⬝ᵥ (hermitianCFC f (A + u • H) *ᵥ xi))
      (star xi ⬝ᵥ (matrixCFCDerivative f ht.isHermitian H *ᵥ xi)) t := by
  have hbase := hasDerivAt_hermitianCFC_on hf ht hH
  have hbase' : HasDerivAt
      (fun u : ℝ => hermitianCFC f ((A + t • H) + u • H))
      (matrixCFCDerivative f ht.isHermitian H) (id t - t) := by
    simpa only [id_eq, sub_self] using hbase
  have hcomp := hbase'.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => x - t) t
    ((hasDerivAt_id t).sub_const t)
  have hfun : (fun x : ℝ => star xi ⬝ᵥ
      (hermitianCFC f ((A + t • H) + (x - t) • H) *ᵥ xi)) =
      (fun x : ℝ => star xi ⬝ᵥ (hermitianCFC f (A + x • H) *ᵥ xi)) := by
    funext x
    have hmat : (A + t • H) + (x - t) • H = A + x • H := by module
    rw [hmat]
  rw [← hfun]
  have hquad := ((matrixQuadCLM xi).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hcomp
  simpa only [Function.comp_def, matrixQuadCLM_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using! hquad

/-- Real-part form of Hansen's diagonal second quadratic-form derivative for global `C²`
functions. -/
theorem hasDerivAt_re_quadratic_hermitianCFC_diagonal_global {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (d : Fin n → ℝ) (H : CMatrix n)
    (hH : H.IsHermitian) (xi : Fin n → ℂ) :
    HasDerivAt
      (fun t : ℝ => deriv (fun u : ℝ =>
        (star xi ⬝ᵥ (hermitianCFC f
          (Matrix.diagonal (fun i => (d i : ℂ)) + u • H) *ᵥ xi)).re) t)
      (2 * ∑ p, ∑ i, ∑ j,
        (divDiff2 f (d p) (d i) (d j) : ℂ) *
          star (xi i) * H i p * H p j * xi j).re 0 := by
  let D : CMatrix n := Matrix.diagonal fun i => (d i : ℂ)
  let Q : ℝ → ℂ := fun u => star xi ⬝ᵥ (hermitianCFC f (D + u • H) *ᵥ xi)
  let q : ℝ → ℝ := fun u => (Q u).re
  have hD : D.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    simp [IsSelfAdjoint]
  have hfirst (t : ℝ) : HasDerivAt q
      (star xi ⬝ᵥ (matrixCFCDerivative f
        (hD.add (hH.smul (IsSelfAdjoint.all t))) H *ᵥ xi)).re t := by
    have hquad := hasDerivAt_quadratic_hermitianCFC_at_global (hf.of_le (by norm_num)) hD hH xi t
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hquad
    simpa only [q, Q, D, Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul] using! hre
  have hderiv : (fun t => deriv q t) = (fun t => (deriv Q t).re) := by
    funext t
    rw [(hfirst t).deriv]
    exact congrArg Complex.re
      (hasDerivAt_quadratic_hermitianCFC_at_global (hf.of_le (by norm_num)) hD hH xi t).deriv.symm
  have hsecond := hasDerivAt_quadratic_hermitianCFC_diagonal hf d H hH xi
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hsecond
  change HasDerivAt (fun t => deriv q t) _ 0
  rw [hderiv]
  simpa only [Q, D, Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul] using! hre

/-- Localized real second derivative of the diagonal CFC quadratic form. -/
theorem hasDerivAt_re_quadratic_hermitianCFC_diagonal_on {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f PH) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    {H : CMatrix n} (hH : H.IsHermitian) (xi : Fin n → ℂ) :
    HasDerivAt
      (fun t : ℝ => deriv (fun u : ℝ =>
        (star xi ⬝ᵥ (hermitianCFC f
          (Matrix.diagonal (fun i => (d i : ℂ)) + u • H) *ᵥ xi)).re) t)
      (2 * ∑ p, ∑ i, ∑ j,
        (divDiff2 f (d p) (d i) (d j) : ℂ) *
          star (xi i) * H i p * H p j * xi j).re 0 := by
  obtain ⟨a, b, F, ha, hab, hF, hEq, hdU⟩ := exists_contDiff_localizePH hf d hd
  have hD : (Matrix.diagonal (fun i => (d i : ℂ)) : CMatrix n).IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    simp [IsSelfAdjoint]
  have hspec : spectrum ℝ (Matrix.diagonal (fun i => (d i : ℂ)) : CMatrix n) ⊆ Ioo a b := by
    rw [spectrum_real_diagonal]
    rintro x ⟨i, rfl⟩
    exact hdU i
  have hline := eventuallyEq_hermitianCFC_line isOpen_Ioo hEq hD hH hspec
  have hquad : (fun u : ℝ => (star xi ⬝ᵥ (hermitianCFC f
      (Matrix.diagonal (fun i => (d i : ℂ)) + u • H) *ᵥ xi)).re) =ᶠ[𝓝 0]
      (fun u : ℝ => (star xi ⬝ᵥ (hermitianCFC F
      (Matrix.diagonal (fun i => (d i : ℂ)) + u • H) *ᵥ xi)).re) := by
    filter_upwards [hline] with t ht
    rw [ht]
  have hsecond := hasDerivAt_re_quadratic_hermitianCFC_diagonal_global hF d H hH xi
  have hdiv (p i j : Fin n) : divDiff2 F (d p) (d i) (d j) = divDiff2 f (d p) (d i) (d j) :=
    divDiff2_eqOn_of_isOpen_convex isOpen_Ioo (convex_Ioo _ _) hEq (hdU p) (hdU i) (hdU j)
  simp_rw [hdiv] at hsecond
  exact hsecond.congr_of_eventuallyEq hquad.deriv

/-- Last-argument symmetry of second divided differences at three positive points. -/
theorem divDiff2_comm_right_on {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f PH)
    {t s r : ℝ} (ht : 0 < t) (hs : 0 < s) (hr : 0 < r) :
    divDiff2 f t s r = divDiff2 f t r s := by
  let d : Fin 3 → ℝ := ![t, s, r]
  have hd : ∀ i, 0 < d i := by
    intro i
    fin_cases i
    · simpa [d] using ht
    · simpa [d] using hs
    · simpa [d] using hr
  obtain ⟨a, b, F, ha, hab, hF, hEq, hdU⟩ := exists_contDiff_localizePH hf d hd
  have htU : t ∈ Ioo a b := by simpa [d] using hdU 0
  have hsU : s ∈ Ioo a b := by simpa [d] using hdU 1
  have hrU : r ∈ Ioo a b := by simpa [d] using hdU 2
  rw [← divDiff2_eqOn_of_isOpen_convex isOpen_Ioo (convex_Ioo _ _) hEq htU hsU hrU,
    ← divDiff2_eqOn_of_isOpen_convex isOpen_Ioo (convex_Ioo _ _) hEq htU hrU hsU]
  exact divDiff2_comm_right hF t s r

/-- The complex Löwner matrix associated to a finite real spectral family. -/
def loewnerMatrixC (f : ℝ → ℝ) {n : ℕ} (d : Fin n → ℝ) : CMatrix n :=
  fun i j => (loewnerMatrix f d i j : ℂ)

/-- Hansen's complex Kraus matrices, including the factor `2` from Definition 3.3. -/
def krausMatrix (f : ℝ → ℝ) {n : ℕ} (d : Fin n → ℝ) (p : Fin n) : CMatrix n :=
  fun i j => ((2 * divDiff2 f (d p) (d i) (d j) : ℝ) : ℂ)

theorem loewnerMatrixC_isHermitian (f : ℝ → ℝ) (d : Fin n → ℝ) :
    (loewnerMatrixC f d).IsHermitian := by
  ext i j
  simp [loewnerMatrixC, loewnerMatrix, Matrix.conjTranspose_apply, divDiff1_comm]

theorem krausMatrix_isHermitian {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f PH)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) (p : Fin n) :
    (krausMatrix f d p).IsHermitian := by
  ext i j
  simp [krausMatrix, Matrix.conjTranspose_apply,
    divDiff2_comm_right_on hf (hd p) (hd j) (hd i)]

/-- The second quadratic form is the sum of Kraus quadratic forms in Hansen's directions
`η(p) i = ξ i * H p i`. -/
theorem second_quadratic_eq_sum_kraus (f : ℝ → ℝ) (d : Fin n → ℝ)
    (H : CMatrix n) (hH : H.IsHermitian) (xi : Fin n → ℂ) :
    (2 * ∑ p, ∑ i, ∑ j,
      (divDiff2 f (d p) (d i) (d j) : ℂ) *
        star (xi i) * H i p * H p j * xi j) =
      ∑ p, star (fun i => xi i * H p i) ⬝ᵥ
        (krausMatrix f d p *ᵥ (fun i => xi i * H p i)) := by
  classical
  simp only [krausMatrix, dotProduct, Matrix.mulVec, Pi.star_apply,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [← hH.apply i p]
  simp only [star_mul]
  ring

/-- Positivity of a real symmetric matrix and of its complexification are equivalent. -/
theorem posSemidef_map_ofReal_iff {L : Matrix (Fin n) (Fin n) ℝ} :
    (L.map Complex.ofRealHom).PosSemidef ↔ L.PosSemidef := by
  constructor
  · intro h
    have hHerm : L.IsHermitian := by
      ext i j
      apply Complex.ofReal_injective
      simpa [Matrix.conjTranspose_apply] using h.isHermitian.apply i j
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm
    intro x
    have hx := h.dotProduct_mulVec_nonneg (fun i => (x i : ℂ))
    have heq : star (fun i => (x i : ℂ)) ⬝ᵥ
        ((L.map Complex.ofRealHom) *ᵥ (fun i => (x i : ℂ))) =
        ((star x ⬝ᵥ (L *ᵥ x) : ℝ) : ℂ) := by
      simp [dotProduct, Matrix.mulVec, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [heq] at hx
    exact RCLike.ofReal_nonneg.mp hx
  · intro h
    obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
    have hstar : (star X).map Complex.ofRealHom = star (X.map Complex.ofRealHom) := by
      ext i j
      simp [Matrix.star_eq_conjTranspose]
    have hmap : L.map Complex.ofRealHom =
        star (X.map Complex.ofRealHom) * X.map Complex.ofRealHom := by
      calc
        L.map Complex.ofRealHom = (star X * X).map Complex.ofRealHom :=
          congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M.map Complex.ofRealHom) hX
        _ = (star X).map Complex.ofRealHom * X.map Complex.ofRealHom := Matrix.map_mul
        _ = _ := by rw [hstar]
    rw [hmap]
    exact Matrix.posSemidef_conjTranspose_mul_self _

theorem loewnerMatrixC_posSemidef_iff {f : ℝ → ℝ} {d : Fin n → ℝ} :
    (loewnerMatrixC f d).PosSemidef ↔ (loewnerMatrix f d).PosSemidef := by
  exact posSemidef_map_ofReal_iff

/-- Positive-definiteness is open along a Hermitian matrix line. -/
theorem eventually_posDef_line {A H : CMatrix n} (hA : A.PosDef) (hH : H.IsHermitian) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (A + t • H).PosDef := by
  have hspec : spectrum ℝ A ⊆ PH := by
    intro x hx
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hA.eigenvalues_pos i
  have hnear : ∀ᶠ B in 𝓝 A, spectrum ℝ B ⊆ PH :=
    upperHemicontinuous_iff_forall_isOpen.mp (upperHemicontinuous_spectrum ℝ (CMatrix n))
      A PH isOpen_Ioi hspec
  have hline : Tendsto (fun t : ℝ => A + t • H) (𝓝 0) (𝓝 A) := by
    simpa using (by fun_prop : ContinuousAt (fun t : ℝ => A + t • H) 0).tendsto
  filter_upwards [hline.eventually hnear] with t ht
  have hlineH : (A + t • H).IsHermitian := hA.isHermitian.add (hH.smul (IsSelfAdjoint.all t))
  rw [hlineH.posDef_iff_eigenvalues_pos]
  intro i
  exact ht (hlineH.eigenvalues_mem_spectrum_real i)

/-- Hansen's Theorem 3.2, necessity: matrix monotonicity makes every Löwner matrix on `PH`
positive semidefinite. The all-ones matrix is the required rank-one positive direction. -/
theorem loewnerMatrixC_posSemidef_of_matrixMonotone {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f PH) (hfmono : MatrixMonotone n f)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) : (loewnerMatrixC f d).PosSemidef := by
  let D : CMatrix n := Matrix.diagonal fun i => (d i : ℂ)
  let H : CMatrix n := Matrix.vecMulVec (fun _ => 1) (star (fun _ => 1))
  have hD : D.PosDef := Matrix.PosDef.diagonal fun i => RCLike.ofReal_pos.mpr (hd i)
  have hHpos : H.PosSemidef :=
    Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin n => (1 : ℂ))
  have hH : H.IsHermitian := hHpos.isHermitian
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (loewnerMatrixC_isHermitian f d)
  intro xi
  let S : Set ℝ := {t | (D + t • H).PosDef}
  have h0 : (0 : ℝ) ∈ interior S := by
    rw [mem_interior_iff_mem_nhds]
    exact eventually_posDef_line hD hH
  let Q : ℝ → ℂ := fun t => star xi ⬝ᵥ (hermitianCFC f (D + t • H) *ᵥ xi)
  let q : ℝ → ℝ := fun t => (Q t).re
  have hmono : MonotoneOn q S := by
    intro s hs t ht hst
    have hst' : D + s • H ≤ D + t • H := by
      rw [Matrix.le_iff]
      have heq : (D + t • H) - (D + s • H) = (t - s) • H := by module
      rw [heq]
      exact hHpos.smul (sub_nonneg.mpr hst)
    have horder := hfmono (D + s • H) (D + t • H) hs ht hst'
    have hreal := (show (ht.isHermitian.cfc f - hs.isHermitian.cfc f).PosSemidef from
      horder).re_dotProduct_nonneg xi
    change (Q s).re ≤ (Q t).re
    rw [← sub_nonneg]
    simpa only [Q, hermitianCFC_eq _ hs.isHermitian, hermitianCFC_eq _ ht.isHermitian,
      Matrix.sub_mulVec, dotProduct_sub, map_sub, RCLike.re_eq_complex_re] using hreal
  have hder := hasDerivAt_hermitianCFC_diagonal_on hf hd hH
  have hquad := ((matrixQuadCLM xi).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hder
  have hderReal : HasDerivAt q (star xi ⬝ᵥ ((fun i j =>
      (divDiff1 f (d i) (d j) : ℂ) * H i j) *ᵥ xi)).re 0 := by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hquad
    simpa only [q, Q, D, Function.comp_def, matrixQuadCLM_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using! hre
  have hnonneg : 0 ≤ (star xi ⬝ᵥ ((fun i j =>
      (divDiff1 f (d i) (d j) : ℂ) * H i j) *ᵥ xi)).re := by
    apply hderReal.hasDerivWithinAt.nonneg_of_monotoneOn
      (isOpen_interior.preperfect 0 h0) (hmono.mono interior_subset)
  have hmat : (fun i j => (divDiff1 f (d i) (d j) : ℂ) * H i j) = loewnerMatrixC f d := by
    ext i j
    simp [H, loewnerMatrixC, loewnerMatrix, Matrix.vecMulVec_apply]
  rw [hmat] at hnonneg
  exact RCLike.nonneg_iff.mpr
    ⟨hnonneg, (loewnerMatrixC_isHermitian f d).im_star_dotProduct_mulVec_self xi⟩

/-- In a positive direction, the first CFC derivative is positive whenever the Löwner
matrix at the base spectrum is positive. -/
theorem matrixCFCDerivative_posSemidef {f : ℝ → ℝ} {A H : CMatrix n}
    (hA : A.IsHermitian) (hH : H.PosSemidef)
    (hL : (loewnerMatrixC f hA.eigenvalues).PosSemidef) :
    (matrixCFCDerivative f hA H).PosSemidef := by
  let U := hA.eigenvectorUnitary
  let K : CMatrix n := (star U : CMatrix n) * H * (U : CMatrix n)
  have hK : K.PosSemidef := by
    simpa only [K, Matrix.star_eq_conjTranspose] using
      hH.conjTranspose_mul_mul_same (U : CMatrix n)
  have hHK : (loewnerMatrixC f hA.eigenvalues ⊙ K).PosSemidef := hL.hadamard hK
  have hconj := hHK.mul_mul_conjTranspose_same (U : CMatrix n)
  have hmat : (Matrix.of fun i j =>
      (divDiff1 f (hA.eigenvalues i) (hA.eigenvalues j) : ℂ) * K i j) =
      loewnerMatrixC f hA.eigenvalues ⊙ K := rfl
  change ((U : CMatrix n) * (Matrix.of fun i j =>
    (divDiff1 f (hA.eigenvalues i) (hA.eigenvalues j) : ℂ) * K i j) * star U).PosSemidef
  rw [hmat]
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using hconj

/-- Hansen's Theorem 3.2, sufficiency on `PH`: positive Löwner matrices imply matrix
monotonicity. -/
theorem matrixMonotone_of_loewnerMatrixC {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f PH)
    (hL : ∀ d : Fin n → ℝ, (∀ i, 0 < d i) → (loewnerMatrixC f d).PosSemidef) :
    MatrixMonotone n f := by
  intro A B hA hB hAB
  let H : CMatrix n := B - A
  have hHpos : H.PosSemidef := hAB
  have hH : H.IsHermitian := hHpos.isHermitian
  have hlinePos (t : ℝ) (ht : 0 ≤ t) : (A + t • H).PosDef :=
    hA.add_posSemidef (hHpos.smul ht)
  have hderiv (xi : Fin n → ℂ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ =>
        (star xi ⬝ᵥ (hermitianCFC f (A + u • H) *ᵥ xi)).re)
        (star xi ⬝ᵥ (matrixCFCDerivative f (hlinePos t ht.1).isHermitian H *ᵥ xi)).re t := by
    have hquad := hasDerivAt_quadratic_hermitianCFC_at_on hf hA hH xi (hlinePos t ht.1)
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hquad
    simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using! hre
  have hmono (xi : Fin n → ℂ) : MonotoneOn
      (fun t : ℝ => (star xi ⬝ᵥ (hermitianCFC f (A + t • H) *ᵥ xi)).re) (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · intro t ht
      exact (hderiv xi t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hderiv xi t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv xi t (interior_subset ht)).deriv]
      have hpos := matrixCFCDerivative_posSemidef (hlinePos t (interior_subset ht).1).isHermitian
        hHpos (hL _ (hlinePos t (interior_subset ht).1).eigenvalues_pos)
      simpa only [RCLike.re_eq_complex_re] using hpos.re_dotProduct_nonneg xi
  rw [Matrix.le_iff]
  have hAcfc : (hA.isHermitian.cfc f).IsHermitian := by
    rw [← hA.isHermitian.cfc_eq]
    exact IsSelfAdjoint.cfc
  have hBcfc : (hB.isHermitian.cfc f).IsHermitian := by
    rw [← hB.isHermitian.cfc_eq]
    exact IsSelfAdjoint.cfc
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hBcfc.sub hAcfc)
  intro xi
  apply RCLike.nonneg_iff.mpr
  constructor
  · have h01 := hmono xi ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    simp only [zero_smul, add_zero] at h01
    have hline1 : A + (1 : ℝ) • H = B := by
      dsimp [H]
      module
    rw [hline1, hermitianCFC_eq _ hA.isHermitian,
      hermitianCFC_eq _ hB.isHermitian] at h01
    rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, RCLike.re_eq_complex_re]
    exact sub_nonneg.mpr h01
  · exact (hBcfc.sub hAcfc).im_star_dotProduct_mulVec_self xi

/-- A global `C²` function has a globally `C¹` secant with a fixed right anchor. -/
theorem contDiff_divDiff1_right {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (s : ℝ) :
    ContDiff ℝ 1 (fun t => divDiff1 f t s) := by
  have hderiv : ContDiff ℝ 1 (deriv f) := by
    simpa only [show (2 : ℕ∞) = 1 + 1 by norm_num] using hf.deriv'
  let F : ℝ × ℝ → ℝ := fun p => deriv f (s + p.2 * (p.1 - s))
  have hF : ContDiff ℝ 1 F := hderiv.comp (by fun_prop)
  have hI := hF.parametric_intervalIntegral (a := (0 : ℝ)) (b := 1) (μ := volume)
  rw [contDiff_iff_contDiffAt]
  intro t
  apply hI.contDiffAt.congr_of_eventuallyEq
  exact Eventually.of_forall fun u =>
    divDiff1_eq_integral_deriv (hf.of_le (by norm_num)) u s

/-- The Löwner matrix of a secant is a Kraus matrix without its factor `2`. -/
theorem divDiff1_secant {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t₀ t s : ℝ) :
    divDiff1 (fun x => divDiff1 f x t₀) t s = divDiff2 f t₀ t s := by
  by_cases hts : t = s
  · subst s
    rw [divDiff1_same, ← divDiff2_eq_deriv hf t t₀]
    exact divDiff2_comm_left hf t t₀ t
  · rw [divDiff1_of_ne _ hts, divDiff2_comm_left hf t₀ t s]
    exact (divDiff2_of_ne hf hts).symm

/-- Local positive-half-line version of the secant/Kraus identity. -/
theorem divDiff1_secant_on {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f PH)
    {t₀ t s : ℝ} (ht₀ : 0 < t₀) (ht : 0 < t) (hs : 0 < s) :
    divDiff1 (fun x => divDiff1 f x t₀) t s = divDiff2 f t₀ t s := by
  let d : Fin 3 → ℝ := ![t₀, t, s]
  have hd : ∀ i, 0 < d i := by
    intro i
    fin_cases i
    · simpa [d] using ht₀
    · simpa [d] using ht
    · simpa [d] using hs
  obtain ⟨a, b, F, ha, hab, hF, hEq, hdU⟩ := exists_contDiff_localizePH hf d hd
  have ht₀U : t₀ ∈ Ioo a b := by simpa [d] using hdU 0
  have htU : t ∈ Ioo a b := by simpa [d] using hdU 1
  have hsU : s ∈ Ioo a b := by simpa [d] using hdU 2
  have hsec : Set.EqOn (fun x => divDiff1 F x t₀) (fun x => divDiff1 f x t₀) (Ioo a b) :=
    fun x hx => divDiff1_eqOn_of_isOpen isOpen_Ioo hEq hx ht₀U
  rw [← divDiff1_eqOn_of_isOpen isOpen_Ioo hsec htU hsU,
    ← divDiff2_eqOn_of_isOpen_convex isOpen_Ioo (convex_Ioo _ _) hEq ht₀U htU hsU]
  exact divDiff1_secant hF t₀ t s

/-- A fixed-anchor secant of a function `C²` on `PH` is `C¹` on all of `PH`. -/
theorem contDiffOn_divDiff1_right {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f PH)
    {t₀ : ℝ} (ht₀ : 0 < t₀) : ContDiffOn ℝ 1 (fun t => divDiff1 f t t₀) PH := by
  intro x hx
  let d : Fin 2 → ℝ := ![x, t₀]
  have hd : ∀ i, 0 < d i := by
    intro i
    fin_cases i
    · simpa [d] using hx
    · simpa [d] using ht₀
  obtain ⟨a, b, F, ha, hab, hF, hEq, hdU⟩ := exists_contDiff_localizePH hf d hd
  have hxU : x ∈ Ioo a b := by simpa [d] using hdU 0
  have ht₀U : t₀ ∈ Ioo a b := by simpa [d] using hdU 1
  have hsec : Set.EqOn (fun x => divDiff1 F x t₀) (fun x => divDiff1 f x t₀) (Ioo a b) :=
    fun y hy => divDiff1_eqOn_of_isOpen isOpen_Ioo hEq hy ht₀U
  have hev : (fun t => divDiff1 f t t₀) =ᶠ[𝓝 x] (fun t => divDiff1 F t t₀) :=
    (hsec.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxU)).symm
  exact ((contDiff_divDiff1_right hF t₀).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Secant monotonicity forces every Kraus matrix on positive spectral data to be positive. -/
theorem krausMatrix_posSemidef_of_secant {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f PH)
    (hsec : ∀ t₀ > 0, MatrixMonotone n (fun t => divDiff1 f t t₀))
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) (p : Fin n) :
    (krausMatrix f d p).PosSemidef := by
  have hmono := hsec (d p) (hd p)
  have hL := loewnerMatrixC_posSemidef_of_matrixMonotone
    (contDiffOn_divDiff1_right hf (hd p)) hmono hd
  have htwo := hL.smul (show 0 ≤ (2 : ℝ) by norm_num)
  have hmat : (2 : ℝ) • loewnerMatrixC (fun t => divDiff1 f t (d p)) d = krausMatrix f d p := by
    ext i j
    simp only [Matrix.smul_apply, loewnerMatrixC, loewnerMatrix, krausMatrix,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [divDiff1_secant_on hf (hd p) (hd i) (hd j)]
    rw [two_smul]
    ring
  rw [← hmat]
  exact htwo

theorem hermitianCFC_unitary_conjugate (U : unitary (CMatrix n))
    {A : CMatrix n} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    hermitianCFC f ((U : CMatrix n) * A * (star U : CMatrix n)) =
      (U : CMatrix n) * hermitianCFC f A * (star U : CMatrix n) := by
  have hleft : ((U : CMatrix n) * A * (star U : CMatrix n)).IsHermitian :=
    (hA.isSelfAdjoint.map ((Unitary.conjStarAlgAut ℝ (CMatrix n)) U))
  rw [hermitianCFC_eq _ hleft, hermitianCFC_eq _ hA, ← hleft.cfc_eq, ← hA.cfc_eq]
  simpa only [Unitary.coe_star, hA.cfc_eq] using cfc_unitary_conjugate U hA f

theorem quadratic_unitary_conjugate (U : unitary (CMatrix n)) (M : CMatrix n)
    (xi : Fin n → ℂ) :
    star xi ⬝ᵥ (((U : CMatrix n) * M * (star U : CMatrix n)) *ᵥ xi) =
      star ((star U : CMatrix n) *ᵥ xi) ⬝ᵥ
        (M *ᵥ ((star U : CMatrix n) *ᵥ xi)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have hvec : star xi ᵥ* (U : CMatrix n) = star ((star U : CMatrix n) *ᵥ xi) := by
    rw [Matrix.star_mulVec]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [hvec]

/-- Arbitrary-base second quadratic derivative with its nonnegative Kraus witness. -/
theorem exists_nonneg_hasDerivAt_second_quadratic_on {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f PH)
    (hsec : ∀ t₀ > 0, MatrixMonotone n (fun t => divDiff1 f t t₀))
    {A H : CMatrix n} (hA : A.PosDef) (hH : H.IsHermitian) (xi : Fin n → ℂ) :
    ∃ c : ℝ, 0 ≤ c ∧ HasDerivAt
      (fun t : ℝ => deriv (fun u : ℝ =>
        (star xi ⬝ᵥ (hermitianCFC f (A + u • H) *ᵥ xi)).re) t) c 0 := by
  let U := hA.isHermitian.eigenvectorUnitary
  let D : CMatrix n := Matrix.diagonal fun i => (hA.isHermitian.eigenvalues i : ℂ)
  let K : CMatrix n := (star U : CMatrix n) * H * (U : CMatrix n)
  let eta : Fin n → ℂ := (star U : CMatrix n) *ᵥ xi
  have hD : D.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i
    simp [IsSelfAdjoint]
  have hK : K.IsHermitian := by
    change IsSelfAdjoint K
    have hmap := hH.isSelfAdjoint.map ((Unitary.conjStarAlgAut ℝ (CMatrix n)) (star U))
    simpa only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, star_star, K] using hmap
  have hdiag := hasDerivAt_re_quadratic_hermitianCFC_diagonal_on
    hf hA.eigenvalues_pos hK eta
  let c : ℂ := 2 * ∑ p, ∑ i, ∑ j,
    (divDiff2 f (hA.isHermitian.eigenvalues p) (hA.isHermitian.eigenvalues i)
      (hA.isHermitian.eigenvalues j) : ℂ) * star (eta i) * K i p * K p j * eta j
  have hc : 0 ≤ c := by
    have hid : c = ∑ p, star (fun i => eta i * K p i) ⬝ᵥ
        (krausMatrix f hA.isHermitian.eigenvalues p *ᵥ (fun i => eta i * K p i)) := by
      exact second_quadratic_eq_sum_kraus f hA.isHermitian.eigenvalues K hK eta
    rw [hid]
    apply Finset.sum_nonneg
    intro p hp
    exact (krausMatrix_posSemidef_of_secant hf hsec hA.eigenvalues_pos p).dotProduct_mulVec_nonneg _
  refine ⟨c.re, ?_, ?_⟩
  · exact RCLike.nonneg_iff.mp hc |>.1
  · have hfun : (fun u : ℝ => star xi ⬝ᵥ (hermitianCFC f (A + u • H) *ᵥ xi)) =
        (fun u : ℝ => star eta ⬝ᵥ (hermitianCFC f (D + u • K) *ᵥ eta)) := by
      funext u
      have hline : A + u • H = (U : CMatrix n) * (D + u • K) * (star U : CMatrix n) := by
        have hAeq : A = (U : CMatrix n) * D * (star U : CMatrix n) := by
          change A = ((Unitary.conjStarAlgAut ℂ (CMatrix n)) U) D
          exact hA.isHermitian.spectral_theorem
        rw [hAeq]
        dsimp [K]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc,
          Unitary.mul_star_self_of_mem U.property, one_mul]
        rw [mul_assoc H (U : CMatrix n) (star U : CMatrix n),
          Unitary.mul_star_self_of_mem U.property, mul_one]
      rw [hline, hermitianCFC_unitary_conjugate]
      · exact quadratic_unitary_conjugate U _ xi
      · exact hD.add (hK.smul (IsSelfAdjoint.all u))
    have hfun' : (fun u : ℝ =>
        (star xi ⬝ᵥ (hermitianCFC f (A + u • H) *ᵥ xi)).re) =
        (fun u : ℝ => (star eta ⬝ᵥ (hermitianCFC f (D + u • K) *ᵥ eta)).re) := by
      funext u
      exact congrArg Complex.re (congrFun hfun u)
    change HasDerivAt (fun t => deriv (fun u =>
      (star xi ⬝ᵥ (hermitianCFC f (A + u • H) *ᵥ xi)).re) t) c.re 0
    rw [hfun']
    exact hdiag

/-- Recenter a second derivative from zero using only first differentiability on a
neighborhood of the new base point. -/
theorem hasDerivAt_deriv_recenter {Q : ℝ → ℝ} {c t : ℝ}
    (hfirst : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ Q x)
    (hsecond : HasDerivAt (fun u : ℝ => deriv (fun v : ℝ => Q (t + v)) u) c 0) :
    HasDerivAt (fun x => deriv Q x) c t := by
  have hbase : HasDerivAt (fun u : ℝ => deriv (fun v : ℝ => Q (t + v)) u) c
      (id t - t) := by simpa only [id_eq, sub_self] using hsecond
  have hcomp := hbase.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => x - t) t
    ((hasDerivAt_id t).sub_const t)
  have hcomp' : HasDerivAt
      ((fun u : ℝ => deriv (fun v : ℝ => Q (t + v)) u) ∘ (fun x : ℝ => x - t)) c t := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hcomp
  apply hcomp'.congr_of_eventuallyEq
  filter_upwards [hfirst] with x hx
  have hline : HasDerivAt (fun v : ℝ => t + v) 1 (x - t) := by
    convert (hasDerivAt_const (x - t) t).add (hasDerivAt_id (x - t)) using 1 <;>
      simp [funext_iff]
  have hx' : DifferentiableAt ℝ Q (t + (x - t)) := by simpa using hx
  have hQ : HasDerivAt (fun v : ℝ => Q (t + v)) (deriv Q x) (x - t) := by
    convert hx'.hasDerivAt.comp (x - t) hline using 1 <;>
      simp [Function.comp_def]
  simpa only [id_eq, sub_add_cancel, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul, Function.comp_def] using hQ.deriv.symm

/-- Nonnegative second derivatives along every positive line segment, from secant
monotonicity. -/
theorem exists_nonneg_hasDerivAt_second_quadratic_at_on {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f PH)
    (hsec : ∀ t₀ > 0, MatrixMonotone n (fun t => divDiff1 f t t₀))
    {A H : CMatrix n} (hA : A.PosDef) (hH : H.IsHermitian) (xi : Fin n → ℂ)
    {t : ℝ} (ht : (A + t • H).PosDef) :
    ∃ c : ℝ, 0 ≤ c ∧ HasDerivAt
      (fun x : ℝ => deriv (fun u : ℝ =>
        (star xi ⬝ᵥ (hermitianCFC f (A + u • H) *ᵥ xi)).re) x) c t := by
  obtain ⟨c, hc, hsecond⟩ := exists_nonneg_hasDerivAt_second_quadratic_on
    hf hsec ht hH xi
  refine ⟨c, hc, ?_⟩
  apply hasDerivAt_deriv_recenter (Q := fun u : ℝ =>
    (star xi ⬝ᵥ (hermitianCFC f (A + u • H) *ᵥ xi)).re) ?_ ?_
  · have hnear := eventually_posDef_line ht hH
    have hline : Tendsto (fun x : ℝ => x - t) (𝓝 t) (𝓝 0) := by
      simpa using (by fun_prop : ContinuousAt (fun x : ℝ => x - t) t).tendsto
    filter_upwards [hline.eventually hnear] with x hx
    have hx' : (A + x • H).PosDef := by
      convert hx using 1
      module
    have hfirst := hasDerivAt_quadratic_hermitianCFC_at_on (hf.of_le (by norm_num)) hA hH xi hx'
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hfirst
    exact hre.differentiableAt
  · convert hsecond using 1
    funext u
    congr 2
    funext v
    have hmat : A + (t + v) • H = (A + t • H) + v • H := by module
    rw [hmat]

/-- Smooth Bendat–Sherman, reverse direction (Hansen Theorem 3.6): if every fixed-anchor
secant is `n`-matrix monotone on `PH`, then `f` is `n`-matrix convex. -/
theorem bendatSherman_convex {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f PH)
    (hsec : ∀ t₀ > 0, MatrixMonotone n (fun t => divDiff1 f t t₀)) :
    MatrixConvex n f := by
  refine ⟨convex_posDef n, ?_⟩
  intro A hA B hB a b ha hb hab
  let H : CMatrix n := B - A
  let C : CMatrix n := a • A + b • B
  have hH : H.IsHermitian := hB.isHermitian.sub hA.isHermitian
  have hC : C.PosDef := (convex_posDef n) hA hB ha hb hab
  have hlinePos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (A + t • H).PosDef := by
    have hpos := (convex_posDef n) hA hB (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have heq : A + t • H = (1 - t) • A + t • B := by
      dsimp [H]
      module
    rw [heq]
    exact hpos
  have hline : A + b • H = C := by
    calc
      A + b • H = (a + b) • A + b • (B - A) := by rw [hab, one_smul]
      _ = C := by dsimp [C]; module
  have hline1 : A + H = B := by dsimp [H]; module
  have hconv (xi : Fin n → ℂ) : ConvexOn ℝ (Icc 0 1)
      (fun t : ℝ => (star xi ⬝ᵥ (hermitianCFC f (A + t • H) *ᵥ xi)).re) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (f' := deriv (fun u : ℝ =>
        (star xi ⬝ᵥ (hermitianCFC f (A + u • H) *ᵥ xi)).re))
      (f'' := fun t => (deriv^[2] (fun u : ℝ =>
        (star xi ⬝ᵥ (hermitianCFC f (A + u • H) *ᵥ xi)).re)) t)
    · intro t ht
      have hfirst := hasDerivAt_quadratic_hermitianCFC_at_on
        (hf.of_le (by norm_num)) hA hH xi (hlinePos t ht)
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hfirst
      exact hre.continuousAt.continuousWithinAt
    · intro t ht
      have hfirst := hasDerivAt_quadratic_hermitianCFC_at_on
        (hf.of_le (by norm_num)) hA hH xi (hlinePos t (interior_subset ht))
      have hre : HasDerivAt (fun u : ℝ =>
          (star xi ⬝ᵥ (hermitianCFC f (A + u • H) *ᵥ xi)).re)
          (star xi ⬝ᵥ (matrixCFCDerivative f
            (hlinePos t (interior_subset ht)).isHermitian H *ᵥ xi)).re t := by
        have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hfirst
        simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply,
          one_smul] using! h
      have hre' : HasDerivAt (fun u : ℝ =>
          (star xi ⬝ᵥ (hermitianCFC f (A + u • H) *ᵥ xi)).re)
          (deriv (fun u : ℝ =>
            (star xi ⬝ᵥ (hermitianCFC f (A + u • H) *ᵥ xi)).re) t) t := by
        rw [hre.deriv]
        exact hre
      exact hre'.hasDerivWithinAt
    · intro t ht
      obtain ⟨c, hc, hsecond⟩ := exists_nonneg_hasDerivAt_second_quadratic_at_on
        hf hsec hA hH xi (hlinePos t (interior_subset ht))
      convert hsecond.hasDerivWithinAt using 1
      simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply,
        id_eq] using hsecond.deriv
    · intro t ht
      obtain ⟨c, hc, hsecond⟩ := exists_nonneg_hasDerivAt_second_quadratic_at_on
        hf hsec hA hH xi (hlinePos t (interior_subset ht))
      have heq : (deriv^[2] (fun u : ℝ =>
          (star xi ⬝ᵥ (hermitianCFC f (A + u • H) *ᵥ xi)).re)) t = c := by
        simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply,
          id_eq] using hsecond.deriv
      rw [heq]
      exact hc
  rw [hermitianCFC_eq _ hC.isHermitian, hermitianCFC_eq _ hA.isHermitian,
    hermitianCFC_eq _ hB.isHermitian]
  rw [Matrix.le_iff]
  have hAcfc : (hA.isHermitian.cfc f).IsHermitian := by
    rw [← hA.isHermitian.cfc_eq]
    exact IsSelfAdjoint.cfc
  have hBcfc : (hB.isHermitian.cfc f).IsHermitian := by
    rw [← hB.isHermitian.cfc_eq]
    exact IsSelfAdjoint.cfc
  have hCcfc : (hC.isHermitian.cfc f).IsHermitian := by
    rw [← hC.isHermitian.cfc_eq]
    exact IsSelfAdjoint.cfc
  have hcomb : (a • hA.isHermitian.cfc f + b • hB.isHermitian.cfc f).IsHermitian :=
    (hAcfc.smul (IsSelfAdjoint.all a)).add (hBcfc.smul (IsSelfAdjoint.all b))
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hcomb.sub hCcfc)
  intro xi
  apply RCLike.nonneg_iff.mpr
  constructor
  · have h01 := (hconv xi).2 ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ha hb hab
    simp only [zero_smul, add_zero, one_smul, smul_eq_mul, mul_zero,
      mul_one, add_zero, zero_add] at h01
    rw [hline, hline1, hermitianCFC_eq _ hA.isHermitian, hermitianCFC_eq _ hB.isHermitian,
      hermitianCFC_eq _ hC.isHermitian] at h01
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      map_sub, map_add, RCLike.smul_re, RCLike.smul_re, RCLike.re_eq_complex_re]
    exact sub_nonneg.mpr h01
  · exact (hcomb.sub hCcfc).im_star_dotProduct_mulVec_self xi

/-- Matrix convexity makes every diagonal second quadratic form nonnegative. -/
theorem second_quadratic_nonneg_of_matrixConvex {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f PH) (hconv : MatrixConvex n f)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) {H : CMatrix n} (hH : H.IsHermitian)
    (xi : Fin n → ℂ) :
    0 ≤ 2 * ∑ p, ∑ i, ∑ j,
      (divDiff2 f (d p) (d i) (d j) : ℂ) *
        star (xi i) * H i p * H p j * xi j := by
  let D : CMatrix n := Matrix.diagonal fun i => (d i : ℂ)
  have hD : D.PosDef := Matrix.PosDef.diagonal fun i => RCLike.ofReal_pos.mpr (hd i)
  let S : Set ℝ := {t | (D + t • H).PosDef}
  have hSconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have hpos := (convex_posDef n) hx hy ha hb hab
    have heq : D + (a * x + b * y) • H = a • (D + x • H) + b • (D + y • H) := by
      calc
        D + (a * x + b * y) • H = (a + b) • D + (a * x + b * y) • H := by
          rw [hab, one_smul]
        _ = _ := by module
    change (D + (a * x + b * y) • H).PosDef
    rw [heq]
    exact hpos
  have h0 : (0 : ℝ) ∈ interior S := by
    rw [mem_interior_iff_mem_nhds]
    exact eventually_posDef_line hD hH
  have hQconv : ConvexOn ℝ S (fun t : ℝ =>
      (star xi ⬝ᵥ (hermitianCFC f (D + t • H) *ᵥ xi)).re) := by
    refine ⟨hSconv, ?_⟩
    intro x hx y hy a b ha hb hab
    have hpos := (convex_posDef n) hx hy ha hb hab
    have heq : D + (a * x + b * y) • H = a • (D + x • H) + b • (D + y • H) := by
      calc
        D + (a * x + b * y) • H = (a + b) • D + (a * x + b * y) • H := by
          rw [hab, one_smul]
        _ = _ := by module
    have horder := hconv.2 hx hy ha hb hab
    have hreal := (Matrix.le_iff.mp horder).re_dotProduct_nonneg xi
    rw [← heq] at hreal
    rw [← sub_nonneg]
    simpa only [Matrix.sub_mulVec, dotProduct_sub, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, map_sub, map_add, RCLike.smul_re,
      RCLike.re_eq_complex_re, smul_eq_mul] using hreal
  have hdiff : ∀ t ∈ S, DifferentiableAt ℝ (fun u : ℝ =>
      (star xi ⬝ᵥ (hermitianCFC f (D + u • H) *ᵥ xi)).re) t := by
    intro t ht
    have hfirst := hasDerivAt_quadratic_hermitianCFC_at_on (hf.of_le (by norm_num))
      hD hH xi ht
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hfirst).differentiableAt
  have hmono := (hQconv.monotoneOn_deriv hdiff).mono interior_subset
  have hsecond := hasDerivAt_re_quadratic_hermitianCFC_diagonal_on hf hd hH xi
  have hreal : 0 ≤ (2 * ∑ p, ∑ i, ∑ j,
      (divDiff2 f (d p) (d i) (d j) : ℂ) *
        star (xi i) * H i p * H p j * xi j).re :=
    hsecond.hasDerivWithinAt.nonneg_of_monotoneOn (isOpen_interior.preperfect 0 h0) hmono
  apply RCLike.nonneg_iff.mpr
  refine ⟨hreal, ?_⟩
  rw [second_quadratic_eq_sum_kraus f d H hH xi, map_sum]
  apply Finset.sum_eq_zero
  intro p hp
  exact (krausMatrix_isHermitian hf hd p).im_star_dotProduct_mulVec_self _

theorem quadratic_smul (K : CMatrix n) (c : ℂ) (eta : Fin n → ℂ) :
    star (c • eta) ⬝ᵥ (K *ᵥ (c • eta)) =
      (star c * c) * (star eta ⬝ᵥ (K *ᵥ eta)) := by
  simp only [Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, smul_smul]
  ring

/-- Hansen Theorem 3.5, necessity: matrix convexity implies positivity of every Kraus matrix. -/
theorem krausMatrix_posSemidef_of_matrixConvex {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f PH) (hconv : MatrixConvex n f)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) (p : Fin n) :
    (krausMatrix f d p).PosSemidef := by
  classical
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (krausMatrix_isHermitian hf hd p)
  intro eta
  let Q : Fin n → (Fin n → ℂ) → ℂ := fun q z => star z ⬝ᵥ (krausMatrix f d q *ᵥ z)
  have hnonzero (eta : Fin n → ℂ) (heta : eta p ≠ 0) : 0 ≤ Q p eta := by
    let xi : ℝ → Fin n → ℂ := fun e i => if i = p then 1 else (e : ℂ)⁻¹
    let a : ℝ → Fin n → ℂ := fun e i => if i = p then eta i else (e : ℂ) * eta i
    let H : ℝ → CMatrix n := fun e => Matrix.vecMulVec (star (a e)) (a e)
    let dir : ℝ → Fin n → Fin n → ℂ := fun e q i => xi e i * H e q i
    let R : ℂ := ∑ q ∈ Finset.univ.erase p, (star (eta q) * eta q) * Q q eta
    have hH (e : ℝ) : (H e).IsHermitian :=
      (Matrix.posSemidef_vecMulVec_star_self (a e)).isHermitian
    have hdir (e : ℝ) (he : 0 < e) (q : Fin n) :
        dir e q =
          (if q = p then star (eta p) else (e : ℂ) * star (eta q)) • eta := by
      funext i
      by_cases hq : q = p <;> by_cases hi : i = p <;>
        simp [dir, H, xi, a, hq, hi, Matrix.vecMulVec_apply, smul_eq_mul] <;>
        field_simp [Complex.ofReal_ne_zero.mpr he.ne']
    have hq (e : ℝ) (he : 0 < e) (q : Fin n) :
        Q q (dir e q) = if q = p then (star (eta p) * eta p) * Q p eta
          else (e : ℂ) ^ 2 * ((star (eta q) * eta q) * Q q eta) := by
      dsimp [Q]
      rw [hdir e he q]
      by_cases hqp : q = p
      · subst q
        simp only [ite_true]
        rw [quadratic_smul]
        simp only [RCLike.star_def, RCLike.conj_conj]
        ring
      · simp only [hqp, ite_false]
        rw [quadratic_smul]
        simp only [map_mul, RCLike.star_def, RCLike.conj_conj, Complex.conj_ofReal]
        ring
    have hid (e : ℝ) (he : 0 < e) :
        (∑ q, Q q (dir e q)) =
          (star (eta p) * eta p) * Q p eta + (e : ℂ) ^ 2 * R := by
      calc
        (∑ q, Q q (dir e q)) = Q p (dir e p) + ∑ q ∈ Finset.univ.erase p, Q q (dir e q) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ p)).symm
        _ = _ := by
          simp only [hq e he p, ite_true]
          have hs : (∑ q ∈ Finset.univ.erase p, Q q (dir e q)) = (e : ℂ) ^ 2 * R := by
            dsimp [R]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro q hq'
            have hqne : q ≠ p := (Finset.mem_erase.mp hq').1
            simp only [hq e he q, hqne, ite_false, RCLike.star_def]
          rw [hs]
    have htotal (e : ℝ) (he : 0 < e) : 0 ≤ ∑ q, Q q (dir e q) := by
      have hs := second_quadratic_nonneg_of_matrixConvex hf hconv hd (hH e) (xi e)
      have hid' := second_quadratic_eq_sum_kraus f d (H e) (hH e) (xi e)
      rw [hid'] at hs
      exact hs
    let delta : ℕ → ℝ := fun k => 1 / (k + 1 : ℝ)
    have hdelta : Tendsto delta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hdelta_pos (k : ℕ) : 0 < delta k := by dsimp [delta]; positivity
    have hdeltaC : Tendsto (fun k => (delta k : ℂ)) atTop (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).comp hdelta
    have hlim : Tendsto (fun k => (star (eta p) * eta p) * Q p eta +
        (delta k : ℂ) ^ 2 * R) atTop (𝓝 ((star (eta p) * eta p) * Q p eta)) := by
      simpa using tendsto_const_nhds.add ((hdeltaC.pow 2).mul_const R)
    have hlim_nonneg : 0 ≤ (star (eta p) * eta p) * Q p eta := by
      apply ge_of_tendsto hlim
      apply Eventually.of_forall
      intro k
      rw [← hid (delta k) (hdelta_pos k)]
      exact htotal (delta k) (hdelta_pos k)
    have hwp : star (eta p) * eta p = (Complex.normSq (eta p) : ℂ) := by
      simp [Complex.normSq_eq_conj_mul_self]
    rw [hwp] at hlim_nonneg
    have hscaled : 0 ≤ Complex.normSq (eta p) • Q p eta := by
      rw [RCLike.real_smul_eq_coe_mul]
      exact hlim_nonneg
    exact nonneg_of_smul_nonneg_of_pos_left hscaled (Complex.normSq_pos.mpr heta)
  by_cases heta : eta p = 0
  · let delta : ℕ → ℝ := fun k => 1 / (k + 1 : ℝ)
    let eta' : ℕ → Fin n → ℂ := fun k => eta + (delta k : ℂ) • Pi.single p 1
    have hdelta : Tendsto delta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hdeltaC : Tendsto (fun k => (delta k : ℂ)) atTop (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).comp hdelta
    have hdelta_pos (k : ℕ) : 0 < delta k := by dsimp [delta]; positivity
    have heta' (k : ℕ) : eta' k p ≠ 0 := by
      simp [eta', heta, (hdelta_pos k).ne']
    have hlimvec : Tendsto eta' atTop (𝓝 eta) := by
      have hzero : Tendsto (fun k => (delta k : ℂ) • Pi.single p (1 : ℂ)) atTop (𝓝 0) := by
        simpa using hdeltaC.smul_const (Pi.single p (1 : ℂ))
      simpa [eta'] using tendsto_const_nhds.add hzero
    have hcont : Continuous (fun z : Fin n → ℂ => star z ⬝ᵥ (krausMatrix f d p *ᵥ z)) := by
      fun_prop
    apply ge_of_tendsto (hcont.continuousAt.tendsto.comp hlimvec)
    apply Eventually.of_forall
    intro k
    simpa only [Function.comp_def, Q] using hnonzero (eta' k) (heta' k)
  · exact hnonzero eta heta

/-- Smooth Bendat–Sherman, forward direction (Hansen Theorem 3.6): `(n+1)`-matrix
convexity makes each fixed-anchor secant `n`-matrix monotone. -/
theorem bendatSherman_monotone {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f PH)
    (hconv : MatrixConvex (n + 1) f) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    MatrixMonotone n (fun t => divDiff1 f t t₀) := by
  apply matrixMonotone_of_loewnerMatrixC (contDiffOn_divDiff1_right hf ht₀)
  intro d hd
  let d' : Fin (n + 1) → ℝ := Fin.cases t₀ d
  have hd' : ∀ i, 0 < d' i := by
    intro i
    refine Fin.cases ht₀ (fun j => hd j) i
  have hK := krausMatrix_posSemidef_of_matrixConvex hf hconv hd' 0
  have hKsub := hK.submatrix (Fin.succ : Fin n → Fin (n + 1))
  have hmat : (2 : ℝ) • loewnerMatrixC (fun t => divDiff1 f t t₀) d =
      (krausMatrix f d' 0).submatrix Fin.succ Fin.succ := by
    ext i j
    simp only [Matrix.smul_apply, loewnerMatrixC, loewnerMatrix]
    change (2 : ℝ) • (divDiff1 (fun t => divDiff1 f t t₀) (d i) (d j) : ℂ) =
      ((2 * divDiff2 f t₀ (d i) (d j) : ℝ) : ℂ)
    rw [divDiff1_secant_on hf ht₀ (hd i) (hd j)]
    rw [two_smul]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have htwo : ((2 : ℝ) • loewnerMatrixC (fun t => divDiff1 f t t₀) d).PosSemidef := by
    rw [hmat]
    exact hKsub
  have hhalf := htwo.smul (show 0 ≤ (1 / 2 : ℝ) by norm_num)
  convert hhalf using 1
  module

theorem hermitianCFC_neg (f : ℝ → ℝ) {A : CMatrix n} (hA : A.IsHermitian) :
    hermitianCFC (fun x => -f x) A = -hermitianCFC f A := by
  rw [hermitianCFC_eq _ hA, hermitianCFC_eq _ hA, ← hA.cfc_eq, ← hA.cfc_eq,
    cfc_neg]

/-- Negating a function exchanges matrix convexity and matrix concavity. -/
theorem matrixConvex_neg_iff (f : ℝ → ℝ) :
    MatrixConvex n (fun x => -f x) ↔ MatrixConcave n f := by
  constructor
  · intro h
    refine ⟨convex_posDef n, ?_⟩
    intro A hA B hB a b ha hb hab
    have hC : (a • A + b • B).PosDef := (convex_posDef n) hA hB ha hb hab
    have hj := h.2 hA hB ha hb hab
    rw [hermitianCFC_neg _ hC.isHermitian, hermitianCFC_neg _ hA.isHermitian,
      hermitianCFC_neg _ hB.isHermitian] at hj
    have hneg : -(a • hermitianCFC f A + b • hermitianCFC f B) =
        a • (-hermitianCFC f A) + b • (-hermitianCFC f B) := by module
    apply neg_le_neg_iff.mp
    rw [hneg]
    exact hj
  · intro h
    refine ⟨convex_posDef n, ?_⟩
    intro A hA B hB a b ha hb hab
    have hC : (a • A + b • B).PosDef := (convex_posDef n) hA hB ha hb hab
    have hj := h.2 hA hB ha hb hab
    rw [hermitianCFC_neg _ hC.isHermitian, hermitianCFC_neg _ hA.isHermitian,
      hermitianCFC_neg _ hB.isHermitian]
    have hneg : -(a • hermitianCFC f A + b • hermitianCFC f B) =
        a • (-hermitianCFC f A) + b • (-hermitianCFC f B) := by module
    rw [← hneg]
    exact neg_le_neg hj

/-- Negating a function exchanges matrix monotonicity and matrix antitonicity. -/
theorem matrixAntitone_iff_matrixMonotone_neg (f : ℝ → ℝ) :
    MatrixAntitone n f ↔ MatrixMonotone n (fun x => -f x) := by
  constructor
  · intro h A B hA hB hAB
    have hj : hB.isHermitian.cfc f ≤ hA.isHermitian.cfc f := h A B hA hB hAB
    have hj' : -hA.isHermitian.cfc f ≤ -hB.isHermitian.cfc f := neg_le_neg hj
    rw [← hA.isHermitian.cfc_eq, ← hB.isHermitian.cfc_eq, cfc_neg, cfc_neg]
    simpa only [hA.isHermitian.cfc_eq, hB.isHermitian.cfc_eq] using hj'
  · intro h A B hA hB hAB
    have hj : -hA.isHermitian.cfc f ≤ -hB.isHermitian.cfc f := by
      simpa only [← hA.isHermitian.cfc_eq, ← hB.isHermitian.cfc_eq, cfc_neg] using
        h A B hA hB hAB
    exact neg_le_neg_iff.mp hj

/-- Concave/antitone Bendat–Sherman, forward direction, obtained by negating `f`. -/
theorem bendatSherman_antitone {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f PH)
    (hconc : MatrixConcave (n + 1) f) (t₀ : ℝ) (ht₀ : 0 < t₀) :
    MatrixAntitone n (fun t => divDiff1 f t t₀) := by
  rw [matrixAntitone_iff_matrixMonotone_neg]
  simpa only [divDiff1_neg] using
    bendatSherman_monotone (n := n) hf.neg
      ((matrixConvex_neg_iff (n := n + 1) f).mpr hconc) t₀ ht₀

/-- Concave/antitone Bendat–Sherman, reverse direction, obtained by negating `f`. -/
theorem bendatSherman_concave {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f PH)
    (hsec : ∀ t₀ > 0, MatrixAntitone n (fun t => divDiff1 f t t₀)) :
    MatrixConcave n f := by
  rw [← matrixConvex_neg_iff]
  apply bendatSherman_convex hf.neg
  intro t₀ ht₀
  simp only [divDiff1_neg]
  exact (matrixAntitone_iff_matrixMonotone_neg (n := n)
    (fun t => divDiff1 f t t₀)).mp (hsec t₀ ht₀)

/-- Matrix monotonicity is preserved by positive scalar translation. -/
theorem matrixMonotone_comp_add {g : ℝ → ℝ} (hcont : ContinuousOn g PH)
    {ε : ℝ} (hε : 0 < ε) (hg : MatrixMonotone n g) :
    MatrixMonotone n (fun t => g (t + ε)) := by
  intro A B hA hB hAB
  let Aε := A + algebraMap ℝ (CMatrix n) ε
  let Bε := B + algebraMap ℝ (CMatrix n) ε
  have hAε : Aε.PosDef := hA.add (posDef_algebraMap_real hε)
  have hBε : Bε.PosDef := hB.add (posDef_algebraMap_real hε)
  have hABε : Aε ≤ Bε := by
    simpa only [Aε, Bε, add_comm] using add_le_add_right hAB (algebraMap ℝ (CMatrix n) ε)
  have h := hg Aε Bε hAε hBε hABε
  have hAeq := cfc_add_real hA hcont hε
  have hBeq := cfc_add_real hB hcont hε
  rw [← hAeq, ← hBeq]
  simpa only [hAε.isHermitian.cfc_eq, hBε.isHermitian.cfc_eq, Aε, Bε] using h

/-- Matrix antitonicity is preserved by positive scalar translation. -/
theorem matrixAntitone_comp_add {g : ℝ → ℝ} (hcont : ContinuousOn g PH)
    {ε : ℝ} (hε : 0 < ε) (hg : MatrixAntitone n g) :
    MatrixAntitone n (fun t => g (t + ε)) := by
  intro A B hA hB hAB
  let Aε := A + algebraMap ℝ (CMatrix n) ε
  let Bε := B + algebraMap ℝ (CMatrix n) ε
  have hAε : Aε.PosDef := hA.add (posDef_algebraMap_real hε)
  have hBε : Bε.PosDef := hB.add (posDef_algebraMap_real hε)
  have hABε : Aε ≤ Bε := by
    simpa only [Aε, Bε, add_comm] using add_le_add_right hAB (algebraMap ℝ (CMatrix n) ε)
  have h := hg Aε Bε hAε hBε hABε
  have hAeq := cfc_add_real hA hcont hε
  have hBeq := cfc_add_real hB hcont hε
  rw [← hAeq, ← hBeq]
  simpa only [hAε.isHermitian.cfc_eq, hBε.isHermitian.cfc_eq, Aε, Bε] using h

/-- Pointwise limits on `PH` preserve matrix antitonicity. -/
theorem matrixAntitone_of_tendsto_on {ι : Type*} {l : Filter ι} [NeBot l]
    {F : ι → ℝ → ℝ} {g : ℝ → ℝ} (hF : ∀ k, MatrixAntitone n (F k))
    (h : ∀ x, 0 < x → Tendsto (fun k => F k x) l (𝓝 (g x))) :
    MatrixAntitone n g := by
  intro A B hA hB hAB
  apply le_of_tendsto_of_tendsto
    (tendsto_hermitian_cfc_eigenvalues hB.isHermitian
      (fun i => h _ (hB.eigenvalues_pos i)))
    (tendsto_hermitian_cfc_eigenvalues hA.isHermitian
      (fun i => h _ (hA.eigenvalues_pos i)))
  exact Eventually.of_forall fun k => hF k A B hA hB hAB

/-- Pointwise limits on `PH` preserve matrix monotonicity. -/
theorem matrixMonotone_of_tendsto_on {ι : Type*} {l : Filter ι} [NeBot l]
    {F : ι → ℝ → ℝ} {g : ℝ → ℝ} (hF : ∀ᶠ k in l, MatrixMonotone n (F k))
    (h : ∀ x, 0 < x → Tendsto (fun k => F k x) l (𝓝 (g x))) :
    MatrixMonotone n g := by
  intro A B hA hB hAB
  apply le_of_tendsto_of_tendsto
    (tendsto_hermitian_cfc_eigenvalues hA.isHermitian
      (fun i => h _ (hA.eigenvalues_pos i)))
    (tendsto_hermitian_cfc_eigenvalues hB.isHermitian
      (fun i => h _ (hB.eigenvalues_pos i)))
  exact hF.mono fun k hk => hk A B hA hB hAB

/-- Pointwise limits on `PH` preserve matrix convexity. -/
theorem matrixConvex_of_tendsto_on {ι : Type*} {l : Filter ι} [NeBot l]
    {F : ι → ℝ → ℝ} {g : ℝ → ℝ} (hF : ∀ᶠ k in l, MatrixConvex n (F k))
    (h : ∀ x, 0 < x → Tendsto (fun k => F k x) l (𝓝 (g x))) :
    MatrixConvex n g := by
  refine ⟨convex_posDef n, ?_⟩
  intro A hA B hB a b ha hb hab
  have hC : (a • A + b • B).PosDef := (convex_posDef n) hA hB ha hb hab
  have hlimA : Tendsto (fun k => hermitianCFC (F k) A) l (𝓝 (hermitianCFC g A)) := by
    simpa only [hermitianCFC_eq _ hA.isHermitian] using
      tendsto_hermitian_cfc_eigenvalues hA.isHermitian
        (fun i => h _ (hA.eigenvalues_pos i))
  have hlimB : Tendsto (fun k => hermitianCFC (F k) B) l (𝓝 (hermitianCFC g B)) := by
    simpa only [hermitianCFC_eq _ hB.isHermitian] using
      tendsto_hermitian_cfc_eigenvalues hB.isHermitian
        (fun i => h _ (hB.eigenvalues_pos i))
  have hlimC : Tendsto (fun k => hermitianCFC (F k) (a • A + b • B)) l
      (𝓝 (hermitianCFC g (a • A + b • B))) := by
    simpa only [hermitianCFC_eq _ hC.isHermitian] using
      tendsto_hermitian_cfc_eigenvalues hC.isHermitian
        (fun i => h _ (hC.eigenvalues_pos i))
  apply le_of_tendsto_of_tendsto hlimC ((tendsto_const_nhds.smul hlimA).add
    (tendsto_const_nhds.smul hlimB))
  filter_upwards [hF] with k hk
  simpa only [hermitianCFC_eq _ hC.isHermitian, hermitianCFC_eq _ hA.isHermitian,
    hermitianCFC_eq _ hB.isHermitian] using hk.2 hA hB ha hb hab

/-- A differentiable convex function on an open set has a continuous derivative. Fixed secants on
both sides of a point squeeze the monotone derivative; no second derivative is needed. -/
theorem convexOn_continuousOn_deriv {S : Set ℝ} {f : ℝ → ℝ} (hS : IsOpen S)
    (hconv : ConvexOn ℝ S f) (hfd : ∀ x ∈ S, DifferentiableAt ℝ f x) :
    ContinuousOn (deriv f) S := by
  intro x hx
  have hmono := hconv.monotoneOn_deriv hfd
  have hSnhds (y : ℝ) (hy : y ∈ S) : S ∈ 𝓝 y := hS.mem_nhds hy
  have hleft : ContinuousWithinAt (deriv f) (Iic x) x := by
    apply tendsto_order.2
    constructor
    · intro l hl
      have hsl := (tendsto_order.1 ((hfd x hx).hasDerivAt.tendsto_slope.mono_left
        (nhdsLT_le_nhdsNE x))).1 l hl
      have hSx : S ∈ 𝓝[<] x := mem_nhdsWithin_of_mem_nhds (hSnhds x hx)
      have hev : ∀ᶠ z in 𝓝[<] x, l < slope f x z ∧ z ∈ S ∧ z < x := by
        filter_upwards [hsl, hSx, self_mem_nhdsWithin] with z hzl hzS hzx
        exact ⟨hzl, hzS, hzx⟩
      obtain ⟨z, hzl, hzS, hzx⟩ := hev.exists
      have hcontSlope : ContinuousAt (fun y => slope f z y) x := by
        simp only [slope_def_field]
        exact ((hfd x hx).continuousAt.sub continuousAt_const).div
          (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr (ne_of_gt hzx))
      have hlim : Tendsto (fun y => slope f z y) (𝓝[≤] x) (𝓝 (slope f z x)) :=
        hcontSlope.tendsto.mono_left nhdsWithin_le_nhds
      have hzl' : l < slope f z x := by rwa [slope_comm]
      have hev := (tendsto_order.1 hlim).1 l hzl'
      filter_upwards [hev, Ioc_mem_nhdsLE hzx,
        mem_nhdsWithin_of_mem_nhds (hSnhds x hx)] with y hyl hy hyS
      exact hyl.trans_le (hconv.slope_le_deriv hzS hyS hy.1 (hfd y hyS))
    · intro m hm
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hSnhds x hx),
        self_mem_nhdsWithin] with y hyS hy
      exact (hmono hyS hx hy).trans_lt hm
  have hright : ContinuousWithinAt (deriv f) (Ici x) x := by
    apply tendsto_order.2
    constructor
    · intro l hl
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hSnhds x hx),
        self_mem_nhdsWithin] with y hyS hy
      exact hl.trans_le (hmono hx hyS hy)
    · intro m hm
      have hsr := (tendsto_order.1 ((hfd x hx).hasDerivAt.tendsto_slope.mono_left
        (nhdsGT_le_nhdsNE x))).2 m hm
      have hSx : S ∈ 𝓝[>] x := mem_nhdsWithin_of_mem_nhds (hSnhds x hx)
      have hev : ∀ᶠ z in 𝓝[>] x, slope f x z < m ∧ z ∈ S ∧ x < z := by
        filter_upwards [hsr, hSx, self_mem_nhdsWithin] with z hzm hzS hxz
        exact ⟨hzm, hzS, hxz⟩
      obtain ⟨z, hzm, hzS, hxz⟩ := hev.exists
      have hcontSlope : ContinuousAt (fun y => slope f y z) x := by
        simp only [slope_def_field]
        exact (continuousAt_const.sub (hfd x hx).continuousAt).div
          (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr (ne_of_gt hxz))
      have hlim : Tendsto (fun y => slope f y z) (𝓝[≥] x) (𝓝 (slope f x z)) :=
        hcontSlope.tendsto.mono_left nhdsWithin_le_nhds
      have hev := (tendsto_order.1 hlim).2 m hzm
      filter_upwards [hev, Ico_mem_nhdsGE hxz,
        mem_nhdsWithin_of_mem_nhds (hSnhds x hx)] with y hym hy hyS
      exact (hconv.deriv_le_slope hyS hzS hy.2 (hfd y hyS)).trans_lt hym
  exact (continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩).continuousWithinAt

/-- Secant monotonicity itself implies differentiability, because each secant is continuous at its
anchor and agrees with the ordinary slope at every punctured point. -/
theorem differentiableOn_of_operatorMonotone_secants {f : ℝ → ℝ}
    (hsec : ∀ t₀ > 0, OperatorMonotone (fun t => divDiff1 f t t₀)) :
    DifferentiableOn ℝ f PH := by
  intro x hx
  let g : ℝ → ℝ := fun t => divDiff1 f t x
  have hgcont : ContinuousAt g x := ((matrixMonotone_two_scalar (hsec x hx 2)).2 x hx).continuousAt
    (isOpen_Ioi.mem_nhds hx)
  have hslope : Tendsto (slope f x) (𝓝[≠] x) (𝓝 (deriv f x)) := by
    have hlim : Tendsto g (𝓝[≠] x) (𝓝 (deriv f x)) := by
      simpa only [g, divDiff1_same] using hgcont.tendsto.mono_left nhdsWithin_le_nhds
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htx : t ≠ x := by simpa using ht
    simp only [g, divDiff1_of_ne _ htx, slope_def_field]
  exact (hasDerivAt_iff_tendsto_slope.mpr hslope).differentiableAt.differentiableWithinAt

/-- Off-diagonal secant monotonicity implies scalar convexity on `PH`. -/
theorem convexOn_of_operatorMonotone_secants {f : ℝ → ℝ}
    (hsec : ∀ t₀ > 0, OperatorMonotone (fun t => divDiff1 f t t₀)) : ConvexOn ℝ PH f := by
  apply convexOn_of_slope_mono_adjacent (convex_Ioi 0)
  intro x y z hx hz hxy hyz
  have hy : 0 < y := hx.trans hxy
  have h := matrixMonotone_two_monotoneOn (hsec y hy 2) hx hz (hxy.trans hyz).le
  rw [divDiff1_comm f x y, divDiff1_of_ne _ hxy.ne', divDiff1_of_ne _ hyz.ne'] at h
  exact h

/-- Hansen Theorem 3.7: an operator-convex function is differentiable at every positive point.
The bounded subsequence is used only to bootstrap differentiability; continuity of the limiting
operator-monotone secant identifies its diagonal value as a two-sided derivative. -/
theorem operatorConvex_differentiableOn {f : ℝ → ℝ} (hf : OperatorConvex f) :
    DifferentiableOn ℝ f PH := by
  have hcont : ContinuousOn f PH := (matrixConvex_one_scalar (hf 1)).continuousOn isOpen_Ioi
  have hreg : ∀ ε > 0, ConvexOn ℝ PH (regularize f ε) := fun ε hε =>
    matrixConvex_one_scalar (matrixConvex_regularize hcont (hf 1) hε)
  intro x hx
  obtain ⟨L, φ, hφ, hL⟩ := exists_tendsto_subseq_deriv_regularize hcont hreg hx
  have hδ : Tendsto (fun k : ℕ => 1 / (k + 1 : ℝ)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity⟩
  have hδφ : Tendsto (fun k => 1 / (φ k + 1 : ℝ)) atTop (𝓝[>] 0) :=
    hδ.comp hφ.tendsto_atTop
  have hval {y : ℝ} (hy : 0 < y) :
      Tendsto (fun k => regularize f (1 / (φ k + 1 : ℝ)) y) atTop (𝓝 (f y)) :=
    (tendsto_regularize_of_continuousOn hcont hy).comp hδφ
  let F : ℕ → ℝ → ℝ := fun k t =>
    divDiff1 (regularize f (1 / (φ k + 1 : ℝ))) t x
  let G : ℝ → ℝ := Function.update (fun t => divDiff1 f t x) x L
  have hF (k : ℕ) : OperatorMonotone (F k) := by
    intro n
    exact bendatSherman_monotone
      ((contDiff_regularize hcont (1 / (φ k + 1 : ℝ))).of_le (by norm_num)).contDiffOn
      (matrixConvex_regularize hcont (hf (n + 1)) (by positivity)) x hx
  have hlimG {t : ℝ} (ht : 0 < t) : Tendsto (fun k => F k t) atTop (𝓝 (G t)) := by
    by_cases htx : t = x
    · subst t
      simpa only [F, G, divDiff1_same, Function.update_self] using hL
    · have hoff := ((hval ht).sub (hval hx)).div_const (t - x)
      simpa only [F, G, divDiff1_of_ne _ htx, Function.update_of_ne htx] using hoff
  have hG (n : ℕ) : MatrixMonotone n G :=
    matrixMonotone_of_tendsto_on (Eventually.of_forall fun k => hF k n) (fun _ hy => hlimG hy)
  have hGcont : ContinuousAt G x :=
    ((matrixMonotone_two_scalar (hG 2)).2 x hx).continuousAt (isOpen_Ioi.mem_nhds hx)
  have hslope : Tendsto (slope f x) (𝓝[≠] x) (𝓝 L) := by
    have hlim : Tendsto G (𝓝[≠] x) (𝓝 L) := by
      simpa only [G, Function.update_self] using
        hGcont.tendsto.mono_left nhdsWithin_le_nhds
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htx : t ≠ x := by simpa using ht
    simp only [G, Function.update_of_ne htx, divDiff1_of_ne _ htx, slope_def_field]
  exact (hasDerivAt_iff_tendsto_slope.mpr hslope).differentiableAt.differentiableWithinAt

/-- The mollified derivatives converge to the genuine derivative at every positive point. -/
theorem tendsto_regularize_deriv {f : ℝ → ℝ} (hf : OperatorConvex f) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε => deriv (regularize f ε) x) (𝓝[>] 0) (𝓝 (deriv f x)) := by
  have hcont : ContinuousOn f PH := (matrixConvex_one_scalar (hf 1)).continuousOn isOpen_Ioi
  have hreg : ∀ ε > 0, ConvexOn ℝ PH (regularize f ε) := fun ε hε =>
    matrixConvex_one_scalar (matrixConvex_regularize hcont (hf 1) hε)
  have hdiff : DifferentiableAt ℝ f x :=
    (operatorConvex_differentiableOn hf x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)
  exact tendsto_deriv_regularize_of_hasDerivAt hcont hreg hx hdiff.hasDerivAt

/-- Pointwise convergence of mollified first divided differences, including the diagonal. -/
theorem tendsto_regularize_divDiff_all {f : ℝ → ℝ} (hf : OperatorConvex f)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    Tendsto (fun ε => divDiff1 (regularize f ε) t s) (𝓝[>] 0) (𝓝 (divDiff1 f t s)) := by
  have hcont : ContinuousOn f PH := (matrixConvex_one_scalar (hf 1)).continuousOn isOpen_Ioi
  by_cases hts : t = s
  · subst s
    simpa only [divDiff1_same] using tendsto_regularize_deriv hf ht
  · simp only [divDiff1_of_ne _ hts]
    exact ((tendsto_regularize_of_continuousOn hcont ht).sub
      (tendsto_regularize_of_continuousOn hcont hs)).div_const (t - s)

/-- Integrability of a mollified divided-difference integrand, including coincident arguments. -/
theorem integrable_divDiff1_regularize {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f PH)
    {ε t s : ℝ} (hε : 0 < ε) (ht : 0 < t) (hs : 0 < s) :
    Integrable (fun y => (regularizeBump ε).normed volume y *
      divDiff1 f (t + 2 * ε - y) (s + 2 * ε - y)) volume := by
  let a := min t s / 2
  let b := max t s + 1 + 3 * ε
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by
    dsimp [a, b]
    have hmin : min t s ≤ max t s := min_le_max
    have hminpos : 0 < min t s := lt_min ht hs
    linarith
  obtain ⟨F, hF, hFeq⟩ := contDiff_localizePH hf ha hab
  let φ : ℝ → ℝ := (regularizeBump ε).normed volume
  have htU {y : ℝ} (hy : |y| < ε) : t + 2 * ε - y ∈ Ioo a b := by
    have hylo := (abs_lt.mp hy).1
    have hyhi := (abs_lt.mp hy).2
    have hmin := min_le_left t s
    have hmax := le_max_left t s
    dsimp [a, b]
    constructor <;> linarith
  have hsU {y : ℝ} (hy : |y| < ε) : s + 2 * ε - y ∈ Ioo a b := by
    have hylo := (abs_lt.mp hy).1
    have hyhi := (abs_lt.mp hy).2
    have hmin := min_le_right t s
    have hmax := le_max_right t s
    dsimp [a, b]
    constructor <;> linarith
  have hmap : Continuous (fun y : ℝ => (t + 2 * ε - y, s + 2 * ε - y)) := by fun_prop
  have hcont : Continuous (fun y => φ y *
      divDiff1 F (t + 2 * ε - y) (s + 2 * ε - y)) :=
    (regularizeBump ε).continuous_normed.mul ((continuous_divDiff1 hF).comp hmap)
  have hInt : Integrable (fun y => φ y *
      divDiff1 F (t + 2 * ε - y) (s + 2 * ε - y)) volume :=
    hcont.integrable_of_hasCompactSupport (regularizeBump ε).hasCompactSupport_normed.mul_right
  apply (integrable_congr (Eventually.of_forall ?_)).mp hInt
  intro y
  change φ y * divDiff1 F (t + 2 * ε - y) (s + 2 * ε - y) =
    φ y * divDiff1 f (t + 2 * ε - y) (s + 2 * ε - y)
  by_cases hy : φ y = 0
  · simp [hy]
  have hySupp : y ∈ Function.support φ := hy
  change y ∈ Function.support ((regularizeBump ε).normed volume) at hySupp
  have hyBall : y ∈ Metric.ball (0 : ℝ) ε := by
    rwa [(regularizeBump ε).support_normed_eq, regularizeBump_rOut hε] at hySupp
  have hyabs : |y| < ε := by simpa [mem_ball_zero_iff, Real.norm_eq_abs] using hyBall
  rw [divDiff1_eqOn_of_isOpen isOpen_Ioo hFeq (htU hyabs) (hsU hyabs)]

/-- The derivative of the translated mollification is the corresponding integral of the genuine
derivative. A compactly supported localization lets the convolution derivative theorem handle the
diagonal without an approximation or a one-sided derivative. -/
theorem deriv_regularize {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f PH) {ε x : ℝ}
    (hε : 0 < ε) (hx : 0 < x) :
    deriv (regularize f ε) x = ∫ y, (regularizeBump ε).normed volume y *
      deriv f (x + 2 * ε - y) := by
  let a := x / 2
  let b := x + 1 + 3 * ε
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a, b]; linarith
  obtain ⟨F, hF, hFcompact, hFeq⟩ := exists_contDiff_hasCompactSupport_localizePH hf ha hab
  let φ : ℝ → ℝ := (regularizeBump ε).normed volume
  have hargU {x' y : ℝ} (hx' : x' ∈ Ioo (x / 2) (x + 1)) (hy : |y| < ε) :
      x' + 2 * ε - y ∈ Ioo a b := by
    have hylo := (abs_lt.mp hy).1
    have hyhi := (abs_lt.mp hy).2
    dsimp [a, b]
    constructor <;> linarith [hx'.1, hx'.2]
  have hline : HasDerivAt (fun x' : ℝ => x' + 2 * ε) 1 x := by
    simpa using (hasDerivAt_id x).add_const (2 * ε)
  have hconv := hFcompact.hasDerivAt_convolution_right (μ := volume) (lsmul ℝ ℝ)
    ((regularizeBump ε).continuous_normed (μ := volume)).locallyIntegrable hF (x + 2 * ε)
  have hcomp := hconv.comp x hline
  have hcomp' : HasDerivAt (fun x' => (φ ⋆[lsmul ℝ ℝ, volume] F) (x' + 2 * ε))
      ((φ ⋆[lsmul ℝ ℝ, volume] deriv F) (x + 2 * ε)) x := by
    simpa only [Function.comp_def, mul_one] using hcomp
  have hev : (fun x' => regularize f ε x') =ᶠ[𝓝 x]
      fun x' => (φ ⋆[lsmul ℝ ℝ, volume] F) (x' + 2 * ε) := by
    have hxIoo : x ∈ Ioo (x / 2) (x + 1) := by constructor <;> linarith
    filter_upwards [Ioo_mem_nhds hxIoo.1 hxIoo.2] with x' hx'
    rw [regularize_eq_integral_capped, regularizeRadius_of_pos hε]
    simp only [convolution_def, lsmul_apply, smul_eq_mul]
    apply integral_congr_ae
    filter_upwards with y
    change φ y * regularizeExtension f ε (x' + 2 * ε - y) = φ y * F (x' + 2 * ε - y)
    by_cases hy : φ y = 0
    · simp [hy]
    have hySupp : y ∈ Function.support φ := hy
    change y ∈ Function.support ((regularizeBump ε).normed volume) at hySupp
    have hyBall : y ∈ Metric.ball (0 : ℝ) ε := by
      rwa [(regularizeBump ε).support_normed_eq, regularizeBump_rOut hε] at hySupp
    have hyabs : |y| < ε := by simpa [mem_ball_zero_iff, Real.norm_eq_abs] using hyBall
    have hzU := hargU hx' hyabs
    have hzε : ε ≤ x' + 2 * ε - y := by
      have hyhi := (abs_lt.mp hyabs).2
      have hxa := hx'.1
      linarith
    rw [regularizeExtension, regularizeRadius_of_pos hε, max_eq_left hzε, hFeq hzU]
  have hder := hcomp'.congr_of_eventuallyEq hev
  rw [hder.deriv]
  simp only [convolution_def, lsmul_apply, smul_eq_mul]
  apply integral_congr_ae
  filter_upwards with y
  change φ y * deriv F (x + 2 * ε - y) = φ y * deriv f (x + 2 * ε - y)
  by_cases hy : φ y = 0
  · simp [hy]
  have hySupp : y ∈ Function.support φ := hy
  change y ∈ Function.support ((regularizeBump ε).normed volume) at hySupp
  have hyBall : y ∈ Metric.ball (0 : ℝ) ε := by
    rwa [(regularizeBump ε).support_normed_eq, regularizeBump_rOut hε] at hySupp
  have hyabs : |y| < ε := by simpa [mem_ball_zero_iff, Real.norm_eq_abs] using hyBall
  have hxIoo : x ∈ Ioo (x / 2) (x + 1) := by constructor <;> linarith
  have hzU := hargU hxIoo hyabs
  exact congrArg (fun z : ℝ => φ y * z)
    ((hFeq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hzU)).deriv_eq)

/-- Mollification commutes with first divided differences by a compactly supported integral,
with the derivative formula supplying the equal-argument branch. -/
theorem divDiff1_regularize {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f PH) {ε t s : ℝ}
    (hε : 0 < ε) (ht : 0 < t) (hs : 0 < s) :
    divDiff1 (regularize f ε) t s = ∫ y, (regularizeBump ε).normed volume y *
      divDiff1 f (t + 2 * ε - y) (s + 2 * ε - y) := by
  by_cases hts : t = s
  · subst s
    simpa only [divDiff1_same] using deriv_regularize hf hε ht
  · have hIntt := integrable_regularize_integrand hf.continuousOn hε ht
    have hInts := integrable_regularize_integrand hf.continuousOn hε hs
    rw [divDiff1_of_ne _ hts, regularize_eq_integral hε ht, regularize_eq_integral hε hs,
      ← integral_sub hIntt hInts, ← integral_div]
    apply integral_congr_ae
    filter_upwards with y
    have hne : t + 2 * ε - y ≠ s + 2 * ε - y := by
      intro h
      apply hts
      linarith
    rw [divDiff1_of_ne _ hne]
    rw [show t + 2 * ε - y - (s + 2 * ε - y) = t - s by ring]
    ring

/-- Operator-convex functions are `C¹` on `PH`, with no differentiability hypothesis. -/
theorem operatorConvex_contDiffOn_one {f : ℝ → ℝ} (hf : OperatorConvex f) :
    ContDiffOn ℝ 1 f PH := by
  have hdiff := operatorConvex_differentiableOn hf
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
  refine ⟨hdiff, ?_⟩
  have hcont := convexOn_continuousOn_deriv isOpen_Ioi (matrixConvex_one_scalar (hf 1))
    (fun x hx => (hdiff x hx).differentiableAt (isOpen_Ioi.mem_nhds hx))
  exact hcont.congr fun _ hx => derivWithin_of_isOpen isOpen_Ioi hx

/-- Negation exchanges the all-dimension convexity and concavity predicates. -/
theorem operatorConvex_neg_iff (f : ℝ → ℝ) :
    OperatorConvex (fun x => -f x) ↔ OperatorConcave f := by
  constructor
  · intro h n
    exact (matrixConvex_neg_iff (n := n) f).mp (h n)
  · intro h n
    exact (matrixConvex_neg_iff (n := n) f).mpr (h n)

/-- Operator-concave functions are `C¹` on `PH`, by negation. -/
theorem operatorConcave_contDiffOn_one {f : ℝ → ℝ} (hf : OperatorConcave f) :
    ContDiffOn ℝ 1 f PH := by
  have h := operatorConvex_contDiffOn_one ((operatorConvex_neg_iff f).mpr hf)
  simpa only [neg_neg] using h.neg

/-- Operator-monotone functions are `C¹` on `PH`, using their operator concavity. -/
theorem operatorMonotone_contDiffOn_one {f : ℝ → ℝ} (hf : OperatorMonotone f) :
    ContDiffOn ℝ 1 f PH :=
  operatorConcave_contDiffOn_one (fun n => operatorMonotone_concave hf n)

/-- Nonsmooth Bendat–Sherman, forward direction: every fixed-anchor secant of an operator-convex
function is operator monotone. The diagonal uses `tendsto_regularize_deriv` explicitly. -/
theorem operatorMonotone_secants_of_operatorConvex {f : ℝ → ℝ} (hf : OperatorConvex f)
    (t₀ : ℝ) (ht₀ : 0 < t₀) : OperatorMonotone (fun t => divDiff1 f t t₀) := by
  have hcont : ContinuousOn f PH := (matrixConvex_one_scalar (hf 1)).continuousOn isOpen_Ioi
  intro n
  apply matrixMonotone_of_tendsto_on (l := 𝓝[>] 0)
    (F := fun ε t => divDiff1 (regularize f ε) t t₀)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact bendatSherman_monotone
      ((contDiff_regularize hcont ε).of_le (by norm_num)).contDiffOn
      (matrixConvex_regularize hcont (hf (n + 1)) hε) t₀ ht₀
  · intro t ht
    exact tendsto_regularize_divDiff_all hf ht ht₀

/-- Continuous entry evaluation for the operator-norm topology on matrices. -/
noncomputable def matrixEntryCLM (i j : Fin n) : CMatrix n →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Continuous insertion of one matrix entry for the operator-norm topology. -/
noncomputable def matrixSingleCLM (i j : Fin n) : ℂ →L[ℂ] CMatrix n :=
  LinearMap.toContinuousLinearMap (Matrix.singleLinearMap ℂ i j)

@[simp] theorem matrixEntryCLM_apply (i j : Fin n) (M : CMatrix n) :
    matrixEntryCLM i j M = M i j := rfl

@[simp] theorem matrixSingleCLM_apply (i j : Fin n) (z : ℂ) :
    matrixSingleCLM i j z = Matrix.single i j z := rfl

/-- CFC of a mollified secant is the integral of the shifted original secants. The proof uses a
fixed eigenbasis, so every scalar entry is integrable by the first-level divided-difference
formula; no second derivative is needed. -/
theorem cfc_regularize_divDiff {n : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f PH)
    {ε t₀ : ℝ} (hε : 0 < ε) (ht₀ : 0 < t₀) {A : CMatrix n} (hA : A.PosDef) :
    hA.isHermitian.cfc (fun t => divDiff1 (regularize f ε) t t₀) =
        ∫ y, (regularizeBump ε).normed volume y •
          hA.isHermitian.cfc (fun t => divDiff1 f (t + 2 * ε - y) (t₀ + 2 * ε - y)) ∧
      Integrable (fun y => (regularizeBump ε).normed volume y •
        hA.isHermitian.cfc (fun t => divDiff1 f (t + 2 * ε - y) (t₀ + 2 * ε - y))) volume := by
  let U := hA.isHermitian.eigenvectorUnitary
  let E : CMatrix n →L[ℂ] CMatrix n :=
    (ContinuousLinearMap.mulLeftRight ℂ (CMatrix n)) (U : CMatrix n) (star U : CMatrix n)
  let D : ℝ → CMatrix n := fun y => Matrix.diagonal fun i =>
    (((regularizeBump ε).normed volume y *
      divDiff1 f (hA.isHermitian.eigenvalues i + 2 * ε - y) (t₀ + 2 * ε - y) : ℝ) : ℂ)
  let M : ℝ → CMatrix n := fun y => (regularizeBump ε).normed volume y •
    hA.isHermitian.cfc (fun t => divDiff1 f (t + 2 * ε - y) (t₀ + 2 * ε - y))
  have hDsmul (y : ℝ) : D y = ((regularizeBump ε).normed volume y : ℂ) •
      Matrix.diagonal (fun i =>
        (divDiff1 f (hA.isHermitian.eigenvalues i + 2 * ε - y) (t₀ + 2 * ε - y) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [D]
    · simp [D, hij]
  have hM (y : ℝ) : M y = E (D y) := by
    simp only [M, E, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      ContinuousLinearMap.mulLeftRight_apply]
    rw [hDsmul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    dsimp only [U]
    rfl
  have hDentry (i j : Fin n) : Integrable (fun y => D y i j) volume := by
    by_cases hij : i = j
    · subst j
      simp only [D, Matrix.diagonal_apply_eq]
      exact Complex.ofRealCLM.integrable_comp
        (integrable_divDiff1_regularize hf hε (hA.eigenvalues_pos i) ht₀)
    · simp [D, hij]
  have hDint : Integrable D volume := by
    rw [show D = fun y => ∑ i, ∑ j, matrixSingleCLM i j (D y i j) by
      funext y
      exact Matrix.matrix_eq_sum_single (D y)]
    exact integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ =>
        (matrixSingleCLM i j).integrable_comp (hDentry i j)
  have hMInt : Integrable M volume := by
    rw [show M = fun y => E (D y) from funext hM]
    exact E.integrable_comp hDint
  refine ⟨?_, hMInt⟩
  have hDiag : (Matrix.diagonal fun i =>
      (divDiff1 (regularize f ε) (hA.isHermitian.eigenvalues i) t₀ : ℂ)) = ∫ y, D y := by
    ext i j
    have hentry := (matrixEntryCLM i j).integral_comp_comm hDint
    have hentry' : (∫ y, D y) i j = ∫ y, D y i j := by
      simpa only [matrixEntryCLM_apply] using hentry.symm
    rw [hentry']
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      rw [divDiff1_regularize hf hε (hA.eigenvalues_pos i) ht₀]
      simpa [D] using (Complex.ofRealCLM.integral_comp_comm
        (integrable_divDiff1_regularize hf hε (hA.eigenvalues_pos i) ht₀)).symm
    · have hzero : (fun y => D y i j) = fun _ => 0 := by
        funext y
        simp [D, hij]
      rw [hzero]
      simp [hij]
  calc
    hA.isHermitian.cfc (fun t => divDiff1 (regularize f ε) t t₀) =
        E (Matrix.diagonal fun i =>
          (divDiff1 (regularize f ε) (hA.isHermitian.eigenvalues i) t₀ : ℂ)) := by
            rfl
    _ = E (∫ y, D y) := congrArg E hDiag
    _ = ∫ y, E (D y) := (E.integral_comp_comm hDint).symm
    _ = ∫ y, M y := integral_congr_ae (Eventually.of_forall fun y => (hM y).symm)

/-- Mollification preserves operator monotonicity of every fixed-anchor secant. The proof
integrates matrix monotonicity of the shifted original secants, including their genuine diagonal. -/
theorem operatorMonotone_regularize_divDiff {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f PH)
    (hsec : ∀ t₀ > 0, OperatorMonotone (fun t => divDiff1 f t t₀))
    {ε t₀ : ℝ} (hε : 0 < ε) (ht₀ : 0 < t₀) :
    OperatorMonotone (fun t => divDiff1 (regularize f ε) t t₀) := by
  intro n A B hA hB hAB
  rw [(cfc_regularize_divDiff hf hε ht₀ hA).1, (cfc_regularize_divDiff hf hε ht₀ hB).1]
  apply integral_mono (cfc_regularize_divDiff hf hε ht₀ hA).2
    (cfc_regularize_divDiff hf hε ht₀ hB).2
  intro y
  by_cases hy : (regularizeBump ε).normed volume y = 0
  · simp [hy]
  have hysupp : y ∈ Function.support ((regularizeBump ε).normed volume) := hy
  have hyBall : y ∈ Metric.ball (0 : ℝ) ε := by
    rwa [(regularizeBump ε).support_normed_eq, regularizeBump_rOut hε] at hysupp
  have hy' : y < ε := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hyBall
    exact hyBall.2
  have hcy : 0 < 2 * ε - y := by linarith
  have ha : 0 < t₀ + 2 * ε - y := by linarith
  have hcont := (operatorMonotone_contDiffOn_one (hsec _ ha)).continuousOn
  have hshift := matrixMonotone_comp_add hcont hcy (hsec _ ha n)
  have hmono : hA.isHermitian.cfc (fun t => divDiff1 f (t + 2 * ε - y) (t₀ + 2 * ε - y)) ≤
      hB.isHermitian.cfc (fun t => divDiff1 f (t + 2 * ε - y) (t₀ + 2 * ε - y)) := by
    simpa only [sub_eq_add_neg, add_assoc] using hshift A B hA hB hAB
  exact matrix_smul_le_smul_of_nonneg_left hmono
    ((regularizeBump ε).nonneg_normed (μ := volume) y)

/-- Nonsmooth Bendat–Sherman, reverse direction. Secant monotonicity supplies the required `C¹`
regularity; the smooth criterion applies to every mollification and passes to the pointwise limit. -/
theorem operatorConvex_of_operatorMonotone_secants {f : ℝ → ℝ}
    (hsec : ∀ t₀ > 0, OperatorMonotone (fun t => divDiff1 f t t₀)) :
    OperatorConvex f := by
  have hdiff := differentiableOn_of_operatorMonotone_secants hsec
  have hconv := convexOn_of_operatorMonotone_secants hsec
  have hf : ContDiffOn ℝ 1 f PH := by
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
    refine ⟨hdiff, ?_⟩
    exact (convexOn_continuousOn_deriv isOpen_Ioi hconv fun x hx =>
      (hdiff x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)).congr fun _ hx =>
        derivWithin_of_isOpen isOpen_Ioi hx
  intro n
  apply matrixConvex_of_tendsto_on (l := 𝓝[>] 0) (F := fun ε => regularize f ε)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    apply bendatSherman_convex
      ((contDiff_regularize hf.continuousOn ε).of_le (by norm_num)).contDiffOn
    intro t₀ ht₀
    exact operatorMonotone_regularize_divDiff hf hsec hε ht₀ n
  · intro x hx
    exact tendsto_regularize_of_continuousOn hf.continuousOn hx

/-- Operator-concave functions have operator-antitone fixed-anchor secants, by negation. -/
theorem operatorAntitone_secants_of_operatorConcave {f : ℝ → ℝ} (hf : OperatorConcave f)
    (t₀ : ℝ) (ht₀ : 0 < t₀) : OperatorAntitone (fun t => divDiff1 f t t₀) := by
  have h := operatorMonotone_secants_of_operatorConvex
    ((operatorConvex_neg_iff f).mpr hf) t₀ ht₀
  intro n
  rw [matrixAntitone_iff_matrixMonotone_neg]
  simpa only [divDiff1_neg] using h n

/-- Operator-monotone functions have operator-antitone fixed-anchor secants. -/
theorem operatorAntitone_secants_of_operatorMonotone {f : ℝ → ℝ} (hf : OperatorMonotone f)
    (t₀ : ℝ) (ht₀ : 0 < t₀) : OperatorAntitone (fun t => divDiff1 f t t₀) :=
  operatorAntitone_secants_of_operatorConcave (fun n => operatorMonotone_concave hf n) t₀ ht₀

/-- Reverse Bendat–Sherman in the concave/antitone form, by negation. -/
theorem operatorConcave_of_operatorAntitone_secants {f : ℝ → ℝ}
    (hsec : ∀ t₀ > 0, OperatorAntitone (fun t => divDiff1 f t t₀)) :
    OperatorConcave f := by
  rw [← operatorConvex_neg_iff]
  apply operatorConvex_of_operatorMonotone_secants
  intro t₀ ht₀ n
  simp only [divDiff1_neg]
  exact (matrixAntitone_iff_matrixMonotone_neg (n := n)
    (fun t => divDiff1 f t t₀)).mp (hsec t₀ ht₀ n)

/-- The translated zero-anchor secant used in Hansen Lemma 4.1 is matrix antitone. It is
obtained by taking positive anchors to zero; no value or derivative at zero is assumed. -/
theorem matrixAntitone_translated_secant {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f PH)
    (hconc : MatrixConcave (n + 1) f) {ε : ℝ} (hε : 0 < ε) :
    MatrixAntitone n (fun t => (f (t + ε) - f ε) / t) := by
  let delta : ℕ → ℝ := fun k => 1 / (k + 1 : ℝ)
  let F : ℕ → ℝ → ℝ := fun k t => divDiff1 f (t + ε) (delta k + ε)
  have hdelta : Tendsto delta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdelta_pos (k : ℕ) : 0 < delta k := by dsimp [delta]; positivity
  have hF (k : ℕ) : MatrixAntitone n (F k) := by
    apply matrixAntitone_comp_add
      (contDiffOn_divDiff1_right hf (add_pos (hdelta_pos k) hε)).continuousOn hε
    exact bendatSherman_antitone hf hconc (delta k + ε) (add_pos (hdelta_pos k) hε)
  refine matrixAntitone_of_tendsto_on (l := atTop) (F := F) (fun k => hF k) ?_
  intro t ht
  have hcont : ContinuousOn f PH := hf.continuousOn
  have hcont0 : ContinuousAt f ε :=
    (hcont ε hε).continuousAt (isOpen_Ioi.mem_nhds hε)
  have hmap : Tendsto (fun k => delta k + ε) atTop (𝓝 ε) := by
    simpa using hdelta.add_const ε
  have hlim0 : Tendsto (fun k => f (delta k + ε)) atTop (𝓝 (f ε)) :=
    hcont0.tendsto.comp hmap
  have hden : Tendsto (fun k => t - delta k) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.sub hdelta
  have hc : Tendsto (fun _ : ℕ => f (t + ε)) atTop (𝓝 (f (t + ε))) := tendsto_const_nhds
  have hl := (hc.sub hlim0).div hden ht.ne'
  apply hl.congr'
  filter_upwards [hdelta.eventually (Iio_mem_nhds ht)] with k hk
  have hta : t ≠ delta k := ne_of_gt hk
  change (f (t + ε) - f (delta k + ε)) / (t - delta k) =
    divDiff1 f (t + ε) (delta k + ε)
  rw [divDiff1_of_ne _ (fun h => hta (add_right_cancel h))]
  congr 1
  ring

end Tensorization
