module

public import Tensorization.Analysis.Loewner.BendatSherman
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section

namespace Tensorization

open scoped ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator Topology ContDiff
open Filter Set Function

/-- The point `1` in the positive half-line. -/
def onePH : PH := ⟨1, zero_lt_one⟩

/-- `extendPH` is the bridge from functions on `PH` to the total real functions expected by
`OperatorMonotone` and matrix CFC. All transform statements below use this bridge explicitly. -/
def fSharp (f : PH → ℝ) : PH → ℝ := fun t => (t : ℝ) / f t

/-- The scalar reciprocal on `PH`, with positivity of the reciprocal built into its argument. -/
def fInv (f : PH → ℝ) : PH → ℝ := fun t => f ⟨(t : ℝ)⁻¹, inv_pos.mpr t.property⟩

/-- Hansen's star involution `f*(t) = t f(t⁻¹)` on `PH`. -/
def fStar (f : PH → ℝ) : PH → ℝ := fun t => (t : ℝ) * fInv f t

@[simp] theorem extendPH_add (f g : PH → ℝ) :
    extendPH (f + g) = extendPH f + extendPH g := by
  funext x
  by_cases hx : 0 < x <;> simp [extendPH, hx]

@[simp] theorem extendPH_smul (a : ℝ) (f : PH → ℝ) :
    extendPH (a • f) = a • extendPH f := by
  funext x
  by_cases hx : 0 < x <;> simp [extendPH, hx]

@[simp] theorem extendPH_div (f g : PH → ℝ) :
    extendPH (fun t => f t / g t) = fun x => extendPH f x / extendPH g x := by
  funext x
  by_cases hx : 0 < x <;> simp [extendPH, hx]

@[simp] theorem extendPH_inv (f : PH → ℝ) :
    extendPH (fun t => (f t)⁻¹) = fun x => (extendPH f x)⁻¹ := by
  funext x
  by_cases hx : 0 < x <;> simp [extendPH, hx]

@[simp] theorem extendPH_fSharp (f : PH → ℝ) :
    extendPH (fSharp f) = fun x => x / extendPH f x := by
  funext x
  by_cases hx : 0 < x <;> simp [fSharp, extendPH, hx]

theorem extendPH_fStar_apply (f : PH → ℝ) {x : ℝ} (hx : 0 < x) :
    extendPH (fStar f) x = x * extendPH f x⁻¹ := by
  rw [extendPH_of_pos _ ⟨x, hx⟩]
  change x * fInv f ⟨x, hx⟩ = x * extendPH f x⁻¹
  rw [show fInv f ⟨x, hx⟩ = f ⟨x⁻¹, inv_pos.mpr hx⟩ from rfl,
    ← extendPH_of_pos f ⟨x⁻¹, inv_pos.mpr hx⟩]

/-- Positive values on the spectrum give a positive-definite CFC matrix. -/
theorem posDef_cfc_of_pos {n : ℕ} {A : CMatrix n} (hA : A.PosDef) (f : ℝ → ℝ)
    (hf : ∀ i, 0 < f (hA.isHermitian.eigenvalues i)) : (hA.isHermitian.cfc f).PosDef := by
  apply Matrix.isStrictlyPositive_iff_posDef.mp
  rw [← hA.isHermitian.cfc_eq]
  apply (cfc_isStrictlyPositive_iff f A (continuousOn_matrix_spectrum A f)
    hA.isHermitian.isSelfAdjoint).mpr
  intro x hx
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hf i

theorem cfc_add_hermitian {n : ℕ} {A : CMatrix n} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc (fun x => f x + g x) = hA.cfc f + hA.cfc g := by
  simpa only [← hA.cfc_eq] using
    (cfc_add (a := A) f g (continuousOn_matrix_spectrum A f) (continuousOn_matrix_spectrum A g))

theorem cfc_mul_hermitian {n : ℕ} {A : CMatrix n} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc (fun x => f x * g x) = hA.cfc f * hA.cfc g := by
  simpa only [← hA.cfc_eq] using
    (cfc_mul f g A (continuousOn_matrix_spectrum A f) (continuousOn_matrix_spectrum A g))

theorem cfc_const_mul_hermitian {n : ℕ} {A : CMatrix n} (hA : A.IsHermitian) (a : ℝ)
    (f : ℝ → ℝ) : hA.cfc (fun x => a * f x) = a • hA.cfc f := by
  simpa only [← hA.cfc_eq] using cfc_const_mul a f A (continuousOn_matrix_spectrum A f)

theorem cfc_inv_hermitian {n : ℕ} {A : CMatrix n} (hA : A.PosDef) (f : ℝ → ℝ)
    (hf : ∀ i, f (hA.isHermitian.eigenvalues i) ≠ 0) :
    hA.isHermitian.cfc (fun x => (f x)⁻¹) = Ring.inverse (hA.isHermitian.cfc f) := by
  simpa only [← hA.isHermitian.cfc_eq] using cfc_inv (a := A) f (by
    intro x hx
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hf i) (continuousOn_matrix_spectrum A f) hA.isHermitian.isSelfAdjoint

theorem matrixMonotone_add {n : ℕ} {f g : ℝ → ℝ} (hf : MatrixMonotone n f)
    (hg : MatrixMonotone n g) : MatrixMonotone n (fun x => f x + g x) := by
  intro A B hA hB hAB
  rw [cfc_add_hermitian hB.isHermitian, cfc_add_hermitian hA.isHermitian]
  exact add_le_add (hf A B hA hB hAB) (hg A B hA hB hAB)

theorem matrixMonotone_const_mul {n : ℕ} {f : ℝ → ℝ} (hf : MatrixMonotone n f) {a : ℝ}
    (ha : 0 ≤ a) : MatrixMonotone n (fun x => a * f x) := by
  intro A B hA hB hAB
  rw [cfc_const_mul_hermitian hA.isHermitian, cfc_const_mul_hermitian hB.isHermitian]
  exact matrix_smul_le_smul_of_nonneg_left (hf A B hA hB hAB) ha

theorem matrixAntitone_add {n : ℕ} {f g : ℝ → ℝ} (hf : MatrixAntitone n f)
    (hg : MatrixAntitone n g) : MatrixAntitone n (fun x => f x + g x) := by
  intro A B hA hB hAB
  rw [cfc_add_hermitian hB.isHermitian, cfc_add_hermitian hA.isHermitian]
  exact add_le_add (hf A B hA hB hAB) (hg A B hA hB hAB)

theorem matrixAntitone_const_mul {n : ℕ} {f : ℝ → ℝ} (hf : MatrixAntitone n f) {a : ℝ}
    (ha : 0 ≤ a) : MatrixAntitone n (fun x => a * f x) := by
  intro A B hA hB hAB
  rw [cfc_const_mul_hermitian hB.isHermitian, cfc_const_mul_hermitian hA.isHermitian]
  exact matrix_smul_le_smul_of_nonneg_left (hf A B hA hB hAB) ha

/-- Scalar inversion reverses the Löwner order on positive-definite matrices. -/
theorem matrixAntitone_inv_id (n : ℕ) : MatrixAntitone n (fun x : ℝ => x⁻¹) := by
  intro A B hA hB hAB
  rw [cfc_inv_hermitian hB (fun x => x) (fun i => (hB.eigenvalues_pos i).ne'),
    cfc_inv_hermitian hA (fun x => x) (fun i => (hA.eigenvalues_pos i).ne')]
  have hidA : hA.isHermitian.cfc (fun x => x) = A := by
    rw [← hA.isHermitian.cfc_eq, cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]
  have hidB : hB.isHermitian.cfc (fun x => x) = B := by
    rw [← hB.isHermitian.cfc_eq, cfc_id' ℝ B hB.isHermitian.isSelfAdjoint]
  rw [hidA, hidB]
  exact CStarAlgebra.antitoneOn_ringInverse
    (Matrix.isStrictlyPositive_iff_posDef.mpr hA) (Matrix.isStrictlyPositive_iff_posDef.mpr hB) hAB

theorem operatorAntitone_continuousOn {f : ℝ → ℝ} (hf : OperatorAntitone f) :
    ContinuousOn f PH := by
  have hneg : OperatorMonotone (fun x => -f x) := fun n =>
    (matrixAntitone_iff_matrixMonotone_neg f).mp (hf n)
  simpa using (operatorMonotone_contDiffOn_one hneg).continuousOn.neg

/-- Nonsmooth form of the translated zero-anchor secant in Hansen Lemma 4.1. The positive
translation is separate from mollification; positive anchors approach the translated origin. -/
theorem matrixAntitone_translated_secant_of_operatorMonotone {n : ℕ} {f : ℝ → ℝ}
    (hf : OperatorMonotone f) {ε : ℝ} (hε : 0 < ε) :
    MatrixAntitone n (fun t => (f (t + ε) - f ε) / t) := by
  let delta : ℕ → ℝ := fun k => 1 / (k + 1 : ℝ)
  let F : ℕ → ℝ → ℝ := fun k t => divDiff1 f (t + ε) (delta k + ε)
  have hdelta : Tendsto delta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdelta_pos (k : ℕ) : 0 < delta k := by dsimp [delta]; positivity
  have hF (k : ℕ) : MatrixAntitone n (F k) := by
    dsimp only [F]
    have hg := operatorAntitone_secants_of_operatorMonotone hf (delta k + ε)
      (add_pos (hdelta_pos k) hε)
    exact matrixAntitone_comp_add (operatorAntitone_continuousOn hg) hε (hg n)
  refine matrixAntitone_of_tendsto_on (l := atTop) (F := F) (fun k => hF k) ?_
  intro t ht
  have hcont : ContinuousOn f PH := (operatorMonotone_contDiffOn_one hf).continuousOn
  have hcont0 : ContinuousAt f ε := (hcont ε hε).continuousAt (isOpen_Ioi.mem_nhds hε)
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

/-- Every positive translation of `f(t) / t` is matrix antitone. -/
theorem matrixAntitone_div_self_comp_add {n : ℕ} {f : ℝ → ℝ} (hf : OperatorMonotone f)
    (hpos : ∀ x, 0 < x → 0 < f x) {ε : ℝ} (hε : 0 < ε) :
    MatrixAntitone n (fun t => f (t + ε) / t) := by
  have hdecomp : (fun t => f (t + ε) / t) = fun t =>
      (f (t + ε) - f ε) / t + f ε * t⁻¹ := by
    funext t
    by_cases ht : t = 0
    · subst t
      simp
    · field_simp
      ring
  rw [hdecomp]
  exact matrixAntitone_add (matrixAntitone_translated_secant_of_operatorMonotone hf hε)
    (matrixAntitone_const_mul (matrixAntitone_inv_id n) (hpos ε hε).le)

/-- Hansen Lemma 4.1: for positive operator-monotone `f`, `f(t) / t` is operator antitone. -/
theorem operatorAntitone_div_self {f : PH → ℝ} (hf : OperatorMonotone (extendPH f))
    (hpos : ∀ t, 0 < f t) : OperatorAntitone (extendPH (fun t => f t / (t : ℝ))) := by
  have hext : extendPH (fun t => f t / (t : ℝ)) = fun x => extendPH f x / x := by
    funext x
    by_cases hx : 0 < x <;> simp [extendPH, hx]
  rw [hext]
  let delta : ℕ → ℝ := fun k => 1 / (k + 1 : ℝ)
  have hdelta : Tendsto delta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdelta_pos (k : ℕ) : 0 < delta k := by dsimp [delta]; positivity
  intro n
  apply matrixAntitone_of_tendsto_on (l := atTop)
    (F := fun k t => extendPH f (t + delta k) / t)
  · intro k
    apply matrixAntitone_div_self_comp_add hf _ (hdelta_pos k)
    intro x hx
    rw [extendPH_of_pos f ⟨x, hx⟩]
    exact hpos ⟨x, hx⟩
  · intro t ht
    have hcont : ContinuousAt (extendPH f) t :=
      ((operatorMonotone_contDiffOn_one hf).continuousOn t ht).continuousAt
        (isOpen_Ioi.mem_nhds ht)
    have hmap : Tendsto (fun k => t + delta k) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.add hdelta
    exact (hcont.tendsto.comp hmap).div_const t

/-- Pointwise inversion turns a positive operator-antitone function into an operator-monotone one. -/
theorem operatorMonotone_inv_of_antitone {f : PH → ℝ} (hf : OperatorAntitone (extendPH f))
    (hpos : ∀ t, 0 < f t) : OperatorMonotone (extendPH (fun t => (f t)⁻¹)) := by
  rw [extendPH_inv]
  intro n A B hA hB hAB
  have hposA : (hA.isHermitian.cfc (extendPH f)).PosDef := posDef_cfc_of_pos hA _ (fun i => by
    rw [extendPH_of_pos f ⟨_, hA.eigenvalues_pos i⟩]
    exact hpos _)
  have hposB : (hB.isHermitian.cfc (extendPH f)).PosDef := posDef_cfc_of_pos hB _ (fun i => by
    rw [extendPH_of_pos f ⟨_, hB.eigenvalues_pos i⟩]
    exact hpos _)
  rw [cfc_inv_hermitian hA (extendPH f) (fun i => by
      rw [extendPH_of_pos f ⟨_, hA.eigenvalues_pos i⟩]
      exact (hpos _).ne'),
    cfc_inv_hermitian hB (extendPH f) (fun i => by
      rw [extendPH_of_pos f ⟨_, hB.eigenvalues_pos i⟩]
      exact (hpos _).ne')]
  exact CStarAlgebra.antitoneOn_ringInverse
    (Matrix.isStrictlyPositive_iff_posDef.mpr hposB)
    (Matrix.isStrictlyPositive_iff_posDef.mpr hposA) (hf n A B hA hB hAB)

/-- Pointwise inversion turns a positive operator-monotone function into an operator-antitone one. -/
theorem operatorAntitone_inv_of_monotone {f : PH → ℝ} (hf : OperatorMonotone (extendPH f))
    (hpos : ∀ t, 0 < f t) : OperatorAntitone (extendPH (fun t => (f t)⁻¹)) := by
  rw [extendPH_inv]
  intro n A B hA hB hAB
  have hposA : (hA.isHermitian.cfc (extendPH f)).PosDef := posDef_cfc_of_pos hA _ (fun i => by
    rw [extendPH_of_pos f ⟨_, hA.eigenvalues_pos i⟩]
    exact hpos _)
  have hposB : (hB.isHermitian.cfc (extendPH f)).PosDef := posDef_cfc_of_pos hB _ (fun i => by
    rw [extendPH_of_pos f ⟨_, hB.eigenvalues_pos i⟩]
    exact hpos _)
  rw [cfc_inv_hermitian hA (extendPH f) (fun i => by
      rw [extendPH_of_pos f ⟨_, hA.eigenvalues_pos i⟩]
      exact (hpos _).ne'),
    cfc_inv_hermitian hB (extendPH f) (fun i => by
      rw [extendPH_of_pos f ⟨_, hB.eigenvalues_pos i⟩]
      exact (hpos _).ne')]
  exact CStarAlgebra.antitoneOn_ringInverse
    (Matrix.isStrictlyPositive_iff_posDef.mpr hposA)
    (Matrix.isStrictlyPositive_iff_posDef.mpr hposB) (hf n A B hA hB hAB)

/-- Hansen Corollary 4.2, sharp involution: `f♯(t) = t / f(t)` is positive operator monotone. -/
theorem operatorMonotone_fSharp {f : PH → ℝ} (hf : OperatorMonotone (extendPH f))
    (hpos : ∀ t, 0 < f t) : OperatorMonotone (extendPH (fSharp f)) := by
  let g : PH → ℝ := fun t => f t / (t : ℝ)
  have hgpos : ∀ t, 0 < g t := fun t => div_pos (hpos t) t.property
  have hg : OperatorAntitone (extendPH g) := operatorAntitone_div_self hf hpos
  have hinv := operatorMonotone_inv_of_antitone hg hgpos
  have heq : extendPH (fSharp f) = extendPH (fun t => (g t)⁻¹) := by
    funext x
    by_cases hx : 0 < x
    · rw [extendPH_of_pos _ ⟨x, hx⟩, extendPH_of_pos _ ⟨x, hx⟩]
      change (x / f ⟨x, hx⟩) = (f ⟨x, hx⟩ / x)⁻¹
      field_simp [hx.ne', (hpos ⟨x, hx⟩).ne']
    · simp [extendPH, hx]
  rw [heq]
  exact hinv

/-- `fInv` is operator antitone, by applying `f` to the reversed positive matrices. -/
theorem operatorAntitone_fInv {f : PH → ℝ} (hf : OperatorMonotone (extendPH f)) :
    OperatorAntitone (extendPH (fInv f)) := by
  intro n A B hA hB hAB
  let A' := hA.isHermitian.cfc (fun x : ℝ => x⁻¹)
  let B' := hB.isHermitian.cfc (fun x : ℝ => x⁻¹)
  have hA' : A'.PosDef := posDef_cfc_of_pos hA _ (fun i => inv_pos.mpr (hA.eigenvalues_pos i))
  have hB' : B'.PosDef := posDef_cfc_of_pos hB _ (fun i => inv_pos.mpr (hB.eigenvalues_pos i))
  have hBA : B' ≤ A' := matrixAntitone_inv_id n A B hA hB hAB
  have hmono := hf n B' A' hB' hA' hBA
  have hcomp (X : CMatrix n) (hX : X.PosDef) :
      hX.isHermitian.cfc (extendPH (fInv f)) =
        (posDef_cfc_of_pos hX (fun x : ℝ => x⁻¹)
          (fun i => inv_pos.mpr (hX.eigenvalues_pos i))).isHermitian.cfc (extendPH f) := by
    let X' := hX.isHermitian.cfc (fun x : ℝ => x⁻¹)
    have hX' : X'.PosDef := posDef_cfc_of_pos hX _ (fun i => inv_pos.mpr (hX.eigenvalues_pos i))
    rw [← hX.isHermitian.cfc_eq, ← hX'.isHermitian.cfc_eq]
    calc
      cfc (extendPH (fInv f)) X = cfc ((extendPH f) ∘ (fun x : ℝ => x⁻¹)) X := by
        apply cfc_congr
        intro x hx
        rw [hX.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
        obtain ⟨i, rfl⟩ := hx
        have hi := hX.eigenvalues_pos i
        rw [extendPH_of_pos _ ⟨_, hi⟩]
        change fInv f ⟨_, hi⟩ = extendPH f _
        rw [extendPH_of_pos f ⟨_, inv_pos.mpr hi⟩]
        rfl
      _ = cfc (extendPH f) (cfc (fun x : ℝ => x⁻¹) X) := cfc_comp (extendPH f)
        (fun x : ℝ => x⁻¹) X hX.isHermitian.isSelfAdjoint
        (by rw [continuousOn_iff_continuous_domRestrict]; fun_prop)
        (continuousOn_matrix_spectrum X _)
      _ = cfc (extendPH f) X' := by simp only [X', hX.isHermitian.cfc_eq]
  rw [hcomp B hB, hcomp A hA]
  exact hmono

/-- Hansen Corollary 4.2, star involution: `f*(t) = t f(t⁻¹)` is positive operator monotone. -/
theorem operatorMonotone_fStar {f : PH → ℝ} (hf : OperatorMonotone (extendPH f))
    (hpos : ∀ t, 0 < f t) : OperatorMonotone (extendPH (fStar f)) := by
  have hanti : OperatorAntitone (extendPH (fInv f)) := operatorAntitone_fInv hf
  have hmono : OperatorMonotone (extendPH (fun t => (fInv f t)⁻¹)) :=
    operatorMonotone_inv_of_antitone hanti (fun t => hpos _)
  have hsharp := operatorMonotone_fSharp hmono (fun t => inv_pos.mpr (hpos _))
  have heq : extendPH (fSharp (fun t => (fInv f t)⁻¹)) = extendPH (fStar f) := by
    funext x
    by_cases hx : 0 < x
    · rw [extendPH_of_pos _ ⟨x, hx⟩, extendPH_of_pos _ ⟨x, hx⟩]
      change x / (fInv f ⟨x, hx⟩)⁻¹ = x * fInv f ⟨x, hx⟩
      rw [div_inv_eq_mul]
    · simp [extendPH, hx]
  rw [← heq]
  exact hsharp

@[simp] theorem fSharp_pos {f : PH → ℝ} (hpos : ∀ t, 0 < f t) (t : PH) : 0 < fSharp f t :=
  div_pos t.property (hpos t)

@[simp] theorem fStar_pos {f : PH → ℝ} (hpos : ∀ t, 0 < f t) (t : PH) : 0 < fStar f t :=
  mul_pos t.property (hpos _)

/-- Positive normalized operator-monotone functions on `PH`. Matrix monotonicity is imposed on
`extendPH f`, whose zero extension off `PH` plays no role on positive-definite spectra. -/
def normalizedPositiveOM : Set (PH → ℝ) :=
  {f | (∀ t, 0 < f t) ∧ OperatorMonotone (extendPH f) ∧ f onePH = 1}

theorem normalizedPositiveOM_pos {f : PH → ℝ} (hf : f ∈ normalizedPositiveOM) :
    ∀ t, 0 < f t := hf.1

@[simp] theorem fSharp_one {f : PH → ℝ} (hf : f onePH = 1) : fSharp f onePH = 1 := by
  change (onePH : ℝ) / f onePH = 1
  rw [hf]
  change (1 : ℝ) / 1 = 1
  norm_num

@[simp] theorem fInv_one (f : PH → ℝ) : fInv f onePH = f onePH := by
  apply congrArg f
  apply Subtype.ext
  change (1 : ℝ)⁻¹ = 1
  exact inv_one

@[simp] theorem fStar_one {f : PH → ℝ} (hf : f onePH = 1) : fStar f onePH = 1 := by
  change (onePH : ℝ) * fInv f onePH = 1
  rw [fInv_one, hf]
  change (1 : ℝ) * 1 = 1
  norm_num

/-- Sharp preserves the normalized positive class (Hansen Corollary 4.2). -/
theorem fSharp_mem_normalizedPositiveOM {f : PH → ℝ} (hf : f ∈ normalizedPositiveOM) :
    fSharp f ∈ normalizedPositiveOM :=
  ⟨fSharp_pos hf.1, operatorMonotone_fSharp hf.2.1 hf.1, fSharp_one hf.2.2⟩

/-- Star preserves the normalized positive class (Hansen Lemma 4.5). -/
theorem fStar_mem_normalizedPositiveOM {f : PH → ℝ} (hf : f ∈ normalizedPositiveOM) :
    fStar f ∈ normalizedPositiveOM :=
  ⟨fStar_pos hf.1, operatorMonotone_fStar hf.2.1 hf.1, fStar_one hf.2.2⟩

theorem matrixAntitone_two_antitoneOn {f : ℝ → ℝ} (hf : MatrixAntitone 2 f) :
    AntitoneOn f PH := by
  have hneg : MatrixMonotone 2 (fun x => -f x) :=
    (matrixAntitone_iff_matrixMonotone_neg f).mp hf
  intro x hx y hy hxy
  have h := matrixMonotone_two_monotoneOn hneg hx hy hxy
  linarith

/-- The normalized secant lower bound. For `t ≤ 1` it comes from antitonicity of `f(t)/t`;
for `t ≥ 1` it comes from scalar monotonicity. -/
theorem normalizedPositiveOM_lower {f : PH → ℝ} (hf : f ∈ normalizedPositiveOM) (t : PH) :
    min (t : ℝ) 1 ≤ f t := by
  rcases le_total (t : ℝ) 1 with ht | ht
  · rw [min_eq_left ht]
    have hanti := matrixAntitone_two_antitoneOn (operatorAntitone_div_self hf.2.1 hf.1 2)
    have h := hanti t.property onePH.property ht
    simp only [extendPH_of_pos] at h
    have honeval : (onePH : ℝ) = 1 := rfl
    rw [honeval, hf.2.2] at h
    norm_num at h
    have h' : 1 * (t : ℝ) ≤ f t := (le_div_iff₀ t.property).mp h
    simpa using h'
  · rw [min_eq_right ht]
    have h := matrixMonotone_two_monotoneOn (hf.2.1 2) onePH.property t.property ht
    simp only [extendPH_of_pos] at h
    change f onePH ≤ f t at h
    simpa [hf.2.2] using h

/-- Hansen Lemma 4.3, with the sharp transform supplying the stronger `max 1 t` bound. -/
theorem normalizedPositiveOM_le_add_one {f : PH → ℝ} (hf : f ∈ normalizedPositiveOM)
    (t : PH) : f t ≤ (t : ℝ) + 1 := by
  rcases le_total (t : ℝ) 1 with ht | ht
  · have h := matrixMonotone_two_monotoneOn (hf.2.1 2) t.property onePH.property ht
    simp only [extendPH_of_pos] at h
    change f t ≤ f onePH at h
    rw [hf.2.2] at h
    have htpos : 0 < (t : ℝ) := t.property
    linarith
  · have h := matrixMonotone_two_monotoneOn
      (operatorMonotone_fSharp hf.2.1 hf.1 2) onePH.property t.property ht
    simp only [extendPH_of_pos] at h
    change fSharp f onePH ≤ fSharp f t at h
    rw [fSharp_one hf.2.2] at h
    change 1 ≤ (t : ℝ) / f t at h
    have h' : 1 * f t ≤ (t : ℝ) := (le_div_iff₀ (hf.1 t)).mp h
    linarith

theorem normalizedPositiveOM_bounds {f : PH → ℝ} (hf : f ∈ normalizedPositiveOM) (t : PH) :
    0 < f t ∧ f t ≤ (t : ℝ) + 1 := ⟨hf.1 t, normalizedPositiveOM_le_add_one hf t⟩

/-- The coordinate box used for Tychonoff compactness in the pointwise topology. -/
def normalizedPositiveOMBox : Set (PH → ℝ) :=
  Set.univ.pi fun t => Set.Icc 0 ((t : ℝ) + 1)

theorem normalizedPositiveOM_subset_box : normalizedPositiveOM ⊆ normalizedPositiveOMBox := by
  intro f hf t _
  exact ⟨(hf.1 t).le, normalizedPositiveOM_le_add_one hf t⟩

theorem isCompact_normalizedPositiveOMBox : IsCompact normalizedPositiveOMBox := by
  apply isCompact_univ_pi
  intro t
  exact isCompact_Icc

/-- Nonconstant operator-monotone functions have strictly positive derivative at every point where
some other positive value differs. The two-by-two Löwner determinant gives the secant obstruction
when the derivative is zero; no division by the derivative is used. -/
theorem deriv_pos_of_operatorMonotone {f : ℝ → ℝ} (hf : OperatorMonotone f) {t : ℝ}
    (ht : 0 < t) (hne : ∃ s > 0, f s ≠ f t) : 0 < deriv f t := by
  obtain ⟨s, hs, hst⟩ := hne
  let d : Fin 2 → ℝ := ![t, s]
  have hd : ∀ i, 0 < d i := by
    intro i
    fin_cases i
    · exact ht
    · exact hs
  have hLC := loewnerMatrixC_posSemidef_of_matrixMonotone
    (operatorMonotone_contDiffOn_one hf) (hf 2) hd
  have hL : (loewnerMatrix f d).PosSemidef := loewnerMatrixC_posSemidef_iff.mp hLC
  have hdiag : 0 ≤ deriv f t := by
    have h := hL.diag_nonneg (i := 0)
    simpa [loewnerMatrix, d] using h
  by_contra hnot
  have hzero : deriv f t = 0 := le_antisymm (le_of_not_gt hnot) hdiag
  have hdet : 0 ≤ deriv f t * deriv f s - divDiff1 f t s * divDiff1 f s t := by
    have h := hL.det_nonneg
    simpa [Matrix.det_fin_two, loewnerMatrix, d] using h
  rw [divDiff1_comm f s t, hzero] at hdet
  have hsec : divDiff1 f t s = 0 := by
    nlinarith [sq_nonneg (divDiff1 f t s)]
  by_cases hts : t = s
  · exact hst (by rw [← hts])
  · rw [divDiff1_of_ne _ hts] at hsec
    have hnum : f t - f s = 0 := by
      exact (div_eq_zero_iff).mp hsec |>.resolve_right (sub_ne_zero.mpr hts)
    exact hst (sub_eq_zero.mp hnum).symm

/-- Hansen Corollary 3.10 at the normalization point. -/
theorem deriv_ne_zero_of_operatorMonotone {f : ℝ → ℝ} (hf : OperatorMonotone f)
    (hnonconst : ∃ s > 0, f s ≠ f 1) : deriv f 1 ≠ 0 :=
  (deriv_pos_of_operatorMonotone hf zero_lt_one hnonconst).ne'

/-- Positive nonconstant operator-monotone functions are strictly increasing on `PH`. -/
theorem strictMonoOn_of_operatorMonotone {f : ℝ → ℝ} (hf : OperatorMonotone f)
    (hne : ∀ t > 0, ∃ s > 0, f s ≠ f t) : StrictMonoOn f PH := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0) (operatorMonotone_contDiffOn_one hf).continuousOn
  intro x hx
  rw [interior_Ioi] at hx
  exact deriv_pos_of_operatorMonotone hf hx (hne x hx)

theorem strictMonoOn_extendPH_of_nonconstant {f : PH → ℝ}
    (hf : OperatorMonotone (extendPH f)) (hnonconst : ∃ s, f s ≠ f onePH) :
    StrictMonoOn (extendPH f) PH := by
  apply strictMonoOn_of_operatorMonotone hf
  intro t ht
  by_cases hft : f ⟨t, ht⟩ = f onePH
  · obtain ⟨s, hs⟩ := hnonconst
    refine ⟨s, s.property, ?_⟩
    rw [extendPH_of_pos f s, extendPH_of_pos f ⟨t, ht⟩]
    simpa only [hft] using hs
  · refine ⟨onePH, onePH.property, ?_⟩
    rw [extendPH_of_pos f onePH, extendPH_of_pos f ⟨t, ht⟩]
    exact Ne.symm hft

/-- Closedness in the product topology: positivity comes from the normalized lower coordinate
bound, normalization from coordinate evaluation, and CFC monotonicity from finite-spectrum limits. -/
theorem isClosed_normalizedPositiveOM : IsClosed normalizedPositiveOM := by
  rw [isClosed_iff_forall_filter]
  intro f l hl hlf hfl
  have hlmem : normalizedPositiveOM ∈ l := le_principal_iff.mp hlf
  have hval (t : PH) : Tendsto (fun g : PH → ℝ => g t) l (𝓝 (f t)) :=
    (continuousAt_apply t f).tendsto.mono_left hfl
  have hone : f onePH = 1 := by
    apply tendsto_nhds_unique (hval onePH)
    apply tendsto_const_nhds.congr'
    filter_upwards [hlmem] with g hg
    exact hg.2.2.symm
  have hpos : ∀ t, 0 < f t := by
    intro t
    have hlower : min (t : ℝ) 1 ≤ f t := by
      apply ge_of_tendsto (hval t)
      filter_upwards [hlmem] with g hg
      exact normalizedPositiveOM_lower hg t
    exact (lt_min t.property zero_lt_one).trans_le hlower
  have hmono : OperatorMonotone (extendPH f) := by
    intro n
    apply matrixMonotone_of_tendsto_on (l := l) (F := fun g : PH → ℝ => extendPH g)
    · filter_upwards [hlmem] with g hg
      exact hg.2.1 n
    · intro x hx
      rw [extendPH_of_pos f ⟨x, hx⟩]
      apply (hval ⟨x, hx⟩).congr'
      exact Eventually.of_forall fun g => (extendPH_of_pos g ⟨x, hx⟩).symm
  exact ⟨hpos, hmono, hone⟩

/-- Tychonoff compactness in the pointwise topology, with no sequential-compactness assumption. -/
theorem isCompact_normalizedPositiveOM : IsCompact normalizedPositiveOM :=
  isCompact_normalizedPositiveOMBox.of_isClosed_subset isClosed_normalizedPositiveOM
    normalizedPositiveOM_subset_box

/-- The normalized positive class is convex in the vector space of real functions on `PH`. -/
theorem convex_normalizedPositiveOM : Convex ℝ normalizedPositiveOM := by
  intro f hf g hg a b ha hb hab
  have hpos : ∀ t, 0 < (a • f + b • g) t := by
    intro t
    have hab' : 0 < a ∨ 0 < b := by
      by_cases ha0 : a = 0
      · right
        have hb1 : b = 1 := by linarith
        rw [hb1]
        exact zero_lt_one
      · exact Or.inl (lt_of_le_of_ne ha (Ne.symm ha0))
    rcases hab' with ha' | hb'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hf.1 t)) (mul_nonneg hb (hg.1 t).le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hf.1 t).le) (mul_pos hb' (hg.1 t))
  refine ⟨hpos, ?_, ?_⟩
  · rw [extendPH_add, extendPH_smul, extendPH_smul]
    intro n
    exact matrixMonotone_add
      (matrixMonotone_const_mul (hf.2.1 n) ha) (matrixMonotone_const_mul (hg.2.1 n) hb)
  · change a * f onePH + b * g onePH = 1
    rw [hf.2.2, hg.2.2]
    linarith

@[simp] theorem extendPH_neg (f : PH → ℝ) :
    extendPH (-f) = -extendPH f := by
  funext x
  by_cases hx : 0 < x <;> simp [extendPH, hx]

@[simp] theorem extendPH_one (f : PH → ℝ) : extendPH f 1 = f onePH :=
  extendPH_of_pos f onePH

theorem matrixMonotone_congr_on {n : ℕ} {f g : ℝ → ℝ} (hf : MatrixMonotone n f)
    (h : ∀ x, 0 < x → f x = g x) : MatrixMonotone n g := by
  intro A B hA hB hAB
  have hAeq : hA.isHermitian.cfc g = hA.isHermitian.cfc f := by
    rw [← hA.isHermitian.cfc_eq, ← hA.isHermitian.cfc_eq]
    apply cfc_congr
    intro x hx
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (h _ (hA.eigenvalues_pos i)).symm
  have hBeq : hB.isHermitian.cfc g = hB.isHermitian.cfc f := by
    rw [← hB.isHermitian.cfc_eq, ← hB.isHermitian.cfc_eq]
    apply cfc_congr
    intro x hx
    rw [hB.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (h _ (hB.eigenvalues_pos i)).symm
  rw [hAeq, hBeq]
  exact hf A B hA hB hAB

theorem matrixAntitone_congr_on {n : ℕ} {f g : ℝ → ℝ} (hf : MatrixAntitone n f)
    (h : ∀ x, 0 < x → f x = g x) : MatrixAntitone n g := by
  intro A B hA hB hAB
  have hAeq : hA.isHermitian.cfc g = hA.isHermitian.cfc f := by
    rw [← hA.isHermitian.cfc_eq, ← hA.isHermitian.cfc_eq]
    apply cfc_congr
    intro x hx
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (h _ (hA.eigenvalues_pos i)).symm
  have hBeq : hB.isHermitian.cfc g = hB.isHermitian.cfc f := by
    rw [← hB.isHermitian.cfc_eq, ← hB.isHermitian.cfc_eq]
    apply cfc_congr
    intro x hx
    rw [hB.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (h _ (hB.eigenvalues_pos i)).symm
  rw [hBeq, hAeq]
  exact hf A B hA hB hAB

@[simp] theorem fInv_fInv (f : PH → ℝ) (t : PH) : fInv (fInv f) t = f t := by
  apply congrArg f
  apply Subtype.ext
  exact inv_inv _

@[simp] theorem fInv_apply_inv (f : PH → ℝ) (t : PH) :
    fInv f ⟨(t : ℝ)⁻¹, inv_pos.mpr t.property⟩ = f t := by
  apply congrArg f
  apply Subtype.ext
  exact inv_inv _

/-- Reciprocal composition turns operator antitonicity into operator monotonicity. -/
theorem operatorMonotone_fInv_of_antitone {f : PH → ℝ} (hf : OperatorAntitone (extendPH f)) :
    OperatorMonotone (extendPH (fInv f)) := by
  have hneg : OperatorMonotone (extendPH (-f)) := by
    rw [extendPH_neg]
    intro n
    exact (matrixAntitone_iff_matrixMonotone_neg (extendPH f)).mp (hf n)
  have hanti := operatorAntitone_fInv hneg
  have heq : fInv (-f) = -fInv f := rfl
  rw [heq, extendPH_neg] at hanti
  intro n
  have hm := (matrixAntitone_iff_matrixMonotone_neg (n := n)
    (fun x => -extendPH (fInv f) x)).mp (hanti n)
  simpa only [neg_neg] using hm

/-- Hansen's unstarred normalized secant. The reciprocal is evaluated only in proofs carrying the
explicit nonzero-derivative hypothesis `deriv (extendPH f) 1 ≠ 0`. -/
noncomputable def hansenAux (f : PH → ℝ) : PH → ℝ := fun t =>
  (deriv (extendPH f) 1)⁻¹ * divDiff1 (extendPH f) (t : ℝ) 1

/-- Hansen's normalized transform from Theorem 4.4. The zero-derivative branch is the identity,
so constants and endpoints are total without dividing by an unjustified nonzero quantity. -/
noncomputable def hansenTransform (f : PH → ℝ) : PH → ℝ :=
  if deriv (extendPH f) 1 = 0 then f else fun t =>
    (t : ℝ) / deriv (extendPH f) 1 * divDiff1 (extendPH f) (t : ℝ) 1

theorem hansenTransform_of_deriv_eq_zero {f : PH → ℝ}
    (hf : deriv (extendPH f) 1 = 0) : hansenTransform f = f := by
  simp [hansenTransform, hf]

theorem hansenTransform_of_deriv_ne_zero {f : PH → ℝ}
    (hf : deriv (extendPH f) 1 ≠ 0) : hansenTransform f = fun (t : PH) =>
      (t : ℝ) / deriv (extendPH f) 1 * divDiff1 (extendPH f) (t : ℝ) 1 := by
  simp [hansenTransform, hf]

@[simp] theorem hansenAux_one {f : PH → ℝ} (hf : deriv (extendPH f) 1 ≠ 0) :
    hansenAux f onePH = 1 := by
  change (deriv (extendPH f) 1)⁻¹ * divDiff1 (extendPH f) (onePH : ℝ) 1 = 1
  have hone : (onePH : ℝ) = 1 := rfl
  rw [hone, divDiff1_same]
  exact inv_mul_cancel₀ hf

@[simp] theorem hansenTransform_one {f : PH → ℝ} (hf : deriv (extendPH f) 1 ≠ 0) :
    hansenTransform f onePH = 1 := by
  rw [hansenTransform_of_deriv_ne_zero hf]
  change (onePH : ℝ) / deriv (extendPH f) 1 * divDiff1 (extendPH f) (onePH : ℝ) 1 = 1
  have hone : (onePH : ℝ) = 1 := rfl
  rw [hone, divDiff1_same]
  field_simp

theorem hansenAux_pos_of_nonconstant {f : PH → ℝ} (hf : f ∈ normalizedPositiveOM)
    (hnonconst : ∃ s, f s ≠ f onePH) : ∀ t, 0 < hansenAux f t := by
  obtain ⟨s, hs⟩ := hnonconst
  have hne : ∃ s > 0, extendPH f s ≠ extendPH f 1 := ⟨s, s.property, by simpa using hs⟩
  have hLambda : 0 < deriv (extendPH f) 1 := deriv_pos_of_operatorMonotone hf.2.1 zero_lt_one hne
  have hstrict := strictMonoOn_extendPH_of_nonconstant hf.2.1 ⟨s, hs⟩
  intro t
  by_cases ht : t = onePH
  · subst t
    rw [hansenAux_one hLambda.ne']
    exact zero_lt_one
  have ht1 : (t : ℝ) ≠ 1 := fun h => ht (Subtype.ext h)
  change 0 < (deriv (extendPH f) 1)⁻¹ * divDiff1 (extendPH f) (t : ℝ) 1
  apply mul_pos (inv_pos.mpr hLambda)
  rw [divDiff1_of_ne _ ht1, extendPH_one, hf.2.2]
  rcases lt_or_gt_of_ne ht1 with hlt | hgt
  · have hval := hstrict t.property zero_lt_one hlt
    have hval' : extendPH f t < 1 := by
      simpa only [extendPH_one, hf.2.2] using hval
    exact div_pos_of_neg_of_neg (sub_neg.mpr hval') (sub_neg.mpr hlt)
  · have hval := hstrict zero_lt_one t.property hgt
    have hval' : 1 < extendPH f t := by
      simpa only [extendPH_one, hf.2.2] using hval
    exact div_pos (sub_pos.mpr hval') (sub_pos.mpr hgt)

/-- Hansen Theorem 4.4 and Lemma 4.5: the normalized secant transform preserves the nonconstant
part of the normalized positive class. -/
theorem hansenTransform_mem_normalizedPositiveOM {f : PH → ℝ} (hf : f ∈ normalizedPositiveOM)
    (hnonconst : ∃ s, f s ≠ f onePH) : hansenTransform f ∈ normalizedPositiveOM := by
  obtain ⟨s, hs⟩ := hnonconst
  have hne : ∃ s > 0, extendPH f s ≠ extendPH f 1 := ⟨s, s.property, by simpa using hs⟩
  have hLambda : 0 < deriv (extendPH f) 1 := deriv_pos_of_operatorMonotone hf.2.1 zero_lt_one hne
  let h₁ := hansenAux f
  have h₁pos : ∀ t, 0 < h₁ t := hansenAux_pos_of_nonconstant hf ⟨s, hs⟩
  have h₁anti : OperatorAntitone (extendPH h₁) := by
    have hsec := operatorAntitone_secants_of_operatorMonotone hf.2.1 1 zero_lt_one
    have hraw : OperatorAntitone
        (fun x => (deriv (extendPH f) 1)⁻¹ * divDiff1 (extendPH f) x 1) := fun n =>
      matrixAntitone_const_mul (hsec n) (inv_nonneg.mpr hLambda.le)
    intro n
    apply matrixAntitone_congr_on (hraw n)
    intro x hx
    exact (extendPH_of_pos h₁ ⟨x, hx⟩).symm
  have h₂mono : OperatorMonotone (extendPH (fInv h₁)) := operatorMonotone_fInv_of_antitone h₁anti
  have h₂pos : ∀ t, 0 < fInv h₁ t := fun t => h₁pos _
  have h₂one : fInv h₁ onePH = 1 := by
    change fInv (hansenAux f) onePH = 1
    rw [fInv_one, hansenAux_one hLambda.ne']
  have hmem : fStar (fInv h₁) ∈ normalizedPositiveOM :=
    ⟨fStar_pos h₂pos, operatorMonotone_fStar h₂mono h₂pos, fStar_one h₂one⟩
  have heq : fStar (fInv h₁) = hansenTransform f := by
    funext t
    rw [hansenTransform_of_deriv_ne_zero hLambda.ne']
    change (t : ℝ) * fInv (fInv h₁) t = _
    rw [fInv_fInv]
    change (t : ℝ) * ((deriv (extendPH f) 1)⁻¹ * divDiff1 (extendPH f) (t : ℝ) 1) = _
    simp only [div_eq_mul_inv]
    ring
  rw [← heq]
  exact hmem

/-- Hansen's normalized extreme functions, including constant one at `λ=0` and the identity at
`λ=1`. -/
def extremeOM (lambda : ℝ) : PH → ℝ := fun t =>
  (t : ℝ) / (lambda + (1 - lambda) * (t : ℝ))

theorem extremeOM_denom_pos {lambda : ℝ} (hl : lambda ∈ Set.Icc 0 1) (t : PH) :
    0 < lambda + (1 - lambda) * (t : ℝ) := by
  rcases eq_or_lt_of_le hl.1 with hzero | hpos
  · subst lambda
    rw [show 0 + (1 - 0) * (t : ℝ) = (t : ℝ) by ring]
    exact t.property
  · exact add_pos_of_pos_of_nonneg hpos (mul_nonneg (sub_nonneg.mpr hl.2) t.property.le)

@[simp] theorem extremeOM_apply_one (lambda : ℝ) : extremeOM lambda onePH = 1 := by
  change (1 : ℝ) / (lambda + (1 - lambda) * 1) = 1
  rw [show lambda + (1 - lambda) * 1 = 1 by ring, div_one]

@[simp] theorem extremeOM_zero : extremeOM 0 = fun _ => 1 := by
  funext t
  change (t : ℝ) / (0 + (1 - 0) * (t : ℝ)) = 1
  rw [show 0 + (1 - 0) * (t : ℝ) = (t : ℝ) by ring]
  exact div_self t.property.ne'

@[simp] theorem extremeOM_one : extremeOM 1 = fun (t : PH) => (t : ℝ) := by
  funext t
  change (t : ℝ) / (1 + (1 - 1) * (t : ℝ)) = (t : ℝ)
  rw [show (1 : ℝ) + (1 - 1) * (t : ℝ) = 1 by ring, div_one]

/-- Membership of every `extremeOM lambda`, via the sharp transform of the positive affine
function `lambda + (1-lambda)t`. -/
theorem extremeOM_mem_normalizedPositiveOM {lambda : ℝ} (hl : lambda ∈ Set.Icc 0 1) :
    extremeOM lambda ∈ normalizedPositiveOM := by
  let a : PH → ℝ := fun t => lambda + (1 - lambda) * (t : ℝ)
  have hapos : ∀ t, 0 < a t := extremeOM_denom_pos hl
  have hamono : OperatorMonotone (extendPH a) := by
    have hraw : OperatorMonotone
        (fun x => lambda * 1 + (1 - lambda) * x) := by
      intro n
      exact matrixMonotone_add
        (matrixMonotone_const_mul (matrixMonotone_const_one n) hl.1)
        (matrixMonotone_const_mul
          (matrixMonotone_congr_on (matrixMonotone_id n) (fun _ _ => rfl))
          (sub_nonneg.mpr hl.2))
    intro n
    apply matrixMonotone_congr_on (hraw n)
    intro x hx
    calc
      lambda * 1 + (1 - lambda) * x = a ⟨x, hx⟩ := by dsimp [a]; ring
      _ = extendPH a x := (extendPH_of_pos a ⟨x, hx⟩).symm
  have hsharp := operatorMonotone_fSharp hamono hapos
  have heq : fSharp a = extremeOM lambda := by
    funext t
    rfl
  exact ⟨fun t => by simpa [a, extremeOM] using div_pos t.property (hapos t),
    by simpa only [heq] using hsharp, extremeOM_apply_one lambda⟩

/-- Every normalized positive operator-monotone function has nonnegative derivative at one. -/
theorem normalizedPositiveOM_deriv_nonneg {f : PH → ℝ} (hf : f ∈ normalizedPositiveOM) :
    0 ≤ deriv (extendPH f) 1 := by
  let d : Fin 1 → ℝ := fun _ => 1
  have hd : ∀ i, 0 < d i := fun _ => zero_lt_one
  have hLC := loewnerMatrixC_posSemidef_of_matrixMonotone
    (operatorMonotone_contDiffOn_one hf.2.1) (hf.2.1 1) hd
  have hL : (loewnerMatrix (extendPH f) d).PosSemidef := loewnerMatrixC_posSemidef_iff.mp hLC
  have h := hL.diag_nonneg (i := 0)
  simpa [loewnerMatrix, d] using h

/-- The derivative of the total extension of the star transform on `PH`. -/
theorem hasDerivAt_extendPH_fStar {f : PH → ℝ} (hf : OperatorMonotone (extendPH f)) :
    HasDerivAt (extendPH (fStar f)) (extendPH f 1 - deriv (extendPH f) 1) 1 := by
  have hF : DifferentiableAt ℝ (extendPH f) 1 :=
    ((operatorMonotone_contDiffOn_one hf).differentiableOn (by norm_num) 1 zero_lt_one).differentiableAt
      (isOpen_Ioi.mem_nhds zero_lt_one)
  have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-1) 1 := by
    simpa only [one_pow, inv_one] using hasDerivAt_inv (x := (1 : ℝ)) one_ne_zero
  have hF' : HasDerivAt (extendPH f) (deriv (extendPH f) 1) (1 : ℝ)⁻¹ := by
    simpa only [inv_one] using hF.hasDerivAt
  have hcomp : HasDerivAt (fun x : ℝ => extendPH f x⁻¹) (-deriv (extendPH f) 1) 1 := by
    simpa only [Function.comp_def, mul_neg, mul_one] using hF'.comp (1 : ℝ) hinv
  have hprod : HasDerivAt (fun x : ℝ => x * extendPH f x⁻¹)
      (extendPH f 1 - deriv (extendPH f) 1) 1 := by
    convert (hasDerivAt_id (1 : ℝ)).mul hcomp using 1
    · funext x
      rfl
    · simp only [id_eq, inv_one, one_mul]
      ring
  apply hprod.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds zero_lt_one] with x hx
  exact extendPH_fStar_apply f hx

/-- Hansen Lemma 4.6: the derivative relation for a normalized function and its star. -/
theorem deriv_fStar {f : PH → ℝ} (hf : f ∈ normalizedPositiveOM) :
    deriv (extendPH (fStar f)) 1 = 1 - deriv (extendPH f) 1 := by
  simpa only [extendPH_one, hf.2.2] using (hasDerivAt_extendPH_fStar hf.2.1).deriv

theorem deriv_add_deriv_fStar {f : PH → ℝ} (hf : f ∈ normalizedPositiveOM) :
    deriv (extendPH f) 1 + deriv (extendPH (fStar f)) 1 = 1 := by
  rw [deriv_fStar hf]
  ring

/-- If the star derivative vanishes, normalization and Corollary 3.10 make the star constant. -/
theorem fStar_eq_one_of_deriv_eq_zero {f : PH → ℝ} (hf : f ∈ normalizedPositiveOM)
    (hder : deriv (extendPH (fStar f)) 1 = 0) : fStar f = fun _ => 1 := by
  funext t
  by_contra hne
  have hne' : fStar f t ≠ fStar f onePH := by simpa only [fStar_one hf.2.2] using hne
  have hnonconst : ∃ s > 0, extendPH (fStar f) s ≠ extendPH (fStar f) 1 :=
    ⟨t, t.property, by simpa only [extendPH_of_pos, extendPH_one] using hne'⟩
  exact deriv_ne_zero_of_operatorMonotone
    (operatorMonotone_fStar hf.2.1 hf.1) hnonconst hder

/-- A constant-one star transform forces the original normalized function to be the identity. -/
theorem eq_id_of_fStar_eq_one {f : PH → ℝ}
    (hstar : fStar f = fun _ => 1) : f = fun (t : PH) => (t : ℝ) := by
  funext t
  have h := congrFun hstar ⟨(t : ℝ)⁻¹, inv_pos.mpr t.property⟩
  change (t : ℝ)⁻¹ * fInv f ⟨(t : ℝ)⁻¹, inv_pos.mpr t.property⟩ = 1 at h
  rw [fInv_apply_inv] at h
  calc
    f t = (t : ℝ) * ((t : ℝ)⁻¹ * f t) := by field_simp [t.property.ne']
    _ = (t : ℝ) * 1 := congrArg (fun x => (t : ℝ) * x) h
    _ = (t : ℝ) := mul_one _

/-- Hansen Lemma 4.8, equation (2): with `λ = f'(1)`,
`f = λ • T f + (1-λ) • (T(f*))*`. Off the diagonal the summands are respectively
`λT f(t) = t(f(t)-1)/(t-1)` and
`(1-λ)(T(f*))*(t) = (f(t)-t)/(1-t)`. Their sum is `f(t)`; at `t=1`, both transformed
functions are normalized to one. -/
theorem hansen_decomposition {f : PH → ℝ} (hf : f ∈ normalizedPositiveOM)
    (hnonconst : ∃ s, f s ≠ f onePH)
    (hstarNonconst : ∃ s, fStar f s ≠ fStar f onePH) :
    f = deriv (extendPH f) 1 • hansenTransform f +
      (1 - deriv (extendPH f) 1) • fStar (hansenTransform (fStar f)) := by
  obtain ⟨s, hs⟩ := hnonconst
  have hne : ∃ s > 0, extendPH f s ≠ extendPH f 1 := ⟨s, s.property, by simpa using hs⟩
  have hLambdapos : 0 < deriv (extendPH f) 1 := deriv_pos_of_operatorMonotone hf.2.1 zero_lt_one hne
  have hLambdane := hLambdapos.ne'
  have hfstar := fStar_mem_normalizedPositiveOM hf
  obtain ⟨u, hu⟩ := hstarNonconst
  have hstarNe : ∃ s > 0, extendPH (fStar f) s ≠ extendPH (fStar f) 1 :=
    ⟨u, u.property, by simpa only [extendPH_of_pos, extendPH_one] using hu⟩
  have hstarLambdapos : 0 < deriv (extendPH (fStar f)) 1 :=
    deriv_pos_of_operatorMonotone hfstar.2.1 zero_lt_one hstarNe
  have hstarLambdane := hstarLambdapos.ne'
  have hLambdalt : deriv (extendPH f) 1 < 1 := by
    rw [deriv_fStar hf] at hstarLambdapos
    linarith
  have hLambdasub : 1 - deriv (extendPH f) 1 ≠ 0 := sub_ne_zero.mpr hLambdalt.ne'
  funext t
  change f t = deriv (extendPH f) 1 * hansenTransform f t +
    (1 - deriv (extendPH f) 1) * fStar (hansenTransform (fStar f)) t
  by_cases ht : t = onePH
  · subst t
    rw [hf.2.2, hansenTransform_one hLambdane,
      fStar_one (hansenTransform_one hstarLambdane)]
    ring
  have ht1 : (t : ℝ) ≠ 1 := fun h => ht (Subtype.ext h)
  have hinv1 : (t : ℝ)⁻¹ ≠ 1 := by
    intro h
    apply ht1
    exact inv_eq_one.mp h
  rw [hansenTransform_of_deriv_ne_zero hLambdane, hansenTransform_of_deriv_ne_zero hstarLambdane]
  change f t = deriv (extendPH f) 1 *
      ((t : ℝ) / deriv (extendPH f) 1 * divDiff1 (extendPH f) (t : ℝ) 1) +
    (1 - deriv (extendPH f) 1) * ((t : ℝ) *
      ((t : ℝ)⁻¹ / deriv (extendPH (fStar f)) 1 *
        divDiff1 (extendPH (fStar f)) (t : ℝ)⁻¹ 1))
  rw [divDiff1_of_ne _ ht1, divDiff1_of_ne _ hinv1, extendPH_one, extendPH_one,
    hf.2.2, fStar_one hf.2.2, deriv_fStar hf]
  have hval : extendPH (fStar f) (t : ℝ)⁻¹ = (t : ℝ)⁻¹ * f t := by
    rw [extendPH_fStar_apply _ (inv_pos.mpr t.property), inv_inv, extendPH_of_pos f t]
  rw [hval, extendPH_of_pos f t]
  field_simp [hLambdane, hLambdasub, t.property.ne', sub_ne_zero.mpr ht1, sub_ne_zero.mpr hinv1]
  ring

/-- Hansen Lemma 4.8: every extreme point of the normalized class is `extremeOM lambda`. -/
theorem extreme_point_eq_extremeOM {f : PH → ℝ}
    (hf : f ∈ normalizedPositiveOM.extremePoints ℝ) :
    ∃ lambda ∈ Set.Icc 0 1, f = extremeOM lambda := by
  have hfmem : f ∈ normalizedPositiveOM := hf.1
  by_cases hconst : f = fun _ => 1
  · refine ⟨0, by norm_num, ?_⟩
    rw [hconst, extremeOM_zero]
  by_cases hid : f = fun (t : PH) => (t : ℝ)
  · refine ⟨1, by norm_num, ?_⟩
    rw [hid, extremeOM_one]
  have hnonconst : ∃ s, f s ≠ f onePH := by
    by_contra! h
    apply hconst
    funext t
    rw [h t, hfmem.2.2]
  have hstarNonconst : ∃ s, fStar f s ≠ fStar f onePH := by
    by_contra! h
    apply hid
    apply eq_id_of_fStar_eq_one
    funext t
    rw [h t, fStar_one hfmem.2.2]
  obtain ⟨s, hs⟩ := hnonconst
  have hne : ∃ s > 0, extendPH f s ≠ extendPH f 1 := ⟨s, s.property, by simpa using hs⟩
  have hLambdapos : 0 < deriv (extendPH f) 1 :=
    deriv_pos_of_operatorMonotone hfmem.2.1 zero_lt_one hne
  have hfstar := fStar_mem_normalizedPositiveOM hfmem
  obtain ⟨u, hu⟩ := hstarNonconst
  have hstarNe : ∃ s > 0, extendPH (fStar f) s ≠ extendPH (fStar f) 1 :=
    ⟨u, u.property, by simpa only [extendPH_of_pos, extendPH_one] using hu⟩
  have hstarLambdapos : 0 < deriv (extendPH (fStar f)) 1 :=
    deriv_pos_of_operatorMonotone hfstar.2.1 zero_lt_one hstarNe
  have hLambdalt : deriv (extendPH f) 1 < 1 := by
    rw [deriv_fStar hfmem] at hstarLambdapos
    linarith
  let lambda := deriv (extendPH f) 1
  have hTmem : hansenTransform f ∈ normalizedPositiveOM :=
    hansenTransform_mem_normalizedPositiveOM hfmem ⟨s, hs⟩
  have hSmem : fStar (hansenTransform (fStar f)) ∈ normalizedPositiveOM :=
    fStar_mem_normalizedPositiveOM
      (hansenTransform_mem_normalizedPositiveOM hfstar ⟨u, hu⟩)
  have hopen : f ∈ openSegment ℝ (hansenTransform f)
      (fStar (hansenTransform (fStar f))) := by
    refine ⟨lambda, 1 - lambda, hLambdapos, sub_pos.mpr hLambdalt, by ring, ?_⟩
    dsimp [lambda]
    exact (hansen_decomposition hfmem ⟨s, hs⟩ ⟨u, hu⟩).symm
  have hT : hansenTransform f = f := hf.2 hTmem hSmem hopen
  refine ⟨lambda, ⟨hLambdapos.le, hLambdalt.le⟩, ?_⟩
  funext t
  by_cases ht : t = onePH
  · subst t
    rw [hfmem.2.2, extremeOM_apply_one]
  have ht1 : (t : ℝ) ≠ 1 := fun h => ht (Subtype.ext h)
  have hden : 0 < lambda + (1 - lambda) * (t : ℝ) :=
    extremeOM_denom_pos ⟨hLambdapos.le, hLambdalt.le⟩ t
  apply (eq_div_iff hden.ne').mpr
  change f t * (lambda + (1 - lambda) * (t : ℝ)) = (t : ℝ)
  have hfix := congrFun hT t
  rw [hansenTransform_of_deriv_ne_zero hLambdapos.ne'] at hfix
  change (t : ℝ) / lambda * divDiff1 (extendPH f) (t : ℝ) 1 = f t at hfix
  rw [divDiff1_of_ne _ ht1, extendPH_one, hfmem.2.2, extendPH_of_pos f t] at hfix
  field_simp [hLambdapos.ne', sub_ne_zero.mpr ht1] at hfix
  have hfix' := (div_eq_iff hLambdapos.ne').mp hfix
  dsimp [lambda] at *
  nlinarith [hfix']

/-- The derivative of an extreme kernel at a positive point. -/
theorem hasDerivAt_extendPH_extremeOM {lambda : ℝ} (hl : lambda ∈ Set.Icc 0 1)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (extendPH (extremeOM lambda))
      (lambda / (lambda + (1 - lambda) * x) ^ 2) x := by
  have hD : 0 < lambda + (1 - lambda) * x := extremeOM_denom_pos hl ⟨x, hx⟩
  have hline : HasDerivAt (fun y : ℝ => lambda + (1 - lambda) * y) (1 - lambda) x := by
    convert (hasDerivAt_const x lambda).add ((hasDerivAt_id x).const_mul (1 - lambda)) using 1
    · funext y
      simp only [Pi.add_apply, id_eq]
    · ring
  have hdiv := (hasDerivAt_id x).div hline hD.ne'
  have hdiv' : HasDerivAt (fun y : ℝ => y / (lambda + (1 - lambda) * y))
      (lambda / (lambda + (1 - lambda) * x) ^ 2) x := by
    convert hdiv using 1
    · funext y
      simp only [Pi.div_apply, id_eq]
    · simp only [id_eq]
      field_simp [hD.ne']
      ring
  apply hdiv'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [extendPH_of_pos _ ⟨y, hy⟩]
  rfl

/-- Divided differences of `extremeOM lambda` form a rank-one Löwner matrix. -/
theorem divDiff1_extremeOM {lambda : ℝ} (hl : lambda ∈ Set.Icc 0 1) {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) :
    divDiff1 (extendPH (extremeOM lambda)) t s =
      lambda / ((lambda + (1 - lambda) * t) * (lambda + (1 - lambda) * s)) := by
  have hDt : 0 < lambda + (1 - lambda) * t := extremeOM_denom_pos hl ⟨t, ht⟩
  have hDs : 0 < lambda + (1 - lambda) * s := extremeOM_denom_pos hl ⟨s, hs⟩
  by_cases hts : t = s
  · subst s
    rw [divDiff1_same, (hasDerivAt_extendPH_extremeOM hl ht).deriv]
    ring
  · rw [divDiff1_of_ne _ hts, extendPH_of_pos _ ⟨t, ht⟩, extendPH_of_pos _ ⟨s, hs⟩]
    change (t / (lambda + (1 - lambda) * t) - s / (lambda + (1 - lambda) * s)) /
      (t - s) = _
    field_simp [hDt.ne', hDs.ne', sub_ne_zero.mpr hts]
    have hDtnorm : t - t * lambda + lambda ≠ 0 := by
      intro h
      apply hDt.ne'
      nlinarith [h]
    linear_combination s * mul_inv_cancel₀ hDtnorm

/-- If the `(t,1)` secant has the rank-one kernel value `μ / D(t)`, then the normalized function
is the affine interpolation `1 + (μ/λ)(extremeOM λ - 1)`. -/
theorem normalized_eq_affine_of_extremeOM_secant {lambda : ℝ} (hl : lambda ∈ Set.Icc 0 1)
    (hLambdapos : 0 < lambda) {g : PH → ℝ} (hg : g ∈ normalizedPositiveOM)
    (hsec : ∀ t : PH, t ≠ onePH →
      divDiff1 (extendPH g) (t : ℝ) 1 =
        deriv (extendPH g) 1 / (lambda + (1 - lambda) * (t : ℝ))) :
    ∀ t, g t = 1 + (deriv (extendPH g) 1 / lambda) * (extremeOM lambda t - 1) := by
  intro t
  by_cases ht : t = onePH
  · subst t
    rw [hg.2.2, extremeOM_apply_one]
    ring
  have ht1 : (t : ℝ) ≠ 1 := fun h => ht (Subtype.ext h)
  have hD : 0 < lambda + (1 - lambda) * (t : ℝ) := extremeOM_denom_pos hl t
  have hsec := hsec t ht
  rw [divDiff1_of_ne _ ht1, extendPH_one, hg.2.2, extendPH_of_pos g t] at hsec
  change g t = 1 + (deriv (extendPH g) 1 / lambda) *
    ((t : ℝ) / (lambda + (1 - lambda) * (t : ℝ)) - 1)
  field_simp [hD.ne', sub_ne_zero.mpr ht1] at hsec
  have hD' : 0 < lambda + (t : ℝ) * (1 - lambda) := by
    rw [mul_comm]
    exact hD
  have hsec' := (eq_div_iff hD'.ne').mp hsec
  field_simp [hLambdapos.ne', hD.ne']
  nlinarith [hsec']

theorem extremeOM_affine_rational (lambda c x : ℝ)
    (hD : lambda + (1 - lambda) * x ≠ 0) :
    1 + c * (x / (lambda + (1 - lambda) * x) - 1) =
      (-(c - 1) * lambda + (1 + (c - 1) * lambda) * x) /
        (lambda + (1 - lambda) * x) := by
  have hDnorm : x - x * lambda + lambda ≠ 0 := by
    intro h
    apply hD
    nlinarith [h]
  field_simp [hD, hDnorm]
  linear_combination (c - 1) * mul_inv_cancel₀ hDnorm

theorem extremeOM_affine_numerator (A : ℝ) (hA : 1 + A ≠ 0) :
    -A + (1 + A) * (A / (2 * (1 + A))) = -A / 2 := by
  field_simp [hA]
  ring

/-- The affine interpolation stays in the positive class only when `μ ≤ λ`. The proof evaluates
at `t = ((μ/λ)-1)λ / (2(1+((μ/λ)-1)λ))` if `μ > λ`, making its numerator strictly negative. -/
theorem normalized_deriv_le_of_extremeOM_affine {lambda : ℝ} (hl : lambda ∈ Set.Icc 0 1)
    (hLambdapos : 0 < lambda) {g : PH → ℝ} (hg : g ∈ normalizedPositiveOM)
    (hshape : ∀ t, g t = 1 + (deriv (extendPH g) 1 / lambda) * (extremeOM lambda t - 1)) :
    deriv (extendPH g) 1 ≤ lambda := by
  let c := deriv (extendPH g) 1 / lambda
  have hcμ : c * lambda = deriv (extendPH g) 1 := by
    dsimp [c]
    exact div_mul_cancel₀ _ hLambdapos.ne'
  rw [← hcμ]
  suffices hc : c ≤ 1 by
    calc
      c * lambda ≤ 1 * lambda := mul_le_mul_of_nonneg_right hc hLambdapos.le
      _ = lambda := one_mul _
  by_contra hnot
  have hc : 1 < c := lt_of_not_ge hnot
  let A := (c - 1) * lambda
  have hA : 0 < A := mul_pos (sub_pos.mpr hc) hLambdapos
  let x := A / (2 * (1 + A))
  have hx : 0 < x := div_pos hA (by positivity)
  let t : PH := ⟨x, hx⟩
  have hD : 0 < lambda + (1 - lambda) * x := extremeOM_denom_pos hl t
  have hrational : g t = (-A + (1 + A) * x) / (lambda + (1 - lambda) * x) := by
    rw [hshape t]
    change 1 + c * (x / (lambda + (1 - lambda) * x) - 1) = _
    simpa only [A, neg_mul] using extremeOM_affine_rational lambda c x hD.ne'
  have hnum : -A + (1 + A) * x = -A / 2 := by
    dsimp only [x]
    exact extremeOM_affine_numerator A (by positivity)
  rw [hnum] at hrational
  have hneg : g t < 0 := by
    rw [hrational]
    exact div_neg_of_neg_of_pos (by linarith) hD
  exact (not_lt_of_ge (hg.1 t).le) hneg

/-- A convex decomposition of a nonzero-parameter kernel forces the same affine form on each
normalized positive summand. The proof uses the rank-one kernel of the kernel's Löwner matrix. -/
theorem normalized_eq_affine_of_extremeOM_convex_combo {lambda a b : ℝ}
    (hl : lambda ∈ Set.Icc 0 1) (hLambdapos : 0 < lambda) {g h : PH → ℝ}
    (hg : g ∈ normalizedPositiveOM) (hh : h ∈ normalizedPositiveOM)
    (ha : 0 < a) (hb : 0 < b) (hcomb : a • g + b • h = extremeOM lambda) :
    ∀ t, g t = 1 + (deriv (extendPH g) 1 / lambda) * (extremeOM lambda t - 1) := by
  apply normalized_eq_affine_of_extremeOM_secant hl hLambdapos hg
  intro t ht
  have ht1 : (t : ℝ) ≠ 1 := fun he => ht (Subtype.ext he)
  let D : ℝ := lambda + (1 - lambda) * (t : ℝ)
  have hD : 0 < D := extremeOM_denom_pos hl t
  let d : Fin 2 → ℝ := ![t, 1]
  have hd : ∀ i, 0 < d i := by
    intro i
    fin_cases i
    · exact t.property
    · exact zero_lt_one
  let w : Fin 2 → ℝ := ![1, -D⁻¹]
  have hcombOn : Set.EqOn (fun x => a * extendPH g x + b * extendPH h x)
      (extendPH (extremeOM lambda)) PH := by
    intro x hx
    have hc := congrFun hcomb ⟨x, hx⟩
    change a * extendPH g x + b * extendPH h x = extendPH (extremeOM lambda) x
    rw [extendPH_of_pos g ⟨x, hx⟩, extendPH_of_pos h ⟨x, hx⟩,
      extendPH_of_pos (extremeOM lambda) ⟨x, hx⟩]
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hc
  have hdiv {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
      divDiff1 (extendPH (extremeOM lambda)) u v =
        a * divDiff1 (extendPH g) u v + b * divDiff1 (extendPH h) u v := by
    have hgu : DifferentiableAt ℝ (extendPH g) u :=
      ((operatorMonotone_contDiffOn_one hg.2.1).differentiableOn (by norm_num) u hu).differentiableAt
        (isOpen_Ioi.mem_nhds hu)
    have hhu : DifferentiableAt ℝ (extendPH h) u :=
      ((operatorMonotone_contDiffOn_one hh.2.1).differentiableOn (by norm_num) u hu).differentiableAt
        (isOpen_Ioi.mem_nhds hu)
    calc
      divDiff1 (extendPH (extremeOM lambda)) u v =
          divDiff1 (fun x => a * extendPH g x + b * extendPH h x) u v :=
        (divDiff1_eqOn_of_isOpen isOpen_Ioi hcombOn hu hv).symm
      _ = divDiff1 (fun x => a * extendPH g x) u v +
          divDiff1 (fun x => b * extendPH h x) u v :=
        divDiff1_add _ _ _ _ (hgu.const_mul a) (hhu.const_mul b)
      _ = _ := by rw [divDiff1_const_mul _ _ _ _ hgu, divDiff1_const_mul _ _ _ _ hhu]
  have hLd : loewnerMatrix (extendPH (extremeOM lambda)) d =
      a • loewnerMatrix (extendPH g) d + b • loewnerMatrix (extendPH h) d := by
    ext i j
    change divDiff1 (extendPH (extremeOM lambda)) (d i) (d j) =
      a * divDiff1 (extendPH g) (d i) (d j) + b * divDiff1 (extendPH h) (d i) (d j)
    exact hdiv (hd i) (hd j)
  have hform (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      divDiff1 (extendPH (extremeOM lambda)) u v =
        lambda / ((lambda + (1 - lambda) * u) * (lambda + (1 - lambda) * v)) :=
    divDiff1_extremeOM hl hu hv
  have hLentry (i j : Fin 2) :
      loewnerMatrix (extendPH (extremeOM lambda)) d i j =
        lambda / ((lambda + (1 - lambda) * d i) * (lambda + (1 - lambda) * d j)) :=
    hform _ _ (hd i) (hd j)
  have hFker : loewnerMatrix (extendPH (extremeOM lambda)) d *ᵥ w = 0 := by
    funext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hLentry, d, w, D] <;>
      field_simp [hD.ne'] <;> ring
  have hLCg := loewnerMatrixC_posSemidef_of_matrixMonotone
    (operatorMonotone_contDiffOn_one hg.2.1) (hg.2.1 2) hd
  have hLCh := loewnerMatrixC_posSemidef_of_matrixMonotone
    (operatorMonotone_contDiffOn_one hh.2.1) (hh.2.1 2) hd
  have hLg : (loewnerMatrix (extendPH g) d).PosSemidef := loewnerMatrixC_posSemidef_iff.mp hLCg
  have hLh : (loewnerMatrix (extendPH h) d).PosSemidef := loewnerMatrixC_posSemidef_iff.mp hLCh
  have hq := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => star w ⬝ᵥ (M *ᵥ w)) hLd
  rw [hFker, dotProduct_zero] at hq
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at hq
  have hqnonnegG := hLg.dotProduct_mulVec_nonneg w
  have hqnonnegH := hLh.dotProduct_mulVec_nonneg w
  have hqG : star w ⬝ᵥ (loewnerMatrix (extendPH g) d *ᵥ w) = 0 := by
    nlinarith [mul_nonneg ha.le hqnonnegG, mul_nonneg hb.le hqnonnegH]
  have hGker : loewnerMatrix (extendPH g) d *ᵥ w = 0 :=
    hLg.dotProduct_mulVec_zero_iff.mp hqG
  have hrow := congrFun hGker 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, loewnerMatrix, d, w] at hrow
  rw [divDiff1_comm (extendPH g) 1 (t : ℝ)] at hrow
  apply (eq_div_iff hD.ne').mpr
  field_simp [hD.ne'] at hrow
  nlinarith [hrow]

/-- Every normalized kernel is an extreme point. For positive `lambda`, the rank-one Löwner
argument and the affine coefficient bound show that any open-segment decomposition is trivial. -/
theorem extremeOM_mem_extremePoints {lambda : ℝ} (hl : lambda ∈ Set.Icc 0 1) :
    extremeOM lambda ∈ normalizedPositiveOM.extremePoints ℝ := by
  refine ⟨extremeOM_mem_normalizedPositiveOM hl, ?_⟩
  intro g hg h hh hseg
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  by_cases hzero : lambda = 0
  · subst lambda
    funext t
    rw [extremeOM_zero]
    have hc := congrFun hcomb t
    have hc' : a * g t + b * h t = 1 := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, extremeOM_zero] using hc
    change g t = 1
    rcases le_total (t : ℝ) 1 with ht | ht
    · have hgt : g t ≤ 1 := by
        have hm := matrixMonotone_two_monotoneOn (hg.2.1 2) t.property onePH.property ht
        simp only [extendPH_of_pos] at hm
        change g t ≤ g onePH at hm
        simpa only [hg.2.2] using hm
      have hht : h t ≤ 1 := by
        have hm := matrixMonotone_two_monotoneOn (hh.2.1 2) t.property onePH.property ht
        simp only [extendPH_of_pos] at hm
        change h t ≤ h onePH at hm
        simpa only [hh.2.2] using hm
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hgt), mul_nonneg hb.le (sub_nonneg.mpr hht)]
    · have hgt : 1 ≤ g t := by
        have hm := matrixMonotone_two_monotoneOn (hg.2.1 2) onePH.property t.property ht
        simp only [extendPH_of_pos] at hm
        change g onePH ≤ g t at hm
        simpa only [hg.2.2] using hm
      have hht : 1 ≤ h t := by
        have hm := matrixMonotone_two_monotoneOn (hh.2.1 2) onePH.property t.property ht
        simp only [extendPH_of_pos] at hm
        change h onePH ≤ h t at hm
        simpa only [hh.2.2] using hm
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hgt), mul_nonneg hb.le (sub_nonneg.mpr hht)]
  have hLambdaPos : 0 < lambda := lt_of_le_of_ne hl.1 (Ne.symm hzero)
  have hshapeG := normalized_eq_affine_of_extremeOM_convex_combo hl hLambdaPos hg hh ha hb hcomb
  have hcombSwap : b • h + a • g = extremeOM lambda := by rw [add_comm]; exact hcomb
  have hshapeH := normalized_eq_affine_of_extremeOM_convex_combo hl hLambdaPos hh hg hb ha hcombSwap
  have hμle := normalized_deriv_le_of_extremeOM_affine hl hLambdaPos hg hshapeG
  have hνle := normalized_deriv_le_of_extremeOM_affine hl hLambdaPos hh hshapeH
  have hcombOn : Set.EqOn (fun x => a * extendPH g x + b * extendPH h x)
      (extendPH (extremeOM lambda)) PH := by
    intro x hx
    have hc := congrFun hcomb ⟨x, hx⟩
    change a * extendPH g x + b * extendPH h x = extendPH (extremeOM lambda) x
    rw [extendPH_of_pos g ⟨x, hx⟩, extendPH_of_pos h ⟨x, hx⟩,
      extendPH_of_pos (extremeOM lambda) ⟨x, hx⟩]
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hc
  have hEv : extendPH (extremeOM lambda) =ᶠ[𝓝 1]
      fun x => a * extendPH g x + b * extendPH h x :=
    (hcombOn.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds zero_lt_one)).symm
  have hgDiff : DifferentiableAt ℝ (extendPH g) 1 :=
    ((operatorMonotone_contDiffOn_one hg.2.1).differentiableOn (by norm_num) 1
      zero_lt_one).differentiableAt (isOpen_Ioi.mem_nhds zero_lt_one)
  have hhDiff : DifferentiableAt ℝ (extendPH h) 1 :=
    ((operatorMonotone_contDiffOn_one hh.2.1).differentiableOn (by norm_num) 1
      zero_lt_one).differentiableAt (isOpen_Ioi.mem_nhds zero_lt_one)
  have hder := hEv.deriv_eq
  have hadd : deriv (fun x => a * extendPH g x + b * extendPH h x) 1 =
      deriv (fun x => a * extendPH g x) 1 + deriv (fun x => b * extendPH h x) 1 := by
    rw [show (fun x => a * extendPH g x + b * extendPH h x) =
        (fun x => a * extendPH g x) + (fun x => b * extendPH h x) by
      funext x
      simp only [Pi.add_apply]]
    exact deriv_add (hgDiff.const_mul a) (hhDiff.const_mul b)
  have hder' := hder.trans hadd
  rw [deriv_const_mul a hgDiff, deriv_const_mul b hhDiff] at hder'
  have hFder : deriv (extendPH (extremeOM lambda)) 1 = lambda := by
    calc
      deriv (extendPH (extremeOM lambda)) 1 =
          lambda / (lambda + (1 - lambda) * 1) ^ 2 :=
        (hasDerivAt_extendPH_extremeOM hl zero_lt_one).deriv
      _ = lambda := by rw [show lambda + (1 - lambda) * 1 = 1 by ring]; norm_num
  have hLambdaeq : lambda = a * deriv (extendPH g) 1 + b * deriv (extendPH h) 1 :=
    hFder.symm.trans hder'
  have hμeq : deriv (extendPH g) 1 = lambda := by
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hμle), mul_nonneg hb.le (sub_nonneg.mpr hνle)]
  funext t
  calc
    g t = 1 + (deriv (extendPH g) 1 / lambda) * (extremeOM lambda t - 1) := hshapeG t
    _ = extremeOM lambda t := by rw [hμeq, div_self hLambdaPos.ne']; ring

/-- Full Hansen extreme-point classification for the normalized positive operator-monotone class. -/
theorem extremePoints_normalizedPositiveOM :
    normalizedPositiveOM.extremePoints ℝ = extremeOM '' Set.Icc 0 1 := by
  apply Set.Subset.antisymm
  · intro f hf
    obtain ⟨lambda, hl, rfl⟩ := extreme_point_eq_extremeOM hf
    exact ⟨lambda, hl, rfl⟩
  · rintro f ⟨lambda, hl, rfl⟩
    exact extremeOM_mem_extremePoints hl

end Tensorization
