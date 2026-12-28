module

public import Tensorization.Probability.WishartLaw.OrbitGeneral
public import Tensorization.Probability.WishartLaw.LocalHaar
public import Tensorization.Probability.WishartLaw.SpectralLaw
public import Mathlib.Topology.Compactness.Lindelof

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.WishartLaw

open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace _root_.Matrix ComplexOrder ComplexStarModule Matrix.Norms.Frobenius Polynomial Topology Pointwise
open Tensorization Tensorization.HaarGaussian

noncomputable section

private abbrev SortedRayParameter (D : ℕ) := OpenSimplexSpectrum D × Set.Ioi (0 : ℝ)

private def sortedRayPoint {D : ℕ} (z : SortedRayParameter D) : SpectralRayDomain D :=
  rayPointZero z.1.1 z.2.1

private theorem sortedRayPoint_y {D : ℕ} (z : SortedRayParameter D) :
    rayY (sortedRayPoint z) = z.1.1 := by
  funext j
  exact rayPointZero_y _ _ j

private theorem sortedRayPoint_t {D : ℕ} (z : SortedRayParameter D) :
    rayT (sortedRayPoint z) = z.2.1 :=
  rayPointZero_t _ _

private theorem sortedRayPoint_chart {D : ℕ} (z : SortedRayParameter D) :
    SpectralChartPoint (sortedRayPoint z) := by
  refine ⟨z.1.2.1, z.1.2.2.injective, z.2.2⟩

private theorem strictAnti_orbitRayCanonicalValues_sortedRayPoint {D : ℕ}
    (z : SortedRayParameter D) :
    StrictAnti (orbitRayCanonicalValues (sortedRayPoint z)) := by
  intro i j hij
  change z.2.1 * simplexComplete z.1.1 (Fin.cast (Fintype.card_fin (D + 1)) j) <
    z.2.1 * simplexComplete z.1.1 (Fin.cast (Fintype.card_fin (D + 1)) i)
  apply mul_lt_mul_of_pos_left _ z.2.2
  apply z.1.2.2
  exact_mod_cast hij

private theorem sortDesc_orbitRayCanonicalValues_sortedRayPoint {D : ℕ}
    (z : SortedRayParameter D) :
    Tuple.sortDesc (orbitRayCanonicalValues (sortedRayPoint z)) = Equiv.refl _ := by
  symm
  rw [Tuple.eq_sortDesc_iff]
  constructor
  · simpa only [Equiv.coe_refl, Function.comp_id] using
      (strictAnti_orbitRayCanonicalValues_sortedRayPoint z).antitone
  · intro i j hij _
    exact hij

private theorem strictAnti_rayY_of_mem_sortedRayEvent {D : ℕ}
    (z : SortedRayParameter D) {q : SpectralRayDomain D}
    (hq : q ∈ lebesgueOrbitEvent (sortedRayPoint z)) :
    StrictAnti (simplexComplete (rayY q)) := by
  have hord := hq.1.2
  change StrictAnti (orbitRayCanonicalValues q ∘
    Tuple.sortDesc (orbitRayCanonicalValues (sortedRayPoint z))) at hord
  rw [sortDesc_orbitRayCanonicalValues_sortedRayPoint] at hord
  simp only [Equiv.coe_refl, Function.comp_id] at hord
  intro i j hij
  have hv := hord (show Fin.cast (Fintype.card_fin (D + 1)).symm i <
    Fin.cast (Fintype.card_fin (D + 1)).symm j by exact_mod_cast hij)
  have hi : Fin.cast (Fintype.card_fin (D + 1))
      (Fin.cast (Fintype.card_fin (D + 1)).symm i) = i := by apply Fin.ext; rfl
  have hj : Fin.cast (Fintype.card_fin (D + 1))
      (Fin.cast (Fintype.card_fin (D + 1)).symm j) = j := by apply Fin.ext; rfl
  change rayT q * simplexComplete (rayY q)
      (Fin.cast (Fintype.card_fin (D + 1)) (Fin.cast (Fintype.card_fin (D + 1)).symm j)) <
    rayT q * simplexComplete (rayY q)
      (Fin.cast (Fintype.card_fin (D + 1)) (Fin.cast (Fintype.card_fin (D + 1)).symm i)) at hv
  rw [hi, hj] at hv
  exact lt_of_mul_lt_mul_left hv hq.2.2.le

private theorem mem_sortedRayEvent {D : ℕ} (z : SortedRayParameter D)
    {q : SpectralRayDomain D}
    (hdet : (offdiagDexpT (rayOffdiagPart q)).det ≠ 0)
    (hanti : StrictAnti (simplexComplete (rayY q)))
    (hpos : q ∈ orbitRayPositiveSet) :
    q ∈ lebesgueOrbitEvent (sortedRayPoint z) := by
  refine ⟨⟨hdet, ?_⟩, hpos⟩
  change StrictAnti (orbitRayCanonicalValues q ∘
    Tuple.sortDesc (orbitRayCanonicalValues (sortedRayPoint z)))
  rw [sortDesc_orbitRayCanonicalValues_sortedRayPoint]
  simp only [Equiv.coe_refl, Function.comp_id]
  intro i j hij
  change rayT q * simplexComplete (rayY q) (Fin.cast (Fintype.card_fin (D + 1)) j) <
    rayT q * simplexComplete (rayY q) (Fin.cast (Fintype.card_fin (D + 1)) i)
  apply mul_lt_mul_of_pos_left _ hpos.2
  apply hanti
  exact_mod_cast hij

private noncomputable def assemblyPermutationUnitary {d : ℕ}
    (σ : Equiv.Perm (Fin d)) : MatrixUnitary d :=
  ⟨(1 : CMatrix d).submatrix (Equiv.refl _) σ, by
    rw [Matrix.submatrix_equiv_mem_unitary]
    exact (1 : MatrixUnitary d).prop⟩

private theorem assemblyPermutationUnitary_conj {d : ℕ} (σ : Equiv.Perm (Fin d))
    (w : Fin d → ℝ) :
    (assemblyPermutationUnitary σ : CMatrix d) *
        Matrix.diagonal (fun i => (w (σ i) : ℂ)) *
        star (assemblyPermutationUnitary σ : CMatrix d) =
      Matrix.diagonal (fun i => (w i : ℂ)) := by
  change ((1 : CMatrix d).submatrix (Equiv.refl _) σ) *
      Matrix.diagonal (fun i => (w (σ i) : ℂ)) *
        star ((1 : CMatrix d).submatrix (Equiv.refl _) σ) = _
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix]
  simp only [Matrix.conjTranspose_one]
  rw [Matrix.one_submatrix_mul, Matrix.mul_submatrix_one]
  change (Matrix.diagonal (fun i => (w (σ i) : ℂ))).submatrix σ.symm σ.symm = _
  rw [Matrix.submatrix_diagonal_equiv]
  congr 1
  funext i
  simp

private def assemblyLocalSource {D : ℕ} (V : MatrixUnitary (D + 1))
    (z : SortedRayParameter D) (O : Set (OffDiagonalCoords (D + 1))) :
    Set (SpectralRayDomain D) :=
  ((spectralRaySelfChartAt V (sortedRayPoint_chart z)).source ∩
    lebesgueOrbitEvent (sortedRayPoint z)) ∩ rayOffdiagPart ⁻¹' O

private def assemblyLocalImage {D : ℕ} (V : MatrixUnitary (D + 1))
    (z : SortedRayParameter D) (O : Set (OffDiagonalCoords (D + 1))) :
    Set (PositiveHermitian (D + 1)) :=
  lebesgueOrbitPoint V '' assemblyLocalSource V z O

private theorem simplePositiveSpectrum_mem_assemblyLocalImage {D : ℕ}
    {q : HermitianCoords (D + 1)} (hq : q ∈ simplePositiveSpectrum (D + 1))
    (O : MatrixUnitary (D + 1) → Set (OffDiagonalCoords (D + 1)))
    (hOzero : ∀ V, 0 ∈ O V) :
    ∃ (V : MatrixUnitary (D + 1)) (z : SortedRayParameter D),
      (⟨q, hq.1⟩ : PositiveHermitian (D + 1)) ∈ assemblyLocalImage V z (O V) := by
  let A : CMatrix (D + 1) := matrixOfHermitianCoords q
  have hA : A.IsHermitian := matrixOfHermitianCoords_isHermitian q
  have hP : A.PosDef := hq.1
  have hlam : Function.Injective hA.eigenvalues := by
    have h0 : Function.Injective hA.eigenvalues₀ := by
      intro a b hab
      let e := (Fin.castOrderIso (Fintype.card_fin (D + 1)).symm).toEquiv
      have heq : spectrumOfHermitian hA (e.symm a) = spectrumOfHermitian hA (e.symm b) := hab
      exact e.symm.injective (hq.2 heq)
    exact h0.comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.injective
  let σ := Tuple.sortDesc hA.eigenvalues
  let μ : Fin (D + 1) → ℝ := hA.eigenvalues ∘ σ
  have hμ : StrictAnti μ :=
    (Tuple.antitone_sortDesc hA.eigenvalues).strictAnti_of_injective
      (hlam.comp σ.injective)
  let t : ℝ := A.trace.re
  have hsumlam : t = ∑ i, hA.eigenvalues i := by
    change A.trace.re = _
    rw [hA.trace_eq_sum_eigenvalues]
    simp
  have hsumμ : t = ∑ i, μ i := by
    calc
      t = ∑ i, hA.eigenvalues i := hsumlam
      _ = ∑ i, μ i := (Equiv.sum_comp σ hA.eigenvalues).symm
  have ht : 0 < t := by
    rw [hsumlam]
    exact Finset.sum_pos (fun i _ => hP.eigenvalues_pos i) Finset.univ_nonempty
  have hμpos (i : Fin (D + 1)) : 0 < μ i := hP.eigenvalues_pos (σ i)
  have hnorm : ∑ i, μ i / t = 1 := by
    rw [← Finset.sum_div, ← hsumμ, div_self ht.ne']
  let y : Fin D → ℝ := fun j => μ j.castSucc / t
  have hsplit : (∑ j : Fin D, μ j.castSucc / t) + μ (Fin.last D) / t = 1 := by
    have h := Fin.sum_univ_castSucc (fun i : Fin (D + 1) => μ i / t)
    rw [hnorm] at h
    exact h.symm
  have hsimplex : simplexComplete y = fun i => μ i / t := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [simplexComplete_last, y]
      linarith
    · simp only [simplexComplete_castSucc, y]
  have hyOpen : y ∈ simplexOpenChart D := by
    constructor
    · intro j
      exact div_pos (hμpos j.castSucc) ht
    · have hlast := div_pos (hμpos (Fin.last D)) ht
      simp only [y]
      linarith
  have hμdiv : StrictAnti (fun i => μ i / t) := by
    intro i j hij
    exact (div_lt_div_iff_of_pos_right ht).2 (hμ hij)
  have hstrict : StrictAnti (simplexComplete y) := hsimplex.symm ▸ hμdiv
  let z : SortedRayParameter D := ⟨⟨y, hyOpen, hstrict⟩, ⟨t, ht⟩⟩
  let U := hA.eigenvectorUnitary
  let Q := assemblyPermutationUnitary σ
  let V : MatrixUnitary (D + 1) := U * Q
  have hQ : (Q : CMatrix (D + 1)) * Matrix.diagonal (fun i => (μ i : ℂ)) *
      star (Q : CMatrix (D + 1)) = Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    exact assemblyPermutationUnitary_conj σ hA.eigenvalues
  have hV : (V : CMatrix (D + 1)) * Matrix.diagonal (fun i => (μ i : ℂ)) *
      star (V : CMatrix (D + 1)) = A := by
    change ((U * Q : MatrixUnitary (D + 1)) : CMatrix (D + 1)) *
      Matrix.diagonal (fun i => (μ i : ℂ)) * star ((U * Q : MatrixUnitary (D + 1)) :
        CMatrix (D + 1)) = A
    simp only [Submonoid.coe_mul, star_mul]
    calc
      ((U : CMatrix (D + 1)) * (Q : CMatrix (D + 1))) *
          Matrix.diagonal (fun i => (μ i : ℂ)) *
          (star (Q : CMatrix (D + 1)) * star (U : CMatrix (D + 1))) =
          (U : CMatrix (D + 1)) *
            ((Q : CMatrix (D + 1)) * Matrix.diagonal (fun i => (μ i : ℂ)) *
              star (Q : CMatrix (D + 1))) * star (U : CMatrix (D + 1)) := by
                simp only [Matrix.mul_assoc]
      _ = (U : CMatrix (D + 1)) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
          star (U : CMatrix (D + 1)) := by rw [hQ]
      _ = A := by
        change (Unitary.conjStarAlgAut ℂ (CMatrix (D + 1)) U
          (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues))) = A
        exact hA.spectral_theorem.symm
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hscale : (t : ℂ) • Matrix.diagonal (fun i => ((μ i / t : ℝ) : ℂ)) =
      Matrix.diagonal (fun i => (μ i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      push_cast
      field_simp [htC]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hmatrix : spectralRayMatrix V (sortedRayPoint z) = A := by
    change spectralRayMatrix V (rayPointZero y t) = A
    rw [spectralRayMatrix]
    simp only [skewOffDiagonal_rayPointZero, neg_zero, NormedSpace.exp_zero,
      Matrix.mul_one]
    have hy : rayY (rayPointZero y t) = y := by
      funext j
      exact rayPointZero_y _ _ j
    rw [hy, hsimplex]
    change (t : ℂ) • ((V : CMatrix (D + 1)) *
      Matrix.diagonal (fun i => ((μ i / t : ℝ) : ℂ)) * star (V : CMatrix (D + 1))) = A
    calc
      (t : ℂ) • ((V : CMatrix (D + 1)) *
          Matrix.diagonal (fun i => ((μ i / t : ℝ) : ℂ)) * star (V : CMatrix (D + 1))) =
          (V : CMatrix (D + 1)) *
            ((t : ℂ) • Matrix.diagonal (fun i => ((μ i / t : ℝ) : ℂ))) *
              star (V : CMatrix (D + 1)) := by
                simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (V : CMatrix (D + 1)) * Matrix.diagonal (fun i => (μ i : ℂ)) *
          star (V : CMatrix (D + 1)) := by rw [hscale]
      _ = A := hV
  have hmap : spectralRayMap V (sortedRayPoint z) = q := by
    rw [spectralRayMap, hmatrix]
    exact hermitianCoordsOfMatrix_matrixOfHermitianCoords q
  have hmemSource : sortedRayPoint z ∈
      (spectralRaySelfChartAt V (sortedRayPoint_chart z)).source := by
    exact (hasStrictFDerivAt_spectralSelfMap_zero V y
      hstrict.injective ht).mem_toOpenPartialHomeomorph_source
  have hmemEvent : sortedRayPoint z ∈ lebesgueOrbitEvent (sortedRayPoint z) :=
    rayPointZero_mem_lebesgueOrbitEvent hyOpen hstrict.injective ht
  have hmemOff : rayOffdiagPart (sortedRayPoint z) ∈ O V := by
    change rayOffdiagPart (rayPointZero y t) ∈ O V
    rw [rayOffdiagPart_rayPointZero]
    exact hOzero V
  have hpoint : lebesgueOrbitPoint V (sortedRayPoint z) =
      (⟨q, hq.1⟩ : PositiveHermitian (D + 1)) := by
    rw [lebesgueOrbitPoint_of_mem_event V hmemEvent]
    apply Subtype.ext
    exact hmap
  exact ⟨V, z, sortedRayPoint z, ⟨⟨hmemSource, hmemEvent⟩, hmemOff⟩, hpoint⟩

private theorem assemblyD2BaseMarginal :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
      Measure.map (Prod.fst ∘ (spectralOrbitChart (1 : MatrixUnitary 2) O_z).symm)
        ((unitaryHaar 2).restrict (spectralOrbitChart (1 : MatrixUnitary 2) O_z).target) =
      c • ((volume : Measure (OffDiagonalCoords 2)).restrict O_z).withDensity
        (fun A => ENNReal.ofReal |(offdiagDexpT A).det|) := by
  apply localSectionMarginal_eq_withDensity (D := 1) (1 : MatrixUnitary 2) O_z
    O_z_nonempty isOpen_O_z O_z_volume_lt_top d2_spectralOrbitChart_source
  intro p hp
  simpa only [one_mul] using d2_spectralOrbitChart_forward hp

private noncomputable def assemblyD2SectionScalar : ℝ≥0∞ :=
  Classical.choose assemblyD2BaseMarginal

private theorem assemblyD2SectionScalar_pos : 0 < assemblyD2SectionScalar :=
  (Classical.choose_spec assemblyD2BaseMarginal).1

private theorem assemblyD2SectionScalar_lt_top : assemblyD2SectionScalar < ∞ :=
  (Classical.choose_spec assemblyD2BaseMarginal).2.1

private theorem assemblyD2SectionScalar_marginal :
    Measure.map (Prod.fst ∘ (spectralOrbitChart (1 : MatrixUnitary 2) O_z).symm)
        ((unitaryHaar 2).restrict (spectralOrbitChart (1 : MatrixUnitary 2) O_z).target) =
      assemblyD2SectionScalar •
        ((volume : Measure (OffDiagonalCoords 2)).restrict O_z).withDensity
          (fun A => ENNReal.ofReal |(offdiagDexpT A).det|) :=
  (Classical.choose_spec assemblyD2BaseMarginal).2.2

private noncomputable def assemblySectionScalar : ℕ → ℝ≥0∞
  | 0 => 1
  | 1 => assemblyD2SectionScalar
  | n + 2 => (canonicalHaarMass (n + 2 + 1))⁻¹

private theorem assemblySectionScalar_pos (D : ℕ) : 0 < assemblySectionScalar D := by
  cases D with
  | zero => simp [assemblySectionScalar]
  | succ D =>
    cases D with
    | zero => exact assemblyD2SectionScalar_pos
    | succ n =>
      exact (ENNReal.inv_ne_zero.mpr (canonicalHaarMass_ne_top _)).bot_lt

private theorem assemblySectionScalar_lt_top (D : ℕ) : assemblySectionScalar D < ∞ := by
  cases D with
  | zero => simp [assemblySectionScalar]
  | succ D =>
    cases D with
    | zero => exact assemblyD2SectionScalar_lt_top
    | succ n =>
      exact lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr (canonicalHaarMass_ne_zero _))

private theorem assemblyD2Translated_marginal (V : MatrixUnitary 2) :
    let e₁ := spectralOrbitChart (1 : MatrixUnitary 2) O_z
    let L := Homeomorph.mulLeft V
    let e := e₁.transHomeomorph L
    Measure.map (Prod.fst ∘ e.symm) ((unitaryHaar 2).restrict e.target) =
      assemblySectionScalar 1 •
        ((volume : Measure (OffDiagonalCoords 2)).restrict O_z).withDensity
          (fun A => ENNReal.ofReal |(offdiagDexpT A).det|) := by
  let e₁ := spectralOrbitChart (1 : MatrixUnitary 2) O_z
  let L := Homeomorph.mulLeft V
  let e := e₁.transHomeomorph L
  let M := L.toMeasurableEquiv
  have htarget : e.target = L '' e₁.target := by
    rw [OpenPartialHomeomorph.transHomeomorph_target]
    ext U
    constructor
    · intro hU
      exact ⟨L.symm U, hU, L.apply_symm_apply U⟩
    · rintro ⟨W, hW, rfl⟩
      change L.symm (L W) ∈ e₁.target
      rw [L.symm_apply_apply]
      exact hW
  have hLmap : Measure.map L ((unitaryHaar 2).restrict e₁.target) =
      (unitaryHaar 2).restrict e.target := by
    calc
      Measure.map M ((unitaryHaar 2).restrict e₁.target) =
          ((unitaryHaar 2).map M).restrict (M '' e₁.target) := by
        rw [M.restrict_map, Set.preimage_image_eq _ M.injective]
      _ = (unitaryHaar 2).restrict (L '' e₁.target) := by
        have hmap : Measure.map M (unitaryHaar 2) = unitaryHaar 2 := by
          simpa only [M, L, Homeomorph.toMeasurableEquiv_coe,
            Homeomorph.coe_mulLeft] using unitaryHaar_map_mul_left V
        rw [hmap]
        rfl
      _ = (unitaryHaar 2).restrict e.target := by rw [htarget]
  have hae : AEMeasurable (Prod.fst ∘ e.symm) ((unitaryHaar 2).restrict e.target) :=
    measurable_fst.comp_aemeasurable
      (e.symm.continuousOn.aemeasurable e.open_target.measurableSet)
  have hcomp : (Prod.fst ∘ e.symm) ∘ L = Prod.fst ∘ e₁.symm := by
    funext U
    simp [e, L, OpenPartialHomeomorph.transHomeomorph_symm_apply,
      Homeomorph.mulLeft_symm]
  change Measure.map (Prod.fst ∘ e.symm) ((unitaryHaar 2).restrict e.target) = _
  calc
    Measure.map (Prod.fst ∘ e.symm) ((unitaryHaar 2).restrict e.target) =
        Measure.map (Prod.fst ∘ e.symm)
          (Measure.map L ((unitaryHaar 2).restrict e₁.target)) := by rw [hLmap]
    _ = Measure.map ((Prod.fst ∘ e.symm) ∘ L)
          ((unitaryHaar 2).restrict e₁.target) := by
      apply (show AEMeasurable (Prod.fst ∘ e.symm)
        (Measure.map L ((unitaryHaar 2).restrict e₁.target)) from
          hLmap.symm ▸ hae).map_map_of_aemeasurable L.measurable.aemeasurable
    _ = Measure.map (Prod.fst ∘ e₁.symm) ((unitaryHaar 2).restrict e₁.target) := by
      rw [hcomp]
    _ = assemblySectionScalar 1 •
        ((volume : Measure (OffDiagonalCoords 2)).restrict O_z).withDensity
          (fun A => ENNReal.ofReal |(offdiagDexpT A).det|) :=
      assemblyD2SectionScalar_marginal

private structure AssemblySection {D : ℕ} (V : MatrixUnitary (D + 1)) where
  O : Set (OffDiagonalCoords (D + 1))
  chart : OpenPartialHomeomorph (OffDiagonalCoords (D + 1) × DiagonalPhase (D + 1))
    (MatrixUnitary (D + 1))
  open_O : IsOpen O
  zero_mem : 0 ∈ O
  det_ne : ∀ A ∈ O, (offdiagDexpT A).det ≠ 0
  source : chart.source = O ×ˢ Set.univ
  forward : ∀ p ∈ chart.source,
    chart p = V * offdiagSpectralUnitary p.1 * diagonalPhaseMatrix p.2
  marginal : Measure.map (Prod.fst ∘ chart.symm)
      ((unitaryHaar (D + 1)).restrict chart.target) =
    assemblySectionScalar D •
      ((volume : Measure (OffDiagonalCoords (D + 1))).restrict O).withDensity
        (fun A => ENNReal.ofReal |(offdiagDexpT A).det|)

private noncomputable def assemblySectionData {D : ℕ} (hD : 0 < D)
    (V : MatrixUnitary (D + 1)) : AssemblySection V := by
  cases D with
  | zero => exact (Nat.lt_irrefl 0 hD).elim
  | succ D =>
    cases D with
    | zero =>
      let e₁ := spectralOrbitChart (1 : MatrixUnitary 2) O_z
      let L := Homeomorph.mulLeft V
      let e := e₁.transHomeomorph L
      exact {
        O := O_z
        chart := e
        open_O := isOpen_O_z
        zero_mem := by
          refine ⟨(0 : ℂ), ?_, offdiagComplexLinearEquiv.symm.map_zero⟩
          exact Metric.mem_ball_self (by positivity : 0 < Real.pi / 4)
        det_ne := by
          intro A hA
          rw [d2_det_offdiagDexpT]
          exact (sinc₂_pos_of_mem_O_z hA).ne'
        source := by
          change (e₁.transHomeomorph L).source = _
          rw [OpenPartialHomeomorph.transHomeomorph_source, d2_spectralOrbitChart_source]
        forward := by
          intro p hp
          have hp₁ : p ∈ e₁.source := by
            change p ∈ (e₁.transHomeomorph L).source at hp
            rwa [OpenPartialHomeomorph.transHomeomorph_source] at hp
          change V * e₁ p = _
          rw [d2_spectralOrbitChart_forward hp₁]
          simp only [mul_assoc]
        marginal := assemblyD2Translated_marginal V }
    | succ n =>
      exact {
        O := canonicalChartDomain (n + 2 + 1)
        chart := spectralOrbitChart V (canonicalChartDomain (n + 2 + 1))
        open_O := isOpen_canonicalChartDomain _
        zero_mem := zero_mem_canonicalChartDomain _
        det_ne := fun _ hA => det_offdiagDexpT_ne_zero_of_mem_chartDomain hA
        source := canonical_spectralOrbitChart_source V
        forward := fun _ hp => canonical_spectralOrbitChart_forward V hp
        marginal := by
          rw [spectralOrbitChart_canonical]
          change _ = (canonicalHaarMass (n + 1 + 1 + 1))⁻¹ •
            canonicalWeightedVolume (canonicalChartDomain (n + 1 + 1 + 1))
          exact canonicalSectionPhaseLeftChart_marginal V }

private theorem assemblySection_phase_source {D : ℕ} {V : MatrixUnitary (D + 1)}
    (s : AssemblySection V) {U : MatrixUnitary (D + 1)}
    (hU : U ∈ s.chart.target) (r : DiagonalPhase (D + 1)) :
    let x := s.chart.symm U
    ((x.1, x.2 * r) ∈ s.chart.source ∧
      s.chart (x.1, x.2 * r) = U * diagonalPhaseMatrix r) := by
  let e := s.chart
  let x := e.symm U
  have hxmem : x ∈ e.source := e.symm.mapsTo hU
  have hx : e x = U := e.right_inv hU
  have hxO : x.1 ∈ s.O := by
    have h := hxmem
    rw [s.source] at h
    exact h.1
  have hymem : (x.1, x.2 * r) ∈ e.source := by
    rw [s.source]
    exact ⟨hxO, Set.mem_univ _⟩
  refine ⟨hymem, ?_⟩
  rw [s.forward _ hymem, diagonalPhaseMatrix_mul_canonical]
  calc
    V * offdiagSpectralUnitary x.1 *
        (diagonalPhaseMatrix x.2 * diagonalPhaseMatrix r) =
        (V * offdiagSpectralUnitary x.1 * diagonalPhaseMatrix x.2) *
          diagonalPhaseMatrix r := by simp only [mul_assoc]
    _ = e x * diagonalPhaseMatrix r := by rw [s.forward x hxmem]
    _ = U * diagonalPhaseMatrix r := by rw [hx]

private theorem assemblySection_target_phase {D : ℕ} {V : MatrixUnitary (D + 1)}
    (s : AssemblySection V) {U : MatrixUnitary (D + 1)}
    (hU : U ∈ s.chart.target) (r : DiagonalPhase (D + 1)) :
    U * diagonalPhaseMatrix r ∈ s.chart.target := by
  have h := assemblySection_phase_source s hU r
  rw [← h.2]
  exact s.chart.mapsTo h.1

private theorem assemblySection_symm_fst_phase {D : ℕ} {V : MatrixUnitary (D + 1)}
    (s : AssemblySection V) {U : MatrixUnitary (D + 1)}
    (hU : U ∈ s.chart.target) (r : DiagonalPhase (D + 1)) :
    (s.chart.symm (U * diagonalPhaseMatrix r)).1 = (s.chart.symm U).1 := by
  have h := assemblySection_phase_source s hU r
  have hcongr := congrArg s.chart.symm h.2
  rw [s.chart.left_inv h.1] at hcongr
  exact (congrArg Prod.fst hcongr).symm

private theorem rayY_mem_simplexOpenChart_of_mem_sortedRayEvent {D : ℕ}
    (z : SortedRayParameter D) {q : SpectralRayDomain D}
    (hq : q ∈ lebesgueOrbitEvent (sortedRayPoint z)) :
    rayY q ∈ simplexOpenChart D := by
  constructor
  · intro j
    simpa only [simplexComplete_castSucc] using hq.2.1 j.castSucc
  · apply sub_pos.mp
    simpa only [simplexComplete_last] using hq.2.1 (Fin.last D)

private def assemblySpectrumOfRay {D : ℕ} (z : SortedRayParameter D)
    {q : SpectralRayDomain D} (hq : q ∈ lebesgueOrbitEvent (sortedRayPoint z)) :
    OpenSimplexSpectrum D :=
  ⟨rayY q, rayY_mem_simplexOpenChart_of_mem_sortedRayEvent z hq,
    strictAnti_rayY_of_mem_sortedRayEvent z hq⟩

private def assemblyAngularOfRay {D : ℕ} (V : MatrixUnitary (D + 1))
    (z : SortedRayParameter D) {q : SpectralRayDomain D}
    (hq : q ∈ lebesgueOrbitEvent (sortedRayPoint z)) : HaarAngularDomain D :=
  (V * spectralRayUnitary q, assemblySpectrumOfRay z hq, ⟨rayT q, hq.2.2⟩)

private theorem haarSpectralMatrix_assemblyAngularOfRay {D : ℕ}
    (V : MatrixUnitary (D + 1)) (z : SortedRayParameter D)
    {q : SpectralRayDomain D} (hq : q ∈ lebesgueOrbitEvent (sortedRayPoint z)) :
    haarSpectralMatrix (assemblyAngularOfRay V z hq) = spectralRayMatrix V q := by
  simp only [haarSpectralMatrix, assemblyAngularOfRay, haarUnitary, haarSpectrum,
    haarTrace, assemblySpectrumOfRay, spectralRayMatrix, exp_neg_skewOffDiagonal,
    spectralRayUnitary_coe, Submonoid.coe_mul, star_mul, Matrix.mul_assoc]

private def assemblyRayOfAngular {D : ℕ} {V : MatrixUnitary (D + 1)}
    (s : AssemblySection V) (p : HaarAngularDomain D) : SpectralRayDomain D :=
  offdiagRayPoint (s.chart.symm p.1).1 (haarSpectrum p).1 (haarTrace p).1

private theorem haarSpectralPoint_assemblySection {D : ℕ} {V : MatrixUnitary (D + 1)}
    (s : AssemblySection V) (p : HaarAngularDomain D)
    (hU : haarUnitary p ∈ s.chart.target) (z : SortedRayParameter D)
    (hq : assemblyRayOfAngular s p ∈ lebesgueOrbitEvent (sortedRayPoint z)) :
    haarSpectralPoint p = lebesgueOrbitPoint V (assemblyRayOfAngular s p) := by
  let U := haarUnitary p
  let y := (haarSpectrum p).1
  let t := (haarTrace p).1
  let x := s.chart.symm U
  let q := assemblyRayOfAngular s p
  let p₀ := assemblyAngularOfRay V z hq
  let U₀ := V * spectralRayUnitary q
  have hxmem : x ∈ s.chart.source := s.chart.symm.mapsTo hU
  have hUphase : U = U₀ * diagonalPhaseMatrix x.2 := by
    calc
      U = s.chart x := (s.chart.right_inv hU).symm
      _ = V * offdiagSpectralUnitary x.1 * diagonalPhaseMatrix x.2 :=
        s.forward x hxmem
      _ = U₀ * diagonalPhaseMatrix x.2 := by
        rw [show offdiagSpectralUnitary x.1 = spectralRayUnitary q from
          spectralRayUnitary_offdiagRayPoint x.1 y t]
  have hfiber : (U : CMatrix (D + 1)) *
      Matrix.diagonal (fun i => (simplexComplete y i : ℂ)) * star (U : CMatrix (D + 1)) =
      (U₀ : CMatrix (D + 1)) * Matrix.diagonal (fun i => (simplexComplete y i : ℂ)) *
        star (U₀ : CMatrix (D + 1)) :=
    (haarOrbitFiber U U₀ (haarSpectrum p).2.2.injective).2 ⟨x.2, hUphase⟩
  have hmat : haarSpectralMatrix p = spectralRayMatrix V q := by
    calc
      haarSpectralMatrix p = haarSpectralMatrix p₀ := by
        change (t : ℂ) • ((U : CMatrix (D + 1)) *
          Matrix.diagonal (fun i => (simplexComplete y i : ℂ)) *
            star (U : CMatrix (D + 1))) =
          (t : ℂ) • ((U₀ : CMatrix (D + 1)) *
            Matrix.diagonal (fun i => (simplexComplete y i : ℂ)) *
              star (U₀ : CMatrix (D + 1)))
        rw [hfiber]
      _ = spectralRayMatrix V q := haarSpectralMatrix_assemblyAngularOfRay V z hq
  rw [lebesgueOrbitPoint_of_mem_event V hq]
  apply Subtype.ext
  change hermitianCoordsOfMatrix (haarSpectralMatrix p) = spectralRayMap V q
  rw [hmat, spectralRayMap]

private theorem haarAngular_unique {D : ℕ} {p p' : HaarAngularDomain D}
    (h : haarSpectralPoint p = haarSpectralPoint p') :
    (haarTrace p).1 = (haarTrace p').1 ∧
      (haarSpectrum p).1 = (haarSpectrum p').1 ∧
      ∃ r : DiagonalPhase (D + 1),
        haarUnitary p = haarUnitary p' * diagonalPhaseMatrix r := by
  have hmat : haarSpectralMatrix p = haarSpectralMatrix p' := by
    have hm := congrArg (fun r : PositiveHermitian (D + 1) =>
      matrixOfHermitianCoords r.1) h
    change matrixOfHermitianCoords (hermitianCoordsOfMatrix (haarSpectralMatrix p)) =
      matrixOfHermitianCoords (hermitianCoordsOfMatrix (haarSpectralMatrix p')) at hm
    rw [matrixOfHermitianCoords_hermitianCoordsOfMatrix _
      (haarSpectralMatrix_posDef p).1,
      matrixOfHermitianCoords_hermitianCoordsOfMatrix _
        (haarSpectralMatrix_posDef p').1] at hm
    exact hm
  have htC := congrArg Matrix.trace hmat
  rw [haarSpectralMatrix_trace, haarSpectralMatrix_trace] at htC
  have ht : (haarTrace p).1 = (haarTrace p').1 := Complex.ofReal_injective htC
  have hs := congrArg (fun r : PositiveHermitian (D + 1) =>
    densitySpectrum (normalizeTracePositive r)) h
  rw [haarSpectralPoint_spectrum, haarSpectralPoint_spectrum] at hs
  have hsval := congrArg Subtype.val hs
  have hy : (haarSpectrum p).1 = (haarSpectrum p').1 := by
    funext j
    have hj := congrFun hsval j.castSucc
    simpa only [simplexOpenPoint_apply, simplexComplete_castSucc] using hj
  refine ⟨ht, hy, ?_⟩
  have hmat' := hmat
  unfold haarSpectralMatrix at hmat'
  rw [ht, hy] at hmat'
  have htne : (((haarTrace p').1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (haarTrace p').2.ne'
  have hu : (haarUnitary p : CMatrix (D + 1)) *
      Matrix.diagonal (fun i => (simplexComplete (haarSpectrum p').1 i : ℂ)) *
        star (haarUnitary p : CMatrix (D + 1)) =
      (haarUnitary p' : CMatrix (D + 1)) *
        Matrix.diagonal (fun i => (simplexComplete (haarSpectrum p').1 i : ℂ)) *
          star (haarUnitary p' : CMatrix (D + 1)) :=
    (smul_right_injective (CMatrix (D + 1)) htne) hmat'
  exact (haarOrbitFiber (haarUnitary p) (haarUnitary p')
    (haarSpectrum p').2.2.injective).1 hu

private theorem assemblySection_preimage {D : ℕ} {V : MatrixUnitary (D + 1)}
    (s : AssemblySection V) (z : SortedRayParameter D) :
    haarSpectralPoint ⁻¹' assemblyLocalImage V z s.O =
      {p : HaarAngularDomain D | haarUnitary p ∈ s.chart.target ∧
        assemblyRayOfAngular s p ∈
          (spectralRaySelfChartAt V (sortedRayPoint_chart z)).source} := by
  ext p
  constructor
  · rintro ⟨q, hq, hpoint⟩
    have hqevent : q ∈ lebesgueOrbitEvent (sortedRayPoint z) := hq.1.2
    let p₀ := assemblyAngularOfRay V z hqevent
    have hp₀ : haarSpectralPoint p₀ = lebesgueOrbitPoint V q := by
      rw [lebesgueOrbitPoint_of_mem_event V hqevent]
      apply Subtype.ext
      change hermitianCoordsOfMatrix (haarSpectralMatrix p₀) = spectralRayMap V q
      rw [haarSpectralMatrix_assemblyAngularOfRay V z hqevent, spectralRayMap]
    have hpp₀ : haarSpectralPoint p = haarSpectralPoint p₀ := hpoint.symm.trans hp₀.symm
    obtain ⟨ht, hy, r, hr⟩ := haarAngular_unique hpp₀
    change haarUnitary p = V * spectralRayUnitary q * diagonalPhaseMatrix r at hr
    let x : OffDiagonalCoords (D + 1) × DiagonalPhase (D + 1) :=
      (rayOffdiagPart q, 1)
    have hx : x ∈ s.chart.source := by
      rw [s.source]
      exact ⟨hq.2, Set.mem_univ _⟩
    have hchart : s.chart x = V * spectralRayUnitary q := by
      rw [s.forward x hx]
      simp only [x, diagonalPhaseMatrix_one_canonical, mul_one]
      rw [spectralRayUnitary_offdiagRayPoint (rayOffdiagPart q) (rayY q) (rayT q),
        offdiagRayPoint_rayOffdiagPart]
    have hU₀ : V * spectralRayUnitary q ∈ s.chart.target := by
      rw [← hchart]
      exact s.chart.mapsTo hx
    have hU : haarUnitary p ∈ s.chart.target := by
      rw [hr]
      exact assemblySection_target_phase s hU₀ r
    refine ⟨hU, ?_⟩
    have hxinv : s.chart.symm (V * spectralRayUnitary q) = x := by
      rw [← hchart]
      exact s.chart.left_inv hx
    have hA : (s.chart.symm (haarUnitary p)).1 = rayOffdiagPart q := by
      rw [hr, assemblySection_symm_fst_phase s hU₀ r, hxinv]
    have hray : assemblyRayOfAngular s p = q := by
      unfold assemblyRayOfAngular
      change offdiagRayPoint (s.chart.symm (haarUnitary p)).1
        (haarSpectrum p).1 (haarTrace p).1 = q
      rw [hA, show (haarSpectrum p).1 = rayY q from hy,
        show (haarTrace p).1 = rayT q from ht]
      exact offdiagRayPoint_rayOffdiagPart q
    rw [hray]
    exact hq.1.1
  · rintro ⟨hU, hsource⟩
    let q := assemblyRayOfAngular s p
    have hx : s.chart.symm (haarUnitary p) ∈ s.chart.source := s.chart.symm.mapsTo hU
    have hO : (s.chart.symm (haarUnitary p)).1 ∈ s.O := by
      rw [s.source] at hx
      exact hx.1
    have hpos : q ∈ orbitRayPositiveSet := by
      exact ⟨haarSimplexComplete_pos p, (haarTrace p).2⟩
    have hqevent : q ∈ lebesgueOrbitEvent (sortedRayPoint z) :=
      mem_sortedRayEvent z (s.det_ne _ hO) (haarSpectrum p).2.2 hpos
    refine ⟨q, ⟨⟨hsource, hqevent⟩, hO⟩, ?_⟩
    exact (haarSpectralPoint_assemblySection s p hU z hqevent).symm

private theorem assemblySection_preimage_eq_target_inter {D : ℕ}
    {V : MatrixUnitary (D + 1)} (s : AssemblySection V) (z : SortedRayParameter D) :
    haarSpectralPoint ⁻¹' assemblyLocalImage V z s.O =
      (assemblyRayOfAngular s ⁻¹' assemblyLocalSource V z s.O) ∩
        (s.chart.target ×ˢ (Set.univ : Set (SortedRayParameter D))) := by
  rw [assemblySection_preimage]
  ext p
  constructor
  · rintro ⟨hU, hsource⟩
    have hx : s.chart.symm (haarUnitary p) ∈ s.chart.source := s.chart.symm.mapsTo hU
    have hO : (s.chart.symm (haarUnitary p)).1 ∈ s.O := by
      rw [s.source] at hx
      exact hx.1
    have hpos : assemblyRayOfAngular s p ∈ orbitRayPositiveSet := by
      exact ⟨haarSimplexComplete_pos p, (haarTrace p).2⟩
    have hqevent : assemblyRayOfAngular s p ∈ lebesgueOrbitEvent (sortedRayPoint z) :=
      mem_sortedRayEvent z (s.det_ne _ hO) (haarSpectrum p).2.2 hpos
    exact ⟨⟨⟨hsource, hqevent⟩, hO⟩, hU, Set.mem_univ _⟩
  · rintro ⟨⟨⟨hsource, hqevent⟩, hO⟩, hU, _⟩
    exact ⟨hU, hsource⟩

private noncomputable def assemblyFinOneLinearIsometry :
    EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).trans
    (LinearEquiv.funUnique (Fin 1) ℝ ℝ)
  norm_map' x := by
    change ‖WithLp.ofLp x 0‖ = ‖x‖
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

private noncomputable def assemblyRayIndexEquiv (D : ℕ) :
    SpectralRayIndex D ≃ OffDiagRealIndex (D + 1) ⊕ (Fin D ⊕ Fin 1) :=
  Equiv.sumCongr (Equiv.refl _)
    ((finSuccEquivLast (n := D)).symm.trans finSumFinEquiv.symm)

private noncomputable def assemblyRayCoordinateIsometry (D : ℕ) :
    SpectralRayDomain D ≃ₗᵢ[ℝ]
      WithLp 2 (OffDiagonalCoords (D + 1) ×
        WithLp 2 (EuclideanSpace ℝ (Fin D) × ℝ)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (assemblyRayIndexEquiv D)).trans <|
    (PiLp.sumPiLpEquivProdLpPiLp 2
      (fun _ : OffDiagRealIndex (D + 1) ⊕ (Fin D ⊕ Fin 1) => ℝ)).trans <|
    (LinearIsometryEquiv.withLpProdCongr 2
      (LinearIsometryEquiv.refl ℝ (OffDiagonalCoords (D + 1)))
      (PiLp.sumPiLpEquivProdLpPiLp 2
        (fun _ : Fin D ⊕ Fin 1 => ℝ))).trans <|
    LinearIsometryEquiv.withLpProdCongr 2
      (LinearIsometryEquiv.refl ℝ (OffDiagonalCoords (D + 1)))
      (LinearIsometryEquiv.withLpProdCongr 2
        (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin D)))
        assemblyFinOneLinearIsometry)

private theorem assemblyRayCoordinateIsometry_off {D : ℕ} (q : SpectralRayDomain D) :
    (assemblyRayCoordinateIsometry D q).ofLp.1 = rayOffdiagPart q := by
  rfl

private theorem assemblyRayCoordinateIsometry_y {D : ℕ} (q : SpectralRayDomain D) :
    (assemblyRayCoordinateIsometry D q).ofLp.2.ofLp.1 = rayY q := by
  funext j
  change q (Sum.inr (finSuccEquivLast (Fin.castAdd 1 j))) = q (Sum.inr (some j))
  rw [show Fin.castAdd 1 j = j.castSucc from rfl, finSuccEquivLast_castSucc]

private theorem assemblyRayCoordinateIsometry_t {D : ℕ} (q : SpectralRayDomain D) :
    (assemblyRayCoordinateIsometry D q).ofLp.2.ofLp.2 = rayT q := by
  change q (Sum.inr (finSuccEquivLast (Fin.natAdd D 0))) = q (Sum.inr none)
  rw [show Fin.natAdd D 0 = Fin.last D from by apply Fin.ext; rfl,
    finSuccEquivLast_last]

private theorem assemblyRayCoordinateIsometry_symm {D : ℕ}
    (A : OffDiagonalCoords (D + 1)) (y : Fin D → ℝ) (t : ℝ) :
    (assemblyRayCoordinateIsometry D).symm
        (WithLp.toLp 2 (A, WithLp.toLp 2 (WithLp.toLp 2 y, t))) =
      offdiagRayPoint A y t := by
  apply (assemblyRayCoordinateIsometry D).injective
  rw [(assemblyRayCoordinateIsometry D).apply_symm_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact (show (assemblyRayCoordinateIsometry D (offdiagRayPoint A y t)).ofLp.1 = A
      from rfl)
  · apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply WithLp.ofLp_injective 2
      funext j
      change y j = offdiagRayPoint A y t (Sum.inr (finSuccEquivLast (Fin.castAdd 1 j)))
      rw [show Fin.castAdd 1 j = j.castSucc from rfl, finSuccEquivLast_castSucc]
      rfl
    · change t = offdiagRayPoint A y t (Sum.inr (finSuccEquivLast (Fin.natAdd D 0)))
      rw [show Fin.natAdd D 0 = Fin.last D from by apply Fin.ext; rfl,
        finSuccEquivLast_last]
      rfl

private theorem measurePreserving_rayAmbientCoordinates (D : ℕ) : MeasurePreserving
    (fun q : SpectralRayDomain D => (rayOffdiagPart q, rayY q, rayT q))
    volume ((volume : Measure (OffDiagonalCoords (D + 1))).prod
      ((volume : Measure (Fin D → ℝ)).prod (volume : Measure ℝ))) := by
  let h1 := (assemblyRayCoordinateIsometry D).measurePreserving
  let h2 := WithLp.volume_preserving_ofLp (OffDiagonalCoords (D + 1))
    (WithLp 2 (EuclideanSpace ℝ (Fin D) × ℝ))
  let h3 := (MeasurePreserving.id (volume : Measure (OffDiagonalCoords (D + 1)))).prod
    (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin D)) ℝ)
  let h4 := (MeasurePreserving.id (volume : Measure (OffDiagonalCoords (D + 1)))).prod
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin D)).prod
      (MeasurePreserving.id (volume : Measure ℝ)))
  have h := h4.comp (h3.comp (h2.comp h1))
  convert h using 1
  funext q
  dsimp only [Function.comp_def, Prod.map, id_eq]
  apply Prod.ext
  · exact (assemblyRayCoordinateIsometry_off q).symm
  · apply Prod.ext
    · change rayY q = WithLp.ofLp ((assemblyRayCoordinateIsometry D q).ofLp.2.ofLp.1)
      rw [assemblyRayCoordinateIsometry_y]
    · exact (assemblyRayCoordinateIsometry_t q).symm

private noncomputable def spectralRayAmbientMeasurableEquiv (D : ℕ) :
    SpectralRayDomain D ≃ᵐ
      OffDiagonalCoords (D + 1) × ((Fin D → ℝ) × ℝ) where
  toFun q := (rayOffdiagPart q, rayY q, rayT q)
  invFun p := offdiagRayPoint p.1 p.2.1 p.2.2
  left_inv q := offdiagRayPoint_rayOffdiagPart q
  right_inv p := by
    rcases p with ⟨A, y, t⟩
    apply Prod.ext
    · exact rayOffdiagPart_offdiagRayPoint A y t
    · apply Prod.ext
      · funext j
        exact offdiagRayPoint_y A y t j
      · exact offdiagRayPoint_t A y t
  measurable_toFun := (measurePreserving_rayAmbientCoordinates D).measurable
  measurable_invFun := by
    change Measurable (fun p : OffDiagonalCoords (D + 1) × ((Fin D → ℝ) × ℝ) =>
      offdiagRayPoint p.1 p.2.1 p.2.2)
    let f : OffDiagonalCoords (D + 1) × ((Fin D → ℝ) × ℝ) →
        WithLp 2 (OffDiagonalCoords (D + 1) ×
          WithLp 2 (EuclideanSpace ℝ (Fin D) × ℝ)) := fun p =>
      (MeasurableEquiv.toLp 2 _) (p.1, (MeasurableEquiv.toLp 2 _)
        ((MeasurableEquiv.toLp 2 _) p.2.1, p.2.2))
    have hf : Measurable f := by
      apply (MeasurableEquiv.toLp 2 _).measurable.comp
      exact measurable_fst.prodMk ((MeasurableEquiv.toLp 2 _).measurable.comp
        (((MeasurableEquiv.toLp 2 _).measurable.comp
          (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))
    simpa only [f, Function.comp_def, MeasurableEquiv.toLp_apply,
      assemblyRayCoordinateIsometry_symm] using
      (assemblyRayCoordinateIsometry D).symm.continuous.measurable.comp hf

private theorem measurePreserving_spectralRayAmbientMeasurableEquiv (D : ℕ) :
    MeasurePreserving (spectralRayAmbientMeasurableEquiv D)
      volume ((volume : Measure (OffDiagonalCoords (D + 1))).prod
        ((volume : Measure (Fin D → ℝ)).prod (volume : Measure ℝ))) :=
  measurePreserving_rayAmbientCoordinates D

private theorem map_withDensity_comp_of_measurableEmbedding {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {f : α → β}
    (hf : MeasurableEmbedding f) (μ : Measure α) {g : β → ℝ≥0∞}
    (hg : Measurable g) :
    Measure.map f (μ.withDensity (g ∘ f)) = (Measure.map f μ).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf.measurable hs, withDensity_apply _ (hf.measurable hs),
    withDensity_apply _ hs, setLIntegral_map hs hg hf.measurable]
  rfl

private theorem map_restrict_image_of_measurableEmbedding {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {f : α → β}
    (hf : MeasurableEmbedding f) (μ : Measure α) (s : Set α) :
    Measure.map f (μ.restrict s) = (Measure.map f μ).restrict (f '' s) := by
  rw [hf.restrict_map μ (f '' s), Set.preimage_image_eq _ hf.injective]

private noncomputable def assemblySpectrumRadialMeasure (D : ℕ) :
    Measure (SortedRayParameter D) :=
  (openSimplexSpectrumMeasure D).prod positiveRadialVolume

private theorem assemblySection_product_marginal {D : ℕ} {V : MatrixUnitary (D + 1)}
    (s : AssemblySection V) :
    Measure.map (Prod.map (Prod.fst ∘ s.chart.symm) id)
        (((unitaryHaar (D + 1)).restrict s.chart.target).prod
          (assemblySpectrumRadialMeasure D)) =
      assemblySectionScalar D •
        ((((volume : Measure (OffDiagonalCoords (D + 1))).restrict s.O).withDensity
          (fun A => ENNReal.ofReal |(offdiagDexpT A).det|)).prod
            (assemblySpectrumRadialMeasure D)) := by
  have ha : AEMeasurable (Prod.fst ∘ s.chart.symm)
      ((unitaryHaar (D + 1)).restrict s.chart.target) :=
    measurable_fst.comp_aemeasurable
      (s.chart.symm.continuousOn.aemeasurable s.chart.open_target.measurableSet)
  let _ : SFinite (assemblySpectrumRadialMeasure D) := by
    unfold assemblySpectrumRadialMeasure
    infer_instance
  rw [← Measure.map_prod_map_of_aemeasurable
    ((unitaryHaar (D + 1)).restrict s.chart.target)
    (assemblySpectrumRadialMeasure D) ha measurable_id.aemeasurable]
  simp only [Measure.map_id, s.marginal, Measure.prod_smul_left]

private noncomputable def assemblyCoordinateBaseMeasure {D : ℕ}
    {V : MatrixUnitary (D + 1)} (s : AssemblySection V) :
    Measure (OffDiagonalCoords (D + 1) × SortedRayParameter D) :=
  ((volume : Measure (OffDiagonalCoords (D + 1))).restrict s.O).prod
    (assemblySpectrumRadialMeasure D)

private def assemblySectionCoordinateMap {D : ℕ} {V : MatrixUnitary (D + 1)}
    (s : AssemblySection V) : HaarAngularDomain D →
      OffDiagonalCoords (D + 1) × SortedRayParameter D :=
  fun p => ((Prod.fst ∘ s.chart.symm) p.1, p.2)

private noncomputable def assemblySectionAngularMeasure {D : ℕ}
    {V : MatrixUnitary (D + 1)} (s : AssemblySection V) : Measure (HaarAngularDomain D) :=
  ((unitaryHaar (D + 1)).restrict s.chart.target).prod (assemblySpectrumRadialMeasure D)

private noncomputable def assemblyWeightedCoordinateMeasure {D : ℕ}
    {V : MatrixUnitary (D + 1)} (s : AssemblySection V) :
    Measure (OffDiagonalCoords (D + 1) × SortedRayParameter D) :=
  (assemblyCoordinateBaseMeasure s).withDensity
    (fun p : OffDiagonalCoords (D + 1) × SortedRayParameter D =>
      ENNReal.ofReal |(offdiagDexpT p.1).det|)

private theorem assemblyWeightedCoordinateMeasure_eq_prod {D : ℕ}
    {V : MatrixUnitary (D + 1)} (s : AssemblySection V) :
    (((volume : Measure (OffDiagonalCoords (D + 1))).restrict s.O).withDensity
      (fun A => ENNReal.ofReal |(offdiagDexpT A).det|)).prod
        (assemblySpectrumRadialMeasure D) = assemblyWeightedCoordinateMeasure s := by
  unfold assemblyWeightedCoordinateMeasure assemblyCoordinateBaseMeasure
  have hw : Measurable (fun A : OffDiagonalCoords (D + 1) =>
      ENNReal.ofReal |(offdiagDexpT A).det|) := measurable_canonicalWeight
  let _ : SFinite (assemblySpectrumRadialMeasure D) := by
    unfold assemblySpectrumRadialMeasure
    infer_instance
  rw [prod_withDensity_left hw]

private theorem assemblySectionAngularMeasure_restrict_preimage {D : ℕ}
    {V : MatrixUnitary (D + 1)} (s : AssemblySection V) (z : SortedRayParameter D) :
    (assemblySectionAngularMeasure s).restrict
        (assemblyRayOfAngular s ⁻¹' assemblyLocalSource V z s.O) =
      (haarAngularMeasure D).restrict (haarSpectralPoint ⁻¹' assemblyLocalImage V z s.O) := by
  let T := s.chart.target ×ˢ (Set.univ : Set (SortedRayParameter D))
  have hlocal : assemblySectionAngularMeasure s = (haarAngularMeasure D).restrict T := by
    let _ : SFinite (assemblySpectrumRadialMeasure D) := by
      unfold assemblySpectrumRadialMeasure
      infer_instance
    unfold assemblySectionAngularMeasure haarAngularMeasure
    calc
      ((unitaryHaar (D + 1)).restrict s.chart.target).prod
          (assemblySpectrumRadialMeasure D) =
          ((unitaryHaar (D + 1)).restrict s.chart.target).prod
            ((assemblySpectrumRadialMeasure D).restrict Set.univ) := by rw [Measure.restrict_univ]
      _ = ((unitaryHaar (D + 1)).prod (assemblySpectrumRadialMeasure D)).restrict T :=
        Measure.prod_restrict _ _
  have hpre := assemblySection_preimage_eq_target_inter s z
  rw [hlocal, Measure.restrict_restrict'
    (s.chart.open_target.measurableSet.prod MeasurableSet.univ), hpre]

private def assemblySpectrumRadialMap {D : ℕ} (z : SortedRayParameter D) :
    (Fin D → ℝ) × ℝ :=
  (z.1.1, z.2.1)

private def assemblyCoordinateInclusion {D : ℕ} :
    OffDiagonalCoords (D + 1) × SortedRayParameter D →
      OffDiagonalCoords (D + 1) × ((Fin D → ℝ) × ℝ) :=
  Prod.map id assemblySpectrumRadialMap

private def assemblyRayFromSectionCoordinates {D : ℕ} :
    OffDiagonalCoords (D + 1) × SortedRayParameter D → SpectralRayDomain D :=
  fun p => offdiagRayPoint p.1 p.2.1.1 p.2.2.1

private theorem measurableEmbedding_assemblyCoordinateInclusion (D : ℕ) :
    MeasurableEmbedding (assemblyCoordinateInclusion (D := D)) := by
  have hz : MeasurableEmbedding (assemblySpectrumRadialMap (D := D)) := by
    change MeasurableEmbedding (Prod.map
      (Subtype.val : OpenSimplexSpectrum D → Fin D → ℝ)
      (Subtype.val : Set.Ioi (0 : ℝ) → ℝ))
    exact (MeasurableEmbedding.subtype_coe (measurableSet_openSimplexSpectrum D)).prodMap
      (MeasurableEmbedding.subtype_coe measurableSet_Ioi)
  exact MeasurableEmbedding.id.prodMap hz

private theorem measurableEmbedding_assemblyRayFromSectionCoordinates (D : ℕ) :
    MeasurableEmbedding (assemblyRayFromSectionCoordinates (D := D)) := by
  have hi := measurableEmbedding_assemblyCoordinateInclusion D
  have hR := (spectralRayAmbientMeasurableEquiv D).symm.measurableEmbedding.comp hi
  have heq : (spectralRayAmbientMeasurableEquiv D).symm ∘
      assemblyCoordinateInclusion = assemblyRayFromSectionCoordinates (D := D) := by
    funext p
    rfl
  rw [← heq]
  exact hR

private theorem map_assemblyCoordinateInclusion {D : ℕ} {V : MatrixUnitary (D + 1)}
    (s : AssemblySection V) :
    Measure.map assemblyCoordinateInclusion (assemblyCoordinateBaseMeasure s) =
      (((volume : Measure (OffDiagonalCoords (D + 1))).prod
        ((volume : Measure (Fin D → ℝ)).prod (volume : Measure ℝ))).restrict
          (s.O ×ˢ ({y : Fin D → ℝ |
            y ∈ simplexOpenChart D ∧ StrictAnti (simplexComplete y)} ×ˢ Set.Ioi 0))) := by
  have hzmeas : Measurable (assemblySpectrumRadialMap (D := D)) := by
    change Measurable (Prod.map (Subtype.val : OpenSimplexSpectrum D → Fin D → ℝ)
      (Subtype.val : Set.Ioi (0 : ℝ) → ℝ))
    exact measurable_subtype_coe.prodMap measurable_subtype_coe
  let _ : SFinite (assemblySpectrumRadialMeasure D) := by
    unfold assemblySpectrumRadialMeasure
    infer_instance
  have hz : Measure.map assemblySpectrumRadialMap (assemblySpectrumRadialMeasure D) =
      ((volume : Measure (Fin D → ℝ)).restrict
          {y : Fin D → ℝ | y ∈ simplexOpenChart D ∧ StrictAnti (simplexComplete y)}).prod
        ((volume : Measure ℝ).restrict (Set.Ioi 0)) := by
    unfold assemblySpectrumRadialMeasure assemblySpectrumRadialMap
    change Measure.map (Prod.map (Subtype.val : OpenSimplexSpectrum D → Fin D → ℝ)
      (Subtype.val : Set.Ioi (0 : ℝ) → ℝ))
      ((openSimplexSpectrumMeasure D).prod positiveRadialVolume) = _
    rw [← Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe,
      openSimplexSpectrumMeasure_map_subtype_coe, positiveRadialVolume_map_subtype_coe]
  change Measure.map (Prod.map id assemblySpectrumRadialMap)
    (((volume : Measure (OffDiagonalCoords (D + 1))).restrict s.O).prod
      (assemblySpectrumRadialMeasure D)) = _
  rw [← Measure.map_prod_map _ _ measurable_id hzmeas]
  simp only [Measure.map_id, hz, Measure.prod_restrict]

private theorem map_assemblyLocalSource_volume {D : ℕ} {V : MatrixUnitary (D + 1)}
    (s : AssemblySection V) (z : SortedRayParameter D) :
    Measure.map assemblyRayFromSectionCoordinates
      ((assemblyCoordinateBaseMeasure s).restrict
        (assemblyRayFromSectionCoordinates ⁻¹' assemblyLocalSource V z s.O)) =
      volume.restrict (assemblyLocalSource V z s.O) := by
  let ι := assemblyCoordinateInclusion (D := D)
  let f := assemblyRayFromSectionCoordinates (D := D)
  let R := (spectralRayAmbientMeasurableEquiv D).symm
  let ν := (volume : Measure (OffDiagonalCoords (D + 1))).prod
    ((volume : Measure (Fin D → ℝ)).prod (volume : Measure ℝ))
  let S := s.O ×ˢ ({y : Fin D → ℝ |
    y ∈ simplexOpenChart D ∧ StrictAnti (simplexComplete y)} ×ˢ Set.Ioi (0 : ℝ))
  let B := assemblyLocalSource V z s.O
  let μ := assemblyCoordinateBaseMeasure s
  have hbase : Measure.map ι μ = ν.restrict S := map_assemblyCoordinateInclusion s
  have hRmap : Measure.map R ν = volume :=
    (measurePreserving_spectralRayAmbientMeasurableEquiv D).symm.map_eq
  have hsub : f '' (f ⁻¹' B) ⊆ R '' S := by
    rintro x ⟨p, hp, rfl⟩
    refine ⟨ι p, ?_, rfl⟩
    have hpO : p.1 ∈ s.O := hp.2
    exact ⟨hpO, p.2.1.2, p.2.2.2⟩
  have himage : f '' (f ⁻¹' B) = B := by
    apply Set.Subset.antisymm
    · rintro x ⟨p, hp, rfl⟩
      exact hp
    · intro q hq
      let p : OffDiagonalCoords (D + 1) × SortedRayParameter D :=
        (rayOffdiagPart q, assemblySpectrumOfRay z hq.1.2, ⟨rayT q, hq.1.2.2.2⟩)
      have hfp : f p = q := offdiagRayPoint_rayOffdiagPart q
      refine ⟨p, ?_, hfp⟩
      change f p ∈ B
      rw [hfp]
      exact hq
  calc
    Measure.map f (μ.restrict (f ⁻¹' B)) =
        (Measure.map f μ).restrict (f '' (f ⁻¹' B)) :=
      map_restrict_image_of_measurableEmbedding
        (measurableEmbedding_assemblyRayFromSectionCoordinates D) μ (f ⁻¹' B)
    _ = (Measure.map R (Measure.map ι μ)).restrict (f '' (f ⁻¹' B)) := by
      rw [Measure.map_map R.measurable
        (measurableEmbedding_assemblyCoordinateInclusion D).measurable]
      rfl
    _ = (Measure.map R (ν.restrict S)).restrict (f '' (f ⁻¹' B)) := by rw [hbase]
    _ = ((Measure.map R ν).restrict (R '' S)).restrict (f '' (f ⁻¹' B)) := by
      rw [map_restrict_image_of_measurableEmbedding R.measurableEmbedding]
    _ = (volume.restrict (R '' S)).restrict (f '' (f ⁻¹' B)) := by rw [hRmap]
    _ = volume.restrict (f '' (f ⁻¹' B)) := Measure.restrict_restrict_of_subset hsub
    _ = volume.restrict B := by rw [himage]

private theorem continuous_rayOffdiagPart_assembly {D : ℕ} :
    Continuous (rayOffdiagPart (D := D)) := by
  unfold rayOffdiagPart
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro p
  exact PiLp.continuous_apply 2 _ (Sum.inl p)

private theorem measurable_lebesgueOrbitSourceWeight_assembly {D : ℕ} :
    Measurable (lebesgueOrbitSourceWeight (D := D)) := by
  apply Measurable.ennreal_ofReal
  exact (ContinuousLinearMap.continuous_det.comp
    (continuous_offdiagDexpT.comp continuous_rayOffdiagPart_assembly)).abs.measurable

private theorem map_assemblyLocalSource {D : ℕ} {V : MatrixUnitary (D + 1)}
    (s : AssemblySection V) (z : SortedRayParameter D) :
    Measure.map assemblyRayFromSectionCoordinates
      (((assemblyCoordinateBaseMeasure s).withDensity
        (fun p : OffDiagonalCoords (D + 1) × SortedRayParameter D =>
          ENNReal.ofReal |(offdiagDexpT p.1).det|)).restrict
        (assemblyRayFromSectionCoordinates ⁻¹' assemblyLocalSource V z s.O)) =
      (volume.restrict (assemblyLocalSource V z s.O)).withDensity
        lebesgueOrbitSourceWeight := by
  let f := assemblyRayFromSectionCoordinates (D := D)
  let μ := assemblyCoordinateBaseMeasure s
  let B := assemblyLocalSource V z s.O
  let _ : SFinite μ := by
    unfold μ assemblyCoordinateBaseMeasure assemblySpectrumRadialMeasure
    infer_instance
  change Measure.map f ((μ.withDensity (lebesgueOrbitSourceWeight ∘ f)).restrict
    (f ⁻¹' B)) = _
  rw [restrict_withDensity' (f ⁻¹' B) (lebesgueOrbitSourceWeight ∘ f),
    map_withDensity_comp_of_measurableEmbedding
      (measurableEmbedding_assemblyRayFromSectionCoordinates D) (μ.restrict (f ⁻¹' B))
      measurable_lebesgueOrbitSourceWeight_assembly,
    map_assemblyLocalSource_volume s z]

private theorem isOpen_assemblyLocalSource {D : ℕ} (V : MatrixUnitary (D + 1))
    (z : SortedRayParameter D) {O : Set (OffDiagonalCoords (D + 1))}
    (hO : IsOpen O) : IsOpen (assemblyLocalSource V z O) := by
  exact (((spectralRaySelfChartAt V (sortedRayPoint_chart z)).open_source.inter
    (isOpen_lebesgueOrbitEvent (sortedRayPoint z))).inter
      (hO.preimage continuous_rayOffdiagPart_assembly))

private theorem isOpen_assemblyLocalImage {D : ℕ} {V : MatrixUnitary (D + 1)}
    (s : AssemblySection V) (z : SortedRayParameter D) :
    IsOpen (assemblyLocalImage V z s.O) := by
  apply isOpen_lebesgueOrbitPoint_image V (sortedRayPoint_chart z)
    (isOpen_assemblyLocalSource V z s.open_O)
  · exact Set.inter_subset_left.trans Set.inter_subset_left
  · exact Set.inter_subset_left.trans Set.inter_subset_right

private theorem assemblySection_restricted_marginal {D : ℕ}
    {V : MatrixUnitary (D + 1)} (s : AssemblySection V) (z : SortedRayParameter D) :
    Measure.map (assemblySectionCoordinateMap s)
        ((assemblySectionAngularMeasure s).restrict
          (assemblyRayOfAngular s ⁻¹' assemblyLocalSource V z s.O)) =
      assemblySectionScalar D • (assemblyWeightedCoordinateMeasure s).restrict
        (assemblyRayFromSectionCoordinates ⁻¹' assemblyLocalSource V z s.O) := by
  have hprod := assemblySection_product_marginal s
  rw [assemblyWeightedCoordinateMeasure_eq_prod] at hprod
  change Measure.map (assemblySectionCoordinateMap s)
    ((assemblySectionAngularMeasure s)) = _ at hprod
  have ha : AEMeasurable (Prod.fst ∘ s.chart.symm)
      ((unitaryHaar (D + 1)).restrict s.chart.target) :=
    measurable_fst.comp_aemeasurable
      (s.chart.symm.continuousOn.aemeasurable s.chart.open_target.measurableSet)
  have hΘ : AEMeasurable (assemblySectionCoordinateMap s)
      (assemblySectionAngularMeasure s) := by
    change AEMeasurable (Prod.map (Prod.fst ∘ s.chart.symm) id)
      (((unitaryHaar (D + 1)).restrict s.chart.target).prod
        (assemblySpectrumRadialMeasure D))
    exact ha.prodMap measurable_id.aemeasurable
  have hB : MeasurableSet (assemblyRayFromSectionCoordinates ⁻¹'
      assemblyLocalSource V z s.O) :=
    (isOpen_assemblyLocalSource V z s.open_O).measurableSet.preimage
      (measurableEmbedding_assemblyRayFromSectionCoordinates D).measurable
  have hrestricted := congrArg
    (fun μ : Measure (OffDiagonalCoords (D + 1) × SortedRayParameter D) =>
      μ.restrict (assemblyRayFromSectionCoordinates ⁻¹' assemblyLocalSource V z s.O))
    hprod
  rw [Measure.restrict_map_of_aemeasurable hΘ hB, Measure.restrict_smul] at hrestricted
  exact hrestricted

private theorem assemblySection_haarAngular_restrict {D : ℕ}
    {V : MatrixUnitary (D + 1)} (s : AssemblySection V) (z : SortedRayParameter D) :
    (Measure.map haarSpectralPoint (haarAngularMeasure D)).restrict
        (assemblyLocalImage V z s.O) =
      assemblySectionScalar D •
        Measure.map (lebesgueOrbitPoint V)
          ((volume.restrict (assemblyLocalSource V z s.O)).withDensity
            lebesgueOrbitSourceWeight) := by
  let Θ := assemblySectionCoordinateMap s
  let f := assemblyRayFromSectionCoordinates (D := D)
  let F := lebesgueOrbitPoint V
  let P := haarSpectralPoint ⁻¹' assemblyLocalImage V z s.O
  have hlocal := assemblySectionAngularMeasure_restrict_preimage s z
  have hrestricted := assemblySection_restricted_marginal s z
  rw [hlocal] at hrestricted
  have ha : AEMeasurable (Prod.fst ∘ s.chart.symm)
      ((unitaryHaar (D + 1)).restrict s.chart.target) :=
    measurable_fst.comp_aemeasurable
      (s.chart.symm.continuousOn.aemeasurable s.chart.open_target.measurableSet)
  have hΘ : AEMeasurable Θ (assemblySectionAngularMeasure s) := by
    change AEMeasurable (Prod.map (Prod.fst ∘ s.chart.symm) id)
      (((unitaryHaar (D + 1)).restrict s.chart.target).prod
        (assemblySpectrumRadialMeasure D))
    exact ha.prodMap measurable_id.aemeasurable
  have hΘP : AEMeasurable Θ ((haarAngularMeasure D).restrict P) := by
    rw [← hlocal]
    exact hΘ.mono_measure Measure.restrict_le_self
  have hmap := congrArg
    (fun μ : Measure (OffDiagonalCoords (D + 1) × SortedRayParameter D) =>
      Measure.map (F ∘ f) μ) hrestricted
  have hF : Measurable F := measurable_lebesgueOrbitPoint V
  have hf : Measurable f := (measurableEmbedding_assemblyRayFromSectionCoordinates D).measurable
  unfold assemblyWeightedCoordinateMeasure at hmap
  rw [(hF.comp hf).aemeasurable.map_map_of_aemeasurable hΘP,
    Measure.map_smul (assemblySectionScalar D) (hF.comp hf).aemeasurable,
    ← Measure.map_map hF hf, map_assemblyLocalSource s z] at hmap
  have hP : MeasurableSet P :=
    (isOpen_assemblyLocalImage s z).measurableSet.preimage measurable_haarSpectralPoint
  have hcongr : ((F ∘ f) ∘ Θ) =ᵐ[(haarAngularMeasure D).restrict P]
      haarSpectralPoint := by
    filter_upwards [ae_restrict_mem hP] with p hp
    change p ∈ haarSpectralPoint ⁻¹' assemblyLocalImage V z s.O at hp
    rw [assemblySection_preimage_eq_target_inter] at hp
    exact (haarSpectralPoint_assemblySection s p hp.2.1 z hp.1.1.2).symm
  have hleft : Measure.map ((F ∘ f) ∘ Θ) ((haarAngularMeasure D).restrict P) =
      Measure.map haarSpectralPoint ((haarAngularMeasure D).restrict P) :=
    Measure.map_congr hcongr
  rw [hleft] at hmap
  exact (Measure.restrict_map measurable_haarSpectralPoint
    (isOpen_assemblyLocalImage s z).measurableSet).trans hmap

private theorem assemblySection_positiveHermitian_restrict {D : ℕ}
    {V : MatrixUnitary (D + 1)} (s : AssemblySection V) (z : SortedRayParameter D) :
    (positiveHermitianVolume (D + 1)).restrict (assemblyLocalImage V z s.O) =
      (lebesgueOrbitScalar D * (assemblySectionScalar D)⁻¹) •
        ((Measure.map haarSpectralPoint (haarAngularMeasure D)).withDensity
          lebesgueOrbitTargetDensity).restrict (assemblyLocalImage V z s.O) := by
  let ν := Measure.map haarSpectralPoint (haarAngularMeasure D)
  let F := lebesgueOrbitPoint V
  let B := assemblyLocalSource V z s.O
  let K := assemblySectionScalar D
  have hK0 : K ≠ 0 := (assemblySectionScalar_pos D).ne'
  have hKtop : K ≠ ∞ := (assemblySectionScalar_lt_top D).ne
  have hν := assemblySection_haarAngular_restrict s z
  change (ν.restrict (assemblyLocalImage V z s.O)) =
    K • Measure.map F ((volume.restrict B).withDensity lebesgueOrbitSourceWeight) at hν
  have hsource : Measure.map F ((volume.restrict B).withDensity lebesgueOrbitSourceWeight) =
      K⁻¹ • ν.restrict (assemblyLocalImage V z s.O) := by
    calc
      Measure.map F ((volume.restrict B).withDensity lebesgueOrbitSourceWeight) =
          (K⁻¹ * K) • Measure.map F
            ((volume.restrict B).withDensity lebesgueOrbitSourceWeight) := by
        rw [ENNReal.inv_mul_cancel hK0 hKtop, one_smul]
      _ = K⁻¹ • (K • Measure.map F
          ((volume.restrict B).withDensity lebesgueOrbitSourceWeight)) := by rw [smul_smul]
      _ = K⁻¹ • ν.restrict (assemblyLocalImage V z s.O) := by rw [← hν]
  have htrim := restrictedLebesgueOrbit_eq_on V (sortedRayPoint z) (sortedRayPoint_chart z)
    (isOpen_assemblyLocalSource V z s.open_O)
    (Set.inter_subset_left.trans Set.inter_subset_left)
    (Set.inter_subset_left.trans Set.inter_subset_right)
  change (positiveHermitianVolume (D + 1)).restrict (assemblyLocalImage V z s.O) =
    (lebesgueOrbitScalar D * K⁻¹) • (ν.withDensity lebesgueOrbitTargetDensity).restrict
      (assemblyLocalImage V z s.O)
  calc
    (positiveHermitianVolume (D + 1)).restrict (assemblyLocalImage V z s.O) =
        lebesgueOrbitScalar D • (Measure.map F
          ((volume.restrict B).withDensity lebesgueOrbitSourceWeight)).withDensity
            lebesgueOrbitTargetDensity := htrim
    _ = lebesgueOrbitScalar D •
        (K⁻¹ • ν.restrict (assemblyLocalImage V z s.O)).withDensity
          lebesgueOrbitTargetDensity := by rw [hsource]
    _ = lebesgueOrbitScalar D • K⁻¹ •
        (ν.restrict (assemblyLocalImage V z s.O)).withDensity lebesgueOrbitTargetDensity := by
      rw [withDensity_smul_measure]
    _ = (lebesgueOrbitScalar D * K⁻¹) •
        (ν.restrict (assemblyLocalImage V z s.O)).withDensity lebesgueOrbitTargetDensity := by
      rw [smul_smul]
    _ = (lebesgueOrbitScalar D * K⁻¹) •
        (ν.withDensity lebesgueOrbitTargetDensity).restrict (assemblyLocalImage V z s.O) := by
      rw [restrict_withDensity (isOpen_assemblyLocalImage s z).measurableSet]

private theorem assemblyGlobalScalar_pos (D : ℕ) :
    0 < lebesgueOrbitScalar D * (assemblySectionScalar D)⁻¹ :=
  ENNReal.mul_pos (lebesgueOrbitScalar_pos D).ne'
    (ENNReal.inv_ne_zero.mpr (assemblySectionScalar_lt_top D).ne)

private theorem assemblyGlobalScalar_lt_top (D : ℕ) :
    lebesgueOrbitScalar D * (assemblySectionScalar D)⁻¹ < ∞ :=
  ENNReal.mul_lt_top (lebesgueOrbitScalar_lt_top D)
    (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr (assemblySectionScalar_pos D).ne'))

private noncomputable def oneHermitianCoord : HermitianCoords 1 :=
  hermitianCoordsOfMatrix (1 : CMatrix 1)

private theorem oneHermitianCoord_norm : ‖oneHermitianCoord‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]
  have hsum : (∑ x : HermitianIndex 1, ‖WithLp.ofLp oneHermitianCoord x‖ ^ 2) = 1 := by
    rw [Finset.sum_eq_single (Sum.inl (0 : Fin 1))]
    · simp [oneHermitianCoord, hermitianCoordsOfMatrix]
    · intro b hb hne
      rcases b with i | ⟨ij, b⟩
      · exfalso
        apply hne
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
      · have hij : ¬ ij.1.1 < ij.1.2 := by omega
        exact (hij ij.2).elim
    · intro h
      simp at h
  rw [hsum, Real.sqrt_one]

private theorem hermitianCoordsOfMatrix_smul_one (t : ℝ) :
    hermitianCoordsOfMatrix ((t : ℂ) • (1 : CMatrix 1)) = t • oneHermitianCoord := by
  unfold oneHermitianCoord
  apply WithLp.ofLp_injective 2
  funext q
  rcases q with i | ⟨ij, b⟩
  · simp [hermitianCoordsOfMatrix]
  · by_cases hb : b = 0 <;> simp [hermitianCoordsOfMatrix, hb]

private theorem oneHermitian_smul_isHermitian (t : ℝ) :
    ((t : ℂ) • (1 : CMatrix 1)).IsHermitian := by
  apply Matrix.IsHermitian.smul Matrix.PosDef.one.1
  rw [isSelfAdjoint_iff, RCLike.star_def, Complex.conj_ofReal]

private noncomputable def oneHermitianLinearIsometry : ℝ ≃ₗᵢ[ℝ] HermitianCoords 1 where
  toLinearEquiv :=
    { toFun := fun t => hermitianCoordsOfMatrix ((t : ℂ) • (1 : CMatrix 1))
      invFun := fun q => (matrixOfHermitianCoords q).trace.re
      left_inv := by
        intro t
        change (matrixOfHermitianCoords (hermitianCoordsOfMatrix
          ((t : ℂ) • (1 : CMatrix 1)))).trace.re = t
        rw [matrixOfHermitianCoords_hermitianCoordsOfMatrix _
          (oneHermitian_smul_isHermitian t), Matrix.trace_fin_one]
        simp
      right_inv := by
        intro q
        change hermitianCoordsOfMatrix
          (((matrixOfHermitianCoords q).trace.re : ℂ) • (1 : CMatrix 1)) = q
        have hm : ((matrixOfHermitianCoords q).trace.re : ℂ) • (1 : CMatrix 1) =
            matrixOfHermitianCoords q := by
          ext i j
          fin_cases i
          fin_cases j
          simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
          have hreal := (matrixOfHermitianCoords_isHermitian q).coe_re_apply_self 0
          change ((matrixOfHermitianCoords q).trace.re : ℂ) = matrixOfHermitianCoords q 0 0
          rw [Matrix.trace_fin_one]
          exact hreal
        exact (congrArg hermitianCoordsOfMatrix hm).trans
          (hermitianCoordsOfMatrix_matrixOfHermitianCoords q)
      map_add' := by
        intro x y
        apply WithLp.ofLp_injective 2
        funext q
        rcases q with i | ⟨ij, b⟩
        · simp [hermitianCoordsOfMatrix]
        · by_cases hb : b = 0 <;> simp [hermitianCoordsOfMatrix, hb] <;> ring
      map_smul' := by
        intro c x
        rw [hermitianCoordsOfMatrix_smul_one, hermitianCoordsOfMatrix_smul_one]
        simp only [RingHom.id_apply, smul_smul, smul_eq_mul] }
  norm_map' := by
    intro t
    change ‖hermitianCoordsOfMatrix ((t : ℂ) • (1 : CMatrix 1))‖ = ‖t‖
    rw [hermitianCoordsOfMatrix_smul_one, norm_smul, oneHermitianCoord_norm, mul_one]

private theorem matrixOfHermitianCoords_oneHermitianLinearIsometry (t : ℝ) :
    matrixOfHermitianCoords (oneHermitianLinearIsometry t) = (t : ℂ) • (1 : CMatrix 1) := by
  change matrixOfHermitianCoords (hermitianCoordsOfMatrix
    ((t : ℂ) • (1 : CMatrix 1))) = _
  rw [matrixOfHermitianCoords_hermitianCoordsOfMatrix _ (oneHermitian_smul_isHermitian t)]

private noncomputable def onePositiveEquiv : Set.Ioi (0 : ℝ) ≃ᵐ PositiveHermitian 1 where
  toFun t := ⟨oneHermitianLinearIsometry t.1, by
    rw [matrixOfHermitianCoords_oneHermitianLinearIsometry]
    exact Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr t.2)⟩
  invFun H := ⟨(matrixOfHermitianCoords H.1).trace.re, positiveTraceReal_pos H⟩
  left_inv t := Subtype.ext (oneHermitianLinearIsometry.left_inv t.1)
  right_inv H := Subtype.ext (oneHermitianLinearIsometry.right_inv H.1)
  measurable_toFun := by
    apply Measurable.subtype_mk
    exact oneHermitianLinearIsometry.continuous.measurable.comp measurable_subtype_coe
  measurable_invFun := by
    apply Measurable.subtype_mk
    apply Complex.measurable_re.comp
    apply Finset.measurable_fun_sum
    intro i _
    exact (measurable_pi_apply i).comp ((measurable_pi_apply i).comp
      (measurable_matrixOfHermitianCoords.comp measurable_subtype_coe))

private theorem measurePreserving_onePositiveEquiv :
    MeasurePreserving onePositiveEquiv positiveRadialVolume (positiveHermitianVolume 1) := by
  refine ⟨onePositiveEquiv.measurable, ?_⟩
  ext S hS
  have hmem : MeasurableEmbedding (Subtype.val : PositiveHermitian 1 → HermitianCoords 1) :=
    MeasurableEmbedding.subtype_coe (isOpen_positiveHermitian 1).measurableSet
  have hT : MeasurableSet (Subtype.val '' S) := hmem.measurableSet_image' hS
  rw [Measure.map_apply onePositiveEquiv.measurable hS, positiveRadialVolume,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply,
    positiveHermitianVolume, hmem.comap_apply]
  have hfactor : hermitianFrobeniusMeasure 1 = volume := by
    norm_num [hermitianFrobeniusMeasure, hermitianFrobeniusFactor]
  rw [hfactor]
  have hset : Subtype.val '' (onePositiveEquiv ⁻¹' S) =
      oneHermitianLinearIsometry ⁻¹' (Subtype.val '' S) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨onePositiveEquiv t, ht, ?_⟩
      change oneHermitianLinearIsometry t.1 = oneHermitianLinearIsometry t.1
      rfl
    · intro hx
      rcases hx with ⟨H, hHS, hEq⟩
      refine ⟨onePositiveEquiv.symm H, ?_, ?_⟩
      · change onePositiveEquiv (onePositiveEquiv.symm H) ∈ S
        rw [onePositiveEquiv.apply_symm_apply]
        exact hHS
      · apply oneHermitianLinearIsometry.injective
        have hround : oneHermitianLinearIsometry (onePositiveEquiv.symm H).1 = H.1 :=
          congrArg Subtype.val (onePositiveEquiv.apply_symm_apply H)
        exact hround.trans hEq
  rw [hset]
  exact oneHermitianLinearIsometry.measurePreserving.measure_preimage hT.nullMeasurableSet

private theorem openSimplexSpectrumMeasure_zero_univ :
    openSimplexSpectrumMeasure 0 Set.univ = 1 := by
  have hm := congrArg (fun μ : Measure (Fin 0 → ℝ) => μ Set.univ)
    (openSimplexSpectrumMeasure_map_subtype_coe 0)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ] at hm
  have hset : {y : Fin 0 → ℝ |
      y ∈ simplexOpenChart 0 ∧ StrictAnti (simplexComplete y)} = Set.univ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j
      exact Fin.elim0 j
    · simp
    · intro i j hij
      omega
  rw [hset, Measure.restrict_univ] at hm
  have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    rw [MeasureTheory.Measure.volume_pi_eq_dirac (ι := Fin 0) (α := fun _ => ℝ)]
    simp
  exact hm.trans hvol

private theorem map_haarTrace_zero :
    Measure.map haarTrace (haarAngularMeasure 0) = positiveRadialVolume := by
  have hfirst : Measure.map Prod.snd (haarAngularMeasure 0) =
      (openSimplexSpectrumMeasure 0).prod positiveRadialVolume := by
    unfold haarAngularMeasure
    rw [Measure.map_snd_prod, unitaryHaar_univ, one_smul]
  calc
    Measure.map haarTrace (haarAngularMeasure 0) =
        Measure.map Prod.snd (Measure.map Prod.snd (haarAngularMeasure 0)) := by
      rw [Measure.map_map measurable_snd measurable_snd]
      rfl
    _ = positiveRadialVolume := by
      rw [hfirst, Measure.map_snd_prod, openSimplexSpectrumMeasure_zero_univ, one_smul]

private theorem haarSpectralMatrix_zero (p : HaarAngularDomain 0) :
    haarSpectralMatrix p = ((haarTrace p).1 : ℂ) • (1 : CMatrix 1) := by
  unfold haarSpectralMatrix
  congr 1
  have hdiag : Matrix.diagonal
      (fun i => (simplexComplete (haarSpectrum p).1 i : ℂ)) = 1 := by
    rw [Matrix.diagonal_eq_one]
    funext i
    have hi : i = Fin.last 0 := by
      apply Fin.ext
      omega
    subst i
    rw [simplexComplete_last]
    simp
  rw [hdiag, Matrix.mul_one]
  exact Unitary.coe_mul_star_self (haarUnitary p)

private theorem onePositiveEquiv_haarSpectralPoint :
    onePositiveEquiv ∘ haarTrace = haarSpectralPoint := by
  funext p
  apply Subtype.ext
  change oneHermitianLinearIsometry (haarTrace p).1 =
    hermitianCoordsOfMatrix (haarSpectralMatrix p)
  rw [haarSpectralMatrix_zero]
  rfl

private theorem positiveHermitianVolume_eq_haarAngular_withDensity_zero :
    positiveHermitianVolume (0 + 1) =
      (lebesgueOrbitScalar 0 * (assemblySectionScalar 0)⁻¹) •
        (Measure.map haarSpectralPoint (haarAngularMeasure 0)).withDensity
          lebesgueOrbitTargetDensity := by
  have htrace : Measurable (haarTrace (D := 0)) := by
    change Measurable (fun p : HaarAngularDomain 0 => p.2.2)
    exact measurable_snd.comp measurable_snd
  have hmap : Measure.map haarSpectralPoint (haarAngularMeasure 0) =
      positiveHermitianVolume 1 := by
    calc
      Measure.map haarSpectralPoint (haarAngularMeasure 0) =
          Measure.map onePositiveEquiv (Measure.map haarTrace (haarAngularMeasure 0)) := by
        rw [Measure.map_map onePositiveEquiv.measurable htrace,
          onePositiveEquiv_haarSpectralPoint]
      _ = Measure.map onePositiveEquiv positiveRadialVolume := by rw [map_haarTrace_zero]
      _ = positiveHermitianVolume 1 := measurePreserving_onePositiveEquiv.map_eq
  have hG : lebesgueOrbitTargetDensity (D := 0) = fun _ => 1 := by
    funext H
    simp [lebesgueOrbitTargetDensity, vandermondeSquared]
  have hscalar : lebesgueOrbitScalar 0 * (assemblySectionScalar 0)⁻¹ = 1 := by
    simp [lebesgueOrbitScalar, assemblySectionScalar, hermitianFrobeniusFactor]
  rw [hscalar, one_smul, hG]
  change positiveHermitianVolume (0 + 1) =
    (Measure.map haarSpectralPoint (haarAngularMeasure 0)).withDensity
      (1 : PositiveHermitian 1 → ℝ≥0∞)
  rw [withDensity_one, hmap]

private def repeatedPositiveSpectrum (D : ℕ) : Set (PositiveHermitian (D + 1)) :=
  {H | ¬ Function.Injective (spectrumOfCoords H.1)}

private theorem repeatedPositiveSpectrum_eq_discriminant (D : ℕ) :
    repeatedPositiveSpectrum D = {H | hermitianDiscriminantAbsFactor H = 0} := by
  ext H
  change (¬ Function.Injective (spectrumOfCoords H.1)) ↔
    hermitianDiscriminantAbsFactor H = 0
  rw [hermitianDiscriminantAbsFactor_eq]
  simp only [ENNReal.ofReal_eq_zero]
  constructor
  · intro h
    exact (vandermondeSquared_eq_zero_iff_not_injective _).2 h |>.le
  · intro h
    apply (vandermondeSquared_eq_zero_iff_not_injective _).1
    exact le_antisymm h (vandermondeSquared_nonneg _)

private theorem measurableSet_repeatedPositiveSpectrum (D : ℕ) :
    MeasurableSet (repeatedPositiveSpectrum D) := by
  rw [repeatedPositiveSpectrum_eq_discriminant]
  exact measurable_hermitianDiscriminantAbsFactor (measurableSet_singleton 0)

private theorem injective_spectrum_haarSpectralPoint {D : ℕ} (p : HaarAngularDomain D) :
    Function.Injective (spectrumOfCoords (haarSpectralPoint p).1) := by
  have hs := congrArg Subtype.val (densitySpectrum_normalizeTrace (haarSpectralPoint p))
  rw [haarSpectralPoint_spectrum] at hs
  intro i j hij
  apply (haarSpectrum p).2.2.injective
  have hi := congrFun hs i
  have hj := congrFun hs j
  change spectrumOfHermitian (haarSpectralPoint p).2.1 i =
    spectrumOfHermitian (haarSpectralPoint p).2.1 j at hij
  change (simplexOpenPoint (haarSpectrum p).2.1).1 i =
    (simplexOpenPoint (haarSpectrum p).2.1).1 j
  rw [hi, hj]
  exact congrArg (fun x => positiveTraceInv (haarSpectralPoint p) * x) hij

private abbrev AssemblyChartIndex (D : ℕ) := MatrixUnitary (D + 1) × SortedRayParameter D

private theorem positiveHermitianVolume_eq_haarAngular_withDensity_of_pos (D : ℕ)
    (hD : 0 < D) :
    positiveHermitianVolume (D + 1) =
      (lebesgueOrbitScalar D * (assemblySectionScalar D)⁻¹) •
        (Measure.map haarSpectralPoint (haarAngularMeasure D)).withDensity
          lebesgueOrbitTargetDensity := by
  let μ := positiveHermitianVolume (D + 1)
  let ν := Measure.map haarSpectralPoint (haarAngularMeasure D)
  let ρ := ν.withDensity lebesgueOrbitTargetDensity
  let c := lebesgueOrbitScalar D * (assemblySectionScalar D)⁻¹
  let R := repeatedPositiveSpectrum D
  let S := Rᶜ
  let U : AssemblyChartIndex D → Set (PositiveHermitian (D + 1)) := fun i =>
    assemblyLocalImage i.1 i.2 (assemblySectionData hD i.1).O
  have htranslated : ∀ H : PositiveHermitian (D + 1), H ∈ S →
      H.1 ∈ ⋃ V : MatrixUnitary (D + 1),
        ⋃ q₀ : {q₀ : SpectralRayDomain D // SpectralChartPoint q₀},
          (spectralDomainLinearIsometry D) '' (spectralRaySelfChartAt V q₀.2).target := by
    intro H hH
    change ¬¬ Function.Injective (spectrumOfCoords H.1) at hH
    exact simplePositiveSpectrum_subset_iUnion_targets (d := D + 1) (by omega)
      ⟨H.2, Classical.not_not.mp hH⟩
  have hsorted : S ∩ (Subtype.val ⁻¹'
      (⋃ V : MatrixUnitary (D + 1),
        ⋃ q₀ : {q₀ : SpectralRayDomain D // SpectralChartPoint q₀},
          (spectralDomainLinearIsometry D) '' (spectralRaySelfChartAt V q₀.2).target)) ⊆
      ⋃ i, U i := by
    rintro H ⟨hH, _⟩
    change ¬¬ Function.Injective (spectrumOfCoords H.1) at hH
    have hHinj : Function.Injective (spectrumOfCoords H.1) := Classical.not_not.mp hH
    have hq : H.1 ∈ simplePositiveSpectrum (D + 1) := ⟨H.2, hHinj⟩
    obtain ⟨V, z, hmem⟩ := simplePositiveSpectrum_mem_assemblyLocalImage hq
      (fun V => (assemblySectionData hD V).O) (fun V => (assemblySectionData hD V).zero_mem)
    exact Set.mem_iUnion.mpr ⟨(V, z), hmem⟩
  have hcover : S ⊆ ⋃ i, U i := fun H hH => hsorted ⟨hH, htranslated H hH⟩
  have hUopen : ∀ i, IsOpen (U i) := fun i => isOpen_assemblyLocalImage
    (assemblySectionData hD i.1) i.2
  obtain ⟨r, hrcount, hrcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover U hUopen hcover
  let W := ⋃ i ∈ r, U i
  have hlocal : ∀ i ∈ r, μ.restrict (U i) = (c • ρ).restrict (U i) := by
    intro i _
    rw [Measure.restrict_smul]
    exact assemblySection_positiveHermitian_restrict (assemblySectionData hD i.1) i.2
  have hunion : μ.restrict W = (c • ρ).restrict W :=
    (Measure.restrict_biUnion_congr hrcount).2 hlocal
  have hμR : μ R = 0 := positiveHermitianVolume_repeatedSpectrum (D + 1)
  have hνR : ν R = 0 := by
    rw [Measure.map_apply measurable_haarSpectralPoint
      (measurableSet_repeatedPositiveSpectrum D)]
    have hpre : haarSpectralPoint ⁻¹' R = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hp (injective_spectrum_haarSpectralPoint p)
    rw [hpre, measure_empty]
  have hρR : ρ R = 0 := (withDensity_absolutelyContinuous _ _) hνR
  have hWsub : Wᶜ ⊆ R := by
    simpa only [S, compl_compl] using (Set.compl_subset_compl.mpr hrcover)
  have hμW : μ Wᶜ = 0 := measure_mono_null hWsub hμR
  have hρW : ρ Wᶜ = 0 := measure_mono_null hWsub hρR
  have hμself : μ.restrict W = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [compl_mem_ae_iff.2 hμW] with x hx
    simpa only [compl_compl] using hx
  have hρself : (c • ρ).restrict W = c • ρ := by
    apply Measure.restrict_eq_self_of_ae_mem
    have h : (c • ρ) Wᶜ = 0 := by rw [smul_apply, hρW, smul_zero]
    filter_upwards [compl_mem_ae_iff.2 h] with x hx
    simpa only [compl_compl] using hx
  exact hμself.symm.trans (hunion.trans hρself)

/-- The positive-Hermitian reference identity.  The forward density
has cone exponent `D`, and is implemented by the continuous discriminant factor
in `lebesgueOrbitTargetDensity`. -/
theorem positiveHermitianVolume_eq_haarAngular_withDensity (D : ℕ) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧
      positiveHermitianVolume (D + 1) =
        c • (Measure.map haarSpectralPoint (haarAngularMeasure D)).withDensity
          (fun H => ENNReal.ofReal
            (((matrixOfHermitianCoords H.1).trace.re) ^ D *
              vandermondeSquared (spectrumOfCoords H.1))) := by
  refine ⟨lebesgueOrbitScalar D * (assemblySectionScalar D)⁻¹,
    assemblyGlobalScalar_pos D, assemblyGlobalScalar_lt_top D, ?_⟩
  change positiveHermitianVolume (D + 1) =
    (lebesgueOrbitScalar D * (assemblySectionScalar D)⁻¹) •
      (Measure.map haarSpectralPoint (haarAngularMeasure D)).withDensity
        lebesgueOrbitTargetDensity
  cases D with
  | zero => exact positiveHermitianVolume_eq_haarAngular_withDensity_zero
  | succ D => exact positiveHermitianVolume_eq_haarAngular_withDensity_of_pos (D + 1) (Nat.succ_pos D)

/-- The geometric ray weight times the Wishart matrix kernel is the radial
Jacobian density.  The dimension hypothesis is the FKM/Wishart range; it is
needed both by `wishartRayJacobianDensity_eq` and by the natural-subtraction
exponent identity. -/
theorem wishartRayWeight_mul_kernel {n D : ℕ}
    (hn : D + 1 ≤ n) (p : HaarAngularDomain D) :
    (ENNReal.ofReal (((haarTrace p).1) ^ (D + (D + 1) * D) *
        vandermondeSquared (simplexComplete (haarSpectrum p).1)) *
      wishartMatrixKernel n (D + 1) (haarSpectralPoint p)) =
      ENNReal.ofReal (wishartRayJacobianDensity n D
        (simplexOpenPoint (haarSpectrum p).2.1) ((haarTrace p).1)) := by
  let y : Fin D → ℝ := (haarSpectrum p).1
  let t : ℝ := (haarTrace p).1
  let q : SpectralRayDomain D := rayPointZero y t
  have hy : y ∈ simplexOpenChart D := (haarSpectrum p).2.1
  have ht : 0 < t := (haarTrace p).2
  have hrayY : rayY q = y := by
    funext j
    exact rayPointZero_y y t j
  have hpoint : (⟨hermitianCoordsOfMatrix
        (spectralRayMatrix (haarUnitary p) q), by
      rw [matrixOfHermitianCoords_hermitianCoordsOfMatrix _
        (spectralRayMatrix_isHermitian (haarUnitary p) q)]
      exact spectralRayMap_posDef (haarUnitary p) q (by
        intro i
        rw [hrayY]
        exact haarSimplexComplete_pos p i) ht⟩ : PositiveHermitian (D + 1)) =
      haarSpectralPoint p := by
    apply Subtype.ext
    change hermitianCoordsOfMatrix (spectralRayMatrix (haarUnitary p) q) =
      hermitianCoordsOfMatrix (haarSpectralMatrix p)
    congr 1
    simp [spectralRayMatrix, haarSpectralMatrix, q, hrayY, y, t]
  have hdensity := wishartRayJacobianDensity_eq_spectral hn (haarUnitary p) hy ht
  rw [hpoint] at hdensity
  change ENNReal.ofReal (t ^ (D + (D + 1) * D) *
      vandermondeSquared (simplexComplete y)) *
      wishartMatrixKernel n (D + 1) (haarSpectralPoint p) = _
  rw [wishartMatrixKernel, hdensity]
  exact (ENNReal.ofReal_mul (mul_nonneg (pow_nonneg ht.le _)
    (vandermondeSquared_nonneg _))).symm

end

end Tensorization.WishartLaw
