module

public import Tensorization.Probability.WishartLaw.GramDensity
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.WishartLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace _root_.Matrix Topology
open Tensorization Tensorization.HaarGaussian

noncomputable section

noncomputable def gramTargetProdMeasure (n d : ℕ) : Measure (GramTarget n d) :=
  Measure.map EuclideanSpace.sumEquivProd.symm
    ((volume : Measure (HermitianCoords d)).prod
      (volume : Measure (EuclideanSpace ℝ (GramFiberIndex n d))))

theorem gramTargetProdMeasure_eq_smul (n d : ℕ) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ gramTargetProdMeasure n d = c • volume := by
  let E : (HermitianCoords d × EuclideanSpace ℝ (GramFiberIndex n d)) ≃L[ℝ] GramTarget n d :=
    EuclideanSpace.sumEquivProd.symm
  let μ : Measure (HermitianCoords d × EuclideanSpace ℝ (GramFiberIndex n d)) :=
    (volume : Measure (HermitianCoords d)).prod
      (volume : Measure (EuclideanSpace ℝ (GramFiberIndex n d)))
  have hsurj : Function.Surjective E.toLinearEquiv.toLinearMap := E.surjective
  obtain ⟨c, hc, hcfin, hmap⟩ := LinearMap.exists_map_addHaar_eq_smul_addHaar'
    (L := E.toLinearEquiv.toLinearMap) μ (volume : Measure (GramTarget n d)) hsurj
  have hker : LinearMap.ker E.toLinearEquiv.toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr E.injective
  let _ : Subsingleton (LinearMap.ker E.toLinearEquiv.toLinearMap) := ⟨fun x y => by
    apply Subtype.ext
    have hx : x.1 = 0 := by simpa [hker] using x.2
    have hy : y.1 = 0 := by simpa [hker] using y.2
    rw [hx, hy]⟩
  let _ : CompactSpace (LinearMap.ker E.toLinearEquiv.toLinearMap) := inferInstance
  have hmasspos : 0 < Measure.addHaar
      (Set.univ : Set (LinearMap.ker E.toLinearEquiv.toLinearMap)) :=
    isOpen_univ.measure_pos _ Set.univ_nonempty
  have hmassfin : Measure.addHaar
      (Set.univ : Set (LinearMap.ker E.toLinearEquiv.toLinearMap)) < ∞ :=
    isCompact_univ.measure_lt_top
  refine ⟨c * Measure.addHaar (Set.univ : Set (LinearMap.ker E.toLinearEquiv.toLinearMap)),
    by simp [pos_iff_ne_zero, hc.ne', hmasspos.ne'], ENNReal.mul_lt_top hcfin hmassfin, ?_⟩
  rw [gramTargetProdMeasure]
  change Measure.map E.toLinearEquiv.toLinearMap μ = _
  exact hmap

theorem map_gramSelfMap_withDensity_abs_det {n d : ℕ}
    (M : MatrixComplex n d) (hM : LinearIndependent ℂ (columnsOfMatrix M))
    (hd : d ≤ n) :
    Measure.map (gramSelfMap M hM hd)
      (((volume : Measure (MatrixComplex n d)).restrict (polarChartAt M hM hd).source).withDensity
        (fun N => ENNReal.ofReal |(gramSelfDerivAt M hM hd N).det|)) =
      (volume : Measure (MatrixComplex n d)).restrict (polarChartAt M hM hd).target := by
  rw [← (polarChartAt M hM hd).image_source_eq_target]
  have hinj : Set.InjOn (gramSelfMap M hM hd) (polarChartAt M hM hd).source := by
    simpa only [polarChartAt, HasStrictFDerivAt.toOpenPartialHomeomorph_coe] using
      (polarChartAt M hM hd).injOn
  exact map_withDensity_abs_det_fderiv_eq_addHaar volume
    (polarChartAt M hM hd).open_source.measurableSet.nullMeasurableSet
    (fun N _ => (hasFDerivAt_gramSelfMap M hM hd N).hasFDerivWithinAt)
    hinj

theorem volume_image_eq_zero_of_contDiffOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasureSpace E] [MeasureSpace F] [BorelSpace E] [BorelSpace F]
    [(volume : Measure E).IsAddHaarMeasure] [(volume : Measure F).IsAddHaarMeasure]
    (e : OpenPartialHomeomorph E F) (J : E ≃L[ℝ] F)
    (he : ContDiffOn ℝ 1 e.symm e.target)
    {B : Set F} (hB : B ⊆ e.target) (hB0 : volume B = 0) :
    volume (e.symm '' B) = 0 := by
  let C : Set F := toMeasurable volume B ∩ e.target
  have hCmeas : MeasurableSet C := (measurableSet_toMeasurable _ _).inter e.open_target.measurableSet
  have hBC : B ⊆ C := fun x hx => ⟨subset_toMeasurable _ _ hx, hB hx⟩
  have hC0 : volume C = 0 := by
    apply measure_mono_null inter_subset_left
    simpa using hB0
  let g : F → F := J ∘ e.symm
  have hgdiff : ∀ x ∈ e.target, HasFDerivWithinAt g (fderiv ℝ g x) e.target x := by
    intro x hx
    have h := ((he.contDiffAt (e.open_target.mem_nhds hx)).differentiableAt
      (by norm_num)).hasFDerivAt
    have hcomp : HasFDerivAt g
        (J.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ e.symm x)) x :=
      J.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x h
    rw [hcomp.fderiv]
    exact hcomp.hasFDerivWithinAt
  have hginj : Set.InjOn g e.target := by
    intro x hx y hy hxy
    apply e.symm.injOn hx hy
    exact J.injective hxy
  have hmap := map_withDensity_abs_det_fderiv_eq_addHaar volume
    e.open_target.measurableSet.nullMeasurableSet hgdiff hginj
  have hg0 : AEMeasurable g ((volume : Measure F).restrict e.target) := by
    apply ContinuousOn.aemeasurable₀
      (fun x hx => (hgdiff x hx).differentiableWithinAt.continuousWithinAt)
      e.open_target.measurableSet.nullMeasurableSet
  have hga : AEMeasurable g
      (((volume : Measure F).restrict e.target).withDensity
        (fun x => ENNReal.ofReal |(fderiv ℝ g x).det|)) :=
    hg0.mono_ac (withDensity_absolutelyContinuous _ _)
  have hCtarget : C ⊆ e.target := inter_subset_right
  have hCimage : MeasurableSet (g '' C) := by
    let C' : Set e.target := Subtype.val ⁻¹' C
    have hC' : MeasurableSet C' := hCmeas.preimage measurable_subtype_coe
    have himage : MeasurableSet (e.toHomeomorphSourceTarget.symm '' C') :=
      e.toHomeomorphSourceTarget.toMeasurableEquiv.symm.measurableSet_image.2 hC'
    have hsource := (MeasurableEmbedding.subtype_coe e.open_source.measurableSet).measurableSet_image'
      himage
    have hamb := J.toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image' hsource
    have hmid : e.symm '' C = Subtype.val '' (e.toHomeomorphSourceTarget.symm '' C') := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨⟨e.symm y, e.map_target (hCtarget hy)⟩, ?_⟩
        let z : e.target := ⟨y, hCtarget hy⟩
        refine ⟨?_, rfl⟩
        exact (Set.mem_image e.toHomeomorphSourceTarget.symm C'
          ⟨e.symm y, e.map_target (hCtarget hy)⟩).2 ⟨z, show z ∈ C' from hy, rfl⟩
      · rintro ⟨z, ⟨w, hw, hzw⟩, rfl⟩
        exact ⟨w.1, hw, by
          simpa only [e.toHomeomorphSourceTarget_symm_apply_coe] using congrArg Subtype.val hzw⟩
    have hgc : g '' C = J '' (e.symm '' C) := by
      simpa only [g, Function.comp_def] using (Set.image_image J e.symm C).symm
    rw [hgc, hmid]
    exact hamb
  have hpre : g ⁻¹' (g '' C) ∩ e.target = C := by
    apply Set.Subset.antisymm
    · intro x hx
      rcases hx.1 with ⟨y, hy, hxy⟩
      have hyx : y = x := hginj (hCtarget hy) hx.2 hxy
      exact hyx ▸ hy
    · intro x hx
      exact ⟨⟨x, hx, rfl⟩, hCtarget hx⟩
  have hweighted : (((volume : Measure F).restrict e.target).withDensity
      (fun x => ENNReal.ofReal |(fderiv ℝ g x).det|)) C = 0 := by
    apply withDensity_absolutelyContinuous
    rw [Measure.restrict_apply hCmeas, Set.inter_eq_left.mpr hCtarget, hC0]
  have hleft : (((volume : Measure F).restrict e.target).withDensity
      (fun x => ENNReal.ofReal |(fderiv ℝ g x).det|)) (g ⁻¹' (g '' C)) =
      (((volume : Measure F).restrict e.target).withDensity
        (fun x => ENNReal.ofReal |(fderiv ℝ g x).det|)) C := by
    rw [withDensity_apply₀ _ (hg0.nullMeasurableSet_preimage hCimage),
      withDensity_apply₀ _ hCmeas.nullMeasurableSet,
      Measure.restrict_restrict₀ (hg0.nullMeasurableSet_preimage hCimage),
      Measure.restrict_restrict₀ hCmeas.nullMeasurableSet, hpre,
      Set.inter_eq_left.mpr hCtarget]
  have hmapC := congrArg (fun μ : Measure F => μ (g '' C)) hmap
  rw [Measure.map_apply_of_aemeasurable hga hCimage, Measure.restrict_apply hCimage,
    Set.inter_eq_left.mpr (Set.image_mono hCtarget), hleft] at hmapC
  have hgC0 : volume (g '' C) = 0 := (hweighted.symm.trans hmapC).symm
  obtain ⟨c, hc, hJmap⟩ := LinearMap.exists_map_addHaar_eq_smul_addHaar
    (L := J.toLinearMap) (volume : Measure E) (volume : Measure F) J.surjective
  have hJmap' : Measure.map (J.toHomeomorph.toMeasurableEquiv : E → F) volume =
      c • volume := hJmap
  have hsource0 : volume (e.symm '' C) = 0 := by
    calc
      volume (e.symm '' C) = Measure.map (J.toHomeomorph.toMeasurableEquiv : E → F) volume
          (J.toHomeomorph.toMeasurableEquiv '' (e.symm '' C)) := by
        rw [J.toHomeomorph.toMeasurableEquiv.map_apply]
        exact congrArg volume
          (J.toHomeomorph.toMeasurableEquiv.injective.preimage_image _).symm
      _ = (c • volume) (J.toHomeomorph.toMeasurableEquiv '' (e.symm '' C)) := by rw [hJmap']
      _ = 0 := by
        have hgC0' : volume (J.toHomeomorph.toMeasurableEquiv '' (e.symm '' C)) = 0 := by
          rw [Set.image_image]
          exact hgC0
        rw [smul_apply, hgC0']
        exact smul_zero c
  exact measure_mono_null (Set.image_mono hBC) hsource0

theorem exists_open_submersion_reflection
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasureSpace E] [MeasureSpace F] [BorelSpace E] [BorelSpace F]
    [(volume : Measure E).IsAddHaarMeasure] [(volume : Measure F).IsAddHaarMeasure]
    (f : E → F) {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 1 f s)
    (hsurj : ∀ x ∈ s, Function.Surjective (fderiv ℝ f x))
    {a : E} (ha : a ∈ s) :
    ∃ u : Set E, IsOpen u ∧ a ∈ u ∧ u ⊆ s ∧
      (∀ {t : Set F}, volume t = 0 → volume (u ∩ f ⁻¹' t) = 0) ∧
      (∀ {t : Set F}, MeasurableSet t → 0 < volume (t ∩ f '' u) →
        0 < volume (u ∩ f ⁻¹' t)) := by
  have hfa : ContDiffAt ℝ 1 f a := hf.contDiffAt (hs.mem_nhds ha)
  have hstrict := hfa.hasStrictFDerivAt_fderiv one_ne_zero
  have hrange : (fderiv ℝ f a).range = ⊤ :=
    LinearMap.range_eq_top.mpr (hsurj a ha)
  let hker := (fderiv ℝ f a).ker_closedComplemented_of_finiteDimensional_range
  let _ : MeasurableSpace (fderiv ℝ f a).ker := Subtype.instMeasurableSpace
  let _ : BorelSpace (fderiv ℝ f a).ker := Subtype.borelSpace _
  let _ : MeasureSpace (fderiv ℝ f a).ker := measureSpaceOfInnerProductSpace
  let _ : MeasureSpace (F × (fderiv ℝ f a).ker) :=
    ⟨(volume : Measure F).prod (volume : Measure (fderiv ℝ f a).ker)⟩
  let _ : (volume : Measure (F × (fderiv ℝ f a).ker)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  let e := hstrict.implicitToOpenPartialHomeomorphOfComplemented f (fderiv ℝ f a) hrange hker
  obtain ⟨v, hv, hvf⟩ := hfa.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨f', ⟨v', hv', hff'⟩, hf'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hfa
  have hfa' : f' a = fderiv ℝ f a :=
    (hff' a (mem_of_mem_nhds hv')).unique (hfa.differentiableAt one_ne_zero).hasFDerivAt
  let D := (fderiv ℝ f a).equivProdOfSurjectiveOfIsCompl (Classical.choose hker) hrange
    (LinearMap.range_eq_of_proj (Classical.choose_spec hker))
    (LinearMap.isCompl_of_proj (Classical.choose_spec hker))
  let G := fun y => (f' y).prod (Classical.choose hker)
  have hGa : G a = D := by
    apply ContinuousLinearMap.ext
    intro z
    dsimp [G]
    rw [hfa']
    rfl
  have hGnhds : {e : E →L[ℝ] F × (fderiv ℝ f a).ker |
      ∃ e' : E ≃L[ℝ] F × (fderiv ℝ f a).ker, ↑e' = e} ∈ 𝓝 (G a) := by
    rw [hGa]
    exact D.nhds
  have hGcont : ContinuousAt G a := by
    simpa only [G, ContinuousLinearMap.prodL_apply, Function.comp_def] using
      (ContinuousLinearMap.prodL ℝ (G := (fderiv ℝ f a).ker)).continuous.continuousAt.comp
        (hf'.continuousAt.prodMk continuousAt_const)
  rcases mem_nhds_iff.mp (Filter.inter_mem (Filter.inter_mem hv hv')
    (hGcont.preimage_mem_nhds hGnhds)) with ⟨w, hwv, hwopen, haw⟩
  let u := e.source ∩ w ∩ s
  have huopen : IsOpen u := (e.open_source.inter hwopen).inter hs
  have hau : a ∈ u := by
    refine ⟨⟨?_, haw⟩, ha⟩
    exact hstrict.mem_implicitToOpenPartialHomeomorphOfComplemented_source hrange hker
  let e' := e.restrOpen (w ∩ s) (hwopen.inter hs)
  have husource : e'.source = u := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    simp only [u, Set.inter_assoc]
  have he'apply (y : E) : e' y = (f y, Classical.choose hker (y - a)) := by
    simpa only [e', OpenPartialHomeomorph.coe_restrOpen] using
      hstrict.implicitToOpenPartialHomeomorphOfComplemented_apply hrange hker y
  have hforward : ∀ y ∈ e'.source, ContDiffAt ℝ 1 e' y := by
    intro y hy
    have hyw : y ∈ w := by
      rw [husource] at hy
      exact hy.1.2
    have hys : y ∈ s := by
      rw [husource] at hy
      exact hy.2
    have hyf : ContDiffAt ℝ 1 f y := ((hvf y (hwv hyw).1.1).mono (fun z hz => (hwv hz).1.1)).contDiffAt (hwopen.mem_nhds hyw)
    have hyP : ContDiffAt ℝ 1 (fun z => Classical.choose hker (z - a)) y :=
      (Classical.choose hker).contDiff.contDiffAt.comp y (contDiffAt_id.sub contDiffAt_const)
    convert hyf.prodMk hyP using 1
    funext z
    exact he'apply z
  have hderiv (y : E) (hy : y ∈ e'.source) :
      ∃ D_y : E ≃L[ℝ] F × (fderiv ℝ f a).ker,
        HasFDerivAt e' (D_y : E →L[ℝ] F × (fderiv ℝ f a).ker) y := by
    have hyw : y ∈ w := by rw [husource] at hy; exact hy.1.2
    have hyf' := hff' y (hwv hyw).1.2
    have hyP := (Classical.choose hker).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const a)
    obtain ⟨D_y, hDy⟩ := (hwv hyw).2
    refine ⟨D_y, ?_⟩
    convert hyf'.prodMk hyP using 1
    · funext z
      exact he'apply z
    · simpa only [G, ContinuousLinearMap.comp_id] using hDy
  have hinverse : ContDiffOn ℝ 1 e'.symm e'.target := by
    intro z hz
    have hy : e'.symm z ∈ e'.source := e'.map_target hz
    obtain ⟨D_y, hDy⟩ := hderiv (e'.symm z) hy
    exact (e'.contDiffAt_symm hz hDy (hforward (e'.symm z) hy)).contDiffWithinAt
  let J : E ≃L[ℝ] F × (fderiv ℝ f a).ker := D
  have hchart (t : Set F) : e'.source ∩ f ⁻¹' t =
      e'.symm '' (e'.target ∩ (t ×ˢ (Set.univ : Set (fderiv ℝ f a).ker))) := by
    ext y
    constructor
    · intro hy
      refine ⟨e' y, ⟨e'.map_source hy.1, ?_, Set.mem_univ _⟩, ?_⟩
      · simpa only [he'apply, Set.mem_preimage] using hy.2
      exact e'.left_inv hy.1
    · rintro ⟨z, hz, rfl⟩
      refine ⟨e'.map_target hz.1, ?_⟩
      have hzfst : f (e'.symm z) = z.1 := by
        have h := congrArg Prod.fst (he'apply (e'.symm z))
        rw [e'.right_inv hz.1] at h
        exact h.symm
      change f (e'.symm z) ∈ t
      rw [hzfst]
      exact hz.2.1
  have hnull (t : Set F) (ht : volume t = 0) :
      volume (e'.source ∩ f ⁻¹' t) = 0 := by
    rw [hchart]
    have hB0 : volume (e'.target ∩ (t ×ˢ Set.univ)) = 0 := by
      apply measure_mono_null inter_subset_right
      change ((volume : Measure F).prod (volume : Measure (fderiv ℝ f a).ker))
        (t ×ˢ Set.univ) = 0
      rw [Measure.prod_prod, ht, zero_mul]
    exact volume_image_eq_zero_of_contDiffOn e' J hinverse inter_subset_left hB0
  refine ⟨u, huopen, hau, ?_, ?_, ?_⟩
  · intro y hy
    change y ∈ e.source ∩ w ∩ s at hy
    exact hy.2
  · rw [← husource]
    intro t ht
    exact hnull t ht
  · intro t htmeas hpos
    rw [← husource] at hpos ⊢
    let B := e'.target ∩ (t ×ˢ (Set.univ : Set (fderiv ℝ f a).ker))
    have hBmeas : MeasurableSet B := e'.open_target.measurableSet.inter (htmeas.prod MeasurableSet.univ)
    have hfiber : ∀ y ∈ t ∩ f '' e'.source,
        IsOpen (Prod.mk y ⁻¹' B) ∧ (Prod.mk y ⁻¹' B).Nonempty := by
      intro y hy
      rcases hy.2 with ⟨z, hz, hzy⟩
      have hsection : Prod.mk y ⁻¹' B = Prod.mk y ⁻¹' e'.target := by
        ext z
        simp [B, hy.1]
      have hopen : IsOpen (Prod.mk y ⁻¹' B) := by
        rw [hsection]
        exact IsOpen.preimage
          (Continuous.prodMk_right y : Continuous fun z : (fderiv ℝ f a).ker => (y, z))
          e'.open_target
      refine ⟨hopen, ⟨(e' z).2, ?_⟩⟩
      change (y, (e' z).2) ∈ e'.target ∧ (y, (e' z).2) ∈ t ×ˢ Set.univ
      refine ⟨?_, ?_, Set.mem_univ _⟩
      · simpa only [← hzy, he'apply] using e'.map_source hz
      · simpa [← hzy] using hy.1
    have hfiber_pos : ∀ y ∈ t ∩ f '' e'.source,
        0 < volume (Prod.mk y ⁻¹' B) := by
      intro y hy
      exact (hfiber y hy).1.measure_pos _ (hfiber y hy).2
    have hm : Measurable (fun y => volume (Prod.mk y ⁻¹' B)) :=
      measurable_measure_prodMk_left hBmeas
    have hBpos : 0 < volume B := by
      change 0 < ((volume : Measure F).prod (volume : Measure (fderiv ℝ f a).ker)) B
      rw [Measure.prod_apply hBmeas]
      apply (lintegral_pos_iff_support hm).2
      exact hpos.trans_le (measure_mono (fun y hy => (hfiber_pos y hy).ne'))
    by_contra hzero
    have hA0 : volume (e'.source ∩ f ⁻¹' t) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hzero)
    have hforwardNull := volume_image_eq_zero_of_contDiffOn e'.symm J.symm
      (fun y hy => (hforward y hy).contDiffWithinAt)
      (B := e'.source ∩ f ⁻¹' t) (by exact inter_subset_left) hA0
    rw [hchart] at hforwardNull
    have hBzero : volume B = 0 := by
      change volume (e' '' (e'.symm '' B)) = 0 at hforwardNull
      rw [show e' '' (e'.symm '' B) = B by
        apply Set.Subset.antisymm
        · intro x hx
          rcases hx with ⟨y, hy, rfl⟩
          rcases hy with ⟨z, hz, hzy⟩
          rw [← hzy]
          simpa only [e'.right_inv hz.1] using hz
        · intro y hy
          exact ⟨e'.symm y, ⟨y, hy, rfl⟩, e'.right_inv hy.1⟩] at hforwardNull
      exact hforwardNull
    exact hBpos.ne' hBzero

private theorem exists_countable_submersion_cover
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasureSpace E] [MeasureSpace F] [BorelSpace E] [BorelSpace F]
    [(volume : Measure E).IsAddHaarMeasure] [(volume : Measure F).IsAddHaarMeasure]
    (f : E → F) {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 1 f s)
    (hsurj : ∀ x ∈ s, Function.Surjective (fderiv ℝ f x)) :
    ∃ (U : ∀ _ : s, Set E) (r : Set s), r.Countable ∧
      (∀ x : s, IsOpen (U x) ∧ x.1 ∈ U x ∧ U x ⊆ s) ∧
      (∀ x : s, x.1 ∈ U x →
        (∀ {t : Set F}, volume t = 0 → volume (U x ∩ f ⁻¹' t) = 0) ∧
        (∀ {t : Set F}, MeasurableSet t → 0 < volume (t ∩ f '' U x) →
          0 < volume (U x ∩ f ⁻¹' t))) ∧
      s ⊆ ⋃ x ∈ r, U x := by
  choose U hUopen hax hsU hnull hpos using
    fun x : s => exists_open_submersion_reflection f hs hf hsurj x.2
  obtain ⟨r, hrcount, hcover⟩ := (HereditarilyLindelofSpace.isLindelof s).elim_countable_subcover
    (fun x : s => U x) (fun x => hUopen x) (by
      intro x hx
      exact mem_iUnion.2 ⟨⟨x, hx⟩, hax ⟨x, hx⟩⟩)
  refine ⟨fun x : s => U x, r, hrcount, ?_, ?_, hcover⟩
  · intro x
    exact ⟨hUopen x, hax x, hsU x⟩
  · intro x _
    exact ⟨hnull x, hpos x⟩

theorem volume_preimage_null_of_contDiffOn_surjective
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasureSpace E] [MeasureSpace F] [BorelSpace E] [BorelSpace F]
    [(volume : Measure E).IsAddHaarMeasure] [(volume : Measure F).IsAddHaarMeasure]
    (f : E → F) {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 1 f s)
    (hsurj : ∀ x ∈ s, Function.Surjective (fderiv ℝ f x))
    {t : Set F} (ht : volume t = 0) :
    volume (s ∩ f ⁻¹' t) = 0 := by
  obtain ⟨U, r, hrcount, hU, hlocal, hcover⟩ :=
    exists_countable_submersion_cover f hs hf hsurj
  have hsub : s ∩ f ⁻¹' t ⊆ ⋃ x ∈ r, (U x ∩ f ⁻¹' t) := by
    intro x hx
    obtain ⟨y, hy⟩ := mem_iUnion.1 (hcover hx.1)
    obtain ⟨hyr, hyU⟩ := mem_iUnion.1 hy
    exact mem_biUnion hyr ⟨hyU, hx.2⟩
  apply measure_mono_null hsub
  apply (measure_biUnion_null_iff hrcount).2
  intro x hx
  exact (hlocal x (hU x).2.1).1 ht

theorem volume_preimage_pos_of_contDiffOn_surjective
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasureSpace E] [MeasureSpace F] [BorelSpace E] [BorelSpace F]
    [(volume : Measure E).IsAddHaarMeasure] [(volume : Measure F).IsAddHaarMeasure]
    (f : E → F) {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 1 f s)
    (hsurj : ∀ x ∈ s, Function.Surjective (fderiv ℝ f x))
    {t : Set F} (htmeas : MeasurableSet t) (htrange : t ⊆ f '' s)
    (ht : 0 < volume t) :
    0 < volume (s ∩ f ⁻¹' t) := by
  obtain ⟨U, r, hrcount, hU, hlocal, hcover⟩ :=
    exists_countable_submersion_cover f hs hf hsurj
  have hsub : t ⊆ ⋃ x ∈ r, (t ∩ f '' U x) := by
    intro y hy
    obtain ⟨x, hxs, hfy⟩ := htrange hy
    obtain ⟨z, hz⟩ := mem_iUnion.1 (hcover hxs)
    obtain ⟨hzr, hzU⟩ := mem_iUnion.1 hz
    exact mem_biUnion hzr ⟨hy, x, hzU, hfy⟩
  have hex : ∃ x : s, 0 < volume (t ∩ f '' U x) := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have ht0 : volume t = 0 := by
      apply measure_mono_null hsub
      apply (measure_biUnion_null_iff hrcount).2
      intro x hx
      exact nonpos_iff_eq_zero.mp (h x)
    exact ht.ne' ht0
  obtain ⟨x, hx⟩ := hex
  have hlocalpos := (hlocal x (hU x).2.1).2 htmeas hx
  exact hlocalpos.trans_le (measure_mono (inter_subset_inter_left _ (hU x).2.2))

end

end Tensorization.WishartLaw
