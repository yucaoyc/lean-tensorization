module

public import Tensorization.Probability.WishartLaw

import Mathlib.Tactic

@[expose] public section

namespace Tensorization.FKM

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace InnerProductSpace
  _root_.Matrix ComplexOrder Matrix.Norms.L2Operator Topology
open Tensorization Tensorization.HaarGaussian Tensorization.WishartLaw

noncomputable section

set_option maxHeartbeats 800000

/-- A point in the source probability space for FKM random-unitary channels. -/
abbrev ChannelPoint (n D : ℕ) :=
  ProbabilitySimplex (D + 1) × (Fin (D + 1) → MatrixUnitary n)

/-- The operator-norm ball in FKM (4.1), at matrix level. -/
def Ball (b : ℝ) (n d : ℕ) : Set (DensityState d) :=
  {ρ | ‖ρ.1 - maximallyMixed d‖ ≤ b * Real.sqrt (Real.log n / n)}

/-- The good-input event associated with one channel realization. -/
def GoodInputs (b : ℝ) {n D : ℕ} (q : ChannelPoint n D) : Set (CSphere n) :=
  {χ | randomComplementOutputFixedInput χ q ∈ Ball b n (D + 1)}

/-- FKM typical channels, Definition 8/(4.2). -/
def Typical (b : ℝ) {n D : ℕ} : Set (ChannelPoint n D) :=
  {q | (1 : ℝ≥0∞) / 2 ≤ complexSphereMeasure n (GoodInputs b q)}

/-- Matrix convex combination used to package the FKM segment at matrix level. -/
def mixMatrix {d : ℕ} (ρ : DensityState d) (r : ℝ) : CMatrix d :=
  r • ρ.1 + (1 - r) • maximallyMixed d

theorem isDensity_mixMatrix {d : ℕ} (ρ : DensityState d) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : IsDensity (mixMatrix ρ r) := by
  have hd : 0 < d := ρ.2.pos_dimension
  refine ⟨(ρ.2.1.smul ?_).add ((isDensity_maximallyMixed hd).1.smul ?_), ?_⟩
  · exact_mod_cast hr0
  · exact_mod_cast sub_nonneg.mpr hr1
  · rw [mixMatrix, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      ρ.2.2, (isDensity_maximallyMixed hd).2]
    simp only [Complex.real_smul, mul_one]
    rw [← Complex.ofReal_add]
    norm_num

/-- A point of the segment from the maximally mixed state to `ρ`. -/
def mixState {d : ℕ} (ρ : DensityState d) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    DensityState d :=
  ⟨mixMatrix ρ r, isDensity_mixMatrix ρ hr0 hr1⟩

@[simp] theorem mixState_coe {d : ℕ} (ρ : DensityState d) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : (mixState ρ r hr0 hr1).1 = mixMatrix ρ r := rfl

/-- FKM's segment `Y(ρ)`, with the density packaging explicit. -/
def Y (γ : ℝ) {d : ℕ} (ρ : DensityState d) : Set (DensityState d) :=
  {τ | ∃ r : ℝ, ∃ hr : r ∈ Set.Icc γ 1, ∃ hr0 : 0 ≤ r,
    τ = mixState ρ r hr0 hr.2}

/-- FKM's tube, using an existential segment parameter rather than an `sInf`. -/
def Tube (γ _b t : ℝ) (n : ℕ) {d : ℕ} (ρ : DensityState d) : Set (DensityState d) :=
  {θ | ∃ r : ℝ, ∃ hr : r ∈ Set.Icc γ 1, ∃ hr0 : 0 ≤ r,
    ‖θ.1 - (mixState ρ r hr0 hr.2).1‖ ≤ t * Real.sqrt (d * Real.log n / n)}

/-- The low-entropy center set used in FKM (4.12). -/
def LowEntropy (h : ℝ) (d : ℕ) : Set (DensityState d) :=
  {ρ | vonNeumannEntropy ρ.1 ≤ Real.log d - h / d}

/-- FKM's union of tubes.  It is expressed as one relation so compact-fiber
projection, rather than an uncountable union argument, proves measurability. -/
def TubeUnion (γ b h t : ℝ) (n d : ℕ) : Set (DensityState d) :=
  {θ | ∃ ρ : DensityState d, ρ ∈ LowEntropy h d ∧ θ ∈ Tube γ b t n ρ}

/-- FKM's bad random-unitary channels. -/
def BadChannels (h : ℝ) {n D : ℕ} : Set (ChannelPoint n D) :=
  {q | minOutputEntropy (randomDataOf q.1 q.2).channel ≤
    Real.log (D + 1) - h / (D + 1)}

/-- The joint low-entropy event used later in the lower bound. -/
def JointLowEntropy (γ b h t : ℝ) {n D : ℕ} :
    Set (ChannelPoint n D × CSphere n) :=
  {p | randomComplementOutput p ∈ TubeUnion γ b h t n (D + 1)}

/-- A convenient unit vector in positive dimension. -/
noncomputable def spherePoint {n : ℕ} (hn : 0 < n) : CSphere n :=
  ⟨EuclideanSpace.basisFun (Fin n) ℂ ⟨0, hn⟩, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact (EuclideanSpace.basisFun (Fin n) ℂ).orthonormal.norm_eq_one _⟩

theorem continuous_vectorProjector_sphere {n : ℕ} :
    Continuous (fun χ : CSphere n => vectorProjector (WithLp.ofLp (χ : CVector n))) := by
  have hv : Continuous (fun χ : CSphere n => WithLp.ofLp (χ : CVector n)) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℂ)).comp continuous_subtype_val
  exact hv.matrix_vecMulVec (continuous_star.comp hv)

/-- Minimum output entropy is attained on the compact sphere of pure inputs. -/
theorem exists_minOutputEntropy_pure {n m : ℕ} (hn : 0 < n) (E : QuantumChannel n m) :
    ∃ χ : CSphere n,
      minOutputEntropy E = vonNeumannEntropy
          (E.apply (vectorProjector (WithLp.ofLp (χ : CVector n)))) ∧
      ∀ ψ : CSphere n,
        vonNeumannEntropy (E.apply (vectorProjector (WithLp.ofLp (χ : CVector n)))) ≤
        vonNeumannEntropy (E.apply (vectorProjector (WithLp.ofLp (ψ : CVector n)))) := by
  let f : CSphere n → ℝ := fun χ =>
    vonNeumannEntropy (E.apply (vectorProjector (WithLp.ofLp (χ : CVector n))))
  have hout : Continuous (fun χ : CSphere n =>
      E.apply (vectorProjector (WithLp.ofLp (χ : CVector n)))) :=
    E.continuous_apply.comp continuous_vectorProjector_sphere
  have hf : Continuous f := by
    rw [← continuousOn_univ]
    exact (continuousOn_vonNeumannEntropy m).comp hout.continuousOn
      (fun χ _ => E.apply_isDensity
        (isDensity_vectorProjector ((isNormalizedVector_iff_norm_eq_one _).mpr (by
          simpa only [Metric.mem_sphere, dist_zero_right, WithLp.toLp_ofLp] using χ.property))))
  obtain ⟨χ, -, hχ⟩ := (isCompact_univ : IsCompact (Set.univ : Set (CSphere n))).exists_isMinOn
    ⟨spherePoint hn, Set.mem_univ _⟩ hf.continuousOn
  have hnonempty : {s : ℝ | ∃ ρ : CMatrix n, IsPureState ρ ∧
      s = vonNeumannEntropy (E.apply ρ)}.Nonempty := by
    let χ₀ := spherePoint hn
    refine ⟨f χ₀, vectorProjector (WithLp.ofLp (χ₀ : CVector n)), ?_, rfl⟩
    exact isPureState_vectorProjector ((isNormalizedVector_iff_norm_eq_one _).mpr (by
      simpa only [Metric.mem_sphere, dist_zero_right, WithLp.toLp_ofLp] using χ₀.property))
  have hbdd : BddBelow {s : ℝ | ∃ ρ : CMatrix n, IsPureState ρ ∧
      s = vonNeumannEntropy (E.apply ρ)} := by
    refine ⟨0, ?_⟩
    rintro s ⟨ρ, hρ, rfl⟩
    exact vonNeumannEntropy_nonneg (E.apply_isDensity hρ.isDensity)
  have hpure (ψ : CSphere n) : IsNormalizedVector (WithLp.ofLp (ψ : CVector n)) :=
    (isNormalizedVector_iff_norm_eq_one _).mpr (by
      simpa only [Metric.mem_sphere, dist_zero_right, WithLp.toLp_ofLp] using ψ.property)
  have hInf : f χ = sInf {s : ℝ | ∃ ρ : CMatrix n, IsPureState ρ ∧
      s = vonNeumannEntropy (E.apply ρ)} := by
    apply le_antisymm
    · apply le_csInf hnonempty
      rintro s ⟨ρ, hρ, rfl⟩
      obtain ⟨v, hv, rfl⟩ := (isPureState_iff_exists_normalized_vectorProjector ρ).mp hρ
      let ψ : CSphere n := (normalizedVectorEquiv n) ⟨v, hv⟩
      have hψ : WithLp.ofLp (ψ : CVector n) = v := by
        simp [ψ, normalizedVectorEquiv]
      change f χ ≤ f ψ
      exact hχ (Set.mem_univ ψ)
    · apply csInf_le hbdd
      exact ⟨vectorProjector (WithLp.ofLp (χ : CVector n)),
        isPureState_vectorProjector (hpure χ), rfl⟩
  refine ⟨χ, ?_, fun ψ => hχ (Set.mem_univ ψ)⟩
  rw [minOutputEntropy_eq_sInf_pure hn E, ← hInf]

/-- Pure-input characterization of the bad-channel event.  This avoids any
measurability assertion for `minOutputEntropy` itself. -/
theorem badChannels_iff_exists_pure {n D : ℕ} (hn : 0 < n) (h : ℝ)
    (q : ChannelPoint n D) :
    q ∈ BadChannels h ↔ ∃ χ : CSphere n,
      vonNeumannEntropy ((randomDataOf q.1 q.2).complementChannel.apply
        (vectorProjector (WithLp.ofLp (χ : CVector n)))) ≤
        Real.log (D + 1) - h / (D + 1) := by
  let data := randomDataOf q.1 q.2
  change minOutputEntropy data.channel ≤ _ ↔ _
  rw [← data.minOutputEntropy_complementChannel hn]
  constructor
  · intro hmin
    obtain ⟨χ, hχ, _⟩ := exists_minOutputEntropy_pure hn data.complementChannel
    exact ⟨χ, hχ.symm.trans_le hmin⟩
  · rintro ⟨χ, hχ⟩
    have hnorm : IsNormalizedVector (WithLp.ofLp (χ : CVector n)) :=
      (isNormalizedVector_iff_norm_eq_one _).mpr (by
        simpa only [Metric.mem_sphere, dist_zero_right, WithLp.toLp_ofLp] using χ.property)
    exact (csInf_le (minOutputEntropy_valueSet_bddBelow data.complementChannel)
      ⟨vectorProjector (WithLp.ofLp (χ : CVector n)),
        isDensity_vectorProjector hnorm, rfl⟩).trans hχ

/-- The same pure-input characterization using the packaged random output. -/
theorem badChannels_iff_exists_output {n D : ℕ} (hn : 0 < n) (h : ℝ)
    (q : ChannelPoint n D) :
    q ∈ BadChannels h ↔ ∃ χ : CSphere n,
      vonNeumannEntropy (randomComplementOutputFixedInput χ q).1 ≤
        Real.log (D + 1) - h / (D + 1) := by
  rw [badChannels_iff_exists_pure hn]
  apply exists_congr
  intro χ
  have heq : (randomDataOf q.1 q.2).complementChannel.apply
      (vectorProjector (WithLp.ofLp (χ : CVector n))) =
      (randomComplementOutputFixedInput χ q).1 := by
    rw [randomComplementOutput_apply]
    rfl
  rw [heq]
  rfl

/-- The Gaussian Gram construction is continuous in its column vectors. -/
theorem continuous_gaussianGram {n d : ℕ} : Continuous (gaussianGram (n := n) (d := d)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hz : Continuous (fun z : Fin d → CVector n => (z i, z j)) :=
    (continuous_apply i).prodMk (continuous_apply j)
  exact (continuous_inner (𝕜 := ℂ) (E := CVector n)).comp hz

/-- Transposition is continuous on the density-state subtype. -/
theorem continuous_densityStateTranspose {d : ℕ} :
    Continuous (densityStateTranspose (d := d)) := by
  apply continuous_induced_rng.2
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact ((continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val))

/-- Continuity of the weighted Gram state on the simplex/direction product. -/
theorem continuous_weightedGram {n D : ℕ} : Continuous (weightedGram (n := n) (D := D)) := by
  apply continuous_induced_rng.2
  apply continuous_gaussianGram.comp
  apply continuous_pi
  intro i
  have hf : Continuous (fun q : ProbabilitySimplex (D + 1) × (Fin (D + 1) → CSphere n) =>
      Real.sqrt (q.1.1 i)) := Real.continuous_sqrt.comp
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
  have hg : Continuous (fun q : ProbabilitySimplex (D + 1) × (Fin (D + 1) → CSphere n) =>
      (q.2 i : CVector n)) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  exact hf.smul hg

/-- Joint continuity of a Haar unitary acting on a sphere point. -/
theorem continuous_unitarySphereAction_fkm {n : ℕ} :
    Continuous (fun p : MatrixUnitary n × CSphere n => unitarySphereAction p.1 p.2) := by
  apply continuous_induced_rng.2
  change Continuous (fun p : MatrixUnitary n × CSphere n =>
    unitaryAction p.1 (p.2 : CVector n))
  simp only [unitaryAction_apply]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).comp
    ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
      ((PiLp.continuous_ofLp 2 (fun _ : Fin n => ℂ)).comp
        (continuous_subtype_val.comp continuous_snd)))

/-- The transpose-correct complementary output is jointly continuous. -/
theorem continuous_randomComplementOutput {n D : ℕ} :
    Continuous (randomComplementOutput (n := n) (D := D)) := by
  let G : ChannelPoint n D × CSphere n → DensityState (D + 1) := fun q =>
    weightedGram (q.1.1, fun i => unitarySphereAction (q.1.2 i) q.2)
  have hG : Continuous G := by
    apply continuous_weightedGram.comp
    apply Continuous.prodMk (continuous_fst.comp continuous_fst)
    apply continuous_pi
    intro i
    apply continuous_induced_rng.2
    change Continuous (fun q : ChannelPoint n D × CSphere n =>
      unitaryAction (q.1.2 i) (q.2 : CVector n))
    simp only [unitaryAction_apply]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).comp
      (((continuous_subtype_val.comp
        ((continuous_apply i).comp (continuous_snd.comp continuous_fst))).matrix_mulVec)
        ((PiLp.continuous_ofLp 2 (fun _ : Fin n => ℂ)).comp
          (continuous_subtype_val.comp continuous_snd)))
  change Continuous (densityStateTranspose ∘ G)
  exact continuous_densityStateTranspose.comp hG

/-- Fixed-input complementary output is continuous in the channel and input. -/
theorem continuous_randomComplementOutputFixedInput {n D : ℕ} :
    Continuous (fun p : ChannelPoint n D × CSphere n =>
      randomComplementOutputFixedInput p.2 p.1) := by
  exact continuous_randomComplementOutput

/-- FKM operator-norm balls are closed, hence measurable. -/
theorem isClosed_Ball (b : ℝ) (n d : ℕ) : IsClosed (Ball b n d) := by
  apply isClosed_le
  · exact continuous_norm.comp (continuous_subtype_val.sub continuous_const)
  · exact continuous_const

theorem measurableSet_Ball (b : ℝ) (n d : ℕ) : MeasurableSet (Ball b n d) :=
  (isClosed_Ball b n d).measurableSet

/-- The good-input event is measurable for every channel realization. -/
theorem measurableSet_goodInputs {n D : ℕ} (_hn : 0 < n) (b : ℝ)
    (q : ChannelPoint n D) : MeasurableSet (GoodInputs b q) := by
  exact (continuous_randomComplementOutput.comp
    (continuous_const.prodMk continuous_id)).measurable (measurableSet_Ball b n (D + 1))

/-- Typicality is measurable by Fubini's measurability of product sections. -/
theorem measurableSet_Typical {n D : ℕ} (hn : 0 < n) (b : ℝ) :
    MeasurableSet (Typical b (n := n) (D := D)) := by
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let K : Set (ChannelPoint n D × CSphere n) := randomComplementOutput ⁻¹' Ball b n (D + 1)
  have hK : MeasurableSet K := measurable_randomComplementOutput (measurableSet_Ball b n (D + 1))
  change MeasurableSet {q : ChannelPoint n D |
    (1 : ℝ≥0∞) / 2 ≤ complexSphereMeasure n (GoodInputs b q)}
  have hm : Measurable (fun q : ChannelPoint n D => complexSphereMeasure n (GoodInputs b q)) := by
    change Measurable (fun q : ChannelPoint n D => complexSphereMeasure n (Prod.mk q ⁻¹' K))
    exact measurable_measure_prodMk_left hK
  exact measurableSet_le measurable_const hm

/-- Entropy is continuous on the compact density-state subtype. -/
theorem continuous_entropy_densityState (d : ℕ) :
    Continuous (fun ρ : DensityState d => vonNeumannEntropy ρ.1) := by
  rw [← continuousOn_univ]
  exact (continuousOn_vonNeumannEntropy d).comp continuous_subtype_val.continuousOn
    (fun ρ _ => ρ.2)

/-- The low-entropy center set is closed. -/
theorem isClosed_lowEntropy (h : ℝ) (d : ℕ) : IsClosed (LowEntropy h d) := by
  exact isClosed_le (continuous_entropy_densityState d) continuous_const

/-- The density-state universe is compact. -/
theorem isCompact_densityState_univ (d : ℕ) :
    IsCompact (Set.univ : Set (DensityState d)) := by
  let _ : CompactSpace (DensityState d) :=
    isCompact_iff_compactSpace.mp (isCompact_stateSet d)
  exact isCompact_univ

/-- The segment parameters for which the convex combination is a state. -/
abbrev SegmentParameter (γ : ℝ) :=
  {r : ℝ // r ∈ Set.Icc γ 1 ∧ r ∈ Set.Icc 0 1}

theorem isCompact_segmentParameter_univ (γ : ℝ) :
    IsCompact (Set.univ : Set (SegmentParameter γ)) := by
  let _ : CompactSpace (SegmentParameter γ) := isCompact_iff_compactSpace.mp
    (isCompact_Icc.inter isCompact_Icc)
  exact isCompact_univ

/-- Convex combination is continuous in its segment parameter. -/
theorem continuous_mixState {d : ℕ} (γ : ℝ) (ρ : DensityState d) :
    Continuous (fun r : SegmentParameter γ =>
      mixState ρ r.1 r.2.2.1 r.2.1.2) := by
  apply continuous_induced_rng.2
  exact (continuous_subtype_val.smul continuous_const).add
    ((continuous_const.sub continuous_subtype_val).smul continuous_const)

/-- `Y(ρ)` is compact, hence closed. -/
theorem isCompact_Y (γ : ℝ) {d : ℕ} (ρ : DensityState d) : IsCompact (Y γ ρ) := by
  let _ : CompactSpace (SegmentParameter γ) := isCompact_iff_compactSpace.mp
    (isCompact_Icc.inter isCompact_Icc)
  have heq : Y γ ρ = Set.range (fun r : SegmentParameter γ =>
      mixState ρ r.1 r.2.2.1 r.2.1.2) := by
    ext τ
    constructor
    · rintro ⟨r, hr, hr0, rfl⟩
      exact ⟨⟨r, hr, hr0, hr.2⟩, rfl⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r.1, r.2.1, r.2.2.1, rfl⟩
  rw [heq]
  exact isCompact_range (continuous_mixState γ ρ)

theorem isClosed_Y (γ : ℝ) {d : ℕ} (ρ : DensityState d) : IsClosed (Y γ ρ) :=
  (isCompact_Y γ ρ).isClosed

/-- Tubes are closed by projection of a closed relation along the compact
segment-parameter fiber. -/
theorem isClosed_Tube (γ b t : ℝ) (n : ℕ) {d : ℕ} (ρ : DensityState d) :
    IsClosed (Tube γ b t n ρ) := by
  let _ : CompactSpace (SegmentParameter γ) := isCompact_iff_compactSpace.mp
    (isCompact_Icc.inter isCompact_Icc)
  let S : Set (DensityState d × SegmentParameter γ) :=
    {p | ‖p.1.1 - (mixState ρ p.2.1 p.2.2.2.1 p.2.2.1.2).1‖ ≤
      t * Real.sqrt (d * Real.log n / n)}
  have hcont : Continuous (fun p : DensityState d × SegmentParameter γ =>
      p.1.1 - (mixState ρ p.2.1 p.2.2.2.1 p.2.2.1.2).1) := by
    exact continuous_subtype_val.comp continuous_fst |>.sub
      ((continuous_subtype_val.comp (continuous_mixState γ ρ)).comp continuous_snd)
  have hS : IsClosed S := isClosed_le (continuous_norm.comp hcont) continuous_const
  have heq : Tube γ b t n ρ = Prod.fst '' S := by
    ext θ
    constructor
    · rintro ⟨r, hr, hr0, hθ⟩
      exact ⟨(θ, ⟨r, hr, hr0, hr.2⟩), hθ, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2.1, p.2.2.1, p.2.2.2.1, hp⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace S hS

theorem measurableSet_Tube (γ b t : ℝ) (n : ℕ) {d : ℕ} (ρ : DensityState d) :
    MeasurableSet (Tube γ b t n ρ) := (isClosed_Tube γ b t n ρ).measurableSet

/-- The union of low-entropy tubes is closed by compact-fiber projection. -/
theorem isClosed_TubeUnion (γ b h t : ℝ) (n d : ℕ) :
    IsClosed (TubeUnion γ b h t n d) := by
  let _ : CompactSpace (SegmentParameter γ) := isCompact_iff_compactSpace.mp
    (isCompact_Icc.inter isCompact_Icc)
  let _ : CompactSpace (DensityState d) :=
    isCompact_iff_compactSpace.mp (isCompact_stateSet d)
  let S : Set (DensityState d × (DensityState d × SegmentParameter γ)) :=
    {p | p.2.1 ∈ LowEntropy h d ∧
      ‖p.1.1 - (mixState p.2.1 p.2.2.1 p.2.2.2.2.1 p.2.2.2.1.2).1‖ ≤
        t * Real.sqrt (d * Real.log n / n)}
  have hmix : Continuous (fun p : DensityState d × (DensityState d × SegmentParameter γ) =>
      (mixState p.2.1 p.2.2.1 p.2.2.2.2.1 p.2.2.2.1.2).1) := by
    have hr : Continuous (fun p : DensityState d × (DensityState d × SegmentParameter γ) =>
        (p.2.2.1 : ℝ)) := continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    have hρ : Continuous (fun p : DensityState d × (DensityState d × SegmentParameter γ) =>
        p.2.1.1) := continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    exact (hr.smul hρ).add ((continuous_const.sub hr).smul continuous_const)
  have hnorm : Continuous (fun p : DensityState d × (DensityState d × SegmentParameter γ) =>
      ‖p.1.1 - (mixState p.2.1 p.2.2.1 p.2.2.2.2.1 p.2.2.2.1.2).1‖) :=
    continuous_norm.comp ((continuous_subtype_val.comp continuous_fst).sub hmix)
  have hS : IsClosed S :=
    ((isClosed_lowEntropy h d).preimage (continuous_fst.comp continuous_snd)).inter
      (isClosed_le hnorm continuous_const)
  have heq : TubeUnion γ b h t n d = Prod.fst '' S := by
    ext θ
    constructor
    · rintro ⟨ρ, hρ, r, hr, hr0, hθ⟩
      exact ⟨(θ, ρ, ⟨r, hr, hr0, hr.2⟩), ⟨hρ, hθ⟩, rfl⟩
    · rintro ⟨p, ⟨hρ, hp⟩, rfl⟩
      exact ⟨p.2.1, hρ, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, hp⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace S hS

theorem measurableSet_TubeUnion (γ b h t : ℝ) (n d : ℕ) :
    MeasurableSet (TubeUnion γ b h t n d) := (isClosed_TubeUnion γ b h t n d).measurableSet

/-- The joint low-entropy event is measurable. -/
theorem measurableSet_jointLowEntropy (γ b h t : ℝ) {n D : ℕ} :
    MeasurableSet (JointLowEntropy γ b h t (n := n) (D := D)) :=
  measurable_randomComplementOutput (measurableSet_TubeUnion γ b h t n (D + 1))

/-- Bad channels form a closed set, obtained by projecting the closed
pure-input inequality along the compact sphere. -/
theorem isClosed_BadChannels {n D : ℕ} (hn : 0 < n) (h : ℝ) :
    IsClosed (BadChannels h (n := n) (D := D)) := by
  let S : Set (ChannelPoint n D × CSphere n) :=
    {p | vonNeumannEntropy (randomComplementOutput p).1 ≤ Real.log (D + 1) - h / (D + 1)}
  have hS : IsClosed S := isClosed_le
    ((continuous_entropy_densityState (D + 1)).comp continuous_randomComplementOutput)
    continuous_const
  have heq : BadChannels h = Prod.fst '' S := by
    ext q
    rw [badChannels_iff_exists_output hn]
    constructor
    · rintro ⟨χ, hχ⟩
      exact ⟨(q, χ), hχ, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2, hp⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace S hS

theorem measurableSet_BadChannels {n D : ℕ} (hn : 0 < n) (h : ℝ) :
    MeasurableSet (BadChannels h (n := n) (D := D)) := (isClosed_BadChannels hn h).measurableSet

end

end Tensorization.FKM
