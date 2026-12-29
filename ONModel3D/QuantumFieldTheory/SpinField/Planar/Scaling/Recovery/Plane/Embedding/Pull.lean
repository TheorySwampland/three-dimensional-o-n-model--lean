module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Complex

/-! Pulling a record back along a measure-preserving map identifies
the record with the whole closed subspace on the sampled observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding

open MeasureTheory Filter Transport
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_project)
open scoped Topology ComplexInnerProductSpace

variable {Ξ Ω : Type*} {I : MeasurableSpace Ω} [mΞ : MeasurableSpace Ξ] [m : MeasurableSpace Ω]
    {ρ : Measure Ξ} {ν : Measure Ω} {s : Ξ → Ω}

abbrev subspace (ν : Measure Ω) (_h : I ≤ m) := lpMeas ℂ ℂ I 2 ν

instance subspace_complete (ν : Measure Ω) (hi : I ≤ m) :
    CompleteSpace ↥(subspace ν hi) := by
  let : Fact (I ≤ m) := ⟨hi⟩
  exact inferInstanceAs (CompleteSpace ↥(lpMeas ℂ ℂ I 2 ν))

abbrev pull (hs : MeasurePreserving s ρ ν) : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 ρ :=
  Lp.compMeasurePreservingₗᵢ ℂ s hs

abbrev insert (hs : MeasurePreserving s ρ ν) (hi : I ≤ m) :
    ↥(subspace ν hi) →ₗᵢ[ℂ] Lp ℂ 2 ρ :=
  (pull hs).comp (subspace ν hi).subtypeₗᵢ

theorem pull_complexVector (hs : MeasurePreserving s ρ ν) (u : Lp ℝ 2 ν) :
    pull hs (complexVector u) = complexVector (embed hs u) := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ hs).trans
    ((hs.quasiMeasurePreserving.ae_eq_comp (Complex.ofRealCLM.coeFn_compLp' u)).trans ?_)
  refine EventuallyEq.trans ?_ (Complex.ofRealCLM.coeFn_compLp' _).symm
  filter_upwards [Lp.coeFn_compMeasurePreserving u hs] with ξ h
  exact congrArg Complex.ofRealCLM h.symm

theorem projection_real (hi : I ≤ m) (u : Lp ℝ 2 ν) :
    (subspace ν hi).starProjection (complexVector u) =
      complexVector ((record ν hi).starProjection u) := by
  let : Fact (I ≤ m) := ⟨hi⟩
  exact complexVector_project u

theorem insert_mem (hs : MeasurePreserving s ρ ν) (hi : I ≤ m)
    (u : subspace ν hi) :
    insert hs hi u ∈ subspace ρ (pulled_le hs hi) := by
  obtain ⟨g,hg,he⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp u.property
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨g ∘ s,hg.comp_measurable (comap_measurable _),
      (Lp.coeFn_compMeasurePreserving u.val hs).trans (hs.quasiMeasurePreserving.ae_eq_comp he)⟩

theorem factor (hs : MeasurePreserving s ρ ν) (hi : I ≤ m)
    {u : Lp ℂ 2 ρ} (hu : u ∈ subspace ρ (pulled_le hs hi)) :
    ∃ v : subspace ν hi, insert hs hi v = u := by
  obtain ⟨g,hg,he⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hu
  obtain ⟨f,hf,rfl⟩ := Measurable.exists_eq_measurable_comp (mY := I) (f := s) hg.measurable
  have hm : MemLp f 2 ν := by
    rw [← hs.map_eq]
    exact (memLp_map_measure_iff ((hf.mono hi le_rfl).aestronglyMeasurable)
      hs.measurable.aemeasurable).mpr ((Lp.memLp u).ae_eq he)
  have hv : hm.toLp f ∈ subspace ν hi :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨f,hf.stronglyMeasurable,hm.coeFn_toLp⟩
  refine ⟨⟨_,hv⟩,Lp.ext ?_⟩
  exact (Lp.coeFn_compMeasurePreserving (hm.toLp f) hs).trans
    ((hs.quasiMeasurePreserving.ae_eq_comp hm.coeFn_toLp).trans he.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding
end
