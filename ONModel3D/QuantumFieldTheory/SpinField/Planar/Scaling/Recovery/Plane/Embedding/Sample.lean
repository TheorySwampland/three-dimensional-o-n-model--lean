module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Pull
public import UniqueCFT.Entropy.Planar.Space

/-! The adjoint of the sampled inclusion gives a contraction back to
the true record. Upon pullback this is the coupled projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding

open MeasureTheory Filter Submodule Transport
open scoped Topology ComplexInnerProductSpace

variable {Ξ Ω : Type*} {I : MeasurableSpace Ω} [mΞ : MeasurableSpace Ξ] [m : MeasurableSpace Ω]
    {ρ : Measure Ξ} {ν : Measure Ω} {s : Ξ → Ω}

def sample (hs : MeasurePreserving s ρ ν) (hi : I ≤ m) :
    Lp ℂ 2 ρ →L[ℂ] ↥(subspace ν hi) :=
  (insert hs hi).toContinuousLinearMap.adjoint

theorem sampled (hs : MeasurePreserving s ρ ν) (hi : I ≤ m) (x : Lp ℂ 2 ρ) :
    insert hs hi (sample hs hi x) = (subspace ρ (pulled_le hs hi)).starProjection x := by
  symm
  refine eq_starProjection_of_mem_of_inner_eq_zero (insert_mem hs hi _) ?_
  intro y hy
  obtain ⟨v,rfl⟩ := factor hs hi hy
  rw [inner_sub_left,(insert hs hi).inner_map_map,sub_eq_zero]
  exact (ContinuousLinearMap.adjoint_inner_left (insert hs hi).toContinuousLinearMap v x).symm

theorem sample_bound (hs : MeasurePreserving s ρ ν) (hi : I ≤ m) (x : Lp ℂ 2 ρ) :
    ‖sample hs hi x‖ ≤ ‖x‖ := by
  rw [← (insert hs hi).norm_map,sampled]
  exact (subspace ρ (pulled_le hs hi)).norm_starProjection_apply_le x

theorem sample_left (hs : MeasurePreserving s ρ ν) (hi : I ≤ m) (x : subspace ν hi) :
    sample hs hi (insert hs hi x) = x := by
  apply (insert hs hi).injective
  rw [sampled,starProjection_eq_self_iff]
  exact insert_mem hs hi x

theorem insert_vacuum [IsFiniteMeasure ν] (hs : MeasurePreserving s ρ ν) (hi : I ≤ m) :
    ⇑(insert hs hi (UniqueCFT.Entropy.Planar.vacuum I ν)) =ᵐ[ρ] fun _ => (1 : ℂ) :=
  (Lp.coeFn_compMeasurePreserving _ hs).trans
    (hs.quasiMeasurePreserving.ae_eq_comp (UniqueCFT.Entropy.Planar.vacuum_ae I ν))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding
end
