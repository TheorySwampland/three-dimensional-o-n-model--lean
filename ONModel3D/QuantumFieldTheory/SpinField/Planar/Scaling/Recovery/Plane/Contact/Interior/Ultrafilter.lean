module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Topology.Basic

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact.Interior

open Filter
open scoped Topology

/-- Orthogonal projections choose a single family of approximants for all ultrafilters
below the observation filter. -/
theorem approximate {ι E : Type*} {l : Filter ι} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : ι → Submodule ℝ E)
    [∀ i, (L i).HasOrthogonalProjection] (x : E)
    (h : ∀ U : Ultrafilter ι, (U : Filter ι) ≤ l →
      ∃ v : ι → E, (∀ i, v i ∈ L i) ∧ Tendsto v U (𝓝 x)) :
    ∃ y : ι → E, (∀ i, y i ∈ L i) ∧ Tendsto y l (𝓝 x) := by
  refine ⟨fun i => (L i).starProjection x,
    fun i => Submodule.starProjection_apply_mem _ _,?_⟩
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun U hu => ?_
  obtain ⟨v,hv,ht⟩ := h U hu
  have hd := (tendsto_const_nhds (x := x)).dist ht
  have he := ht.dist (tendsto_const_nhds (x := x))
  rw [dist_self] at hd he
  have hf := hd.add he
  rw [zero_add] at hf
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hf
  refine (dist_triangle _ (v i) x).trans (add_le_add ?_ le_rfl)
  have hp := (L i).norm_starProjection_apply_le (x - v i)
  rw [map_sub,Submodule.starProjection_eq_self_iff.mpr (hv i)] at hp
  simpa only [dist_eq_norm] using hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact.Interior
end
