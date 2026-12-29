module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Read.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Event

/-! Complete digit observations generate the exact time-zero plane sigma algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge

open Filter MeasureTheory Set Real
open scoped Topology
open StatisticalMechanics PhaseDiagram
open CenterPlane
open Stiffness.Markov (level)
open UniqueCFT.Entropy

theorem place_surj {x : Site} (hx : x ∈ level 0 0) : ∃ i : Sweep.Site, place i = x := by
  refine ⟨![x 1,x 2],?_⟩
  funext j
  fin_cases j
  · exact (show x 0 = 0 from hx).symm
  · rfl
  rfl

theorem spin_from_word (i : Sweep.Site) :
    Measurable[MeasurableSpace.comap word inferInstance] (fun σ => σ (place i)) := by
  apply code_embedding.measurable_comp_iff.mp
  refine @Measurable.of_eval Config ℕ (fun _ => Bool)
    (MeasurableSpace.comap word inferInstance) _ _ fun k => ?_
  exact (measurable_pi_apply (i,k)).comp (comap_measurable word)

theorem keep_from_word (τ : Config) :
    Measurable[MeasurableSpace.comap word inferInstance] (keep (level 0 0) τ) := by
  refine @Measurable.of_eval Config Site (fun _ => Spin 2)
    (MeasurableSpace.comap word inferInstance) _ _ fun x => ?_
  by_cases hx : x ∈ level 0 0
  · simp only [keep_mem _ _ hx]
    obtain ⟨i,rfl⟩ := place_surj hx
    exact spin_from_word i
  simp only [keep,ContinuousMap.coe_mk,ite_eq_right hx]
  exact measurable_const

theorem exact_layer :
    MeasurableSpace.comap word inferInstance = observed 2 (level 0 0) := by
  refine le_antisymm (measurable_observed measurable_word ?_).comap_le ?_
  · intro σ τ h
    funext i
    rw [word,word,h (place i.1) (place_zero _)]
  intro E hE
  have he : keep (level 0 0) XY.aligned ⁻¹' E = E :=
    Set.ext fun σ => hE.2 _ _ (fun _ hx => keep_mem _ _ hx)
  rw [← he]
  exact keep_from_word _ hE.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge
end
