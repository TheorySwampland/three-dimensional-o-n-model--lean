module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Pin

/-! The vacuum of the vector model at given squared radii does not depend on the colour
plane which is used to write it as a mixture of planar vacua. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open MeasureTheory Set
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain (Z measurable_Z)
open QuantumFieldTheory.SpinField.Critical.Charge (Transverse Residual)
open Duration.Cut Graph.Bridge

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j a b : Fin N}

/-- An isometry between the transverse spaces of two planes. -/
def carry (h : i ≠ j) (h' : a ≠ b) : Transverse i j ≃ₗᵢ[ℝ] Transverse a b :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivOfCardEq (by
    have h₁ := card_residual h
    have h₂ := card_residual h'
    omega))

theorem vacancy_plane (g : Bridge.Graph I E) (h : i ≠ j) (h' : a ≠ b) :
    vacancy g i j = vacancy g a b := by
  let U := carry h h'
  have hm : MeasurePreserving (fun (τ : I → Transverse i j) x => U (τ x))
      (flat I i j) (flat I a b) :=
    measurePreserving_pi (fun _ => volume) (fun _ => volume) fun _ => U.measurePreserving
  funext r
  rw [vacancy, vacancy, blend, blend, ← hm.lintegral_comp
    (measurable_slice (measurable_tilt g continuous_const) (measurable_Z g) r)]
  refine lintegral_congr fun τ => ?_
  have hr : rest r (fun x => U (τ x)) = rest r τ := by
    funext x
    simp only [rest, LinearIsometryEquiv.norm_map]
  have ht : tilt g (fun _ => 1) (fun x => U (τ x)) = tilt g (fun _ => 1) τ := by
    simp only [tilt, drift, LinearIsometryEquiv.inner_map_map]
  by_cases hs : τ ∈ inside r
  · have hs' : (fun x => U (τ x)) ∈ inside r := fun x => by
      rw [LinearIsometryEquiv.norm_map]
      exact hs x
    rw [indicator_of_mem hs, indicator_of_mem hs', hr, ht]
  · have hs' : (fun x => U (τ x)) ∉ inside r := fun hn => hs fun x => by
      have := hn x
      rwa [LinearIsometryEquiv.norm_map] at this
    rw [indicator_of_notMem hs, indicator_of_notMem hs']

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
