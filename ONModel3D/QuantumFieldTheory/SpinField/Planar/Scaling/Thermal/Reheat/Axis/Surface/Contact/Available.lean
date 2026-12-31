module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact.Transport.Grids
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Geo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Coupling.Result
import Mathlib.Tactic.NormNum

/-! Each limit law has a complete set of thermal observation grids.
For each grid, use a single calibration of the physical readings
throughout the moving aperture comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact

open Critical Filter NonGaussian MeasureTheory
open Equator.Loop.Time.Light.Plane (nested)
open scoped Topology

variable {S : LatticeFamily} {X : FieldLaw 2} {η c L : ℝ}

theorem available (htw : Current.BoundedTwist) (hS : IsRawField S)
    (hg : Growth η c L) (hη : 0 < η) (hc : 0 < c) (hL : 0 < L) : Available S X := by
  apply available_of_grids htw
  intro b a z h t ht he
  obtain ⟨ρ,hρ,π,G,r⟩ := Surface.exists_realization hS h
  have : ((atTop : Filter ℕ).curry (atTop : Filter ℕ)).NeBot := by
    refine ⟨fun h₀ => ?_⟩
    have hf : ∀ᶠ _ in (atTop : Filter ℕ).curry (atTop : Filter ℕ), False := by rw [h₀]; trivial
    exact (eventually_curry_iff.mp hf).exists.choose_spec.exists.choose_spec
  obtain ⟨W,hW⟩ := exists_ultrafilter_le ((atTop : Filter ℕ).curry (atTop : Filter ℕ))
  intro U hu
  obtain ⟨P,hs,hg⟩ := Plane.geo r hS h hu hW ht he hg hη hc hL
  exact ⟨nested U W,_,_,_,_,hs,P.model,hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact
end
