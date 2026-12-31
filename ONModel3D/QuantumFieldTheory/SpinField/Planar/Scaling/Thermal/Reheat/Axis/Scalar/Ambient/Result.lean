module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Ends
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Null.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Geo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Estimates

/-! Construct a single ambient spacetime for each heated endpoint and close the thermal alternative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory
open Axis.Surface (exists_realization)
open Axis.Surface.Plane (geo)
open Axis.Surface.Plane.Null (physical_surface)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

theorem calm_surface (htw : Current.BoundedTwist) (hS : IsRawField S) : CalmSurface S := by
  intro η c C hg hη hc hC Q b a z t h ht he hcalm
  have hu := Ultrafilter.of_le (atTop : Filter ℕ)
  have : ((atTop : Filter ℕ).curry (atTop : Filter ℕ)).NeBot := by
    refine ⟨fun h₀ => ?_⟩
    have hf : ∀ᶠ _ in (atTop : Filter ℕ).curry (atTop : Filter ℕ), False := by rw [h₀]; trivial
    exact (eventually_curry_iff.mp hf).exists.choose_spec.exists.choose_spec
  obtain ⟨W,hW⟩ := exists_ultrafilter_le ((atTop : Filter ℕ).curry (atTop : Filter ℕ))
  obtain ⟨ρ,hρ,π,G,r⟩ := exists_realization hS h
  let := hρ
  obtain ⟨P,hs,g⟩ := geo r hS h hu hW ht he hg hη hc hC
  let := hs
  obtain ⟨g⟩ := g
  obtain ⟨X⟩ := g.calm_spacetime htw h he hu hcalm
  exact physical_surface r hS h hu hW ht he hg hη hc hC P X

theorem input {hS : IsRawField S} (b : Heated.Insertion.Base ν S hS p)
    (he : Heated.Rigid.EndpointEstimate ν S p) : Uniqueness.ThermalInput ν S p hS :=
  input_of_calm b (calm_surface Current.bounded_twist hS) he (calm_ends Current.bounded_twist hS)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end
