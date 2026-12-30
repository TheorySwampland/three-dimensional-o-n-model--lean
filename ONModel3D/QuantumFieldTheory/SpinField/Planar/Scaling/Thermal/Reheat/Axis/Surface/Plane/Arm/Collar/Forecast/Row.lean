module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Forecast.Row

/-! Projection on the complement of a thermal window, in the finite
row with its actual Gibbs weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Critical Filter MeasureTheory
open Equator.Loop.Time.Light (Index Patch)
open Equator.Loop.Time.Light.Wave (rest)
open Equator.Plane (data)
open Planar.Recovery.Plane.Contact (planePosition)
open Planar.Recovery.Plane.Hole (Reading)

export Planar.Recovery.Plane.Arm.Collar (expected waves wave_outside outside_measurable
  record_le distance_add sites_finite)

variable (β : ℕ → Length.Band)

/-- The finite conditional mean given all digits outside a region. -/
def predicted (a : ℕ → Spacing) (D : Set ℂ) (f : Law.FunctionSpace) : Law.FunctionSpace :=
  fun p w => Planar.Recovery.Plane.Hole.Forecast.forecast (data (Surface.sample (β p.1) p.2.1))
    (Law.bits_le a D p) (f p) (rest (Law.bits a D p) w)

def loss (a : ℕ → Spacing) (D : Set ℂ) (b : Reading) (p : Index) : ℝ :=
  ∑ w : Law.Words p, Law.mass β p w * (b.wave p w - predicted β a D (waves b) p w)^2

theorem loss_add (a : ℕ → Spacing) (D : Set ℂ) (b c : Reading) (p : Index)
    (hc : ∀ k ∈ c.s, planePosition (a p.1) k.1 ∉ D) :
    (∑ w : Law.Words p, Law.mass β p w * (b.wave p w - c.wave p w)^2) = loss β a D b p +
      ∑ w : Law.Words p, Law.mass β p w * (predicted β a D (waves b) p w - c.wave p w)^2 := by
  obtain ⟨g,_,hg⟩ := wave_outside a D c p hc
  simp only [hg]
  exact Planar.Recovery.Plane.Arm.Predict.variance (data (Surface.sample (β p.1) p.2.1))
    (Law.bits_le a D p) (b.wave p) g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar
end
