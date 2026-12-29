module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Clock.Square

/-! Retain the terminal radii of the actual temperature row in the
overflow test and use the same graph for both endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open Long.Cone.Calm
open StatisticalMechanics.PhaseDiagram
open Scaling.Record
open Contact (Annulus clock)
open Current.Twist.Row.Aperture
open scoped ENNReal Classical

variable (b : Length.Band)
local notation "ν" => XY.freeState b

def highWord (V : Annulus) (N j k : ℕ) (τ : ℝ) (e : Site × Site) (x : Site)
    (w : List ↥(box N)) : ℝ≥0∞ :=
  if h : e.1 ∈ box N ∧ e.2 ∈ box N ∧ x ∈ box N then
    Marked.read (Clock.graph b N) 1 ⟨e.1,h.1⟩ ⟨e.2,h.2.1⟩
      (fun r => if Chosen.Overflow ν V j k τ r then ENNReal.ofReal (1-r ⟨x,h.2.2⟩) else 0) w
  else 0

def highMass (V : Annulus) (N j k : ℕ) (τ : ℝ) : ℝ≥0∞ :=
  ∑ x ∈ Contact.region V j, ∑ e ∈ Length.ends (V.a/2) (V.A+V.a/2) j x,
    ∑' w, ENNReal.ofReal (Contact.unit ν j) * highWord b V N j k τ e x w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty
end
