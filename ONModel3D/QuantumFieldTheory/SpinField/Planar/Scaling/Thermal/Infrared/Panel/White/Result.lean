module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Trial.Construct
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Realize the two-way white-strip prediction along any thermal
realization whose mass in mesh units tends to zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White

open Critical NonGaussian Scaling QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

variable {S : LatticeFamily} {Y : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing}

/-- A single rate works on the tail of the actual temperature rows. -/
theorem thermal_step (h : Reheat.Realization S b a z Y) :
    Panel.Step (fun i => XY.freeState (b i)) a := by
  obtain ⟨p,ξ,hp,hξ,hξ',h₁,ht⟩ := Trials.construct Current.bounded_twist
  exact ht.step Current.bounded_twist hp hξ hξ' h₁ h

/-- The same annular measurement compares the two separated records
in either direction, with any choice of finite exterior cutoffs. -/
theorem measured (h : Reheat.Realization S b a z Y) (R : ℕ → ℕ) :
    Panel.Measured (fun i => XY.freeState (b i)) a (Panel.inner a) (Panel.outer a R) := by
  obtain ⟨_,_,_,_,_,_,hg⟩ := Length.Remote.growth Current.bounded_twist
  exact Panel.step h hg (thermal_step h) R

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White
