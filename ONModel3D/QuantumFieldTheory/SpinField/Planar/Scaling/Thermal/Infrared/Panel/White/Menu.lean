module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Menu
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Use the same limiting field at each fixed dyadic depth to choose
the finite magnetic readings that work in both directions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White

open Critical Critical.Interaction QFTInfra.Foundation Moving

theorem menu {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {Y : FieldLaw 2} {Δ : ℝ} (hS : IsRawField S) (h : Reheat.Realization S b a z Y)
    (hs : Scales Y Δ) : Moving.Menu S b a z Δ := by
  obtain ⟨_,hη,_,hc,_,hC,hg⟩ := Length.Remote.growth Current.bounded_twist
  exact Moving.menu hS h hs hg hη hc hC fun j => measured (Moving.scale h hS hs (beat j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White
