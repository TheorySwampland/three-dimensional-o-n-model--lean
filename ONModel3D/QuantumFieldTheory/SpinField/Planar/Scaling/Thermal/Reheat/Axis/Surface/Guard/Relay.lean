module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Corner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Hole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Relay
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard

/-! Use the same free cube and the row's magnetic unit for the
annulus comparison, independently of the opposite panel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard

open Filter StatisticalMechanics PhaseDiagram

theorem relay (htw : Current.BoundedTwist) : Relay := by
  intro k ε hε
  obtain ⟨L,d,hL,hd,h⟩ := Sheet.relay htw k 1 ε hε
  refine ⟨L,d,hL,hd,?_⟩
  filter_upwards [h] with r hr β hb o J n hJ hn
  have hν := Detect.Row.of_band β
  let _ : Detect.Coupling (β:ℝ) := ⟨hν.pos,hν.le⟩
  exact hr β _ hν hb o J (box n) XY.aligned hJ hn

theorem corner (htw : Current.BoundedTwist) : Corner := corner_of_relay htw (relay htw)

theorem across (htw : Current.BoundedTwist) : Across := by
  obtain ⟨η,hη,c,hc,C,_,hg⟩ := Length.Remote.growth htw
  exact Hole.unit htw hg hη hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard
