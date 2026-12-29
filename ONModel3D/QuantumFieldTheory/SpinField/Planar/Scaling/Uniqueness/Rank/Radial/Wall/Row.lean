module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Component
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Probe

/-! Local readouts and magnetic cylinders. Splitting each vector
window uses both scalar colours in the same physical region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall

open Critical Critical.Interaction MeasureTheory
open QFTInfra.Foundation (Point)
open Planar.Recovery.Layer.Match.Sphere (Row)
open Planar.Recovery.Strong.Magnetic (info evaluate)
open Stress.Geometry.Probe (component_compact component_support)

variable {R : Row} {U : Set (Point 2)}

theorem cylinder {Y : Field 2 → ℝ} (h : Planar.Recovery.Strong.Exterior.Cylinder U Y) :
    ∃ R : Row, Supported U R ∧ R.apply = Y := by
  obtain ⟨s,P,rfl⟩ := h
  let R : Row := {
    index := (↥s × Fin 2)
    color := Prod.snd
    test := fun i => projectTest (N := 2) i.2 i.1.val.val
    rule := fun z => P (fun i => ∑ j, z (i,j))
    continuous := P.continuous.comp (continuous_pi fun i =>
      continuous_finsetSum _ fun j _ => continuous_apply (i,j)) }
  refine ⟨R,⟨fun i => hasCompactSupport_projectTest i.1.val.property.1 i.2,
    fun i => (tsupport_projectTest_subset _ _).trans i.1.val.property.2⟩,?_⟩
  funext ω
  apply congrArg P
  funext i
  change (∑ j : Fin (2:ℕ+), ω (componentTest j (projectTest (N := 2) j i.val.val))) =
    ω i.val.val
  rw [← map_sum,sum_component_project]

theorem Supported.measurable (h : Supported U R) : Measurable[info U] R.apply := by
  let _ : MeasurableSpace (Field 2) := info U
  refine R.continuous.measurable.comp (Measurable.of_eval fun i => ?_)
  exact evaluate (component_compact (R.color i) (h.1 i))
    ((component_support _ _).trans (h.2 i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall
end
