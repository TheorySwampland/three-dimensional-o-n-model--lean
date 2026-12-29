module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Record

/-! A bounded scalar readout with a fixed finite list of colors
and real windows supported in the prescribed region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Critical QFTInfra.Foundation

def annulus : Set (Point 2) := {x | 2 < ‖x‖ ∧ ‖x‖ < 91/10}

def outside : Set (Point 2) := {x | 1 < ‖x‖}

structure Cell (D : Set (Point 2)) where
  n : ℕ
  color : Fin n → Fin 2
  test : Fin n → RealTest
  inside : ∀ i, HasCompactSupport ⇑(test i) ∧ tsupport ⇑(test i) ⊆ D
  rule : (Fin n → ℝ) → ℝ
  continuous : Continuous rule
  bound : ∀ x, |rule x| ≤ 1

def Cell.row {D : Set (Point 2)} (X : Cell D) : Planar.Recovery.Layer.Match.Sphere.Row where
  index := Fin X.n
  color := X.color
  test := X.test
  rule := X.rule
  continuous := X.continuous

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
