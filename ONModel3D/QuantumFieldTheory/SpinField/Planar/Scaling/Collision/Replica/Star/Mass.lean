module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star.Mass.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star.Mass.Series

/-! The relative vacuum weight of the graph with two independent leaves
is bounded by the weight of the combined two-layer perturbation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)

theorem mass_star (v w : I → ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    vacuum (star g v w hv hw) 1 / vacuum g 1 ^ 3 ≤ mass g (v+w) := by
  rw [vacuum_mix g v w hv hw, mass_add_mix g v w]
  exact mass_mix_le g v w hv hw

theorem reading_le_mass (v w : I → ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) (p n s t h l : I → ℕ) :
    reading g v w hv hw p n s t h l ≤ mass g (v+w) :=
  (reading_le_vacuum g v w hv hw p n s t h l).trans (mass_star g v w hv hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star
