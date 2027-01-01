module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Bulk

/-! Exterior of the physical hull from its first distant radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip

open Network Network.Flow
open QFTInfra.Foundation (Point radius)
open MeasureTheory

variable {κ : Type} {F : Network.Flow.Frame κ} {N : Tuning κ} {g : Sphere} {y : Point 2}

def tail (F : Network.Flow.Frame κ) (N : Tuning κ) (g : Sphere) :=
  {y | g.2.val*F.period^N.hollow ≤ radius (y-g.1)}

theorem measurable_tail (F : Network.Flow.Frame κ) (N : Tuning κ) (g : Sphere) :
    MeasurableSet (tail F N g) := measurableSet_le measurable_const
  ((Stress.Geometry.continuous_radius.comp (continuous_id.sub continuous_const)).measurable)

theorem tail_le (hy : y ∈ tail F N g) : g.2.val ≤ radius (y-g.1) :=
  (le_mul_of_one_le_right g.2.property.le (one_le_pow₀ F.period_gt.le)).trans hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Clip
end
