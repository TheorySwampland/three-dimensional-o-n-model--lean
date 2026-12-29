module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.FromFilter

/-! Exterior commutation and protected balls for the physical plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open Set Filter MeasureTheory StatisticalMechanics
open Light.Plane (nested_le)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

/-- The signed and sparse tests on the actual infinite plane. -/
theorem filters : FilterEstimate hν :=
  Average.Defect.Estimate.filter estimate hν

/-- Same-time locality against the full exterior in the physical representation. -/
theorem exterior_actual (ht : Tendsto t U atTop) :
    Surface.ExteriorTest hν (nested_le U hW) ht :=
  exterior_test hν hW ht (filters hν).exterior

/-- The real-time commutator vanishes on a neighborhood of zero. -/
theorem timed_actual (ht : Tendsto t U atTop) :
    Surface.TimedExterior hν (nested_le U hW) ht :=
  timed_exterior hν hW ht (filters hν).sparse

/-- Every nonempty open window contains a ball protected for a positive time. -/
theorem room_actual (ht : Tendsto t U atTop) {D : Set ℂ} (hd : IsOpen D) (hn : D.Nonempty) :
    Recovery.Plane.Protect.Room hν hW ht D :=
  room hν hW ht (filters hν).sparse hd hn

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
