module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Result

/-! The physical open unit disc has the aligned exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Margin

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Contact.Outer (sites)
open Scaling.Equator.Contact.Outer.Multiply
open Scaling.Equator.Loop.Time
open Light.Plane (nested nested_le realize localNet)

theorem localized {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ}
    (ht : Tendsto t U atTop) :
    Light.Recover.Localized (nested U W) (realize hν (nested_le U hW) ht)
      (Rows.patch (sites t alignedPose (Metric.ball (0 : ℂ) 1)))
      (localNet hν (nested_le U hW) ht (Metric.ball (0 : ℂ) 1)) := by
  let D := Metric.ball (0 : ℂ) 1
  let Q := Rows.patch (sites t alignedPose D)
  have hD : Sweep.Window D := ⟨Metric.isOpen_ball.measurableSet, Metric.isBounded_ball⟩
  exact Lower.Surface.ExteriorTest.localized («P» := Q)
    (Lower.Duality.exterior_actual hν hW ht) Metric.isOpen_ball hD
    (Rows.patch_fit (nested_le U hW) (sites t alignedPose D))
    (.of_forall fun _ => Finset.Subset.refl _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Margin
end
