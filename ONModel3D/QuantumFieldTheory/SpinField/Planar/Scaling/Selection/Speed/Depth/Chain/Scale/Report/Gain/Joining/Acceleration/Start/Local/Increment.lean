module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Discount

/-! An inward arm contributes exactly its depth to the number of marks.
Clipping is irrelevant wherever the density can contribute. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

open Network.Volume (Space)

namespace Placement

variable {c : ℝ} (hc : 1 ≤ c) (p : Placement F u r U T b) (w : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X))

include p in
theorem output_depth (i : Fin F.ends.count) (n : ℕ) (y : Space) (hy : y ∈ region r X)
    (hv : (w.val,y) ∈ vacant F T b) :
    Row.depth (output i T b n w y).2 = Row.depth w + n := by
  rw [Row.depth,(p.support (w := w) (Finset.Subset.refl _) w.property hy hv i n).1,
    added,count_join,branch_marks]
  rfl

include p in
theorem reduced_integral (i : Fin F.ends.count) (a : Wide) (n : ℕ) :
    (∫ y in region r X, restrictDensity F i T b a n (w.val,y) *
        Row.testAt hc (Row.depth w) f (output i T b n w y)) =
    (c⁻¹)^n * ∫ y in region r X,
      restrictDensity F i T b a n (w.val,y) * f (output i T b n w y) := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (region_measurable r X) ?_
  intro y hy
  change restrictDensity F i T b a n (w.val,y) *
    Row.testAt hc (Row.depth w) f (output i T b n w y) = (c⁻¹)^n *
      (restrictDensity F i T b a n (w.val,y) * f (output i T b n w y))
  by_cases hv : (w.val,y) ∈ vacant F T b
  · rw [Row.testAt_apply,p.output_depth w i n y hy hv,Nat.add_sub_cancel_left,mul_left_comm]
  rw [restrictDensity,Set.indicator_of_notMem hv,zero_mul,zero_mul,mul_zero]

theorem reduced_scalar (y : Space) :
    Row.testAt hc (Row.depth w) f (site r y,w) = f (site r y,w) := by
  rw [Row.testAt_apply]
  simp only [Nat.sub_self,pow_zero,one_mul]

end Placement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
