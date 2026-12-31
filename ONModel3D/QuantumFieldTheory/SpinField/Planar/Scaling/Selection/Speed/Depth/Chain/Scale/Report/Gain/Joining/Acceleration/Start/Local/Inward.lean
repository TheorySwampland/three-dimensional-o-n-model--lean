module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Sum

/-! Sum all depths of a single inward arm before any exterior test.
The geometric allowance is independent of the support and the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

def armCost (F : Frame κ) (i : Fin F.ends.count) (T b r : ℝ) :=
  bill F b r * (charge F i T b * (1 - 1/4)⁻¹)

theorem arm_hasSum (F : Frame κ) (i : Fin F.ends.count) (T b r : ℝ) :
    HasSum (fun n : ℕ => bill F b r * (charge F i T b * (1/4)^n)) (armCost F i T b r) :=
  ((hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num)).mul_left
    (charge F i T b)).mul_left (bill F b r)

namespace Placement

variable (p : Placement F u r U T b)

def inward (X : Finset Site) (i : Fin F.ends.count) (a : Wide) :
    Row F u r X (armCost F i T b r) :=
  Row.sum (fun n => (p.piece X i a n).row) (arm_hasSum F i T b r)

theorem inward_eval (i : Fin F.ends.count) (a : Wide)
    (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((p.inward X i a).run w) f =
      ∑' n, ∫ z in region r X, restrictDensity F i T b a n (w.val,z) * f (output i T b n w z) := by
  refine (Row.eval_sum (fun n => (p.piece X i a n).row) (arm_hasSum F i T b r) w f).trans ?_
  exact tsum_congr fun n => p.piece_eval i a n w f

end Placement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
