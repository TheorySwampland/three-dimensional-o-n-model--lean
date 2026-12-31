module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Inward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Subtraction

/-! The second coefficient is the scalar vacuum reading. Both terms use the
same cutoff and record the position even when the graph stays unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

def vacuumCost (F : Frame κ) (T b r : ℝ) := bill F b r * (T*F.period)^3

def signedCost (F : Frame κ) (T b r : ℝ) (v : Fin F.ends.count → ℝ) (c : ℝ) :=
  (∑ i, |v i| * armCost F i T b r) + |-c| * vacuumCost F T b r

namespace Placement

variable (p : Placement F u r U T b)

def signed (X : Finset Site) (a : Wide) (v : Fin F.ends.count → ℝ) (c : ℝ) :
    Row F u r X (signedCost F T b r v c) :=
  (Row.total (fun i => (p.inward X i a).scaleBy (v i))).add ((p.subtract X).row.scaleBy (-c))

theorem signed_eval (a : Wide) (v : Fin F.ends.count → ℝ) (c : ℝ)
    (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((p.signed X a v c).run w) f =
      (∑ i, v i * ∑' n, ∫ z in region r X,
        restrictDensity F i T b a n (w.val,z) * f (output i T b n w z)) -
      c * ∫ z in region r X, subtraction F T b (w.val,z) * f (site r z,w) := by
  refine (Row.add_eval (Row.total fun i => (p.inward X i a).scaleBy (v i))
    ((p.subtract X).row.scaleBy (-c)) w f).trans ?_
  rw [Row.total_eval,Row.scaleBy_eval,p.subtract_eval,neg_mul,sub_eq_add_neg]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => by
    rw [Row.scaleBy_eval,p.inward_eval])

end Placement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
