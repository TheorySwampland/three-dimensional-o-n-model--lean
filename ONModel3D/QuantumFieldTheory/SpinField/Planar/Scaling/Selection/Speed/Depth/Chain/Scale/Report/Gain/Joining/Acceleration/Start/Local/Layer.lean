module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Majorant

/-! Use the same geometric allowance on every width of the insertion.
The allowance does not change the action on tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

namespace Placement

variable {M : ℝ} (p : Placement F u r U T b) (d : Coefficients F M)

def layer (X : Finset Site) (a : Wide) (j : ℕ) :
    Row F u r X ((majorant F T b r M)^(j+1)) :=
  (p.signed X a (d.arm j) (d.vacuum j)).enlarge (p.signedCost_bound d j)

theorem layer_eval (a : Wide) (j : ℕ) (w : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ ((p.layer d X a j).run w) f =
      (∑ i, d.arm j i * ∑' n, ∫ z in region r X,
        restrictDensity F i T b a n (w.val,z) * f (output i T b n w z)) -
      d.vacuum j * ∫ z in region r X, subtraction F T b (w.val,z) * f (site r z,w) :=
  p.signed_eval a _ _ w f

end Placement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
