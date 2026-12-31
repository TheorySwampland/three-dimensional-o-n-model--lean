module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Common

/-! The allowance for the menu only changes the bound. Each order of the
resulting kernel has the original integral pairing at the actual support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber slide)
open Precision.Count (Connected)
open Acceleration.Start.Local (majorant majorant_one Coefficients)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b M H : ℝ} {η θ : Wide}
    {X Y : Finset Site} {z : Site}

namespace Bare.Rooted

variable (h : η.val < θ.val) (p : Start.Local.Placement F u r U T b)
    (d : Coefficients F M)

open Acceleration.Start.Local (region restrictDensity output subtraction site)

theorem ordinary_eval (hx : Connected H X) (a : Wide) (j : ℕ) (w : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ (((ordinary h p d H).atSupport X hx).run a j w) f =
      (∑ i, d.arm j i * ∑' n, ∫ y in region r X,
        restrictDensity F i T b a n (w.val,y) * f (output i T b n w y)) -
      d.vacuum j * ∫ y in region r X, subtraction F T b (w.val,y) * f (site r y,w) := by
  rw [ordinary_run]
  exact p.layer_eval d a j w f

theorem paid_run {δ C L : ℝ} (q : Start.Local.Placement F (r*(1/2+δ)) r U T b)
    (hx : Connected H X) (a : Wide) (j : ℕ) (w : Fiber F (r*(1/2+δ)) r X) :
    ((ordinary h q d H).paid C L X hx).run a j w = (q.layer d X a j).run w :=
  ordinary_run h q d hx a j w

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
