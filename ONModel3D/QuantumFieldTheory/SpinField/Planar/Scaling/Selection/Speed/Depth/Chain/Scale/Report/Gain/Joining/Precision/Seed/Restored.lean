module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Discounted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Addition

/-! Use the original coefficients at the base. Additional local terms
are allowed on the same support and are kept out of the arm resummation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber slide)
open Precision.Count (Connected)
open Acceleration.Start.Local (majorant majorant_one Coefficients Row)
open scoped Classical NNReal

variable {κ : Type} {F : Frame κ} {u r U T b M H c : ℝ} {η θ : Wide}
    {X Y : Finset Site} {z : Site}

namespace Bare.Rooted

variable (h : η.val < θ.val) (p : Start.Local.Placement F u r U T b)
    (hc : 1 ≤ c) (d : Coefficients F M)

open Acceleration.Start.Local (region restrictDensity output subtraction site)

theorem discounted_eval (hx : Connected H X) (a : Wide) (j : ℕ) (w : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ (((discounted h p hc d H).atSupport X hx).run a j w) f =
      (∑ i, d.arm j i * ∑' n, (c⁻¹)^n * ∫ y in region r X,
        restrictDensity F i T b a n (w.val,y) * f (output i T b n w y)) -
      d.vacuum j * ∫ y in region r X, subtraction F T b (w.val,y) * f (site r y,w) := by
  rw [discounted_run]
  exact p.reduced_signed hc a _ _ w f

variable {d} {t K : ℝ} {s : ℝ≥0} {f : ℝ → Coefficients.Values F}

theorem discounted_reverse (hd : d.Taylor f s t) (ht : ‖t‖ < (s : ℝ))
    (hx : Connected H X) (a : Wide) (w : Fiber F u r X) :
    HasSum (fun j => (-t)^j • ((discounted h p hc d H).atSupport X hx).run a j w)
      (((p.signed X a (f 0).1 (f 0).2).discount hc).run w) := by
  simp only [discounted_run]
  exact p.reduced_reverse hc hd ht a w

theorem discounted_remainder (J : Rooted F u r H η θ K)
    (hd : d.Taylor f s t) (ht : ‖t‖ < (s : ℝ))
    (hx : Connected H X) (a : Wide) (w : Fiber F u r X) :
    HasSum (fun j => (-t)^j •
        ((((discounted h p hc d H).add J).atSupport X hx).run a j w -
          (J.atSupport X hx).run a j w))
      (((p.signed X a (f 0).1 (f 0).2).discount hc).run w) := by
  simp only [add_run,add_sub_cancel_right]
  exact discounted_reverse h p hc hd ht hx a w

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
