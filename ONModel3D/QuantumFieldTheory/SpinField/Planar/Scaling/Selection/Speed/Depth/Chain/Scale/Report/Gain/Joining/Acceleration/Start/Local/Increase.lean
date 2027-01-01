module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Monotone

/-! The occupied arm and the scalar subtraction both preserve the
lower bound on depth. Thus the inverse mark weight passes through each
Taylor layer on the full output space, including its location. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

namespace Placement

variable (p : Placement F u r U T b) {c M : ℝ}

theorem signed_increasing (a : Wide) (v : Fin F.ends.count → ℝ) (q : ℝ) :
    (p.signed X a v q).Increasing := by
  intro w f g h
  rw [p.signed_eval,p.signed_eval]
  apply congrArg₂ (· - ·)
  · refine Finset.sum_congr rfl fun i _ => congrArg (v i * ·) (tsum_congr fun n => ?_)
    refine setIntegral_congr_fun (region_measurable r X) ?_
    intro y hy
    change restrictDensity F i T b a n (w.val,y) * f (output i T b n w y) =
      restrictDensity F i T b a n (w.val,y) * g (output i T b n w y)
    by_cases hv : (w.val,y) ∈ vacant F T b
    · exact congrArg (_ * ·) (h _ (by rw [p.output_depth w i n y hy hv]; exact Nat.le_add_right ..))
    rw [restrictDensity,Set.indicator_of_notMem hv,zero_mul,zero_mul]
  · refine congrArg (q * ·) (setIntegral_congr_fun (region_measurable r X) fun y _ => ?_)
    exact congrArg (subtraction F T b (w.val,y) * ·) (h (site r y,w) le_rfl)

theorem layer_intertwine (hc : 1 ≤ c) (d : Coefficients F M) (a : Wide) (j : ℕ)
    (w : Fiber F u r X) :
    Row.reduce hc 0 ((p.layer d X a j).run w) =
      (c⁻¹)^Row.depth w • ((p.layer d X a j).discount hc).run w :=
  Row.Increasing.intertwine _ (p.signed_increasing a (d.arm j) (d.vacuum j)) hc w

end Placement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
