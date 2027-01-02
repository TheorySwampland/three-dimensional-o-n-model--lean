module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Pressed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Joint

/-! Lower the input to the actual interior price. A varying source with bounded first-order size leaves the same initial atom. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Source drop width_lower)
open Precision
open Precision.Seed (Bare Mark Inputs)
open scoped Classical Topology

variable {κ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {η θ : Wide} {u r B : ℝ} {X : Finset Site}
    (D : Bare F u r X η θ B) (S : Source F u r θ V)
    (P : Inputs V (N (Mark F u r X))) (v : V)

variable {A : Type} [Fintype A]
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (t : ℝ) (c : ↥X → A)


open Acceleration.Support (point unit)
open Acceleration.Start (includeCell includeCell_point)
open Joining.Translation.Reversal.Origin (room extend_eq subword)
open Joining.Precision.Circuit.Board (RoomFor)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (empty_join)
set_option maxHeartbeats 1100000

open Joining.Translation.Reversal.Origin (joint)
variable {b : Wide} (ha : η.val < b.val) (hb : b.val < θ.val)
    {K C L : ℝ} {l : Filter ℝ}
    {Y : ℝ → Site → A → Space F (r/2) r {0}} {z : ℝ → V}

theorem lower_stamp (h : b.val ≤ θ.val) (Z : Finset Site) (x : Space F u r X) :
    (marked D).lower h (Seed.stamp F u r X Z x) =
      Seed.stamp F u r X Z (drop F u r X h x) := by
  refine N.ext fun f => ?_
  simp only [lower,Seed.stamp,drop,N.eval_reindex,N.eval_push]
  refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
  rw [N.pre_apply,N.pull_apply,N.pull_apply,id_eq,id_eq,N.pre_apply]
  rfl

theorem pressed_limit (hl : l ≤ 𝓝[≠] (0:ℝ))
    (h : ∀ᶠ t in l, Seed.Rows S J U (Y t) K C t)
    (hX : X.Nonempty) (hB : Seed.allowance θ (K+C) ≤ B)
    (hv : ∀ᶠ t in l, ‖z t‖ ≤ L * ‖t‖) :
    Tendsto (fun t => pressed D S (z t) J U (Y t) t c ha hb) l
      (𝓝 (Seed.stamp F u r X ∅ (drop F u r X hb.le (initialGraph S U c)))) := by
  have h₀ := hl.trans nhdsWithin_le_nhds
  have h₁ := input_majorant S J U c hl h hX hB hv
  rw [← lower_stamp D]
  exact gathered_limit ((marked D).tighten ha hb) h₀ (D.one.trans (le_max_left _ _))
    h₁ (input_limit S J U c h₀ h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
