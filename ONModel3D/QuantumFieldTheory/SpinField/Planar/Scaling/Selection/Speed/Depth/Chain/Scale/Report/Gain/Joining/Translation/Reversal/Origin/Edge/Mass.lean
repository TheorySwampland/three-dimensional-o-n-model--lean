module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Arrival

/-! A finite weighted sum of inverse histories converges to the physical input of that same test. -/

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

variable (f : (↥X → A) → ℝ)

def mass := drop F u r X hb.le (∑ c, f c • initialGraph S U c)

theorem joint_limit (hl : l ≤ 𝓝[≠] (0:ℝ))
    (h : ∀ᶠ t in l, Seed.Rows S J U (Y t) K C t)
    (hX : X.Nonempty) (hB : Seed.allowance θ (K+C) ≤ B)
    (hv : ∀ᶠ t in l, ‖z t‖ ≤ L * ‖t‖) :
    Tendsto (fun t => joint (fun c => pressed D S (z t) J U (Y t) t c ha hb) f) l
      (𝓝 (Seed.stamp F u r X ∅ (mass S U hb f))) := by
  unfold joint mass
  rw [map_sum,map_sum]
  simp only [map_smul]
  exact tendsto_finsetSum univ fun c _ => tendsto_const_nhds.smul
    (pressed_limit D S J U c ha hb hl h hX hB hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
