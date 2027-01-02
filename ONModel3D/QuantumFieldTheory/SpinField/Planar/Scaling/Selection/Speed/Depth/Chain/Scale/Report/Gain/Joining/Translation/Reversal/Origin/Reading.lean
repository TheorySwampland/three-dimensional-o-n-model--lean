module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Sample

/-! The physical observation at either end is the tested table obtained from the same measured sheet. At the center only the price depends on the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Support (Space Fiber)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v w r : ℝ} {X Y Z : Finset Site} {η : Wide}

open Precision.Circuit.Action (Uses)
open Precision.Circuit
open Scaling.Selection.Letter.Period.Magnetic
open Initial.Place (act)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {a : Space F u r X} {b : Space F v r Y}
    {p q : Site → Space F (r/2) r {0}}
set_option maxHeartbeats 950000

open Joining.Precision
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (empty_join)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed (slot_nodes frameAt act_compose)
open Initial.Place (compose Invariant)
open Joining.Precision.Visit (dilation dilation_mul)

variable {M L ℓ : ℕ} {o : F.Tables}
    {hA : 1 ≤ F.protect} {hs : (Slot.scale F ℓ).val/2 < 1/2}
    {O : ContinuousMultilinearMap ℝ (fun _ : ↥(box M) =>
      Space F ((Slot.scale F ℓ).val/2) (Slot.scale F ℓ).val {0}) ℝ}

local notation "r₀" => Subtype.val (Slot.scale F ℓ)

open Shield.Frontier.Letter.Activation.Record (labelledSource)
open Shield.Frontier.Letter.Activation.Record.Arc (change change_value)
open Start.Transfer.RealArc (sample)
open Circuit.Exterior (Reading)
variable {θ : Wide} {y : ℝ → Table.Map F.Tone} {f : Flow.Family → ℝ}

def onChart (hA : 1 ≤ F.protect) (hu : u ≤ 1) (r : ℝ) (X : Finset Site)
    (η θ : Wide) (o : F.Tables) (y : ℝ → Table.Map F.Tone) (t : ℝ) :=
  change hA hu r X η θ (Start.Transfer.RealArc.sample F o η y t)

theorem matched_reading (hA : 1 ≤ F.protect) (hu : u ≤ 1)
    (r : ℝ) (X : Finset Site) (ha : η.val ≤ θ.val) {v : Table.Map Flow.Family}
    (hv : Direct.Stack.Matches F η v (Flow.value F.cost F.period_pos o θ.width)) :
    Reading θ o Placement.empty ((N.eval _).flip (change hA hu r X η θ v)) := by
  refine ⟨⟨_,fun _ => rfl⟩,fun w => ?_⟩
  rw [ContinuousLinearMap.flip_apply,Support.point,map_smul,_root_.smul_apply,
    N.eval_dirac,smul_eq_mul,empty_join]
  exact (change_value hA hu ha v w).trans (hv _)

theorem reading (hA : 1 ≤ F.protect) (hu : u ≤ 1)
    (h₀ : y 0 = F.slice o η.width) (hy : AnalyticAt ℝ y 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ (r : ℝ) (X : Finset Site),
      Reading η (F.put o η.width (y t)) Placement.empty
        ((N.eval _).flip (onChart hA hu r X η η o y t)) := by
  filter_upwards [Direct.Stack.matched η hy h₀] with t ht r X
  exact matched_reading hA hu r X le_rfl ht

theorem center_reading (hA : 1 ≤ F.protect) (hu : u ≤ 1) (r : ℝ) (X : Finset Site)
    (ha : η.val ≤ θ.val) (h₀ : y 0 = F.slice o η.width) (hy : AnalyticAt ℝ y 0)
    (hf : Steady F.cost F.period_pos o f) :
    Reading θ o Placement.empty ((N.eval _).flip (onChart hA hu r X η θ o y 0)) := by
  have he := (Direct.Stack.matched η hy h₀).self_of_nhds
  rw [h₀,F.put_slice,hf η,← hf θ] at he
  exact matched_reading hA hu r X ha he

theorem displays (hu : u ≤ 1) (ha : η.val ≤ θ.val)
    (h₀ : y 0 = F.slice o η.width) (hy : AnalyticAt ℝ y 0)
    (hf : Steady F.cost F.period_pos o f)
    (hO : Probe.Direct θ hA o ℓ hs M O) (hi : Initial.Place.Invariant F f) :
    Displays θ (onChart hA hu (r₀) (box M) η θ o y 0) O := by
  rw [← hf θ] at hi
  exact fun _ _ hp => probe hO hi (center_reading hA hu _ _ ha h₀ hy hf) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
