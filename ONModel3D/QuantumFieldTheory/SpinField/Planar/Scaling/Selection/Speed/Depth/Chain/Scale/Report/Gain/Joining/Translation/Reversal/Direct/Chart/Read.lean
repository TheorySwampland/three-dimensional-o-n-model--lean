module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Chart.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Sample

/-! Read the selected sources in the full-volume chart and strip the price after forgetting the tracking label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Insertion

open Finset Filter Network Network.Flow Acceleration
open Acceleration.Support (Space Fiber point unit slot toSlot)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update update_self update_of_ne)
open scoped Classical Topology

variable {κ A : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site} {θ : Wide} {M ℓ n : ℕ}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000


open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Invariant)

local notation "r₀" => Subtype.val (Slot.scale F ℓ)
local notation "E₀" => Acceleration.Support.Space F (r₀/2) r₀ {0}
local notation "W₀" => Fiber F (r₀/2) r₀ {0}

variable {hA : 1 ≤ F.protect} {hs : (Slot.scale F ℓ).val/2 < 1/2}
    {o : F.Tables}
    {O : ContinuousMultilinearMap ℝ (fun _ : ↥(box M) =>
      Acceleration.Support.Space F ((Slot.scale F ℓ).val/2) (Slot.scale F ℓ).val {0}) ℝ}
    (ho : Joining.Precision.Probe.Direct θ hA o ℓ hs M O)

open Shield.Zoom (Columns)
open Shield.Frontier.Letter.Activation (Label)
open Shield.Frontier.Letter.Activation.Route.Trace (State forget measurable_forget)
open Shield.Frontier.Letter.Activation.Record

local notation "V₀" => Flow.value F.cost F.period_pos o θ.width

variable {I Z : Type}
    (c : Columns A F u (Slot.scale F ℓ).val θ) (z : Z)
    (hi : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant F
      (Flow.value F.cost F.period_pos o θ.width))
    {R : Reading (Label.State I Z F u (Slot.scale F ℓ).val X)}

include ho hi in
theorem read (hY : Y ⊆ X) (hX : X ⊆ box M) (p : ↥Y → A)
    (hR : ∀ a, Slot.price F θ.val a.2.val * R θ 0 a = V₀ a.2.val) :
    N.eval _ (c.source I z X Y p) (N.pre forget measurable_forget (R θ 0)) =
      O (put Y (point θ (unit F (r₀/2) r₀ {0})) (fun i => c.column (p (Y.equivFin.symm i)))) := by
  rw [c.evaluate I z hY]
  refine measured ho (hY.trans hX) c.lower hi _ (fun a => ?_) _
  rw [N.pre_apply,N.pre_apply]
  exact hR (forget (Columns.marked I z hY a))

variable {η : Wide} {y : ℝ → Table.Map F.Tone}

theorem unmarked_zero (hw : η.val ≤ θ.val) (hu : u ≤ 1) (h₀ : y 0 = F.slice o η.width)
    (ha : AnalyticAt ℝ y 0)
    (hé : Flow.value F.cost F.period_pos o η.width = V₀)
    (hr : R θ 0 = Arc.unmarked hA hu r₀ X I Z η o y θ 0) :
    ∀ a, Slot.price F θ.val a.2.val * R θ 0 a = V₀ a.2.val := by
  have hv := (Stack.matched η ha h₀).self_of_nhds
  rw [h₀,F.put_slice,hé] at hv
  intro a
  rw [hr,Arc.unmarked,Arc.restrict,ContinuousLinearMap.comp_apply,N.pre_apply]
  exact (Arc.change_value hA hu hw _ a.2).trans (hv _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Insertion
end
