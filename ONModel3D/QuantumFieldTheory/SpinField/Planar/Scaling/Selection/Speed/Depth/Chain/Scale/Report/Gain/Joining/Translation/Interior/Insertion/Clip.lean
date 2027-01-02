module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Insertion.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Nest

/-! Read a local graph as a bounded table on the original chart, retaining the private labels. No comparison away from its support is imposed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Insertion

open Finset Filter Network Network.Flow MeasureTheory
open Shield.Frontier.Letter.Activation.Record (Reading divided continuation)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (tensor)
open scoped Classical Topology

variable {U V W : Type} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    {T : Reading W} {θ : Wide} {m n : ℕ} {t : ℝ} {l : Filter ℝ}

set_option maxHeartbeats 800000

open Shield.Frontier.Letter.Activation (Label)
open Shield.Frontier.Letter.Activation.Route.Trace
  (State nest measurable_nest forget measurable_forget)
open Acceleration.Start.Local (clip measurable_clip)

variable {κ I Z : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    (hx : X ⊆ Y)

def localize (X : Finset Site) (w : Label.State I Z F u r Y) : Label.State I Z F u r X :=
  (w.1,clip F u r X w.2.val)

theorem localize_measurable (X : Finset Site) :
    Measurable (localize (I := I) (Z := Z) (F := F) (u := u) (r := r) (Y := Y) X) :=
  measurable_fst.prodMk ((measurable_clip ..).comp
    (measurable_subtypeVal.comp measurable_snd))

theorem localize_nest (w : State I Z F u r X) :
    localize X (forget (nest hx w)) = forget w := by
  change (w.1,clip F u r X w.2.2.val) = _
  rw [clip,dite_eq_left w.2.2.property]
  rfl

def outside (Y : Finset Site) :
    Table.Map (Label.State I Z F u r X) →L[ℝ] Table.Map (Label.State I Z F u r Y) :=
  N.pre (localize X) (localize_measurable X)

theorem outside_eval (f : Table.Map (Label.State I Z F u r X)) (x : N (State I Z F u r X)) :
    N.eval _ (N.reindex forget measurable_forget (N.reindex (nest hx) (measurable_nest hx) x))
      (outside Y f) = N.eval _ (N.reindex forget measurable_forget x) f := by
  rw [N.eval_reindex,N.eval_reindex,N.eval_reindex]
  refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
  rw [N.pre_apply,N.pre_apply,outside,N.pre_apply,N.pre_apply,localize_nest]

theorem outside_sum {x : ℕ → N (State I Z F u r X)} {t : ℝ}
    (hs : Summable fun j => ‖t^j • x j‖) (f : Table.Map (Label.State I Z F u r X)) :
    N.eval _ (N.reindex forget measurable_forget
        (∑' j, t^j • N.reindex (nest hx) (measurable_nest hx) (x j)))
      (outside Y f) = N.eval _ (∑' j, t^j • N.reindex forget measurable_forget (x j)) f := by
  have h₁ := hs.of_norm.hasSum.mapL (N.reindex (nest hx) (measurable_nest hx))
  have h₂ := hs.of_norm.hasSum.mapL (N.reindex forget measurable_forget)
  simp only [map_smul] at h₁ h₂
  rw [h₁.tsum_eq,h₂.tsum_eq,outside_eval]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Insertion
end
