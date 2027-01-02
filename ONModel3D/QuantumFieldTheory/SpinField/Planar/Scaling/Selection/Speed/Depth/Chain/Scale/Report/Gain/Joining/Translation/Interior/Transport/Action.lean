module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.ResponseTest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Collect

/-! Treat each charged probe as a continuous linear map of the retained test. This permits coefficient extraction after all untouched letters have been attached. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Network Network.Flow MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start (damp measurable_damp damp_bound)
open Acceleration.Support (Space Fiber)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Precision.Seed (Bare)
open scoped Classical

variable {κ : Type} {G : Frame κ} {u v r B : ℝ} {X : Finset Site}
    {a η θ χ : Wide} {i : Site} {w : Flow.Family}
    (hχ : θ.val < χ.val) (hv : v ≤ u)

local notation "Obs" => Table.Map (Fiber G u r X)

set_option maxHeartbeats 900000

def frontMap (a θ : Wide) (w : Flow.Family) (i : Site) :
    Obs →L[ℝ] Table.Map (Fiber G u r {i}) :=
  Slot.price G a.val w • (N.slice (a,w)).comp ((Band.paste G u r i true θ).comp
    ((N.pre (Shell.target G u r X i) (Shell.measurable_target ..)).comp
      (N.pre Prod.snd measurable_snd)))

def cashMap (a : Wide) (w : Flow.Family) (i : Site) :
    Obs →L[ℝ] Table.Map (Fiber G v r {i}) :=
  (N.pull (Band.enlarge G r i hv) (fun z => damp G (χ.val-θ.val) z.val)
    measurable_subtypeVal.subtype_mk ((measurable_damp ..).comp measurable_subtypeVal)
    zero_le_one (fun _ => damp_bound _ (sub_nonneg.mpr hχ.le) _)).comp
      (frontMap a θ w i)

theorem cashMap_apply (f : Obs) :
    cashMap hχ hv a w i f =
      Band.cash hχ hv (Band.front a θ w i (fixed f)) := rfl

def chargeMap (D : Bare G u r {i} η θ B) (a : Wide) (w : Flow.Family) (j : ℕ) :
    Obs →L[ℝ] Table.Map (Fiber G v r {i}) :=
  (Band.localRow D hχ hv j).act.comp
    ((N.pre Prod.snd measurable_snd).comp (frontMap a θ w i))

def afterMap (v : ℝ) (i : Site) (a χ : Wide) (w : Flow.Family)
    (d : N (Site × Fiber G u r X)) : Obs →L[ℝ] Table.Map (Fiber G v r {i}) :=
  let t := (N.pre (Shell.target G u r X i) (Shell.measurable_target ..)).comp
    (N.pre Prod.snd measurable_snd)
  let s := N.pre (fun p : Fiber G v r {i} × Fiber G u r X => ((a,p.2.val),p.1))
    ((measurable_const.prodMk (measurable_subtypeVal.comp measurable_snd)).prodMk measurable_fst)
  Slot.price G a.val w • (N.average (N.reindex Prod.snd measurable_snd d)).comp
    (s.comp ((Band.paste G v r i false χ).comp t))

theorem chargeMap_apply (D : Bare G u r {i} η θ B) (j : ℕ)
    (d : N (Site × Fiber G u r X)) (f : Obs) :
    (chargeMap (X := X) hχ hv D a w j + afterMap v i a χ w d) f =
      Band.charge D hχ hv (Band.front a θ w i (fixed f)) j +
      Band.after v i a χ w (fixed f) d := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
