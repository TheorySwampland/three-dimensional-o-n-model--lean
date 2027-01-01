module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Route.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Generator.Bare

/-! The price change commutes with the marked point selection.
Combine the routed activities and the actual unmarked bulk kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Route

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Acceleration.Start.Transfer
open Acceleration.Start.Local (region budget)
open Network.Volume (Space)
open scoped NNReal

variable {κ I Z : Type} {F : Frame κ} {T : Tuning κ} {X : Finset Site}
    {u r b K t : ℝ} {a θ η : Wide} {s : ℝ≥0} {w : Flow.Family}

open Precision.Seed (Bare)

variable [Fintype I] [DecidableEq I] [Fintype Z]
    (G : Decision I)
    (E : Z → I → Input F T u r b η K s t)
    (hb : Bulk.Size F u r b) (hs : 0 < s) (hw : η.val < θ.val) (hK : 1 ≤ K)

theorem priced (X : Finset Site) : (patch G E hb hs hw hK X).Priced := by
  intro a d ha had hd j S i z w f g he
  let D := fun R => issue (X := X) G (E z) hb hs hw hK R i
  have hh := Patch.compatible D (fun R => natural G (E z) hb hs hw hK R i)
    a d ha had hd j S w (N.pre Prod.snd measurable_snd f) (N.pre Prod.snd measurable_snd g)
  simp only [patch,N.eval_reindex]
  exact hh fun y => by rw [N.pre_apply,N.pre_apply]; exact he y.2

def original (L : Input F T u r b η K s t) (X : Finset Site) (S : Finset I) :
    Bare F u r X η θ (Bulk.rate F T b r K) :=
  Bulk.bare hb (G.measurable S none) L.expansion hs L.law hw hK X

theorem coherent (L : Input F T u r b η K s t) (X : Finset Site) :
    ((patch G E hb hs hw hK X).total (original G hb hs hw hK L X)).Natural :=
  Patch.combine _ _ (priced G E hb hs hw hK X) fun S =>
    Bulk.natural hb (G.measurable S none) L.expansion hs L.law hw hK X

end Activation.Route

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
