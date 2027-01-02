module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Aperture.Recipe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Common

/-! Only the panel's actual radius is needed. The sum of the embedded narrow terms is obtained from the already convergent broad series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start (Source Token Recipe includeCell drop Insertion Channel damp width)
open Acceleration.Support (Space Fiber)
open Precision.Seed (Bare Mark Embeds embed project)
open scoped Classical Topology

variable {κ : Type} {G : Frame κ} {η θ : Wide} {u₁ u r B₁ B : ℝ}
    {X Y : Finset Site} {k l n : ℕ}
    (hu : u₁ ≤ u)
    {D : Bare G u₁ r X η θ B₁} {Q : Bare G u r X η θ B}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Source G u₁ r θ V} {T : Source G u r θ V}

set_option maxHeartbeats 900000

variable {δ H C L : ℝ}
    (I : Bare.Rooted G (r*(1/2+δ)) r H η θ B)
    {hH : 0 ≤ H} {hx : Precision.Count.Connected H X}
    {T₀ : Source G (r*(1/2+δ)) r θ V}

set_option maxHeartbeats 1700000 in
theorem system_recipe (C L : ℝ) (hH : 0 ≤ H) (hx : Precision.Count.Connected H X) :
    ((I.system C L hH).insertion X hx).recipe T₀ =
      (I.atSupport X hx).unmarked.recipe T₀ := by
  rfl

variable {hu}

theorem Corresponds.recover (h : Corresponds hu D Q) (hc : S.column = T.column)
    (hd : D.Located) (hq : Q.Located) {t : ℝ} {v : V}
    (hr : (t,v) ∈ Metric.eball 0 (Q.unmarked.recipe T).series.radius) :
    HasSum (fun n => includeCell G r hu (Finset.Subset.refl X)
      ((D.unmarked.recipe S).series n (fun _ => (t,v))))
      ((Q.unmarked.recipe T).series.sum (t,v)) :=
  ((Q.unmarked.recipe T).series.hasSum hr).congr_fun fun n => (h.series hc hd hq n t v).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture
end
