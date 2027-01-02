module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Aperture.Converge

/-! Use the actual first reading of the panel for a connected support, with the physical vector, stopping time, and broad insertion all unchanged. -/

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
    {hH : 0 ≤ H} (hx : Precision.Count.Connected H X)
    {T₀ : Source G (r*(1/2+δ)) r θ V}
    {Q₀ : Bare G (r*(1/2+δ)) r X η θ B}

theorem initial (hu : u₁ ≤ r*(1/2+δ)) (h : Corresponds hu D Q₀)
    (hc : S.column = T₀.column) (hd : D.Located) (hq : Q₀.Located)
    (he : (I.atSupport X hx).unmarked = Q₀.unmarked) {t : ℝ} {v : V}
    (hr : (t,v) ∈ Metric.eball 0 (((I.system C L hH).insertion X hx).recipe T₀).series.radius) :
    HasSum (fun n => includeCell G r hu (Finset.Subset.refl X)
      ((D.unmarked.recipe S).series n (fun _ => (t,v))))
      ((((I.system C L hH).insertion X hx).recipe T₀).series.sum (t,v)) := by
  rw [system_recipe,he] at hr ⊢
  exact h.recover hc hd hq hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture
end
