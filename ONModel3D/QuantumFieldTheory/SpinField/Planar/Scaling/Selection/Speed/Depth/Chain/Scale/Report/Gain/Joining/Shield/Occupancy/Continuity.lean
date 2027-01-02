module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occupancy.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Insertion.Mount

/-! Keeping the same labels and the same moving tensor gives a table continuous at the physical origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (price_stack)
open Acceleration.Support (Space Carrier Fiber)
open Acceleration.Start.Local (clip measurable_clip)
open Translation.Reversal.Monomial
  (Frozen frozen frozenPrice frozenPrice_pos join join_measurable join_carrier unassigned)
open scoped Classical

variable {κ Z : Type} {F : Frame κ}
    {V X W Y M : Finset Site} {u v r u₁ : ℝ} {η a χ : Wide}

set_option maxHeartbeats 1000000

namespace Entry

local notation "Front" => Label.State (Subtype fun i => i ∈ V) Z F u r X

open Translation.Reversal.Monomial (unfilled frozenLift frozenLift_apply frozenChart)
open Translation.Reversal.Origin (onChart)
open Shield.Frontier.Letter.Activation.Record.Arc (change_value)

variable {β : Wide}
    (p : ↥V → Z) (hβ : β.val ≤ χ.val)
    (hA : 1 ≤ F.protect) (hu : u ≤ 1) (o : F.Tables) (z : ℝ → Table.Map F.Tone)

open Filter
open Translation.Interior.Insertion (mounted mounted_continuous)
open Translation.Reversal.Monomial (place)
open Activation.Record (onChart_analytic)

variable (η : Wide) (y : ℝ → ∀ i : ↥V, Space F v r {i.val})

theorem unfilled_continuous (J : Finset ↥V)
    (hy : ∀ i, ContinuousAt (fun t => y t i) 0) :
    ContinuousAt (fun t => frozen (unfilled J (y t))) 0 := by
  let U := unassigned V J
  let f := fun t (k : Fin U.card) => unfilled J (y t) (U.equivFin.symm k)
  have hc : ContinuousAt f 0 := continuousAt_pi.mpr fun k => hy (place V J (U.equivFin.symm k))
  exact (Acceleration.Support.tensor
    (fun k : Fin U.card => Acceleration.Support.unit F v r {(U.equivFin.symm k).val})).cont.continuousAt.comp hc

theorem continuous (h₀ : z 0 = F.slice o η.width) (hz : AnalyticAt ℝ z 0)
    (hy : ∀ i, ContinuousAt (fun t => y t i) 0) :
    ContinuousAt (observation (X := X) p hβ hA hu o z η y) 0 := by
  have he := (onChart_analytic hA hu o z r X η β h₀ hz).continuousAt
  refine tendsto_finsetSum univ fun J _ => ?_
  have hm := unfilled_continuous y J hy
  let ψ := fun w : Front × Frozen F v r (unassigned V J) =>
    clip F u r X (Translation.Reversal.Monomial.join w.1.2.val w.2)
  have hψ : Measurable ψ := (measurable_clip ..).comp measurable_joined
  have ha := mounted_continuous hψ (measurable_factor p β β χ)
    (factor_bound p le_rfl hβ) hm he
  exact ((mask J).continuous.continuousAt.comp ha).tendsto

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy
end
