module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.BasisEmbed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.TerminalValue

/-! Only the forward readout remains in the original chart after projecting the inverse response to the selected support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open UniqueCFT.Report (Law)
open Route.Trace (State Kernels record tracked measurable_tracked forget measurable_forget)
open Shield.Zoom (Columns)
open Acceleration.Support (unit)
open Translation (Tilt)
open Real (exp)

variable {κ : Type} {F : Frame κ} {η θ a b : Wide} {B : ℝ}
    {A I Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {u r C K : ℝ} (Z₀ : Tilt A) (b₀ : Columns A F u r θ) (z : Z)
    (P : Kernels I Z F u r Z₀.zone η θ B C K)
    (G : Route.Body I Z F u r Z₀.zone η θ B K)
    (R : Reading (Label.State I Z F u r Z₀.zone))
    {t L δ δ₀ c₀ : ℝ} {U : Finset Site}
    (ha : η.val < a.val) (hab : a.val < b.val) (hb : b.val < θ.val)

variable {Ω J V : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    [Fintype V] {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → J → Law V}
    {q : Law (J → V)} {g : (J → V) → ℝ}
open Route.Trace (nest measurable_nest)
variable {X Y W : Finset Site} {K₀ : ℝ}
    (hx : X ⊆ Z₀.zone) (hy : Y ⊆ X)
    (D : Record F (State I Z F u r X) b θ K₀ W)
    (s : Scope ((record P).tighten (ha.trans hab) hb) D tracked tracked (nest hx) X)
    (hd : D.closed)

include s hd hy in
omit [Fintype A] [Nonempty A] in
theorem assigned_local (w : ↥Y → A) (ξ : ℂ) :
    assignedRead Z₀ b₀ z P R ha hab hb X Y w ξ =
      divided (nestSignal Z₀ I R hx) b
        (D.activation (singleRow b₀ I z X Y w) tracked measurable_tracked X) X.card ξ := by
  unfold assignedRead divided
  refine tsum_congr fun j => congrArg (· * ξ^j) ?_
  rw [assigned_row Z₀ b₀ z P ha hab hb hx hy D s hd]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
