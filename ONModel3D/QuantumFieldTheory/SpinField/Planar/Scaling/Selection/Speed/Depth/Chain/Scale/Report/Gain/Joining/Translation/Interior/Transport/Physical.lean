module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Transport.Leak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Response.Truncation

/-! Forget the reported leg only after taking the true ordinary residual. The resulting table is exactly the response error controlled by the missing exterior integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Finset Network Network.Flow Network.Flow.Room Filter MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Rates)
open Acceleration.Start
open Acceleration.Start.Local (site region)
open Acceleration.Support (Space Fiber Carrier point)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Network.Flow.Mark.Tree (nodes)
open scoped NNReal Classical Topology

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F G : Frame κ} {T : Tuning κ} {η a θ χ : Wide}
    {r u v b K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {vel : ℝ → Fin d → ℝ} {M : Rates} {m : ℝ}
    (A : Seam.Full e s hK hc vel u r M m 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u)
    (hb : Bulk.Size G u r b) (hw : η.val < θ.val)
    (hA : 1 ≤ G.protect) (hu : u ≤ 1) {X : Finset Site} {β : Wide}
    (ha : η.val < a.val) (hθ : a.val ≤ θ.val)
    (hab : a.val < β.val) (hb' : β.val ≤ θ.val)

open Joining.Translation.Reversal.Origin (onChart)
open Shield.Frontier.Letter.Activation.Record
open Shield.Frontier.Letter.Activation.Record.Exterior.Response (responseError)
open Shield.Frontier.Letter.Activation.Route.Trace.Component.Address (E E_forget E_natural)

local notation "chart₀" => fun j => onChart hA hu r X η j g y
local notation "R₀" => A.bare h hs hb hw MeasurableSet.univ X
local notation "T₀" => Arc.reading chart₀ 0
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 200000

include hb' in
theorem physical_defect (δ : ℝ) (n : ℕ) :
    rowDefect (transferRow R₀ ha.le hθ hab)
      (onChart hA hu r X η a g y) (onChart hA hu r X η β g y) n =
    responseError A h hs hb hw δ hA hu X β n := by
  let D := Address.E A h hs hb hw δ MeasurableSet.univ X
  have hD := closed_natural (plain_closed D
    (Address.E_natural A h hs hb hw δ MeasurableSet.univ X))
  have hs₀ := Duhamel.plain_scaled D hA hu g y (RealArc.sample_analytic e)
  have hs₁ := Duhamel.residual_scale hD hs₀ ha (hab.trans_le hb')
  refine Table.ext fun w => mul_left_cancel₀ (Slot.price_pos G β.val w.val).ne' ?_
  have h₁ : Slot.price G a.val w.val * Duhamel.residual (plain D) T₀ a n w =
      Slot.price G β.val w.val * responseError A h hs hb hw δ hA hu X β n w :=
    hs₁.scale a β le_rfl hab.le hb' n w
  have h₂ : Slot.price G β.val w.val * (((n+1:ℕ):ℝ) * T₀ β (n+1) w) =
      Slot.price G a.val w.val * (((n+1:ℕ):ℝ) * T₀ a (n+1) w) := by
    rw [mul_left_comm,mul_left_comm (Slot.price G a.val w.val)]
    exact congrArg _ (hs₀.scale a β ha.le hab.le hb' (n+1) w).symm
  rw [rowDefect_value,← h₁,Duhamel.residual_apply hD hs₀ ha hθ,mul_sub]
  refine congrArg₂ (· - ·) (congrArg _ (sum_congr rfl fun j _ => ?_)) h₂
  exact (Address.E_forget A h hs hb hw δ MeasurableSet.univ X a j w (T₀ a (n-j))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
