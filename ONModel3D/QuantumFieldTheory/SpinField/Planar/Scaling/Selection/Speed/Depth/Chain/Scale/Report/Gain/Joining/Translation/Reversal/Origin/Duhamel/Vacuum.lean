module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Response

/-! No order of the direct forcing is charged on graphs without legs. This holds for every visited set, before summing the inverse history. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Network Network.Flow Network.Flow.Room Finset MeasureTheory Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Carrier Fiber unit)
open Acceleration.Start
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Network.Volume (Space)
open Joining.Translation.Reversal.Origin (onChart)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {η a θ : Wide} {r u c b : ℝ} {X : Finset Site}
    {E : Set (Flow.Family × Space)}
    {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {S : F.Solvable ι T d o W}
    {v : ℝ → Fin d → ℝ}

local notation "V₀" => Acceleration.Start.Contact.raw F o η x

variable {K M : ℝ} {hK : 0 ≤ K} {hc : 1 ≤ c} {C : Rates}
    (A : Seam.Full e S hK hc v u r C M 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u)
    (hb : Bulk.Size G u r b) (hw : η.val < θ.val) (δ : ℝ)
    (hE : MeasurableSet E)
    (hf : 1 ≤ G.protect) (hu : u ≤ 1)

local notation "E₀" => Route.Trace.Component.Address.E A h hs hb hw δ hE X

open Precision.Seed (Bare Mark)
open Joining.Translation.Reversal.Origin (reserved)
open Residue (Expands)
variable (C₁ L₁ : ℝ)
local notation "D₀" => reserved (E₀) C₁ L₁
local notation "Y₀" => markedChart hf hu g y r X η
local notation "R₀" => residual (marked (D₀)) (slice hf hu g y r X η)
set_option maxHeartbeats 1500000

theorem empty_response (ha : η.val < a.val) (ha' : a.val ≤ θ.val)
    (w : Mark G u r X) (hw₀ : w.2.val.1 = 0) (m : ℕ) :
    R₀ a m w = 0 := by
  have hh := address_series A h hs hb hw δ hE hf hu C₁ L₁ ha ha' w
  have hz : Expands (fun _ => (0:ℝ)) (fun _ => (0:ℝ)) := by
    refine .of_forall fun _ => ?_
    simp only [smul_zero]
    exact hasSum_zero
  have he := hh.unique hz (Filter.EventuallyEq.of_eq (by
    funext s
    rw [(Arc.vacant_deriv (e := e) (S := S) (v := v) (b := b) X w.2 hw₀ s E a).deriv,
      sub_self,mul_zero]))
  exact (mul_eq_zero.mp (congrFun he m)).resolve_left (Slot.price_pos ..).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
