module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Defect
import Mathlib.Tactic.FieldSimp

/-! Translate the exact whole-space insertion identity at a graph to its charged exterior discrepancy on the actual box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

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
set_option maxHeartbeats 1500000

open RealArc (column matrix sampled shrink)
open Acceleration.Start.Local (region)

namespace Far

variable {R : Finset Site} {A₀ J₀ : Type} [NormedAddCommGroup J₀] [NormedSpace ℝ J₀]
    (L : Source G u r θ J₀)
    (U : Site → A₀ → Acceleration.Support.Space G (r/2) r {0}) (p : ↥R → A₀)
    (ha : η.val < a.val) (ha' : a.val < θ.val)

local notation "D₀" => Route.Trace.Component.Address.E A h hs hb hw δ MeasurableSet.univ
local notation "J" => Bulk.display G T b r Set.univ (V₀ 0) (fun _ => V₀ 0)
  (column e S v 0) (matrix e S 0) (sampled (shrink S) η x 0)


include ha ha' in
theorem charged_box {n : ℕ} (hR : R ⊆ box n) (w : Fiber G (r/2) r R)
    (hd : Seam.Full.response e S v b Set.univ 0 a (place L hR w) (fun _ => V₀ 0) -
        deriv (fun t => V₀ t w.val) 0 =
      -(∫ z in (region r (box n))ᶜ, J w.val z)) :
    discrepancyTable hf hu g y (D₀ (box n)) a (place L hR w) =
      flux G a c r J w.val n := by
  have h₁ := physical_entry A h hs hb hw δ MeasurableSet.univ hf hu ha ha' (place L hR w)
  change Slot.price G a.val w.val * _ = Transfer.amount c w.val *
    (Seam.Full.response e S v b Set.univ 0 a (place L hR w) (fun _ => V₀ 0) -
      deriv (fun t => V₀ t w.val) 0) at h₁
  rw [hd] at h₁
  refine mul_left_cancel₀ (Slot.price_pos G a.val w.val).ne' ?_
  rw [h₁,flux]
  have hp := Slot.price_pos G a.val w.val
  field_simp

def slope (a : Wide) (ha' : a.val < θ.val) (n : ℕ) :=
  N.eval _ (letters L U p ha')
    (narrow L R (discrepancyTable hf hu g y (D₀ (box n)) a))

theorem slope_read {n : ℕ} (hR : R ⊆ box n) :
    slope A h hs hb hw δ hf hu L U p a ha' n =
      N.eval _ (fixedGraph L U hR p ha') (discrepancyTable hf hu g y (D₀ (box n)) a) :=
  letters_read L U p ha' _ hR

end Far

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
