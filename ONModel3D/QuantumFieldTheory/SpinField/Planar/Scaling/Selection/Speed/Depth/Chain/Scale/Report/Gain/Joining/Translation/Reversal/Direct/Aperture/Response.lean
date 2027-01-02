module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Aperture.Frame
import Mathlib.Tactic.Abel

/-! After subtracting the empty-region response the remaining term is the volume insertion. For a fixed observation an old mark's chosen site is immaterial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture

open Finset Filter
open scoped Classical Topology
open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open scoped NNReal

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {a₀ θ : Wide}
    {r u K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c a₀ o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {b t : ℝ} {M : Rates} {m₁ : ℝ}

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    (A : Seam.Full e s hK hc v u r M m₁ 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)

variable {X Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}

open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (unit)

open Precision.Seed (Bare)
open Acceleration.Support (Fiber)
set_option maxHeartbeats 800000
open Calibration.Parent.Seed.Shell (shell atSite)
open Slot (price price_pos)
open Residue (Expands)
variable {a : Wide}
variable {u₁ : ℝ} {M₁ : Rates} {m₂ : ℝ}
    (A₁ : Seam.Full e s hK hc v u₁ r M₁ m₂ 0)
    (hs₁ : Acceleration.Start.Contact.Setup G T u₁)
    (hb₁ : Bulk.Size G u₁ r b) (hu : u₁ ≤ u)

local notation "R" => Seam.Full.response e s v b

theorem constant (z : ℝ) (a : Wide) (w : Fiber G u₁ r X) (V : Values) :
    R D z a (wide hu w) (fun _ => V) = R D z a w (fun _ => V) := by
  unfold Seam.Full.response Stage.response Seam.reading Acceleration.Start.Contact.exterior Drift.read
  rfl

theorem variable_part (z : ℝ) (a : Wide) (w : Fiber G u₁ r X) (V : Site → Values) :
    R D z a (wide hu w) V - R ∅ z a (wide hu w) V =
      R D z a w V - R ∅ z a w V := by
  simp only [Seam.Full.response,Stage.response,add_sub_add_right_eq_sub,
    add_sub_add_left_eq_sub]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture
end
