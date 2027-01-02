module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Fixed

/-! After restriction to a fixed word the input at the shared price can be read inside exactly its own cells. No factor depending on the unused volume is incurred. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Source drop width_lower)
open Precision
open Precision.Seed (Bare Mark Inputs)
open scoped Classical Topology

variable {κ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {η θ : Wide} {u r B : ℝ} {X : Finset Site}
    (D : Bare F u r X η θ B) (S : Source F u r θ V)
    (P : Inputs V (N (Mark F u r X))) (v : V)

variable {A : Type} [Fintype A]
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (t : ℝ) (c : ↥X → A)


open Acceleration.Support (point unit)
open Acceleration.Start (includeCell includeCell_point)
open Joining.Translation.Reversal.Origin (room extend_eq subword)
open Joining.Precision.Circuit.Board (RoomFor)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (empty_join)
set_option maxHeartbeats 1100000

variable {R : Finset Site} (h : R ⊆ X) (p : ↥R → A)

open Joining.Translation.Reversal.Origin (Arranged same_window window)
open Joining.Translation.Reversal.Direct.Stack (Same Symmetric)
open Acceleration.Start (price_damp)
variable {b : Wide}

def fixedGraph (hb : b.val < θ.val) :=
  drop F u r X hb.le (includeCell F r S.lower h (Seed.background S U (Seed.rest R) p))

theorem mass_fixed (hb : b.val < θ.val)
    (hi : ∀ i, ∑ a, U i a = point θ (unit F (r/2) r {0})) :
    Same b (mass S U hb (prescribe h p)) (fixedGraph S U h p hb) := by
  rw [mass,fixed_background S U h p hi,fixedGraph]
  refine drop_same hb.le ?_
  have he := same_window S.lower (fixed_small S U h p)
  unfold Joining.Translation.Reversal.Origin.window includeCell at he
  rw [N.reindex_comp] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
