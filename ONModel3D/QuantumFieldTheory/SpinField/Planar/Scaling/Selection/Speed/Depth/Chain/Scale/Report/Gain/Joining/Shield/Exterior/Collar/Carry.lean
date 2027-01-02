module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Silent

/-! Changing the width of an unchanged local family preserves its vanishing against all exterior tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Finset Filter Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Channel damp drop price_damp)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare)
open Translation.Reversal.Direct
open Activation.Route.Trace (enlarge measurable_enlarge)
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

open Precision.Shuffle (splitAt)

variable {m : ℕ} {Z : Finset Site} {μ : Input F u r X} {T : Tables F u r}
    (s : Step η θ)

theorem Step.value_hold (h : RoomFor r u u u X Y V)
    (ν : Space F u r Y) (P : Reading F u r V)
    (hf : ∀ j v, P s.a j v = damp F (s.a.val-s.b.val) v.val * P s.b j v) :
    value h s.a μ ν P m =
      value h s.b (s.carry (Subset.refl X) μ) ((s.hold (Subset.refl Y)).push ν) P m :=
  Precision.Shuffle.congr fun _ j _ => s.pair_hold h h (Subset.refl X) (hf j) _ _

theorem Silent.carry (ht : Coherent η T) (he : Silent T s.a Z μ m) :
    Silent T s.b Z (s.carry (Subset.refl X) μ) m := by
  intro Y V hd h ν j hj
  refine s.cancel h _ _ j (ht.invariant s.lower.le) (fun x => ?_) ν
  rw [← s.value_hold h x (T V) (ht.scale (s.lower.trans s.less).le s.lower.le)]
  exact he hd h x j hj

theorem split_vanish (m : ℕ) (f : ℕ → ℕ → ℝ) (he : ∀ i j, j ≤ m → f i j = 0) :
    splitAt m f = 0 :=
  Finset.sum_eq_zero fun i _ => he i _ (Nat.sub_le ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
