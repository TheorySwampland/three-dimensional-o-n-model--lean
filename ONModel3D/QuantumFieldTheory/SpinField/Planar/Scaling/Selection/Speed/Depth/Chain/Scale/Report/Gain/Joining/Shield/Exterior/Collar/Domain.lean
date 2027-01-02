module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Balance

/-! Tables on an increasing region agree after charging the price of the actual graph. The same identity holds under any pair of signed local tests. -/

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

abbrev Tables (F : Frame κ) (u r : ℝ) := ∀ V, Reading F u r V

def Coherent (η : Wide) (T : Tables F u r) : Prop :=
  ∀ {V L : Finset Site} {a b : Wide}, η.val ≤ a.val → η.val ≤ b.val →
    ∀ (j : ℕ) (w : Fiber F u r V) (z : Fiber F u r L), nodes w.val = nodes z.val →
      Slot.price F a.val w.val * T V a j w = Slot.price F b.val z.val * T L b j z

namespace Coherent

variable {T : Tables F u r} (ht : Coherent η T)
    (h : RoomFor r u u u X Y V) (h' : RoomFor r u u u X Y L)

include ht

theorem invariant (ha : η.val ≤ a.val) (j : ℕ) : Stack.Symmetric a (T V a j) :=
  fun w z hwz => ht ha ha j w z hwz

theorem scale (ha : η.val ≤ a.val) (hb : η.val ≤ b.val)
    (j : ℕ) (w : Fiber F u r V) :
    T V a j w = damp F (a.val-b.val) w.val * T V b j w := by
  apply mul_left_cancel₀ (price_pos F a.val w.val).ne'
  rw [← mul_assoc,price_damp,sub_sub_cancel]
  exact ht ha hb j w w rfl

theorem pair_eq (ha : η.val ≤ a.val) (x : Space F u r X) (y : Space F u r Y) (j : ℕ) :
    pair h a x y (T V a j) = pair h' a x y (T L a j) := by
  rw [pair_apply,pair_apply]
  apply congrArg (N.eval _ (N.product x y))
  refine Table.ext fun ⟨w,z⟩ => ?_
  rw [together,together,N.pull_apply,N.pull_apply]
  have he := ht ha ha j (h.joined (w,z)) (h'.joined (w,z)) rfl
  have hp := (price_pos F a.val (h.joined (w,z)).val).ne'
  have he' : T V a j (h.joined (w,z)) = T L a j (h'.joined (w,z)) :=
    mul_left_cancel₀ hp he
  rw [he']

theorem value_eq (ha : η.val ≤ a.val) (μ : Input F u r X)
    (ν : Space F u r Y) (m : ℕ) :
    value h a μ ν (T V) m = value h' a μ ν (T L) m :=
  Precision.Shuffle.congr fun i j _ => ht.pair_eq h h' ha (μ i) ν j

end Coherent

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
