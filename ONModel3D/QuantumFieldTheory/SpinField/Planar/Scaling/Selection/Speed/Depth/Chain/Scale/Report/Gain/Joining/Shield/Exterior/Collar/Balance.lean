module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Coefficient

/-! A differentiated inner reading has two terms. The outer generator still acts on the full variable test, including all orders of its explicit coefficients. -/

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

private theorem reassociate (m : ℕ) (A : ℕ → ℕ → ℝ) (B C : ℕ → ℕ → ℕ → ℝ) :
    splitAt m (fun i q => A i q + splitAt q (fun k j => B i k j + C i k j)) =
    splitAt m (fun p j => A p j + splitAt p (fun i k => B i k j)) +
      splitAt m (fun k q => splitAt q (fun i j => C i k j)) := by
  have ha (n : ℕ) (F G : ℕ → ℕ → ℝ) :
      splitAt n (fun i j => F i j + G i j) = splitAt n F + splitAt n G :=
    sum_add_distrib
  simp only [ha]
  rw [← add_assoc,Precision.Shuffle.group m B,Precision.Shuffle.cross m C]

namespace Step

variable (s : Step η θ) {D : Program F u r η θ B} (hs : Splits D)
    (hx : X ⊆ L) (hy : Y ⊆ R)
    (h : RoomFor r u u u X Y V) (h₁ : RoomFor r u u u L Y V)
    (h₂ : RoomFor r u u u R X V) (hv : ∀ j ∈ V, j ∈ L ↔ j ∉ R)
    (μ : Input F u r X) (ν : Space F u r Y) (T : Reading F u r V)

include hs hv in
theorem balance (ht : ∀ j, Stack.Symmetric s.b (T s.b j))
    (hf : ∀ j v, T s.a j v = damp F (s.a.val-s.b.val) v.val * T s.b j v)
    (m : ℕ) :
    s.slope D μ ν T h m =
      value h₁ s.b (s.advance D hx μ) ((s.hold (Subset.refl Y)).push ν) T m +
      splitAt m (fun k q => value h₂.swap s.b (s.carry (Subset.refl X) μ)
        ((s.move D hy k).push ν) T q) := by
  let x := s.carry (Subset.refl X) μ
  let y := (s.hold (Subset.refl Y)).push ν
  let A := fun i j => ((i+1:ℕ):ℝ) * pair h₁ s.b (s.carry hx μ (i+1)) y (T s.b j)
  let B := fun i k j => pair h₁ s.b ((s.move D hx k).push (μ i)) y (T s.b j)
  let C := fun i k j => pair h₂.swap s.b (x i) ((s.move D hy k).push ν) (T s.b j)
  refine Eq.trans ?_ ((reassociate m A B C).trans ?_)
  · refine Precision.Shuffle.congr fun i q _ => ?_
    rw [s.pair_hold h h₁ hx (hf q)]
    refine congrArg (A i q + ·) ?_
    unfold generator splitAt
    rw [map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [s.divide hs hx hy h h₁ h₂ hv k (ht _),
      pair_swap h₂ s.b _ _ (ht _)]
    rfl
  · refine congrArg (· + _) ?_
    refine Precision.Shuffle.congr fun p j _ => ?_
    rw [advance,pair_add,pair_smul,splitAt,splitAt,pair_sum]

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
