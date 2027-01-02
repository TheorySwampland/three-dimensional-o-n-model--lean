module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Backward.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Error
import Mathlib.Tactic.Abel

/-! A further ordinary insertion minus differentiation gives the next residual power. Each power respects the price and the permutation symmetry on that fixed domain. -/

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
open Duhamel (residualPower power_matches power_value)
variable {D : Program F u r η θ B} {T : Tables F u r}
    (hn : ∀ V, (D V).Natural) (ht : Coherent η T)

namespace Backward

local notation "Q" => residualPower (plain (D V)) (T V)

include hn ht

theorem scaled (s : Step η θ) (k j : ℕ) (w : Fiber F u r V) :
    Q k s.a j w = damp F (s.a.val-s.b.val) w.val * Q k s.b j w :=
  (power_matches (closed_natural (plain_closed _ (hn V))) (ht.scaled D V) k j
    s.b s.a s.lower s.less.le s.upper w).symm

theorem invariant (hs : Splits D) (ha : η.val < a.val) (hb : a.val ≤ θ.val) (k j : ℕ) :
    Stack.Symmetric a (Q k a j) := by
  induction k generalizing j with
  | zero => exact ht.invariant ha.le j
  | succ k ih =>
    intro w z he
    have h₁ := power_value (closed_natural (plain_closed _ (hn V))) (ht.scaled D V) ha hb k j
    rw [h₁,h₁,mul_sub,mul_sub,mul_sum,mul_sum,
      mul_left_comm _ ((j+1:ℕ):ℝ),mul_left_comm (Slot.price ..) ((j+1:ℕ):ℝ),ih (j+1) w z he]
    exact congrArg (· - _) (sum_congr rfl fun i _ => hs.invariant V ha.le i (ih _) w z he)

theorem generator (s : Step η θ) (k m : ℕ) :
    Q (k+1) s.a m =
      s.generator D (Q k) m - ((m+1:ℕ):ℝ) • Q k s.a (m+1) := by
  have hd := closed_natural (plain_closed _ (hn V))
  have hs := ht.scaled D V
  refine Table.ext fun w => ?_
  rw [power_value hd hs (s.lower.trans s.less) s.upper]
  change _ = s.generator D (Q k) m w - ((m+1:ℕ):ℝ) * Q k s.a (m+1) w
  rw [s.generator_apply,mul_sum]
  exact congrArg (· - _) (sum_congr rfl fun i _ =>
    hd s.b s.a s.lower s.less.le s.upper i w _ _
      (power_matches hd hs k (m-i) s.b s.a s.lower s.less.le s.upper))

theorem slope (s : Step η θ) (h : RoomFor r u u u X Y V) (μ : Input F u r X)
    (ν : Space F u r Y) (k m : ℕ) :
    s.slope D μ ν (Q k) h m =
      ((m+1:ℕ):ℝ) * value h s.a μ ν (Q k) (m+1) + value h s.a μ ν (Q (k+1)) m := by
  rw [Step.slope,value,value,← smul_eq_mul,Precision.Shuffle.derivative]
  unfold splitAt
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [generator hn ht s,map_sub,map_smul]
  simp only [smul_eq_mul]
  abel

end Backward

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
