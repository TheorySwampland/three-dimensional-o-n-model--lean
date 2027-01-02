module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Margin
import Mathlib.Tactic.Abel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Residual

/-! The remainder in the product rule is exactly the Duhamel residual. This expression keeps the dependence of the physical chart on the moving parameter. -/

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

variable {D : Program F u r η θ B} {T : Tables F u r}
    (hn : ∀ V, (D V).Natural) (ht : Coherent η T)

include ht in
theorem Coherent.scaled (D : Program F u r η θ B) (V : Finset Site) :
    (plain (D V)).Scaled (T V) :=
  ⟨fun _ _ ha hab _ j w => ht ha (ha.trans hab) j w w rfl⟩

namespace Step

variable (s : Step η θ)

include ht hn

theorem residual (V : Finset Site) (j : ℕ) :
    Duhamel.residual (plain (D V)) (T V) s.a j =
      s.generator D (T V) j - ((j+1:ℕ):ℝ) • T V s.a (j+1) := by
  have hd := closed_natural (plain_closed _ (hn V))
  have hs := ht.scaled D V
  refine Table.ext fun w => ?_
  rw [Duhamel.residual_apply hd hs (s.lower.trans s.less) s.upper]
  change _ = s.generator D (T V) j w - ((j+1:ℕ):ℝ) * T V s.a (j+1) w
  rw [generator_apply,mul_sum]
  refine congrArg (· - _) (sum_congr rfl fun i _ => ?_)
  exact hd s.b s.a s.lower s.less.le s.upper i w _ _
    (Duhamel.matching hs (j-i) s.b s.a s.lower s.less.le s.upper)

theorem slope_error (h : RoomFor r u u u X Y V) (μ : Input F u r X) (ν : Space F u r Y)
    (m : ℕ) :
    s.slope D μ ν (T V) h m =
      ((m+1:ℕ):ℝ) * value h s.a μ ν (T V) (m+1) +
        splitAt m (fun i j => pair h s.a (μ i) ν
          (Duhamel.residual (plain (D V)) (T V) s.a j)) := by
  rw [slope,value,← smul_eq_mul,Precision.Shuffle.derivative]
  unfold splitAt
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [residual hn ht s,map_sub,map_smul]
  simp only [smul_eq_mul]
  abel

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
