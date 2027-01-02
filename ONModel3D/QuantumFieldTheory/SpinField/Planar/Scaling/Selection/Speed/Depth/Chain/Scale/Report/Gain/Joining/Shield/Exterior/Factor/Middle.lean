module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Split the available width at its midpoint. This provides room for both terms of every commutator without assigning a width to a whole trajectory. -/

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
open Activation.Route.Trace
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

namespace Step

variable (s : Step η θ)

def high : Band η θ := ⟨s.a,s.lower.trans s.less,s.upper⟩
def low : Band η θ := ⟨s.b,s.lower,s.less.le.trans s.upper⟩

def mid : Wide := ⟨(s.a.val+s.b.val)/2,by
  constructor <;> linarith only [s.a.nonneg,s.b.nonneg,s.a.le_one,s.b.le_one]⟩

theorem b_mid : s.b.val < s.mid.val := by
  change s.b.val < (s.a.val+s.b.val)/2
  linarith only [s.less]

theorem mid_a : s.mid.val < s.a.val := by
  change (s.a.val+s.b.val)/2 < s.a.val
  linarith only [s.less]

def front : Step η θ := ⟨s.a,s.mid,s.lower.trans s.b_mid,s.mid_a,s.upper⟩
def back : Step η θ := ⟨s.mid,s.b,s.lower,s.b_mid,s.mid_a.le.trans s.upper⟩

def keep : Space F u r X →L[ℝ] Space F u r X :=
  (s.hold (Subset.refl _)).push

def hit (D : Program F u r η θ B) (j : ℕ) :
    Space F u r X →L[ℝ] Space F u r X :=
  (s.move D (Subset.refl _) j).push

theorem hold_apply (f : Table.Map (Fiber F u r X)) (w : Fiber F u r X) :
    (s.hold (Subset.refl _)).testTable f w = damp F (s.a.val-s.b.val) w.val * f w := by
  change N.eval _ (damp F _ w.val • N.dirac w) f = _
  rw [map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac]

theorem keep_keep (x : Space F u r X) :
    s.back.keep (s.front.keep x) = s.keep x := by
  refine Subtype.ext (ContinuousLinearMap.ext fun f => ?_)
  change N.eval _ (s.back.keep (s.front.keep x)) f = N.eval _ (s.keep x) f
  simp only [keep,Channel.push_eval]
  refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
  rw [hold_apply,hold_apply,hold_apply,← mul_assoc,damp,damp,damp,← Real.exp_add]
  refine congrArg (· * f w) (congrArg Real.exp ?_)
  change -(s.a.val-s.mid.val) * _ + -(s.mid.val-s.b.val) * _ = _
  ring

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
