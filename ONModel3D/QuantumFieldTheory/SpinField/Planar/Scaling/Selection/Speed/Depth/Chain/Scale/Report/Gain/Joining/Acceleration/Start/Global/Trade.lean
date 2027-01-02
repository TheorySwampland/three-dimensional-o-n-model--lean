module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Paired
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Width
import Mathlib.Tactic.Ring

/-! Lower a registered graph measure to a common terminal width. The auxiliary labels and actual poles remain unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology
variable {κ I Z : Type} {F : Frame κ} {M : Model F} {m n k h₀ : ℕ}
    {η θ : Wide} {B : ℝ}
local notation "W" => Surface.State I Z M m

variable {a b c : Wide} {l j r : ℕ} {K : Kernel I Z M m} {T : Reading I Z M m}

def lower (a b : Wide) : N W →L[ℝ] N W :=
  N.push id (Surface.relax a b) measurable_id (Surface.relax_measurable a b)
    zero_le_one (Surface.relax_le a b)

def atom (a : Wide) (w : W) : N W := Surface.charge a w • N.dirac w

theorem lower_price (h : a.val ≤ b.val) (w : W) :
    Surface.charge b w * Surface.relax a b w = Surface.charge a w := by
  rw [Surface.charge,Surface.charge,Surface.price,Surface.price,Surface.relax,
    max_eq_right (sub_nonneg.mpr h),mul_assoc _ (exp _),← Real.exp_add]
  congr 2
  ring

theorem lower_bound (a b : Wide) :
    ‖lower (I := I) (Z := Z) (M := M) (m := m) a b‖ ≤ 1 :=
  N.norm_push_le _ _ _ _ _ _

theorem lower_same (a : Wide) (x : N W) : lower a a x = x := by
  apply N.ext
  intro f
  rw [lower,N.eval_push]
  refine congrArg _ (Table.ext fun w => ?_)
  simp only [N.pull_apply,id_eq,Surface.relax,sub_self,max_self,neg_zero,zero_mul,
    Real.exp_zero,one_mul]

theorem lower_atom (h : a.val ≤ b.val) (w : W) : lower a b (atom b w) = atom a w := by
  rw [atom,map_smul,lower,N.push_dirac,smul_smul,lower_price h,id_eq,atom]

theorem lower_trans (h : a.val ≤ b.val) (h' : b.val ≤ c.val) (x : N W) :
    lower a b (lower b c x) = lower a c x := by
  apply N.ext
  intro f
  simp only [lower,N.eval_push]
  refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
  simp only [N.pull_apply,id_eq,← mul_assoc]
  apply mul_left_cancel₀ (Surface.charge_pos c w).ne'
  rw [← mul_assoc,← mul_assoc,lower_price h',lower_price h,← mul_assoc,lower_price (h.trans h')]

def Natural (η θ : Wide) (K : Kernel I Z M m) : Prop :=
  ∀ a b : Wide, η.val ≤ a.val → a.val ≤ b.val → b.val ≤ θ.val → ∀ i w,
    lower a b (Surface.charge b w • K b i w) = Surface.charge a w • K a i w

theorem lower_read (ht : Scaled η θ T) (ha : η.val ≤ a.val) (hab : a.val ≤ b.val)
    (hb : b.val ≤ θ.val) (x : N W) (j : ℕ) :
    N.eval _ (lower a b x) (T a j) = N.eval _ x (T b j) := by
  rw [lower,N.eval_push]
  refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
  apply mul_left_cancel₀ (Surface.charge_pos b w).ne'
  rw [N.pull_apply,id_eq,← mul_assoc,lower_price hab]
  exact ht a b ha hab hb j w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
