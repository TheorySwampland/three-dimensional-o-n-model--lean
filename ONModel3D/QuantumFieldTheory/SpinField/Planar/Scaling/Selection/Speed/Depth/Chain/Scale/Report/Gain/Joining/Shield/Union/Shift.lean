module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Generator.Test
import Mathlib.Tactic.Abel
/-! Move one component through the derivative steps taken by the other. The cost depends on the actual idle time in its own subdivision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested swap)
open Acceleration.Start (Channel damp width_step width_lower width_upper price_damp)
open Slot (price price_pos)

variable {κ W U V : Type} [MeasurableSpace W] [MeasurableSpace U] [MeasurableSpace V]
    {F : Frame κ} {η θ : Wide} {B C K : ℝ} {X Y Z : Finset Site}
    {n k p q : ℕ} {D : Record F W η θ B X} {E : Record F U η θ C Y}
    {R : Record F V η θ K Z} {a b : Wide}

variable (D)

def closed : Prop :=
  ∀ a b : Wide, η.val ≤ a.val → a.val ≤ b.val → b.val ≤ θ.val →
    ∀ (i : ℕ) (w : W) (f g : Table.Map W),
    (∀ y, damp F (b.val-a.val) (D.graph y) * f y = g y) →
      N.eval W (D.run b i w) g =
        damp F (b.val-a.val) (D.graph w) * N.eval W (D.run a i w) f

theorem closed_tighten (hd : D.Natural) (ha : η.val < a.val) (hb : a.val < θ.val) :
    (D.tighten ha hb).closed :=
  fun u v hu => hd u v (ha.trans_le hu)

def loss (_D : Record F W η θ B X) (n : ℕ) := (θ.val-η.val)/(max n X.card:ℕ)

theorem loss_nonneg (n : ℕ) : 0 ≤ D.loss n :=
  div_nonneg (sub_nonneg.mpr D.room.le) (Nat.cast_nonneg _)

def shift (n q : ℕ) : N W →L[ℝ] N W :=
  N.push id (fun w => damp F (q * D.loss n) (D.graph w)) measurable_id
    ((Acceleration.Start.measurable_damp _ _).comp D.measured)
    zero_le_one (fun _ => Acceleration.Start.damp_bound _
      (mul_nonneg (Nat.cast_nonneg _) (D.loss_nonneg _)) _)

theorem shift_zero (n : ℕ) (x : N W) : D.shift n 0 x = x := by
  apply N.ext
  intro f
  rw [shift,N.eval_push]
  refine congrArg (N.eval W x) (Table.ext fun w => ?_)
  simp only [N.pull_apply,damp,Nat.cast_zero,zero_mul,neg_zero,Real.exp_zero,one_mul,id_eq]

theorem shift_atom (hk : k+q ≤ n) (x : W) :
    D.shift n q (D.atom (D.level n k) x) = D.atom (D.level n (k+q)) x := by
  rw [atom,map_smul,shift,N.push_dirac,id_eq,smul_smul,price_damp,atom]
  have he : (D.level n k).val - q*D.loss n = (D.level n (k+q)).val := by
    by_cases hz : n = 0
    · rw [show q = 0 by omega,Nat.cast_zero,zero_mul,sub_zero,Nat.add_zero]
    have h : 0 < max n X.card := by omega
    rw [level,level,Acceleration.Start.width_val D.room h (by omega),
      Acceleration.Start.width_val D.room h (by omega),Nat.cast_add,add_mul,loss]
    abel
  rw [he]

theorem shift_pass (n q : ℕ) (x : N W) :
    D.shift n (q+1) x = D.pass (max n X.card) (D.shift n q x) := by
  apply N.ext
  intro f
  simp only [shift,pass,N.eval_push]
  refine congrArg (N.eval W x) (Table.ext fun w => ?_)
  simp only [N.pull_apply,id_eq,← mul_assoc,damp,loss,← Real.exp_add]
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,neg_add,add_mul]

theorem pass_shift (n q : ℕ) (x : N W) :
    D.shift n q (D.pass (max n X.card) x) = D.pass (max n X.card) (D.shift n q x) := by
  apply N.ext
  intro f
  simp only [shift,pass,N.eval_push]
  refine congrArg (N.eval W x) (Table.ext fun w => ?_)
  simp only [N.pull_apply,id_eq]
  exact mul_left_comm _ _ _

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
