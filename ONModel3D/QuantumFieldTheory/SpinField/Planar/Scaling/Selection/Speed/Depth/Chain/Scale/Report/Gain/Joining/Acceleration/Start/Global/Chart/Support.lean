module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Column

/-! It suffices to control the untagged insertion on the original chart. Its labelled version has exactly the support and the local area charge needed for reversal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart

open Network Network.Flow
open Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical Spherical.Projection
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology

variable {κ I Z : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {η θ a b : Wide} {B : ℝ}
local notation "Y" => Cell n
local notation "V" => Surface.Chart M n
local notation "W" => Surface.State I Z M n
local notation "D" => 1/(n:ℝ)
local notation "U" => Surface.State (Cell n) Unit M n
set_option maxHeartbeats 1600000

variable {R : Rows M n}

def Retains (R : Rows M n) : Prop :=
  ∀ p i (g : V) (A : Finset Y), M.Valid Cell.center D A g.val → ∀ f : Table.Map V,
    (∀ v, M.Valid Cell.center D (insert p A) v.val → f v = 0) → N.eval _ (R p i g) f = 0

def Paid (η θ : Wide) (B : ℝ) (R : Rows M n) : Prop :=
  ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i (g : V) (A : Finset Y),
    ∑ p ∈ A, ‖down a θ (R p i g)‖ ≤
      Surface.price M D a g.val * ((A.card + Surface.size F D g.val) * B^(i+1))

theorem placed (hr : Retains R) (θ : Wide) (p : Y) (a : Wide) (i : ℕ) (w : U)
    (hw : Seed.Located w) (f : Table.Map U) (hf : ∀ v, Seed.Located v → f v = 0) :
    N.eval _ (kernel θ R p a i w) f = 0 := by
  rw [kernel,map_smul,_root_.smul_apply,lower,tag,N.eval_push,N.eval_reindex]
  refine smul_eq_zero_of_right _ (hr p i w.2 w.1.seen hw _ fun g hg => ?_)
  rw [N.pre_apply,N.pull_apply,id_eq,hf (w.1.add p (),g) hg,mul_zero]

theorem rule (hr : Retains R) (hb : Paid η θ B R) :
    Seed.Rule η θ B (kernel θ R) where
  visited := visited θ R
  placed := placed hr θ
  charged := by
    intro a hl hu i w A
    refine (sum_le_sum (fun p _ => norm_le θ R p a i w)).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (hb a hl hu i w.2 A)
      (inv_pos.mpr (Surface.charge_pos a w)).le).trans ?_
    rw [Surface.charge,inv_mul_cancel_left₀ (Surface.price_pos ..).ne']
    exact le_rfl

def untag (hθ : M.loss ≤ θ.val) (v : N V) :=
  erase M n θ hθ (tag plain v)

theorem untagged (ha : M.loss ≤ η.val) (hθ : η.val ≤ θ.val)
    (R : Rows M n) (p : Y) (i : ℕ) (w : U) :
    Seed.columnAt ha (kernel θ R) p i w = untag (ha.trans hθ) (R p i w.2) := by
  rw [Seed.columnAt,charged,erase_lower _ ha hθ]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
