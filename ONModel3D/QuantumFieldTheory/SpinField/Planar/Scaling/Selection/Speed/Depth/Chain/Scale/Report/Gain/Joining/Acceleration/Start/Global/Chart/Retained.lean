module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Cloud
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Background.Operation

/-! Use the same physical rows with the original exterior label to obtain the single whole-sphere kernel for forward expansion. -/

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

variable {α : Type} [Fintype α]
    (q : α → Atlas.Space) (d : α → ℝ) (hd : ∀ i, 0 < d i)
    (ha : a.val ≤ θ.val)
local notation "X" => Surface.State Unit Unit M n

variable (θ : Wide) (R : Rows M n)

def retained : Kernel Unit Unit M n := fun a i w =>
  if h : a.val ≤ θ.val then
    (Background.price M q d D a w.2.val)⁻¹ •
      tag w.1 (adjust q d hd h (∑ p, R p i w.2))
  else 0

def retainedCount (n : ℕ) :=
  Fintype.card (Cell n) + ⌈Atlas.Gap.total q d (1/(n:ℝ))⌉₊

def Allowance (η : Wide) (B : ℝ) :=
  ∀ a : Wide, η.val ≤ a.val → ∀ hh : a.val ≤ θ.val, ∀ i (g : V),
    ‖adjust q d hd hh (∑ p, R p i g)‖ ≤
      Background.price M q d D a g.val *
        (((retainedCount q d n:ℕ):ℝ) + Background.extent q d D g.val F) * B^(i+1)

theorem retained_test (hm : ∀ p i f, Measurable fun g => N.eval _ (R p i g) f)
    (a : Wide) (i : ℕ) (f : Table.Map X) :
    Measurable (fun w => N.eval _ (retained q d hd θ R a i w) f) := by
  by_cases h : a.val ≤ θ.val
  · simp only [retained,dite_eq_left h,map_smul,_root_.smul_apply,smul_eq_mul]
    refine (((Background.measurable_price M q d D a).comp
      (measurable_subtypeVal.comp measurable_snd)).inv).mul ?_
    refine measurable_from_prod_countable_right fun s => ?_
    simp only [tag,adjust,N.eval_reindex,N.eval_push,map_sum,_root_.sum_apply]
    exact measurable_fun_sum _ fun p _ => hm p i (N.pull id (factor q d a θ) measurable_id
      (factor_measurable q d a θ) zero_le_one (factor_bound q d hd h)
      (N.pre (Prod.mk s) (measurable_const.prodMk measurable_id) f))
  simp only [retained,dite_eq_right h,map_zero,_root_.zero_apply]
  exact measurable_const

theorem retained_bound (hh : η.val < θ.val) (hB : 1 ≤ B)
    (hm : ∀ p i f, Measurable fun g => N.eval _ (R p i g) f)
    (h : Allowance q d hd θ R η B) :
    Background.Bound q d η θ (retainedCount q d n) B (retained q d hd θ R) where
  room := hh
  one := hB
  test := retained_test q d hd θ R hm
  cost := by
    intro a hl hu i w
    have hp := Background.price_pos M q d D a w.2.val
    rw [retained,dite_eq_left hu,norm_smul_of_nonneg (inv_pos.mpr hp).le]
    refine (mul_le_mul_of_nonneg_left ((tag_norm ..).trans (h a hl hu i w.2))
      (inv_pos.mpr hp).le).trans ?_
    rw [mul_assoc (Background.price ..),inv_mul_cancel_left₀ hp.ne']
    exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
