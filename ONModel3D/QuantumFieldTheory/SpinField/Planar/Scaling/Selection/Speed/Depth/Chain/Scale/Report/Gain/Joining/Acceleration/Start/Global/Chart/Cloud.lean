module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Background.Table

/-! Restore the marginal spherical price after keeping an arbitrary cloud of exterior centers. Both physical tests are taken at the same label. -/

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

def factor (a θ : Wide) (g : V) := Background.price M q d D a g.val / Surface.price M D θ g.val

theorem factor_measurable (a θ : Wide) : Measurable (fun g : V => factor q d a θ g) :=
  ((Background.measurable_price M q d D a).comp measurable_subtypeVal).div
    ((Surface.price_measurable M D θ).comp measurable_subtypeVal)

include hd ha in
theorem factor_bound (g : V) : |factor q d a θ g| ≤ 1 := by
  have hp := Surface.price_pos M D θ g.val
  rw [factor,abs_of_pos (div_pos (Background.price_pos ..) hp),div_le_one hp]
  exact (Background.mono q d hd ha M D g.val).trans
    (Background.price_le M q d D θ g.val hd)

def adjust : N V →L[ℝ] N V :=
  N.push id (factor q d a θ) measurable_id (factor_measurable q d a θ) zero_le_one
    (factor_bound q d hd ha)

omit [Fintype α] in
theorem adjusted (g : V) :
    Surface.price M D θ g.val * factor q d a θ g = Background.price M q d D a g.val := by
  rw [factor,mul_div_cancel₀ _ (Surface.price_pos ..).ne']

theorem adjust_eval (T : Table.Map X) (y : Activation.Label Unit Unit) (x : N V)
    (S : Table.Map X)
    (hs : ∀ g : V, Background.price M q d D a g.val * S (y,g) =
      Surface.price M D θ g.val * T (y,g)) :
    N.eval _ (tag y (adjust q d hd ha x)) S = N.eval _ (tag y x) T := by
  simp only [tag,adjust,N.eval_reindex,N.eval_push]
  refine congrArg _ (Table.ext fun g => ?_)
  rw [N.pull_apply,id_eq,N.pre_apply,N.pre_apply]
  apply mul_left_cancel₀ (Surface.price_pos M D θ g.val).ne'
  rw [← mul_assoc,adjusted,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
