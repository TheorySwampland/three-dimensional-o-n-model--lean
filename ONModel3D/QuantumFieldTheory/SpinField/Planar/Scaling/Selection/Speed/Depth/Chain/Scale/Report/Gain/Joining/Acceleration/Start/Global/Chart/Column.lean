module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Label

/-! Start with one unlabelled measure at the upper width. Adding the visited cell, lowering the output and dividing by the input charge gives every measured insertion at once. -/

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

open Activation (Label)

abbrev Rows (M : Model F) (n : ℕ) := Cell n → ℕ → Surface.Chart M n → N (Surface.Chart M n)

variable (θ : Wide) (R : Rows M n) (p : Cell n)

def kernel : Kernel Y Unit M n := fun a i w =>
  (Surface.charge a w)⁻¹ • lower a θ (tag (w.1.add p ()) (R p i w.2))

theorem charged (a : Wide) (i : ℕ) (w : U) :
    Surface.charge a w • kernel θ R p a i w =
      lower a θ (tag (w.1.add p ()) (R p i w.2)) := by
  rw [kernel,smul_inv_smul₀ (Surface.charge_pos ..).ne']

theorem natural (η : Wide) : Natural η θ (kernel θ R p) := by
  intro u v _ hu hv i w
  rw [charged,charged,lower_trans hu hv]

theorem tested (h : ∀ i f, Measurable fun g => N.eval _ (R p i g) f)
    (a : Wide) (i : ℕ) (f : Table.Map U) :
    Measurable (fun w => N.eval _ (kernel θ R p a i w) f) := by
  simp only [kernel,map_smul,_root_.smul_apply,smul_eq_mul]
  refine (Surface.charge_measurable a).inv.mul ?_
  refine measurable_from_prod_countable_right fun s => ?_
  simp only [lower,N.eval_push,tag,N.eval_reindex]
  exact h i (N.pre (Prod.mk (s.add p ())) (measurable_const.prodMk measurable_id)
    (Surface.lift a θ f))

theorem visited (a : Wide) (i : ℕ) (w : U) (f : Table.Map U)
    (hf : ∀ v, v.1.seen = insert p w.1.seen → f v = 0) :
    N.eval _ (kernel θ R p a i w) f = 0 := by
  rw [kernel,map_smul,_root_.smul_apply,lower,tag,N.eval_push,N.eval_reindex]
  refine smul_eq_zero_of_right _ (Eq.trans (congrArg (N.eval _ _) ?_) (map_zero _))
  refine Table.ext fun g => ?_
  rw [N.pre_apply,N.pull_apply,id_eq,hf _ rfl,mul_zero]
  rfl

theorem norm_le (a : Wide) (i : ℕ) (w : U) :
    ‖kernel θ R p a i w‖ ≤ (Surface.charge a w)⁻¹ * ‖down a θ (R p i w.2)‖ := by
  rw [kernel,norm_smul_of_nonneg (inv_pos.mpr (Surface.charge_pos ..)).le,← tag_down]
  exact mul_le_mul_of_nonneg_left (tag_norm ..) (inv_pos.mpr (Surface.charge_pos ..)).le

theorem tested_at (η : Wide) (hη : η.val ≤ θ.val) {T : Reading Y Unit M n}
    (hT : Scaled η θ T) (i j : ℕ) (w : U) :
    N.eval _ (Surface.charge η w • kernel θ R p η i w) (T η j) =
      N.eval _ (R p i w.2) (N.pre (Prod.mk (w.1.add p ())) (measurable_const.prodMk measurable_id)
        (T θ j)) := by
  rw [charged,lower_read hT le_rfl hη le_rfl,tag,N.eval_reindex]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
