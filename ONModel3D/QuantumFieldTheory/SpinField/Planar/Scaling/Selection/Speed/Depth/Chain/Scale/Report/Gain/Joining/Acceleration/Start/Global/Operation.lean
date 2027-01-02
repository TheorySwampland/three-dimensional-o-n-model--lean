module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Expense
import Mathlib.Tactic.Positivity

/-! An insertion on the registered sphere acts on normal graph measures. The derivative degree and physical mesh size are independent. -/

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

abbrev Kernel (I Z : Type) (M : Model F) (m : ℕ) :=
  Wide → ℕ → Surface.State I Z M m → N (Surface.State I Z M m)

structure Bound (η θ : Wide) (h₀ : ℕ) (B : ℝ) (K : Kernel I Z M m) : Prop where
  room : η.val < θ.val
  one : 1 ≤ B
  test : ∀ a i f, Measurable fun x => N.eval _ (K a i x) f
  cost : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i x,
    ‖K a i x‖ ≤ (h₀ + mass x) * B^(i+1)

variable {K : Kernel I Z M m} (h : Bound η θ h₀ B K)

def pass (h : η.val < θ.val) (n k : ℕ) : N W →L[ℝ] N W :=
  N.push id (loss h n k) measurable_id (loss_measurable h n k) zero_le_one (loss_le h n k)

theorem pass_bound (h : η.val < θ.val) (n k : ℕ) :
    ‖pass (M := M) (I := I) (Z := Z) (m := m) h n k‖ ≤ 1 :=
  N.norm_push_le _ _ _ _ _ _

namespace Bound

def channel (hn : h₀ ≤ n) (hk : k < n) (i : ℕ) :
    Channel W W (n * Start.factor B (θ.val-η.val)^(i+1)) where
  run x := loss h.room n k x • K (Start.width h.room n (k+1)) i x
  test f := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    exact (loss_measurable h.room n k).mul (h.test _ _ _)
  nonneg := by
    have := factor_one h.one (sub_pos.mpr h.room)
    positivity
  cost x := by
    have hp := (loss_pos h.room n k x).le
    rw [norm_smul_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left (h.cost _ (width_lower ..) (width_upper ..) i x) hp).trans
      (loss_bound h.one h.room hk hn x i)

def operation (n : ℕ) : Operation (N W) where
  relax := pass h.room (max n h₀)
  insert k i := if hk : k < max n h₀ then
    (h.channel (le_max_right n h₀) hk i).push else 0

theorem expense (hn : h₀ ≤ n) :
    (h.operation n).Expense n (Start.factor B (θ.val-η.val)) where
  one := factor_one h.one (sub_pos.mpr h.room)
  relax := fun k _ => pass_bound h.room _ k
  insert := by
    intro k hk i
    have hl : k < max n h₀ := hk.trans_le (le_max_left _ _)
    simp only [operation,dite_eq_left hl]
    exact (h.channel (le_max_right _ _) hl i).bound.trans_eq
      (congrArg (fun t : ℕ => t * Start.factor B (θ.val-η.val)^(i+1)) (max_eq_left hn))

end Bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
