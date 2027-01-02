module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Background.Width
import Mathlib.Tactic.Positivity

/-! A spherical insertion with an explicit charge for the fixed cloud and a separate charge for the current graph defines a bounded operation on signed measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Background

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology

variable {κ I Z α : Type} [Fintype α] {F : Frame κ} {M : Model F} {m n k h₀ : ℕ}
    {η θ : Wide} {B : ℝ}
    (q : α → Atlas.Space) (d : α → ℝ)

local notation "W" => Surface.State I Z M m

structure Bound (η θ : Wide) (h₀ : ℕ) (B : ℝ) (K : Kernel I Z M m) : Prop where
  room : η.val < θ.val
  one : 1 ≤ B
  test : ∀ a i f, Measurable fun x => N.eval _ (K a i x) f
  cost : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i x,
    ‖K a i x‖ ≤ (h₀ + mass q d x) * B^(i+1)

def pass (hd : ∀ i, 0 < d i) (h : η.val < θ.val) (n : ℕ) : N W →L[ℝ] N W :=
  N.push id (debit q d h n) measurable_id (measurable_debit q d h n)
    zero_le_one (debit_le q d hd h n)

theorem pass_bound (hd : ∀ i, 0 < d i) (h : η.val < θ.val) (n : ℕ) :
    ‖pass (M := M) (I := I) (Z := Z) (m := m) q d hd h n‖ ≤ 1 :=
  N.norm_push_le _ _ _ _ _ _

namespace Bound

variable {q d} {K : Kernel I Z M m} (h : Bound q d η θ h₀ B K) (hd : ∀ i, 0 < d i)

def channel (hn : h₀ ≤ n) (hk : k < n) (i : ℕ) :
    Channel W W (n * Start.factor B (θ.val-η.val)^(i+1)) where
  run x := debit q d h.room n x • K (Start.width h.room n (k+1)) i x
  test f := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    exact (measurable_debit q d h.room n).mul (h.test _ _ _)
  nonneg := by
    have := factor_one h.one (sub_pos.mpr h.room)
    positivity
  cost x := by
    have hp : 0 ≤ debit q d h.room n x := (Real.exp_pos _).le
    rw [norm_smul_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left (h.cost _ (width_lower ..) (width_upper ..) i x) hp).trans
      (debit_bound q d hd h.one h.room (Nat.zero_lt_of_lt hk) hn x i)

def operation (n : ℕ) : Operation (N W) where
  relax _ := pass q d hd h.room (max n h₀)
  insert k i := if hk : k < max n h₀ then
    (h.channel hd (le_max_right n h₀) hk i).push else 0

theorem expense (hn : h₀ ≤ n) :
    (h.operation hd n).Expense n (Start.factor B (θ.val-η.val)) where
  one := factor_one h.one (sub_pos.mpr h.room)
  relax := fun _ _ => pass_bound q d hd h.room _
  insert := by
    intro k hk i
    have hl : k < max n h₀ := hk.trans_le (le_max_left _ _)
    simp only [operation,dite_eq_left hl]
    exact (h.channel hd (le_max_right _ _) hl i).bound.trans_eq
      (congrArg (fun t : ℕ => t * Start.factor B (θ.val-η.val)^(i+1)) (max_eq_left hn))

end Bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Background
end
