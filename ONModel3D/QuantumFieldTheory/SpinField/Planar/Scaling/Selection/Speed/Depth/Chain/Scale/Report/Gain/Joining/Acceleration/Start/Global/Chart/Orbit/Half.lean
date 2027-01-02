module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit.Arrow
import Mathlib.Tactic.Ring

/-! Taking the midpoint preserves the local insertion identities and their original uniform bound at every width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit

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

open Pressure.Convolution (inventory lift)
open Pressure.Grid.Reading (step_pos)
open Mark (negative)
open Mark.Orbit (polarity)
open Polarity (neg)
open Reflected (reflect)

open Pressure.Grid.Symmetry (polarity_eq polarity_join polarity_square)
open Pressure.Convolution (reversal reversal_project reversal_lift)
open Pressure.Grid.Orbit (mirror mirror_twice mirror_card)
variable {r A : ℝ} {hA : 0 ≤ A} {hn : 0 < n} {hθ : M.loss ≤ θ.val}
    {R S : Rows M n} {T : ℕ → Table.Map (Surface.Chart M n)}

theorem down_halfway (a θ : Wide) (R S : Rows M n) (p : Y) (i : ℕ) (x : V) :
    ‖down a θ (halfway R S p i x)‖ ≤
      (2:ℝ)⁻¹ * (‖down a θ (R p i x)‖ + ‖down a θ (S p i x)‖) := by
  rw [halfway,map_smul,map_add,norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  exact mul_le_mul_of_nonneg_left (norm_add_le ..) (by norm_num)

theorem entry_halfway (T : ℕ → Table.Map V) (R S : Rows M n) (p : Y) (j : ℕ) (x : V) :
    entry (halfway R S) T j x p =
      (2:ℝ)⁻¹ * (entry R T j x p + entry S T j x p) := by
  simp only [entry,halfway,map_smul,map_add,_root_.smul_apply,_root_.add_apply,
    smul_eq_mul,← mul_sum,sum_add_distrib]

variable (u : Arrow η B hθ hn r A hA T R) (v : Arrow η B hθ hn r A hA T S)
include u v

theorem Arrow.midpoint : Arrow η B hθ hn r A hA T (halfway R S) where
  tested := by
    intro p i f
    simp only [halfway,map_smul,map_add,_root_.smul_apply,_root_.add_apply,smul_eq_mul]
    exact ((u.tested p i f).add (v.tested p i f)).const_mul _
  support := by
    intro p i x A hx f hf
    rw [halfway,map_smul,map_add,_root_.smul_apply,_root_.add_apply,
      u.support p i x A hx f hf,v.support p i x A hx f hf,add_zero,smul_zero]
  bound := by
    intro a hl hu i x A
    refine (sum_le_sum (s := A) fun p _ => down_halfway a θ R S p i x).trans ?_
    rw [← mul_sum,sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left
      (add_le_add (u.bound a hl hu i x A) (v.bound a hl hu i x A)) (by norm_num :
        (0:ℝ) ≤ 2⁻¹)).trans_eq ?_
    ring
  localize := by
    constructor
    · intro p i x y he
      rw [output_halfway,output_halfway,map_smul,map_smul,map_add,map_add,
        u.localize.permute p i x y he,v.localize.permute p i x y he]
    intro p i x y z S₀ T₀ hx hy ha he
    rw [output_halfway,output_halfway,map_smul,map_smul,map_add,map_add,
      u.localize.separate p i x y z S₀ T₀ hx hy ha he,
      v.localize.separate p i x y z S₀ T₀ hx hy ha he,smul_mul_assoc,add_mul]
  balance := by
    intro x j
    simp only [entry_halfway,← mul_sum,sum_add_distrib,u.balance x j,v.balance x j]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit
end
