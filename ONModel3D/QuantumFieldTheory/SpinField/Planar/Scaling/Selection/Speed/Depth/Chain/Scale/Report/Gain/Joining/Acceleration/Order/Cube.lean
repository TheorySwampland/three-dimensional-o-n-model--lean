module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Rooms
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A top cube of any finite radius contains the required interior after taking all children, including the case of one top cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order

open Finset Filter
open scoped Classical Topology
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Experiment (reach)
open Recovery.Layer.Band.Tree (width_combine)
variable {m N : ℕ} {H r u δ : ℝ}

theorem width_reach (m N k : ℕ) : width (Experiment.reach m N k) = width m ^ N * width k := by
  induction N with
  | zero => simp [Experiment.reach]
  | succ N ih =>
    rw [Experiment.Layout.reach_succ,width_combine,ih,pow_succ',mul_assoc]

theorem reach_inside (hm : 2 ≤ (width m:ℝ)) (hN : 1 ≤ N) (k : ℕ)
    (x : Site) (hx : ‖x‖ ≤ (width m:ℝ)^N/8) : x ∈ box (Experiment.reach m N k) := by
  have h : (width m:ℝ)^N ≤ (width (Experiment.reach m N k):ℝ) := by
    rw [width_reach,Nat.cast_mul,Nat.cast_pow]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast width_pos k)
  have hw : (width (Experiment.reach m N k):ℝ) = 2*Experiment.reach m N k + 1 := by simp [width]
  have hp := pow_le_pow_right₀ (one_le_two.trans hm) hN
  rw [pow_one] at hp
  exact Critical.mem_box_norm.mpr (by linarith only [hm,hx,h,hw,hp])

theorem reach_contains (g : Register.Geometry m H r u δ) :
    ∀ᶠ N : ℕ in atTop, ∀ k i, i ≤ 3*(N/4) → cone m N i 0 ⊆ ↑(box (Experiment.reach m N k)) := by
  filter_upwards [within g,eventually_ge_atTop 1] with N hw hn k i hi x hx
  exact reach_inside (by linarith only [g.broad]) hn k x (hw i hi x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order
end
