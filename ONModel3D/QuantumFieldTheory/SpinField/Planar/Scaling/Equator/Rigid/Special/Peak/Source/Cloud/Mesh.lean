module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Cell
import Mathlib.Tactic.FieldSimp

/-! The reference quotient and the integrated magnetic words
both use the integer mesh of the analytic table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter Real Critical NonGaussian
open QFTInfra.Foundation (Point)
open scoped Topology
open Peak.Wall (terminal tendsto_terminal)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Equator.Quiet.Profile.Insertion (Frame)

variable {m : ℕ} {F : ℕ → Frame} {u : Ultrafilter ℕ}

def time (F : ℕ → Frame) (i : ℕ) := (F i).t

def centers (F : ℕ → Frame) (z : ℕ → Fin m → Site) (i : ℕ) :=
  (F i).position ∘ z i

theorem to_integer (ht : Tendsto (time F) u atTop) {w : ℕ → Site} {p : Point 2}
    (hw : Tendsto (fun i => (F i).position (w i)) u (𝓝 p)) :
    Tendsto (fun i => Stress.position (mesh (terminal (time F i))) (w i)) u (𝓝 p) := by
  have hr := tendsto_nat_floor_div_atTop.comp (tendsto_exp_atTop.comp ht)
  have hh := (hr.inv₀ one_ne_zero).smul hw
  rw [inv_one, one_smul] at hh
  refine hh.congr' ?_
  filter_upwards [(tendsto_terminal.comp ht).eventually_gt_atTop 0] with i hi
  change 0 < terminal (time F i) at hi
  have hp : 0 < (terminal (time F i) : ℝ) := Nat.cast_pos.mpr hi
  funext j
  change ((terminal (time F i) : ℝ) / exp (time F i))⁻¹ *
    ((w i j : ℝ) / exp (time F i)) = (mesh (terminal (time F i))).val * (w i j : ℝ)
  rw [mesh_val hi]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
