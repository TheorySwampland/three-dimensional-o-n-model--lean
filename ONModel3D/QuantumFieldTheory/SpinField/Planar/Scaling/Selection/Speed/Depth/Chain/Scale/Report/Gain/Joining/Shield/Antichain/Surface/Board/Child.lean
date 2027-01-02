module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Board.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every inherited center remains close to its original marker. For an actual active child use precisely the enclosing parent guaranteed by the signed graph rebase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch

open Finset
open Shield.Lattice (size size_pos size_later size_self axis axis_dist axis_mul point)
open Stress.Fixed.Construction.Mesh.Root.Block (width index center)
open Acceleration.Register (Geometry width_real)
open scoped Classical
set_option maxHeartbeats 900000

namespace Window

variable {m j : ℕ} {r H u δ d : ℝ} {L : Experiment.Layout m} {A : Finset L.Index}
    {X Y V : Finset Site} {x y : Site}
    (w : Window m)
local notation "W" => (width m:ℝ)

open Stress.Fixed.Construction.Mesh.Root.Block (index_mem)
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Precision.Circuit.Rebase (Inside)

theorem child (j : ℕ) (x : Site) :
    dist (w.atCell (j+1) (index 0 m x)) (w.atCell j x) ≤ 16*w.pitch (j+1) := by
  rw [← w.cell_center j (index 0 m x),dist_comm]
  have h : dist x (Stress.Fixed.Construction.Mesh.Root.Block.center 0 m (index 0 m x)) ≤ (m:ℝ) := mem_move_box.mp (index_mem ..)
  refine (w.dist_cell ..).trans ((mul_le_mul_of_nonneg_left h
    (mul_nonneg (by norm_num) (w.positive_pitch j).le)).trans ?_)
  rw [pitch_succ,width]
  push_cast
  linarith only [w.positive_pitch j]

theorem registered (g : Geometry m H r u δ) (hs : Inside m r δ X Y)
    (hx : x ∈ X) (j : ℕ) :
    ∃ y ∈ Y, dist (w.atCell j x) (w.atCell (j+1) y) ≤ 32*w.pitch (j+1) := by
  obtain ⟨y,hy,he⟩ := hs x hx
  have hp := g.step
  have hv := g.slack
  have hw := width_real m
  have hq : dist x (Stress.Fixed.Construction.Mesh.Root.Block.center 0 m y) ≤ W := by
    rw [Acceleration.Register.fine_center hp] at he
    have hn : W⁻¹ * (r*dist x (Stress.Fixed.Construction.Mesh.Root.Block.center 0 m y)) ≤ r := by
      refine (le_add_of_nonneg_right
        (show 0 ≤ W⁻¹*(r*(1/2+δ)) by positivity)).trans (he.trans ?_)
      exact mul_le_of_le_one_right hp.le (by linarith only [g.thin])
    rw [inv_mul_le_iff₀ hw,mul_comm W] at hn
    exact le_of_mul_le_mul_left hn hp
  refine ⟨y,hy,?_⟩
  rw [← w.cell_center]
  refine (w.dist_cell ..).trans ((mul_le_mul_of_nonneg_left hq
    (mul_nonneg (by norm_num) (w.positive_pitch j).le)).trans_eq ?_)
  rw [pitch_succ,mul_assoc]

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch
end
