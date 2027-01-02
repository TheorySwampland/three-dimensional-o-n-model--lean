module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Rebase.Layout
import Mathlib.Tactic.Ring

/-! Use a single working sphere chart for all rows. A stopped letter at row j has layout level j+1. Its marker retains one sixteenth of the native spacing throughout the continuation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch

open Finset
open Shield.Lattice (size size_pos size_later size_self axis axis_dist axis_mul point)
open Stress.Fixed.Construction.Mesh.Root.Block (width index center)
open Acceleration.Register (Geometry width_real)
open scoped Classical
set_option maxHeartbeats 900000

structure Window (m : ℕ) where
  pole : Space
  origin : Shield.Lattice.Space
  dilation : ℝ
  positive : 0 < dilation
  grid : ℕ
  last : ℕ

namespace Window

variable {m j : ℕ} {r H u δ d : ℝ} {L : Experiment.Layout m} {A : Finset L.Index}
    {X Y V : Finset Site} {x y : Site}
    (w : Window m)
local notation "W" => (width m:ℝ)

def pitch (j : ℕ) := w.dilation * size m w.grid (w.last+1) (j+1) / 16

def atCell (j : ℕ) (x : Site) :=
  placed w.pole w.origin w.dilation (Shield.Lattice.axis (size m w.grid (w.last+1) (j+1)) x)

theorem positive_pitch (j : ℕ) : 0 < w.pitch j :=
  div_pos (mul_pos w.positive (size_pos ..)) (by norm_num)

theorem pitch_succ (j : ℕ) : w.pitch (j+1) = w.pitch j * W := by
  rw [pitch,pitch,size_later m _ _ (j+1) 1,pow_one]
  ring

theorem norm_cell (j : ℕ) (x : Site) : ‖w.atCell j x‖ = 1 := chart_norm ..

theorem dist_cell (j : ℕ) (x y : Site) :
    dist (w.atCell j x) (w.atCell j y) ≤ 32 * w.pitch j * dist x y := by
  unfold atCell
  refine (placed_dist w.positive _ _).trans_eq ?_
  rw [axis_dist (size_pos ..),pitch]
  ring

theorem cell_center (j : ℕ) (y : Site) :
    w.atCell j (Stress.Fixed.Construction.Mesh.Root.Block.center 0 m y) = w.atCell (j+1) y := by
  rw [atCell,atCell,Stress.Fixed.Construction.Mesh.Root.Block.center,zero_add,axis_mul,size_later m _ _ (j+1) 1,pow_one]

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch
end
