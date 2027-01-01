module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Side
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The oriented shift has the same size bound in both hemispheres
and is unchanged by reflecting the parent and child together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Atlas
open QFTInfra.Foundation (Point)

namespace Orientation

variable {n b m : ℕ} {μ c : ℝ}


def offset (μ : ℝ) (y : Cell n) (x : Cell m) :=
  Band.shift μ (choose y) (choose x)

theorem offset_mirror (μ : ℝ) (y : Cell n) (x : Cell m) :
    offset μ y.mirror x.mirror = offset μ y x := by
  rw [offset,choose_mirror,choose_mirror,offset]

theorem offset_at (μ : ℝ) (y : Cell n) (i : Cell.Digit b) :
    offset μ y (y.child i) = if y.center ∈ half then Band.shift μ y (y.child i)
      else reflect (Band.shift μ y (y.child i)) := by
  rw [offset,choose,choose,same]
  split
  · rfl
  exact Band.shift_mirror _ _ _

theorem near (hμ : 24 ≤ μ) (y : Cell n) (i : Cell.Digit b) (hc : 0 ≤ c)
    (hi : dist (y.child i).center y.center ≤ c/n) :
    ‖offset μ y (y.child i)‖ ≤ c/12 := by
  have hn : 0 < n := by have := (y.2.2 0).isLt; omega
  have ha : (choose (y.child i)).face = (choose y).face := by
    rw [choose,choose,same]
    split <;> rfl
  have hd : dist (choose (y.child i)).center (choose y).center ≤ c/n := by
    rw [choose,choose,same]
    split
    · exact hi
    rwa [Cell.center_mirror,Cell.center_mirror,flip_dist]
  have hp : 0 < μ := by linarith
  refine (Band.shift_norm hp _ _ ha).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd two_pos.le)
    (by positivity : 0 ≤ (n:ℝ)/μ)) ?_
  field_simp
  nlinarith

theorem small (hμ : 24 ≤ μ) (y : Cell n) (i : Cell.Digit b) :
    ‖offset μ y (y.child i)‖ ≤ 1/6 := by
  have he := Cell.child_dist y i (by norm_num : (0:ℝ) ≤ 1/2) fun _ => offset_bound _
  exact (near hμ y i (by norm_num) he).trans (by norm_num)

end Orientation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
