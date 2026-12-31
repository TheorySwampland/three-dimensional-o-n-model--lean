module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Use the same stereographic chart along a facet at every
resolution. The normalized change in cell centers is then a
translation in local coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Atlas
open QFTInfra.Foundation (Point)

namespace Band

variable {n b m : ℕ} {μ c : ℝ}

def coordinate (u : Cell n) := coord u.face.normal u.center

def shift (μ : ℝ) (u : Cell n) (v : Cell m) : Point 2 :=
  ((n:ℝ)/μ) • (coordinate v - coordinate u)

theorem shift_norm (hμ : 0 < μ) (u : Cell n) (v : Cell m) (h : v.face = u.face) :
    ‖shift μ u v‖ ≤ ((n:ℝ)/μ) * (2 * dist v.center u.center) := by
  rw [shift,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)/μ)]
  refine mul_le_mul_of_nonneg_left ((Current.Multiple.norm_le_radius _).trans ?_) (by positivity)
  unfold coordinate
  simpa only [h] using v.lipschitz u h

theorem close (hμ : 24 ≤ μ) (u : Cell n) (i : Cell.Digit b) (hc : 0 ≤ c)
    (hh : dist (u.child i).center u.center ≤ c/n) :
    ‖shift μ u (u.child i)‖ ≤ c/12 := by
  have hn : 0 < n := by have := (u.2.2 0).isLt; omega
  have hp : 0 < μ := by linarith
  refine (shift_norm hp u (u.child i) rfl).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh two_pos.le)
    (by positivity : 0 ≤ (n:ℝ)/μ)) ?_
  field_simp
  nlinarith

theorem shift_le (hμ : 24 ≤ μ) (u : Cell n) (i : Cell.Digit b) :
    ‖shift μ u (u.child i)‖ ≤ 1/6 := by
  have he := Cell.child_dist u i (by norm_num : (0:ℝ) ≤ 1/2) fun j => offset_bound _
  exact (close hμ u i (by norm_num) he).trans (by norm_num)

theorem shift_mirror (μ : ℝ) (u : Cell n) (v : Cell m) :
    shift μ u.mirror v.mirror = reflect (shift μ u v) := by
  unfold shift coordinate
  rw [u.coord_mirror,v.coord_mirror]
  funext i
  simp only [reflect,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  split <;> ring

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
