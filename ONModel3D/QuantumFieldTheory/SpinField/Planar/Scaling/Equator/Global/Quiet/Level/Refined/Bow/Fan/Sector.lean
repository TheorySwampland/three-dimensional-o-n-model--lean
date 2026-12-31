module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Polar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Each diameter endpoint is on a disk whose centre is within
the angular tilt of the pole. This gives a sharp bound for the
radius after stereographic projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Real Set Metric
open Corner.Shape (angle)

variable {θ d r : ℝ}

theorem height_boundary (hr : Data θ d r) (u v : ℝ) :
    Latitude.height d u (Level.orbit (θ,r) • point θ d u v r) = cos r := by
  have ht : point θ d u v r ∈ frontier (cap (θ,r) d u) := by
    rw [hr.disk,frontier_ball _ (show size θ d r ≠ 0 by linarith only [hr.range.1])]
    exact mem_sphere.mpr (hr.ray u v)
  have ho : IsOpen (cap (θ,r) d u) := by rw [hr.disk]; exact isOpen_ball
  have hc : Continuous (fun z : ℂ => Latitude.height d u (Level.orbit (θ,r) • z)) := by
    unfold Latitude.height
    exact Continuous.div (by fun_prop) (by fun_prop) fun _ => by positivity
  refine le_antisymm (le_of_not_gt fun h => ht.2 (by rw [ho.interior_eq]; exact h)) ?_
  exact closure_minimal (fun x (hx : x ∈ cap (θ,r) d u) =>
    le_of_lt (show cos r < Latitude.height d u (Level.orbit (θ,r) • x) from hx))
    (isClosed_le continuous_const hc) ht.1

theorem turn_bounds (hr : Data θ d r) (u v : ℝ) :
    |2*turn θ (exit θ d u v) r - r| ≤ d := by
  let y := Level.orbit (θ,r) • point θ d u v r
  have hh : Latitude.height d u y = cos r := height_boundary hr u v
  have ho := orbit_pos (z := (θ,r)) ⟨hr.base,hr.radius⟩
  have ha : angle y = 2*turn θ (exit θ d u v) r := by
    rw [angle,show y = Level.orbit (θ,r) • point θ d u v r from rfl,norm_smul,Real.norm_of_nonneg ho.le,hr.point_norm]
    rfl
  rw [← ha]

  have hi := Latitude.angle_range y
  have hs := mul_nonneg
    (sin_nonneg_of_nonneg_of_le_pi hi.1 hi.2.le)
    (sin_nonneg_of_nonneg_of_le_pi hr.turn.1.le (by linarith only [hr.turn.2,pi_gt_three]))
  rw [Bow.direction] at hh
  have hu : cos r ≤ cos (angle y-d) := by
    rw [cos_sub]
    linarith only [hh,mul_le_of_le_one_right hs (cos_le_one (u-y.arg))]
  have hl : cos (angle y+d) ≤ cos r := by
    rw [cos_add]
    linarith only [hh,mul_le_mul_of_nonneg_left (neg_one_le_cos (u-y.arg)) hs]
  rw [abs_le]
  constructor
  · by_contra! hx
    have he : angle y+d < r := by linarith only [hx]
    exact (cos_lt_cos_of_nonneg_of_le_pi (add_nonneg hi.1 hr.turn.1.le)
      (by linarith only [hr.radius.2,pi_gt_three]) he).not_ge hl
  by_contra! hx
  have he : r < angle y-d := by linarith only [hx]
  exact (cos_lt_cos_of_nonneg_of_le_pi (Latitude.widths_pos hr.radius).le
    (by linarith only [hi.2,hr.turn.1]) he).not_ge hu

theorem sector (hr : Data θ d r) (b u v : ℝ) :
    |radialSize θ (line b (exit θ d u b) (exit θ d v (b+π))) r-r| ≤ 1/1000 := by
  rw [line_size,abs_le]
  have hh := abs_le.mp (turn_bounds hr u b)
  have hi := abs_le.mp (turn_bounds hr v (b+π))
  constructor <;> linarith only [hh,hi,hr.turn.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
