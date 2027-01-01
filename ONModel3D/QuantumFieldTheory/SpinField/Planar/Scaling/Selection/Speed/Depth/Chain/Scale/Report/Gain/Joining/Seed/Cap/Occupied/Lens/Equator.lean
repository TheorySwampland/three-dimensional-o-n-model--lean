module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Pole
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Antipodal charts give the two sides of the unit sphere.
The fourth coordinate separates the two interiors and supplies a
single common available pole on the equator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens

open Network Network.Flow Spherical
open QFTInfra.Foundation (Point)
open WithLp Matrix

local notation "length₀" => QFTInfra.Foundation.radius

def pole (b : Bool) : Atlas.Space := if b then Atlas.north else -Atlas.north

theorem pole_norm (b : Bool) : ‖pole b‖ = 1 := by
  cases b
  · exact (norm_neg _).trans Atlas.north_norm
  exact Atlas.north_norm

def equator : Atlas.Space := toLp 2 ![1,0,0,0]

theorem equator_norm : ‖equator‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four]
  norm_num [equator]

theorem height (b : Bool) (x : Point 2) :
    (if b then Atlas.chart (pole b) x 3 else -Atlas.chart (pole b) x 3) =
      2*Atlas.unit x-1 := by
  cases b
  · change -Atlas.chart (-Atlas.north) x 3 = _
    have he := Atlas.chart_distance (show ‖-Atlas.north‖ = 1 from pole_norm false) x
    rw [Atlas.last_identity (Atlas.chart_norm _ _)] at he
    linarith only [he,Atlas.unit_eq x]
  change Atlas.chart Atlas.north x 3 = _
  rw [Atlas.chart,Atlas.swing_self,Atlas.stereo_last]

variable {x y : Point 2} {d : ℝ}

theorem latitude (hd : 0 < d) (hx : length₀ x + 3*d ≤ 2) :
    d/2 ≤ 2*Atlas.unit x-1 := by
  have hp := Mobius.radius_nonneg x
  have hu := pow_le_pow_left₀ hp (by linarith only [hd,hx] : length₀ x ≤ 2) 2
  have ht := mul_nonneg hp (by linarith only [hd,hx] : 0 ≤ 2-length₀ x)
  rw [le_sub_iff_add_le,Atlas.unit,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [hd,hx,mul_le_mul_of_nonneg_left hu hd.le,ht]

theorem gap (b : Bool) (hd : 0 < d) (hx : length₀ x + 3*d ≤ 2) :
    d/2 ≤ dist (Atlas.chart (pole b) x) (-equator) := by
  have he := latitude hd hx
  rw [← height b] at he
  refine le_trans ?_ (Atlas.component_dist _ _ 3)
  rw [show (-equator) 3 = 0 by change -(0:ℝ) = 0; exact neg_zero,sub_zero]
  split at he
  · exact he.trans (le_abs_self _)
  exact he.trans (neg_le_abs _)

theorem across (hd : 0 < d) (hx : length₀ x + 3*d ≤ 2) (hy : length₀ y + 3*d ≤ 2) :
    d ≤ dist (Atlas.chart (pole true) x) (Atlas.chart (pole false) y) := by
  have h₁ := latitude hd hx
  have h₂ := latitude hd hy
  rw [← height true,ite_eq_left (by decide)] at h₁
  rw [← height false,ite_eq_right (by decide)] at h₂
  exact (show d ≤ Atlas.chart (pole true) x 3 - Atlas.chart (pole false) y 3
    by linarith only [h₁,h₂]).trans ((le_abs_self _).trans (Atlas.component_dist _ _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens
end
