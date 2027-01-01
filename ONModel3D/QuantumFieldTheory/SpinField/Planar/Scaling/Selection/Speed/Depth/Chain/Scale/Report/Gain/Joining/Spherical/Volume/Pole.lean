module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Chord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume.Diameter

/-! If the chosen pole avoids each protected outer ball, the smallest physical unit controls the entire chart diameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

namespace Gap

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p : ι → Space} {a : ι → ℝ}
  {q : ι' → Space} {c : ι' → ℝ} {D : ℝ}


open Network.Volume (center dist_center balls unitVolume unitVolume_pos)
variable {x : ι → Point 2} {t : ι → ℝ} {y : Point 2} {R : ℝ}

theorem pole_sq (hz : ‖z‖ = 1) (y : Point 2) :
    dist (chart z y) (-z)^2 = 4 * unit y := by
  have ht := parallelogram_law_with_norm ℝ (chart z y) z
  rw [chart_norm,hz,← dist_eq_norm] at ht
  rw [dist_eq_norm,sub_neg_eq_add]
  linarith only [ht,chart_distance hz y,unit_eq y]

theorem radius_pole (hz : ‖z‖ = 1) (y : Point 2) :
    radius y * dist (chart z y) (-z) ≤ 4 := by
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [mul_pow,pole_sq hz]
  linarith only [unit_eq y,unit_pos y]

omit [Fintype ι] in
theorem diameter_bound (hz : ‖z‖ = 1) (hs : 0 < s)
    (ha : ∀ i, s ≤ unit (x i) * t i)
    (ht : ∀ i, unit (x i) * t i ≤ dist (chart z (x i)) (-z)) :
    Network.Volume.diameter x t ≤ 8/s := by
  have hc (i) : radius (x i) ≤ 4/s :=
    (le_div_iff₀ hs).mpr ((mul_le_mul_of_nonneg_left ((ha i).trans (ht i))
      (show 0 ≤ radius (x i) from Real.sqrt_nonneg _)).trans (radius_pole hz _))
  refine Network.Volume.diameter_le x t (by positivity) (fun i => ?_) (fun i j => ?_)
  · have hu := unit_pos (x i)
    have he := pow_le_pow_left₀ (hs.trans_le (ha i)).le (ht i) 2
    rw [pole_sq hz] at he
    apply (le_div_iff₀ hs).mpr
    apply le_of_mul_le_mul_left _ hu
    have hi : 0 ≤ t i := (pos_of_mul_pos_right (hs.trans_le (ha i)) hu.le).le
    linarith only [he,hu,mul_le_mul_of_nonneg_left (ha i) (mul_nonneg hu.le hi)]
  · have he := dist_triangle (center (x i)) (center 0) (center (x j))
    rw [dist_comm (center 0) (center (x j)),dist_center,dist_center,dist_center,sub_zero,sub_zero] at he
    exact he.trans ((add_le_add (hc i) (hc j)).trans_eq (by ring))

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
