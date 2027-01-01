module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The local spatial envelope is comparable across a sensor and its unit neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile (gain gain_pos codim)
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_smooth cut_compact PositiveSource)
open Source.Lattice (Window)
open Source.Insertion (drive driveTest)
open QFTInfra.Foundation (Point)

namespace Chart

variable {F : Frame} {w : Window} {B C K L ρ m u r : ℝ}
    {g ω : Point 2 → ℝ} {c x y z : Point 2}

theorem depth_transfer (hd : dist y z ≤ 2) (c : Point 2) :
    depth (y-c) ≤ 3*depth (z-c) := by
  have hh := dist_triangle y z c
  rw [dist_eq_norm y c,dist_eq_norm z c] at hh
  unfold depth
  linarith only [hh,hd,norm_nonneg (z-c)]

theorem decay_transfer (hd : dist y z ≤ 2) (c : Point 2) :
    decay (z-c) ≤ 243 * decay (y-c) := by
  have hx := depth_pos (y-c)
  have hz := depth_pos (z-c)
  have h := rpow_le_rpow hx.le (depth_transfer hd c) (by norm_num : (0:ℝ) ≤ 17/4)
  have hp : (3:ℝ)^(17/4:ℝ) ≤ 243 :=
    (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
      (by norm_num : (17/4:ℝ) ≤ 5)).trans_eq (by norm_cast)
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 3) hz.le] at h
  unfold decay
  rw [rpow_neg hz.le,rpow_neg hx.le,← div_eq_mul_inv,inv_le_iff_one_le_mul₀ (by positivity),
    div_mul_eq_mul_div,one_le_div (by positivity)]
  exact h.trans (mul_le_mul_of_nonneg_right hp (by positivity))

theorem tail_transfer (hd : dist y z ≤ 2) (L : ℝ) (c : Point 2) :
    tail L c z ≤ 243 * tail L c y := by
  unfold tail
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 243)]
  exact le_min ((min_le_left ..).trans (by norm_num)) ((min_le_right ..).trans
    ((mul_le_mul_of_nonneg_left (decay_transfer hd c)
      (by positivity : 0 ≤ (8*L^2)^3)).trans_eq (by ring)))

theorem near_support (hg : Test 1 x g) (hy : g y ≠ 0) : dist x y ≤ 1 := by
  have hh := hg.localized hy
  rwa [one_smul,Metric.mem_closedBall,dist_comm] at hh

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
