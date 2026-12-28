module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave.Density
import ONModel3D.StatisticalMechanics.Susceptibility.Shape.Convex
import Mathlib.Analysis.Convex.Continuous

/-! Screening bound for the infinite-volume chemical pressure.
First let the cube grow at fixed folding period. Then send the period
to infinity. Only the limiting kernel needs to be summable against
the target hyperbolic cosine. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist

open Filter StatisticalMechanics Susceptibility NonGaussian Threshold
open scoped Topology

namespace Wave

variable {μ h : ℝ}

theorem fixed_period (j : ℕ) (hh : 0 < h) (hs : Summable (timeCost h μ)) :
    pressure (speed (size j).val μ) ≤ 12 * betaChi / (size j).val +
      energy (size j).val h / 2 * ∑' x, timeCost h μ x := by
  let q := (size j).val
  have hβ := betaChi_pos
  have hn : 0 ≤ energy q h / 2 := by unfold energy; positivity
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (limit_le q hh hs) hn))
  have ht := (((row_limit q hh μ).2.comp size_tendsto).const_mul (energy q h / 2)).const_add
    (12 * betaChi / q)
  refine le_of_tendsto_of_tendsto (density_tendsto _) ht ?_
  filter_upwards [eventually_ge_atTop (j+1)] with k hk
  have hd : 2*q ∣ (size k).val := by
    change 2 * 2^(j+2) ∣ 2^(k+2)
    rw [← pow_succ']
    exact pow_dvd_pow _ (by omega)
  exact periodic_bound hd hh μ

theorem tendsto_cost (C : ℝ) :
    Tendsto (fun j => C / (size j).val) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.comp (Kernel.tendsto_side.comp size_tendsto))

theorem tendsto_speed (μ : ℝ) :
    Tendsto (fun j => speed (size j).val μ) atTop (𝓝 μ) := by
  have h := (tendsto_cost (2*μ)).const_sub μ
  rw [sub_zero] at h
  refine h.congr fun j => ?_
  have hj : 2 ≤ (size j).val := (show 2 ≤ 4 by decide).trans (size j).property.2
  have hp : ((size j).val:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [speed,Nat.cast_sub hj,Nat.cast_ofNat]
  field_simp

theorem tendsto_energy (h : ℝ) :
    Tendsto (fun j => energy (size j).val h) atTop (𝓝 (h ^ 2)) := by
  have ht := (tendsto_cost ((2*h + 6*betaChi) * (6*betaChi))).const_add (h ^ 2)
  rwa [add_zero] at ht

theorem pressure_continuous : Continuous pressure := by
  have hc := (Shape.gain_shape betaChi_pos.le le_rfl Ray.axes 0).convex
  exact continuousOn_univ.mp (hc.continuousOn isOpen_univ)

end Wave

/-- For a positive homogeneous field, only the actual infinite-volume
transverse pair is charged. There is no residual boundary correction. -/
theorem pressure_le_timeCost {h μ : ℝ} (hh : 0 < h) (hs : Summable (timeCost h μ)) :
    pressure μ ≤ h ^ 2 / 2 * ∑' x, timeCost h μ x := by
  have hl := (Wave.pressure_continuous.tendsto μ).comp (Wave.tendsto_speed μ)
  have hr := (Wave.tendsto_cost (12 * betaChi)).add
    (((Wave.tendsto_energy h).div_const 2).mul_const (∑' x, timeCost h μ x))
  rw [zero_add] at hr
  exact le_of_tendsto_of_tendsto' hl hr fun j => Wave.fixed_period j hh hs

theorem pressure_comparison : PressureComparison :=
  fun _ _ hh _ hs => pressure_le_timeCost hh hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist
