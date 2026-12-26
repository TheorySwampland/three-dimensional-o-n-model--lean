module

public import ONModel3D.StatisticalMechanics.Susceptibility.Moment.Steps
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar.Result

/-! The zero-field box sum at the free XY susceptibility threshold has
bounded doubling and a strictly subquadratic upper power. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Power

open PhaseDiagram QuantumFieldTheory.SpinField
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi betaChi_pos)
open Critical (slidingConstant)
open Moment (X planar mass)

theorem X_pos (r : ℕ) : 0 < X r := NonGaussian.Threshold.boxSum_pos free_at_chi _

theorem X_double {r : ℕ} (hr : 1 ≤ r) : X (2*r) ≤ 4 * slidingConstant * X r := by
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hl : X (2*r) / ((2*r : ℕ) : ℝ)^2 ≤ slidingConstant * (X r / (r : ℝ)^2) :=
    NonGaussian.Threshold.boxSum_scale free_at_chi hr (by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity)] at hl
  refine hl.trans_eq ?_
  field_simp
  ring

theorem upper :
    ∃ B K : ℝ, 3/2 < B ∧ B < 2 ∧ 0 < K ∧ ∀ r : ℕ, 1 ≤ r → X r ≤ K * (r : ℝ) ^ B := by
  obtain ⟨ε,hε,K,hK,_,hk⟩ := Decay.Planar.boundary_power free_at_chi
  let B := max (7/4 : ℝ) (2-ε)
  have hb : 3/2 < B := lt_max_of_lt_left (by norm_num)
  have hb' : B < 2 := max_lt (by norm_num) (sub_lt_self _ hε)
  refine ⟨B, K, hb, hb', hK, fun r hr => ?_⟩
  exact (hk r hr).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hr) (le_max_right _ _)) hK.le)

theorem planar_nonneg {h : ℝ} (hh : 0 < h) : 0 ≤ planar betaChi h :=
  mul_nonneg (sq_nonneg h) (Moment.radial_nonneg (N := 2) le_rfl (by decide) betaChi_pos hh)

theorem mass_nonneg {h : ℝ} (hh : 0 < h) : 0 ≤ mass h :=
  tsum_nonneg fun _ => Kernel.nonneg (N := 2) le_rfl (by decide) betaChi_pos hh _

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Power
