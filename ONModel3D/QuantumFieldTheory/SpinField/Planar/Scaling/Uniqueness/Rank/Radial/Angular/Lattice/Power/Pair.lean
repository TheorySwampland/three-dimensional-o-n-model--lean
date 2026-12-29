module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Power.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Grid
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The axial comparison is made no later than the calibration
radius. Its cost is uniformly bounded at large separations. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice


open Critical Filter Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Shear.Net.Quadrature (tile)
open NonGaussian (betaChi twoPoint)
variable {ν : Thermal.Bond.State}

open NonGaussian.Threshold (axial axial_antitone axial_nonneg)
namespace Power

private theorem ratio {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n) (hx : (n:ℝ) * r ≤ 8 * (k:ℝ)) :
    ((n:ℝ) / (min k n:ℕ)) ^ α ≤ (8:ℝ)^α * (1 + r^(-α)) := by
  rcases le_total k n with h|h
  · rw [min_eq_left h]
    have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ (n:ℝ)/k)
      ((div_le_div_iff₀ hk' hr).mpr hx) hα.le
    rw [Real.div_rpow (by norm_num) hr.le,div_eq_mul_inv ((8:ℝ)^α),← Real.rpow_neg hr.le] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
  rw [min_eq_right h,div_self (Nat.cast_pos.mpr hn).ne',Real.one_rpow]
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) hα.le)
    (le_add_of_nonneg_right (by positivity))

theorem uniform (hν : IsFreeBoundaryState betaChi ν) {η : ℝ} (hg : Equator.Rigid.Growth ν η) :
    ∃ A > (0:ℝ), ∀ (n : ℕ) (hn : 0 < n) (x y : Point 2), x ≠ y →
      let a := reciprocal n hn
      twoPoint ν (tile a x - tile a y) ≤ A * (1 + radius (x-y)^(-(3/2-η))) * axial ν n := by
  obtain ⟨_,D,_,hD,hb⟩ := hg.powers
  obtain ⟨A,hA,ha⟩ := Equator.Rigid.point hν
  have hα : 0 < 3/2-η := by linarith only [hg.small]
  refine ⟨A * D * (8:ℝ)^(3/2-η),by positivity,fun n hn x y hxy => ?_⟩
  intro a
  let z := tile a x - tile a y
  obtain ⟨k,hk,hk',hz⟩ := ha z
  have hl : (n:ℝ) * radius (x-y) ≤ 8 * (k:ℝ) := by
    have h₀ : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr hk
    have ht : (n:ℝ) * radius (x-y) ≤ 2 * (‖z‖+2) := separation hn x y
    linarith only [ht,h₀,hk']
  have hx := ratio hα (radius_pos (sub_ne_zero.mpr hxy)) hk hn hl
  have hm := (hb (min k n) n (le_min hk hn) (min_le_right ..)).2
  have hu := (axial_antitone hν (min_le_left k n)).trans hm
  exact (hz.trans (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx hD.le) (axial_nonneg hν _))) hA.le)).trans_eq (by ring)

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
