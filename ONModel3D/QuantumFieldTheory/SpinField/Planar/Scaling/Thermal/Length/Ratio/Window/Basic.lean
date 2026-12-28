module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Control
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Interior

/-! Point and density bounds on a remote annulus, and the dyadic
envelope at the inner scale. These estimates hold even outside a
mass window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window

open MeasureTheory NonGaussian NonGaussian.NearLeg
open NonGaussian.Threshold (boxDensity)
open Critical (slidingConstant slidingConstant_pos pointDecayConstant pointDecayConstant_pos)
open Return (Active)
open Charge.Tail (radius)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ C : ℝ} {i j l D : ℕ}
    {b z : Site}

theorem width_pos (hν : Active ν) (ρ : ℝ) (i : ℕ) : 0 < width ν ρ i :=
  (hν.amplitude_pos _).trans_le (Long.Range.self_le_dyadicWeight ..)

theorem budget_pos (hν : Active ν) (ρ : ℝ) (i : ℕ) : 0 < budget ν ρ i :=
  mul_pos (by positivity) (width_pos hν ρ i)

theorem density_pos (hν : Active ν) (hD : 0 < D) : 0 < boxDensity ν D :=
  div_pos (Record.Axis.regular_positive hν.regular D) (by positivity)

theorem point_density (hν : Active ν) (hD : 0 < D) {M : ℕ} (hM : 0 < M)
    (hx : (D : ℝ) ≤ M * ‖z‖) :
    twoPoint ν z ≤ pointDecayConstant * (M : ℝ)^3 * boxDensity ν D := by
  let r := min D (radius z)
  rw [← cast_radius] at hx
  have hr : D ≤ M * r := by
    rcases le_total D (radius z) with h|h
    · rw [show r = D from min_eq_left h]
      exact Nat.le_mul_of_pos_left _ hM
    · rw [show r = radius z from min_eq_right h]
      exact_mod_cast hx
  have hp : 0 < r := Nat.pos_of_mul_pos_left (hD.trans_le hr)
  exact (hν.magnetic_order.le_axis (v := r) (x := z) (by
    rw [← cast_radius]; exact Nat.cast_le.mpr (min_le_right _ _))).trans
    (Record.Axis.inner_upper hν.regular hp (min_le_left _ _) hr)

theorem width_le (hν : Active ν) (hρ : 0 ≤ ρ) (hji : j ≤ i)
    (hl : 0 < l) (h : (l:ℝ) ≤ C * (2:ℝ)^j) :
    width ν ρ j ≤ C^ρ * budget ν ρ i * (l:ℝ)^(-ρ) := by
  have hc : 0 < C := pos_of_mul_pos_left
    ((Nat.cast_pos.mpr hl).trans_le h) (by positivity)
  rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have hw := width_pos hν ρ j
  calc
    _ ≤ width ν ρ j * (C * (2:ℝ)^j)^ρ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h hρ) hw.le
    _ = C^ρ * budget ν ρ j := by
      rw [budget,Real.mul_rpow hc.le (by positivity)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (budget_mono ν ρ hji) (by positivity)

theorem box_multiple (hν : Active ν) (hD : 0 < D) {c : ℕ} (hc : 0 < c) :
    boxSum ν (c*D) ≤ slidingConstant * c^2 * boxSum ν D := by
  have h := Critical.sliding_of_reflection hν.regular.reflection hν.regular.symmetric
    hν.regular.nonneg hD (Nat.le_mul_of_pos_left _ hc)
  change boxSum ν (c*D) / ((c*D:ℕ):ℝ)^2 ≤ slidingConstant * (boxSum ν D / (D:ℝ)^2) at h
  rw [div_le_iff₀ (by positivity),Nat.cast_mul] at h
  exact h.trans_eq (by field_simp)

theorem density_near (hν : Active ν) (hD : 0 < D)
    (hl : (D:ℝ) ≤ 8*‖b‖) (hu : ‖b‖ ≤ 3*D) :
    boxDensity ν (radius b) ≤ factor * boxDensity ν D := by
  rw [← cast_radius] at hl hu
  have hR : 0 < (radius b:ℝ) := by
    have : (0:ℝ) < D := by positivity
    linarith
  have hs : radius b ≤ 3*D := by exact_mod_cast hu
  have ht := (show boxSum ν (radius b) ≤ boxSum ν (3*D) from
    Critical.susceptibility_mono hν.regular.nonneg hs).trans (box_multiple hν hD (by decide : 0 < 3))
  rw [Nat.cast_ofNat] at ht
  have hx := Record.Axis.regular_positive hν.regular D
  have hp := pointDecayConstant_pos
  have hc := slidingConstant_pos
  rw [boxDensity,boxDensity,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (slidingConstant * 3^2 * boxSum ν D) * (8 * (radius b:ℝ))^3 := by gcongr
    _ ≤ _ := by
      unfold factor
      linarith only [mul_nonneg (mul_nonneg hp.le hx.le) (pow_nonneg hR.le 3)]

theorem point_near (hν : Active ν) (hD : 0 < D)
    (hl : (D:ℝ) ≤ 8*‖z‖) : twoPoint ν z ≤ factor * boxDensity ν D := by
  have h := point_density hν hD (by decide : 0 < 8) (z := z) (by simpa using hl)
  rw [Nat.cast_ofNat] at h
  have ht := slidingConstant_pos
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (density_pos hν hD).le)
  unfold factor
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window
