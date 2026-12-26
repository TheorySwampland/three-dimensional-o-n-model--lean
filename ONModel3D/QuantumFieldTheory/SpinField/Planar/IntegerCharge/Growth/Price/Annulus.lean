module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Volume
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Axis
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Shell

/-! The axial value at the inner radius bounds all contributions from
the surrounding annulus. The volume estimate uses the rounded outer
radius before passing to the chosen dyadic tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price

open Filter NonGaussian Scaling
open Harmonic.Spatial (unit unit_pos unit_zero)
open Scaling.Collision.Ring (reach spinUnit)
open Scaling.FirstZero.Return (Tail)
open Threshold (axial axial_nonneg boxSum_pos)
open scoped Topology

variable {ν : History.State} {r : ℝ}

private theorem shell_sum (hν : IsFreeBoundaryState betaChi ν) {m R : ℕ} (hR : 0 < R)
    (hm : m ≤ R) : boxSum ν R ≤ boxSum ν m + 27 * (R : ℝ)^3 * axial ν m := by
  have hp := (boxSum_pos hν R).ne'
  have ha := Threshold.axial_lower_of_shell hν hR hm
    (q := boxSum ν m / boxSum ν R) (div_mul_cancel₀ _ hp).ge
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), div_mul_eq_mul_div,
    sub_mul, one_mul, div_mul_cancel₀ _ hp, div_le_iff₀ (by norm_num)] at ha
  linarith only [ha]

private theorem volume_step (A : Sample.Family ν) (hr : 0 < r) :
    ∀ᶠ n in atTop, volume A r n ≤ volume A (r/2) n +
      27 * r^3 * (spinUnit A.z n ^ 2 * axial ν (reach n (r/2))) := by
  filter_upwards [(unit_zero tendsto_id).eventually_le_const hr] with n hn
  have hu := unit_pos n
  have hR : 0 < reach n r := Nat.floor_pos.mpr ((one_le_div hu).mpr hn)
  have hm : reach n (r/2) ≤ reach n r :=
    Nat.floor_mono (div_le_div_of_nonneg_right (half_le_self hr.le) hu.le)
  have hle : unit n * (reach n r : ℝ) ≤ r :=
    (le_div_iff₀' hu).mp (Nat.floor_le (div_nonneg hr.le hu.le))
  unfold volume
  refine (mul_le_mul_of_nonneg_left (shell_sum A.calibrate.free hR hm)
    (by positivity : 0 ≤ unit n ^ 3 * spinUnit A.z n ^ 2)).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  have ha := axial_nonneg A.calibrate.free (reach n (r/2))
  calc
    _ = 27 * (unit n * (reach n r : ℝ))^3 *
        (spinUnit A.z n ^ 2 * axial ν (reach n (r/2))) := by ring
    _ ≤ _ := by gcongr

theorem mass_step (A : Sample.Family ν) (U : Tail) (hr : 0 < r) :
    mass A U r ≤ mass A U (r/2) + 27 * r^3 * profile A U (r/2) :=
  le_of_tendsto_of_tendsto (volume_limit A U hr)
    ((volume_limit A U (half_pos hr)).add ((axial_limit A U (half_pos hr)).const_mul (27 * r^3)))
    ((volume_step A hr).filter_mono U.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price
