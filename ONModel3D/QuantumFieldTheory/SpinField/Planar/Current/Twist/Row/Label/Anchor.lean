module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Tile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Patch

/-! The retained remote price at radius D/16 covers an anchor
anywhere in the inner tile. There is no growth hypothesis at
distance D. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Axis

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.NearLeg Bridge Bridge.Arm
open NonGaussian.Threshold (axial)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)
open Scaling.Thermal.Length.Ratio.Window (width_pos local_estimate)
open Decay.Radial (rad rad_add_le exists_rad mem_box_iff)
open Jump (guide tile mem_tile)
open NonGaussian.Qualification (amplitude)

variable {i : ℕ} {z x v w : Site} {ρ C : ℝ}

theorem radius (x : Site) : (rad x:ℝ) ≤ ‖x‖ := by
  obtain ⟨k,hk⟩ := exists_rad x
  rw [← hk]
  have h := abs_coord x k
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at h
  exact h

theorem distance (hx : x ∈ tile (2^(i+1)) z)
    (hv : 128*2^(i+1) ≤ rad (v-z)) :
    8*((rad (v-z)/16:ℕ):ℝ) + 64*(2:ℝ)^i ≤ ‖v-x‖ := by
  have hu := mem_box_iff.mp (mem_tile.mp hx)
  have h := rad_add_le (v-x) (x-z)
  rw [sub_add_sub_cancel] at h
  rw [pow_succ] at hu hv
  refine le_trans ?_ (radius (v-x))
  exact_mod_cast (show 8*(rad (v-z)/16) + 64*2^i ≤ rad (v-x) by omega)

theorem gap (hw : w-x ∉ box (2^(i+1)/2)) :
    (2:ℝ)^i ≤ ‖w-x‖ := by
  rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2),mem_box_iff] at hw
  exact le_trans (by exact_mod_cast (lt_of_not_ge hw).le) (radius (w-x))

theorem anchor (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (β : Band) (i : ℕ),
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) C (2^(i+1)) →
      ∀ z x w v : Site, x ∈ tile (2^(i+1)) z → w-x ∉ box (2^(i+1)/2) →
      128*2^(i+1) ≤ rad (v-z) →
      fourPoint (XY.freeState β) x x w v ≤
        A * amplitude (XY.freeState β) (2^(i+1)) * guide β z v := by

  obtain ⟨Z,hZ,hs⟩ := uniform hρ hρ'
  have hz := zero_lt_one.trans_le hZ
  refine ⟨Z * (2:ℝ)^ρ * C,by positivity,?_⟩
  intro β i hr z x w v hx hw hv
  have hν := Active.band β
  have hp := hν.axial_nonneg (rad (v-z)/16)
  have ht : width (XY.freeState β) ρ i ≤ (2:ℝ)^ρ * (C * amplitude (XY.freeState β) (2^(i+1))) := by
    have h := Long.Range.dyadicWeight_scale (amplitude (XY.freeState β)) ρ (Nat.le_succ i)
    rw [pow_succ, mul_div_cancel_left₀ _ (by positivity)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Ratio.Mark.width_same hr) (by positivity))
  rw [Return.Label.center hν]
  refine (hs β (rad (v-z)/16) i _ _ (gap hw) (distance hx hv)).trans ?_
  have he : axial (XY.freeState β) (rad (v-z)/16) = guide β z v := rfl
  refine (mul_le_mul_of_nonneg_left ht (mul_nonneg hz.le hp)).trans_eq ?_
  rw [he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Axis
