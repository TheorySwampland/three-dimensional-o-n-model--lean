module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Notch
import Mathlib.Tactic.Linarith

/-! On a central circumference an angular wedge based at the
pole is exactly a circular segment. The comparison also works after
reversing the direction of the diameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Real Set

theorem wedge {l m k a t : ℝ} (ht : t ∈ Ioc 0 (π/2))
    (hk : 2*|a| < k) (he : l^2 + m^2 - k^2 = 2*a*(l-k*cos t)) :
    cos t*|m| < sin t*l ↔ k*cos t < l := by
  have hc := cos_nonneg_of_mem_Icc (show t ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith only [ht.1,pi_pos],ht.2⟩)
  have hs := sin_pos_of_pos_of_lt_pi ht.1 (by linarith only [ht.2,pi_pos])
  have hp : 0 < k := by linarith only [hk,abs_nonneg a]
  by_cases h : 0 < l
  · have hn : 0 < l+k*cos t-2*a*cos t^2 := by
      have hv := mul_le_mul_of_nonneg_right (le_abs_self a) (sq_nonneg (cos t))
      have hu := mul_le_mul_of_nonneg_left
        (show cos t ^ 2 ≤ cos t by simpa only [sq] using mul_le_of_le_one_left hc (cos_le_one t))
        (abs_nonneg a)
      linarith only [hv,hu,h,mul_le_mul_of_nonneg_right hk.le hc]
    rw [← sq_lt_sq₀ (mul_nonneg hc (abs_nonneg _)) (mul_pos hs h).le,
      ← sub_pos,show k*cos t < l ↔ 0 < (l-k*cos t)*(l+k*cos t-2*a*cos t^2) by
        rw [mul_pos_iff_of_pos_right hn,sub_pos]]
    rw [show (sin t*l)^2 - (cos t*|m|)^2 =
        (l-k*cos t)*(l+k*cos t-2*a*cos t^2) by
      rw [mul_pow (cos t),sq_abs]
      linarith only [congrArg (fun r => r*cos t^2) he,
        congrArg (fun r => r*l^2) (sin_sq_add_cos_sq t)]]
  exact iff_of_false (not_lt.mpr ((mul_nonpos_of_nonneg_of_nonpos hs.le (not_lt.mp h)).trans
    (mul_nonneg hc (abs_nonneg _)))) (not_lt.mpr ((not_lt.mp h).trans (mul_nonneg hp.le hc)))

theorem band_test {a l u : ℝ} (ha : 0 ≤ a) :
    a * |l| < u ↔ 0 < u-a*l ∧ 0 < u+a*l := by
  rw [← abs_of_nonneg ha,← abs_mul,abs_lt,abs_of_nonneg ha]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;>
    linarith only [h,k]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
