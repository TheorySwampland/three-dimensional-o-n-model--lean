module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Kernel
import Mathlib.Tactic.Ring

/-!
# A quadratic barrier on a half ball

On the flat face this polynomial is nonnegative. On the hemispherical
face it is at least one, and at every fixed point it tends to zero as
the radius tends to infinity. Its coordinate trace is strictly negative.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

variable {f g : Space → ℝ} {x y : Space} {a b : ℝ} {i : Fin 3}
variable {R : ℝ}

def cap (i : Fin 3) (y : Space) (R : ℝ) (x : Space) : ℝ :=
  R⁻¹^2 * dist x y ^ 2 + (4*R⁻¹) * (x i - y i) - (4*R⁻¹^2) * (x i - y i)^2

theorem cap_cont (i : Fin 3) (y : Space) (R : ℝ) : Continuous (cap i y R) := by
  unfold cap
  fun_prop

theorem cap_face (h : x i = y i) (R : ℝ) : 0 ≤ cap i y R x := by
  rw [cap,h,sub_self,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem cap_sphere (h : y i ≤ x i) (hd : dist x y = R) (hR : 0 < R) :
    1 ≤ cap i y R x := by
  have hc : x i - y i ≤ R := by
    rw [← hd,dist_eq_norm]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (x-y) i))
  have hu : 0 ≤ R⁻¹ * (x i-y i) := mul_nonneg (inv_nonneg.mpr hR.le) (sub_nonneg.mpr h)
  have hv : R⁻¹ * (x i-y i) ≤ 1 := by
    rw [inv_mul_le_iff₀ hR,mul_one]
    exact hc
  have he : R⁻¹^2 * dist x y ^ 2 = 1 := by rw [hd,← mul_pow,inv_mul_cancel₀ hR.ne',one_pow]
  rw [cap,he]
  linarith only [mul_nonneg hu (sub_nonneg.mpr hv)]

theorem cap_trace (i : Fin 3) (y : Space) (R : ℝ) (x : Space) :
    TraceAt (cap i y R) x (-2 * R⁻¹^2) := by
  have h := (((TraceAt.distance x y).scale (R⁻¹^2)).add
    ((TraceAt.coordinate x y i).scale (4*R⁻¹))).sub
      ((TraceAt.coordinate_sq x y i).scale (4*R⁻¹^2))
  convert h using 1
  · rfl
  ring

theorem cap_limit (i : Fin 3) (y x : Space) :
    Tendsto (fun R => cap i y R x) atTop (𝓝 0) := by
  have hi : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have ht := (((hi.pow 2).mul_const (dist x y ^ 2)).add
    ((hi.const_mul 4).mul_const (x i-y i))).sub
      (((hi.pow 2).const_mul 4).mul_const ((x i-y i)^2))
  simpa [cap] using ht


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
