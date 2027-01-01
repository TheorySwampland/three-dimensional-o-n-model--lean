module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Skew
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Direction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common compact kernel in centered coordinates, with the value
at a missing pole supplied by the outer cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

variable {t s u : ℝ} {x y q z : Point 2}

open Equator.Quiet.Profile.Insertion (kernel cut kernel_zero cut_one cut_zero)

def localKernel (q z : Point 2) := cut 3 z * kernel 1 (path q z 1)

theorem localKernel_large (q : Point 2) (h : 12 ≤ ‖z‖) :
    localKernel q z = 0 := by
  rw [localKernel,cut_zero (by norm_num : (0:ℝ) < 3) (by linarith only [h]),zero_mul]

theorem localKernel_eq (hq : ‖q‖ ≤ 1/100) (hd : 0 < denominator q z 1) :
    localKernel q z = kernel 1 (path q z 1) := by
  by_cases h : ‖path q z 1‖ ≤ 1
  · rw [localKernel,cut_one (by norm_num : (0:ℝ) < 3) (local_radius hq hd h),one_mul]
  rw [localKernel,kernel_zero one_pos (le_of_not_ge h),mul_zero]

theorem kernel_scale {h : ℝ} (hh : 0 < h) (x : Point 2) :
    kernel h (h • x) = h⁻¹^3 * kernel 1 x := by
  simp only [kernel,one_pow,one_mul,inv_one,one_smul,inv_smul_smul₀ hh.ne',
    mul_inv,inv_pow]
  ring

theorem shifted_kernel (q : Point 2) (hu : u ∈ Icc (0:ℝ) 1)
    {h : ℝ} (hh : h ∈ Ioc (0:ℝ) (1/100)) (hq : h ≤ ‖q‖) (z : Point 2) :
    kernel h (path q (localPoint q u h z) (-u)-q) =
      h⁻¹^3 * localKernel (skew q u h) z := by
  have hp := (skew_bound q hu hh.1.le).trans hh.2
  rcases (denominator_nonneg (skew q u h) z 1).eq_or_lt with hd|hd
  · have hz : 12 ≤ ‖z‖ := by
      by_contra! ho
      have he := denominator_small hp (by linarith only [ho] : ‖z‖ ≤ 16)
        (show |(1:ℝ)| ≤ 1 by norm_num)
      linarith only [he,hd]
    rw [path,denominator_slot q hu.1,← hd,zero_div,inv_zero,zero_smul,zero_sub,
      kernel_zero hh.1 (by rwa [norm_neg]),localKernel_large _ hz,mul_zero]
  rw [centered_path q hu.1 _ _ hd,kernel_scale hh.1,localKernel_eq hp hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
