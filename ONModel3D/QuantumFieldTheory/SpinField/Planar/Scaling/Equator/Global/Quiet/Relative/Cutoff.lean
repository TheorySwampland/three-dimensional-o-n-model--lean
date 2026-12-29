module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Test
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A signed bound on every time interval also controls the test
with the fixed smooth cutoff. Change the order of integration
over the time triangle to avoid differentiating the reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Relative

open Real Set MeasureTheory
open Potential (cutoff cutoff_smooth)

variable {T B : ℝ} {n : ℕ} {f : ℝ → ℝ}

def variation (T : ℝ) (n : ℕ) := ∫ s in (0:ℝ)..T, |deriv (cutoff T n) s|

theorem variation_nonneg (hT : 0 ≤ T) (n : ℕ) : 0 ≤ variation T n :=
  intervalIntegral.integral_nonneg hT (fun _ _ => abs_nonneg _)

private def triangle (T : ℝ) (n : ℕ) (f : ℝ → ℝ) (t u : ℝ) :=
  (Iic t).indicator (fun u => f t * deriv (cutoff T n) u) u

private theorem triangle_integrable (hf : IntervalIntegrable f volume 0 T) (n : ℕ) :
    Integrable (Function.uncurry (triangle T n f))
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) := by
  have hd : MeasurableSet {z : ℝ × ℝ | z.2 ≤ z.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hi := ((cutoff_smooth T n).continuous_deriv le_rfl).intervalIntegrable
    (μ := volume) 0 T
  exact (hf.1.mul_prod hi.1).indicator hd

private theorem row (n : ℕ) (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    (∫ u in Ioc (0:ℝ) T, triangle T n f t u) = cutoff T n t * f t := by
  have he : Ioc (0:ℝ) T ∩ Iic t = Ioc 0 t := by
    ext u
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans ht.2⟩,h.2⟩⟩
  have hz : cutoff T n 0 = 0 := by
    simp only [cutoff,mul_zero,Real.smoothTransition.zero_of_nonpos le_rfl,zero_mul]
  unfold triangle
  rw [setIntegral_indicator measurableSet_Iic,he,← intervalIntegral.integral_of_le ht.1.le,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_deriv_eq_sub
      (fun u _ => (cutoff_smooth T n).differentiable one_ne_zero u)
      (((cutoff_smooth T n).continuous_deriv le_rfl).intervalIntegrable _ _),hz,sub_zero,mul_comm]

private theorem column (n : ℕ) (f : ℝ → ℝ) {u : ℝ} (hu : u ∈ Ioc 0 T) :
    (∫ t in Ioc (0:ℝ) T, triangle T n f t u) =
      (∫ t in u..T, f t) * deriv (cutoff T n) u := by
  have he : Ioc (0:ℝ) T ∩ Ici u = Icc u T := by
    ext t
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hu.1.trans_le h.1,h.2⟩,h.1⟩⟩
  have hh (t : ℝ) : triangle T n f t u =
      (Ici u).indicator (fun t => f t * deriv (cutoff T n) u) t := by
    simp only [triangle,indicator,mem_Ici,mem_Iic]
  simp_rw [hh]
  rw [setIntegral_indicator measurableSet_Ici,he,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hu.2,intervalIntegral.integral_mul_const]

theorem cutoff_bound (hT : 0 ≤ T) (hf : IntervalIntegrable f volume 0 T)
    (hh : ∀ u ∈ Ioc 0 T, |∫ t in u..T, f t| ≤ B) (n : ℕ) :
    |∫ t in (0:ℝ)..T, cutoff T n t * f t| ≤ B * variation T n := by
  have he : (∫ t in Ioc (0:ℝ) T, cutoff T n t * f t) =
      ∫ u in Ioc (0:ℝ) T, (∫ t in u..T, f t)*deriv (cutoff T n) u := by
    refine (setIntegral_congr_fun measurableSet_Ioc (fun _ h => (row n f h).symm)).trans ?_
    rw [integral_integral_swap (triangle_integrable hf n)]
    exact setIntegral_congr_fun measurableSet_Ioc (fun _ h => column n f h)
  rw [intervalIntegral.integral_of_le hT,he,variation,intervalIntegral.integral_of_le hT,
    ← integral_const_mul,← Real.norm_eq_abs]
  have hi := ((cutoff_smooth T n).continuous_deriv le_rfl).abs.intervalIntegrable
    (μ := volume) 0 T
  refine norm_integral_le_of_norm_le (hi.1.const_mul B) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (hh u hu) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Relative
end
