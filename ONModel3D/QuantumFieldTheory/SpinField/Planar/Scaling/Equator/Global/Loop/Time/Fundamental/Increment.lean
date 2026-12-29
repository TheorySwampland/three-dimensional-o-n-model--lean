module

public import UniqueCFT.Selection.Loop.Shift

/-! # Averaging preserves exact increments

Use the absolute value only to bound the joint integral. The
increment itself keeps the signed derivative throughout. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open UniqueCFT.Selection UniqueCFT.Selection.Loop Filter Set MeasureTheory
open scoped Topology

variable {α : ℝ} {F G : ℝ → ℝ}

private theorem joint (hα : 0 < α) (hg : Measurable G) (hv : Weighted α G 0) (a b : ℝ) :
    Integrable (fun z : ℝ × ℝ => timeKernel α z.1 * G (z.2 + z.1))
      (volume.prod (volume.restrict (Ioc a b))) := by
  have hh : Weighted α (fun v => |G v|) 0 := by
    simpa only [Weighted,abs_mul,abs_of_nonneg (timeKernel_nonneg hα _)] using
      (show Integrable (fun u => |timeKernel α u * G (0+u)|) from hv.abs)
  have hi := hh.local_joint hα (by simpa only [Real.norm_eq_abs] using hg.norm) (fun _ => abs_nonneg _)
    (A := max (-a) b) (neg_le.mp (le_max_left ..)) (le_max_right ..)
  refine hi.mono' (((measurable_kernel α).comp measurable_fst).mul
    (hg.comp (measurable_snd.add measurable_fst))).aestronglyMeasurable ?_
  filter_upwards with z
  simp only [zero_add,Real.norm_eq_abs,abs_mul,abs_of_nonneg (timeKernel_nonneg hα _),
    add_comm z.1 z.2,le_rfl]

theorem smooth_increment (hα : 0 < α) (hf : Measurable F) (hg : Measurable G)
    (hu : Weighted α F 0) (hv : Weighted α G 0)
    (h : ∀ a b, F b-F a = ∫ v in a..b, G v) (a b : ℝ) :
    smooth α F b - smooth α F a = ∫ v in a..b, smooth α G v := by
  suffices he : ∀ u v : ℝ, u ≤ v → smooth α F v - smooth α F u =
      ∫ s in u..v, smooth α G s by
    rcases le_total a b with hab|hba
    · exact he a b hab
    rw [← neg_sub,he b a hba,intervalIntegral.integral_symm b a]
  intro u v huv
  have he := integral_integral_swap (f := fun x y => timeKernel α x * G (y+x)) (joint hα hg hv u v)
  unfold smooth
  rw [intervalIntegral.integral_of_le huv,← he,← integral_sub (hu.all hα hf v) (hu.all hα hf u)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← mul_sub,h,integral_const_mul,← intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_comp_add_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
