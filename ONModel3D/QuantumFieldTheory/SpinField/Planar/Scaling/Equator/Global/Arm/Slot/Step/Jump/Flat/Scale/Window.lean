module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring

/-! A rectangular restriction makes the observation uniformly
integrable in the three parameters. Exchange the height with the
pair of angles before dividing by the length of its interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Window

open MeasureTheory Set

variable {P p k C D : ℝ}

private theorem rectangle (f : ℝ → ℝ → ℝ) (hm : Measurable (Function.uncurry f))
    (hb : ∀ b ∈ Ioo p k, ∀ t ∈ Ioo (1/10:ℝ) (1/5), |f b t| ≤ C) :
    Integrable (Function.uncurry f)
      ((volume.restrict (Ioo p k)).prod (volume.restrict (Ioo (1/10:ℝ) (1/5)))) := by
  refine Integrable.of_bound hm.aestronglyMeasurable C ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with w hw
  exact (Real.norm_eq_abs _).trans_le (hb w.1 hw.1 w.2 hw.2)

theorem outer (f : ℝ → ℝ → ℝ) (hm : Measurable (Function.uncurry f))
    (hb : ∀ b ∈ Ioo p k, ∀ t ∈ Ioo (1/10:ℝ) (1/5), |f b t| ≤ C) :
    IntegrableOn (fun b => ∫ t in Ioo (1/10:ℝ) (1/5), f b t) (Ioo p k) :=
  (rectangle f hm hb).integral_prod_left

theorem average (hP : 0 < P) (f : ℝ → ℝ → ℝ → ℝ)
    (hm : Measurable (fun w : ℝ × ℝ × ℝ => f w.1 w.2.1 w.2.2))
    (hb : ∀ H ∈ Ioo P (2*P), ∀ b ∈ Ioo p k, ∀ t ∈ Ioo (1/10:ℝ) (1/5), |f H b t| ≤ C)
    (h : ∀ H ∈ Ioo P (2*P), D ≤ ∫ b in Ioo p k, ∫ t in Ioo (1/10:ℝ) (1/5), f H b t) :
    D ≤ ∫ b in Ioo p k, ∫ t in Ioo (1/10:ℝ) (1/5), (∫ H in Ioo P (2*P), f H b t) / P := by
  let U := Ioo P (2*P)
  let V := Ioo p k
  let T := Ioo (1/10:ℝ) (1/5)
  let ρ := (volume.restrict V).prod (volume.restrict T)
  let F (H : ℝ) (y : ℝ × ℝ) := f H y.1 y.2
  have hi : Integrable (Function.uncurry F) ((volume.restrict U).prod ρ) := by
    refine Integrable.of_bound hm.aestronglyMeasurable C ?_
    rw [show ρ = (volume.prod volume).restrict (V ×ˢ T) from Measure.prod_restrict _ _,
      Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod
      (measurableSet_Ioo.prod measurableSet_Ioo))] with w hw
    exact (Real.norm_eq_abs _).trans_le (hb w.1 hw.1 w.2.1 hw.2.1 w.2.2 hw.2.2)
  have hl : (∫ _ in U, D) ≤ ∫ H in U, ∫ y, F H y ∂ρ := by
    refine setIntegral_mono_on (integrable_const D) hi.integral_prod_left
      measurableSet_Ioo fun H hH => ?_
    have hm' : Measurable (Function.uncurry (f H)) :=
      hm.comp (measurable_const.prodMk measurable_id')
    exact (h H hH).trans_eq (integral_prod _ (rectangle (f H) hm' (hb H hH))).symm
  rw [setIntegral_const,smul_eq_mul,show volume.real U = P by
    rw [Real.volume_real_Ioo,show 2*P-P=P by ring,max_eq_left hP.le],
    integral_integral_swap hi] at hl
  have hr := (div_le_div_of_nonneg_right hl hP.le)
  rw [mul_div_cancel_left₀ _ hP.ne'] at hr
  have hp : Integrable (fun y => ∫ H in U, F H y) ρ := hi.integral_prod_right
  rw [integral_prod _ hp] at hr
  simpa only [integral_div] using hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Window
