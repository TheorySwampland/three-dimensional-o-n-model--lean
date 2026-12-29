module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Definition
import Mathlib.MeasureTheory.Integral.Prod

/-! Nonnegative aperture readings can first be estimated individually
after time averaging. A uniform bound at this time alone supplies the
joint integrability needed to exchange the averages. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo

open Filter MeasureTheory Set Real
open UniqueCFT.Selection UniqueCFT.Selection.Loop

variable {p α C t : ℝ} {f : ℝ → ℝ → ℝ}

theorem commute (ha : 0 < α) (hp : 0 < p) (hm : Measurable (Function.uncurry f))
    (h : ∀ z ∈ Ioc (0:ℝ) 1, (∀ u, 0 ≤ f z u) ∧
      Weighted α (f z) t ∧ smooth α (f z) t ≤ C) :
    Weighted α (fun u => ∫ z, f z u ∂Potential.Power.law p) t ∧
    Integrable (fun z => smooth α (f z) t) (Potential.Power.law p) ∧
    smooth α (fun u => ∫ z, f z u ∂Potential.Power.law p) t =
      ∫ z, smooth α (f z) t ∂Potential.Power.law p := by
  let _ := Potential.Power.probability hp
  let F (z v : ℝ) := timeKernel α v * f z (t+v)
  have hf : Measurable (Function.uncurry F) :=
    ((measurable_kernel α).comp measurable_snd).mul
      (hm.comp (measurable_fst.prodMk (measurable_const.add measurable_snd)))
  have hi : Integrable (Function.uncurry F) ((Potential.Power.law p).prod volume) := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [Potential.Power.support p] with z hz
      exact (h z hz).2.1
    refine (integrable_const C).mono'
      hf.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable ?_
    filter_upwards [Potential.Power.support p] with z hz
    obtain ⟨hn,_,hb⟩ := h z hz
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hb
    filter_upwards with v
    exact Real.norm_of_nonneg (mul_nonneg (timeKernel_nonneg ha _) (hn _))
  have he (v : ℝ) : timeKernel α v * (∫ z, f z (t+v) ∂Potential.Power.law p) =
      ∫ z, F z v ∂Potential.Power.law p := (integral_const_mul _ _).symm
  refine ⟨?_,hi.integral_prod_left,?_⟩
  · unfold Weighted
    simp_rw [he]
    exact hi.integral_prod_right
  unfold smooth
  simp_rw [he]
  exact (integral_integral_swap (f := F) hi).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo
end
