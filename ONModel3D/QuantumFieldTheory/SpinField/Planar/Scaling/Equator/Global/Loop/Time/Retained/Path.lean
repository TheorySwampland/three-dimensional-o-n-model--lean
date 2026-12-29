module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Estimate

/-! Integrate a family of readings whose observation time follows the
logarithmic radius. Finiteness of the comparison integral gives the
required integrability along the original path for almost every time. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained

open Filter MeasureTheory Set Real
open UniqueCFT.Selection UniqueCFT.Selection.Loop

variable {α t L C : ℝ} {U : ℝ → ℝ → ℝ} {P : ℝ → ℝ}

theorem path (ha : 0 < α) (hm : Measurable (Function.uncurry U)) (hp : ∀ z u, 0 ≤ U z u)
    (h : ∀ z ∈ Ioo 0 L, Estimate α t (U z) (P z)) (hi : IntegrableOn P (Ioo 0 L))
    (hc : (∫ z in Ioo 0 L, P z) ≤ C) :
    (∀ᵐ v : ℝ, IntegrableOn (fun z => U z (t+v+z)) (Ioo 0 L)) ∧
      Estimate α t (fun x => ∫ z in Ioo 0 L, U z (x+z)) (exp (α*L) * C) := by
  let F (z v : ℝ) := timeKernel α v * U z (t+v+z)
  have hf : Measurable (Function.uncurry F) :=
    ((measurable_kernel α).comp measurable_snd).mul
      (hm.comp (measurable_fst.prodMk ((measurable_const.add measurable_snd).add measurable_fst)))
  have hs (z : ℝ) (hz : z ∈ Ioo 0 L) :
      Integrable (F z) ∧ (∫ v, F z v) ≤ exp (α*L) * P z :=
    (h z hz).shifted ha (hm.comp (measurable_const.prodMk measurable_id')) (hp z)
      (show |z| ≤ L from (abs_of_pos hz.1).le.trans hz.2.le)
  have hj : Integrable (Function.uncurry F) ((volume.restrict (Ioo 0 L)).prod volume) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    refine ⟨(ae_restrict_mem measurableSet_Ioo).mono fun z hz => (hs z hz).1,?_⟩
    apply (hi.const_mul (exp (α*L))).mono'
      hf.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hpos (v : ℝ) : 0 ≤ F z v := mul_nonneg (timeKernel_nonneg ha _) (hp ..)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg (hpos _)]
    exact (hs z hz).2
  have he (v : ℝ) :
      timeKernel α v * (∫ z in Ioo 0 L, U z (t+v+z)) = ∫ z in Ioo 0 L, F z v := by
    rw [← integral_const_mul]
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hj.prod_left_ae] with v hv
    apply (hv.div_const (timeKernel α v)).congr
    exact .of_forall fun _ => mul_div_cancel_left₀ _ (mul_pos (half_pos ha) (exp_pos _)).ne'
  · exact hj.integral_prod_right.congr (.of_forall fun v => (he v).symm)
  · simp only [smooth,he]
    refine (integral_integral_swap hj).symm.le.trans ?_
    refine (integral_mono_ae hj.integral_prod_left (hi.const_mul (exp (α*L)))
      ((ae_restrict_mem measurableSet_Ioo).mono fun z hz => (hs z hz).2)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hc (exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained
