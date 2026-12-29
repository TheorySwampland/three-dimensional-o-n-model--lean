module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Weight
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Reading an integral of spectral vectors almost everywhere -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

open MeasureTheory Set

variable {q r : ℝ}

instance (q : ℝ) : SigmaFinite (weight q) :=
  SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)

variable {ι Ω : Type*} [MeasurableSpace ι] [MeasurableSpace Ω]
    {ν : Measure ι} {μ : Measure Ω}
    {X : ι → Lp ℂ 2 μ} {F : ι → Ω → ℂ}

private theorem local_mem (X : Lp ℂ 2 μ) {s : Set Ω} (hs : μ s < ⊤) :
    IntegrableOn (⇑X) s μ := by
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa only [Measure.restrict_apply_univ] using hs⟩
  exact ((Lp.memLp X).restrict s).integrable (by norm_num)

private theorem local_bound (X : Lp ℂ 2 μ) {s : Set Ω} (hs : MeasurableSet s) (ht : μ s < ⊤) :
    (∫ x in s, ‖X x‖ ∂μ) ≤ ‖indicatorConstLp 2 hs ht.ne (1:ℝ)‖ * ‖X‖ := by
  let A := (Lp.memLp X).norm.toLp _
  have ha : ⇑A =ᵐ[μ] fun x => ‖X x‖ := (Lp.memLp X).norm.coeFn_toLp
  have he : ‖A‖ = ‖X‖ := by
    refine Lp.norm_eq_norm_of_ae_eq ?_
    filter_upwards [ha] with x hx
    rw [hx,norm_norm]
  rw [← integral_congr_ae (ae_restrict_of_ae ha),
    ← L2.inner_indicatorConstLp_one hs ht.ne A,← he]
  exact real_inner_le_norm _ _

variable [SigmaFinite μ]

private theorem pair_integrable (hX : Integrable X ν)
    (hF : Measurable (Function.uncurry F)) (he : ∀ᵐ i ∂ν, ⇑(X i) =ᵐ[μ] F i)
    {s : Set Ω} (hs : MeasurableSet s) (ht : μ s < ⊤) :
    Integrable (Function.uncurry F) (ν.prod (μ.restrict s)) := by
  refine (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [he] with i hi
    exact (local_mem (X i) ht).congr (ae_restrict_of_ae hi)
  refine (hX.norm.const_mul ‖indicatorConstLp 2 hs ht.ne (1:ℝ)‖).mono'
    hF.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable ?_
  filter_upwards [he] with i hi
  change ‖∫ x in s, ‖F i x‖ ∂μ‖ ≤ _
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (integral_congr_ae (ae_restrict_of_ae (hi.fun_comp norm))).symm.trans_le
    (local_bound (X i) hs ht)

theorem integral_apply [SFinite ν] (hX : Integrable X ν) (hF : Measurable (Function.uncurry F))
    (he : ∀ᵐ i ∂ν, ⇑(X i) =ᵐ[μ] F i) :
    ⇑(∫ i, X i ∂ν) =ᵐ[μ] fun x => ∫ i, F i x ∂ν := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ ht => local_mem _ ht)
    (fun _ hs ht => (pair_integrable hX hF he hs ht).integral_prod_right) ?_
  intro s hs ht
  rw [← L2.inner_indicatorConstLp_one hs ht.ne,← integral_integral_swap
    (f := F) (pair_integrable hX hF he hs ht)]
  have hu := (innerSL ℂ (indicatorConstLp 2 hs ht.ne (1:ℂ))).integral_comp_comm hX
  refine hu.symm.trans (integral_congr_ae ?_)
  filter_upwards [he] with i hi
  rw [innerSL_apply_apply,L2.inner_indicatorConstLp_one]
  exact integral_congr_ae (ae_restrict_of_ae hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral
