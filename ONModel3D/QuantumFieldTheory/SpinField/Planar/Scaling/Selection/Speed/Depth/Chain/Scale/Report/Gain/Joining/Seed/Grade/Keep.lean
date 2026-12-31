module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit.Fiber
public import Mathlib.Probability.Kernel.Composition.ParallelComp

/-! Retain a private state while the hidden angles are refreshed.
The private kernel may depend on the exterior angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory

variable {X U : Type} [MeasurableSpace X] [MeasurableSpace U]
    {μ : Measure X} [IsProbabilityMeasure μ] {K : Kernel X X} [IsMarkovKernel K]
    {E : Kernel X U} [IsMarkovKernel E]

theorem keep (hk : K ∘ₘ μ = μ) (he : ∀ x, ∀ᵐ y ∂K x, E y = E x) :
    (K ∥ₖ Kernel.id) ∘ₘ (μ ⊗ₘ E) = μ ⊗ₘ E := by
  let P : Kernel (X × U) (X × U) := K ∥ₖ Kernel.id
  refine Measure.ext_prod fun {s t} hS hT => ?_
  rw [Measure.bind_apply (hS.prod hT) P.aemeasurable,
    Measure.lintegral_compProd (P.measurable_coe (hS.prod hT)),Measure.compProd_apply_prod hS hT]
  let f (x : X) := s.indicator (fun y => E y t) x
  have hf : Measurable f := (E.measurable_coe hT).indicator hS
  have hh : (∫⁻ y, f y ∂μ) = ∫⁻ x, ∫⁻ y, f y ∂K x ∂μ :=
    (congrArg (fun ν : Measure X => ∫⁻ y, f y ∂ν) hk.symm).trans
      (Measure.lintegral_bind K.aemeasurable hf.aemeasurable)
  rw [← lintegral_indicator hS,hh]
  refine lintegral_congr fun x => ?_
  have hl : f =ᵐ[K x] s.indicator (fun _ => E x t) := by
    filter_upwards [he x] with y hy
    by_cases h : y ∈ s <;> simp [f,h,hy]
  rw [lintegral_congr_ae hl,lintegral_indicator hS,setLIntegral_const,mul_comm]
  have hm (u : U) : P (x,u) (s ×ˢ t) = K x s * t.indicator 1 u := by
    rw [show P = K ∥ₖ Kernel.id from rfl,Kernel.parallelComp_apply_prod,Kernel.id_apply,
      Measure.dirac_apply' _ hT]
  simp_rw [hm]
  rw [lintegral_const_mul _ (measurable_one.indicator hT),lintegral_indicator_one hT]

theorem retain (x : X × U) : (K ∥ₖ Kernel.id) x = (K x.1).map (fun y => (y,x.2)) := by
  rw [Kernel.parallelComp_apply,Kernel.id_apply,Measure.prod_dirac]

theorem keep_mean {Z : X → ℝ} (hz : Integrable Z μ) (E : Kernel X U) [IsMarkovKernel E] :
    (∫ x, Z x.1 ∂μ ⊗ₘ E) = ∫ x, Z x ∂μ := by
  have hm : (μ ⊗ₘ E).map Prod.fst = μ := Measure.fst_compProd ..
  have he := hz
  rw [← hm] at he
  exact (integral_map measurable_fst.aemeasurable he.aestronglyMeasurable).symm.trans (by rw [hm])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade
end
