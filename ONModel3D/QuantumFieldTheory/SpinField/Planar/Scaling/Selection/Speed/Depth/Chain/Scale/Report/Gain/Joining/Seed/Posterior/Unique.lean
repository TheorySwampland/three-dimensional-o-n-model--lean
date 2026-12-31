module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Slice
public import Mathlib.Probability.Kernel.CompProdEqIff

/-! An invariant Gibbs update which preserves exactly the same
observed data as the finite-window posterior has the same conditional
law. The exceptional set is common to every measurable test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {K L : Kernel X X} [IsMarkovKernel K] [IsMarkovKernel L]

omit [IsProbabilityMeasure μ] [IsMarkovKernel K] [IsMarkovKernel L] in
private theorem exchange (h : K ∘ₘ μ = μ) (he : ∀ x, ∀ᵐ y ∂K x, L y = L x)
    {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (∫⁻ x in s, L x t ∂μ) = ∫⁻ x, K x s * L x t ∂μ := by
  let f (x : X) := s.indicator (fun y => L y t) x
  have hf : Measurable f := (L.measurable_coe ht).indicator hs
  have hu : (∫⁻ x, f x ∂K ∘ₘ μ) = ∫⁻ x, ∫⁻ y, f y ∂K x ∂μ :=
    Measure.lintegral_bind K.aemeasurable hf.aemeasurable
  rw [h] at hu
  rw [← lintegral_indicator hs,hu]
  refine lintegral_congr fun x => ?_
  have hv : f =ᵐ[K x] s.indicator (fun _ => L x t) := by
    filter_upwards [he x] with y hy
    by_cases h : y ∈ s <;> simp [f,h,hy]
  rw [lintegral_congr_ae hv,lintegral_indicator hs,setLIntegral_const,mul_comm]

theorem unique [MeasurableSpace.CountableOrCountablyGenerated X X]
    (hK : K ∘ₘ μ = μ) (hL : L ∘ₘ μ = μ)
    (h₁ : ∀ x, ∀ᵐ y ∂K x, K y = K x ∧ L y = L x)
    (h₂ : ∀ x, ∀ᵐ y ∂L x, K y = K x ∧ L y = L x) : K =ᵐ[μ] L := by
  have hKK := fun x => (h₁ x).mono fun _ hy => hy.1
  have hKL := fun x => (h₁ x).mono fun _ hy => hy.2
  have hLK := fun x => (h₂ x).mono fun _ hy => hy.1
  refine Kernel.ae_eq_of_compProd_eq (Measure.ext_prod fun {s t} hs ht => ?_)
  rw [Measure.compProd_apply_prod hs ht,Measure.compProd_apply_prod hs ht,
    exchange hK hKK hs ht,exchange hK hKL hs ht]
  calc
    _ = ∫⁻ x, K x t * K x s ∂μ := lintegral_congr fun _ => mul_comm _ _
    _ = ∫⁻ x in t, K x s ∂μ := (exchange hK hKK ht hs).symm
    _ = ∫⁻ x, L x t * K x s ∂μ := exchange hL hLK ht hs
    _ = _ := lintegral_congr fun _ => mul_comm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Posterior
end
