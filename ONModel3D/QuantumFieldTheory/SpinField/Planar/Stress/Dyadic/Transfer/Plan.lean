module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Control
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# The signed prediction after averaging the marked plans

Only the first moment of the true wall prediction is small. Its
quadratic cost on the free cube is paid before conditioning. One
reverse comparison is used on the resulting common-support reading.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open Critical NonGaussian MeasureTheory ProbabilityTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → Observable} {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : ℕ}
    {γ c C a D q M U : ℝ}

theorem wallReading_integrable (hw : PreservesWall ν r) (hr : 0 < r)
    (hF : Measurable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2))
    (hi : Integrable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2) (μ.prod ν.toMeasure))
    (hs : ∀ ω, DependsOn (F ω) (box r : Set Site)) :
    Integrable (fun ω => wallReading ν (F ω) r) μ := by
  let k : Kernel (Ω × SpinConfiguration 2) (SpinConfiguration 2) :=
    (wallKernel r).comap Prod.snd measurable_snd
  have hf : Measurable
      (fun x : (Ω × SpinConfiguration 2) × SpinConfiguration 2 => F x.1.1 x.2) :=
    hF.comp (measurable_fst.fst.prodMk measurable_snd)
  have hm : Measurable (fun p : Ω × SpinConfiguration 2 =>
      gibbsAverage (box (r - 1)) (F p.1) p.2) :=
    (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := k)).measurable
  have ho : Measurable (fun ω => wallReading ν (F ω) r) :=
    (hm.abs.stronglyMeasurable.integral_prod_right' (ν := ν.toMeasure)).measurable
  refine hi.abs.integral_prod_left.mono' ho.aestronglyMeasurable ?_
  filter_upwards [hi.prod_right_ae] with ω hiω
  have hg : Measurable (F ω) := hF.comp (measurable_const.prodMk measurable_id)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ wallReading ν (F ω) r from
    integral_nonneg fun _ => abs_nonneg _)]
  exact hw.le_integral hr hg (hs ω) hiω

theorem mean_second_le
    (hF : Measurable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2))
    (hQ : MemLp (fun p : Ω × SpinConfiguration 2 => F p.1 p.2) 2 (μ.prod ν.toMeasure)) :
    (∫ σ, mean μ F σ ^ 2 ∂ν.toMeasure) ≤
      ∫ ω, ∫ σ, F ω σ ^ 2 ∂ν.toMeasure ∂μ := by
  have hi := hQ.integrable_sq
  rw [integral_integral (f := fun ω σ => F ω σ ^ 2) hi, integral_prod_symm _ hi]
  refine integral_mono_ae (mean_memLp hF hQ).integrable_sq hi.integral_prod_right ?_
  filter_upwards [hi.prod_left_ae] with σ hσ
  have hm : Measurable (fun ω => F ω σ) :=
    hF.comp (measurable_id.prodMk measurable_const)
  exact StatisticalMechanics.Stiffness.Stem.sq_integral_le
    ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hσ)

theorem prediction_mean_of_wall
    (hw : Heat.Weights γ c C a D q M)
    (hp : ReverseAt ν r γ c C) (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hU : 0 < U)
    (hF : Measurable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2))
    (hi : Integrable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2) (μ.prod ν.toMeasure))
    (hQ : MemLp (fun p : Ω × SpinConfiguration 2 => F p.1 p.2) 2
      (μ.prod (freeCube r).toMeasure))
    (hs : ∀ ω, DependsOn (F ω) (box r : Set Site))
    (hsmall : (∫ ω, wallReading ν (F ω) r ∂μ) ≤ U * (D * M ^ q * Real.exp (-(a * M))))
    (hsq : Real.sqrt (∫ ω, ∫ σ, F ω σ ^ 2 ∂(freeCube r).toMeasure ∂μ) ≤ U * (D * M ^ q)) :
    prediction (mean μ F) r ≤ 2 * U * Real.exp (-(Heat.rate γ c a * M ^ γ)) := by
  have hP := preservesWall_state hν r
  have hle := wallReading_mean_le hP hr hF hi hs
    (wallReading_integrable hP hr hF hi hs) (.of_forall fun _ => le_rfl)
  exact hw.prediction hp hν hr hU (mean_measurable hF) (mean_dependsOn hs)
    hi.integral_prod_right (mean_memLp hF hQ) (hle.trans hsmall)
    ((Real.sqrt_le_sqrt (mean_second_le hF hQ)).trans hsq)

/-- When the cutoff error is already small before conditioning, the
absolute first moment on the true law supplies the same bound. -/
theorem prediction_mean_of_cutoff
    (hw : Heat.Weights γ c C a D q M)
    (hp : ReverseAt ν r γ c C) (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hU : 0 < U)
    (hF : Measurable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2))
    (hi : Integrable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2) (μ.prod ν.toMeasure))
    (hQ : MemLp (fun p : Ω × SpinConfiguration 2 => F p.1 p.2) 2
      (μ.prod (freeCube r).toMeasure))
    (hs : ∀ ω, DependsOn (F ω) (box r : Set Site))
    (hsmall : (∫ ω, ∫ σ, |F ω σ| ∂ν.toMeasure ∂μ) ≤ U * (D * M ^ q * Real.exp (-(a * M))))
    (hsq : Real.sqrt (∫ ω, ∫ σ, F ω σ ^ 2 ∂(freeCube r).toMeasure ∂μ) ≤ U * (D * M ^ q)) :
    prediction (mean μ F) r ≤ 2 * U * Real.exp (-(Heat.rate γ c a * M ^ γ)) := by
  refine prediction_mean_of_wall hw hp hν hr hU hF hi hQ hs ?_ hsq
  have hP := preservesWall_state hν r
  refine le_trans (integral_mono_ae (wallReading_integrable hP hr hF hi hs)
    hi.abs.integral_prod_left ?_) hsmall
  filter_upwards [hi.prod_right_ae] with ω hiω
  exact hP.le_integral hr (hF.comp (measurable_const.prodMk measurable_id)) (hs ω) hiω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
