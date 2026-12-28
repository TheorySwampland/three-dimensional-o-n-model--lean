module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Mean
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-! The uncentered mirror seminorm commutes with the plan average up
to Minkowski's inequality. Only the joint second moment is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open Critical NonGaussian Filter MeasureTheory Shell
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → Observable} {ν : ProbabilityMeasure (SpinConfiguration 2)} {r s : ℕ}

theorem mirror_memLp (hν : IsFreeBoundaryState betaChi ν)
    (hL : MemLp (fun p : Ω × SpinConfiguration 2 => F p.1 p.2) 2 (μ.prod ν.toMeasure)) (s : ℕ) :
    MemLp (fun ω => mirror ν (F ω) s) 2 μ := by
  let θ := fun σ : SpinConfiguration 2 => σ ∘ axisReflection 2 (2 * s)
  have hp : MeasurePreserving θ ν.toMeasure ν.toMeasure := by
    simpa only [Normal.axis_mirror] using
      (Normal.axis 2).mirror_preserving (Threshold.reflected hν).1 (2 * s)
  have hh : Integrable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2 * F p.1 (θ p.2))
      (μ.prod ν.toMeasure) :=
    hL.integrable_mul (hL.comp_measurePreserving ((MeasurePreserving.id μ).prod hp))
  have hi := hh.integral_prod_left
  refine (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable)).mpr ?_
  simpa only [Function.comp_apply, Real.sq_sqrt'] using hi.pos_part

theorem mirror_mean_le (hν : IsFreeBoundaryState betaChi ν)
    (hF : Measurable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2))
    (hL : MemLp (fun p : Ω × SpinConfiguration 2 => F p.1 p.2) 2 (μ.prod ν.toMeasure))
    (hs : ∀ ω, DependsOn (F ω) (box r : Set Site)) (hr : r ≤ s) :
    mirror ν (mean μ F) s ≤ ∫ ω, mirror ν (F ω) s ∂μ := by
  let H := mean μ F
  let θ := fun σ : SpinConfiguration 2 => σ ∘ axisReflection 2 (2 * s)
  have hp : MeasurePreserving θ ν.toMeasure ν.toMeasure := by
    simpa only [Normal.axis_mirror] using
      (Normal.axis 2).mirror_preserving (Threshold.reflected hν).1 (2 * s)
  have hM : Measurable H := mean_measurable hF
  have hH : MemLp H 2 ν.toMeasure := mean_memLp hF hL
  have hD : DependsOn H (box r : Set Site) := mean_dependsOn hs
  have hi : Integrable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2 * H (θ p.2))
      (μ.prod ν.toMeasure) :=
    hL.integrable_mul ((hH.comp_measurePreserving hp).comp_snd μ)
  rcases (mirror_nonneg ν H s).eq_or_lt with h0 | h0
  · exact h0.ge.trans (integral_nonneg fun ω => mirror_nonneg ..)
  have he : (∫ σ, H σ * H (θ σ) ∂ν.toMeasure) =
      ∫ ω, ∫ σ, F ω σ * H (θ σ) ∂ν.toMeasure ∂μ := by
    rw [integral_integral_swap (f := fun ω σ => F ω σ * H (θ σ)) hi]
    simp_rw [integral_mul_const]
    rfl
  refine le_of_mul_le_mul_right ?_ h0
  rw [← sq, mirror_sq hν hM hH hD hr, ← integral_mul_const]
  change (∫ σ, H σ * H (θ σ) ∂ν.toMeasure) ≤ _
  rw [he]
  refine integral_mono_ae hi.integral_prod_left
    (((mirror_memLp hν hL s).integrable (by norm_num)).mul_const _) ?_
  filter_upwards [hL.integrable_sq.prod_right_ae] with ω hiω
  have hf : Measurable (F ω) := hF.comp (measurable_const.prodMk measurable_id)
  have hω := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hiω
  exact mirror_pair_le hν hf hω (hs ω) hM hH hD hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
