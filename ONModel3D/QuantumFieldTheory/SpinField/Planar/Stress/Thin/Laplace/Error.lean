module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.StencilMoment
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Transferring scalar weak limits across mean-square errors -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

open Filter
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open scoped Topology

variable {Ω : Type} {Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {ν : ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω'}
  {X Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {C : ℝ}

theorem bounded_memLp {f : Ω → ℝ} (hf : Bounded f) (ν : ProbabilityMeasure Ω) :
    MemLp f 2 ν.toMeasure := by
  obtain ⟨B, hB⟩ := hf.bound
  exact MemLp.of_bound hf.meas.aestronglyMeasurable B (ae_of_all _ hB)

private theorem lpNorm_limit (hX : ∀ n, Bounded (X n))
    (he : Tendsto (fun n => ∫ ω, X n ω^2 ∂ν.toMeasure) atTop (𝓝 0)) :
    Tendsto (fun n => lpNorm (X n) 2 ν.toMeasure) atTop (𝓝 0) := by
  have ht := he.sqrt
  rw [Real.sqrt_zero] at ht
  refine ht.congr fun n => ?_
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    (hX n).meas.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_eq_rpow]

theorem weak_of_sq (hX : ∀ n, Bounded (X n)) (hY : ∀ n, Bounded (Y n))
    (hZ : Measurable Z)
    (hw : Tendsto (fun n => ν.map (X n)) atTop (𝓝 (μ.map Z)))
    (he : Tendsto (fun n => ∫ ω, (Y n ω - X n ω)^2 ∂ν.toMeasure) atTop (𝓝 0)) :
    Tendsto (fun n => ν.map (Y n)) atTop (𝓝 (μ.map Z)) := by
  have hd : TendstoInDistribution X atTop Z (fun _ => ν.toMeasure) μ.toMeasure :=
    ⟨fun n => (hX n).meas.aemeasurable, hZ.aemeasurable, hw⟩
  have hm : TendstoInMeasure ν.toMeasure (Y-X) atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0)
    have hb (n) : Bounded ((Y-X) n) := (hY n).sub (hX n)
    have ht := ENNReal.tendsto_ofReal (lpNorm_limit (ν := ν) hb he)
    rw [ENNReal.ofReal_zero] at ht
    refine ht.congr fun n => ?_
    rw [ofReal_lpNorm (bounded_memLp (hb n) ν), sub_zero]
  exact (tendstoInDistribution_of_tendstoInMeasure_sub Y Z hd hm
    (fun n => (hY n).meas.aemeasurable)).tendsto

theorem sq_limit_of_error (hX : ∀ n, Bounded (X n)) (hY : ∀ n, Bounded (Y n))
    (he : Tendsto (fun n => ∫ ω, (Y n ω - X n ω)^2 ∂ν.toMeasure) atTop (𝓝 0))
    (hy : Tendsto (fun n => ∫ ω, Y n ω^2 ∂ν.toMeasure) atTop (𝓝 C)) :
    Tendsto (fun n => ∫ ω, X n ω^2 ∂ν.toMeasure) atTop (𝓝 C) :=
  OrderedPhase.tendsto_integral_sq_of_lpNorm_sub (fun n => bounded_memLp (hY n) ν)
    (fun n => bounded_memLp (hX n) ν)
    (lpNorm_limit (ν := ν) (X := Y-X) (fun n => (hY n).sub (hX n)) he) hy

theorem weak_scale (hX : ∀ n, Bounded (X n)) (hZ : Measurable Z)
    (hw : Tendsto (fun n => ν.map (X n)) atTop (𝓝 (μ.map Z))) (t : ℝ) :
    Tendsto (fun n => ν.map (fun ω => t * X n ω)) atTop (𝓝 (μ.map (fun ω => t * Z ω))) := by
  have hd : TendstoInDistribution X atTop Z (fun _ => ν.toMeasure) μ.toMeasure :=
    ⟨fun n => (hX n).meas.aemeasurable, hZ.aemeasurable, hw⟩
  exact (hd.continuous_comp (show Continuous (fun x : ℝ => t * x) by fun_prop)).tendsto


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
