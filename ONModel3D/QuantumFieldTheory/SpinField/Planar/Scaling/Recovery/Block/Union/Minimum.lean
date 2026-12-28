module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Coupling.Chain
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Tactic.Ring

/-! A mean on a finer magnetic record is at least as accurate as
any coarser predictor for the physical conditional mean. Orthogonality
on the finite partition includes the zero-mass atoms. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union

open MeasureTheory
open Cell (read mean)
open Strong.Coupling (row_memLp)

local notation "Ω" => SpinConfiguration 2

variable (ν : ProbabilityMeasure Ω) (b : ℕ → Cut) (j : ℕ)
    {I : Type} {A : I → Set Site} {F : Ω → Field 2} {Y Z : Ω → ℝ}

local notation "𝓐" => ⨆ i, Cell.information (A i)

theorem minimum (hm : 𝓐 ≤ inferInstanceAs (MeasurableSpace Ω)) (hF : Measurable F)
    (hr : Measurable[𝓐] (fun σ => read b j (F σ)))
    (hY : Measurable Y) (hy : ∀ σ, Y σ ∈ Set.Icc (0:ℝ) 1)
    (hZ : Measurable[MeasurableSpace.comap (fun σ => read b j (F σ)) inferInstance] Z) :
    (∫ σ, ((ν.toMeasure[Y | 𝓐]) σ - mean ν b j F Y (read b j (F σ)))^2 ∂ν.toMeasure) ≤
      ∫ σ, ((ν.toMeasure[Y | 𝓐]) σ - Z σ)^2 ∂ν.toMeasure := by
  obtain ⟨g,_,rfl⟩ := hZ.exists_eq_measurable_comp
  let P := ν.toMeasure[Y | 𝓐]
  let U (σ : Ω) := mean ν b j F Y (read b j (F σ))
  let V (σ : Ω) := g (read b j (F σ))
  let d := U - V
  have hd : Measurable[𝓐] d :=
    ((measurable_of_finite (mean ν b j F Y)).comp hr).sub ((measurable_of_finite g).comp hr)
  have hY' : MemLp Y 2 ν.toMeasure :=
    MemLp.of_bound hY.aestronglyMeasurable 1 (.of_forall fun σ =>
      (Real.norm_of_nonneg (hy σ).1).trans_le (hy σ).2)
  have hP : MemLp P 2 ν.toMeasure := hY'.condExp one_le_two
  have hU : MemLp U 2 ν.toMeasure := row_memLp ν.toMeasure b j _ hF
  have hV : MemLp V 2 ν.toMeasure := row_memLp ν.toMeasure b j _ hF
  have hD : MemLp d 2 ν.toMeasure := hU.sub hV
  have hpair : (∫ σ, P σ * d σ ∂ν.toMeasure) = ∫ σ, Y σ * d σ ∂ν.toMeasure := by
    have he := condExp_mul_of_stronglyMeasurable_right hd.stronglyMeasurable
      (hY'.integrable_mul hD) (hY'.integrable one_le_two)
    exact (integral_congr_ae he).symm.trans (integral_condExp hm)
  have ho : (∫ σ, (P σ - U σ) * d σ ∂ν.toMeasure) = 0 := by
    have hp : Integrable (fun σ => P σ * d σ) ν.toMeasure := hP.integrable_mul hD
    have hu : Integrable (fun σ => U σ * d σ) ν.toMeasure := hU.integrable_mul hD
    have hy' : Integrable (fun σ => Y σ * d σ) ν.toMeasure := hY'.integrable_mul hD
    simp_rw [sub_mul]
    rw [integral_sub hp hu,hpair,← integral_sub hy' hu]
    simpa only [Cell.residual_eq,sub_mul,d,Pi.sub_apply,U,V] using
      Cell.integral_mul ν b j hF hY hy (fun r => mean ν b j F Y r - g r)
  have hp : Integrable (fun σ => (P σ - U σ) * d σ) ν.toMeasure := (hP.sub hU).integrable_mul hD
  have hv : Integrable (fun σ => (P σ - V σ)^2) ν.toMeasure := (hP.sub hV).integrable_sq
  calc
    _ ≤ ∫ σ, (P σ - V σ)^2 - 2 * ((P σ - U σ) * d σ) ∂ν.toMeasure := by
      refine integral_mono (hP.sub hU).integrable_sq (hv.sub (hp.const_mul 2)) fun σ => ?_
      change (P σ - U σ)^2 ≤ (P σ - V σ)^2 - 2 * ((P σ - U σ) * (U σ - V σ))
      exact sub_nonneg.mp (by convert sq_nonneg (U σ - V σ) using 1; ring)
    _ = _ := by
      rw [integral_sub hv (hp.const_mul 2),integral_const_mul,ho,mul_zero,sub_zero]
      rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union
