module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Approximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Approximate the Borel test in the two folded spin laws at the
same time. Composition with the folding map preserves the exact
reflection invariance for every continuous approximant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed.Gap
open Arm (BondState connected)
open Bond (Sample)
open scoped Classical Topology
open Stress.Fixed.Construction.WallGate (approx)
open Single (likelihood continuous_likelihood likelihood_nonneg)
open NonGaussian.Threshold (betaChi_pos)

variable {A : Finset Site} {i : Fin 2} {E : Set Sample} {C : ℝ}
  {μ ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem table (h : Uncolored A i E) (w : BondState A)
    (hc : ∀ F : SpinConfiguration 2 → ℝ, Continuous F → (∀ σ, 0 ≤ F σ) →
      DependsOn F (A : Set Site) →
      (∫ σ, likelihood (fun _ => betaChi) w σ * F (fold w i σ) ∂μ.toMeasure) ≤
        C * ∫ σ, likelihood (fun _ => betaChi) w σ * F (fold w i σ) ∂ν.toMeasure) :
    (∫ σ, likelihood (fun _ => betaChi) w σ * mark w E (fold w i σ) ∂μ.toMeasure) ≤
      C * ∫ σ, likelihood (fun _ => betaChi) w σ * mark w E (fold w i σ) ∂ν.toMeasure := by
  let P := fold w i
  let K := likelihood (fun _ => betaChi) w
  have hP : Continuous P := continuous_fold _ _
  have hK : Continuous K := continuous_likelihood _ _
  have hp (σ) : 0 ≤ K σ := likelihood_nonneg (fun _ => betaChi_pos.le) _ _
  have hm : Stress.Fixed.IsBoundedObservable (mark w E) :=
    ⟨h.measurable_mark w,1,fun σ => (abs_of_nonneg (mark_mem w E σ).1).trans_le
      (mark_mem w E σ).2⟩
  obtain ⟨R,g,hg,hd,hr,h₁,h₂⟩ := approx (μ.map P) (ν.map P) hm (h.event_depends w)
  have hl (ρ : ProbabilityMeasure (SpinConfiguration 2))
      (ht : ∀ᵐ τ ∂(ρ.map P).toMeasure, Tendsto (fun k => g k τ) atTop (𝓝 (mark w E τ))) :
      Tendsto (fun k => ∫ σ, K σ * |g k (P σ)| ∂ρ.toMeasure) atTop
        (𝓝 (∫ σ, K σ * mark w E (P σ) ∂ρ.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun σ => K σ * R)
      (fun k => (hK.mul ((hg k).comp hP).abs).aestronglyMeasurable)
      ((hK.integrable_of_hasCompactSupport (.of_compactSpace _)).mul_const R) ?_ ?_
    · exact fun k => .of_forall fun σ => by
        rw [Real.norm_of_nonneg (mul_nonneg (hp σ) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hr k _) (hp σ)
    · rw [ProbabilityMeasure.toMeasure_map] at ht
      filter_upwards [ae_of_ae_map hP.measurable.aemeasurable ht] with σ hσ
      simpa only [abs_of_nonneg (mark_mem w E (P σ)).1] using hσ.abs.const_mul (K σ)
  exact le_of_tendsto_of_tendsto' (hl μ h₁) ((hl ν h₂).const_mul _) fun k =>
    hc _ (hg k).abs (fun _ => abs_nonneg _) (fun _ _ he => congrArg abs (hd k he))

theorem of_continuous (h : Uncolored A i E)
    (hc : ∀ (w : BondState A) (F : SpinConfiguration 2 → ℝ),
      Continuous F → (∀ σ, 0 ≤ F σ) → DependsOn F (A : Set Site) →
      (∫ σ, likelihood (fun _ => betaChi) w σ * F (fold w i σ) ∂μ.toMeasure) ≤
        C * ∫ σ, likelihood (fun _ => betaChi) w σ * F (fold w i σ) ∂ν.toMeasure) :
    (Bond.law (fun _ => betaChi) μ).toMeasure.real E ≤
      C * (Bond.law (fun _ => betaChi) ν).toMeasure.real E := by
  rw [h.probability μ,h.probability ν,Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => h.table w (hc w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored
end
