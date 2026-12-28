module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Trim.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Original
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Reweight.Kernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Approximation in a joint reference measure retains exact support.
The two-source comparison can thus be used for arbitrary measurable
local events in the spin-and-bond sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

namespace Trim

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Critical.Cut (crossing mem_crossing crossing_disjoint crossing_ends box_subset)
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap (punctured)
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Wall (Observable vacuum)
open Delete.Source (density density_nonneg free far)

variable {t L : ℕ}

open Delete.Bond (Sample Local chance chance_measurable chance_nonneg chance_le)
open scoped Topology

private theorem limit_abs {μ : Measure (SpinConfiguration 2)} [IsFiniteMeasure μ]
    {f : SpinConfiguration 2 → ℝ} {g : ℕ → SpinConfiguration 2 → ℝ}
    {R : ℝ} (hc : ∀ k, Continuous (g k)) (hb : ∀ k σ, |g k σ| ≤ R)
    (hl : ∀ᵐ σ ∂μ, Tendsto (fun k => g k σ) atTop (𝓝 (f σ))) (hn : ∀ σ, 0 ≤ f σ)
    (H : Observable) :
    Tendsto (fun k => ∫ σ, H σ * |g k σ| ∂μ) atTop (𝓝 (∫ σ, H σ * f σ ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun σ => ‖H σ‖ * R)
    (fun k => (H.continuous.mul (hc k).abs).aestronglyMeasurable)
    ((H.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).norm.mul_const R) ?_ ?_
  · exact fun k => .of_forall fun σ => by
      rw [norm_mul, Real.norm_eq_abs |g k σ|, abs_abs]
      exact mul_le_mul_of_nonneg_left (hb k σ) (norm_nonneg _)
  · exact hl.mono fun σ h => by simpa only [abs_of_nonneg (hn σ)] using h.abs.const_mul (H σ)

def raw (t L : ℕ) : ProbabilityMeasure Sample :=
  Delete.Bond.law (fun _ => betaChi) (punctured t (4*L))

theorem bond (ht : Current.BoundedTwist) :
    ∃ C > (0 : ℝ), ∀ {p : Wall.Pair} {t L : ℕ}, Support p t L →
      ∀ {F : Set Sample}, Local (region t L) F →
        (source p).real F ≤ C * cost p t L * (raw t L).toMeasure.real F := by
  obtain ⟨C,hC,h⟩ := charge ht
  refine ⟨C, hC, ?_⟩
  intro p t L hs F hf
  let J : LatticeBond → ℝ := fun _ => betaChi
  have hb : Stress.Fixed.IsBoundedObservable (chance J F) := by
    refine ⟨chance_measurable _ hf.measurable, 1, fun σ => ?_⟩
    rw [abs_of_nonneg (chance_nonneg ..)]
    exact chance_le ..
  obtain ⟨R,g,hg,hd,hr,h₁,h₂⟩ := approx (XY.freeState betaChi) (punctured t (4*L))
    hb (hf.chance_depends J)
  have hl := limit_abs hg hr h₁ (chance_nonneg J F) (p.X * p.Y)
  have hu := limit_abs hg hr h₂ (chance_nonneg J F) (1 : Observable)
  simp only [ContinuousMap.one_apply, one_mul] at hu
  have hp : (source p).real F = ∫ σ, p.source σ * chance J F σ ∂vacuum :=
    Delete.Bond.weighted_probability J (XY.freeState betaChi) hf.measurable
      p.source_measurable p.source_nonneg
  rw [hp, raw, Delete.Bond.event_probability _ _ hf.measurable]
  refine le_of_tendsto_of_tendsto' hl (hu.const_mul (C * cost p t L)) fun k => ?_
  exact h hs ⟨_,(hg k).abs⟩ (fun _ _ he => congrArg abs (hd k he)) (fun _ => abs_nonneg _)

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
