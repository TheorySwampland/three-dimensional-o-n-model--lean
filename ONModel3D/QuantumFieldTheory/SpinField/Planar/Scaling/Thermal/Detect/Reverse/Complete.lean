module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! Completing the cuts around a Borel test leaves the free law inside, at
every coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Reverse
open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Detect.Door
open Stiffness.Frozen (crossing)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site}
    {F H : Observable}

private theorem free_update (hf : Measurable F) (hs : DependsOn F (Λ : Set Site))
    (σ : SpinConfiguration 2) :
    gibbsAverage β Λ (fun τ => F τ * tilt β (Critical.Cut.crossing Λ) τ) σ =
      (∫ τ, F τ ∂(volumeLaw β Λ 0 (exterior 0)).toMeasure) *
        gibbsAverage β Λ (tilt β (Critical.Cut.crossing Λ)) σ := by
  have he (η : Pattern 2 Λ) : F (fillRegion Λ σ η) = F (fillRegion Λ (exterior 0) η) := by
    apply hs
    intro x hx
    simp only [fillRegion, dite_eq_left (show x ∈ Λ from hx)]
  have ha : (∫ τ, F τ ∂(volumeLaw β Λ 0 (exterior 0)).toMeasure) =
      finiteExpectation β Λ 0 (fun η => F (fillRegion Λ (exterior 0) η)) := by
    rw [volumeLaw, ProbabilityMeasure.toMeasure_map, integral_map
      (continuous_fill _ _).measurable.aemeasurable hf.aestronglyMeasurable, integral_patternLaw]
  rw [gibbsAverage_finite (show Measurable (fun τ => F τ * tilt β (Critical.Cut.crossing Λ) τ) from
      hf.mul (continuous_tilt _).measurable),
    gibbsAverage_finite (continuous_tilt _).measurable, ha]
  simp only [finiteExpectation, mul_assoc, cancel_weight, he]
  rw [← mul_div_assoc, div_mul_cancel₀ _ (StatisticalMechanics.partition_pos
    (N := 2) β Λ 0).ne']

theorem integral_cut_borel (hν : Row β ν)
    (hf : IsBoundedObservable F) (hs : DependsOn F (Λ : Set Site))
    (hh : IsBoundedObservable H) (he : ∀ σ η, H (fillRegion Λ σ η) = H σ) :
    (∫ σ, F σ * H σ * factor β ν (Critical.Cut.crossing Λ) σ ∂ν.toMeasure) =
      (∫ τ, F τ ∂(volumeLaw β Λ 0 (exterior 0)).toMeasure) *
        ∫ σ, factor β ν (Critical.Cut.crossing Λ) σ * H σ ∂ν.toMeasure := by
  have hg := hν.gibbs
  have ht := IsBoundedObservable.of_continuous (continuous_tilt (β := β) (Critical.Cut.crossing Λ))
  have hu := integral_gibbsAverage_mul hg (hf.mul ht) hh he
  have hv := integral_gibbsAverage_mul hg ht hh he
  simp only [factor, ← mul_div_assoc, div_mul_eq_mul_div, integral_div]
  simp_rw [mul_right_comm (F _) (H _) (tilt β _ _)]
  rw [← hu, ← hv]
  simp only [free_update hf.1 hs, mul_assoc, integral_const_mul, mul_div_assoc]

theorem cut_crossing {r k : ℕ} (hν : Row β ν)
    (hf : Test r F) (hk : r ≤ 4 * k) :
    cut β ν (crossing (box (4 * k))) F = average β k F := by
  have hs := hf.support.mono (Finset.coe_subset.mpr (Cut.box_subset hk))
  have he := integral_cut_borel hν hf.bounded hs
    (H := fun _ => 1) (.of_continuous continuous_const) (fun _ _ => rfl)
  rw [cut, crossing_eq]
  simpa only [mul_one, integral_factor, average, freeCube] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse
end
