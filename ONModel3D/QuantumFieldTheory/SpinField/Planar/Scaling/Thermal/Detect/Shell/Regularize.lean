module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Regularize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower

/-! The update of a bounded source supported in the updated region is a
continuous function of the exterior spins, at every coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress Stress.Fixed Stress.Fixed.Shell
open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics Construction

variable {β : ℝ}

variable {X : Observable} {Λ : Finset Site}

private theorem weighted {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [FirstCountableTopology Y] [CompactSpace Y] [CompactSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {W : Y → Z → ℝ} {f : Z → ℝ} {A : ℝ}
    (hw : Continuous (Function.uncurry W)) (hm : Measurable f) (ha : ∀ z, |f z| ≤ A) :
    Continuous (fun y => ∫ z, f z * W y z ∂μ) := by
  obtain ⟨C, hc⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  refine continuous_of_dominated (μ := μ) (bound := fun _ => A * C)
    (F := fun y z => f z * W y z)
    (fun y => (hm.mul (continuous_curry y hw).measurable).aestronglyMeasurable)
    (fun y => .of_forall fun z => ?_) (integrable_const _) (.of_forall fun z => ?_)
  · rw [norm_mul, Real.norm_eq_abs (f z)]
    exact mul_le_mul (ha z) (hc (y, z) (Set.mem_univ _)) (norm_nonneg _)
      ((abs_nonneg _).trans (ha z))
  · exact continuous_const.mul (hw.comp (continuous_id.prodMk continuous_const))

private def wallWeight (Λ : Finset Site) (σ : SpinConfiguration 2) (η : Pattern 2 Λ) :=
  ONModel3D.weight β Λ (fun x => (σ x).val) η

private theorem wallWeight_cont (Λ : Finset Site) :
    Continuous (Function.uncurry (wallWeight (β := β) Λ)) :=
  continuous_weight_param (N := 2) (Λ := Λ)
    (X := SpinConfiguration 2 × Pattern 2 Λ) (t := fun _ => β)
    (b := fun p x => (p.1 x).val) (η := Prod.snd)
    continuous_const (continuous_pi fun i => ((continuous_apply i).comp continuous_fst).subtypeVal)
    continuous_snd

private theorem denom_cont (Λ : Finset Site) :
    Continuous (fun σ => ∫ η, wallWeight (β := β) Λ σ η ∂reference 2 Λ) := by
  simpa only [Measure.restrict_univ] using!
    continuous_parametric_integral_of_continuous (μ := reference 2 Λ)
      (f := wallWeight Λ) (wallWeight_cont Λ) isCompact_univ

theorem continuous_gibbsAverage (hX : IsBoundedObservable X)
    (hs : DependsOn X (Λ : Set Site)) : Continuous (gibbsAverage β Λ X) := by
  obtain ⟨A, hA⟩ := hX.2
  have hfix (σ : SpinConfiguration 2) (η : Pattern 2 Λ) :
      X (fillRegion Λ σ η) = X (fillRegion Λ (exterior 0) η) := by
    apply hs
    intro x hx
    simp only [fillRegion, dite_eq_left (show x ∈ Λ from hx)]
  let Y (η : Pattern 2 Λ) := X (fillRegion Λ (exterior 0) η)
  have hm : Measurable Y := hX.1.comp (continuous_fill _ _).measurable
  have he : gibbsAverage β Λ X = fun σ =>
      (∫ η, Y η * wallWeight (β := β) Λ σ η ∂reference 2 Λ) / ∫ η,
          wallWeight (β := β) Λ σ η ∂reference 2 Λ := by
    funext σ
    simp only [gibbsAverage_finite hX.1, finiteExpectation, hfix]
    rfl
  rw [he]
  have hs' : ∀ η, |Y η| ≤ A := fun η => hA (fillRegion Λ (exterior 0) η)
  have hw := weighted (μ := reference 2 Λ) (wallWeight_cont (β := β) Λ) hm hs'
  exact hw.div (denom_cont Λ) (fun σ => (partition_pos β Λ (fun x => (σ x).val)).ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
end
