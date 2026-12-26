module

public import ONModel3D.StatisticalMechanics.Cylinder.Characteristic.Model
public import ONModel3D.StatisticalMechanics.Cylinder.Characteristic.Weak
import Mathlib.Tactic

/-! Convergence of bounded continuous tests under varying sample spaces from the Gaussian Fourier limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Characteristic

open Finset MeasureTheory Filter
open Mehler (Label)
open Reading (Pair Full)
open scoped Topology Matrix InnerProductSpace BoundedContinuousFunction

variable {N : ℕ+} {S : Finset Label} {ρ : ℝ} {r R : ℕ}

attribute [local instance] Reading.borel_full Reading.borel_space

def law (N : ℕ+) (S : Finset Label) (ρ : ℝ) (hr : 0 < r) (hR : 0 < R) :
    ProbabilityMeasure (Full N S) :=
  ProbabilityMeasure.map ⟨Mixture.model N S ρ r R, Mixture.model_probability N S ρ hr hR⟩
    Observe.embed

theorem law_test (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R) (c : Full N S) :
    (∫ z, test c z ∂(law N S ρ hr hR).toMeasure) =
      (Real.exp (-variance ρ r R c / 2) : ℂ) := by
  exact (integral_map (μ := Mixture.model N S ρ r R)
    (Observe.continuous_embed N S).measurable.aemeasurable
    (continuous_test c).measurable.aestronglyMeasurable).trans (model hρ hr hR c)

theorem law_integral (ρ : ℝ) (hr : 0 < r) (hR : 0 < R) (f : Full N S →ᵇ ℝ) :
    (∫ z, f z ∂(law N S ρ hr hR).toMeasure) =
      ∫ z, f (Observe.embed z) ∂Mixture.model N S ρ r R := by
  exact integral_map (Observe.continuous_embed N S).measurable.aemeasurable
    f.continuous.measurable.aestronglyMeasurable

theorem weak_law {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R)
    {μ : α → ProbabilityMeasure (Full N S)}
    (h : ∀ c : Full N S, Tendsto (fun i => ∫ z, test c z ∂(μ i).toMeasure) l
      (𝓝 (Real.exp (-variance ρ r R c / 2) : ℂ))) :
    Tendsto μ l (𝓝 (law N S ρ hr hR)) := by
  refine weak fun c => ?_
  rw [law_test hρ]
  exact h c

theorem readings {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {Ω : α → Type*} [∀ i, MeasurableSpace (Ω i)]
    (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 < R)
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (X : ∀ i, Ω i → Full N S) (hm : ∀ i, Measurable (X i))
    (h : ∀ c : Full N S, Tendsto (fun i => ∫ z, test c (X i z) ∂μ i) l
      (𝓝 (Real.exp (-variance ρ r R c / 2) : ℂ))) (f : Full N S →ᵇ ℝ) :
    Tendsto (fun i => ∫ z, f (X i z) ∂μ i) l
      (𝓝 (∫ z, f (Observe.embed z) ∂Mixture.model N S ρ r R)) := by
  let ν (i : α) := ProbabilityMeasure.map ⟨μ i, inferInstance⟩ (X i)
  have hw : Tendsto ν l (𝓝 (law N S ρ hr hR)) := by
    refine weak_law hρ hr hR fun c => ?_
    exact (h c).congr fun i => (integral_map (hm i).aemeasurable
      (continuous_test c).measurable.aestronglyMeasurable).symm
  rw [← law_integral ρ hr hR]
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw f).congr fun i => ?_
  exact integral_map (hm i).aemeasurable f.continuous.measurable.aestronglyMeasurable

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Characteristic
end
