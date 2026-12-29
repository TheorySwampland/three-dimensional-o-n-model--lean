module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Field

/-! A common upper estimate tested only on finite real sums of powers
of compactly supported exterior magnetic windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge

open Filter MeasureTheory Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open scoped Topology
open Recovery.Block (Inside)
open Stress.Fixed (IsBoundedObservable)
open Chart (observe)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
    {ι : Type} {l : Filter ι} {j : ι → ℕ}
    {O : Set (Point 2)} {Z : ι → Reading} {k : ℕ} {f : Fin k → SpinTest 2} {C : ℝ}

def powers (h : Realizes ν S p u Q) (j : ι → ℕ) (Z : ι → Reading)
    (f : SpinTest 2) (n : ℕ) (w : ι) : ℝ :=
  ∫ σ, Z w σ * (Window.normalized h (j w) σ f)^n ∂vacuum

def PolynomialBound (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (O : Set (Point 2)) (Z : ι → Reading) (C : ℝ) : Prop :=
  ∀ k : ℕ, ∀ f : Fin k → SpinTest 2, (∀ i, Inside O (f i)) →
    ∀ (a : Fin k → ℝ) (n : Fin k → ℕ), ∀ ε > (0:ℝ), ∀ᶠ w in l,
      (∑ i, a i * powers h j Z (f i) (n i) w)^2 ≤
        C * (∫ ω, (∑ i, a i * (ω (f i))^(n i))^2 ∂Q.toMeasure) + ε

theorem PolynomialBound.moments {U : Ultrafilter ι} (hb : PolynomialBound h U j O Z C) :
    MomentsOn h U j O Z C := by
  intro k f hf
  apply Estimates.limits (U := U)
  intro m a b ε he
  let g := fun i => ∑ r, (b i).1 r • f r
  have hp : ∀ i, Inside O (g i) := fun i => Chart.inside_sum hf _
  have hu := hb m g hp a (fun i => (b i).2) ε he
  simpa only [powers,g,observation,Function.comp_apply,value,Chart.scale_test] using hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Bridge
end
