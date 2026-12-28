module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Polynomial.Wick

/-! # Labeled magnetic moments with repeated windows -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Signs

open FixedCenter.Large.Wick (matching)

/-- Every list of real coordinates is dominated by the matching
polynomial on its positions. Distinct positions may use the same tag. -/
def WordBound (μ : Channel.State) (A : Finset Tag) (m : Tag → ℝ) (B : Tag → Tag → ℝ) : Prop :=
  ∀ {ι : Type} [DecidableEq ι] (S : Finset ι) (t : ι → Tag) (k : ι → Fin 2),
    (∀ x ∈ S, t x ∈ A) →
      |∫ σ, ∏ x ∈ S, leg (t x) (k x) σ ∂μ.toMeasure| ≤
        matching (fun x => m (t x)) (fun x y => B (t x) (t y)) S

variable {μ : Channel.State} {A A' : Finset Tag} {m : Tag → ℝ} {B : Tag → Tag → ℝ}

theorem WordBound.restrict (h : WordBound μ A m B) (hs : A' ⊆ A) :
    WordBound μ A' m B :=
  fun S t k ht => h S t k fun x hx => hs (ht x hx)

end Signs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
