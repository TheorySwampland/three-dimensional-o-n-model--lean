module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Moment

/-! One step of the reverse comparison between free cubes. The test is
fixed throughout the iteration and the constants are common to all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Reverse
open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology

variable {β : ℝ}

/-- The reading in the free box of radius `4 * k`. -/
def average (β : ℝ) (k : ℕ) (f : Observable) := ∫ σ, f σ ∂(freeCube β k).toMeasure

theorem average_nonneg {r : ℕ} {f : Observable} (h : Test r f) (k : ℕ) :
    0 ≤ average β k f := integral_nonneg fun σ => (h.range σ).1

theorem average_le_one {r : ℕ} {f : Observable} (h : Test r f) (k : ℕ) :
    average β k f ≤ 1 := by
  refine (integral_mono_of_nonneg (ae_of_all _ fun σ => (h.range σ).1)
    (integrable_const 1) (ae_of_all _ fun σ => (h.range σ).2)).trans_eq ?_
  simp

/-- One step of the nested comparison. The small parameter `m` is the
strip width, `g` the available gap, and `ζ` the gain above first order. -/
def Step (ζ c C : ℝ) (J : ℕ) : Prop :=
  ∀ᶠ r : ℕ in atTop, ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
    ∀ f, Test r f → ∀ H : ℝ, 0 ≤ H →
    (∫ σ, f σ ∂ν.toMeasure) ≤ exp (-H) →
    ∀ k : ℕ, r ≤ 2 * k → k ≤ r →
    ∀ g m : ℕ, 8 * g ≤ r → J ≤ m → J * m ≤ g →
      average β k f ≤ faceCost c C r m H + edgeCost ζ C r g m * average β (k - g) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse
end
