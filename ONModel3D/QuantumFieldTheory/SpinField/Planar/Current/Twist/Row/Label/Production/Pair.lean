module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production.MirrorClock

/-! Fix the geometric separation of the exterior component
before choosing either exponent. At each admissible drop the same
loss bound applies to both temperature-band graphs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production

open StatisticalMechanics.PhaseDiagram NonGaussian
open Qualification (amplitude)
open Scaling.Thermal Scaling.Thermal.Length

theorem pair_label (ht : Current.BoundedTwist) :
    ∃ l₀ : ℕ, 4 ≤ l₀ ∧ ∀ ρ : ℝ, 2 ≤ ρ → ρ < 3 → ∀ F : ℝ, 1 ≤ F →
      ∃ L₀ : ℕ, 128 ≤ L₀ ∧ ∀ ξ > (0:ℝ),
      ∃ ε > (0:ℝ), ∃ H : ℕ → ℝ, (∀ d, 0 < H d) ∧
      ∀ l ≥ l₀, ∀ L ≥ L₀, l < L → ∀ (β : Band) (n i j d N B : ℕ),
      10 ≤ d → i+d = j → L*2^j ≤ 2^n → Weak.Peak β n →
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) F (2^i) →
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) F (2^j) →
      relative β (2^j) ≤ ε * relative β (2^i) →
      Remote.PairLabel β ξ (H d) N (2^n) (2^j) l L B := by
  exact pair_of_clocks ht Moment.uniform (wired ht Moment.uniform_copy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Production
