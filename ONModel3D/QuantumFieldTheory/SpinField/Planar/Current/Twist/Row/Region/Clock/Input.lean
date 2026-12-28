module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Clock

/-! Both budgets must hold with the same deleted set and the same
cutoff. The outer enlargement and the separation exponent are
chosen before the entrance radius and the damage allowance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Threshold (Side Cube)
open Scaling.Thermal.Length (X)
open Scaling.Thermal.Length.Weak (ghost reach target level)
open Scaling.Thermal.Length.Weak.Loss (kept)
open Scaling.Thermal.Length.Weak.Choose (collect)
open Current.Field.Time

def Cost (B l L s t : ℕ) (c C : ℝ) (P : Side) : Prop :=
  ∀ o : Cube P, ∀ S : Finset (Cube P), Disjoint S (ball (l*s) o) →
  ∀ q : Cube P → ℝ, Fresh (ball (l*s) o) q → ∀ y ∉ ball (l*s) o,
  ∀ h : ℝ, ∀ hh : 0 ≤ h, ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ f : ℝ,
    0 < f → f ≤ level betaChi s * Real.sqrt u →
    let Q := Scaling.Thermal.Length.Source.table q u
    let W := ghost (graph P) S hh
    let Y := Jump.mean (graph P) q (place o) (box (3*s)) y
    (∀ i ∈ ball (3*s) o, Bridge.response W Q (some i) none ≤ f) →
    ∃ E ⊆ Weak.region s t,
      let D := Stay.gate (Jump.observed (graph P) S hh (place o) Q s)
        (Jump.threshold betaChi c s t) Q (some ∘ place o) s t E
      reach W Q (some y) none (target (position o) 0 s) ≤
        kept W Q (some y) none (target (position o) 0 s) D 0 +
          ENNReal.ofReal (C * ((s:ℝ)/t)^(B+8) * f * Y / level betaChi s^2) ∧
      ∀ n : ℕ, 1 ≤ n → n*(8*t) ≤ s →
        collect (graph P) S hh (position o) y Q s t n L
          (Stay.debit W Q none D (some ∘ place o) s t) ≤
            ENNReal.ofReal (C * ((s:ℝ)/t)^Volume.power * Jump.normal s t * Volume.unit t *
              ((box (3*s)).card * Y))

def Envelope (p C₀ : ℝ) : Prop :=
  ∃ B L₀ : ℕ, 1 ≤ B ∧ 1 ≤ L₀ ∧
  ∀ l ≥ max 4 L₀, ∀ L ≥ 1, ∀ c > (0:ℝ), ∃ C > (0:ℝ), ∃ K₀ ≥ (7:ℝ),
  ∀ i j k : ℕ, i ≤ j → j ≤ k → K₀ ≤ (2:ℝ)^k/2^j →
    (2:ℝ)^i * ((2:ℝ)^k/2^j)^B ≤ (2:ℝ)^k →
    Suffix.relative i ≤ C₀ * Suffix.relative j →
    Charge.Regular (X betaChi) p C₀ (2^i) →
    Charge.Regular (X betaChi) p C₀ (2^j) →
    Charge.Regular (X betaChi) p C₀ (2^k) →
      ∀ᶠ P : Side in atTop, Cost B l L (2^k) (2^j) c C P

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock
end
