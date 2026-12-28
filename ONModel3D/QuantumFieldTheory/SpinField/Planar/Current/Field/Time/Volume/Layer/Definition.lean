module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Charge.Split

/-! At one dyadic displacement a weighted set can be charged if
its points have retained their local dipoles. At displacement one
the ordinary estimate admits every point. The second hypothesis
controls the expected mass rejected at each displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer

open MeasureTheory NonGaussian
open Twist.Row.Retain (Arrival)
open Bridge.Chain.Adaptive (axisStep)

variable (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : Arrival) (k : ℕ)

def Single (M γ κ W C : ℝ) (t₀ : ℕ) : Prop :=
  ∀ i t : ℕ, i+t = k → t₀ ≤ t →
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {a : Ω → S.I} {p : Ω → S.I → ℝ},
      Dominated S.graph S.q S.a μ a p → ∀ d : Ω → Site → ℝ,
      (∀ᵐ ω ∂μ, ∀ x ∈ window k, 0 ≤ d ω x ∧ d ω x ≤ 1) →
      (i = 0 ∨ ∀ᵐ ω ∂μ, Pads ν S k i (window k) (p ω) (d ω) (fun x => x + axisStep i)) →
      Paid μ (fun ω => weighted S (window k) (a ω) (p ω) (d ω))
        (W * ((2:ℝ)^k)^3 * ((2:ℝ)^t)^(-γ) * S.row k) →
      Paid μ (fun ω => future S.graph (window k) S.P (a ω) (p ω) (d ω))
        (C * ((2:ℝ)^t)^(-κ) * M * S.row k)

def Bad (γ W : ℝ) (t₀ : ℕ) : Prop :=
  ∀ i t : ℕ, i+t = k → t₀ ≤ t →
    ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {a : Ω → S.I} {p : Ω → S.I → ℝ},
      Dominated S.graph S.q S.a μ a p →
      Paid μ (fun ω => weighted S (window k) (a ω) (p ω) (Chart.bad ν S i (p ω)))
        (W/2 * ((2:ℝ)^k)^3 * ((2:ℝ)^t)^(-γ) * S.row k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer
end
