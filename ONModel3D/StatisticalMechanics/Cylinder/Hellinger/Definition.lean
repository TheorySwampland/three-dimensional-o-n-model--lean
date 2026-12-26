module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Function.L2Space

/-! Weak observations of two normalized amplitudes on varying
probability spaces. The mixed observation retains the factor from
unobserved frequencies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Hellinger

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
  {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]

structure Density (ν : Measure Y) (a b : Y → ℝ) (K : ℝ) : Prop where
  ca : Continuous a
  cb : Continuous b
  pa : ∀ y, 0 < a y
  pb : ∀ y, 0 < b y
  na : (∫ y, a y ^ 2 ∂ν) = 1
  nb : (∫ y, b y ^ 2 ∂ν) = 1
  fourth : Integrable (fun y => a y ^ 4 / b y ^ 2) ν
  bound : (∫ y, a y ^ 4 / b y ^ 2 ∂ν) ≤ K

structure Read (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → Y)
    (u v : ∀ n, Ω n → ℝ) (ν : Measure Y) (a b : Y → ℝ) (q : ℝ) : Prop where
  unit : ∀ᶠ n in atTop, Measurable (u n) ∧ Measurable (v n) ∧
    (∫ x, u n x ^ 2 ∂μ n) = 1 ∧ (∫ x, v n x ^ 2 ∂μ n) = 1
  square : ∀ f : Y →ᵇ ℝ, Tendsto (fun n => ∫ x, f (X n x) * v n x ^ 2 ∂μ n)
    atTop (𝓝 (∫ y, f y * b y ^ 2 ∂ν))
  mixed : ∀ f : Y →ᵇ ℝ, Tendsto (fun n => ∫ x, f (X n x) * (u n x * v n x) ∂μ n)
    atTop (𝓝 (q * ∫ y, f y * (a y * b y) ∂ν))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Hellinger
end
