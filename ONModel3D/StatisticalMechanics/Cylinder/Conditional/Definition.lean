module

public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Definition
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Variation
import Mathlib.Tactic

/-! Conditional sign expectations and the summable two-point input to
the conditional derivative estimates of thermal/band.md, equation (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open MeasureTheory
open FixedCenter.Large.Sign (flip unit)

variable {I T : Type} {N : ℕ+}
variable [Fintype I] [DecidableEq I]

def mean (H : (I → Spin N) → ℝ) (σ : I → Spin N) (F : (I → ℤˣ) → ℝ) : ℝ :=
  (∑ ε : I → ℤˣ, F ε * Real.exp (H (flip 0 ε σ))) /
    ∑ ε : I → ℤˣ, Real.exp (H (flip 0 ε σ))

def bit (i : I) (ε : I → ℤˣ) : ℝ := unit (ε i)

def corr (H : (I → Spin N) → ℝ) (σ : I → Spin N) (i j : I) :=
  mean H σ (fun ε => bit i ε * bit j ε) - mean H σ (bit i) * mean H σ (bit j)

def Tail (μ : Measure (I → Spin N)) (H : (I → Spin N) → ℝ) (K : ℝ) : Prop :=
  ∃ a : I → I → ℝ, (∀ i j, 0 ≤ a i j) ∧ (∀ i, ∑ j, a i j ≤ K) ∧
    ∀ i j, (∫ σ, |corr H σ i j| ∂μ) ≤ a i j ^ 8

variable [AddCommGroup T] [Fintype T] [DecidableEq T]

def F (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) :=
  Sign.expectation (Sign.action β p h) Radial.extensive σ

def C (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) (i : T) :=
  mean (Sign.action β p h) σ (fun ε => (Radial.extensive (flip 0 ε σ) - F β p h σ) * bit i ε)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
