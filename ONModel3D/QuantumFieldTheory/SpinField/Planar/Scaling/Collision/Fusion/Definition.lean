module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Dyadic

/-! A bounded-ratio specialization of xy-cft/endpoint/fusion.md (3).
The dyadic record for the outer scale may depend on the fixed separation
of the two scales. Its comparison constant is independent of that separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion

open NonGaussian Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

/-- Ordinary magnetic mass divided by the cube of the radius. -/
def A (ν : State) (r : ℕ) : ℝ := boxSum ν r / (r : ℝ) ^ 3

/-- Axial square root of the second harmonic. -/
abbrev B := Qualification.amplitude

/-- The two ordinary records, the outer charge record and the bounded
two-scale ratio in the convention of endpoint/fusion.md. -/
structure Good (ν : State) (C : ℝ) (i j : ℕ) : Prop where
  inner : Charge.Regular (boxSum ν) (5/4) C (2^i)
  outer : Charge.Regular (boxSum ν) (5/4) C (2^j)
  charge : Charge.Regular (B ν) (-(7/4)) C (2^j)
  ratio : A ν (2^j) * NearLeg.width ν (7/4) i ≤ C * (A ν (2^i) * B ν (2^j))

/-- A charge exponent for which three separated visits have an
integrable scale sum. The companion magnetic exponent is 3 − ρ. -/
abbrev Slope := Set.Ioo (1 : ℝ) 2

def Slope.base : Slope := ⟨7/4, by norm_num, by norm_num⟩

structure GoodAt (ρ : Slope) (ν : State) (C : ℝ) (i j : ℕ) : Prop where
  inner : Charge.Regular (boxSum ν) (3-ρ.val) C (2^i)
  outer : Charge.Regular (boxSum ν) (3-ρ.val) C (2^j)
  charge : Charge.Regular (B ν) (-(ρ.val)) C (2^j)
  ratio : A ν (2^j) * NearLeg.width ν (ρ.val) i ≤ C * (A ν (2^i) * B ν (2^j))

theorem Good.at_base {ν : State} {C : ℝ} {i j : ℕ} (h : Good ν C i j) :
    GoodAt Slope.base ν C i j := by
  refine ⟨?_, ?_, h.charge, h.ratio⟩
  · convert h.inner using 1
    norm_num [Slope.base]
  · convert h.outer using 1
    norm_num [Slope.base]

theorem GoodAt.original {ν : State} {C : ℝ} {i j : ℕ} (h : GoodAt Slope.base ν C i j) :
    Good ν C i j := by
  refine ⟨?_, ?_, h.charge, h.ratio⟩
  · convert h.inner using 1
    norm_num [Slope.base]
  · convert h.outer using 1
    norm_num [Slope.base]

/-- The sampled smooth bump before dividing by its integral. -/
structure Window (r : ℕ) (w : Site → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  lower : ∀ x ∈ box (5*r/2), (r : ℝ)⁻¹ ^ 3 ≤ w x
  outside : ∀ x ∉ box (3*r), w x = 0
  upper : ∀ x, w x ≤ (r : ℝ)⁻¹ ^ 3

def smear (r : ℕ) (w : Site → ℝ) (σ : SpinConfiguration 2) : ℂ :=
  ∑ x ∈ box (3*r), (w x : ℂ) * (XY.point (σ x) : ℂ)

/-- The near sum and its image about the plane at coordinate 2R. -/
def M (ν : State) (r R : ℕ) (w : Site → ℝ) : ℝ :=
  (∫ σ, (smear r w σ)^2 *
    starRingEnd ℂ ((smear r w (σ ∘ axisReflection 0 (4 * (R : ℤ))))^2) ∂ν.toMeasure).re

/-- The constant absorbs the bounded factor min(1,q⁻³). -/
def TwoScale (ν : State) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop,
    ∀ j : ℕ, i + 2 ≤ j → Good ν C i j → ∀ w, Window (2^i) w →
      c * A ν (2^j)^2 ≤ M ν (2^i) (2^j) w

def TwoScaleAt (ρ : Slope) (ν : State) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop,
    ∀ j : ℕ, i + 2 ≤ j → GoodAt ρ ν C i j → ∀ w, Window (2^i) w →
      c * A ν (2^j)^2 ≤ M ν (2^i) (2^j) w

def Records (ν : State) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ d : ℕ, 2 ≤ d → ∃ᶠ i : ℕ in atTop, Good ν C i (i+d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion
end
