module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Strip.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Sample.Displaced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Crossing.Box

/-! Finite angular matrix tests for products and short real-time commutation against any exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open Set Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open Light (Index Patch)
open Light.Plane (rectangle samplePoint step Whole)
open Light.Frequency (displaced displacedSample order)
open NonGaussian (betaChi)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The transfer uses two lattice steps, so the geometric scale is twice its rate. -/
def location (r : ℝ) (x : Sweep.Site) : ℂ := (2*r)⁻¹ • Sweep.embed x

def Inside (a b : ℂ) (r : ℝ) (B : Finset Sweep.Site) : Prop :=
  ∀ x ∈ B, location r x ∈ rectangle a b

/-- The finite exterior support has no upper bound on its diameter. -/
def Outside (a b : ℂ) (δ r : ℝ) (E : Finset Sweep.Site) : Prop :=
  ∀ y ∈ E, ∀ z ∈ rectangle a b, δ ≤ dist (location r y) z

theorem location_eq (t : ℕ → ℝ) (i : ℕ) (x : Sweep.Site) :
    location (Real.exp (t i)/2) x = samplePoint t i x := by
  rw [location,samplePoint,Real.exp_neg,mul_div_cancel₀ _ two_ne_zero]

/-- The even and odd tests for the coincident-time product. -/
def ExteriorEstimate (hν : IsFreeBoundaryState betaChi ν) : Prop :=
  ∀ (a b : ℂ) (δ K : ℝ), 0 < δ → 0 < K →
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ᶠ r : ℝ in atTop,
      ∀ B E : Finset Sweep.Site, Inside a b r B → Outside a b δ r E →
        ∀ T S, Light.Edge.Fixed hν B K T → Light.Edge.Fixed hν E K S → ∀ odd : Bool,
          ‖displaced (step hν) T S odd (order κ r) (Light.Energy.ticks r s)‖ ≤
            K * K * Real.exp (-(order κ r:ℝ))

/-- Interpolate the two time orders at a single fixed heat depth. -/
def Interpolation (hν : IsFreeBoundaryState betaChi ν) (s N : ℕ)
    (h H γ ε : ℝ) (T S : Whole ν →L[ℂ] Whole ν) (x y : Whole ν) : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Crossing.box (-h) h H) ∧
    (∀ z ∈ Crossing.box (-h) h H, ‖f z‖ ≤ Real.exp (ε*(N:ℝ))) ∧
    ∀ j : ℤ, j ≠ 0 → (j.natAbs:ℝ) ≤ h*(N:ℝ) →
      ‖f ((j:ℂ)/N) - displacedSample (step hν) T S x y (s*N) j‖ ≤ Real.exp (-γ*(N:ℝ))

/-- A uniform interpolation test on a positive, possibly very short time interval. -/
def TimedEstimate (hν : IsFreeBoundaryState betaChi ν) : Prop :=
  ∀ (a b : ℂ) (δ : ℝ), 0 < δ →
    ∃ (s : ℕ) (h H γ : ℝ), 0 < s ∧ 0 < h ∧ h ≤ s ∧ 0 < H ∧ 0 < γ ∧
      ∀ K ε : ℝ, 0 < K → 0 < ε → ∀ᶠ r : ℝ in atTop,
      ∀ B E : Finset Sweep.Site, Inside a b r B → Outside a b δ r E →
        ∀ T S, Light.Edge.Fixed hν B K T → Light.Edge.Fixed hν E K S →
          ∀ x y : Whole ν, ‖x‖ ≤ K → ‖y‖ ≤ K →
            Interpolation hν s (⌊r⌋₊+1) h H γ ε T S x y

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
