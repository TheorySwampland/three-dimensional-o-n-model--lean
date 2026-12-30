module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Filter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Axis

/-! The rectangular cancellation estimate, uniform in the temperature
whenever the physical scale times the magnetic mass is sufficiently small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip

open Filter UniqueCFT.Entropy
open Equator.Loop.Time
open Lower.Duality (Inside Outside)
open Light.Frequency (displacedSample)
open Surface.Plane (Whole step)
open Length (Band)
open scoped Topology

def FilterEstimate : Prop :=
  ∀ (a b : ℂ) (δ : ℝ), 0 < δ → ∀ H : ℕ, 0 < H →
    ∃ s : ℕ, 0 < s ∧ ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ K : ℝ, 0 < K →
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ r : ℝ in atTop, ∀ β : Band, r * Thermal.m β < η →
        ∀ m L : ℕ, κ*r/2 ≤ (m : ℝ) → (m : ℝ) ≤ κ*r → ⌊r*(s : ℝ)⌋₊ ≤ L →
          ∀ B E : Finset Sweep.Site, Inside a b r B → Outside a b δ r E →
            ∀ T S, Surface.Plane.Edge.Fixed β B K T → Surface.Plane.Edge.Fixed β E K S →
              ∀ p : (ℤ → ℂ) →ₗ[ℂ] ℂ, Light.Slab.Cancellation m H p → ∀ x y : Whole β,
                ‖p (displacedSample (step β) T S x y L)‖ ≤
                  ‖x‖ * (K*K*Real.exp (-(m : ℝ)) * ‖y‖)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip
end
