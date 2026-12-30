module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Filter

/-! Both signed tests against a rectangular exterior, uniformly at small
physical mass. The size of the exterior is unrestricted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip

open Filter UniqueCFT.Entropy
open Equator.Loop.Time
open Lower.Duality (Inside Outside)
open Light.Frequency (displaced order)
open Surface.Plane (step)
open Length (Band)
open scoped Topology

def ExteriorEstimate : Prop :=
  ∀ (a b : ℂ) (δ K : ℝ), 0 < δ → 0 < K →
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ κ : ℝ in 𝓝[>] 0,
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ r : ℝ in atTop, ∀ β : Band, r * Thermal.m β < η →
        ∀ B E : Finset Sweep.Site, Inside a b r B → Outside a b δ r E →
          ∀ T S, Surface.Plane.Edge.Fixed β B K T → Surface.Plane.Edge.Fixed β E K S → ∀ odd : Bool,
            ‖displaced (step β) T S odd (order κ r) (Light.Energy.ticks r s)‖ ≤
              K * K * Real.exp (-(order κ r:ℝ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip
end
