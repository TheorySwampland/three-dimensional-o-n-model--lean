module

public import ONModel3D.StatisticalMechanics.Cylinder.Local.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Scale

/-! Sequential form of the transverse affinity input. A sequence of
translations is read through all its Fourier phases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Compact

open Filter
open Direction (column north)
open Restriction (H)
open scoped Topology

variable {N : ℕ+} {r : ℕ} {β ρ : ℝ}

def Input (N : ℕ+) (β ρ : ℝ) (r : ℕ) : Prop :=
  ∀ (L : ℕ → ℕ+) (a : ℕ → Rotor.Field N) (h : ℕ → H N) (y : ∀ n, Square (L n))
    (x : Rotor.Field N) (g : H N) (τ : Momentum → ℂ),
    Tendsto L atTop Shape.widths → Tendsto a atTop (𝓝 x) → Tendsto h atTop (𝓝 g) →
    (∀ k, Tendsto (fun n => Fock.translation (y n) k) atTop (𝓝 (τ k))) →
    Tendsto (fun n => (Affinity.I β r (Rotor.turn (L n) (a n) * (h n).val) (y n) : ℂ))
      atTop (𝓝 (Local.factor ρ r x * Fock.partition r τ g))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Compact
end
