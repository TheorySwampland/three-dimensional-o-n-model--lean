module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Definition

/-! Finite lattice graphs with an arbitrary set of previously deleted bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Tube

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist NonGaussian Filter

/-- Coupling retained on the bonds of D in the ambient volume Ω. -/
def coupling (β : ℝ) (Ω : Finset Site) (D : Finset LatticeBond)
    (e : ↥(incidentBonds Ω)) : ℝ :=
  if e.val ∈ D then β else 0

/-- The unnormalized angular weight after the deletion. -/
def weight {Ω : Finset Site} (β : ℝ) (o : ↥Ω) (D : Finset LatticeBond) :
    (↥Ω → Circle) → ℝ :=
  graphWeight (first o) (last o) (coupling β Ω D)

/-- Uniform marginal comparison for a tube covered by at most K n / w boxes
of radius 10 w. All bonds removed in this step have both ends in U. -/
def ThinDeletion : Prop :=
  ∀ c : ℝ, 0 < c → ∀ K : ℕ, ∀ δ : ℝ, 0 < δ →
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, 1 ≤ w → (w : ℝ) ≤ γ * n →
      ∀ (Ω : Finset Site) (o : ↥Ω) (D E : Finset LatticeBond) (U S Z : Finset Site),
        E ⊆ D → D ⊆ XY.Current.internalBonds Ω →
        (∀ e ∈ D \ E, e.1 ∈ U ∧ target e ∈ U) →
        Z.card * w ≤ K * n →
        (∀ x ∈ U, ∃ z ∈ Z, ‖x - z‖ ≤ (10 : ℝ) * w) →
        (∀ x ∈ U, ∀ y ∈ S, c * n ≤ ‖x - y‖) →
        ∀ a : ↥Ω → Circle, marginal (region Ω S) (weight betaChi o D) a ≤
          (1 + δ) * marginal (region Ω S) (weight betaChi o E) a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Tube
end
