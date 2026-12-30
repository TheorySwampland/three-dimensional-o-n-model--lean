module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Square.Block

/-! The conditioned small cube and narrow column are used at fixed
physical distances. Each accuracy has its own mass threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard

open Filter StatisticalMechanics
open UniqueCFT.Entropy
open Equator.Arm.Opening.Guard (Flat Column spot)

def Corner : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (d : ℝ), 0 < d ∧ ∀ᶠ r : ℕ in atTop,
    ∀ β : Length.Band, (r:ℝ)*Thermal.m β ≤ d →
    ∀ (o : Site) (J P Q : Finset Site), Flat J → P ⊆ move o (box r) →
      Disjoint Q (move o (box (m*r))) → information β J P Q ≤ ε

/-- The same after a record that contains all sites of the layer near P
outside the column. -/
def Slit : Prop := ∀ s ε : ℝ, 0 < s → 0 < ε → ∃ w : ℝ, 0 < w ∧ Eventual fun β r =>
  ∀ ω : Circle × ℂ, ω.2 ∈ Sweep.cell → ∀ J P Q : Finset Site, Flat J → Flat P →
    (∀ x ∈ P, spot ω x ∈ Column w r) →
    (∀ x : Site, x 0 = 0 → ∀ y ∈ P, ‖x - y‖ ≤ s*r → x ∈ J ∨ spot ω x ∈ Column w r) →
    (∀ x ∈ P, ∀ y ∈ Q, s*r ≤ ‖x - y‖) → information β J P Q ≤ ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard
end
