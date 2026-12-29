module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.SlitData
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Box

/-! Local separation at a given placement of the plane lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

namespace Region

open UniqueCFT.Entropy.Partition

def Bound (q s R c : ℝ) (o : ℂ) (ω : Circle × ℂ) (X : Finset Sweep.Site) (n : ℕ) : Prop :=
  ∀ A B Y : Finset Sweep.Site, A ⊆ X → B ⊆ Plane.layer n → Y ⊆ Plane.layer n →
    Disjoint A Y → Disjoint B Y →
    (∀ i ∈ A, ‖position ω i-o‖ ≤ 100*R) →
    (∀ i ∈ A, ∀ j ∈ B, gap q s/1000 ≤ ‖position ω i-position ω j‖) →
    info (Plane.record n) Y A B ≤ c*(R/s)^2

end Region

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim
end
