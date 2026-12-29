module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Screen

/-! A fixed true record is present throughout the disclosure of the cubes. The complexity test concerns the union after local clipping. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy Filter
open Critical NonGaussian Scaling.Equator.Window
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Ramp (Panel truth truth_union truth_disjoint)
open Recovery.Block.Screen

def Rectangular (T : Finset Site) (r : ℕ) (Z : Finset Site) : Prop :=
  ∀ c ∈ T, ∀ U ⊆ T, ∃ K : Finset (Site × Site), K.card ≤ 343 ∧
    (Z ∪ region U r) ∩ move c (box (2*r)) = K.biUnion rect

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen
end
