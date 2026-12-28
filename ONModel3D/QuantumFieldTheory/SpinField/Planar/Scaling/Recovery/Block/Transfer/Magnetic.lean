module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Transfer.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Transfer.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Transfer.Change

/-! Transfer of conditional mutual information for a mixed true and noisy
record between two laws with common local Gibbs updates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Transfer

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Window
open Ramp Ramp.Budget.Trial
open Ramp.Budget.Trial.Relay.Collar (Dominates)
open scoped ENNReal

variable {ν μ : Channel.State} {U V J W P : Finset Site} {M : ℝ}
    {D : Finset White.Tag} {A : Finset Magnetic.Tag}


open UniqueCFT.Entropy
open LayerBridge.Surface (InRegion)
open Magnetic (nextDensity old labels)

theorem magnetic (X : ℝ) (hM : 0 ≤ M) (hν : InRegion betaChi U ν)
    (hμ : InRegion betaChi U μ) (hv : U ⊆ V) (h : Dominates ν μ V M)
    (hw : W ⊆ U) (hn : neighborhood (U \ W) ⊆ U) (hj : J ⊆ U)
    (hp : P ⊆ U \ (J ∪ W)) (hd : ∀ i ∈ D, i.1 ∈ U) (ha : ∀ k ∈ A, k.2.1 ⊆ U) :
    cmi (Magnetic.H ν X) (old (truth W)) (labels (White.labels J D) A) (old (truth P)) ≤
      M * cmi (Magnetic.H μ X) (old (truth W)) (labels (White.labels J D) A) (old (truth P)) := by
  have hν' := (hν U (Subset.refl U)).window
  have hμ' := (hμ U (Subset.refl U)).window
  obtain ⟨hi,he⟩ := price X hM hν' hμ' hv h hw hj hp hd ha
  have hh : Disjoint W P :=
    disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp (hp hi')).2 (mem_union_right J hi)
  have ht (p) := posterior hν hμ hw hn (show W ⊆ J ∪ W from subset_union_right) hh X D A p
  refine (Change.bound X hν' hμ' hj hw hp hd ha ?_).trans ?_
  · simpa only [ht] using hi
  simpa only [ht] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Transfer
end
