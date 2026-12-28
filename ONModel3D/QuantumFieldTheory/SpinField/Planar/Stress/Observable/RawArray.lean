module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable

/-!
# A displacement array before internal and cubic averaging

Every cell is bounded and local. The internal symmetry will be imposed
on the whole array while the displacement indices are permuted.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory Displacement

structure RawArrayBound (ν : Grid.Law) (r : ℕ) (W : Site → Observable) (H : ℝ) : Prop where
  nonneg : 0 ≤ H
  localize : ∀ u ∈ box r, InBox ν r (W u)
  bounded : ∀ u ∈ box r, IsBoundedObservable (W u)
  centered : ∀ u ∈ box r, (∫ σ, W u σ ∂ν.toMeasure) = 0
  flip : ∀ u ∈ box r, ∀ σ, W (-u) (σ ∘ Neg.neg) = W u σ
  free : ∀ u ∈ box r, Integrable (W u) (freeCube r).toMeasure
  mass : (∑ u ∈ box r, ∫ σ, |W u σ| ∂(freeCube r).toMeasure) ≤ H
  sixth : ∀ i, MemLp (first r W i) 6 (freeCube (2*r)).toMeasure
  first_le : ∀ i, lpNorm (first r W i) 6 (freeCube (2*r)).toMeasure ≤ H * r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
