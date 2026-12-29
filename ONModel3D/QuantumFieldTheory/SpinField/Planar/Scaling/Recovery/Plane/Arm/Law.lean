module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Entropy.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Collar.Lattice

/-! The finite conditional product law in the common bit coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Law


open Critical MeasureTheory UniqueCFT.Entropy
open Scaling.Equator.Loop.Time.Light (Index Patch)
open Scaling.Equator.Loop.Time.Light.Wave (rest)
open Scaling.Equator.Plane (Bit data sample)
open Recovery.Plane.Contact (planePosition)
open scoped Classical

variable {α : Type*} [DecidableEq α] {D : Finset α}

/-- Keep the common record, then draw the two sides independently
with their original conditional laws. Zero-mass fibers contribute zero. -/
def splitWeight (μ : ProbabilityMeasure (α → Bool)) (X Y : Finset α) (w : UniqueCFT.Entropy.Pattern D) : ℝ :=
  UniqueCFT.Entropy.weight μ (rest X w) * UniqueCFT.Entropy.weight μ (rest Y w) / UniqueCFT.Entropy.weight μ (rest (X ∪ Y) w)

theorem splitWeight_nonneg (μ : ProbabilityMeasure (α → Bool)) (X Y : Finset α)
    (w : UniqueCFT.Entropy.Pattern D) : 0 ≤ splitWeight μ X Y w :=
  div_nonneg (mul_nonneg (weight_nonneg ..) (weight_nonneg ..)) (weight_nonneg ..)

theorem splitWeight_symm (μ : ProbabilityMeasure (α → Bool)) (X Y : Finset α)
    (w : UniqueCFT.Entropy.Pattern D) : splitWeight μ X Y w = splitWeight μ Y X w := by
  rw [splitWeight,splitWeight,mul_comm,Finset.union_comm]

abbrev Words (p : Index) := UniqueCFT.Entropy.Pattern (Patch.total p)

/-- At each scale and finite volume simply keep the available digits. -/
def bits (a : ℕ → Spacing) (X : Set ℂ) (p : Index) : Finset Bit :=
  (Patch.total p).filter fun k => planePosition (a p.1) k.1 ∈ X

variable (a : ℕ → Spacing) (X Y : Set ℂ) (p : Index)

theorem mem_bits (k : Bit) :
    k ∈ bits a X p ↔ k ∈ Patch.total p ∧ planePosition (a p.1) k.1 ∈ X :=
  Finset.mem_filter

theorem bits_le : bits a X p ⊆ Patch.total p := Finset.filter_subset _ _

theorem bits_union : bits a (X ∪ Y) p = bits a X p ∪ bits a Y p := by
  ext k
  simp only [mem_bits,Set.mem_union,Finset.mem_union,and_or_left]

theorem bits_disjoint (hd : Disjoint X Y) : Disjoint (bits a X p) (bits a Y p) :=
  Finset.disjoint_left.mpr fun k hx hy =>
    Set.disjoint_left.mp hd ((mem_bits a X p k).mp hx).2 ((mem_bits a Y p k).mp hy).2

abbrev mass (p : Index) (w : Words p) := UniqueCFT.Entropy.weight (data (sample p.2.1)) w

def reference (a : ℕ → Spacing) (X Y : Set ℂ) (p : Index) (w : Words p) : ℝ :=
  splitWeight (data (sample p.2.1)) (bits a X p) (bits a Y p) w

theorem reference_nonneg (w : Words p) : 0 ≤ reference a X Y p w :=
  splitWeight_nonneg _ _ _ _

theorem reference_symm : reference a X Y p = reference a Y X p :=
  funext fun _ => splitWeight_symm _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Law
end
