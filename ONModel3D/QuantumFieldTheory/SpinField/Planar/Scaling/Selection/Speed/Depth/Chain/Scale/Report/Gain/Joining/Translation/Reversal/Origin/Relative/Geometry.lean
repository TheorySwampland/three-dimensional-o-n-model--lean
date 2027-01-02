module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Relative.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Factor.Touch

/-! A lattice collar separates every unchanged exterior site from the affected component and from the original insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar.Interaction.Boundary

open Finset
open Joining.Precision.Partition (free free_disjoint)
open Shield.Frontier.Letter (Attached)
open scoped Classical

variable {N : Site → Finset Site} {X Y Z L A B C D U W : Finset Site} {m n : ℕ}
open Precision.Circuit.Board (RoomFor)
open Stress.Fixed.Construction.Mesh.Root (embed)
variable {d : ℕ} {r u : ℝ}
    (hr : 0 < r) (hd : u+u ≤ r*d) (hz : Disjoint Z W)

def first (d : ℕ) (Z : Finset Site) := Z.biUnion (vicinity d)

def regions (d : ℕ) (Z W : Finset Site) := attachedSets (vicinity d) (first d Z) W

def unchanged (d : ℕ) (Z W U : Finset Site) := free (vicinity d) (first d Z) W U

theorem unchanged_inside (d : ℕ) (Z W U : Finset Site) : unchanged d Z W U ⊆ W :=
  fun _ hi => (mem_free.mp hi).1

include hr hd in
theorem gap (hD : D ⊆ unchanged d Z W U) :
    ∀ i ∈ U ∪ Z, ∀ j ∈ D, u+u ≤ ‖r • embed i - r • embed j‖ := by
  intro i hi j hj
  obtain ⟨_,hz,_,hv⟩ := mem_free.mp (hD hj)
  apply far_enough hr hd
  rcases mem_union.mp hi with hu|hu
  · exact hv i hu
  exact fun h => hz (mem_biUnion.mpr ⟨i,hu,h⟩)

include hr hd in
theorem split_room (hD : D ⊆ unchanged d Z W U) :
    RoomFor r u u u (U ∪ Z) D ((U ∪ D) ∪ Z) :=
  ⟨union_subset_union subset_union_left Subset.rfl,subset_union_right.trans subset_union_left,
    le_rfl,le_rfl,gap hr hd hD⟩

include hr hd in
theorem window (hU : U ⊆ W) :
    RoomFor r u u u (U ∪ Z) (unchanged d Z W U) (W ∪ Z) :=
  ⟨union_subset_union hU Subset.rfl,(unchanged_inside d Z W U).trans subset_union_left,
    le_rfl,le_rfl,gap hr hd Subset.rfl⟩

include hr hd in
theorem gate (hD : D ⊆ unchanged d Z W U) : Gate r u Z (U ∪ D) (U ∪ Z) where
  inside := subset_union_right
  gap i hi j hj := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp hj
    exact gap hr hd hD i hi j ((mem_union.mp h).resolve_left fun hu => h' (mem_union_left _ hu))

include hr hd hz in
theorem active_inside (hD : D ⊆ unchanged d Z W U) (hA : A ⊆ U ∪ D)
    (h : Reached r u Z ((U ∪ D) \ A) A) : A ⊆ U := by
  have h₁ : Gate r u Z ((U ∪ D) \ A ∪ A) (U ∪ Z) := by
    rw [sdiff_union_of_subset hA]
    exact gate hr hd hD
  intro x hx
  rcases mem_union.mp (hA hx) with hu|hu
  · exact hu
  exact (mem_union.mp (h _ h₁ hx)).resolve_right fun hz' =>
    disjoint_left.mp hz hz' ((unchanged_inside d Z W U) (hD hu))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar.Interaction.Boundary
end
