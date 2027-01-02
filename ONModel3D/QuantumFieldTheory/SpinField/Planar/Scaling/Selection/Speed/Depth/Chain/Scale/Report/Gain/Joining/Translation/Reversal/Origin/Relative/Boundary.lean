module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Relative.Geometry

/-! The collar discarded around a growing component has cardinality linear in the number of affected sites. -/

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

theorem first_card (d : ℕ) (Z : Finset Site) :
    (first d Z).card ≤ Z.card * (box d).card := by
  refine card_biUnion_le.trans ((sum_le_sum fun i _ => near_card d i).trans ?_)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id]

theorem cleared (d : ℕ) (Z W U : Finset Site) :
    W \ unchanged d Z W U ⊆ first d (U ∪ Z) := by
  intro i hi
  obtain ⟨hw,hf⟩ := mem_sdiff.mp hi
  by_contra hn
  refine hf (mem_free.mpr ⟨hw,?_,?_,?_⟩)
  · intro hz
    obtain ⟨j,hj,hi⟩ := mem_biUnion.mp hz
    exact hn (mem_biUnion.mpr ⟨j,mem_union_right _ hj,hi⟩)
  · exact fun hu => hn (mem_biUnion.mpr ⟨i,mem_union_left _ hu,near_self d i⟩)
  exact fun j hj ha => hn (mem_biUnion.mpr ⟨j,mem_union_left _ hj,ha⟩)

theorem cleared_card (d : ℕ) (Z W U : Finset Site) :
    (W \ unchanged d Z W U).card ≤ (U.card + Z.card) * (box d).card :=
  (card_le_card (cleared d Z W U)).trans
    ((first_card ..).trans (Nat.mul_le_mul_right _ (card_union_le _ _)))

theorem clearance (d : ℕ) (Z W U : Finset Site) :
    (W ∪ Z) \ unchanged d Z W U ⊆ first d (U ∪ Z) := by
  intro i hi
  obtain ⟨h,hn⟩ := mem_sdiff.mp hi
  rcases mem_union.mp h with hw|hz
  · exact cleared d Z W U (mem_sdiff.mpr ⟨hw,hn⟩)
  exact mem_biUnion.mpr ⟨i,mem_union_right _ hz,near_self d i⟩

theorem erase_count (d : ℕ) (Z W U : Finset Site) :
    ((W ∪ Z) \ unchanged d Z W U).card ≤ (U.card + Z.card) * (box d).card :=
  (card_le_card (clearance d Z W U)).trans
    ((first_card ..).trans (Nat.mul_le_mul_right _ (card_union_le _ _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar.Interaction.Boundary
end
