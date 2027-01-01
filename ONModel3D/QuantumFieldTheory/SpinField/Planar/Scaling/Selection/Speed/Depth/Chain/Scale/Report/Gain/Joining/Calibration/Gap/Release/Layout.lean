module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Change

/-! Shrink an arbitrary subset of the slots of a layout. The open
margin at every unchanged slot is preserved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release

open Network Network.Flow Finset
open Slot (scale)
open Critical (Spacing)
open Letter.Period.Magnetic
open Initial.Place (Open Align)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u : ℝ} {n : ℕ}
    (L : Placement.Layout F u u n) (d : Fin n → ℕ)
    (hu : 0 ≤ u) (S : Finset (Fin n))

def size (i : Fin n) : Spacing := if i ∈ S then L.scale i * scale F (d i) else L.scale i

theorem size_le (i : Fin n) : (size L d S i).val ≤ (L.scale i).val := by
  unfold size
  split
  · exact mul_le_of_le_one_right (L.scale i).property.le (Slot.scale_le_one F _)
  exact le_refl _

def lower : Placement.Layout F u u n where
  center := L.center
  scale := size L d S
  small i := (size_le L d S i).trans (L.small i)
  period i := by
    obtain ⟨p,hp⟩ := L.period i
    unfold size
    split
    · refine ⟨p + -((F.long*d i:ℕ):ℤ),?_⟩
      rw [spacing_mul,hp,Slot.scale_lattice,zpow_add₀ F.period_pos.ne']
    exact ⟨p,hp⟩
  inside i := (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (size_le L d S i) hu)).trans (L.inside i)
  apart i j hij := (add_le_add (mul_le_mul_of_nonneg_right (size_le L d S i) hu)
    (mul_le_mul_of_nonneg_right (size_le L d S j) hu)).trans (L.apart i j hij)

theorem empty : lower L d hu ∅ = L := by
  have hs : size L d ∅ = L.scale := funext fun i => ite_eq_right (notMem_empty _)
  unfold lower
  cases L
  dsimp only at hs ⊢
  simp only [hs]

theorem align {i : Fin n} (hi : i ∉ S) :
    Align (lower L d hu S) (lower L d hu (insert i S)) i (d i) := by
  refine ⟨rfl,fun j hj => ?_,?_⟩
  · simp only [lower,size,mem_insert,hj,false_or]
  simp only [lower,size,mem_insert,hi,true_or,ite_true,ite_false]

theorem opened {i : Fin n} (hi : i ∉ S) (ho : Open L i) :
    Open (lower L d hu S) i := by
  have he : (lower L d hu S).scale i = L.scale i := ite_eq_right hi
  constructor
  · rw [he]
    exact ho.inside
  intro j hij
  rw [he]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (size_le L d S j) hu)).trans
    (ho.apart j hij)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release
end
