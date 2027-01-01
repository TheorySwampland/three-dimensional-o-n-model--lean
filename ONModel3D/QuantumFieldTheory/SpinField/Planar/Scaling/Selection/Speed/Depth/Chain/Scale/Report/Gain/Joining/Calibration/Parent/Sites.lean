module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array.Change

/-! Enumerate the unoccupied sites of a singleton packet inside
the desired finite set of child digits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Finset Network Network.Flow Acceleration
open Letter.Period.Magnetic.Packing (Grid)
open Register (Packet support)
open Cluster (child)
open Stress.Fixed.Construction.Mesh.Root
open scoped Classical

variable {m : ℕ} (z : Site) (S : Finset (Grid m)) (i : Grid m)

theorem injective : Function.Injective (address (m := m) z) :=
  fun _ _ he => Subtype.ext (add_left_cancel he)

def free := (S.erase i).image (address z)

theorem occupied : Register.support (child z i) = {address z i} := by
  rw [Register.support,child,singleton_biUnion]
  rfl

theorem mem_free (j : Grid m) : address z j ∈ free z S i ↔ j ≠ i ∧ j ∈ S := by
  rw [free,mem_image]
  constructor
  · rintro ⟨k,hk,he⟩
    exact (injective z he) ▸ mem_erase.mp hk
  exact fun h => ⟨j,mem_erase.mpr h,rfl⟩

theorem disjoint : Disjoint (Register.support (child z i)) (free z S i) := by
  rw [occupied,disjoint_singleton_left,mem_free]
  simp

theorem covers : Precision.Raise.Covered m {z} (free z S i) := by
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact ⟨z,mem_singleton_self _,Block.mem_tile.mpr ((Bundle.lattice m).same j z)⟩

def number (j : Grid m) (hj : j ≠ i) (hs : j ∈ S) : Fin (free z S i).card :=
  (free z S i).equivFin ⟨address z j,(mem_free z S i j).mpr ⟨hj,hs⟩⟩

theorem at_number (j : Grid m) (hj : j ≠ i) (hs : j ∈ S) :
    ((free z S i).equivFin.symm (number z S i j hj hs)).val = address z j := by
  rw [number,Equiv.symm_apply_apply]

theorem represented (k : Fin (free z S i).card) :
    ∃ j : Grid m, j ≠ i ∧ j ∈ S ∧ address z j = ((free z S i).equivFin.symm k).val := by
  obtain ⟨j,hj,he⟩ := mem_image.mp ((free z S i).equivFin.symm k).property
  exact ⟨j,(mem_erase.mp hj).1,(mem_erase.mp hj).2,he⟩

def digit (k : Fin (free z S i).card) : ↥S :=
  ⟨(represented z S i k).choose,(represented z S i k).choose_spec.2.1⟩

theorem digit_ne (k : Fin (free z S i).card) : (digit z S i k).val ≠ i :=
  (represented z S i k).choose_spec.1

theorem digit_address (k : Fin (free z S i).card) :
    address z (digit z S i k).val = ((free z S i).equivFin.symm k).val :=
  (represented z S i k).choose_spec.2.2

theorem digit_number (j : Grid m) (hj : j ≠ i) (hs : j ∈ S) :
    digit z S i (number z S i j hj hs) = ⟨j,hs⟩ :=
  Subtype.ext (injective z ((digit_address _ _ _ _).trans (at_number z S i j hj hs)))

theorem number_digit (k : Fin (free z S i).card) :
    number z S i (digit z S i k).val (digit_ne _ _ _ _) (digit z S i k).property = k :=
  (free z S i).equivFin.symm.injective (Subtype.ext
    ((at_number _ _ _ _ _ _).trans (digit_address _ _ _ _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
