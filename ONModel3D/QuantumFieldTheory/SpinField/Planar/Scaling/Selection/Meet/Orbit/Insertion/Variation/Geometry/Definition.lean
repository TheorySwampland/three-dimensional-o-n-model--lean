module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion

/-! The belt leaves one unit of the shell scale for translation, on
both sides of the cut between the two families of indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation

open StatisticalMechanics
open Recovery.Layer.Band.Tree (combine)

def slots (d : ℕ) := 4*d+6

def belt (r d n : ℕ) :=
  box (combine ((6*(d+1)+2)*Geometry.scale (slots d) n) r)

def slotIndex (d a : ℕ) (ha : a ≤ d+1) : Fin (d+1) ↪ Fin (slots d+1) where
  toFun i := ⟨a + i.val, by unfold slots; omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have h' : a + i.val = a + j.val := congrArg Fin.val h
    exact Nat.add_left_cancel h'

def early (d : ℕ) := Finset.univ.map (slotIndex d 0 (Nat.zero_le _))

def late (d : ℕ) := Finset.univ.map (slotIndex d (d+1) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion.Variation
end
