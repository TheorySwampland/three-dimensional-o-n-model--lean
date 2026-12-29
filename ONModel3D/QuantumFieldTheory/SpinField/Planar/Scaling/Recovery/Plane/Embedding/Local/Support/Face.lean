module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sides
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Frame
import Mathlib.Tactic.Tauto

/-! Cutting the full time-zero plane by a lattice box gives the same
inside record as the finite angle layer, together with its exterior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding.Local

open Set StatisticalMechanics Scaling
open Equator
open Equator.Contact.Outer.Entry (seen_eq_information)
open Equator.Contact.Outer.Entry.Reveal (seen)
open Equator.Arm.Opening.Guard (flat_mem place_box lift)

theorem flat_layer (m : ℕ) : (Prior.flat (Equator.Plane.layer m) : Set Site) =
    (box m : Set Site) ∩ Stiffness.Markov.level 0 0 := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := flat_mem.mp hx
    exact ⟨place_box.mpr hi,rfl⟩
  rintro ⟨hx,hface⟩
  have h := lift (show x 0 = 0 from hface)
  exact flat_mem.mpr ⟨_,place_box.mp (h.symm ▸ hx),h⟩

theorem seen_layer (m : ℕ) : seen (Equator.Plane.layer m) =
    Cell.information (Prior.flat (Equator.Plane.layer m) : Set Site) := by
  rw [seen_eq_information,← Finset.coe_image]
  rfl

theorem face_split (m : ℕ) :
    (Prior.flat (Equator.Plane.layer m) : Set Site) ∪ (Stiffness.Markov.level 0 0 \ (box m : Set Site)) =
      Stiffness.Markov.level 0 0 := by
  rw [flat_layer]
  ext x
  simp only [mem_union,mem_inter_iff,mem_sdiff]
  tauto

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding.Local
end
