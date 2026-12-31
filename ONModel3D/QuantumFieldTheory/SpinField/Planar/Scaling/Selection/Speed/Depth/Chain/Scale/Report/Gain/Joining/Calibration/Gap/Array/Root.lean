module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array.Join
public import Mathlib.Data.Fintype.EquivFin

/-! Separate the root index from the list of all remaining sites.
The numbering used for the analytic layout is left unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array

open Finset Function
open scoped Classical

variable {J E : Type} [DecidableEq J] {s : Finset J} {k : J}

def label (s : Finset J) (k : J) (a : ↥s ⊕ Unit) : ↥(insert k s) :=
  a.elim (fun j => ⟨j.val,mem_insert_of_mem j.property⟩) (fun _ => ⟨k,mem_insert_self _ _⟩)

theorem bijective (h : k ∉ s) : Function.Bijective (label s k) := by
  constructor
  · rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (Subtype.ext (congrArg (Subtype.val : ↥(insert k s) → J) he))
    · have hx : i.val = k := congrArg Subtype.val he
      exact (h (hx ▸ i.property)).elim
    · have hx : j.val = k := congrArg Subtype.val he.symm
      exact (h (hx ▸ j.property)).elim
    exact congrArg Sum.inr (Subsingleton.elim _ _)
  rintro ⟨i,hi⟩
  rcases mem_insert.mp hi with rfl|hi
  · exact ⟨.inr (),rfl⟩
  exact ⟨.inl ⟨i,hi⟩,rfl⟩

def split (h : k ∉ s) : Fin (insert k s).card ≃ ↥s ⊕ Unit :=
  (insert k s).equivFin.symm.trans (Equiv.ofBijective _ (bijective h)).symm

theorem label_split (h : k ∉ s) (i : Fin (insert k s).card) :
    label s k (split h i) = (insert k s).equivFin.symm i :=
  (Equiv.ofBijective _ (bijective h)).apply_symm_apply _

theorem assemble_split (h : k ∉ s) (X : J → E) (z : E) :
    assemble (split h) (fun j => X j.val) z =
      fun i => update X k z ((insert k s).equivFin.symm i).val := by
  funext i
  rw [← label_split h i,assemble]
  cases split h i with
  | inl j =>
    change X j.val = update X k z j.val
    rw [update_of_ne (show j.val ≠ k from fun e => h (e ▸ j.property))]
  | inr j => change z = update X k z k; rw [update_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Array
end
