module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Edge.Definition

/-! The two orientations of the neutral-group comparison on lists.
Crossings count labels with multiplicity, including coincident ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word

open Removal Stable

variable {I : Type}

def loss (F : Data I) (p n a b : List I) : ℝ :=
  mark (fun i m => mark (fun j l => (F [i] [j]).re * (F (m ++ a) (n ++ l)).re) b) p

structure Bound (F : Data I) (p n a b : List I) : Prop where
  upper : (F (p ++ a) (n ++ b)).re ≤ (F p n).re * (F a b).re + loss F p n a b
  lower : (F p n).re * (F a b).re ≤ (F (p ++ a) (n ++ b)).re + loss F p n b a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word
end
