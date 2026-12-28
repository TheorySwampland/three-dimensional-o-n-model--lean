module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! A rooted exploration may visit a fresh site within eight lattice
steps of the root or a previously visited site. The root itself does
not have to be counted as a visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Animal

open Critical NonGaussian MeasureTheory Filter

inductive Rooted : Site → Finset Site → Prop where
  | empty (o : Site) : Rooted o ∅
  | insert {o v x : Site} {S : Finset Site} (h : Rooted o S)
      (hv : v ∈ insert o S) (hd : ‖x-v‖ ≤ 8) : Rooted o (insert x S)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Animal
end
