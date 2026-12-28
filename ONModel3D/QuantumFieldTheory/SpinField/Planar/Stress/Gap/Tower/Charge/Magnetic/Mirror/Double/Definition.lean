module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Split.Definition

/-! # Opening two tensor slots before taking any spectator limits -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic.Mirror.Double

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial (Index color)

variable {m : ℕ}

/-- The two new magnetic positions precede the old coordinates. -/
def slot (x : Point 2) (t : ℝ) (i : Index) (v : Config 2 m) : Config 2 (m+2) :=
  Multiple.pair t (x,v) i

/-- The new legs carry the same magnetic color. -/
def colors (i : Index) (l : Fin m → Fin 2 ⊕ Tensor) : Fin (m+2) → Fin 2 ⊕ Tensor :=
  Fin.cons (.inl (color i)) (Fin.cons (.inl (color i)) l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic.Mirror.Double
end
