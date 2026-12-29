module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Motion

/-! A determinant of two magnetic variations. The scalar contact
cancels before either magnetic unit is changed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical Selection
open Trace (Motion)
open ConformalFieldTheory.Lattice (insert)

def transport (μ : FieldLaw 2) (q : Motion) (i : Separate.Test) :=
  ConformalFieldTheory.Lattice.insert μ i.l i.f (q.transport ∘ i.f)

def contact (μ : FieldLaw 2) (q : Motion) (i : Separate.Test) :=
  ConformalFieldTheory.Lattice.insert μ i.l i.f (q.mark ∘ i.f)

def determinant (μ : FieldLaw 2) (i j : Separate.Test) :=
  transport μ .special i * contact μ .dilation j -
    transport μ .dilation j * contact μ .special i

theorem subtract_contact (μ : FieldLaw 2) (i j : Separate.Test) (c : ℝ) :
    determinant μ i j =
      (transport μ .special i + c * contact μ .special i) * contact μ .dilation j -
      (transport μ .dilation j + c * contact μ .dilation j) * contact μ .special i := by
  unfold determinant
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
