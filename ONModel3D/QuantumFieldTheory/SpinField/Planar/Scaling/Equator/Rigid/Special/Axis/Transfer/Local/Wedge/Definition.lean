module

public import QFTInfra.WightmanAxiom.JointField
public import UniqueCFT.Field.Ordered.Wedge

/-! Strictly ordered real wedge words in the given joint realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open QFTInfra.WightmanAxiom
open UniqueCFT.GNS (WedgeWord)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def wedgeVector (A : JointField 2 E (Fin 2)) {n : ℕ} (l : Fin n → Fin 2)
    (u : WedgeWord n) : E :=
  A.wordVector l (fun i => JointField.complexify (u.f i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
