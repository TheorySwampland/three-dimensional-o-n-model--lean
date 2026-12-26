module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Setup

/-! Each lattice leg contributes one magnetic unit, including when
several labels round to the same site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram

open Scaling.Collision QFTInfra.Foundation

def tag (k : ℕ) (P : Point 2 × Point 2) : Site × Site :=
  (Quad.site k P.1, Quad.site k P.2)

variable (ν : State) (z : UnitFn) (k : ℕ)

theorem g_read (x y : Point 2) :
    g (read ν z k) x y = (z (Sample.step k)).val ^ 2 *
      g (lattice ν) (Quad.site k x) (Quad.site k y) := rfl

theorem f_read (P Q : Point 2 × Point 2) :
    f (read ν z k) P Q = (z (Sample.step k)).val ^ 4 *
      f (lattice ν) (tag k P) (tag k Q) := rfl

theorem j_read (P : Point 2 × Point 2) (s : Point 2) (Q : Point 2 × Point 2) (t : Point 2) :
    j (read ν z k) P s Q t = (z (Sample.step k)).val ^ 6 *
      j (lattice ν) (tag k P) (Quad.site k s) (tag k Q) (Quad.site k t) := rfl

theorem b_read (P Q T U : Point 2 × Point 2) :
    b (read ν z k) P Q T U = (z (Sample.step k)).val ^ 8 *
      b (lattice ν) (tag k P) (tag k Q) (tag k T) (tag k U) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram
end
