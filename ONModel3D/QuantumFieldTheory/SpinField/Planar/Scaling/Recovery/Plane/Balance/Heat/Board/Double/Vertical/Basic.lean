module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Layer.Fold

/-! The doubled spin tables give the entire angular layer, and each
end of its transfer contributes one half of the spatial weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Double

open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Classical

variable {X : Type}

def joined (d : Double X) (n : ℕ) : (d.SpinTable n × d.SpinTable n) ≃ (X → Angular.Bits n) :=
  Layer.unfoldPair _ d.side d.rev d.flip d.involutive

variable [Fintype X]

def diagonal (d : Double X) (n : ℕ) (u : d.SpinTable n × d.SpinTable n) : ℝ :=
  (Fintype.card (d.SpinTable n) : ℝ)⁻¹ *
    Kernel.half betaChi (Angular.canonical n) (d.step 0) (d.step 1) (d.joined n u)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Double
end
