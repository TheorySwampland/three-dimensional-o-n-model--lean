module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Layer.Transfer

/-! A rectangular angular layer with open horizontal ends and a periodic
transverse direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column.Layer

open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab
open Heat
open scoped Classical

abbrev Face (n : ℕ) (b : ℕ+) := (Fin 2 × ZMod b.val) → Angular.Bits n

def bind (m b : ℕ+) (p : Fin 2 × ZMod b.val) : Flat.Section m b :=
  (if p.1 = 0 then 0 else -1, p.2)

def weight (n : ℕ) (m b : ℕ+) (x : Flat.Layer n m b) : ℝ :=
  Board.Space.flatWeight n m b x /
    ∏ y : ZMod b.val, Kernel.bond betaChi
      (Angular.canonical n (x (-1, y))) (Angular.canonical n (x (0, y)))

def layer (n : ℕ) (m b : ℕ+) :
    Face n b → Matrix (Flat.Layer n m b) (Flat.Layer n m b) ℝ :=
  Board.Layer.layer (weight n m b) (Board.Layer.legs n)
    (fun x k => Board.Layer.legs n (x ∘ bind m b) k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column.Layer
end
