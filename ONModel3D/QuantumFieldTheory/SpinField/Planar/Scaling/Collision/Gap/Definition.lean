module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Blend.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Basic

/-! Test the deficit with two folded positive legs of the second
colour and two folded negative legs of the first colour. The only
additional insertion is a single signed shell near one negative leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap

open Cloud (table sum)
open QFTInfra.Foundation
open Replica.Free (Dose Legs)

def edge (ν : State) (z : UnitFn) (n : ℕ) (X Y : Dose) :=
  (table ν z n [X] [Y]).re

def deficit (ν : State) (z : UnitFn) (n : ℕ) (X U V Y : Dose) :=
  edge ν z n X V * edge ν z n U Y + edge ν z n X Y * edge ν z n U V -
    (table ν z n [X,U] [V,Y]).re

def gain (ν : State) (z : UnitFn) (n : ℕ) (X V Y W : Dose) :=
  deficit ν z n X X V W * edge ν z n W Y +
    deficit ν z n X X Y W * edge ν z n W V -
      2 * deficit ν z n X W V Y * edge ν z n X W

def sign (a b : Bool) : ℝ := if a = b then -1 else 1

def terms (F : Legs → Legs → ℝ) (p q v y : Site) :=
  ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool,
    sign a b * F [(a,p),(b,q)] [(c,v),(d,y)]

def test (X V Y : Dose) (F : Legs → Legs → ℝ) :=
  sum X fun p => sum X fun q => sum V fun v => sum Y fun y => terms F p q v y

structure Setting (y v : Point 2) (u α : ℝ) : Prop where
  unit : ‖y‖ = 1
  size : ‖v‖ = u
  pos : 0 < u
  small : u ≤ 1/16
  radius : 0 < α
  thin : α ≤ 1/8

def patch (Δ : ℝ) (v : Point 2) (u α : ℝ) :=
  Ring.shell Δ v (1 : Point 2) (α*u)

def field (ν : State) (z : UnitFn) (v y : Point 2) :=
  2 * Cloud.joint ν z [0] [v] * Cloud.joint ν z [0] [y] - Cloud.joint ν z [0,0] [v,y]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap
end
