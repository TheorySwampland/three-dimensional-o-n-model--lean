module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Thread.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Path.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Light.Duality.Column.Definition

/-! The time pattern on the full board and its column labels on either face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Thread

open Recovery.Plane.Balance.Heat.Board.Pillow (Active)
open Recovery.Plane.Balance.Heat.Board.Space (Label)

def pattern {P I : Type} {l b : ℕ} (k : ℕ) (e : P × P ≃ (Fin b → I))
    (h : l = (k+b+k+1)+(k+b+k+1)+((k+b+k+1)+(k+b+k+1)))
    (x y : Four (P × P)) : Fin l → Option (I × I) :=
  let f (u v : P × P) := stamps k (e (u.1,v.1)) (e (u.2,v.2))
  Quarter.masks h none (f x.1.1 y.1.1) (f x.1.2 y.1.2) (f x.2.1 y.2.1) (f x.2.2 y.2.2)

def label (d : ℕ+) (b k n : ℕ) {l : ℕ}
    (h : l = (k+b+k+1)+(k+b+k+1)+((k+b+k+1)+(k+b+k+1)))
    (x : Four (Active d b n × Active d b n)) : Label n l d :=
  fun i =>
    let f (u : Active d b n × Active d b n) :=
      stamps k (fun t => u.1 t i) (fun t => u.2 t i)
    Quarter.masks h none (f x.1.1) (f x.1.2) (f x.2.1) (f x.2.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Thread
end
