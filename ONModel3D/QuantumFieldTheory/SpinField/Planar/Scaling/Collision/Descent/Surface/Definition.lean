module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Tensor

/-! Two tables with the same right group. Reversing the left group
uses a second table, so no short edge is ever evaluated between two
copies of the same point source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open Stable
open Replica.Free (Dose mirrorDose)

def labels {I : Type} (x y : I) : Bool → I := fun b => if b then x else y

def sideTable (ν : State) (z : UnitFn) (n : ℕ) (x h y g : Dose) : Data Bool :=
  fun p q => Cloud.table ν z n (p.map (labels x g)) (q.map (labels y h))

def front (ν : State) (z : UnitFn) (n : ℕ) (i : Fin 3) (k : ℤ) (x h : Dose) : Data Bool :=
  sideTable ν z n x h (mirrorDose i k x) (mirrorDose i k h)

def back (ν : State) (z : UnitFn) (n : ℕ) (i : Fin 3) (k : ℤ) (x h : Dose) : Data Bool :=
  sideTable ν z n h x (mirrorDose i k x) (mirrorDose i k h)

def error (F : Data Bool) (m n : ℕ) : ℝ :=
  (n:ℝ) * m * (F [false] [false]).re * entry F m (n-1) n (m-1)

structure Parallel (F G : Data Bool) : Prop where
  upper : ∀ m n, entry F m n n m ≤
    entry F m 0 0 m * entry F 0 n n 0 + error F m n
  lower : ∀ m n, entry F m 0 0 m * entry F 0 n n 0 ≤
    entry F m n n m + error G m n

structure Surface (F G : Data Bool) : Prop extends Parallel F G where
  direct : Stable.Result F
  reverse : Stable.Result G
  mirror : ∀ p n, F p n = F n p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
end
