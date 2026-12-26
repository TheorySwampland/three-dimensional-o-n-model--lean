module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Window.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Assign

/-! The exterior labels are folded, with uniform assignments to the two
copies. The two inner words stay separate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open QFTInfra.Foundation
open Replica (tags)
open Replica.Probe (assign)
open Replica.Free (Dose)
open Cloud (table joint)

def blend {I : Type} (F : List I → List I → ℝ) (A B C D P N : List I) :=
  (∑ σ, ∑ τ,
    F (A ++ tags true (assign P σ)) (B ++ tags true (assign N τ)) *
    F (C ++ tags false (assign P σ)) (D ++ tags false (assign N τ))) /
      2 ^ (P.length + N.length)

def raw (ν : State) (z : UnitFn) (n : ℕ) (A B C D P N : List Dose) :=
  blend (fun p q => (table ν z n p q).re) A B C D P N

def response (ν : State) (z : UnitFn) (Δ R : ℝ) (A B P N : List (Point 2)) :=
  blend (joint ν z) A B [] [] P N / normal Δ R N.length

def repeated {I : Type} (F : List I → List I → ℝ) (A B C D : List I)
    (x y : I) (m n : ℕ) :=
  (∑ i ∈ Finset.range (m+1), ∑ j ∈ Finset.range (n+1),
    (m.choose i:ℝ) * (n.choose j:ℝ) *
      F (A ++ List.replicate i x) (B ++ List.replicate j y) *
      F (C ++ List.replicate (m-i) x) (D ++ List.replicate (n-j) y)) / 2^(m+n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
end
