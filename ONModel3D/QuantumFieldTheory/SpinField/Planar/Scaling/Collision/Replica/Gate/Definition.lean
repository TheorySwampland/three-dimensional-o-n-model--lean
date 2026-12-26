module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen.List
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Flip

/-! Estimate the first connection from one specified inner group to
the exterior on the first sheet. The second sheet carries the surviving
word. Vertical vertices are counted before their exponential is summed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate

open NonGaussian.Bridge Sector
open Truncate (Table cutP)
open Collision.Group (total)
open Weight (prod)

variable {I E : Type}

def shift (x y : I → ℕ) (F : Table I) : Table I := fun p n s t => F (p+x) (n+y) s t

def fee (d : ℕ) (L : ℝ) := (d.factorial:ℝ) * ((d:ℝ) + L)

def cost (d : ℕ) (L r A B : ℝ) (m l : ℕ) :=
  (l:ℝ) * fee d L * r * A^m * B^(l-1)

def pack (p : List I) := p.map (Prod.mk true)

structure Access (G : I → I → ℝ) (v a b : I → ℝ) (S : I → I → Prop)
    (d : ℕ) (r A B : ℝ) (P N : List (Bool × I)) (X Y : List I) : Prop where
  hr : 0 ≤ r
  hA : 0 ≤ A
  hB : 0 ≤ B
  lenP : P.length + X.length ≤ d
  lenN : N.length + Y.length ≤ d
  allowed : Chain.Allowed v S (P ++ pack X) (N ++ pack Y)
  plus : ∀ i ∈ X, a i ≤ A
  minus : ∀ i ∈ Y, b i ≤ B
  leg : ∀ i ∈ P, i.1 = true → ∀ j ∈ Y, G i.2 j ≤ a i.2 * r
  field : ∀ i, v i ≠ 0 → ∀ j ∈ Y, G i j ≤ a i * r

variable [Fintype I] [Fintype E] [DecidableEq I]

def flux (g : Graph I E) (v : I → ℝ) (x y : I → ℕ) (F : Table I) : Table I :=
  fun p n s t => ∑ j, (y j:ℝ) * cutP g v j (shift x (y - Pi.single j 1) F) p n s t

structure Room (g : Graph I E) (v : I → ℝ) (R : Units I) (d : ℕ) (r A B : ℝ)
    (p n s t x y : I → ℕ) : Prop where
  hr : 0 ≤ r
  hA : 0 ≤ A
  hB : 0 ≤ B
  fits : R.Fits v 0 d (p+x) (n+y) s t
  plus : ∀ i, x i ≠ 0 → R.a i ≤ A
  minus : ∀ i, y i ≠ 0 → R.b i ≤ B
  edge : ∀ i j, p i ≠ 0 ∨ v i ≠ 0 → y j ≠ 0 → response g 1 i j ≤ R.a i * r

def weight (R : Units I) (p n s t x y : I → ℕ) (j : I) :=
  R.value p n s t * prod R.a x * prod R.b (y - Pi.single j 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate
end
