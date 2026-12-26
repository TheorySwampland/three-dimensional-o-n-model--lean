module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star.Chain

/-! A single positive kernel bounds every graph used in the expansion.
The two orientations use separate weights. On each of the two fields
the bare row can be estimated before summing the vertical chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E]

structure Chain.Bound (g : Graph I E) (r : I → ℝ) (J : I → I → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ J i j
  symm : ∀ i j, J i j = J j i
  step : ∀ i j, J i j ≤ response g 1 i j + ∑ k, response g 1 i k * r k * J k j

structure Screen (g : Graph I E) (v w : I → ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (J : I → I → ℝ) : Prop extends Chain.Bound g (v+w) J where
  base : ∀ i j, response g 1 i j ≤ J i j
  both : ∀ i j, response (double g (v+w) (add_nonneg hv hw)) 1 i j ≤ J i.2 j.2
  triple : ∀ i j, response (Star.star g v w hv hw) 1 i j ≤ J i.2 j.2
  single : ∀ i j, response (double g w hw) 1 i j ≤ J i.2 j.2
  rest : ∀ i j, response (double g v hv) 1 i j ≤ J i.2 j.2

def Chain.Row (g : Graph I E) (r a : I → ℝ) (c : ℝ) : Prop :=
  ∀ i, ∑ j, response g 1 i j * r j * a j ≤ c * a i

structure Chain.Scale (g : Graph I E) (r a b : I → ℝ) : Prop where
  ha : ∀ i, 0 < a i
  hb : ∀ i, 0 < b i
  plus : Chain.Row g r a (1/2)
  minus : Chain.Row g r b (1/2)

/-- A separated pair cannot reach a common shell without one
separated step. The relation may differ for the two orientations. -/
structure Chain.Separated (g : Graph I E) (r a b : I → ℝ) (S : I → I → Prop) : Prop where
  bare : ∀ i j, S i j → response g 1 i j ≤ a i * b j / 4
  split : ∀ i j k, S i j → r k ≠ 0 → S i k ∨ S k j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
end
