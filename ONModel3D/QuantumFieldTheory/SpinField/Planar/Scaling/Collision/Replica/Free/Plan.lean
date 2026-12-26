module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen

/-! Tests on the free two-point kernel. These involve only a finite
support at each spacing, so that exhaustion preserves every upper
bound on a positive row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

variable (ν : State) (v w : Dose) (a b : Site → ℝ)

def edge (i j : Site) := NonGaussian.twoPoint ν (i-j)

def row (c : ℝ) : Prop :=
  ∀ i, ∑ j ∈ v.support, edge ν i j * v j * a j ≤ c * a i

structure Scale : Prop where
  ha : ∀ i, 0 < a i
  hb : ∀ i, 0 < b i
  plus : row ν v a (1/2)
  minus : row ν v b (1/2)

structure Cost (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  total : ∑ i ∈ v.support, v i * a i * b i ≤ c
  plus : row ν v a c
  minus : row ν v b c

structure Separated (S : Site → Site → Prop) : Prop where
  bare : ∀ i j, S i j → edge ν i j ≤ a i * b j / 4
  split : ∀ i j k, S i j → v k ≠ 0 → S i k ∨ S k j

structure Schedule (L u : ℝ) (S : Site → Site → Prop) : Prop where
  scale : Scale ν (v+w) a b
  outer : Cost ν v a b L
  inner : Cost ν w a b u
  sep : Separated ν (v+w) a b S
  forward : ∀ i j, v i ≠ 0 → w j ≠ 0 → S i j
  backward : ∀ i j, w i ≠ 0 → v j ≠ 0 → S i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
end
