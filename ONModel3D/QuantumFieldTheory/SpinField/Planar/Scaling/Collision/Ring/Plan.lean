module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Probe

/-! Geometric conditions on the continuum windows. A single window at
a fixed positive distance from both endpoints can be included. There
is no restriction on the total dose once the single doses are small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open NonGaussian QFTInfra.Foundation
open Replica

structure Profile (Δ C r : ℝ) (D : Zone) : Prop where
  pos : 0 < r
  width : 0 < D.width
  shape : ∀ y ∈ D.region, 0 ≤ D.shape y ∧ D.shape y * factor Δ r ≤ C
  size : factor Δ D.width ≤ C * factor Δ r

def leftUnit (z : UnitFn) (n : ℕ) : ℝ := 32 / spinUnit z n

def rightUnit (z : UnitFn) (Δ : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  leftUnit z n * factor Δ r

structure Within (ν : State) (z : UnitFn) (Δ M : ℝ) (n : ℕ) (r : ℝ)
    (D : Zone) (t : ℝ) : Prop where
  sign : 0 ≤ D.dose z n t ∨ D.dose z n t ≤ 0
  total : ∑ i ∈ |D.dose z n t|.support, |D.dose z n t| i *
    leftUnit z n * rightUnit z Δ n r ≤ M * |t|
  row : ∀ i, |D.dose z n t| i ≠ 0 →
    ∑ x ∈ |D.dose z n t|.support, Free.edge ν i x * |D.dose z n t| x ≤ M * |t|

def Capacity (ν : State) (z : UnitFn) (Δ C M : ℝ) : Prop :=
  0 < M ∧ ∀ {r : ℝ} {D : Zone}, Profile Δ C r D →
    ∀ᶠ n : ℕ in Filter.atTop, ∀ t : ℝ, Within ν z Δ M n r D t

variable {K : Type}

def fields (D : K → Zone) (z : UnitFn) (n : ℕ) (t : K → ℝ) : K → Free.Dose :=
  fun j => (D j).dose z n (t j)

def cost (M : ℝ) (t : K → ℝ) (j : K) : ℝ := M * |t j|

structure Plan [Fintype K] [LinearOrder K] (Δ C M T η : ℝ) (r : K → ℝ)
    (D : K → Zone) (t : K → ℝ) : Prop where
  profile : ∀ j, Profile Δ C (r j) (D j)
  apart : ∀ j k, j ≠ k → ∀ x ∈ (D j).region, ∀ y ∈ (D k).region, r k / 4 ≤ dist x y
  order : ∀ j k, j < k → factor Δ (r k) ≤ η * factor Δ (r j)
  small : ∀ j, cost M t j ≤ 1/8
  bound : ∑ j, cost M t j ≤ T
  leak : 0 ≤ η
  tiny : η * T * Real.exp (8*T) ≤ 1/4

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
end
