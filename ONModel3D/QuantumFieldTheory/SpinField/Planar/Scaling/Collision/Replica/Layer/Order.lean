module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Outside

/-! The radii increase with the index. The factor on a negative leg
decreases in the same order. Only an ordinary two-point row is used
within any given ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open Free (Dose edge)
open Shell (boost)

variable {K : Type} [Fintype K] [LinearOrder K]

structure Ordered (ν : State) (f : K → Dose) (A : ℝ) (B m : K → ℝ) (T η : ℝ) : Prop where
  pos : ∀ j, 0 ≤ f j
  ha : 0 < A
  hb : ∀ j, 0 < B j
  hm : 0 ≤ m
  small : ∀ j, m j ≤ 1/8
  bound : ∑ j, m j ≤ T
  leak : 0 ≤ η
  tiny : η * T * Real.exp (8*T) ≤ 1/4
  total : ∀ j, ∑ i ∈ (f j).support, f j i * A * B j ≤ m j
  row : ∀ j i, f j i ≠ 0 → ∑ x ∈ (f j).support, edge ν i x * f j x ≤ m j
  disjoint : ∀ j k, j ≠ k → ∀ x, f j x ≠ 0 → f k x = 0
  apart : ∀ j k, j ≠ k → ∀ x y, f j x ≠ 0 → f k y ≠ 0 → edge ν x y ≤ A * B k / 4
  order : ∀ j k, j < k → B k ≤ η * B j

open scoped Classical in
def patch (f : K → Dose) (c : K → ℝ) (a : Site → ℝ) (i : Site) :=
  if h : ∃ j, f j i ≠ 0 then c h.choose else a i

def upper (f : K → Dose) (A : ℝ) (m : K → ℝ) (a : Site → ℝ) :=
  patch f (fun j => A * boost m j) a

def lower (f : K → Dose) (B m : K → ℝ) (b : Site → ℝ) :=
  patch f (fun j => B j * boost (K := Kᵒᵈ) m j) b

def rate (T : ℝ) (m : K → ℝ) (j : K) := Real.exp (8*T)^2 * m j

def cap (T : ℝ) := Real.exp (8*T)^2 * T

structure Access (ν : State) (f : K → Dose) (A : ℝ) (B : K → ℝ)
    (a b : Site → ℝ) (P N : Free.Legs) : Prop where
  ha : ∀ i, 0 < a i
  hb : ∀ i, 0 < b i
  left : ∀ i ∈ P, ∀ j, f j i.2 = 0 ∧
    ∀ x, f j x ≠ 0 → edge ν i.2 x ≤ a i.2 * B j / 4
  right : ∀ i ∈ N, ∀ j, f j i.2 = 0 ∧
    ∀ x, f j x ≠ 0 → edge ν i.2 x ≤ b i.2 * A / 4
  plain : ∀ i ∈ P, ∀ j ∈ N, i.1 = j.1 → edge ν i.2 j.2 ≤ a i.2 * b j.2 / 4

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer
end
