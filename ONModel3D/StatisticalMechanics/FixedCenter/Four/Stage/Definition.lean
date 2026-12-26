module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pressure.Parameter

/-! Predictions and costs at an individual decision in center/sequence.md (3).
The cross term can be charged to all sites entering the stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage

open Moderate Scan Precise
open scoped Classical

variable {N : ℕ+} {a b : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ) (P : Plan T R) (j : Fin R)

def X : Table T R N := fun x ω σ =>
  look hab H (fun τ => (τ (.inr x)).val a) (pre hab H P ω (P.atSite j x) σ) σ

def A : Table T R N := fun x ω σ =>
  look hab H (fun τ => (τ (.inr x)).val a ^ 2 - (τ (.inr x)).val b ^ 2)
    (pre hab H P ω (P.atSite j x) σ) σ

def Z (c : Fin N) : Table T R N := fun x ω σ =>
  look hab H (fun τ => (τ (.inr x)).val b ^ 2 - (τ (.inr x)).val c ^ 2)
    (pre hab H P ω (P.atSite j x) σ) σ +
  2 * look hab H (fun τ => (τ (.inr x)).val c) (pre hab H P ω (P.atSite j x) σ) σ ^ 2

def penalty : Table T R N := fun x ω σ =>
  if accept hab H P ω σ (P.atSite j x) then 1 + X hab H P j x ω σ ^ 2 / A hab H P j x ω σ else 0

def cross (c : Fin N) : Table T R N := fun x ω σ =>
  entrance hab H P j x ω σ * (X hab H P j x ω σ * Z hab H P j c x ω σ)

def pending : Table T R N := fun x ω σ =>
  if enter hab H P ω σ (P.atSite j x) ∧ ¬accept hab H P ω σ (P.atSite j x)
  then X hab H P j x ω σ else 0

def cost (c : Fin N) (h : ℝ) :=
  h / P.p j * avg H P (penalty hab H P j) + avg H P (cross hab H P j c)

def expense (P : Plan T (R+1)) (c : Fin N) (h : ℝ) :=
  (∑ i, cost hab H P i c h) + avg H P (pending hab H P (Fin.last R))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stage
end
