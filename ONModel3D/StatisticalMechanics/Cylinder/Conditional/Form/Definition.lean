module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Second
public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Rotation
import Mathlib.Tactic

/-! A symmetric quadratic form of the spins and a deterministic
linear reading along the hidden axis. Both are extensive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form

open Finset MeasureTheory
open Sign (axis action)
open FixedCenter.Large.Sign (flip Blind)
open scoped InnerProductSpace

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h K : ℝ} {p : Site →+ T} {c : Fin N}
    {d : T → T → ℝ} {w : T → ℝ} {a : T → T → ℝ}
    {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ]

structure Regular (d : T → T → ℝ) (w : T → ℝ) : Prop where
  symm : ∀ i j, d i j = d j i
  row : ∀ i, ∑ j, |d i j| ≤ 1
  linear : ∀ i, |w i| ≤ 1

variable (d : T → T → ℝ) (w : T → ℝ)

def value (σ : T → Spin N) :=
  (∑ i, ∑ j, d i j * ⟪(σ i).val, (σ j).val⟫_ℝ) + ∑ i, w i * axis σ i

def G (c : Fin N) (i : T) (σ : T → Spin N) :=
  (∑ j, 2 * d i j * Blocks.bond axis c i j σ) - w i * (σ i).val c

def sample (σ : T → Spin N) (ε : T → ℤˣ) := value d w (flip 0 ε σ)

def F (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) :=
  Sign.expectation (action β p h) (value d w) σ

def residual (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) :=
  value d w σ - F d w β p h σ

def C (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) (i : T) :=
  cov (action β p h) σ (sample d w σ) (bit i)

def A (β : ℝ) (p : Site →+ T) (h : ℝ) (σ : T → Spin N) (i : T) :=
  Sign.expectation (action β p h) (fun s => residual d w β p h s * axis s i) σ

def along (c : Fin N) (i : T) (σ : T → Spin N) := ∑ j, 2 * d i j * (σ j).val c

def total (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :=
  (∑ j, 2 * d i j * val j σ ε) + w i

def drift (c : Fin N) (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :=
  axis σ i * along d c i σ - (σ i).val c * (bit i ε * total d w i σ ε)

def dDrift (c : Fin N) (i j : T) (σ : T → Spin N) (ε : T → ℤˣ) :=
  (-(diag i j * (σ j).val c) * along d c j σ + axis σ j * (2 * d j i * axis σ i)) -
  (diag i j * axis σ j * (bit j ε * total d w j σ ε) +
    (σ j).val c * (bit j ε * -(2 * d j i * (bit i ε * (σ i).val c))))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form
end
