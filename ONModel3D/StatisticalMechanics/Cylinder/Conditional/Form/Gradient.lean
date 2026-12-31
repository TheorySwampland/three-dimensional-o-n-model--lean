module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Definition
import Mathlib.Tactic

/-! Divided first derivative and undivided second rotation.
Only the conditional prediction and its first derivative involve
a one-site sign elimination. -/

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

variable (d : T → T → ℝ) (w : T → ℝ)

def rest (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :=
  total d w i σ ε - 2 * d i i * val i σ ε

def cross (i : T) (σ : T → Spin N) (ε : T → ℤˣ) := bit i ε * rest d w i σ ε

def reduced (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :=
  sample d w σ ε - axis σ i * cross d w i σ ε

variable (β : ℝ) (p : Site →+ T) (h : ℝ) (c : Fin N)

def direct (i : T) (σ : T → Spin N) (ε : T → ℤˣ) :=
  along d c i σ - (σ i).val c * (2 * d i i + response β p h i σ ε * rest d w i σ ε)

def f (σ : T → Spin N) (i : T) :=
  mean (action β p h) σ (direct d w β p h c i σ) - (σ i).val c *
    (cov (action β p h) σ (reduced d w i σ) (weight β p h i σ) +
      cov (action β p h) σ (cross d w i σ) (raw β p h i σ))

def derivative (σ : T → Spin N) (i : T) :=
  mean (action β p h) σ (drift d w c i σ) +
    cov (action β p h) σ (sample d w σ) (score β p h c i σ)

def second (σ : T → Spin N) (i j : T) :=
  (mean (action β p h) σ (dDrift d w c i j σ) +
    cov (action β p h) σ (drift d w c j σ) (score β p h c i σ)) +
  (cov (action β p h) σ (drift d w c i σ) (score β p h c j σ) +
    cov (action β p h) σ (sample d w σ) (dScore β p h c i j σ) +
    third (action β p h) σ (sample d w σ) (score β p h c j σ) (score β p h c i σ))

def D (σ : T → Spin N) (i j : T) :=
  cov (action β p h) σ (bit j) (score β p h c i σ) * derivative d w β p h c σ j +
    mean (action β p h) σ (bit j) * second d w β p h c σ i j

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form
end
