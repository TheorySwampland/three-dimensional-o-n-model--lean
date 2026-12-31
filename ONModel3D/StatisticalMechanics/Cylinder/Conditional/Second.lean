module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Coordinate
public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.First
import Mathlib.Tactic

/-! Second derivatives along the single-site rotations. The first
site is the one being rotated. Differentiate the load in its form
as the conditional sign mean times the rotation of the prediction,
so that the expressions have no singular denominators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset MeasureTheory
open Sign (axis action)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {N : ℕ+} {β h K : ℝ} {p : Site →+ T} {a : T → T → ℝ}
  {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ]

def dScore (β : ℝ) (p : Site →+ T) (h : ℝ) (c : Fin N) (i j : T)
    (σ : T → Spin N) (ε : T → ℤˣ) :=
  -(diag i j * axis σ j) * (bit j ε * source β p h j σ ε) +
    -(σ j).val c * (bit j ε * -(edge β p j i * (bit i ε * (σ i).val c)))

def dDrift (c : Fin N) (i j : T) (σ : T → Spin N) (ε : T → ℤˣ) :=
  2 * ((-(diag i j * (σ j).val c) * along c σ + axis σ j * axis σ i) -
    ((diag i j * axis σ j) * (bit j ε * total σ ε) +
      (σ j).val c * (bit j ε * -(bit i ε * (σ i).val c)))) / Fintype.card T

def second (β : ℝ) (p : Site →+ T) (h : ℝ) (c : Fin N) (σ : T → Spin N) (i j : T) :=
  (mean (action β p h) σ (dDrift c i j σ) +
    cov (action β p h) σ (drift c j σ) (score β p h c i σ)) +
  (cov (action β p h) σ (drift c i σ) (score β p h c j σ) +
    cov (action β p h) σ (sample σ) (dScore β p h c i j σ) +
    third (action β p h) σ (sample σ) (score β p h c j σ) (score β p h c i σ))

def D (β : ℝ) (p : Site →+ T) (h : ℝ) (c : Fin N) (σ : T → Spin N) (i j : T) :=
  cov (action β p h) σ (bit j) (score β p h c i σ) * derivative β p h c σ j +
    mean (action β p h) σ (bit j) * second β p h c σ i j

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
