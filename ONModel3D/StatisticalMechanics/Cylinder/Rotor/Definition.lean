module

public import ONModel3D.StatisticalMechanics.Cylinder.Casimir.Plane
public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Group
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Data.Finset.Sort

/-! Ordered representatives for the transverse Gaussian average
in doubling/oscillator.md (9). Each coordinate rotates the zeroth
axis at unit speed before rescaling by the square root of the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r : ℕ} {ρ c C B ε : ℝ}

abbrev Axis (N : ℕ+) := {j : Fin N // 0 < j}
abbrev Field (N : ℕ+) := Axis N → ℝ

def order (N : ℕ+) : List (Axis N) := univ.sort (· ≤ ·)

def turn (L : ℕ+) (a : Field N) : GroupO N :=
  ((order N).map fun j => Casimir.rot j.property.ne (a j / Real.sqrt L.val)).prod

def law (N : ℕ+) (r : ℕ) (ρ : ℝ) : Measure (Field N) :=
  Measure.pi fun _ : Axis N => gaussianReal 0 ((r:ℝ)/ρ).toNNReal

instance probability_law (N : ℕ+) (r : ℕ) (ρ : ℝ) : IsProbabilityMeasure (law N r ρ) := by
  unfold law
  infer_instance

theorem order_nodup (N : ℕ+) : (order N).Nodup := Finset.sort_nodup _ _

theorem order_mem (j : Axis N) : j ∈ order N := by simp [order]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor
end
