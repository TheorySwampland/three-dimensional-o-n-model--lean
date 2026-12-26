module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Basic

/-! Equal-step complex Gaussian trajectory and its planar polar
coordinates. The first observation has index zero and physical time Δ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar

open Finset MeasureTheory PhaseDiagram
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {Δ : ℝ} {D : ℂ}

/-- Start at one before the first observation. -/
def prev {X : Type} [One X] (z : Fin m → X) (j : Fin m) : X :=
  if h : j.val = 0 then 1 else z ⟨j.val - 1, by omega⟩

def last {X : Type} [One X] (z : Fin m → X) : X :=
  if h : 0 < m then z ⟨m - 1, by omega⟩ else 1

def time (Δ : ℝ) (j : Fin m) : ℝ := (j.val + 1 : ℝ) * Δ

def increment (z : Fin m → ℂ) (j : Fin m) := z j - prev z j

def accum (W : Fin m → ℂ) (j : Fin m) := 1 + ∑ l : Fin m with l ≤ j, W l

def steps (m : ℕ) (Δ : ℝ) (D : ℂ) : Measure (Fin m → ℂ) :=
  Measure.pi fun _ => Normal.gauss Δ ((Δ:ℂ) * D)

def law (m : ℕ) (Δ : ℝ) (D : ℂ) : Measure (Fin m → ℂ) := (steps m Δ D).map accum

def density (Δ : ℝ) (D : ℂ) (z : Fin m → ℂ) : ℝ :=
  ∏ j, Normal.pdf Δ ((Δ:ℂ) * D) (increment z j)

def radii (m : ℕ) : Measure (Fin m → ℝ) := Measure.pi fun _ => Normal.radial

def phase (ω : Fin m → Circle) (j : Fin m) := ∏ l : Fin m with l ≤ j, ω l

def points (T : Fin m → ℝ) (ω : Fin m → Circle) (j : Fin m) : ℂ :=
  (T j : ℂ) * phase ω j

def rate (Δ : ℝ) (T : Fin m → ℝ) (j : Fin m) := T j * prev T j / Δ

def base (Δ : ℝ) (T : Fin m → ℝ) : ℝ :=
  ∏ j, (2 * Real.pi * Δ)⁻¹ * Real.exp (-(T j ^ 2 + prev T j ^ 2) / (2 * Δ))

def weight (Δ : ℝ) (T : Fin m → ℝ) (ω : Fin m → Circle) : ℝ :=
  ∏ j, Real.exp (rate Δ T j * XY.re (ω j))

def tilt (s : ℝ) (D Z : ℂ) := Real.exp (((Z - 1) * conj D).re - s * ‖D‖^2 / 2)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar
end
