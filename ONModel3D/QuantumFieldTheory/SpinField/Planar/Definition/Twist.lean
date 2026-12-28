module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.BondCurrent

/-!
# Two orientations of the near-critical XY current

The curvature hypothesis is measured in finite cylinders at the free
susceptibility threshold. The two-point functions use the infinite
free state, with an inverse temperature that may vary along the sequence.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current

open NonGaussian Filter MeasureTheory
open scoped Topology

/-- The time interval is [-R,R] and both transverse intervals are [-4R,4R]. -/
def standardCylinder (R : ℕ) : Finset Site :=
  (box (4 * R)).filter fun x => |x 0| ≤ (R : ℤ)

/-- Sum one spin component on the specified time slice of the cylinder. -/
def faceSum (R : ℕ) (t : ℤ) (j : Fin 2) (η : Pattern 2 (standardCylinder R)) : ℝ :=
  ∑ x : ↥(standardCylinder R), if x.val 0 = t then (η x).val j else 0

/-- Both ends have aligned fields of strength βχ. The lateral walls
are free. The curvature of the relative twist is the transverse
cross moment of the two end sums, multiplied by βχ². -/
def standardCurvature (R : ℕ) : ℝ :=
  let E := finiteExpectation (N := 2) betaChi (standardCylinder R) 0
  let w := fun η => Real.exp (betaChi * (faceSum R R 0 η + faceSum R (-(R : ℤ)) 0 η))
  betaChi ^ 2 * E (fun η => w η * faceSum R R 1 η * faceSum R (-(R : ℤ)) 1 η) / E w

/-- A single bound at all positive integer radii. -/
def BoundedTwist : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R → standardCurvature R ≤ C

/-- At a separation along t take the negative normal pair if i = t,
and the positive tangential pair otherwise. -/
def signedPair (ν : ProbabilityMeasure (SpinConfiguration 2)) (β : ℝ)
    (t i : Fin 3) (n : ℕ) : ℝ :=
  let L := bondPair ν β i (Pi.single t (n : ℤ))
  if i = t then -L else L

/-- The massless case has infinite correlation length. -/
def effectiveDistance (n : ℕ) (m : ℝ) : ℝ :=
  if m = 0 then n else min (n : ℝ) m⁻¹

/-- Convergence at strictly positive physical separations, independent of
the integer rounding used for the two insertions. -/
def HasCurrentProfile (R β : ℕ → ℝ) (ν : ℕ → ProbabilityMeasure (SpinConfiguration 2))
    (t i : Fin 3) (F : ℝ → ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → ∀ n : ℕ → ℕ,
    Tendsto (fun j => (n j : ℝ) / R j) atTop (𝓝 u) →
    Tendsto (fun j => (R j) ^ 4 * signedPair (ν j) (β j) t i (n j)) atTop (𝓝 (F u))

/-- A positive Laplace measure with lower endpoint b. Every right
neighborhood of b has positive mass, with no requirement of an atom. -/
def HasSpectralEdge (F : ℝ → ℝ) (b : ℝ) : Prop :=
  ∃ σ : Measure ℝ, σ (Set.Iio b) = 0 ∧ (∀ d : ℝ, b < d → 0 < σ (Set.Ico b d)) ∧
    ∀ u : ℝ, 0 < u → Integrable (fun E => Real.exp (-u * E)) σ ∧
      F u = ∫ E, Real.exp (-u * E) ∂σ

/-- At every distance in a selected dyadic interval both orientations
obey the same inverse fourth-power lower bound. The dot-product box sum
also increases by a fixed factor across the interval. -/
def currentScales (ν : ProbabilityMeasure (SpinConfiguration 2)) (c : ℝ) : Set ℕ :=
  {j | let R := (2 : ℕ) ^ j
       (1 + c) * boxSum ν R ≤ boxSum ν (2 * R) ∧
       ∀ n ∈ Finset.Icc R (2 * R), ∀ t i : Fin 3,
         c ≤ (n : ℝ) ^ 4 * signedPair ν betaChi t i n}

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current
end
