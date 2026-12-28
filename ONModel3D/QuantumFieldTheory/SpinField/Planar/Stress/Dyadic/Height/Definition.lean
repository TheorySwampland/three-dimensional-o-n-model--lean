module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Phase
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # A single stationary layer of private heights

Use the fixed orthogonal frame of the reporting grid. The independent
coordinates are uniform on the unit interval and are multiplied by a
common small amplitude. The uniform offset belongs to the height layer,
separately from the offset of the reporting grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height

open MeasureTheory QFTInfra.Foundation StatisticalMechanics
open Root (embed nearest phase offsetLaw)

abbrev Table := Site → unitInterval

abbrev Label := Point 2 × Table

def uniform : Measure Table := Measure.infinitePi fun _ => volume

instance : IsProbabilityMeasure uniform := by unfold uniform; infer_instance

def law : ProbabilityMeasure Label := ⟨offsetLaw.toMeasure.prod uniform, inferInstance⟩

/-- The squared radius makes the cutoff radial and smooth at the center. -/
def bump : ContDiffBump (0 : ℝ) :=
  ⟨1, 16, by norm_num, by norm_num⟩

def window (x : Point 2) : ℝ := bump (∑ i, (x i)^2)

/-- At most this many windows can contribute at a point. -/
def amplitude : ℝ := ((box 5).card : ℝ)⁻¹

def value (b : Table) (x : Point 2) : ℝ :=
  1 + amplitude * ∑ j ∈ box 5, (b (nearest x + j)).val * window (phase x - embed j)

/-- The centers are spaced 1/k apart in a grid with unit physical spacing.
The private height layer has spacing D in these same units. -/
def point (k : ℕ) (D : ℝ) (i : Site) : Point 2 :=
  ((k : ℝ) * D)⁻¹ • embed i

def level (k : ℕ) (D : ℝ) (ω : Label) (i : Site) : ℝ :=
  value ω.2 (point k D i - ω.1)

def translate (x : Point 2) (ω : Label) : Label :=
  (phase (ω.1 - x), fun j => ω.2 (j - nearest (ω.1 - x)))

def shift (k : ℕ) (D : ℝ) (i : Site) : Label → Label := translate (point k D i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height
end
