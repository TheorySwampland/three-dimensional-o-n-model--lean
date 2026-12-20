module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Coordinates for the three-dimensional Newton kernel. Sphere integrals
use the angular measure of Lebesgue measure, without normalization.
The pole is first fixed at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Newton

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := ↥(Metric.sphere (0 : Space) 1)

def axis (i : Fin 3) : Space := EuclideanSpace.single i 1

def slope (u : Space → ℝ) (i : Fin 3) (x : Space) : ℝ := fderiv ℝ u x (axis i)

def divField (F : Fin 3 → Space → ℝ) (x : Space) : ℝ :=
  ∑ i, slope (F i) i x

def laplacian (u : Space → ℝ) : Space → ℝ := divField (slope u)

def angular (u : Space → ℝ) (r : ℝ) : ℝ :=
  ∫ ω : Sphere, u (r • (ω : Space)) ∂(volume : Measure Space).toSphere

def ballIntegral (u : Space → ℝ) (r : ℝ) : ℝ :=
  ∫ x in Metric.ball (0 : Space) r, u x

def kernel (x : Space) : ℝ := (4 * Real.pi * ‖x‖)⁻¹

theorem norm_coe (ω : Sphere) : ‖(ω : Space)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp ω.property

end Newton

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
