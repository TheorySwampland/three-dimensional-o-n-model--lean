module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door.Product

/-! Replacing the common normalization by six face normalizations in a
row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Reverse
open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Detect.Door

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : ℕ} {f : Observable}

theorem partialMean_le (hν : Row β ν) (hf : Test r f) (k m : ℕ) :
    partialMean β ν k m f ≤
      ∫ σ, f σ * ∏ p : Fin 3 × Bool, factor β ν (face k m p.1 p.2) σ ∂ν.toMeasure := by
  let D (p : Fin 3 × Bool) := face k m p.1 p.2
  have hd : Pairwise fun i j => Disjoint (D i) (D j) := face_disjoint _ _
  have hp : 0 < ∏ p, mass β ν (D p) := Finset.prod_pos fun _ _ => mass_pos _ _
  have hc : Continuous fun σ => ∏ p, factor β ν (D p) σ :=
    continuous_finsetProd _ fun _ _ => continuous_factor _ _
  refine integral_mono (hf.integrable_mul ν (continuous_factor ν (faces k m)))
    (hf.integrable_mul ν hc) fun σ => ?_
  apply mul_le_mul_of_nonneg_left _ (hf.range σ).1
  change factor β ν (Finset.univ.biUnion D) σ ≤ ∏ p, factor β ν (D p) σ
  simp only [factor, Finset.prod_div_distrib, prod_tilt hd]
  exact div_le_div_of_nonneg_left (tilt_pos _ _).le hp
    (prod_mass_le hν hd Finset.univ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse
end
