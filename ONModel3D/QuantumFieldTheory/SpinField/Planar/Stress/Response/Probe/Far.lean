module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.MeanAbs

/-! The same centered magnetic test for a long tuple. Isolating one
position gives a fourth-root price in the posterior distance from
the corresponding product law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh Posterior
open Mesh.Root (Trim)
open Chain (MeanAbs)
open Chain.Detector (joint)


variable {I : Type} [Fintype I] {ν : Grid.Law}
    {T : Grid.Table (I ⊕ Fin 2)} {h a B : ℝ} {n : ℕ}

def farPrice (I : Type) [Fintype I] (a B c E : ℝ) : ℝ :=
  Real.sqrt (Trim.meanPrice I I a B E) *
    Real.sqrt (Real.sqrt (mixedPrice a B I) * Real.sqrt (productPrice a B c I))

theorem far_weighted (ht : Bounds ν h a B T) (ha : 0 < a) (hB : 1 ≤ B)
    (i : Fin n → I ⊕ Fin 2) (d : Fin n → Axis) (j : Fin n) (c : ℝ) :
    MeanAbs (joint ν (I ⊕ Fin 2)).toMeasure
      (fun p => unitMixed ν T h i d p * (product T p - c))
      (farPrice (I ⊕ Fin 2) a B c (Trim.distance (normal T h) ν i d j)) := by
  have hf := ht.mixed_square ha hB i d
  have hi := (memLp_two_iff_integrable_sq hf.measurable.aestronglyMeasurable).mpr hf.integrable
  refine ⟨hi.integrable_mul (ht.product_two ha hB c),
    weighted_abs hf (ht.product_square ha hB c) ?_⟩
  exact Trim.far_derivative (T := normal T h) ha hB ht.signal ht.velocity i d j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
