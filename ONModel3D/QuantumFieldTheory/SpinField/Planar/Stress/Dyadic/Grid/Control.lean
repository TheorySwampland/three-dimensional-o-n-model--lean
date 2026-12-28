module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Isotropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Free
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
public import Mathlib.Analysis.Convex.Integral

/-!
# Local estimates under the two spin laws

The free cube can be any larger cube. Its exterior filling need never
be rotated because every signal is supported inside the prescribed box.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

abbrev Law := ProbabilityMeasure (SpinConfiguration 2)

/-- The law generating the signal may differ from the law in its score. -/
def Input (ν : Law) (r : ℕ) (μ : Law) : Prop :=
  μ = ν ∨ ∃ k, r ≤ k ∧ μ = freeCube k

/-- Uniform quadratic control before averaging over the cubic group. -/
structure Controlled (ν : Law) (r : ℕ) (B : ℝ) (X : Observable) : Prop where
  nonneg : 0 ≤ B
  bounded : IsBoundedObservable X
  support : DependsOn X (box r : Set Site)
  moment : ∀ μ, Input ν r μ → (∫ σ, (X σ) ^ 2 ∂μ.toMeasure) ≤ B ^ 2

variable {ν μ : Law} {r : ℕ} {B C : ℝ} {X Y : Observable}

theorem Input.cubic (hμ : Input ν r μ) (hν : IsFreeBoundaryState betaChi ν) :
    HasCubicSymmetry μ := by
  rcases hμ with rfl | ⟨k, _, rfl⟩
  · exact (Threshold.reflected hν).1.cubic
  · exact freeCube_cubic k

theorem Input.average (hμ : Input ν r μ) (hν : IsFreeBoundaryState betaChi ν)
    (hX : IsBoundedObservable X) (hdep : DependsOn X (box r : Set Site)) :
    (∫ σ, internalAverage X σ ∂μ.toMeasure) = ∫ σ, X σ ∂μ.toMeasure := by
  rcases hμ with rfl | ⟨k, hk, rfl⟩
  · have he (g : SpinGroup 2) : (∫ σ, X (rotateConfig (spinAction g) σ) ∂μ.toMeasure) =
        ∫ σ, X σ ∂μ.toMeasure := by
      have hp := (Threshold.reflected hν).2.1 (spinAction g)
      have hi := integral_map hp.aemeasurable hX.1.aestronglyMeasurable
      rw [hp.map_eq] at hi
      exact hi.symm
    rw [integral_internalAverage hX]
    simp only [he, integral_const, probReal_univ, one_smul]
  · exact integral_freeCube_internalAverage hX (dependsOn_box_mono hk hdep)

theorem sq_average_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P)
    (h₂ : Integrable (fun ω => (f ω) ^ 2) P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂P := by
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs 2).trans ?_
  have h₂' : Integrable ((fun x : ℝ => x ^ 2) ∘ (fun ω => |f ω|)) P := by
    simpa only [Function.comp_def, sq_abs] using! h₂
  simpa only [sq_abs] using (convexOn_pow (𝕜 := ℝ) 2).map_integral_le
    (continuous_pow 2).continuousOn isClosed_Ici
    (.of_forall fun _ => abs_nonneg _) hf.abs h₂'

theorem bounded_sq (h : IsBoundedObservable X) :
    IsBoundedObservable (fun σ => (X σ) ^ 2) := by
  simpa only [sq] using h.mul h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
