module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Root.Square

/-! Average the accepted local tables in the original spin state.
The detector centering is restored separately for each root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report

open Critical NonGaussian MeasureTheory ProbabilityTheory
open Stress.Fixed Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (MeanAbs)
open Mesh.Chain.Detector (joint)
open Response.Probe (Sample Bounds)

open Mesh.Chain (Jet Potential)

variable {I : Type} [Fintype I] {T : Grid.Table I} {ν : Grid.Law}
    {h a B M : ℝ} {V : Jet} {H : Potential}

theorem average_eq (D : Plan T V H M) (ht : Bounds ν h a B T)
    (hh : 0 < h) (ha : 0 < a) (hB : 1 ≤ B) {X : Observable} (hx : Continuous X) :
    (∫ σ, average ν D σ * (X σ - ∫ τ, X τ ∂ν.toMeasure) ∂ν.toMeasure) =
      ∑ j, (D j).value ν X := by
  let E := ∫ σ, X σ ∂ν.toMeasure
  let Y (p : Sample I) := X p.1 - E
  have hx₂ : MemLp X 2 ν.toMeasure := hx.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hy : MemLp Y 2 (joint ν I).toMeasure :=
    (hx₂.comp_measurePreserving measurePreserving_fst).sub (memLp_const _)
  have hi (j : I) : Integrable (fun p => (D j).read ν p * Y p) (joint ν I).toMeasure :=
    ((D j).two (ht.reroot j) hh ha hB).integrable_mul hy
  have hs : Integrable (fun p => kept ν D p * Y p) (ν.toMeasure.prod (Grid.noise I)) := by
    simp only [kept, Finset.sum_mul]
    exact integrable_finsetSum _ fun j _ => hi j
  have he : (∫ σ, average ν D σ * (X σ - E) ∂ν.toMeasure) =
      ∫ p, kept ν D p * Y p ∂(joint ν I).toMeasure := by
    rw [show (joint ν I).toMeasure = ν.toMeasure.prod (Grid.noise I) from rfl, integral_prod _ hs]
    simp only [average, Y, integral_mul_const]
  rw [he]
  simp only [kept, Finset.sum_mul]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  exact Finset.sum_congr rfl fun j _ => (D j).value_eq (ht.reroot j) hh ha hB hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report
end
