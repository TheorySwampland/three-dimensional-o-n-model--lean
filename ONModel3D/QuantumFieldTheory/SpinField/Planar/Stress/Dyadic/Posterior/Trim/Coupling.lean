module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Coupling

/-! Comparison of posterior scores from two reports on one noise coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open Critical NonGaussian MeasureTheory Mesh.Grid
open QFTInfra.Foundation ProbabilityTheory


variable {I J Ω : Type} [Fintype I] [Fintype J] [MeasurableSpace Ω]
    {ρ : ProbabilityMeasure Ω} {ν : Law}
    {S : I × Fin 2 → Observable} {T : J × Fin 2 → Observable}
    {V : I → Axis → Fin 2 → Observable} {W : J → Axis → Fin 2 → Observable}
    {i : I} {j : J} {b : Axis}
    {q : Ω → SpinConfiguration 2 × (I × Fin 2 → ℝ)}
    {q' : Ω → SpinConfiguration 2 × (J × Fin 2 → ℝ)}
    {r : ℝ}

/-- Total second moment of the two velocity components. -/
def speedSq (ν : Law) {I : Type} (V : I → Axis → Fin 2 → Observable) (i : I)
    (b : Axis) : ℝ :=
  ∑ j, ∫ σ, V i b j σ ^ 2 ∂ν.toMeasure

theorem sampledScore_gap
    (hS : ∀ u, IsBoundedObservable (S u)) (hV : ∀ k a u, IsBoundedObservable (V k a u))
    (hT : ∀ u, IsBoundedObservable (T u)) (hW : ∀ k a u, IsBoundedObservable (W k a u))
    (hq : MeasurePreserving q ρ.toMeasure (ν.toMeasure.prod (noise I)))
    (hq' : MeasurePreserving q' ρ.toMeasure (ν.toMeasure.prod (noise J))) (hr : 0 < r) :
    (∫ w, |sampledScore ν S V i b (q w) - sampledScore ν T W j b (q' w)| ∂ρ.toMeasure) ≤
      r * (∫ w, tvDist (scoreLaw ν S V i b (q w)) (scoreLaw ν T W j b (q' w))
        ∂ρ.toMeasure) + (speedSq ν V i b + speedSq ν W j b) / r :=
  ((bounded_score_control ν hS hV i b).comap hq).compare
    ((bounded_score_control ν hT hW j b).comap hq') hr

/-- For a remote window the two noises can be coupled arbitrarily,
provided that their hidden spin configurations agree. -/
theorem noiseScore_gap
    (hS : ∀ u, IsBoundedObservable (S u)) (hV : ∀ k a u, IsBoundedObservable (V k a u))
    (hT : ∀ u, IsBoundedObservable (T u)) (hW : ∀ k a u, IsBoundedObservable (W k a u))
    (hq : MeasurePreserving q ρ.toMeasure (ν.toMeasure.prod (noise I)))
    (hq' : MeasurePreserving q' ρ.toMeasure (ν.toMeasure.prod (noise J)))
    (hsame : ∀ᵐ w ∂ρ.toMeasure, (q w).1 = (q' w).1) (hr : 0 < r) :
    (∫ σ, |noiseScore ν S V i b σ - noiseScore ν T W j b σ| ∂ν.toMeasure) ≤
      r * (∫ w, tvDist (scoreLaw ν S V i b (q w)) (scoreLaw ν T W j b (q' w))
        ∂ρ.toMeasure) + (speedSq ν V i b + speedSq ν W j b) / r :=
  (noiseScore_gap_le_sampled (fun u => (hS u).1) (fun k a u => (hV k a u).1)
    (fun u => (hT u).1) (fun k a u => (hW k a u).1) (fun u => (hV i b u).integrable ν)
    (fun u => (hW j b u).integrable ν) hq hq' hsame).trans
    (sampledScore_gap hS hV hT hW hq hq' hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
