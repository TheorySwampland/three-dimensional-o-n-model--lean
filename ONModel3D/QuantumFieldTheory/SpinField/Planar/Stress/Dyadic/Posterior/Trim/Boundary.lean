module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Wall

/-! Near-window comparison before and after conditioning on a true exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open Critical NonGaussian MeasureTheory Mesh.Grid
open QFTInfra.Foundation ProbabilityTheory


open StatisticalMechanics Filter

variable {I : Type} [Fintype I] {Λ : Finset Site} {ν : Law}
    {S : I × Fin 2 → Observable} {V : I → Axis → Fin 2 → Observable}
    {i : I} {b : Axis} {r : ℝ}

theorem wallSample_gap (hν : IsFreeBoundaryState betaChi ν) (Λ : Finset Site)
    (hS : ∀ u, IsBoundedObservable (S u)) (hV : ∀ k a j, IsBoundedObservable (V k a j))
    (i : I) (b : Axis) (hr : 0 < r) :
    (∫ p, |sampledScore ν S V i b p - wallSample Λ S V i b p|
      ∂ν.toMeasure.prod (noise I)) ≤
      r * (∫ p, tvDist (scoreLaw ν S V i b p) (wallLaw Λ S V i b p)
        ∂ν.toMeasure.prod (noise I)) + 2 * speedSq ν V i b / r := by
  rw [two_mul]
  exact (bounded_score_control ν hS hV i b).compare (wall_control hν Λ hS hV i b) hr

/-- Only the prior is replaced. The noise average is taken at the same
configuration on both sides before the absolute value. -/
theorem wallScore_gap (hν : IsFreeBoundaryState betaChi ν) (Λ : Finset Site)
    (hS : ∀ u, IsBoundedObservable (S u)) (hV : ∀ k a j, IsBoundedObservable (V k a j))
    (i : I) (b : Axis) (hr : 0 < r) :
    (∫ σ, |noiseScore ν S V i b σ - wallScore Λ S V i b σ| ∂ν.toMeasure) ≤
      r * (∫ p, tvDist (scoreLaw ν S V i b p) (wallLaw Λ S V i b p)
        ∂ν.toMeasure.prod (noise I)) + 2 * speedSq ν V i b / r := by
  refine le_trans ?_ (wallSample_gap hν Λ hS hV i b hr)
  have hx := (bounded_score_control ν hS hV i b).integrable
  have hy := (wall_control hν Λ hS hV i b).integrable
  have hz : Integrable (fun p => |sampledScore ν S V i b p - wallSample Λ S V i b p|)
      (ν.toMeasure.prod (noise I)) := (hx.sub hy).abs
  rw [integral_prod _ hz]
  refine integral_mono_ae (hx.integral_prod_left.sub hy.integral_prod_left).abs
    hz.integral_prod_left ?_
  filter_upwards [hx.prod_right_ae, hy.prod_right_ae] with σ hσ hg
  change |(∫ ξ, sampledScore ν S V i b (σ, ξ) ∂noise I) -
    (∫ ξ, wallSample Λ S V i b (σ, ξ) ∂noise I)| ≤ _
  rw [← integral_sub hσ hg]
  exact abs_integral_le_integral_abs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
