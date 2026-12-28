module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Volume

/-!
# Exterior powers for point words

At fixed chain length pass to the continuum after taking the free
volume limit. Each endpoint is bounded in its own radius units, so
the prefactor is independent of the length of the chain.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Endpoint

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open scoped Topology

open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

open Insertion.Radial

theorem rate_of_continuous (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    {C : ℝ} (hc : 0 < C) (he : Wall.ContinuousEstimate C)
    (k : ℕ) (x y : Fin k → Word) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ,
      |(Matrix.of fun i j => pairing K Δ n (x i) (y j)).det| ≤
        D * (C ^ k / Real.sqrt (k.factorial : ℝ)) ^ n := by
  choose A hA hf using fun i => inner_bound hν hS h ht (y i)
  choose B hB hg using fun j => outer_bound hν hS h ht (x j)
  refine ⟨C^k * (∏ i, A i) * (∏ j, B j),
    mul_pos (mul_pos (pow_pos hc _) (Finset.prod_pos fun i _ => hA i))
      (Finset.prod_pos fun j _ => hB j), ?_⟩
  intro n
  let L : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => pairing K Δ n (x i) (y j)
  let M (p : ℕ+) : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun i j => ∫ σ, inner z p (y i) σ * outer z (outerWidth p n) (x j) σ ∂ν.toMeasure
  have hm : Tendsto M atTop (𝓝 L.transpose) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_pairing hν hS h n (x j) (y i)
  have hd : Continuous (fun R : Matrix (Fin k) (Fin k) ℝ => R.det) := continuous_id.matrix_det
  have hlim := ((hd.tendsto _).comp hm).abs
  rw [Matrix.det_transpose] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_all.mpr hf, (grows n).eventually (eventually_all.mpr hg)]
    with p hp hq
  exact determinant_bound hν hc he p n hp hq

theorem estimate_of_continuous (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    {C : ℝ} (hc : 0 < C) (he : Wall.ContinuousEstimate C) : Estimate K Δ :=
  ⟨C, hc, rate_of_continuous hν hS h ht hc he⟩

theorem estimate_of_finite (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    {C : ℝ} (hc : 0 < C) (he : Wall.FiniteEstimate C) : Estimate K Δ := by
  apply estimate_of_continuous hν hS h ht hc
  exact fun p n k hp Ω hΩ F G hf hg => he p n k hp Ω hΩ F G
    (fun i => .of_continuous (hf i)) (fun j => .of_continuous (hg j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Endpoint
end
