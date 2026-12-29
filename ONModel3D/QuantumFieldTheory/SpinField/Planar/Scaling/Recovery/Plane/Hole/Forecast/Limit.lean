module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Forecast.Cut

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Forecast

open Filter MeasureTheory Finset UniqueCFT.Entropy Assembly Project
open Scaling.Equator.Loop.Time.Light.Wave (rest full)
open scoped Topology ComplexInnerProductSpace

variable {J : Type*} {α ι : Type} [DecidableEq α] [DecidableEq ι] {D : J → Finset α}
    (μ : J → ProbabilityMeasure (α → Bool)) (c : ∀ j, Cut ι (D j))
    (S : Finset ι) (f : ∀ j, Pattern (D j) → ℝ)

/-- The forward entropy bound suffices to recover a bounded exterior
prediction from the two equal limiting matrix elements. -/
theorem limit {l : Filter J} {C : ℝ} {z : ℂ}
    (hf : ∀ j p, |f j p| ≤ 1) (hc : ∀ᶠ j in l, (c j).price (μ j) S ≤ C)
    (h₁ : Tendsto (fun j => ⟪read (μ j) (D j) (fun p => f j p ^ 2),
      (c j).projection (μ j) S (full (μ j) (D j))⟫) l (𝓝 z))
    (h₂ : Tendsto (fun j => ⟪read (μ j) (D j) (f j),
      (c j).projection (μ j) S (read (μ j) (D j) (f j))⟫) l (𝓝 z)) :
    Tendsto (fun j => ∑ p : Pattern (D j), weight (μ j) p *
      (f j p - forecast (μ j) (fit S (c j).hy) (f j) (rest (S.biUnion (c j).Y) p))^2) l (𝓝 0) := by
  simp_rw [forecast_eq]
  refine Variance.tendsto_error (p := fun j => joint (μ j) (fit S (c j).hy))
    (q := fun j => proposal (μ j) (c j).hy (c j).hz S)
    (h := fun j => table (fit S (c j).hy) (f j)) (C := C)
    (.of_forall fun j _ _ => weight_nonneg (μ j) _)
    (.of_forall fun j => total_mass (μ j) _)
    (.of_forall fun _ _ _ => sq_nonneg _)
    (.of_forall fun j => proposal_sum (μ j) _ _ (c j).hd (c j).hp S)
    (.of_forall fun j _ _ h => sq_pos_of_pos
      (amplitude_pos (μ j) (c j).hy (c j).hz S h))
    (.of_forall fun j _ _ => hf j _)
    (hc.mono fun j hj => ((c j).charge (μ j) S).trans hj) ?_
  have ht := ((Complex.continuous_re.continuousAt.tendsto.comp h₁).sub
    (Complex.continuous_re.continuousAt.tendsto.comp h₂)).const_mul (2 : ℝ)
  rw [sub_self, mul_zero] at ht
  exact ht.congr fun j => (rootCost_eq (μ j) (fit S (c j).hy)
    _ (f j) (amplitude_nonneg (μ j) (c j).hy (c j).hz S)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Forecast
end
