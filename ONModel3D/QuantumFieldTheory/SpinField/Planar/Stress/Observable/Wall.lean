module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Marginal

/-!
# Representation on a single layer of the free cube

A reading on the support cube can first be resampled in its strict
interior. The resampled probe depends only on the wall. Since the free
outer law is preserved by that update, the wall density represents the
original probe as well.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory
open Construction (freeCube wall_integral prediction_le_integral HasDualBound)

/-- The outermost layer of the support cube. -/
def predictionWall (n : ℕ) : Set Site := ↑(box n \ box (n - 1))

variable {X d U : Observable} {n : ℕ} {L : Observable → Tensor} {c : Part} {C : ℝ}

theorem predictionWall_subset (n : ℕ) : predictionWall n ⊆ (box n : Set Site) :=
  Finset.coe_subset.mpr Finset.sdiff_subset

theorem integral_wall_mul_gibbsAverage (hn : 0 < n) (hd : IsBoundedObservable d)
    (hw : DependsOn d (predictionWall n)) (hX : IsBoundedObservable X) :
    (∫ σ, d σ * gibbsAverage (box (n - 1)) X σ ∂(freeCube n).toMeasure) =
      ∫ σ, d σ * X σ ∂(freeCube n).toMeasure := by
  rw [← wall_integral hn ((hd.mul hX).integrable (freeCube n))]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change _ = gibbsAverage (box (n - 1)) (fun τ => d τ * X τ) σ
  have hs (η : Pattern 2 (box (n - 1))) : d (fillRegion (box (n - 1)) σ η) = d σ := by
    apply hw
    intro x hx
    exact dite_eq_right (Finset.mem_sdiff.mp hx).2
  simp only [gibbsAverage_finite hX.1, gibbsAverage_finite (hd.mul hX).1,
    ← StatisticalMechanics.integral_patternLaw, hs, integral_const_mul]

theorem IsTensorDual.wall_density (h : IsTensorDual c U L) (hn : 0 < n)
    (i j : Fin 3) (hC : 0 ≤ C)
    (hb : ∀ X, IsScalarProbe X → DependsOn X (box n : Set Site) →
      |L X i j| ≤ C * ∫ σ, |X σ| ∂(freeCube n).toMeasure) :
    ∃ d : Observable, IsScalarProbe d ∧ DependsOn d (predictionWall n) ∧ (∀ σ, |d σ| ≤ C) ∧
      ∀ X, IsScalarProbe X → DependsOn X (box n : Set Site) →
        L X i j = ∫ σ, d σ * X σ ∂(freeCube n).toMeasure := by
  obtain ⟨d, hd, hw, hbound, hread⟩ := WallDensity.exists_on h (freeCube n)
    (predictionWall n) ⟨n, predictionWall_subset n⟩ i j hC (fun X hX hx => hb X hX (hx.mono (predictionWall_subset n)))
  refine ⟨d, hd, hw, hbound, ?_⟩
  intro X hX hx
  have he := hread _ (hX.gibbsAverage _) (gibbsAverage_wall hn hX.bounded.1 hx)
  rw [h.gibbs hX, integral_wall_mul_gibbsAverage hn hd.bounded hw hX.bounded] at he
  exact he

namespace Calibrated

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ}
  {z : Spacing → Spacing} {D : Calibration}

/-- For a fixed entry, the density bound is uniform in both the probe and the
support radius. The measured factor has not been replaced by a constant. -/
theorem entry_wall_density (h : Calibrated ν Δ B z D)
    (hν : IsFreeBoundaryState betaChi ν)
    (hb : HasDualBound (Admissible c) (D.coefficient c) (D.factor c)) (i j : Fin 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ d : Observable,
      IsScalarProbe d ∧ DependsOn d (predictionWall n) ∧
      (∀ σ, |d σ| ≤ C * (n : ℝ) ^ 3 / D.factor c n) ∧
      ∀ X, IsScalarProbe X → DependsOn X (box n : Set Site) →
        dualTensor D c X i j = ∫ σ, d σ * X σ ∂(freeCube n).toMeasure := by
  obtain ⟨M, hM, hm⟩ := h.dualTensor_prediction hb (Matrix.single i j 1)
  have hp : ∀ n, 0 < D.factor c n := by
    obtain ⟨_, _, hc⟩ := h
    exact (hc c).1
  refine ⟨M, hM, ?_⟩
  filter_upwards [hm, eventually_gt_atTop 0] with n hbound hn
  have hw := hp n
  apply (h.isTensorDual hν c).wall_density hn i j (by positivity)
  intro X hX hx
  have he := hbound X hX hx
  rw [contraction_single] at he
  rw [div_mul_eq_mul_div, le_div_iff₀ hw, mul_assoc M]
  exact he.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (prediction_le_integral hn hX.bounded.1 (hX.bounded.integrable _)) (by positivity)) hM.le)

end Calibrated
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
