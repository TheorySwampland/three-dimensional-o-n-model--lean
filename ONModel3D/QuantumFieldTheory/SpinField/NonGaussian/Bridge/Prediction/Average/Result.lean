module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Hit

/-! The mass of all words meeting the observed set is bounded by the two real prediction inner products. The finite free region need not be symmetric. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
open StatisticalMechanics.CenterPlane
open Face (signal prediction overlap continuous_signal)
variable {β : ℝ} (hβ : 0 ≤ β) (Λ S : Finset Site)
variable (a b : ↥Λ)

theorem coordinate_bound (i : Fin 2) (ha : a.val ∉ S) (hb : b.val ∉ S) :
    2 * ((∫ σ, signal i a.val σ * signal i b.val σ ∂(XY.freeLaw β Λ).toMeasure) -
      overlap (XY.freeLaw β Λ) S i a.val b.val) ≤
        (misses (freeGraph hβ Λ) (observedSites Λ S) a b).toReal := by
  have h := average_le (freeGraph hβ Λ) (observedSites Λ S) i
    (x := a) (y := b) (by simpa) (by simpa)
  rw [signal_free hβ,overlap_free hβ,← sub_div,← mul_div_assoc]
  rw [covariance_integral] at h
  exact h

theorem response_signals : response (freeGraph hβ Λ) 1 a b =
    (∫ σ, signal 0 a.val σ * signal 0 b.val σ ∂(XY.freeLaw β Λ).toMeasure) +
    (∫ σ, signal 1 a.val σ * signal 1 b.val σ ∂(XY.freeLaw β Λ).toMeasure) := by
  have hi (i : Fin 2) : Integrable (fun σ => signal i a.val σ * signal i b.val σ)
      (XY.freeLaw β Λ).toMeasure :=
    ((continuous_signal i _).mul (continuous_signal i _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [freeGraph_response,← integral_add (hi 0) (hi 1)]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  dsimp only
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  change (∑ i : Fin 2, (σ a.val).val i * star ((σ b.val).val i)) = _
  simp only [Fin.sum_univ_two,star_trivial,signal]

theorem through_le (ha : a.val ∉ S) (hb : b.val ∉ S) :
    (through (freeGraph hβ Λ) (observedSites Λ S) a b).toReal ≤
      overlap (XY.freeLaw β Λ) S 0 a.val b.val + overlap (XY.freeLaw β Λ) S 1 a.val b.val := by
  have he := through_add_real (freeGraph hβ Λ) (observedSites Λ S) a b
  rw [response_signals] at he
  linarith only [he,coordinate_bound hβ Λ S a b 0 ha hb,coordinate_bound hβ Λ S a b 1 ha hb]

theorem twice_overlap_le (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : Fin 2) (x y : Site) :
    2 * overlap ν S i x y ≤ overlap ν S i x x + overlap ν S i y y := by
  have hi (u v : Site) : Integrable
      (fun σ => prediction ν S i u σ * prediction ν S i v σ) ν.toMeasure :=
    (Face.prediction_memLp ν S i u).integrable_mul (Face.prediction_memLp ν S i v)
  rw [overlap,overlap,overlap,← integral_const_mul,← integral_add (hi _ _) (hi _ _)]
  refine integral_mono ((hi x y).const_mul 2) ((hi x x).add (hi y y)) fun σ => ?_
  dsimp
  nlinarith only [sq_nonneg (prediction ν S i x σ - prediction ν S i y σ)]

theorem through_bound (ha : a.val ∉ S) (hb : b.val ∉ S) {B : ℝ}
    (h : ∀ i : Fin 2, overlap (XY.freeLaw β Λ) S i a.val a.val ≤ B/2 ∧
      overlap (XY.freeLaw β Λ) S i b.val b.val ≤ B/2) :
    through (freeGraph hβ Λ) (observedSites Λ S) a b ≤ ENNReal.ofReal B := by
  rw [← ENNReal.ofReal_toReal (finite (freeGraph hβ Λ) (observedSites Λ S) a b).1]
  have hi (i : Fin 2) : overlap (XY.freeLaw β Λ) S i a.val b.val ≤ B/2 := by
    linarith only [(h i).1,(h i).2,twice_overlap_le S (XY.freeLaw β Λ) i a.val b.val]
  exact ENNReal.ofReal_le_ofReal ((through_le hβ Λ S a b ha hb).trans (by linarith only [hi 0,hi 1]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction
end
