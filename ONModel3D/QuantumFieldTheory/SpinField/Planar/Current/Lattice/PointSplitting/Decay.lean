module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Start

/-!
# The inverse square bound of a pair at all radii

Up to a fixed multiple of the length this is the start bound. Beyond it the
pair is replaced by the bonds along its direction, which obey the bound.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {G : Mixed} {Δ C B : ℝ}

/-- Beyond a fixed multiple of the length the bound follows by replacement. -/
theorem far_bound (hr : Replaces ν) (hb : BoundedPrediction) :
    ∃ E : ℝ, 0 < E ∧ ∃ R : ℕ, ∀ ξ : Site, R ≤ reach ξ → ∀ k : ℕ, R * reach ξ ≤ k →
      (k : ℝ) ^ 2 * prediction (pair ν ξ 0) k ≤ E := by
  obtain ⟨B, hB, hb⟩ := hb
  refine ⟨1 + 3 * B, by positivity, ?_⟩
  by_contra hn
  push Not at hn
  choose ξ hξ k hk hlt using hn
  have h₁ : Tendsto (fun j => radius (displacement (ξ j))) atTop atTop :=
    radius_atTop (tendsto_atTop_mono hξ tendsto_id)
  have h₂ : Tendsto (fun j => radius (displacement (ξ j)) / (k j : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun j => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
      ?_ (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
    have hc : (j : ℝ) * reach (ξ j) ≤ k j := by exact_mod_cast hk j
    have hpos : 0 < (reach (ξ j) : ℝ) := Nat.cast_pos.mpr (hj.trans (hξ j))
    have hkp : 0 < (k j : ℝ) := (mul_pos hj' hpos).trans_le hc
    change _ / _ ≤ (j : ℝ)⁻¹
    rw [div_le_iff₀ hkp, inv_mul_eq_div, le_div_iff₀ hj', mul_comm]
    exact (mul_le_mul_of_nonneg_left (radius_le_reach _) hj'.le).trans hc
  obtain ⟨j, hj⟩ := ((hr ξ k h₁ h₂).eventually_le_const one_pos).exists
  have hs : (∑ i, |direction (ξ j) i|) ≤ 3 :=
    (Finset.sum_le_sum fun i _ =>
      (norm_le_pi_norm (direction (ξ j)) i).trans (direction_le (ξ j))).trans_eq (by simp)
  have he : pair ν (ξ j) 0 = (pair ν (ξ j) 0 - directed (direction (ξ j))) +
      directed (direction (ξ j)) := by abel
  have hp := mul_le_mul_of_nonneg_left (prediction_add_le ((pair_bounded ν (ξ j)).sub
    (directed_bounded (direction (ξ j)))) (directed_bounded (direction (ξ j))) (k j))
    (sq_nonneg (k j : ℝ))
  rw [← he, mul_add] at hp
  have hd := (directed_prediction hb (direction (ξ j)) (k j)).trans
    (mul_le_mul_of_nonneg_right hs hB.le)
  linarith only [hlt j, hp, hj, hd]

/-- One constant for all long pairs and all radii beyond twice the length. -/
theorem pair_decay (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hB : SpinPairMeasurement ν K Δ C B G) (hr : Replaces ν) (hb : BoundedPrediction) :
    ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, ∀ ξ : Site, N ≤ reach ξ → ∀ k : ℕ, 2 * reach ξ ≤ k →
      (k : ℝ) ^ 2 * prediction (pair ν ξ 0) k ≤ A := by
  obtain ⟨E, hE, R, hR⟩ := far_bound hr hb
  obtain ⟨A, hA, ha⟩ := start hν hS h ht hB
  obtain ⟨N, hN⟩ := eventually_atTop.mp ha
  refine ⟨E + (R : ℝ) ^ 2 * A, by positivity, max R N, fun ξ hξ k hk => ?_⟩
  by_cases hc : R * reach ξ ≤ k
  · exact (hR ξ ((le_max_left _ _).trans hξ) k hc).trans (le_add_of_nonneg_right (by positivity))
  have hle : (k : ℝ) ≤ R * reach ξ := by exact_mod_cast (not_le.mp hc).le
  have hs := hN _ ((le_max_right _ _).trans hξ) ξ rfl k hk
  calc
    _ ≤ ((R : ℝ) * reach ξ) ^ 2 * prediction (pair ν ξ 0) k :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2)
        (prediction_nonneg _ _)
    _ = (R : ℝ) ^ 2 * ((reach ξ : ℝ) ^ 2 * prediction (pair ν ξ 0) k) := by ring
    _ ≤ (R : ℝ) ^ 2 * A := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ ≤ _ := le_add_of_nonneg_left hE.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
