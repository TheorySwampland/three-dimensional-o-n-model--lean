module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Geometry

/-! Each derivative of a blending weight has the same support and
costs one inverse mesh length per order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

variable {a : Spacing} {p : Point 2} {z : Site}

theorem weight_support (a : Spacing) (z : Site) :
    tsupport (weight a z) ⊆ Metric.closedBall (point a z) (3*a.val/4) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro p hp
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact (weight_radius hp).le

theorem compact_weight (a : Spacing) (z : Site) : HasCompactSupport (weight a z) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (weight_support a z)

theorem derivative_radius (k : ℕ) (hp : iteratedFDeriv ℝ k (weight a z) p ≠ 0) :
    ‖p - point a z‖ ≤ 3*a.val/4 := by
  have h := weight_support a z (support_iteratedFDeriv_subset k hp)
  rwa [Metric.mem_closedBall,dist_eq_norm] at h

theorem derivative_norm (a : Spacing) (z : Site) (k : ℕ) (p : Point 2) :
    ‖iteratedFDeriv ℝ k (weight a z) p‖ =
      ‖iteratedFDeriv ℝ k shape (a.val⁻¹ • (p - point a z))‖ / a.val^k := by
  have hk : ContDiff ℝ k shape := smooth_shape.of_le (by simp)
  have ha : 0 < a.val := a.property
  have ht := iteratedFDeriv_comp_sub (𝕜 := ℝ)
    (f := fun x => shape (a.val⁻¹ • x)) k (point a z) p
  refine (congrArg norm ht).trans ?_
  rw [iteratedFDeriv_comp_const_smul a.val⁻¹ hk]
  rw [norm_smul,inv_pow,Real.norm_of_nonneg (by positivity),inv_mul_eq_div]

theorem weight_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Spacing) (z : Site) (k : ℕ), k ≤ d →
      ∀ p, ‖iteratedFDeriv ℝ k (weight a z) p‖ ≤ C / a.val^k := by
  have hi (k : ℕ) : ∃ C : ℝ, ∀ p, ‖iteratedFDeriv ℝ k shape p‖ ≤ C :=
    (compact_shape.iteratedFDeriv k).exists_bound_of_continuous
      (smooth_shape.continuous_iteratedFDeriv (by simp))
  choose C hC using hi
  refine ⟨1 + ∑ k ∈ range (d+1), |C k|,by positivity,?_⟩
  intro a z k hk p
  rw [derivative_norm]
  apply div_le_div_of_nonneg_right _ (pow_nonneg a.property.le _)
  refine ((hC k _).trans (le_abs_self _)).trans ?_
  exact (single_le_sum (f := fun n => |C n|) (fun _ _ => abs_nonneg _)
    (mem_range_succ_iff.mpr hk)).trans (le_add_of_nonneg_left zero_le_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end
