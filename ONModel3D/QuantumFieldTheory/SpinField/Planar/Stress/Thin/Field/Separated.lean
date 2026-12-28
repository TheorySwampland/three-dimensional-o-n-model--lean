module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Delete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Definition

/-! # The two-sided moment comparison for disjoint families of pins -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : ℕ}
    {I J S T Ω : Finset Site} {C : ℝ}

namespace Field

theorem p_mul_le (hd : Disjoint S T) (Ω : Finset Site) :
    p Ω S * p Ω T ≤ p Ω (S ∪ T) := by
  simp only [p, region_union]
  exact Tube.aligned_nonneg (x := Angle.start Ω) (y := Angle.stop Ω)
    (region_disjoint hd) (fun _ => NonGaussian.Threshold.betaChi_pos.le)

theorem p_union_le (hd : Disjoint S T) (h : Angle.UniformCross Ω S T C) :
    p Ω (S ∪ T) ≤ Real.exp (2 * C) * (p Ω S * p Ω T) := by
  let Z := ∫ z, W Ω z ∂XY.product ↥Ω
  have hp : 0 < Z := total_pos (continuous_W _) (W_pos _)
  have hb := NonGaussian.Threshold.betaChi_pos.le
  have he := (h.pinBound_le hd hb le_rfl).aligned
    (region_disjoint hd) (fun _ => hb) (Real.exp_pos _).le
  simp only [p, region_union, marginal]
  rw [div_mul_div_comm, ← mul_div_assoc,
    div_le_div_iff₀ hp (mul_pos hp hp), ← mul_assoc, mul_comm _ Z, ← mul_assoc Z _ Z]
  exact mul_le_mul_of_nonneg_right he hp.le

theorem group_mul_le (hs : 1 ≤ s) (hd : Disjoint I J) (Ω : Finset Site) :
    group s I Ω * group s J Ω ≤ group s (I ∪ J) Ω := by
  simp only [group, Finset.union_biUnion, Finset.prod_union hd, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (p_mul_le (block_disjoint hs hd) Ω)
    (mul_pos (Finset.prod_pos fun _ _ => p_pos _ _) (Finset.prod_pos fun _ _ => p_pos _ _)).le

theorem group_union_le (hs : 1 ≤ s) (hd : Disjoint I J)
    (h : Angle.UniformCross Ω (I.biUnion (block s)) (J.biUnion (block s)) C) :
    group s (I ∪ J) Ω ≤ Real.exp (2 * C) * (group s I Ω * group s J Ω) := by
  simp only [group, Finset.union_biUnion, Finset.prod_union hd, div_mul_div_comm]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (p_union_le (block_disjoint hs hd) h)
    (mul_pos (Finset.prod_pos fun _ _ => p_pos _ _) (Finset.prod_pos fun _ _ => p_pos _ _)).le

end Field

open Thin.Field

theorem product_le_joint (hν : IsFreeBoundaryState betaChi ν)
    (hs : 1 ≤ s) (hd : Disjoint I J) :
    (∫ σ, ∏ i ∈ I, H ν s i σ ∂ν.toMeasure) * (∫ σ, ∏ j ∈ J, H ν s j σ ∂ν.toMeasure) ≤
      ∫ σ, (∏ i ∈ I, H ν s i σ) * ∏ j ∈ J, H ν s j σ ∂ν.toMeasure := by
  have he := le_of_tendsto_of_tendsto
    ((tendsto_group hν hs I).mul (tendsto_group hν hs J)) (tendsto_group hν hs (I ∪ J))
    (Eventually.of_forall fun m => group_mul_le hs hd (box m))
  simpa only [Finset.prod_union hd] using he

theorem joint_le_product (hν : IsFreeBoundaryState betaChi ν)
    (hs : 1 ≤ s) (hd : Disjoint I J)
    (h : ∀ Ω, Angle.UniformCross Ω (I.biUnion (block s)) (J.biUnion (block s)) C) :
    (∫ σ, (∏ i ∈ I, H ν s i σ) * ∏ j ∈ J, H ν s j σ ∂ν.toMeasure) ≤
      Real.exp (2 * C) * (∫ σ, ∏ i ∈ I, H ν s i σ ∂ν.toMeasure) *
        (∫ σ, ∏ j ∈ J, H ν s j σ ∂ν.toMeasure) := by
  have he := le_of_tendsto_of_tendsto (tendsto_group hν hs (I ∪ J))
    (((tendsto_group hν hs I).mul (tendsto_group hν hs J)).const_mul (Real.exp (2 * C)))
    (Eventually.of_forall fun m => group_union_le hs hd (h (box m)))
  simpa only [Finset.prod_union hd, mul_assoc] using he

theorem separated (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 5 ≤ q → ∀ (i₀ : Site) (V W : Finset Site),
      (∀ i ∈ V, ‖i - i₀‖ ≤ a * q) → (∀ i ∈ V, ∀ j ∈ W, q ≤ ‖i - j‖) →
      ∀ s : ℕ, 1 ≤ s → Laplace.Separated ν.toMeasure (H ν s) V W C := by
  obtain ⟨A, _, hA⟩ := Angle.uniformCross_blocks ht ha
  refine ⟨Real.exp (2 * A), Real.exp_pos _, ?_⟩
  intro q hq i₀ V W hV hVW s hs
  refine ⟨(Real.exp_pos _).le, ?_⟩
  intro I hI J hJ
  have hd : Disjoint I J := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    have h := hVW i (hI hi) i (hJ hj)
    rw [sub_self, norm_zero] at h
    linarith
  exact joint_le_product hν hs hd (hA q hq i₀ I J (fun i hi => hV i (hI hi))
    (fun i hi j hj => hVW i (hI hi) j (hJ hj)) s hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
