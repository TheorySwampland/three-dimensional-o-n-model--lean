module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stream.Integral

/-! The cutoff cancels the far side of a longitudinal integral without enlarging its cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stream

open Critical Filter MeasureTheory QFTInfra.Foundation
open Motion (Velocity Solenoidal)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity velocity_apply)
open Selection.Network.Eliminate.Origin.Cap.Traction (current current_solenoidal)
open scoped Topology ContDiff

variable {i j : Fin 3} {R s t : ℝ} {x : Point 2} {f : Point 2 → ℝ}

theorem line_abs_le (i : Fin 3) (x : Point 2) (s : ℝ) : |s| ≤ ‖line i x s‖ := by
  simpa only [line_self,Real.norm_eq_abs] using norm_le_pi_norm (line i x s) i

theorem primitive_compact (hf : Continuous f) (hR : 1 ≤ R)
    (hb : ∀ x, R ≤ ‖x‖ → f x = 0) (i : Fin 3) : HasCompactSupport (primitive i R f) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Point 2) R)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! hx'
  apply hx
  have hR' := zero_le_one.trans hR
  have ht : Continuous fun t => f (line i x t) := hf.comp
    (continuous_iff_continuousAt.mpr fun s => (line_deriv i x s).continuousAt)
  by_cases hl : x i ≤ -R
  · have h₀ : slice i R f x (x i) = 0 := by
      apply intervalIntegral.integral_zero_ae
      refine .of_forall fun t ht => hb _ ?_
      rw [Set.uIoc_of_ge hl] at ht
      exact (show R ≤ -t by linarith only [ht.2]).trans ((neg_le_abs t).trans (line_abs_le i x t))
    rw [primitive,h₀,Real.smoothTransition.zero_of_nonpos (hl.trans (neg_nonpos.mpr hR')),
      zero_mul,sub_zero]
  by_cases hu : R ≤ x i
  · have h₀ : (∫ t in R..x i, f (line i x t)) = 0 := by
      apply intervalIntegral.integral_zero_ae
      refine .of_forall fun t ht => hb _ ?_
      rw [Set.uIoc_of_le hu] at ht
      exact ht.1.le.trans ((le_abs_self t).trans (line_abs_le i x t))
    have h₁ := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (ht.intervalIntegrable (-R) R)
      (ht.intervalIntegrable R (x i))
    rw [h₀,add_zero] at h₁
    rw [primitive,Real.smoothTransition.one_of_one_le (hR.trans hu),one_mul]
    exact sub_eq_zero.mpr h₁.symm
  have h₀ (t : ℝ) : f (line i x t) = 0 := by
    apply hb
    by_contra! h
    refine hx'.not_ge ((pi_norm_le_iff_of_nonneg hR').mpr fun j => ?_)
    by_cases he : j = i
    · subst j
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(not_le.mp hl).le,(not_le.mp hu).le⟩
    rw [← line_other he x t]
    exact (norm_le_pi_norm _ _).trans h.le
  simp only [primitive,total,slice,h₀,intervalIntegral.integral_zero,mul_zero,sub_zero]

theorem box_size {v : Velocity} (hv : Solenoidal v) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ j x, R ≤ ‖x‖ → v j x = 0 := by
  have hk : IsCompact (⋃ j, tsupport (v j)) := isCompact_iUnion hv.compact
  obtain ⟨C,hC,hb⟩ := hk.isBounded.exists_pos_norm_le
  refine ⟨C+1,le_add_of_nonneg_left hC.le,fun j x hx => image_eq_zero_of_notMem_tsupport ?_⟩
  intro hm
  have := hb x (Set.mem_iUnion.mpr ⟨j,hm⟩)
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stream
end
