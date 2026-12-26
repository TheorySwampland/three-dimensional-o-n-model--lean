module

public import ONModel3D.StatisticalMechanics.Cylinder.Damping.Estimate
import Mathlib.Tactic

/-! Uniform truncation at a fixed radius on the square-root width scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Damping

open Direction MeasureTheory Filter

variable {N : ℕ+} {c ε : ℝ}

theorem root_pos (L : ℕ+) : 0 < Real.sqrt L.val :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr L.pos)

theorem gaussian_sqrt (c : ℝ) (L : ℕ+) (x : Spin N) :
    gaussian c (Real.sqrt L.val) x =
      Real.exp (-c * L.val * ‖x.val - (north N).val‖^2) := by
  rw [gaussian,radius,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_assoc]

theorem bound (N : ℕ+) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ+,
      (Real.sqrt L.val)^(N.val-1) *
        (∫ x : Spin N, Real.exp (-c * L.val * ‖x.val - (north N).val‖^2) ∂sphereLaw N) ≤ C := by
  refine ⟨cost N c,cost_pos N hc,fun L => ?_⟩
  simpa only [gaussian_sqrt] using estimate N hc (root_pos L)

theorem tail (N : ℕ+) (hc : 0 < c) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ L : ℕ+,
      (Real.sqrt L.val)^(N.val-1) *
        (∫ x in {x : Spin N | A ≤ Real.sqrt L.val * ‖x.val - (north N).val‖},
          Real.exp (-c * L.val * ‖x.val - (north N).val‖^2) ∂sphereLaw N) ≤ ε := by
  obtain ⟨A,hA,he⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((decay N hc).eventually (gt_mem_nhds hε))).exists
  refine ⟨A,hA,fun L => ?_⟩
  simpa only [gaussian_sqrt,radius] using
    (outside_le N hc hA (root_pos L)).trans he.le

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Damping
end
