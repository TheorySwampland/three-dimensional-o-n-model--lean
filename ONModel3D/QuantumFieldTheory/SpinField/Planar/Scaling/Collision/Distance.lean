module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Envelope

/-! Separation estimates for a box-comparable field unit.
The unit need not have a limiting dilation ratio. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Filter NonGaussian

structure SeparatedBound (ν : State) (z : UnitFn) : Prop where
  free : IsFreeBoundaryState betaChi ν
  apart : ∀ t : ℝ, 0 < t → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ a in (atBot : Filter Spacing), ∀ x : Site, t ≤ a.val * (‖x‖ + 1) →
      (z a).val ^ 2 * twoPoint ν x ≤ C

theorem Regular.separated {ν : State} {z : UnitFn} {Δ : ℝ} (h : Regular ν z Δ) :
    SeparatedBound ν z := by
  obtain ⟨C,hC,hb⟩ := h.lattice_bound (p := 2) (by linarith only [h.upper])
  refine ⟨h.free,fun t ht => ⟨C * (1 + t ^ (-(2:ℝ))), by positivity, ?_⟩⟩
  filter_upwards [hb] with a ha x hx
  exact (ha x).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (Real.rpow_le_rpow_of_nonpos ht hx (by norm_num))) hC.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
