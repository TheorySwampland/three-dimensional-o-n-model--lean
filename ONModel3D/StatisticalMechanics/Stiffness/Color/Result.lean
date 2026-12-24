module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Gradient
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Phase

/-! The shared layer of the environment for an ordered homogeneous phase whose two
colours have the same positive mean: the transport of finite sources and the mean
of the marked kernel at zero field, continuity/scalar-variance/transport.md,
(1) and (3), and continuity/road.md, section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open MeasureTheory
open Frozen (IsSelectedState)
open Mark (Axes)
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The direction of the mean has equal positive components on the two axes. -/
theorem exists_aligned (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) :
    ∃ e : Spin N, IsSelectedState β e 0 ν ∧ 0 < ⟪e.val, E.p⟫_ℝ ∧
      ⟪e.val, E.p⟫_ℝ = ⟪e.val, E.q⟫_ℝ ∧
        ∀ f : SpinSpace N, ⟪f, magnetization ν⟫_ℝ = 0 → ⟪e.val, f⟫_ℝ = 0 := by
  obtain ⟨e, he, hs, hp⟩ := Compact.exists_direction hβ hν ha
  have h0 : spontaneousMagnetization N β ≠ 0 := fun h => by
    have := ha.positive
    rw [he, h, zero_smul, inner_zero_right] at this
    exact lt_irrefl _ this
  refine ⟨e, hs, hp, ?_, fun f hf => ?_⟩
  · have h1 := ha.equal
    rw [he, real_inner_smul_right, real_inner_smul_right] at h1
    rw [real_inner_comm, mul_left_cancel₀ h0 h1, real_inner_comm]
  · rw [he, real_inner_smul_right, real_inner_comm] at hf
    exact (mul_eq_zero.mp hf).resolve_left h0

/-- The transport of finite sources in an aligned phase. -/
theorem transports (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) : Transports β E ν := by
  obtain ⟨e, hs, hp, heq, -⟩ := exists_aligned hβ hν ha
  intro Q d G D hG
  refine hG.transport hβ.le le_rfl Q d fun S G D hG => ?_
  have h := smooth_transport E.two_le hs hβ hp heq hG Q d
  simpa only [zero_mul] using h

/-- The mean of the marked kernel in an aligned phase. -/
theorem kernelMean (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) : KernelMean β E ν := by
  obtain ⟨e, hs, hp, -, h0⟩ := exists_aligned hβ hν ha
  intro f hf hm x y
  have h := integral_kernel E.two_le hs hβ (u := Local.axisP E)
    (f := ⟨f, mem_sphere_zero_iff_norm.mpr hf⟩) hp.le (h0 f hm) x y
  simp only [zero_mul] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
