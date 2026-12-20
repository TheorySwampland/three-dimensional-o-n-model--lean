module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.PlaneGenerator
import Mathlib.Analysis.Normed.Module.Normalize

/-! Choosing the transverse direction for a general test vector. A purely
longitudinal test uses the zero generator, including in dimension one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open scoped InnerProductSpace

variable {N : ℕ+}

theorem exists_planeGenerator_axis (b : SpinSpace N) {e : SpinSpace N} (he : ‖e‖ = 1) :
    ∃ B : Generator N, (∀ x, ‖B.op x‖ ≤ ‖x‖) ∧
      ∀ m : ℝ, ⟪b,B.op (m • e)⟫_ℝ = m * ‖b - ⟪e,b⟫_ℝ • e‖ := by
  let v := b - ⟪e,b⟫_ℝ • e
  by_cases hv : v = 0
  · refine ⟨planeGenerator 0 e, ?_, ?_⟩
    · intro x
      simp [planeGenerator_apply]
    · intro m
      change _ = m * ‖v‖
      simp [hv, planeGenerator_apply]
  let u := NormedSpace.normalize v
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize_eq_one_iff.mpr hv
  have heu : ⟪e,u⟫_ℝ = 0 := by
    dsimp only [u, NormedSpace.normalize, v]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      he, one_pow, mul_one, sub_self, mul_zero]
  have hue : ⟪u,e⟫_ℝ = 0 := (real_inner_comm e u).trans heu
  have hbu : ⟪b,u⟫_ℝ = ‖v‖ := by
    calc
      _ = ⟪v,u⟫_ℝ := by
        rw [show v = b - ⟪e,b⟫_ℝ • e from rfl, inner_sub_left, real_inner_smul_left, heu,
          mul_zero, sub_zero]
      _ = ⟪‖v‖ • u,u⟫_ℝ := by rw [show ‖v‖ • u = v from NormedSpace.norm_smul_normalize v]
      _ = _ := by rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  refine ⟨planeGenerator u e, norm_planeGenerator_apply_le hu he hue, fun m => ?_⟩
  rw [map_smul, planeGenerator_apply_right he hue, inner_smul_right, hbu]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
