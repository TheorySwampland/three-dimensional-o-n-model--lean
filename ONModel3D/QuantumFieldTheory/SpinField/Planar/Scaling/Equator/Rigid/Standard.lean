module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Coloured
import Mathlib.Tactic.Linarith

/-! At the critical endpoint of the temperature band the mass cutoff
disappears. This gives both relative powers for the magnetic axis in
the original free state, prior to choosing any cluster law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Growth

open Critical Collision NonGaussian Threshold StatisticalMechanics
open StatisticalMechanics.PhaseDiagram

variable {ν : State} {η c C : ℝ}

theorem of_reheat (hν : IsFreeBoundaryState betaChi ν) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) (hg : Thermal.Reheat.Growth η c C) : Growth ν (min η (1/8)) := by
  have hl : ∀ R : ℕ, Charge.Regular (boxSum ν) (3/2 + η) c⁻¹ R := by
    rw [free_unique hν (XY.freeState_free betaChi_pos.le)]
    exact hg.regular hc
  have hu : ∀ r R : ℕ, 1 ≤ r → r ≤ R →
      boxSum ν R / boxSum ν r ≤ C * ((R : ℝ) / r) ^ (2 - η) := by
    rw [free_unique hν (XY.freeState_free betaChi_pos.le)]
    intro r R hr hR
    apply (div_le_iff₀ (boxSum_pos (XY.freeState_free betaChi_pos.le) r)).mpr
    exact (hg betaChi ⟨(half_lt_self betaChi_pos).le, le_rfl⟩ r R hr hR
      (by rw [Thermal.m_betaChi, mul_zero]; exact zero_le_one)).2
  have hp : 1 ≤ 3/2 + η := by linarith
  refine ⟨lt_min hη (by norm_num), min_le_right .., ?_, ?_⟩
  · simpa only [one_mul] using Record.Axis.density_lower hν hp (inv_pos.mpr hc) hl 1
  obtain ⟨a, b, ha, hb, h⟩ := Record.Axis.axial_powers hν hp (inv_pos.mpr hc) hC hl hu
  refine ⟨a, b, ha, hb, fun r R hr hR => ?_⟩
  have hx : 1 ≤ (R : ℝ) / r :=
    (one_le_div (Nat.cast_pos.mpr hr)).mpr (Nat.cast_le.mpr hR)
  have hy := (axial_pos hν R).le
  have he : min η (1/8) ≤ η := min_le_left ..
  obtain ⟨h₁, h₂⟩ := h r R hr hR
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith only [he])) ha.le) hy) h₁,
    h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith only [he])) hb.le) hy)⟩

theorem of_twist (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ η : ℝ, Growth ν η := by
  obtain ⟨η, hη, c, hc, C, hC, hg⟩ := Thermal.Length.Remote.growth ht
  exact ⟨_, of_reheat hν hη hc hC hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Growth
