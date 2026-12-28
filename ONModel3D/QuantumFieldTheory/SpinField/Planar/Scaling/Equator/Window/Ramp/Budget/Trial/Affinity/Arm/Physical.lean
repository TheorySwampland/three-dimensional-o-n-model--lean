module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Orbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pass from a finite bond comparison to the strict power in the two-ended contract. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm

open StatisticalMechanics Stress.Fixed.Construction Filter
open scoped Topology

private theorem threshold {γ C : ℝ} (hγ : 0 < γ) (hC : 1 ≤ C) (M : ℕ) :
    ∃ K : ℕ, 3 ≤ K ∧ M ≤ K ∧
      ∀ a b : ℕ, 1 ≤ a → K * a ≤ b → C * ((a : ℝ) / b) ^ γ ≤ 1 / 16 := by
  have hs : Tendsto (fun k : ℕ => C * ((1 : ℝ) / k) ^ γ) atTop (𝓝 0) := by
    have he := ((Real.continuousAt_rpow_const 0 γ (.inr hγ.le)).tendsto.comp
      tendsto_one_div_atTop_nhds_zero_nat).const_mul C
    simpa only [Function.comp_def, Real.zero_rpow hγ.ne', mul_zero] using he
  obtain ⟨K, hk, hm, hu⟩ := ((eventually_ge_atTop 3).and
    ((eventually_ge_atTop M).and
      (hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))))).exists
  refine ⟨K, hk, hm, fun a b ha hb => ?_⟩
  have hk' : 0 < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr
    ((Nat.mul_pos (by omega : 0 < K) ha).trans_le hb)
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) ?_ hγ.le) (zero_le_one.trans hC)) hu.le
  rw [div_le_div_iff₀ hb' hk', one_mul, mul_comm]
  exact_mod_cast hb

theorem physical (ht : Current.BoundedTwist) (he : Estimate) :
    ∃ γ C : ℝ, ∃ K : ℕ, 1 / 2 < γ ∧ 1 ≤ C ∧ 2 ≤ K ∧ Contract γ C K := by
  obtain ⟨γ, C, M, hγ, hC, _, h⟩ := orbit ht
  obtain ⟨K, hK, hM, hs⟩ := threshold (by linarith : 0 < γ) hC M
  refine ⟨γ, 64 * C ^ 2, K, hγ, ?_, by omega, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hC)
  intro x Λ r n a b hr ha hab hn hΛ μ U V A B
  have h₁ := hr.trans ha
  have h₂ : a + 2 ≤ b := by
    have hu := (Nat.mul_le_mul_right a hK).trans hab
    omega
  have h₃ : move x (box b) ⊆ Λ :=
    (show move x (box b) ⊆ move x (box n) from
      Finset.map_subset_map.mpr (WallGate.Angle.box_le_box hn)).trans hΛ
  obtain ⟨h₄, h₅, h₆⟩ := h x Λ a b h₁ ((Nat.mul_le_mul_right a hM).trans hab) h₃
  have hc := he Λ A B U V (move x (cubeWall a)) (move x (cubeWall b))
    (diagram hr ha h₂ hn hΛ) _ h₄.nonneg (hs a b h₁ hab) h₄ h₅ h₆
  have hp : 64 * (C * ((a : ℝ) / b) ^ γ) ^ 2 =
      64 * C ^ 2 * ((a : ℝ) / b) ^ (2 * γ) := by
    have hf : ((a : ℝ) / b) ^ (2 * γ) = (((a : ℝ) / b) ^ γ) ^ 2 := by
      rw [mul_comm 2 γ]
      simpa using Real.rpow_mul_natCast (by positivity : 0 ≤ (a : ℝ) / b) γ 2
    rw [hf, mul_pow, mul_assoc]
  rw [← hp]
  exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm
end
