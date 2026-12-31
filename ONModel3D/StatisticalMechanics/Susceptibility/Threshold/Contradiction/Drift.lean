module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step.Drift

/-! The peak radius and the magnetic mesh differ by a factor of four.
Changing the outer box size preserves the finite reference volume. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step

open Filter Determinant

theorem Drift.four {β : ℝ} {F : ℕ → Frame} {N R : ℕ → ℕ}
    (h : Drift β F N) (hR : ∀ i, R i = 4 * N i) : Drift β F R := by
  have ht : Tendsto (fun B : ℕ => B * 4) atTop atTop :=
    tendsto_atTop_mono (fun B => Nat.le_mul_of_pos_right B (by decide : 0 < 4)) tendsto_id
  constructor
  · intro B
    filter_upwards [h.outside (B*4)] with i hi
    rwa [hR,← mul_assoc]
  filter_upwards [ht.eventually h.bound] with B hB
  obtain ⟨p,C,hp,hC,he⟩ := hB
  refine ⟨p,4*C,hp,mul_nonneg (by norm_num) hC,?_⟩
  filter_upwards [he] with i hi
  obtain ⟨Λ,hΛ,h₀,h₁⟩ := hi
  rw [hR,← mul_assoc B]
  refine ⟨Λ,hΛ,fun V hv => (h₀ V hv).trans ?_,fun d V hv => (h₁ d V hv).trans_eq ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hC (by norm_num))
      ENNReal.toReal_nonneg
  · rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step
