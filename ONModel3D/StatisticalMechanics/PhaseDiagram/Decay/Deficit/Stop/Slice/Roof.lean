module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Total
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Sum

/-! The group price decreases faster than every power of the order. Keep the gain from
one marked slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice

open Finset Filter Joint

variable {r n R L : ℕ} {u δ κ : ℝ}

theorem roof_order (D E : ℝ) : ∀ᶠ r : ℕ in atTop,
    ∀ {R} (I : Mark R) (u : ℝ), 0 ≤ u → u ≤ 4 * I.size → ∀ δ : ℝ, 0 < δ → δ ≤ 1/1000 →
      roof D r u ≤ (r:ℝ)^(-E) * I.size^(2*δ) := by
  filter_upwards [eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((max D 0+5+E)/0.06 : ℝ)]
    with r hr h R I u hu hu' δ hδ hδ'
  norm_num at h
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have h₁ : (pieces D r:ℝ) ≤ 2 * (r:ℝ)^(max D 0) := by
    rw [pieces,Nat.cast_add,Nat.cast_one,two_mul]
    exact add_le_add ((Nat.floor_le (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)))
      (Real.one_le_rpow (by linarith) (le_max_right _ _))
  have h₃ : (u^(1/1000:ℝ))^2 ≤ 4 * I.size ^ (2*δ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hu]
    have h₄ := Real.rpow_le_rpow hu hu'
      (show 0 ≤ (1/1000:ℝ) * ((2:ℕ):ℝ) by norm_num)
    rw [Real.mul_rpow (by norm_num) I.size_pos.le] at h₄
    exact h₄.trans (mul_le_mul
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
        (show (1/1000:ℝ) * ((2:ℕ):ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))
      (Real.rpow_le_rpow_of_exponent_ge I.size_pos I.size_le (by norm_num; linarith))
      (Real.rpow_nonneg I.size_pos.le _) (by norm_num))
  have h₅ : (32:ℝ) ≤ (r:ℝ)^5 := by
    exact le_trans (by norm_num : (32:ℝ) ≤ 2^5) (pow_le_pow_left₀ (by norm_num) hr' _)
  have h₆ : (r:ℝ)^5 * (r:ℝ)^(max D 0) * ((r:ℝ)^(-(0.03 * (r:ℝ))))^2 ≤ (r:ℝ)^(-E) := by
    rw [← Real.rpow_natCast,← Real.rpow_natCast _ 2,← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity),← Real.rpow_add (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
  rw [roof,mul_pow]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)) (by positivity)
      (by positivity)) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  calc
    _ = 32 * (r:ℝ)^(max D 0) * ((r:ℝ)^(-(0.03 * (r:ℝ))))^2 * I.size^(2*δ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₅ (by positivity)) (sq_nonneg _)).trans h₆)
      (Real.rpow_nonneg I.size_pos.le _)

theorem sum_roof (hκ : 0 < κ) (d D : ℝ) (p : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ {R} (I : Mark R) (u : ℝ), 0 < u → u ≤ 4 * I.size → ∀ δ : ℝ, 0 < δ → δ ≤ 1/1000 →
      ∀ J, (∑ r ∈ Icc (firstOrder κ n) J, (r:ℝ)^d * roof D r u) ≤
        (n:ℝ)^(-(p:ℝ)) * I.size^(2*δ) := by
  obtain ⟨E,hE⟩ := sum_pow hκ d p
  obtain ⟨r₀,hr₀⟩ := (roof_order D E).exists_forall_of_atTop
  filter_upwards [hE,(first_large hκ).eventually_ge_atTop r₀] with n hn hl R I u hu hu' δ hδ hδ' J
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hn J) (Real.rpow_nonneg I.size_pos.le _))
  rw [sum_mul]
  refine sum_le_sum fun r hr => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hr₀ r (hl.trans (mem_Icc.mp hr).1) I u hu.le hu' δ hδ hδ') (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice
end
