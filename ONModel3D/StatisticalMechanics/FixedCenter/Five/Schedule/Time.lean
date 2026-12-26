module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule.Limit

/-! Dyadic observation scales and the integration interval away from the endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule

open Filter
open scoped Topology

variable {t : ℝ}

def noise (j : ℕ) : ℝ := (1/2:ℝ)^j

theorem noise_pos (j : ℕ) : 0 < noise j := pow_pos (by norm_num) _
theorem noise_le (j : ℕ) : noise j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem noise_zero : noise 0 = 1 := by rw [noise,_root_.pow_zero]
theorem noise_step (j : ℕ) : 2 * noise (j+1) = noise j := by
  unfold noise
  rw [pow_succ]
  ring

theorem noise_le_half (j : ℕ) : noise (j+1) ≤ 1/2 := by
  linarith only [noise_step j,noise_le j]

theorem noise_end (ht : 0 < t) : noise (2 * level t) ≤ t^4 := by
  have he : (1/2:ℝ)^2 ≤ Real.exp (-1) := by
    rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith only [Real.exp_one_lt_d9]
  apply le_trans _ (exp_level ht)
  rw [noise,pow_mul,show -(level t : ℝ) = (level t:ℝ) * (-1) by ring,Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) he _

theorem noise_small (ht : 0 < t) (ht' : t ≤ 1) :
    Real.exp (-(level t:ℝ)) ≤ t^2 :=
  (exp_level ht).trans (pow_le_pow_of_le_one ht.le ht' (by decide))

theorem interior (ht : 0 < t) {s : ℝ} (hs : s ∈ Set.Icc t (1-t)) :
    s ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨ht.trans_le hs.1,lt_of_le_of_lt hs.2 (sub_lt_self _ ht)⟩

theorem inside (ht : 0 ≤ t) (h : t ≤ 1/2) {s : ℝ} (hs : s ∈ Set.Icc t (1-t)) :
    t/2 ≤ s*(1-s) := by
  have hc := mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2)
  nlinarith only [hc,mul_nonneg ht (sub_nonneg.mpr h)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule
end
