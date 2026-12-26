module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Level
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Value

/-! A spare label in the size parameter saves a full power of the last unused scale ratio in every merging error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge

open Finset

open Cumulant.Model (Param fault fault_sum)

variable {P : Param} {m l t : ℕ}

theorem Levels.remaining (h : Levels P.M P.L P.J) (ht : t < P.J) :
    (P.M:ℝ)^60 ≤ P.L / P.M^t := by
  have hm := zero_lt_one.trans h.base
  exact (le_div_iff₀ (by positivity)).2 ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h.base.le (Nat.le_succ t)) (by positivity)).trans
      (h.room (t+1) (mem_Icc.2 ⟨by omega,ht⟩)))

theorem width_extra (h : Levels P.M P.L P.J) (hρ : 1 ≤ P.ρ) (ht : t < P.J)
    (m l : ℕ) :
    width P m t * (P.M:ℝ)^(60*l) ≤ width P (m+l) t := by
  have hm := zero_lt_one.trans h.base
  have hq : 1 ≤ P.L / P.M^t := (one_le_pow₀ h.base.le).trans (h.remaining ht)
  have hx := zero_lt_one.trans_le hq
  rw [width, width, Nat.cast_add, mul_add, Real.rpow_add hx, pow_mul]
  refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) (h.remaining ht) l).trans ?_)
    (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hq (le_mul_of_one_le_left (Nat.cast_nonneg _) hρ)

theorem errors_extra (hp : P.Fits) (hs : P.Small) (h : Levels P.M P.L P.J)
    (hρ : 1 ≤ P.ρ) (hd : m + l ≤ P.d) :
    errors P m * (P.M:ℝ)^(60*l) ≤ 1 := by
  rw [errors, sum_mul]
  refine le_trans (sum_le_sum ?_) (fault_sum hp hs h.low hd)
  intro t ht
  have hf : 0 ≤ fault P (t+1) := by
    have := hp.one
    have : 0 < P.cut (t+1) := hp.M_pos.trans_le (hp.cut_ge _)
    unfold fault
    positivity
  rw [mul_assoc, mul_assoc (fault _ _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (width_extra h hρ (mem_Ico.1 ht).2 _ _) hf) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge
end
