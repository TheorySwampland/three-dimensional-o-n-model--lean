module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Scale
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Factorial

/-! The factorial pays for all subsets, the polynomial number of pieces, and the
minimum allowed radius. The exponent left after these payments is at least 0.03. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Filter


namespace Trial

variable {r t : ℕ} {v : ℝ}

theorem factorial (r : ℕ) : (Real.sqrt r)^r ≤ (2:ℝ)^r * Real.sqrt r.factorial := by
  refine le_of_pow_le_pow_left₀ (show 2 ≠ 0 from two_ne_zero) (by positivity) ?_
  rw [← pow_mul,mul_comm r 2,pow_mul,Real.sq_sqrt (Nat.cast_nonneg _),mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _),← pow_mul,mul_comm r 2,pow_mul]
  exact (Table.pow_le_factorial r).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (Nat.cast_nonneg _))

theorem power_split (hr : 1 ≤ r) :
    (r:ℝ)^(0.07 * (r:ℝ)) * baseSize r =
      target r * ((Real.sqrt r)^r * ((r:ℝ)^(-0.03:ℝ))^r) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  unfold baseSize target
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hr'.le,← Real.rpow_mul_natCast hr'.le,
    ← Real.rpow_add hr',← Real.rpow_add hr',← Real.rpow_add hr']
  congr 1
  ring

theorem overhead (hr : 1 ≤ r) (ht : 525 * (t:ℝ) + 1 ≤ 0.04 * (r:ℝ))
    (he : 16 ≤ (r:ℝ) ^ (0.03:ℝ)) (h₁ : 16 ≤ (r:ℝ)) :
    16 * ((r:ℝ)^t)^525 * 16^r ≤ (r:ℝ)^(0.07 * (r:ℝ)) := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have ha : 16 * ((r:ℝ)^t)^525 ≤ (r:ℝ) ^ (0.04 * (r:ℝ)) := by
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
    rw [← pow_mul,mul_comm,← pow_succ,← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hr' ?_
    push_cast
    linarith
  have hb : (16:ℝ)^r ≤ (r:ℝ)^(0.03 * (r:ℝ)) := by
    rw [Real.rpow_mul_natCast r.cast_nonneg]
    exact pow_le_pow_left₀ (by norm_num) he _
  refine (mul_le_mul ha hb (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (zero_lt_one.trans_le hr')]
  congr 1
  ring

theorem pay_scale (hr : 1 ≤ r) (ho : 16 * ((r:ℝ)^t)^525 * 16^r ≤ (r:ℝ)^(0.07 * (r:ℝ)))
    (hv : (r:ℝ)^(-0.03:ℝ) ≤ v) :
    8 * normalize r v * (((r:ℝ)^t)^500*2*pieceSize r (2^r*((r:ℝ)^t)^25)) ≤ target r := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hv' := (Real.rpow_pos_of_pos hr' _).trans_le hv
  have hz : 0 < Real.sqrt (r.factorial) * v^r := by positivity
  have e : 8 * normalize r v * (((r:ℝ)^t)^500*2*pieceSize r (2^r*((r:ℝ)^t)^25)) =
      (16 * ((r:ℝ)^t)^525 * 8^r * baseSize r) / (Real.sqrt (r.factorial) * v^r) := by
    unfold normalize pieceSize fixedSize
    rw [div_eq_mul_inv,show (8:ℝ) = 2*2*2 by norm_num,mul_pow,mul_pow]
    ring
  rw [e,div_le_iff₀ hz]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (2:ℝ)^r)
  calc
    _ = 16 * ((r:ℝ)^t)^525 * 16^r * baseSize r := by
      rw [show (16:ℝ)^r = (8:ℝ)^r * 2^r by rw [← mul_pow]; norm_num]
      ring
    _ ≤ (r:ℝ)^(0.07 * (r:ℝ)) * baseSize r :=
      mul_le_mul_of_nonneg_right ho (baseSize_nonneg _)
    _ = _ := power_split hr
    _ ≤ target r * ((2:ℝ)^r * Real.sqrt r.factorial * v^r) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul (factorial r)
        (pow_le_pow_left₀ (by positivity) hv _) (by positivity) (by positivity))
        (by unfold target; positivity)
    _ = _ := by ring

/-- Each fixed polynomial overhead can be used after increasing the starting order. -/
theorem pay_eventually (t : ℕ) : ∀ᶠ r : ℕ in atTop, ∀ v : ℝ, (r:ℝ)^(-0.03:ℝ) ≤ v →
    8 * normalize r v * (((r:ℝ)^t)^500*2*pieceSize r (2^r*((r:ℝ)^t)^25)) ≤ target r := by
  have h₁ := tendsto_natCast_atTop_atTop (R := ℝ)
  have h₂ := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.03)).comp h₁
  filter_upwards [eventually_ge_atTop 1,h₁.eventually (eventually_ge_atTop (16:ℝ)),
    h₁.eventually (eventually_ge_atTop (25*(525*(t:ℝ)+1))),
    h₂.eventually (eventually_ge_atTop (16:ℝ))] with r hr hr' ht he v hv
  exact pay_scale hr (overhead hr (by linarith) he hr') hv

end Trial

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
