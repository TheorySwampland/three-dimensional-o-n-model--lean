module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.End.Power

/-! Summation over the grids pays the weak-component allowance at every large ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset MeasureTheory
open Price renaming coarse → cutTo
open Cumulant.Count (kernel)
open Table.Partition (Within)
open Box (ends shifted)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {C Y ε b : ℝ} {W R g l k K : ℕ}

variable {H X η : ℝ} {m t : ℕ}

theorem charge_rate (hs : Rough.Scales g W R slack) (h : Size l (R/W)) (hd : 2*m ≤ l)
    (hr : 0 < double i j ν R) (hη : 0 ≤ η) (ε : ℝ) (hb : 0 ≤ b) (H C : ℝ) :
    (H*l)^6 * (R/W:ℝ)^3 *
      Test.charge i j ν R (l^4) W C (double i j ν R * (R/W)^(1+η)) b slack ε m ≤
      fixed H C b * (R/W:ℝ)^(6*(ε+η)-1/10^6) * chargePower (R/W) := by
  rw [Test.charge,Test.rate,hs.rate hr]
  have hx := h.ratio
  have hc := Rough.cost_one hb
  refine le_trans ?_ (paid_rate h hη ε hb H C)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hd) _) (by positivity))
    (by positivity)) (by positivity)

theorem pay {V P T : ℝ} (hx : 1 ≤ X) (hp : 1 ≤ P) (ht : 0 ≤ T)
    (hb : (H*l)^6 * X^3 * T ≤ P * X^(6*(ε+η)-1/10^6) * chargePower X)
    (hc : V * chargePower X ^ m ≤ (H*l)^(6*m) * X^(3*m) * T^m) (t : ℕ) :
    V ≤ Mirror.allowance 6 (1/10^6) X (P * X^(6*(ε+η))) (X^(6:ℝ)) m t := by
  have hx' := zero_lt_one.trans_le hx
  have hv : 0 < chargePower X := by unfold chargePower; positivity
  rw [pow_mul,pow_mul,← mul_pow,← mul_pow] at hc
  have he := hc.trans (pow_le_pow_left₀ (by positivity) hb m)
  rw [mul_pow _ (chargePower X)] at he
  have hh := le_of_mul_le_mul_right he (pow_pos hv m)
  rw [mul_pow,← Real.rpow_mul_natCast hx'.le] at hh
  refine hh.trans (le_trans ?_ (Rough.allowance_lower hx (by norm_num) (by norm_num) hp m t))
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
    (le_add_of_nonneg_right (by positivity))) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
