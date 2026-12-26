module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.End.Choice

/-! The two-dimensional count absorbs the polynomial cost of the larger label budget. -/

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

def fixed (H C b : ℝ) := max 1 (H^6 * Rough.cost b * C^7000)

theorem fixed_one (H C b : ℝ) : 1 ≤ fixed H C b := le_max_left _ _

theorem power (h : Size l X) (hη : 0 ≤ η) (ε : ℝ) :
    (l:ℝ)^28008 * X^3 * X^(3*slack+6*ε) * X^(-1+2*η) ≤
      X^(6*(ε+η)-1/10^6) * chargePower X := by
  have hx := zero_lt_one.trans h.ratio
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h.upper 28008)
      (pow_nonneg hx.le 3)) (by positivity)) (by positivity)).trans ?_
  rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_natCast X 3,chargePower,
    ← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_add hx]
  refine Real.rpow_le_rpow_of_exponent_le h.ratio.le ?_
  norm_num [slack]
  linarith

theorem paid_rate (h : Size l X) (hη : 0 ≤ η) (ε : ℝ) (hb : 0 ≤ b) (H C : ℝ) :
    (H*l)^6 * X^3 * ((Rough.cost b * X^(3*slack+6*ε)) *
      ((l:ℝ)^2 * ((C*((l^4:ℕ):ℝ))^7000 * X^(-1+2*η)))) ≤
      fixed H C b * X^(6*(ε+η)-1/10^6) * chargePower X := by
  have hx := zero_lt_one.trans h.ratio
  have hr := zero_le_one.trans (Rough.cost_one hb)
  have hc := zero_le_one.trans (fixed_one H C b)
  rw [mul_assoc (fixed H C b)]
  refine le_trans (le_of_eq ?_) (mul_le_mul (le_max_right _ _) (power h hη ε)
    (by positivity) (by positivity))
  rw [Nat.cast_pow]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
