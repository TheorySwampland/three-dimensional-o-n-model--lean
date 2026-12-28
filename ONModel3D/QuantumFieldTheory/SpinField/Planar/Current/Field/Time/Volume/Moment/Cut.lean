module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment.Frame

/-! Choose a clock threshold at the requested power of the
scale ratio. The high moment absorbs the number of endpoints in
the enclosing frame for every larger moment order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment

open MeasureTheory NonGaussian
open Bridge.Chain (see)
open Bridge.Chain.Adaptive (axisStep tile tiles)
open Twist.Row.Retain (Arrival)
open Twist.Row.Retain.Calm (Indexed domain state)
open Relative.Probe (frame base)
open Relative (duration duration_pos block)

variable {S : Arrival} {k i m M : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {ρ : ℝ}

def factor (k i m : ℕ) := ((2:ℝ)^k / 2^i) ^ (3 / (m:ℝ))

theorem factor_pos (k i m : ℕ) : 0 < factor k i m := by unfold factor; positivity

theorem factor_cover (hi : i ≤ k) (hm : 1 ≤ m) (hM : m ≤ M) :
    ((2:ℝ)^k / 2^i)^3 ≤ factor k i m ^ M := by
  have hr : (1:ℝ) ≤ 2^k / 2^i :=
    (one_le_div (by positivity)).mpr (pow_le_pow_right₀ one_le_two hi)
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [factor, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast _ 3]
  refine Real.rpow_le_rpow_of_exponent_le hr ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hm']
  push_cast
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hM) (by norm_num)

theorem Intact.cut (u : Intact S k) (hν : IsFreeBoundaryState betaChi ν) (ρ : ℝ)
    (hi : i ≤ k) (hm : 1 ≤ m) (hM : m ≤ M) :
    let κ := factor k i m * duration ν ρ i
    (κ^(M-1))⁻¹ * ((box (3*2^k)).card * Relative.scale ν ρ M i) ≤
      ((2:ℝ)^5)^3 * κ := by
  intro κ
  have hd := duration_pos hν ρ i
  have hκ := mul_pos (factor_pos k i m) hd
  have hcard : ((box (3*2^k)).card : ℝ) ≤ (frame S.o k).card :=
    Nat.cast_le.mpr (Finset.card_le_card u.inside)
  rw [frame, Relative.block_card, pow_add, mul_pow] at hcard
  have hp : ((2:ℝ)^5)^3 * ((2:ℝ)^k / 2^i)^3 * duration ν ρ i ^ M ≤
      ((2:ℝ)^5)^3 * κ^M := by
    rw [show κ = _ * _ from rfl, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (factor_cover hi hm hM)
      (by positivity)) (by positivity)
  rw [← div_eq_inv_mul, div_le_iff₀ (pow_pos hκ _), mul_assoc, ← pow_succ',
    Nat.sub_add_cancel (hm.trans hM)]
  refine (mul_le_mul_of_nonneg_right hcard (Relative.scale_pos hν ρ M i).le).trans
    (le_trans (le_of_eq ?_) hp)
  rw [Relative.scale, div_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Moment
end
