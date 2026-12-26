module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Signal
public import ONModel3D.StatisticalMechanics.Cylinder.Band.Moment
import Mathlib.Tactic

/-! The even time difference has Fourier multiplier with squared
modulus four times the squared sine. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open FixedCenter.Large.Spectrum (angle wind wind_phase phase)
open Cyclic (coeff)
open Finset

variable {N L : ℕ+} {n : ℕ} [NeZero n]

theorem wind_even (h : ZMod n) (j : ℕ) :
    wind h ((2*j:ℕ) : ZMod n) = wind h 2 ^ j := by
  rw [wind,wind,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
  push_cast
  ring_nf

theorem wind_difference (h : ZMod n) :
    ‖wind h 2 - 1‖ ^ 2 = 4 * Real.sin (angle h) ^ 2 := by
  have he := wind_phase h 2
  norm_num at he
  rw [he,phase,mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,sq_abs,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  ring

theorem signal_difference (h : ZMod n) (k : ℕ) :
    signal (coeff k) (fun j => (↑(2*j.val) : ZMod n)) h = (wind h 2 - 1)^k := by
  rw [sub_eq_add_neg,add_pow,Finset.sum_range,signal]
  refine sum_congr rfl fun j _ => ?_
  rw [wind_even,coeff]
  push_cast
  ring

theorem finiteMoment_eq (L : ℕ+) (β : ℝ) (i : Fin N) (k d n : ℕ) [NeZero n] :
    finiteMoment L β i k d n =
      ∑ h : ZMod n, mode L β i d 0 h * (4 * Real.sin (angle h)^2)^k := by
  have he := cross_signal (L := L) β i (coeff k)
    (fun j => (↑(2*j.val) : ZMod n)) (d:ZMod L.val)
  refine he.trans (sum_congr rfl fun h _ => ?_)
  rw [signal_difference,norm_pow,← pow_mul,Nat.mul_comm k, pow_mul,wind_difference]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
