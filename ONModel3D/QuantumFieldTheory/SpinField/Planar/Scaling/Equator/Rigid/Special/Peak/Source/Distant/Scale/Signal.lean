module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Record the permitted aperture losses separately from the
attenuation of the remote source and the small exponent of the
scalar calibration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Scale

open Real Set Filter
variable {δ k r X H K B T φ : ℝ}
def signal (δ H k : ℝ) := H*k^δ

def thin (δ k : ℝ) := k^(-(17/4:ℝ)+δ)

def inner (δ H k r : ℝ) := H^2*k^(8*δ)*r^(-(3:ℝ))

def outer (δ H X k : ℝ) := H^2*X^(9/8:ℝ)*k^(-4-2*δ)

structure Range (δ k : ℝ) : Prop where
  small : δ ∈ Ioc (0:ℝ) (1/1000)
  mark : 1 ≤ k

namespace Range

variable (h : Range δ k)
include h

theorem pos : 0 < k := one_pos.trans_le h.mark

theorem unit (hH : 1 ≤ H) : 1 ≤ signal δ H k :=
  one_le_mul_of_one_le_of_one_le hH (one_le_rpow h.mark h.small.1.le)

theorem decay : thin δ k ∈ Ioc (0:ℝ) 1 :=
  ⟨rpow_pos_of_pos h.pos _,rpow_le_one_of_one_le_of_nonpos h.mark
    (by linarith only [h.small.2])⟩

theorem volume (hr : 1 ≤ r) (hk : r ≤ k) : thin δ k*r^3 ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (one_pos.trans_le hr).le hk _) h.decay.1.le).trans ?_
  unfold thin
  rw [← rpow_natCast,← rpow_add h.pos]
  exact rpow_le_one_of_one_le_of_nonpos h.mark (by push_cast; linarith only [h.small.2])

theorem total (hX : 1 ≤ X) :
    signal δ H k ^ 2 * thin δ k * k^δ ≤ outer δ H X k := by
  rw [signal,mul_pow,← rpow_mul_natCast h.pos.le,thin,mul_assoc,mul_assoc,
    ← rpow_add h.pos,← rpow_add h.pos,outer,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg H)
  exact (rpow_le_rpow_of_exponent_le h.mark (by push_cast; linarith only [h.small.2] :
    _ ≤ -4-2*δ)).trans (le_mul_of_one_le_left (rpow_nonneg h.pos.le _) (one_le_rpow hX (by norm_num)))

end Range

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Scale
end
