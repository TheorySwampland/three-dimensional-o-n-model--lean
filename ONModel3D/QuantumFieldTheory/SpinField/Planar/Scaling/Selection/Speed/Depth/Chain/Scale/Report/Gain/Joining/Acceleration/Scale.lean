module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose the rate only after the low band has been fixed. A
third of the strict spectral gap is enough for the simultaneous
update. The rate strictly beats the prescribed power by one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

def boost (b D : ℝ) := b ^ (D-3)
def slack (b D γ : ℝ) := b ^ (-((γ-D)/3))
def rate (b D γ : ℝ) := (boost b D)⁻¹ * slack b D γ

def cost (C : ℝ) := C * (1 + 2*C) + 2 + C

structure Budget (M : ℕ) (C b D γ : ℝ) : Prop where
  one : 1 ≤ C
  large : 1 < b
  low : (M:ℝ) + 4 ≤ D
  gap : D < γ
  room : cost C * slack b D γ ≤ 1/2

variable {M : ℕ} {C b D γ : ℝ}

theorem threshold (hC : 1 ≤ C) (hD : (M:ℝ) + 4 ≤ D) (hγ : D < γ) :
    ∀ᶠ b : ℝ in atTop, Budget M C b D γ := by
  have ht := (tendsto_rpow_neg_atTop (by linarith : 0 < (γ-D)/3)).const_mul (cost C)
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop 1,ht.eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
    with b hb he
  exact ⟨hC,hb,hD,hγ,he⟩

namespace Budget
variable (h : Budget M C b D γ)
include h

theorem pos : 0 < b := one_pos.trans h.large

theorem nonneg : 0 ≤ C := zero_le_one.trans h.one

theorem slack_pos : 0 < slack b D γ := Real.rpow_pos_of_pos h.pos _

theorem boost_pos : 0 < boost b D := Real.rpow_pos_of_pos h.pos _

theorem rate_pos : 0 < rate b D γ := mul_pos (inv_pos.mpr h.boost_pos) h.slack_pos

theorem fast : rate b D γ < ((b:ℝ)^(M+1))⁻¹ := by
  rw [rate,boost,slack,← Real.rpow_natCast,← Real.rpow_neg h.pos.le,
    ← Real.rpow_neg h.pos.le,← Real.rpow_add h.pos]
  apply Real.rpow_lt_rpow_of_exponent_lt h.large
  push_cast
  linarith only [h.low,h.gap]

theorem short : rate b D γ ≤ 1 :=
  h.fast.le.trans (inv_le_one_of_one_le₀ (one_le_pow₀ h.large.le))

theorem small : C * slack b D γ ≤ 1 := by
  have := h.nonneg
  have hc : C ≤ cost C := le_add_of_nonneg_left (by positivity)
  exact (mul_le_mul_of_nonneg_right hc h.slack_pos.le).trans (h.room.trans (by norm_num))

theorem low_cost : (1+2*C)*slack b D γ ≤ 1/2 := by
  have := h.nonneg
  have hh : 1+2*C ≤ cost C :=
    (le_mul_of_one_le_left (by positivity) h.one).trans
      ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans (le_add_of_nonneg_right this))
  exact (mul_le_mul_of_nonneg_right hh h.slack_pos.le).trans h.room

theorem back : boost b D * rate b D γ = slack b D γ :=
  mul_inv_cancel_left₀ h.boost_pos.ne' _

theorem forward : C * b ^ (3-γ) ≤ slack b D γ * rate b D γ := by
  have he : b ^ (3-γ) = slack b D γ * (slack b D γ * rate b D γ) := by
    rw [rate,boost,slack,← Real.rpow_neg h.pos.le,← Real.rpow_add h.pos,
      ← Real.rpow_add h.pos,← Real.rpow_add h.pos]
    congr 1
    ring
  rw [he,← mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg h.slack_pos.le h.rate_pos.le) h.small

end Budget
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
