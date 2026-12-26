module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Rough.Side
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Point.Bound

/-! Simultaneous choice of both level counts and the label budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset
open Merge (Levels)

variable {n g W R : ℕ} {X : ℝ}

structure Size (n : ℕ) (X : ℝ) : Prop where
  base : 15 ≤ n
  ratio : 1 < X
  lower : 2 * X^slack ≤ (n:ℝ)
  upper : (n:ℝ) ≤ X^(2*slack)

namespace Size
variable (h : Size n X)
include h

theorem one : 1 ≤ (n:ℝ) := by have := h.base; exact_mod_cast (show 1 ≤ n by omega)
theorem more : 15 ≤ (n:ℝ) := by exact_mod_cast h.base

theorem power : (n:ℝ) ≤ (n:ℝ)^20 := le_self_pow₀ h.one (by decide)
theorem small : X^slack ≤ (n:ℝ)^20 := by
  have hx := Real.one_le_rpow h.ratio.le slack_pos.le
  exact le_trans (by linarith [h.lower]) h.power

theorem large : ((n:ℝ)^20)^61 ≤ step X := by
  have hx := h.ratio.le
  refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h.upper 20) 61).trans ?_
  rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul_natCast (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num [slack])

theorem levels {W : ℝ} (hw : 1 ≤ W) :
    ∃ J K, Levels ((n:ℝ)^20) W J ∧ Levels ((n:ℝ)^20) (W * top X) K := by
  have hb : 1 < (n:ℝ)^20 := by linarith [h.more,h.power]
  obtain ⟨J,hj⟩ := Merge.exists_levels hb hw
  obtain ⟨K,hk⟩ := Merge.exists_levels hb
    (hw.trans (le_mul_of_one_le_right (by linarith) (top_ge h.ratio.le)))
  exact ⟨J,K,hj,hk⟩

end Size

theorem Size.gap (h : Size n (R/W)) (hs : Rough.Scales g W R slack) {m : ℕ} (hm : n ≤ m) :
    ⌊(W:ℝ) / (m:ℝ)^20⌋₊ ≤ g := by
  have he := h.small.trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hm) 20)
  have hm' := h.one.trans (Nat.cast_le.mpr hm : (n:ℝ) ≤ m)
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ (by positivity)]
  exact hs.gap_mul.trans (mul_le_mul_of_nonneg_left he (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
