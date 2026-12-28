module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.ErrorMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At a fixed expansion of the trial window, the cost of changing
the second-harmonic scale is uniform. The ordinary geometric square
fits in the target two-harmonic budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial axial_pos betaChi_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Plan.Scale

variable {ν μ η : State} {o : Site} {α C K N h x A B H : ℝ} {l d q r p : ℕ}

theorem square_le_cost (a : Growth ν α C) (hl : 1 ≤ l) (hd : l ≤ d) :
    ((l : ℝ) / d) ^ 2 ≤ C ^ 3 * cost ν l d := by
  have hL : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hD : 0 < (d : ℝ) := Nat.cast_pos.mpr (hl.trans hd)
  have hf := (one_le_div hL).mpr (Nat.cast_le.mpr hd)
  have ht := a.constant_pos
  have he := mul_le_mul (a.relative_upper hl hd) (a.harmonic l d hl hd)
    (div_pos (amplitude_pos a.free _) (amplitude_pos a.free _)).le (by positivity)
  rw [mul_mul_mul_comm (C ^ 2), ← Real.rpow_add (div_pos hD hL)] at he
  have hh := he.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hf
      (show 1 / 2 - 2 * α + (3 / 2 - α) ≤ (2 : ℝ) by linarith only [a.pos])) (by positivity))
  rw [Real.rpow_two] at hh
  have ha := axial_pos a.free l
  have hb := axial_pos a.free d
  have hc := amplitude_pos a.free l
  have hi := amplitude_pos a.free d
  have hm := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ ((l : ℝ) / d) ^ 2 * cost ν l d from
      mul_nonneg (sq_nonneg _) (cost_nonneg a.free _ _))
  rw [relative_ratio] at hm
  unfold cost at hm ⊢
  convert hm using 1 <;> field_simp

theorem enlarge (a : Growth ν α C) (hl : 1 ≤ l) (hq : 1 ≤ q) :
    amplitude ν l / amplitude ν (q * l + 1) ≤ C * ((q : ℝ) + 1) ^ 2 := by
  have hL : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hs := Nat.le_mul_of_pos_left l hq
  have ht : l ≤ q * l + 1 := by omega
  have hm := (one_le_div hL).mpr (Nat.cast_le.mpr ht)
  refine (a.harmonic _ _ hl ht).trans (mul_le_mul_of_nonneg_left ?_ a.constant_pos.le)
  refine (Real.rpow_le_rpow_of_exponent_le hm
    (show 3 / 2 - α ≤ (2 : ℝ) by linarith only [a.pos])).trans ?_
  rw [Real.rpow_two]
  apply pow_le_pow_left₀ (by positivity) _ 2
  rw [div_le_iff₀ hL, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  linarith only [(Nat.one_le_cast.mpr hl : (1 : ℝ) ≤ l)]

theorem small (a : Growth ν α C) (hl : 1 ≤ l) (hq : 1 ≤ q)
    (hq' : 4 * C * K ^ 2 ≤ q)
    (hr : FirstRate ν o l (q * l) K) (μ : State) :
    harmonic betaChi μ (move o (box (q * l))) (move o (box l)) 1 ≤ 1 / 8 := by
  have hs := Nat.le_mul_of_pos_left l hq
  have hL : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hm := a.magnetic l (q * l) hl hs
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ hL.ne'] at hm
  have hc := a.constant_pos
  have h₁ : 4 * C * K ^ 2 ≤ C * (axial ν l / axial ν (q * l)) := by
    refine hq'.trans (le_trans ?_ hm)
    exact Real.self_le_rpow_of_one_le (Nat.one_le_cast.mpr hq) (le_add_of_nonneg_right a.pos.le)
  have h₂ : 4 * K ^ 2 ≤ axial ν l / axial ν (q * l) :=
    le_of_mul_le_mul_left (by linarith only [h₁] : C * (4 * K ^ 2) ≤ _) hc
  have h₃ : K * leg ν (q * l) / leg ν l ≤ 1 / 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [div_pow, mul_pow, leg_sq a.free, leg_sq a.free, div_le_iff₀ (axial_pos a.free _)]
    rw [le_div_iff₀ (axial_pos a.free _)] at h₂
    linarith only [h₂]
  linarith only [(hr.actual μ hs).trans h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar
end
