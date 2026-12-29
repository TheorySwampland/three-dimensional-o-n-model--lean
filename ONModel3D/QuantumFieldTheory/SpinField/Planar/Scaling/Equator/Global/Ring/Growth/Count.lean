module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Count the blocks in the enlargement of a finite rectangular test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Growth

theorem count {w h : ℝ} (hw : 0 < w) (hh : 0 < h) :
    ∃ n : ℕ, h ≤ 8 * (2^n * w) ∧ (n:ℝ) + 1 ≤ 2 * (1 + Real.log (1 + h / w)) := by
  have hp := div_pos hh hw
  have hex : ∃ n : ℕ, h / w ≤ (2:ℝ)^n := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (h / w) (by norm_num : (1:ℝ) < 2)
    exact ⟨n,hn.le⟩
  have hn : h / w ≤ (2:ℝ)^Nat.find hex := Nat.find_spec hex
  refine ⟨Nat.find hex, ?_, ?_⟩
  · linarith only [(div_le_iff₀ hw).mp hn,hh]
  by_cases he : Nat.find hex = 0
  · rw [he,Nat.cast_zero]
    linarith only [Real.log_nonneg (show 1 ≤ 1 + h/w by linarith)]
  have hlo : (2:ℝ)^(Nat.find hex - 1) < h/w :=
    lt_of_not_ge (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero he) Nat.one_pos))
  have ha := Real.log_le_log (by positivity)
    (show (2:ℝ)^(Nat.find hex - 1) ≤ 1 + h/w by linarith)
  rw [Real.log_pow] at ha
  have hb : 1/2 ≤ Real.log 2 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at ht
    linarith
  have hc := (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ)
    (Nat.find hex - 1))).trans ha
  rw [Nat.cast_sub (Nat.pos_of_ne_zero he),Nat.cast_one] at hc
  linarith only [hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Growth
