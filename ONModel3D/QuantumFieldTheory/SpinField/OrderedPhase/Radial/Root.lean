module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scalar step of continuity/small.md, lines 41–58.
At the center the fourth harmonic is strictly negative. A second
parameter above both linear roots isolates the longitudinal square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

def center (N k : ℝ) : ℝ := (k + 2) / (N + 4)

def fourth (N k u : ℝ) : ℝ :=
  u^2 - 2 * center N k * u + k * (k + 2) / ((N + 2) * (N + 4))

variable {N k : ℝ}

theorem center_mem (hN : 1 < N) (hk : 0 < k) (hkn : k < N) :
    center N k ∈ Set.Ioo (0 : ℝ) 1 := by
  have hn := zero_lt_one.trans hN
  exact ⟨by unfold center; positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem fourth_center_ne (hN : 1 < N) (hk : 0 < k) (hkn : k < N) :
    fourth N k (center N k) ≠ 0 := by
  have hn := zero_lt_one.trans hN
  have he : fourth N k (center N k) =
      -(2 * (k + 2) * (N - k + 2) / ((N + 2) * (N + 4)^2)) := by
    unfold fourth center
    field_simp
    ring
  rw [he]
  have hp := sub_pos.mpr hkn
  exact neg_ne_zero.mpr (by positivity)

theorem fourth_one_pos (hN : 1 < N) (_hk : 0 < k) (hkn : k < N) :
    0 < fourth N k 1 := by
  have hn := zero_lt_one.trans hN
  have he : fourth N k 1 = (N - k) * (N - k + 2) / ((N + 2) * (N + 4)) := by
    unfold fourth center
    field_simp
    ring
  rw [he]
  have hp := sub_pos.mpr hkn
  positivity

theorem longitudinal_square_zero {a₂ a₄ b A : ℝ} (hN : 1 < N) (hk : 0 < k) (hkn : k < N)
    (ha₂ : 0 < a₂) (ha₄ : 0 < a₄)
    (h : ∀ u ∈ Set.Ioo (0 : ℝ) 1, b * fourth N k u =
      2 * (a₄ / a₂) * (u - center N k) * (((N*u-k)/(N-1)) * A)) :
    A = 0 := by
  have hc := center_mem hN hk hkn
  have h₀ := h _ hc
  rw [sub_self, mul_zero, zero_mul] at h₀
  have hb := (mul_eq_zero.mp h₀).resolve_right (fourth_center_ne hN hk hkn)
  have hn := zero_lt_one.trans hN
  obtain ⟨u, hu, hu'⟩ := exists_between (max_lt hc.2 ((div_lt_one hn).mpr hkn))
  obtain ⟨huc, huk⟩ := max_lt_iff.mp hu
  have h₁ := h u ⟨hc.1.trans huc, hu'⟩
  rw [hb, zero_mul, ← mul_assoc] at h₁
  have hp := sub_pos.mpr huc
  have hq : 0 < N*u-k := sub_pos.mpr (by rw [mul_comm]; exact (div_lt_iff₀ hn).mp huk)
  have hr := sub_pos.mpr hN
  exact (mul_eq_zero.mp h₁.symm).resolve_left (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
