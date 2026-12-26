module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Width

/-! Position the finest and coarsest bins using the slack and the
magnetization. Ceiling to a dyadic length loses less than a factor of two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank

open Filter PhaseDiagram Moderate
open Finset
open scoped Topology

variable {p L M : ℝ} {n b m j : ℕ}

private theorem dyadic_above {x : ℝ} (hx : 1 ≤ x) :
    ∃ k, x ≤ radius k ∧ radius k < 2 * x := by
  obtain ⟨k, ha, hb⟩ := exists_nat_pow_near hx one_lt_two
  rcases ha.eq_or_lt with he | hl
  · exact ⟨k, he.ge, he.trans_lt (by linarith only [hx])⟩
  · exact ⟨k+1, hb.le, by rw [radius_succ, radius]; linarith only [hl]⟩

structure Spacing (L M : ℝ) (n b m : ℕ) : Prop where
  slack : 1024 ≤ L
  field : 0 < M
  lower : L ≤ radius b
  upper : radius b < 2 * L
  left : L^4 / M^2 ≤ radius m
  right : radius m < 2 * (L^4 / M^2)
  fits : b + m ≤ n

theorem Suitable.spacing (h : Suitable p L M) (hl : 1 / √p ≤ radius n * 2) :
    ∃ b m, Spacing L M n b m := by
  have hL : 1 ≤ L := by linarith only [h.slack]
  have hM := h.field
  obtain ⟨b, hb, hb'⟩ := dyadic_above hL
  have hm : 1 ≤ L^4 / M^2 := by
    exact (one_le_div (by positivity)).mpr
      ((pow_le_one₀ hM.le h.unit).trans (one_le_pow₀ hL))
  obtain ⟨m, hm, hm'⟩ := dyadic_above hm
  refine ⟨b, m, h.slack, h.field, hb, hb', hm, hm', ?_⟩
  have hr : radius (b+m) < radius (n+1) := by
    rw [radius_add, radius_succ]
    refine lt_of_lt_of_le ?_ (h.room.trans hl)
    have he : 4 * L^5 / M^2 = (2*L) * (2 * (L^4/M^2)) := by ring
    rw [he]
    exact mul_lt_mul_of_pos_of_nonneg' hb' hm'.le (radius_pos _) (by linarith only [hL])
  by_contra! h'
  exact hr.not_ge (radius_mono h')

namespace Spacing

theorem positive (h : Spacing L M n b m) : 0 < L := by linarith only [h.slack]

theorem length (h : Spacing L M n b m) : radius (b+m) ≤ 4 * L^5 / M^2 := by
  rw [radius_add, show 4 * L^5 / M^2 = (2*L) * (2 * (L^4/M^2)) by ring]
  exact mul_le_mul h.upper.le h.right.le (radius_pos _).le (by have := h.positive; positivity)

theorem start (b m : ℕ) : width (radius b) (b+m) 0 = 1 / radius m := by
  have := radius_pos b
  have := radius_pos m
  rw [width, Nat.sub_zero, radius_add]
  field_simp

theorem stop (b m : ℕ) : width (radius b) (b+m) m = 1 := by
  rw [width, Nat.add_sub_cancel, div_self (radius_pos _).ne']

theorem start_le (h : Spacing L M n b m) :
    √(width (radius b) (b+m) 0) ≤ M / L^2 := by
  have hL := h.positive
  have hM := h.field
  have hr := radius_pos m
  rw [start, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have ha := h.left
  field_simp at ha ⊢
  linarith only [ha]

theorem lower_le (h : Spacing L M n b m) (j : ℕ) :
    M / L^4 ≤ √(width (radius b) (b+m) j) := by
  have hL := h.positive
  have hM := h.field
  have hr := radius_pos m
  refine le_trans ?_ (Real.sqrt_le_sqrt
    (width_mono (radius_pos b).le (b+m) (Nat.zero_le j)))
  rw [start]
  refine Real.le_sqrt_of_sq_le ?_
  have ha := h.right.le
  have hb : 2 * L^4 ≤ L^8 := by
    have h₁ : 1 ≤ L := by linarith only [h.slack]
    have h₂ : 2 ≤ L^4 := le_trans (by linarith only [h.slack]) (le_self_pow₀ h₁ (by decide))
    exact (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ L^4)).trans_eq (by ring)
  field_simp at ha ⊢
  linarith only [ha, hb]

theorem upper_le (hj : j ≤ m) (b : ℕ) : √(width (radius b) (b+m) j) ≤ 2 := by
  have h := Real.sqrt_le_sqrt (width_mono (radius_pos b).le (b+m) hj)
  rw [stop, Real.sqrt_one] at h
  exact h.trans one_le_two

end Spacing

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank
end
