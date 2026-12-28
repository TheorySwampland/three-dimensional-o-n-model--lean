module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose one intermediate integer scale for a smoothed square
estimate. The high difference and the low spatial moment recover
the same second-order ratio at this scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing

open Filter

namespace Round

variable {β ξ M : ℝ} {p b r d : ℕ}

def loss (β : ℝ) := 1 - 2/β

theorem loss_pos (hb : 2 < β) : 0 < loss β :=
  sub_pos.mpr ((div_lt_one (zero_lt_two.trans hb)).mpr hb)

theorem loss_le (hb : 2 < β) : loss β ≤ 1 :=
  sub_le_self _ (div_nonneg zero_le_two (zero_lt_two.trans hb).le)

theorem order (hb : 2 < β) (p : ℕ) :
    ∃ b : ℕ, 1 ≤ b ∧ 2 * (p:ℝ) ≤ loss β * b := by
  obtain ⟨n,hn⟩ := exists_nat_ge (2 * (p:ℝ) / loss β)
  exact ⟨max 1 n,le_max_left _ _,(div_le_iff₀' (loss_pos hb)).mp
    (hn.trans (Nat.cast_le.mpr (le_max_right _ _)))⟩

theorem threshold (hb : 2 < β) (b k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ z ≥ M, (k:ℝ) * (b:ℝ) ≤ z^(loss β) := by
  obtain ⟨x,hx⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (loss_pos hb)).eventually_ge_atTop ((k:ℝ) * (b:ℝ)))
  exact ⟨max 1 x,le_max_left ..,fun z hz => hx z ((le_max_right _ _).trans hz)⟩

private theorem low {r d s z : ℝ} (hb : 2 < β) (hr : 0 < r) (hd : 0 < d)
    (hz : z = d/r) (hs : 0 < s) (hh : d/z^(loss β)/2 < s) :
    (r/s)^β ≤ (2:ℝ)^β * (r/d)^2 := by
  have hp : 0 < z := hz.symm ▸ div_pos hd hr
  have hβ := zero_lt_two.trans hb
  have he := Real.rpow_pos_of_pos hp (loss β)
  have hl : r/s ≤ 2/z^(1-loss β) := by
    rw [Real.rpow_sub hp,Real.rpow_one,div_div_eq_mul_div,div_le_div_iff₀ hs hp]
    rw [div_lt_iff₀ (by norm_num),div_lt_iff₀ he] at hh
    rw [show r*z=d by rw [hz,mul_div_cancel₀ _ hr.ne']]
    exact hh.le.trans_eq (by ring)
  refine (Real.rpow_le_rpow (div_pos hr hs).le hl (zero_lt_two.trans hb).le).trans_eq ?_
  rw [Real.div_rpow zero_le_two (by positivity),← Real.rpow_mul hp.le,
    show (1-loss β)*β = 2 by unfold loss; field_simp; ring,Real.rpow_two,hz]
  field_simp

private theorem high {r d s z : ℝ} (hd : 0 < d)
    (hz : z = d/r) (hz' : 1 ≤ z) (hs : 0 ≤ s) (hu : s ≤ d/z^ξ)
    (ho : 2 * (p:ℝ) ≤ ξ * b) :
    (s/d)^b ≤ ((r/d)^2)^p := by
  have hp := zero_lt_one.trans_le hz'
  have he := Real.rpow_pos_of_pos hp ξ
  have hl : s/d ≤ 1/z^ξ := by
    rw [div_le_div_iff₀ hd he,one_mul]
    exact (le_div_iff₀ he).mp hu

  refine (pow_le_pow_left₀ (div_nonneg hs hd.le) hl b).trans ?_
  rw [one_div,inv_pow,← Real.rpow_mul_natCast hp.le]
  refine (inv_anti₀ (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hz' ho)).trans_eq ?_
  rw [Real.rpow_mul_natCast hp.le,Real.rpow_two,hz,← inv_pow,← inv_pow,inv_div]

theorem choose {k : ℕ} (hb : 2 < β) (hr : 1 ≤ r) (hd : r ≤ d)
    (ho : 2 * (p:ℝ) ≤ loss β * b) (ht : (k:ℝ) * (b:ℝ) ≤ ((d:ℝ)/r)^loss β) :
    ∃ s : ℕ, 1 ≤ s ∧ k*b*s ≤ d ∧
      ((r:ℝ)/s)^β ≤ (2:ℝ)^β * ((r:ℝ)/d)^2 ∧
      ((s:ℝ)/d)^b ≤ (((r:ℝ)/d)^2)^p := by
  let z := (d:ℝ)/r
  have hr' : 0 < (r:ℝ) := by positivity
  have hd' := hr'.trans_le (Nat.cast_le.mpr hd)
  have hz : 1 ≤ z := (one_le_div hr').mpr (Nat.cast_le.mpr hd)
  have hp := zero_lt_one.trans_le hz
  have he := Real.rpow_pos_of_pos hp (loss β)
  have ha : 1 ≤ (d:ℝ)/z^(loss β) := by
    rw [one_le_div he]
    exact (Real.rpow_le_self_of_one_le hz (loss_le hb)).trans
      (div_le_self hd'.le (Nat.one_le_cast.mpr hr))
  let s := ⌊(d:ℝ)/z^(loss β)⌋₊
  have hs : 1 ≤ s := (Nat.one_le_floor_iff _).mpr ha
  have hu := Nat.floor_le (zero_le_one.trans ha)

  refine ⟨s,hs,?_,low (z := z) hb hr' hd' rfl (Nat.cast_pos.mpr hs)
    (Nat.div_two_lt_floor ha),high hd' rfl hz (Nat.cast_nonneg _) hu ho⟩
  have h : (k:ℝ) * (b:ℝ) * s ≤ d :=
    (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg s)).trans ((le_div_iff₀' he).mp hu)
  exact_mod_cast h

end Round

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing
end
