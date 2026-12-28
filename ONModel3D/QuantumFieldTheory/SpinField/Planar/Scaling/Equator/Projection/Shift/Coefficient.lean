module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift.Factor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two exponential coefficients for the thermal kernel
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift

open Critical QFTInfra.Foundation Inversion ConformalFieldTheory.Ward
open UniqueCFT.Diamond (minkowski time)
open scoped Real Topology


open scoped InnerProductSpace

def profile (x y : Point 2) : ℝ :=
  center x * center y / 2 - 2 * (x 1 * y 1 + x 2 * y 2)

def rise (x y : Point 2) : ℝ := minus x * plus y / 4
def fall (x y : Point 2) : ℝ := plus x * minus y / 4

variable {x y : Point 2}

theorem rise_pos (hx : x ∈ region) (hy : y ∈ region) : 0 < rise x y :=
  div_pos (mul_pos (minus_pos hx) (plus_pos hy)) (by norm_num)

theorem fall_pos (hx : x ∈ region) (hy : y ∈ region) : 0 < fall x y :=
  div_pos (mul_pos (plus_pos hx) (minus_pos hy)) (by norm_num)

theorem rise_swap (x y : Point 2) : rise y x = fall x y := by rw [rise, fall, mul_comm]
theorem profile_swap (x y : Point 2) : profile y x = profile x y := by unfold profile; ring

theorem interval_eq (x y : Point 2) :
    minkowski (x-y) (x-y) = rise x y + fall x y - profile x y := by
  simp only [rise, fall, profile, plus, minus, center, minkowski, Pi.sub_apply]
  ring

theorem opening_profile (x y : Point 2) : opening x y = profile x y + rise x y + fall x y := by
  simp [opening, Critical.Reconstruction.timeMirror_apply,
    QFTInfra.OsterwalderSchraderAxiom.timeReflection, rise, fall, profile, plus, minus, center, minkowski]
  ring

private theorem spatial (x y : Point 2) :
    x 1 * y 1 + x 2 * y 2 ≤ ‖plane x‖ * ‖plane y‖ := by
  have h := real_inner_le_norm (plane x) (plane y)
  simpa [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, plane, mul_comm] using h

private theorem gap (hx : x ∈ region) (hy : y ∈ region) :
    0 < center x * center y / 2 - 2 * (‖plane x‖ * ‖plane y‖) := by
  have h₁ := center_large hx
  have h₂ := center_large hy
  have hp : 0 < center x := by linarith [norm_nonneg (plane x)]
  linarith only [mul_lt_mul_of_pos_left h₂ hp,
    mul_le_mul_of_nonneg_right h₁.le (norm_nonneg (plane y))]

theorem profile_pos (hx : x ∈ region) (hy : y ∈ region) : 0 < profile x y := by
  unfold profile
  linarith only [gap hx hy, spatial x y]

private theorem discriminant (x : Point 2) :
    minus x * plus x = center x ^ 2 - 4 * ‖plane x‖ ^ 2 := by
  rw [minus, plus, center, interval, sq_abs]
  ring

theorem profile_sq (hx : x ∈ region) (hy : y ∈ region) :
    4 * rise x y * fall x y ≤ profile x y ^ 2 := by
  let d := center x * center y / 2 - 2 * (‖plane x‖ * ‖plane y‖)
  have hd : d ≤ profile x y := by unfold profile d; linarith only [spatial x y]
  refine le_trans ?_ (pow_le_pow_left₀ (gap hx hy).le hd 2)
  have he : 4 * rise x y * fall x y = (minus x * plus x) * (minus y * plus y) / 4 := by
    unfold rise fall
    ring
  rw [he, discriminant, discriminant]
  linarith only [sq_nonneg (center x * ‖plane y‖ - center y * ‖plane x‖)]

theorem fall_lt_rise (hx : x ∈ region) (hy : y ∈ region)
    (hm : 0 < minkowski (x-y) (x-y)) (ht : x 0 < y 0) :
    fall x y < rise x y := by
  obtain ⟨hl, hr⟩ := cone_order hm ht
  rw [rise, fall, mul_comm (plus x)]
  refine div_lt_div_of_pos_right ?_ (by norm_num)
  exact lt_trans (mul_lt_mul_of_pos_right (minus_lt hy hl hr) (plus_pos hx))
    (mul_lt_mul_of_pos_left (plus_lt hx hl hr) (minus_pos hx))

theorem rise_lt_fall (hx : x ∈ region) (hy : y ∈ region)
    (hm : 0 < minkowski (x-y) (x-y)) (ht : ¬ x 0 < y 0) :
    rise x y < fall x y := by
  have hn : y 0 ≠ x 0 := by
    intro he
    rw [interval, Pi.sub_apply, he, sub_self, abs_zero, zero_pow two_ne_zero] at hm
    linarith only [hm, sq_nonneg ‖plane (x-y)‖]
  have hm' : 0 < minkowski (y-x) (y-x) := by
    rw [interval_eq, rise_swap, ← rise_swap y x, profile_swap, add_comm, ← interval_eq]
    exact hm
  rw [← rise_swap x y, rise_swap y x]
  exact fall_lt_rise hy hx hm' (lt_of_le_of_ne (not_lt.mp ht) hn)

theorem profile_move (s : ℝ) (x : Point 2) (hy : y ∈ region) :
    profile x (flowPoint s y) = flowFactor s y * profile x y := by
  rw [profile, center_move s hy, profile,
    show flowPoint s y 1 = flowFactor s y * y 1 from space_coordinates s y 0,
    show flowPoint s y 2 = flowFactor s y * y 2 from space_coordinates s y 1]
  ring

theorem rise_move (s : ℝ) (x : Point 2) (hy : y ∈ region) :
    rise x (flowPoint s y) = flowFactor s y * (rise x y * Real.exp (-s)) := by
  rw [rise, plus_move s hy, rise]
  ring

theorem fall_move (s : ℝ) (x : Point 2) (hy : y ∈ region) :
    fall x (flowPoint s y) = flowFactor s y * (fall x y * Real.exp s) := by
  rw [fall, minus_move s hy, fall]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift
end
