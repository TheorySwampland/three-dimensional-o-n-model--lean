module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Profile
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Stop at the first mesh point with a full terminal saving. All three
costs are strictly negative on the entire interval ending at that point,
including the overshoot and all intermediate radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale

structure Stop (α : ℝ) (J : ℕ) (Q D : ℝ → ℝ) (f : ℕ) : Prop
    extends Profile α (step J) Q D where
  index : f ≤ J
  reached : d α D + epsilon α ≤ k α Q D (f * step J)
  first : ∀ j : ℕ, j < f → k α Q D (j * step J) < d α D + epsilon α

variable {α x : ℝ} {Q D : ℝ → ℝ} {J f : ℕ}

theorem step_full (h : 0 < step J) : (J : ℝ) * step J = 1 := by
  have hp := one_div_pos.mp h
  rw [step, one_div, mul_inv_cancel₀ hp.ne']

theorem Profile.stop (a : Profile α (step J) Q D) : ∃ f : ℕ, Stop α J Q D f := by
  classical
  have h : ∃ i : ℕ, i ≤ J ∧ d α D + epsilon α ≤ k α Q D (i * step J) := by
    refine ⟨J,le_rfl,?_⟩
    rw [step_full a.width]
    linarith only [a.k_terminal,epsilon_le a.pos a.small,a.pos]
  obtain ⟨hi,he⟩ := Nat.find_spec h
  refine ⟨Nat.find h,⟨a,hi,he,fun j hj => ?_⟩⟩
  exact lt_of_not_ge fun hu => Nat.find_min h hj ⟨hj.le.trans hi,hu⟩

namespace Stop

variable (s : Stop α J Q D f)
include s

theorem unit : (f : ℝ) * step J ≤ 1 :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s.index) s.width.le).trans_eq
    (step_full s.width)

theorem lower : 1/4 ≤ (f : ℝ) * step J := by
  have h := s.k_upper le_rfl (mul_nonneg (Nat.cast_nonneg f) s.width.le) s.unit
  rw [s.k_zero] at h
  linarith only [h,s.reached,s.d_bound.1,s.tolerance.2,epsilon_le s.pos s.small,s.small]

theorem positive : 0 < f := by
  by_contra! h
  have h₁ := s.lower
  rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at h₁
  norm_num at h₁

theorem overshoot : k α Q D (f * step J) ≤ d α D + 4 * epsilon α := by
  have hp := s.positive
  have hh : (↑(f-1) : ℝ) * step J + step J = f * step J := by
    rw [Nat.cast_sub hp,Nat.cast_one]
    ring
  have hw := s.k_step (mul_nonneg (Nat.cast_nonneg (f-1)) s.width.le) (hh.trans_le s.unit)
  rw [hh] at hw
  linarith only [hw.2,s.first (f-1) (by omega),s.fine]

theorem upper : (f : ℝ) * step J ≤ 1 - gap α := by
  have h := s.k_upper (mul_nonneg (Nat.cast_nonneg f) s.width.le) s.unit le_rfl
  unfold gap
  linarith only [h,s.overshoot,s.k_terminal,s.tolerance.2,epsilon_le s.pos s.small,s.pos]

theorem cap (hx : 0 ≤ x) (hu : x ≤ (f : ℝ) * step J) :
    k α Q D x ≤ d α D + 7 * epsilon α := by
  have b := s.bound hx hu s.unit
  have h₁ := mul_nonneg s.pos.le (sub_nonneg.mpr hu)
  have h₂ := mul_le_mul_of_nonneg_right (epsilon_le s.pos s.small) (sub_nonneg.mpr hu)
  have h₃ := s.overshoot
  unfold k at h₃ ⊢
  linarith only [b.magnetic,b.relative,h₁,h₂,h₃,s.tolerance.2,hu]

/-- There is room for the next step and the thin bands even after
summing over all active centers at the current level. -/
theorem cost (hx : 0 ≤ x) (hu : x ≤ (f : ℝ) * step J) :
    2 * d α D - 3 + 3*x - Q x - k α Q D x + 2 * epsilon α <
      -(α^2/5) := by
  have h := (s.bound hx (hu.trans s.unit) le_rfl).harmonic
  have h₁ := mul_le_mul_of_nonneg_left (hu.trans s.upper) s.pos.le
  have h₂ := mul_le_mul_of_nonneg_left (hu.trans s.unit) (epsilon_pos s.pos).le
  unfold gap at h₁
  have he := s.tolerance.2
  unfold d k
  unfold epsilon at h₂ he ⊢
  linarith only [h,h₁,h₂,he,sq_pos_of_pos s.pos]

theorem margin_bound (hx : 0 ≤ x) (hu : x ≤ (f : ℝ) * step J) :
    d α D - 3 + 3*x - Q x + 2 * epsilon α < -margin α ∧
    2 * d α D - 3 + 3*x - Q x - k α Q D x + 2 * epsilon α < -margin α ∧
    2 * d α D - 3 + 3*x - 2 * k α Q D x < -margin α := by
  have h₁ := s.cost hx hu
  have h₂ := s.cap hx hu
  have h₃ := s.k_lower hx (hu.trans s.unit)
  have h₄ := s.tolerance.2
  unfold margin
  unfold epsilon at h₁ h₂ h₄ ⊢
  refine ⟨?_,?_,?_⟩ <;>
    linarith only [h₁,h₂,h₃,h₄,mul_nonneg s.pos.le hx,sq_nonneg α]

end Stop

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
end
