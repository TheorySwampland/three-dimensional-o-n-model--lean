module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing.Jump
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Apply the single displacement estimate repeatedly. The outer
mirror is halved at every step. This avoids any unit derivative
estimate at the initial prediction radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Stress.Fixed
open Stress.Fixed.Shell (mirror mirror_nonneg)
open Plan.Scale (State Growth)
open Stress.Fixed.Construction.Displacement (InBox rate rate_pos change_le)

variable {ν : State} {r s b n k h l : ℕ} {B C α : ℝ} {u : Site}
    {ι : Type} [Fintype ι] {X : ι → Observable}

def cost : ℕ → ℝ
  | 0 => 1
  | b+1 => 3 * rate * 4^b * cost b

theorem cost_pos (b : ℕ) : 0 < cost b := by
  have hp := rate_pos
  induction b with
  | zero => exact zero_lt_one
  | succ b ih => rw [cost]; positivity

private theorem reduce {h n R s : ℝ} {p q y : ℝ} (b : ℕ)
    (hh : 0 < h) (hn : h ≤ 4*n) (hs : 0 ≤ s) (hs' : s ≤ R)
    (hq : 0 ≤ q)
    (hp : p ≤ 3 * rate * s / h * q) (hy : n^b * q ≤ cost b * R^b * y) :
    h^(b+1) * p ≤ cost (b+1) * R^(b+1) * y := by
  have hu := rate_pos
  have hr := hs.trans hs'
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hn b) hq
  rw [mul_pow,mul_assoc] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have h₃ : h * p ≤ 3 * rate * R * q := by
    refine (mul_le_mul_of_nonneg_left hp hh.le).trans ?_
    rw [← mul_assoc,mul_div_cancel₀ _ hh.ne']
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs' (by positivity)) hq
  rw [pow_succ h,mul_assoc]
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 3 * rate * R)).trans_eq
    (by rw [cost,pow_succ R]; ring)

theorem gradient {F : Observable} {R : ℕ} (hν : IsFreeBoundaryState betaChi ν)
    (hf : InBox ν r F) (hu : u ∈ box s) (hr : 1 ≤ r)
    (hs : r + b*s ≤ R) (hl : 8*R ≤ h / 2^b) :
    (h:ℝ)^b * mirror ν (jump u b F) h ≤
      cost b * (R:ℝ)^b * mirror ν F (h / 2^b) := by
  induction b generalizing h with
  | zero => simp only [cost,pow_zero,one_mul,jump,Nat.div_one,le_refl]
  | succ b ih =>
    rw [pow_succ' (2 : ℕ) b,← Nat.div_div_eq_div_mul] at hl ⊢
    have hl' := hl.trans (Nat.div_le_self (h/2) (2^b))
    rw [Nat.succ_mul] at hs
    have hd := change_le hν (jump_support hf hν hu b) (by omega : 8*(r+b*s) ≤ h)
      (by omega) (by omega) hu
    exact reduce b (Nat.cast_pos.mpr (by omega))
      (by exact_mod_cast (show h ≤ 4 * (h/2) by omega))
      (Nat.cast_nonneg s) (Nat.cast_le.mpr (by omega))
      (mirror_nonneg ..) hd (ih (by omega) hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing
end
