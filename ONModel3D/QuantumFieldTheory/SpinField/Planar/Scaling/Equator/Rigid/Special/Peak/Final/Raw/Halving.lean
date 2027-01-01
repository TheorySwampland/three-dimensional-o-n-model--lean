module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Gate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Sum the changes of a secant slope down to a fixed lower endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Real Set

namespace Raw

private theorem half_power {s : ℝ} (hs : 0 < s) :
    (s/2)^(3/4:ℝ) ≤ s^(3/4:ℝ) * (3/4) := by
  rw [div_eq_mul_one_div s,Real.mul_rpow hs.le (by norm_num)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (rpow_le_rpow_of_exponent_ge (by norm_num : 0 < (1:ℝ)/2) (by norm_num)
    (by norm_num : (1:ℝ)/2 ≤ 3/4)).trans ?_
  rw [← Real.sqrt_eq_rpow]
  exact (Real.sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩

theorem halving {g : ℝ → ℝ} {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a)
    (h : ∀ s ∈ Icc a 1, ∀ t ∈ Icc a s, s/2 ≤ t →
      |g s-g t| ≤ A*s^(3/4:ℝ)) (s : ℝ) (hs : s ∈ Icc a 1) :
    |g s-g a| ≤ 4*A*s^(3/4:ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (s/a)
  have he := (div_lt_iff₀ ha).mp hn
  clear hn
  induction n generalizing s with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at he
    exact (not_lt_of_ge (ha.le.trans hs.1) he).elim
  | succ n ih =>
    have hp := ha.trans_le hs.1
    by_cases hh : s/2 ≤ a
    · exact (h s hs a ⟨le_rfl,hs.1⟩ hh).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hA]) (by positivity))
    have hl := not_le.mp hh
    have hn : s/2 < n*a := by
      rw [Nat.cast_succ] at he
      linarith only [he,hl]
    have ht := ih (s/2) ⟨hl.le,(half_le_self hp.le).trans hs.2⟩ hn
    refine (abs_sub_le _ (g (s/2)) _).trans
      ((add_le_add (h s hs (s/2) ⟨hl.le,half_le_self hp.le⟩ le_rfl)
        (ht.trans (mul_le_mul_of_nonneg_left (half_power hp) (by positivity)))).trans_eq ?_)
    ring

end Raw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
