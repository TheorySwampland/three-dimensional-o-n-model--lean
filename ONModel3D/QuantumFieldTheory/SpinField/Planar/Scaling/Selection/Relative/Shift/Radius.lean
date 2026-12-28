module

public import Mathlib.Data.Nat.Choose.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A decreasing scale of factorial weights on words. The shift
of a prefix costs precisely one inverse gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Shift

variable {C : ℝ}

def radius (C a : ℝ) : ℝ := (2 - min (max a 0) 1) / (4*C)

def mass (C a : ℝ) (m : ℕ) : ℝ := radius C a ^ m / m.factorial

theorem radius_pos (hc : 0 < C) (a : ℝ) : 0 < radius C a := by
  refine div_pos (sub_pos.mpr ?_) (by positivity)
  exact (min_le_right _ _).trans_lt one_lt_two

theorem mass_pos (hc : 0 < C) (a : ℝ) (m : ℕ) : 0 < mass C a m :=
  div_pos (pow_pos (radius_pos hc a) _) (by positivity)

theorem small (hc : 0 < C) (a : ℝ) : radius C a * (2*C) ≤ 1 := by
  have hn : 0 ≤ min (max a 0) 1 := le_min (le_max_right _ _) zero_le_one
  unfold radius
  field_simp
  linarith

theorem factorial (m n : ℕ) :
    ((m+n).factorial : ℝ) ≤ 2^(m+n) * m.factorial * n.factorial := by
  have he := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n)
  rw [Nat.add_sub_cancel_left] at he
  exact_mod_cast he.symm.le.trans (Nat.mul_le_mul_right n.factorial
    (Nat.mul_le_mul_right m.factorial (Nat.choose_le_two_pow (m+n) m)))

theorem scaled (hc : 0 < C) (a : ℝ) (m n : ℕ) :
    mass C a m * (C^(m+n+1) * (m+n).factorial) ≤ C * (2*C)^n * n.factorial := by
  have hr := radius_pos hc a
  calc
    _ ≤ mass C a m * (C^(m+n+1) * (2^(m+n)*m.factorial*n.factorial)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (factorial m n) (by positivity))
        (mass_pos hc _ _).le
    _ = (radius C a * (2*C))^m * (C * (2*C)^n * n.factorial) := by
      unfold mass
      rw [pow_succ,pow_add,pow_add,mul_pow,mul_pow]
      field_simp
      rw [mul_pow]
    _ ≤ _ := mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (by positivity) (small hc a))

private theorem diff {s r : ℝ} (hs : 0 < s) (h : s < r) (m : ℕ) :
    ((m:ℝ)+1) * s^m * (r-s) ≤ r^(m+1) - s^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ := mul_le_mul_of_nonneg_right ih hs.le
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le h.le (m+1))
      (sub_nonneg.mpr h.le)
    rw [Nat.cast_succ,pow_succ _ (m+1),pow_succ s (m+1)]
    rw [pow_succ s m] at *
    linarith

theorem cost (hc : 0 < C) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (m : ℕ) :
    mass C b m / mass C a (m+1) ≤ 4*C / (b-a) := by
  have he : radius C a - radius C b = (b-a)/(4*C) := by
    unfold radius
    rw [max_eq_left ha.le, max_eq_left (ha.trans hab).le, min_eq_left (hab.le.trans hb),
      min_eq_left hb,← sub_div]
    ring
  have hd : radius C b < radius C a := sub_pos.mp (he.symm ▸
    div_pos (sub_pos.mpr hab) (by positivity))
  have hr := radius_pos hc b
  have hv := (diff hr hd m).trans (sub_le_self _ (pow_nonneg hr.le _))
  rw [← inv_div (b-a) (4*C),← he,div_le_iff₀ (mass_pos hc _ _),inv_mul_eq_div,
    le_div_iff₀ (sub_pos.mpr hd)]
  unfold mass
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Shift
end
