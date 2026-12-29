module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A linear cutoff between two integer radii. Enlarging the inner
radius by one alters the weight by at most the inverse radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain

def cut (n d : ℕ) : ℝ := min 1 (max 0 (((d:ℝ)-n)/(n+1:ℝ)))

theorem cut_nonneg (n d : ℕ) : 0 ≤ cut n d :=
  le_min zero_le_one (le_max_left _ _)

theorem cut_le_one (n d : ℕ) : cut n d ≤ 1 :=
  min_le_left _ _

theorem cut_eq_zero {n d : ℕ} (h : d ≤ n) : cut n d = 0 := by
  have hd : (d:ℝ) ≤ n := by exact_mod_cast h
  have hh : ((d:ℝ)-n)/(n+1:ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd) (by positivity)
  simp [cut,max_eq_left hh]

theorem cut_eq_one {n d : ℕ} (h : 2*n+1 ≤ d) : cut n d = 1 := by
  have hd : 2*(n:ℝ)+1 ≤ d := by exact_mod_cast h
  have he : (1:ℝ) ≤ ((d:ℝ)-n)/(n+1:ℝ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hd]
  exact min_eq_left (he.trans (le_max_right _ _))

theorem cut_zero (d : ℕ) : cut 0 d = if d = 0 then 0 else 1 := by
  split_ifs with h
  · exact cut_eq_zero h.le
  · exact cut_eq_one (by omega)

theorem cut_same {n d : ℕ} (h : 2*(n+1) < d) : cut n d = cut (n+1) d := by
  rw [cut_eq_one (by omega : 2*n+1 ≤ d),cut_eq_one (by omega : 2*(n+1)+1 ≤ d)]

private theorem abs_clamp_sub_le (x y : ℝ) :
    |min 1 (max 0 x)-min 1 (max 0 y)| ≤ |x-y| := by
  calc
    _ ≤ |max 0 x-max 0 y| := by
      simpa only [sub_self,abs_zero,max_eq_right (abs_nonneg (max 0 x-max 0 y))] using
        abs_min_sub_min_le_max (1:ℝ) (max 0 x) 1 (max 0 y)
    _ ≤ _ := by
      simpa only [max_comm (0:ℝ)] using abs_max_sub_max_le_abs x y 0

theorem cut_step (n d : ℕ) : |cut n d - cut (n+1) d| ≤ 2/(n+1:ℝ) := by
  by_cases h : 2*(n+1) < d
  · rw [cut_same h,sub_self,abs_zero]
    positivity
  have hd : (d:ℝ) ≤ 2*((n:ℝ)+1) := by exact_mod_cast (Nat.le_of_not_gt h)
  let x := ((d:ℝ)-n)/(n+1:ℝ)
  let y := ((d:ℝ)-(n+1:ℕ))/((n+1:ℕ)+1:ℝ)
  have he : x-y = (((d:ℝ)+1)/((n:ℝ)+2))/((n:ℝ)+1) := by
    simp only [x,y,Nat.cast_add,Nat.cast_one]
    have h₁ : (n:ℝ)+1 ≠ 0 := by positivity
    have h₂ : (n:ℝ)+2 ≠ 0 := by positivity
    rw [show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
    field_simp
    ring
  have hinner : ((d:ℝ)+1)/((n:ℝ)+2) ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hd]
  refine (abs_clamp_sub_le x y).trans ?_
  rw [he,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right hinner (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain
end
