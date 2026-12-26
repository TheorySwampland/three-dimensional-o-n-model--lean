module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Angular

/-! The explicit logarithmic derivatives of the radial Gaussian factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf

open Finset
open Five.Angular (F Z)
open Moderate.Exchange (tableGain)

variable {V E : Type}

def rate (a s r : ℝ) := -1 / s + (r^2 + 1) / (2*s^2) - a^2/2

theorem time_logRadial (a : ℝ) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    HasDerivAt (fun y => logRadial a y r) (rate a s r) s := by
  have hid := hasDerivAt_id' s
  have hlog := (((hasDerivAt_const s r).div hid hs.ne').log (div_pos hr hs).ne')
  have hq := (hasDerivAt_const s (r^2 + 1)).div (hid.const_mul 2)
      (show (2:ℝ) * s ≠ 0 by positivity)
  refine ((hlog.sub hq).sub ((hid.mul_const (a^2)).div_const 2)).congr_deriv ?_
  unfold rate
  rw [Pi.div_apply]
  field_simp
  ring

theorem radius_logRadial (a : ℝ) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    HasDerivAt (logRadial a s) (1 / r - r / s) r := by
  have hid := hasDerivAt_id' r
  have hlog := (hid.div_const s).log (div_pos hr hs).ne'
  have hq := ((hid.pow 2).add_const 1).div_const (2*s)
  refine ((hlog.sub hq).sub_const (s*a^2/2)).congr_deriv ?_
  field_simp
  ring

variable [Fintype E] {α T : Side E → ℝ} {s : ℝ}

theorem time_radial (α : Side E → ℝ) (hs : 0 < s) (hT : Pos T) :
    HasDerivAt (fun y => ∑ j, logRadial (α j) y (T j)) (∑ j, rate (α j) s (T j)) s :=
  HasDerivAt.fun_sum (fun j _ => time_logRadial (α j) hs (hT j))

theorem partial_radial [DecidableEq E] (α : Side E → ℝ) (hs : 0 < s)
    (hT : Pos T) (i : Side E) :
    HasPartial (fun R => ∑ j, logRadial (α j) s (R j)) (1/T i - T i/s) T i := by
  have hi (j : Side E) :
      HasPartial (fun R => logRadial (α j) s (R j))
        (if j = i then 1/T i - T i/s else 0) T i := by
    unfold HasPartial
    by_cases hj : j = i
    · simpa only [hj, Function.update_self, ↓reduceIte] using radius_logRadial (α i) hs (hT i)
    · simp only [hj, Function.update_of_ne hj, ↓reduceIte]
      exact hasDerivAt_const (T i) (logRadial (α j) s (T j))
  simpa only [sum_ite_eq', mem_univ, ↓reduceIte] using
    partial_sum (f := fun j R => logRadial (α j) s (R j)) hi

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf
end
