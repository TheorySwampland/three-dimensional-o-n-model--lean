module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Time
import Mathlib.Tactic.Linarith

/-! Count a continuous mark inside a prescribed interval of the local
clock. The interval may be chosen as a function of the final table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay

open MeasureTheory NonGaussian Bridge Bridge.Chain
open scoped ENNReal Classical

def left (m h u : ℝ) := ENNReal.ofReal (min m (h-u))

private theorem length {m h u s R : ℝ} (hs : s ≤ R) :
    ENNReal.ofReal (min R (u+R-h+m) - max s (u+R-h)) + left m h (u+R-s) ≤
      left m h u := by
  have he (r : ℝ) : ENNReal.ofReal r = ENNReal.ofReal (max r 0) := by
    rw [ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left zero_le]
  unfold left
  rw [he (min R _ - _),he (min m (h - (u+R-s))),← ENNReal.ofReal_add
    (le_max_right ..) (le_max_right ..),he (min m (h-u))]
  apply ENNReal.ofReal_le_ofReal
  simp only [max_def,min_def]
  split_ifs <;> linarith

theorem interval (m : ℝ) (h u : ℝ) {s R : ℝ} (hs : s ≤ R) (f : ℝ≥0∞) :
    (∫⁻ r in Set.Ioo s R, if h-m ≤ u+R-r ∧ u+R-r ≤ h then f else 0) +
        left m h (u+R-s) * f ≤ left m h u * f := by
  have he : (fun r : ℝ => if h-m ≤ u+R-r ∧ u+R-r ≤ h then f else 0) =
      (Set.Icc (u+R-h) (u+R-h+m)).indicator (fun _ => f) := by
    funext r
    simp only [Set.indicator,Set.mem_Icc]
    split_ifs <;> first | rfl | exfalso; grind
  rw [he,setLIntegral_indicator measurableSet_Icc,setLIntegral_const,mul_comm f,
    ← add_mul]
  apply mul_le_mul_left
  refine le_trans ?_ (length (m := m) (h := h) (u := u) hs)
  apply add_le_add_left
  rw [← Real.volume_Icc]
  refine measure_mono fun r hr => ?_
  exact ⟨max_le hr.2.1.le hr.1.1,le_min hr.2.2.le hr.1.2⟩

variable {I : Type}

theorem stay_mono (Y : Finset I) {r q : I → ℝ} (h : r ≤ q) :
    Marked.stay Y q ≤ Marked.stay Y r :=
  Finset.sum_le_sum fun i _ => sub_le_sub_left (h i) _

theorem measurable_stay (Y : Finset I) : Measurable (Marked.stay Y) := by
  unfold Marked.stay
  fun_prop

theorem stay_change [DecidableEq I] {Y : Finset I} {i : I} (hi : i ∈ Y)
    (q : I → ℝ) (s : ℝ) :
    Marked.stay Y (Function.update q i s) = Marked.stay Y q + q i - s := by
  unfold Marked.stay
  rw [← Finset.add_sum_erase _ _ hi,← Finset.add_sum_erase Y (fun a => 1-q a) hi,
    Function.update_self]
  have h : (∑ a ∈ Y.erase i, (1 - Function.update q i s a)) =
      ∑ a ∈ Y.erase i, (1-q a) := Finset.sum_congr rfl fun a ha => by
    rw [Function.update_of_ne (Finset.mem_erase.mp ha).1]
  rw [h]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Stay
end
