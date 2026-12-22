module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Trail

/-! Total mass and one visit of the same labelled open trail, as in
`switch/background.md` (1). Away from the marked site the one-visit
count obeys the same departure rule with no terminating term. Upon
reaching the mark, the unexamined suffix has its full mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation

open StatisticalMechanics.PhaseDiagram XY

variable {I : Type} [DecidableEq I]

/-- Each site is counted at most once. The ends are part of the list. -/
def hit (x : I) (t : List I) : ℝ := if x ∈ t then 1 else 0

theorem hit_nonneg (x : I) (t : List I) : 0 ≤ hit x t := by
  unfold hit
  split <;> simp

theorem hit_le_one (x : I) (t : List I) : hit x t ≤ 1 := by
  unfold hit
  split <;> simp

@[simp] theorem hit_self (x : I) (t : List I) : hit x (x::t) = 1 := by
  simp [hit]

theorem hit_cons {x a : I} (ha : x ≠ a) (t : List I) : hit x (a::t) = hit x t := by
  simp [hit,ha]

variable [Fintype I]

theorem dipole_depart (l : List (I × I)) (a b : I) :
    (degree a l + 1 + leg a b) * orient l (evaluation a / evaluation b) =
      2 * leg a b * orient l 1 +
        depart a l (fun x w => orient w (evaluation x / evaluation b)) := by
  have he (x : I) : four x b b b = evaluation x / evaluation b :=
    mul_div_mul_right_eq_div _ _ _
  have h := four_depart l a b b b
  simp only [he] at h
  have hb : (leg a b : ℝ) * orient l (evaluation a / evaluation b) =
      (leg a b : ℝ) * orient l 1 := by
    by_cases ha : b = a <;> simp [leg,ha]
  linear_combination h + 2 * hb

theorem trail_total (l : List (I × I)) (a b : I) :
    trail l a b (fun _ => 1) = orient l (evaluation a / evaluation b) := by
  induction l using (measure (fun w : List (I × I) => w.length)).wf.induction generalizing a with
  | h l ih =>
    apply mul_left_cancel₀ (slots_pos l a b).ne'
    rw [trail_step,dipole_depart,mul_one]
    congr 1
    exact depart_congr a l fun x w hw => ih w hw x

theorem trail_start (l : List (I × I)) (a b : I) :
    trail l a b (hit a) = trail l a b (fun _ => 1) := by
  apply mul_left_cancel₀ (slots_pos l a b).ne'
  rw [trail_step,trail_step,hit_self]
  simp only [hit_self]

/-- Splitting at the first visit and reversing the remaining leg replaces
the two opposite labels by two positive labels collected at the mark. -/
theorem trail_hit (l : List (I × I)) (a b x : I) :
    trail l a b (hit x) = orient l (evaluation a * evaluation b / evaluation x ^ 2) := by
  rw [sq]
  change trail l a b (hit x) = orient l (four a b x x)
  induction l using (measure (fun w : List (I × I) => w.length)).wf.induction generalizing a with
  | h l ih =>
    by_cases ha : x = a
    · subst a
      have he : four x b x x = (evaluation x / evaluation b)⁻¹ := by
        rw [four,mul_comm (evaluation x) (evaluation b),mul_div_mul_right_eq_div,inv_div]
      rw [he,orient_inv,trail_start,trail_total]
    have h := four_depart l a b x x
    rw [show leg a x = 0 from ite_eq_right ha,Int.cast_zero,sub_zero,sub_zero,
      ← add_assoc] at h
    apply mul_left_cancel₀ (slots_pos l a b).ne'
    rw [trail_step,h,show hit x [a] = 0 by simp [hit,ha],mul_zero,zero_add]
    apply depart_congr
    intro y w hw
    simp only [hit_cons ha]
    exact ih w hw y

theorem trail_end (l : List (I × I)) (a b : I) :
    trail l a b (hit b) = trail l a b (fun _ => 1) := by
  rw [trail_hit,sq,mul_div_mul_right_eq_div,trail_total]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation
end
