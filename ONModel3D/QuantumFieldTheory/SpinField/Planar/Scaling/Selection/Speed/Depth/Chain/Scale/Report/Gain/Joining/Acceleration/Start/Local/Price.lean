module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Expense

/-! After the cubic scaling compensation, the surviving branch costs a geometric factor. No assumption on the diameter of the previous diagram is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Local

open QFTInfra.Foundation (Point radius)
open Network.Volume MeasureTheory Metric Set
open scoped ENNReal

variable {κ : Type} {F : Frame κ} {b : ℝ} {w : Flow.Family} {E : Set Space}

open Critical (Spacing)
open Stress.Geometry (radius_smul)
open Network.Flow.Slot (scale scale_val scale_le_one)
open Letter.Period.Magnetic.Placement (place translate center_shift first_shift marks_shift)
variable {y : Point 2} {a : Spacing}


variable {L : ℝ}

def constant (F : Frame κ) (i : Fin F.ends.count) (b L : ℝ) :=
  F.ratio.val^3 * (max 1 F.cost)^(1+(F.lowWord i).1) * Real.exp |overhead F i b L|

theorem constant_pos (F : Frame κ) (i : Fin F.ends.count) (b L : ℝ) :
    0 < constant F i b L := by
  have hr : 0 < F.ratio.val := F.ratio.property
  unfold constant
  positivity

theorem branch_price (h : Fit F) (i : Fin F.ends.count) (hb : b ≤ 2)
    (hL : 1 ≤ L) (ha : a.val ≤ cap b w (center y)) (hd : cap b w (center y) ≤ L*a.val)
    (n : ℕ) (η : Wide) :
    (F.ratio.val^3)^(n+1) * Slot.price F η.val (Flow.join w (branch F i y a n)) ≤
      constant F i b L * (1/4)^n * Slot.price F η.val w := by
  have hr : 0 < F.ratio.val := F.ratio.property
  have hc := F.cost_pos
  have hm := markPrice_pos hr
  have hp := (pow_le_pow_left₀ hc.le (le_max_right 1 F.cost)
    (branch F i y a n).1).trans (pow_le_pow_right₀ (le_max_left _ _)
      (branch_card (F := F) i y a n))
  have he : Real.exp (η.val * Slot.size F (Flow.join w (branch F i y a n))) ≤
      Real.exp (η.val * Slot.size F w) * Real.exp |overhead F i b L| * Real.exp (n*2) := by
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    have ht := mul_le_of_le_one_left (abs_nonneg (overhead F i b L)) η.le_one
    linarith only [mul_le_mul_of_nonneg_left (branch_expense h i hb hL ha hd n) η.nonneg,
      mul_le_mul_of_nonneg_left (le_abs_self (overhead F i b L)) η.nonneg,ht,
      mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ n*2) η.le_one]
  rw [Slot.price,count_join,branch_marks,show (Flow.join w (branch F i y a n)).1 =
    w.1 + (branch F i y a n).1 from rfl,pow_add F.cost,pow_add (markPrice F.ratio.val)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (geometric F n) (constant_pos F i b L).le)
    (Slot.price_pos _ _ _).le)
  rw [constant,Slot.price,pow_succ (F.ratio.val^3)]
  let t := (max 1 F.cost)^(1+(F.lowWord i).1)
  refine le_trans (b := (F.ratio.val^3)^n * F.ratio.val^3 *
    (F.cost^w.1 * t * (markPrice F.ratio.val^(count w.2) * markPrice F.ratio.val^n) *
    (Real.exp (η.val * Slot.size F w) * Real.exp |overhead F i b L| * Real.exp (n*2)))) ?_ ?_
  · gcongr
  · unfold t
    exact le_of_eq (by ring)

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
