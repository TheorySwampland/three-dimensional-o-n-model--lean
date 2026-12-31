module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Length

/-! The change in the logarithm of the price grows by at most two per mark in the new branch. -/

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

def overhead (F : Frame κ) (i : Fin F.ends.count) (b L : ℝ) :=
  ((1 + (F.lowWord i).1 : ℕ):ℝ) + gapRate F.ratio.val * toll F i b L + 1

theorem rate_volume (F : Frame κ) :
    gapRate F.ratio.val * (unitVolume * Real.log F.ratio.val) ≤ 1 := by
  have hv : unitVolume ≤ 5 := by rw [unitVolume_eq]; linarith only [Real.pi_lt_d2]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv
    (Real.log_nonneg F.ratio_ge)) (gapRate_pos _).le).trans (gapRate_pay _)

theorem branch_expense (h : Fit F) (i : Fin F.ends.count) (hb : b ≤ 2)
    (hL : 1 ≤ L) (ha : a.val ≤ cap b w (center y)) (hd : cap b w (center y) ≤ L*a.val)
    (n : ℕ) :
    Slot.size F (Flow.join w (branch F i y a n)) ≤
      Slot.size F w + overhead F i b L + n*2 := by
  have hg := mul_le_mul_of_nonneg_left (branch_gap h i hb hL ha hd n)
    (gapRate_pos F.ratio.val).le
  have hu := mul_le_mul_of_nonneg_right (rate_volume F) (Nat.cast_nonneg (n+1) (α := ℝ))
  have hc := Nat.cast_le (α := ℝ) |>.mpr (branch_card (F := F) i y a n)
  rw [Slot.size,Slot.size,count_join,branch_marks,
    show ((Flow.join w (branch F i y a n)).1:ℝ) = (w.1:ℝ) + (branch F i y a n).1 from Nat.cast_add _ _,overhead]
  push_cast at hu hc hg ⊢
  linarith only [hg,hu,hc]

theorem geometric (F : Frame κ) (n : ℕ) :
    (F.ratio.val^3)^n * (markPrice F.ratio.val^n * Real.exp (n*2)) ≤ (1/4)^n := by
  have h := markPrice_pay F.ratio.property n
  rw [mul_pow] at h
  rw [one_div,inv_pow,← one_div,le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) h

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
