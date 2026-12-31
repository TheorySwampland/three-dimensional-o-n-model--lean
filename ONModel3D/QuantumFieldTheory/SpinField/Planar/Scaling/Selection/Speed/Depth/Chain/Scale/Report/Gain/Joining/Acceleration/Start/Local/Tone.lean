module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Radius

/-! Round a small fraction of the clipped clearance down to the period lattice. The comparison is uniform even for the empty configuration. -/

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


variable {T : ℝ}

def tone (F : Frame κ) (T b : ℝ) (w : Flow.Family) (z : Space) : Spacing :=
  F.tone (F.octave (cap b w z / T))

theorem tone_measurable (F : Frame κ) (T b : ℝ) :
    Measurable fun p : Flow.Family × Space => tone F T b p.1 p.2 :=
  (measurable_from_top (f := F.tone)).comp
    (F.measurable_octave.comp ((cap_measurable b).div_const T))

theorem tone_small (F : Frame κ) (hT : 1 ≤ T) (hb : 0 < b) (w : Flow.Family) (z : Space) :
    T * (tone F T b w z).val ≤ cap b w z := by
  have hp := one_pos.trans_le hT
  have hc := div_pos (cap_pos hb w z) hp
  rw [← le_div_iff₀' hp]
  change F.period^F.octave (cap b w z / T) ≤ _
  rw [← Real.rpow_intCast,← Real.le_logb_iff_rpow_le F.period_gt hc]
  exact Int.floor_le _

theorem tone_le (F : Frame κ) (hT : 1 ≤ T) (hb : 0 < b) (w : Flow.Family) (z : Space) :
    (tone F T b w z).val ≤ cap b w z :=
  (le_mul_of_one_le_left (tone F T b w z).property.le hT).trans (tone_small F hT hb w z)

theorem tone_large (F : Frame κ) (hT : 1 ≤ T) (hb : 0 < b) (w : Flow.Family) (z : Space) :
    cap b w z ≤ T*F.period * (tone F T b w z).val := by
  have hp := one_pos.trans_le hT
  have hc := div_pos (cap_pos hb w z) hp
  rw [mul_assoc,← div_le_iff₀' hp]
  change _ ≤ F.period * F.period^F.octave (cap b w z / T)
  rw [mul_comm,← zpow_add_one₀ F.period_pos.ne',← Real.rpow_intCast,
    ← Real.logb_le_iff_le_rpow F.period_gt hc,Int.cast_add,Int.cast_one]
  exact (Int.lt_floor_add_one _).le

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
