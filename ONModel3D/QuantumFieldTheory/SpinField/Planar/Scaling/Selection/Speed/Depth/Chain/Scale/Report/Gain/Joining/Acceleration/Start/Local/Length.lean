module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Inner

/-! A single logarithm of the depth of the inserted arm is charged to the scale-gap integral. The template cost is independent of that depth. -/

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

def toll (F : Frame κ) (i : Fin F.ends.count) (b L : ℝ) :=
  unitVolume * (Real.log (2/b) + Real.log L + 3) +
  ((1 + (F.lowWord i).1:ℕ):ℝ) * (unitVolume * (Real.log F.ends.unit.val⁻¹ + 3))

theorem log_inner (hL : 1 ≤ L) (ha : a.val ≤ cap b w (center y))
    (hd : cap b w (center y) ≤ L*a.val) (F : Frame κ) (n : ℕ) :
    Real.log (cap b w (center y) / (inner F a n).val) ≤
      Real.log L + (n+1:ℕ) * Real.log F.ratio.val := by
  have hp : 0 < L := one_pos.trans_le hL
  have hB : 0 < F.ratio.val := F.ratio.property
  have hc := a.property.trans_le ha
  rw [inner,spacing_mul,scale_val,← Real.log_pow,← Real.log_mul hp.ne' (pow_pos hB _).ne']
  have h₀ : 0 < a.val := a.property
  refine Real.log_le_log (by positivity) ?_
  rw [← div_eq_mul_inv,div_div_eq_mul_div,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ h₀).mpr hd) (by positivity)

theorem branch_gap (h : Fit F) (i : Fin F.ends.count) (hb : b ≤ 2)
    (hL : 1 ≤ L) (ha : a.val ≤ cap b w (center y)) (hd : cap b w (center y) ≤ L*a.val)
    (n : ℕ) :
    gaps (Flow.join w (branch F i y a n)).2 2 ≤ gaps w.2 2 + toll F i b L +
      unitVolume * ((n+1:ℕ) * Real.log F.ratio.val) := by
  have hv := unitVolume_pos
  have hh := cluster (v := branch F i y a n) hb ((inner_le F a n).trans ha)
    F.ends.unit.property h.unit_le (fun j => (branch_size h i y a n j).1)
      (fun j => (branch_size h i y a n j).2)
  have ht := log_inner hL ha hd F n
  have he := Nat.cast_le (α := ℝ) |>.mpr (branch_card (F := F) i y a n)
  have hl := Real.log_nonneg (one_le_inv₀ F.ends.unit.property |>.mpr h.unit_le)
  unfold toll
  refine hh.trans ?_
  linarith only [mul_le_mul_of_nonneg_left ht hv.le,mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ unitVolume * (Real.log F.ends.unit.val⁻¹ + 3))]

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
