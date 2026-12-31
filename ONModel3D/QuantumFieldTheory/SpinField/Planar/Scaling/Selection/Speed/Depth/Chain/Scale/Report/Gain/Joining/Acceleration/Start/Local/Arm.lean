module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Template

/-! Place a tuned inner template and its entire chain at the requested centre and scale. The attachment meets the same clearance and lattice conditions as an ordinary slot. -/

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


def branch (F : Frame κ) (i : Fin F.ends.count) (y : Point 2) (a : Spacing) (n : ℕ) :=
  place y a (Slot.arm F n (F.lowWord i))

theorem branch_marks (i : Fin F.ends.count) (y : Point 2) (a : Spacing) (n : ℕ) :
    count (branch F i y a n).2 = n := by
  have he (w : Flow.Family) : count (translate y w).2 = count w.2 :=
    Finset.sum_congr rfl fun _ _ => marks_shift _ _
  have hs (q : Spacing) (w : Flow.Family) : count (Slot.shrinkBy q w).2 = count w.2 := count_scale _ _
  rw [branch,place,he,hs,Slot.arm,count_join,count_ring,hs]
  rw [Frame.lowWord,Pattern.count_at,add_zero]

theorem branch_card (i : Fin F.ends.count) (y : Point 2) (a : Spacing) (n : ℕ) :
    (branch F i y a n).1 ≤ 1 + (F.lowWord i).1 :=
  Nat.add_le_add_right (card_ring _ n) _

theorem branch_valid {u : ℝ} (h : Fit F) (p : Slot.Placement F u) (hu : u < 1/2)
    (hu' : 1/3 ≤ u) {z : ℤ} (ha : a.val = F.period^z) (i : Fin F.ends.count)
    (y : Point 2) (n : ℕ) :
    Legal F.protect F.ratio.val (branch F i y a n).2 ∧ F.Tuned (branch F i y a n) ∧
      Letter.Period.Magnetic.Placement.Inside F y (a.val*u) (branch F i y a n) := by
  have hw := Slot.valid_arm h hu (p.localWord i) hu' n
  exact ⟨Letter.Period.Magnetic.Placement.legal_place _ _ hw.1,
    Letter.Period.Magnetic.Placement.tuned_place _ _ ha hw.2.1,
    Letter.Period.Magnetic.Placement.inside_place hw _ _⟩

def inner (F : Frame κ) (a : Spacing) (n : ℕ) : Spacing := a * scale F (n+1)

theorem inner_le (F : Frame κ) (a : Spacing) (n : ℕ) :
    (inner F a n).val ≤ a.val := mul_le_of_le_one_right a.property.le (scale_le_one F _)

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
