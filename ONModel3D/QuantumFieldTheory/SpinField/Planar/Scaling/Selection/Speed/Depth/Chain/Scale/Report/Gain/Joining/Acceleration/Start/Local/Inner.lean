module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Arm

/-! At the innermost scale the new branch occupies one bounded ball and all its items have a common lower bound on their units. -/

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


theorem template_size (h : Fit F) (i : Fin F.ends.count) (n : ℕ)
    (j : Fin (Slot.arm F n (F.lowWord i)).1) :
    radius ((Slot.arm F n (F.lowWord i)).2 j).center ≤ (scale F (n+1)).val ∧
      F.ends.unit.val * (scale F (n+1)).val ≤ ((Slot.arm F n (F.lowWord i)).2 j).first := by
  cases j using Fin.addCases with
  | left j =>
    simp only [Slot.arm,Flow.join,Fin.append_left]
    cases n with
    | zero => exact Fin.elim0 j
    | succ n =>
      change radius (0 : Point 2) ≤ _ ∧ _ ≤ (scale F (n+1)).val
      have hx := (scale F (n+1+1)).property
      refine ⟨?_,(mul_le_of_le_one_left hx.le h.unit_le).trans ?_⟩
      · simpa only [Mobius.Table.radius_zero] using hx.le
      rw [scale_val,scale_val,pow_succ,mul_inv]
      exact mul_le_of_le_one_right (by have hp : 0 < F.ratio.val := F.ratio.property; positivity)
        (inv_le_one_of_one_le₀ F.ratio_ge)
  | right j =>
    simp only [Slot.arm,Flow.join,Fin.append_right]
    let c := scale F (n+1)
    let t := (F.lowWord i).2 j
    change radius (t.scale c).center ≤ c.val ∧ F.ends.unit.val*c.val ≤ (t.scale c).first
    rw [Item.center_scale,radius_smul c.property.le,Item.first_scale]
    have hl := h.lower i j
    rw [sub_zero] at hl
    have hu : radius t.center ≤ 1 := (le_add_of_nonneg_right
      (mul_pos h.pos (t.last_pos F.ratio_ge)).le).trans hl.le
    refine ⟨mul_le_of_le_one_right c.property.le hu,?_⟩
    change _ ≤ c.val * (F.ends.unit.val * 1)
    rw [mul_one,mul_comm]

theorem branch_size (h : Fit F) (i : Fin F.ends.count) (y : Point 2)
    (a : Spacing) (n : ℕ) (j : Fin (branch F i y a n).1) :
    radius (centers (branch F i y a n) j - y) ≤ (inner F a n).val ∧
      F.ends.unit.val * (inner F a n).val ≤ radii (branch F i y a n) j := by
  let t := (Slot.arm F n (F.lowWord i)).2 j
  change radius ((Letter.Period.Magnetic.Placement.shift y (t.scale a)).center - y) ≤ _ ∧
    _ ≤ (Letter.Period.Magnetic.Placement.shift y (t.scale a)).first
  rw [center_shift,add_sub_cancel_right,first_shift,Item.center_scale,Item.first_scale,
    radius_smul a.property.le,inner,spacing_mul,mul_left_comm F.ends.unit.val]
  obtain ⟨h₁,h₂⟩ := template_size h i n j
  exact ⟨mul_le_mul_of_nonneg_left h₁ a.property.le,mul_le_mul_of_nonneg_left h₂ a.property.le⟩

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
