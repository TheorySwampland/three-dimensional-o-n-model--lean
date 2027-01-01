module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width.Advance

/-! Commute the full Laurent kernel through repricing at a common denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width

open Network Network.Flow
open Slot (Mass Room Line ListTable)
open Letter.Period.Magnetic.Recovery (reprice)
open scoped Ring

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η θ : Wide} (hw : η.val ≤ θ.val)
    (h : Room F u η γ) (q : Room F u θ γ) (p : Slot.Placement F u)

local notation "E" => Mass F u
local notation "R" => reprice (F := F) (le_refl u) hw
local notation "L" => Line.move 0 R

variable (a : ℝ) (v : ListTable κ)
    {Y Z : Mass F u →L[ℝ] κ → ℝ} (he : ∀ x : Mass F u, Y (reprice (le_refl u) hw x) = Z x)

include he in
theorem kernel (x : Line E) :
    High.kernel h p a v Y (L x) = L (High.kernel q p a v Z x) := by
  let T := (Slot.denominator F γ v)⁻¹ʳ
  let C := Line.move 0 (p.column η)
  let D := Line.move 0 (p.column θ)
  have hr (z : Line E) : Line.move 0 Y (L z) = Line.move 0 Z z := by
    apply BoundedContinuousFunction.ext
    intro j
    rw [Line.move_apply,Line.move_apply,Line.move_apply,sub_zero,sub_zero,he]
  have hc (z : Line (κ → ℝ)) : C z = L (D z) := by
    apply BoundedContinuousFunction.ext
    intro j
    unfold C D
    rw [Line.move_apply,Line.move_apply,Line.move_apply,sub_zero,sub_zero,column hw]
  change L x + (a • h.positive) (L x) +
      (a • h.positive) (C (T (Line.move 0 Y ((a • h.positive) (L x))))) =
    L (x + (a • q.positive) x +
      (a • q.positive) (D (T (Line.move 0 Z ((a • q.positive) x)))))
  rw [positive hw h q,hr,hc,positive hw h q,map_add (L),map_add (L)]

include he in
theorem residual (x : E) (n : ℕ) :
    High.residual h p a v Y n (R x) = R (High.residual q p a v Z n x) := by
  have hu : Line.atom (R x) = L (Line.atom x) := by
    apply BoundedContinuousFunction.ext
    intro j
    rw [Line.move_apply,sub_zero,Line.atom_apply,Line.atom_apply]
    split
    · rfl
    exact (map_zero _).symm
  rw [High.residual,High.residual,Slot.extract_apply,Slot.extract_apply,hu,
    kernel hw h q p a v he,Line.move_apply,sub_zero,map_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width
end
