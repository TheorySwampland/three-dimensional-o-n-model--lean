module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Scope.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Rates
import Mathlib.Tactic.Linarith

/-! The physical arm has bounded expense per level. Its lowest
reference lies one step below the chain, and every center is
within four outer radii of the true insertion point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Extent

open Network Network.Flow
open Network.Flow.Room (armCost capSize bottom bottom_val fits_inner inner_size)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} (hf : Fit F) (b : Fin F.ends.count) (q : Sphere) (n : ℕ)

local notation "V" => Flow.arm F.ratio F.ends.unit (F.ends.inner b) q n
local notation "R" => F.ends.unit.val/F.ratio.val

include hf

theorem arm_cost :
    expense F.ratio.val (V).2 ≤ 5 + armCost F (capSize F) + n*2 := by
  have h := ((fits_inner hf b).pair hf (inner_size F b) vacant q n).size
  change expense F.ratio.val vacant.2 + expense F.ratio.val (V).2 ≤
    expense F.ratio.val (pad vacant q).2 + _ at h
  linarith only [h,Room.vacant_size F.ratio.val q,expense_nonneg F.ratio.val vacant.2]

theorem arm_items :
    ∀ i : Fin (V).1, R * (bottom F.ratio q n).2.val ≤ ((V).2 i).first ∧
      ((V).2 i).first ≤ 4*q.2.val ∧ radius (((V).2 i).center-q.1) ≤ 4*q.2.val := by
  have hT := (fits_inner hf b).lower hf (inner_size F b) q n
  have hu : R ≤ 1 := by
    refine (div_le_self F.ends.unit.property.le F.ratio_ge).trans ?_
    linarith only [hf.tiny,le_mul_of_one_le_left F.ends.unit.property.le hf.one]
  have hr : (bottom F.ratio q n).2.val ≤ q.2.val := by
    rw [bottom_val]
    exact mul_le_of_le_one_left q.2.property.le
      (inv_le_one_of_one_le₀ (one_le_pow₀ F.ratio_ge))
  have h₄ := mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 4)
  rw [Room.arm_eq]
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [join,Fin.append_left]
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      refine ⟨mul_le_of_le_one_left (bottom F.ratio q (n+1)).2.property.le hu,
        hr.trans (le_mul_of_one_le_left q.2.property.le (by norm_num)),?_⟩
      exact (Room.radial_zero q.1).le.trans (mul_nonneg (by norm_num) q.2.property.le)
  | right i =>
    simp only [join,Fin.append_right]
    exact ⟨hT.first i,((Flow.Item.first_le F.ratio_ge _).trans (hT.last i)).trans h₄,
      (hT.center i).trans h₄⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Extent
end
