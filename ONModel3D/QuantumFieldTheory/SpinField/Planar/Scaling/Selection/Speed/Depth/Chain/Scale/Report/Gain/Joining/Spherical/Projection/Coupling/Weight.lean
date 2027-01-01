module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Bond

/-! The unit correction depends only on the initial retuning. Factors
of the new chain and all subsequent changes of scale cancel exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Finset Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Atlas (Cell Space)
open MarkStep.Top (Bonds)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F}
    {δ K u s τ : ℝ} {ρ t : Spacing} {w y : Flow.Family} {n m b : ℕ}

def ratio (δ : ℝ) (w y : Flow.Family) := MarkStep.Top.factor δ w / MarkStep.Top.factor δ y

theorem positive (δ : ℝ) (w : Flow.Family) : 0 < MarkStep.Top.factor δ w :=
  prod_pos fun i _ => Real.rpow_pos_of_pos (w.2 i).first_pos δ

theorem same_ratio (δ : ℝ) (w : Flow.Family) : ratio δ w w = 1 :=
  div_self (positive δ w).ne'

theorem translate_factor (δ : ℝ) (z : Point 2) (w : Flow.Family) :
    MarkStep.Top.factor δ (Placement.translate z w) = MarkStep.Top.factor δ w := by
  simp only [MarkStep.Top.factor,Placement.translate,Function.comp_apply,Letter.Period.Magnetic.Placement.first_shift]
  rfl

theorem shrink_factor (δ : ℝ) (a : Spacing) (w : Flow.Family) :
    MarkStep.Top.factor δ (Slot.shrinkBy a w) = (a.val^δ)^w.1 * MarkStep.Top.factor δ w := by
  unfold MarkStep.Top.factor
  change (∏ i : Fin w.1, ((w.2 i).scale a).first ^ δ) = _
  simp only [Item.first_scale,Real.mul_rpow a.property.le (Item.first_pos _).le,
    prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

theorem join_factor (δ : ℝ) (v w : Flow.Family) :
    MarkStep.Top.factor δ (Flow.join v w) = MarkStep.Top.factor δ v * MarkStep.Top.factor δ w := by
  change (∏ i : Fin (v.1+w.1), (Fin.append v.2 w.2 i).first ^ δ) = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  rfl

theorem translate_ratio (δ : ℝ) (z : Point 2) (w y : Flow.Family) :
    ratio δ (Placement.translate z w) (Placement.translate z y) = ratio δ w y := by
  rw [ratio,translate_factor,translate_factor,ratio]

theorem arm_ratio (δ : ℝ) (F : Frame κ) (j : ℕ) (h : Bonds w y) :
    ratio δ (Slot.arm F j w) (Slot.arm F j y) = ratio δ w y := by
  rw [ratio,Slot.arm,Slot.arm,join_factor,join_factor,mul_div_mul_left _ _ (positive ..).ne',
    shrink_factor,shrink_factor,length h,mul_div_mul_left _ _
      (pow_ne_zero _ (Real.rpow_pos_of_pos (Slot.scale F (j+1)).property δ).ne')]
  rfl

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
