module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Forward
import Mathlib.Tactic.NormNum

/-! The geometric sum through power n is the coefficient of the
one-period defect at depth n. Its discount matches the arm budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

open Speed.Depth.Radial.Magnetic.Word.Fold (positive_charge positive_apply positive_analytic)
open Network.Flow.Slot (Mass)

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {θ : Wide} (h : Slot.Room F u θ (F.ratio.val^3))
    (c : G →L[ℝ] Mass F u) {L : G →L[ℝ] G}

def correction (L : G →L[ℝ] G) : G →L[ℝ] Mass F u :=
  h.armSum (Flow.spread c (positive_charge (1/2) L))

theorem correction_sum (hL : |(1/2:ℝ)| * ‖L‖ < 1) :
    HasSum (fun n : ℕ => (h.advance n).comp
      (c.comp (Chart.Phase.geometric L (.ofNat (n+1))))) (correction h c L) := by
  have h₁ : |(1/2:ℝ)| * ‖(1 : G →L[ℝ] G)‖ < 1 := by
    have hm : ‖(1 : G →L[ℝ] G)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 1/2)).trans_lt (by norm_num)
  refine (gather_apply h.armTerm_bound (Slot.Room.budget_sum F) 1
    (Flow.spread c (positive_charge (1/2) L))).congr_fun fun n => ?_
  have he : h.armTerm n 1 = (2:ℝ)^n • h.advance n := one_smul ℝ _
  rw [he,Flow.spread_apply,positive_apply h₁ hL,ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,smul_smul,← mul_pow]
  norm_num

omit [CompleteSpace G] in
theorem geometric_apply (L : G →L[ℝ] G) (v : G) (n : ℕ) :
    (L^(n+1)) v = v + Chart.Phase.geometric L (.ofNat (n+1)) (L v-v) := by
  have hE : L^(n+1) = 1 + Chart.Phase.geometric L (.ofNat (n+1)) * (L-1) := by
    rw [Chart.Phase.geometric,geom_sum_mul,add_sub_cancel]
  exact congrArg (fun m : G →L[ℝ] G => m v) hE

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
