module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Complex
import Mathlib.Tactic.Positivity
/-! Read the final disjoint packet together with its marked input. The list of ordinary slots may be empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final

open Finset
open scoped Classical

open Network Network.Flow
open Acceleration.Register (size)
open Acceleration.Support (Space Fiber)
open Acceleration.Scalar (Hull)
open Translation.Reversal (extend extend_norm extend_real)
open Precision.Forest (Read totalPrice operator operator_norm operator_point)

variable {κ : Type} {F : Frame κ} {η : Wide} {u r B : ℝ}
    {T : Finset (Finset Site)} {P : Fin (T.card+1) → Finset Site}
    {w : Finset Site → ℂ}

theorem operator_bound (e : Fin T.card ≃ ↥T)
    (R : Precision.Forest.Read (totalPrice F u r P η)) (x : ∀ i, Hull (Space F u r (P i)))
    (h₀ : 2*‖x 0‖ ≤ B)
    (hx : ∀ i : Fin T.card, 2*‖x i.succ‖ ≤ ‖w (e i).val‖) :
    ‖extend (operator R) x‖ ≤ B * ∏ X ∈ T, ‖w X‖ := by
  have h := (extend_norm (operator R)).trans (mul_le_of_le_one_right
    (by positivity) (operator_norm R))
  refine ((extend (operator R)).le_opNorm x).trans
    ((mul_le_mul_of_nonneg_right h (prod_nonneg fun _ _ => norm_nonneg _)).trans ?_)
  have he : (∏ i : Fin (T.card+1), 2*‖x i‖) = (2:ℝ)^(T.card+1) * ∏ i, ‖x i‖ := by
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [← he,Fin.prod_univ_succ,← prod_attach T (fun X => ‖w X‖),
    show T.attach = (univ : Finset ↥T) by ext; simp, ← e.prod_comp (fun X => ‖w X.val‖)]
  exact mul_le_mul h₀ (prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hx i))
    (by positivity) ((by positivity : 0 ≤ 2*‖x 0‖).trans h₀)

theorem real_value (R : Precision.Forest.Read (totalPrice F u r P η)) (x : ∀ i, Fiber F u r (P i)) :
    extend (operator R) (fun i => Acceleration.Scalar.embed _
      (Acceleration.Support.point η (x i))) = ↑(R.value x) := by
  rw [extend_real (operator R) (fun i => Acceleration.Support.point η (x i)),operator_point]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final
end
