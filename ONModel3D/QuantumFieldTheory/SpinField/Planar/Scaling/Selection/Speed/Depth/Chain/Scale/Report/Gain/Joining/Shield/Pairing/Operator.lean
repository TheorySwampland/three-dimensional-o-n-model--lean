module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Operator

/-! If a reading has a sharper pointwise estimate, the same operator
on the normal tensor space has this sharper norm bound. This includes
the zero test, without normalizing by the probability of any event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Pairing

open Precision.Forest
open Network Network.Flow
open Acceleration.Support (Fiber Space tensor tensor_bound)
open Scaling.Selection.Letter.Period.Magnetic (N)

variable {κ : Type} {F : Frame κ} {u r b : ℝ} {n : ℕ}
    {P : Fin n → Finset Site} {η : Wide}

theorem operator_cost (R : Read (totalPrice F u r P η)) (hb : 0 ≤ b)
    (h : ∀ w, |R.value w| ≤ b * totalPrice F u r P η w) :
    ‖operator R‖ ≤ b := by
  have ht : ‖R.table‖ ≤ b := by
    refine (Table.norm_le hb).mpr fun w => ?_
    rw [Read.table,Table.ofBound_apply,Real.norm_eq_abs,abs_div,abs_of_pos (R.positive w)]
    exact (div_le_iff₀ (R.positive w)).mpr (h w)
  have hs : ‖R.test‖ ≤ b :=
    ContinuousLinearMap.opNorm_le_bound _ hb fun μ =>
      (N.norm_pair μ R.table).trans ((mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans_eq
        (mul_comm _ _))
  let a := fun i => Acceleration.Support.unit F u r (P i)
  exact (R.test.norm_compContinuousMultilinearMap_le (tensor a)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (tensor_bound a)).trans hs)

theorem operator_apply (R : Read (totalPrice F u r P η)) (hb : 0 ≤ b)
    (h : ∀ w, |R.value w| ≤ b * totalPrice F u r P η w)
    (x : ∀ i, Space F u r (P i)) :
    |operator R x| ≤ b * ∏ i, ‖x i‖ := by
  rw [← Real.norm_eq_abs]
  exact ((operator R).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (operator_cost R hb h) (prod_nonneg fun _ _ => norm_nonneg _))

end Pairing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
