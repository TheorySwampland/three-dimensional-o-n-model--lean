module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Layout

/-! Use the usual price for every leg, including the distinguished
wide letter. Invalid inputs cost nothing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Layout

open Network Network.Flow Function
open Slot (Local Mass Room point price price_pos)
open Letter.Period.Magnetic
open scoped Classical

variable {κ : Type} {F : Frame κ} {u : ℝ} {n : ℕ}
    (L : Layout F u n) (η : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2)

def move : N (Fin n → Local F u) →L[ℝ] Mass F u :=
  N.push L.assemble (fun x => L.ratio x η.val) L.measurable_assemble (L.measurable_ratio _)
    (L.cost_pos _).le (fun x => L.ratio_le x hA hu η.nonneg)

theorem norm_move_le : ‖L.move η hA hu‖ ≤ L.cost η.val :=
  N.norm_push_le _ _ _ _ _ _

def product : Mass F u [×n]→L[ℝ] Mass F u :=
  (L.move η hA hu).compContinuousMultilinearMap (N.tensor (Local F u) n)

theorem product_bound (y : Fin n → Mass F u) :
    ‖L.product η hA hu y‖ ≤ L.cost η.val * ∏ i, ‖y i‖ := by
  refine ((L.product η hA hu).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_
    (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  refine ((L.move η hA hu).norm_compContinuousMultilinearMap_le _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (N.norm_tensor_le _ _)).trans
    (L.norm_move_le η hA hu)

theorem product_point (x : Fin n → Local F u) :
    L.product η hA hu (fun i => point η (x i)) =
      if L.allowed x then point η (L.assemble x) else 0 := by
  rw [show (fun i => point η (x i)) =
    (fun i => Slot.price F η.val (x i).val • N.dirac (x i)) from rfl,
    (L.product η hA hu).map_smul_univ (fun i => Slot.price F η.val (x i).val)
      (fun i => N.dirac (x i))]
  change _ • L.move η hA hu (N.tensor _ n (fun i => N.dirac (x i))) = _
  rw [N.tensor_dirac,move,N.push_dirac,smul_smul,ratio,point]
  split
  · exact congrArg (fun c : ℝ => c • N.dirac (L.assemble x))
      (mul_div_cancel₀ _ (Finset.prod_pos fun i _ => Slot.price_pos F η.val (x i).val).ne')
  rw [mul_zero,zero_smul]

theorem tested (Y : Fin n → Mass F u) (i : Fin n) (P : Table.Map (Local F u)) :
    Initial.Tested (fun x => N.eval _ (L.product η hA hu (update Y i x)) P) :=
  Initial.tuple_tested Y i (N.pull L.assemble (fun x => L.ratio x η.val)
    L.measurable_assemble (L.measurable_ratio _) (L.cost_pos _).le
    (fun x => L.ratio_le x hA hu η.nonneg) P)

theorem separate (T : Mass F u →L[ℝ] ℝ) (ht : Initial.Tested T) :
    ∀ Y i, Initial.Tested (fun x => T (L.product η hA hu (update Y i x))) := by
  obtain ⟨P,hP⟩ := ht
  intro Y i
  simp only [hP]
  exact L.tested η hA hu Y i P

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Layout
end
