module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Place.Cost

/-! The larger scale factor at the first root saves price. Hence
the old bound for a direct attachment is still available. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Width

open Network Network.Flow Finset Function
open Slot (Mass)
open Letter.Period.Magnetic.Report (tile)
open Letter.Period.Magnetic.Placement (loss loss_nonneg)
open scoped Classical

variable {κ : Type} {F : Frame κ} {m M N n c : ℕ} {u v ρ : ℝ}
    (h : Width F u v) (Y : Fan F m M N n u)
    {s : Finset (Fin n)} (hs : Span Y.bin M N 0 c s)
    (hk : Y.k ∉ s) (hm : 1 ≤ M) (hc : 1 ≤ c)
    (η : Wide) (hA : 1 ≤ F.protect) (V : Fin n → Mass F u)

theorem weighted (hρ : 1 ≤ ρ) (x : Mass F u) :
    ρ^c * ‖h.attach Y hs hk hm hc η hA V x‖ ≤
      (fee F η ρ c * ∏ i ∈ s, Y.attached η V i) * (ρ^0 * ‖x‖) := by
  have h₀ : 0 ≤ ρ := zero_le_one.trans hρ
  rw [h.attach_apply,group]
  have he (i : Fin n) : (Y.ratio 1 c i).val^(-loss F η.val) ≤
      (Y.ratio 0 c i).val^(-loss F η.val) := by
    apply Real.rpow_le_rpow_of_nonpos (Y.ratio 0 c i).property _ (neg_nonpos.mpr (loss_nonneg F η.nonneg))
    apply div_le_div_of_nonneg_right _ (tile F m c).property.le
    apply Y.b.mono
    by_cases hi : i = Y.k <;> simp [Fan.level,hi]
  let W := update V Y.k x ∘ Y.index s
  have hl := (h.first Y hs hk hm hc).product_bound η hA Y.small W
  refine (mul_le_mul_of_nonneg_left hl (pow_nonneg h₀ _)).trans ?_
  let f := fun i => (Y.ratio 0 c i).val^(-loss F η.val) * ‖update V Y.k x i‖
  have ht : (h.first Y hs hk hm hc).cost η.val * ∏ i, ‖W i‖ ≤
      Real.exp η.val * ∏ i, f (Y.index s i) := by
    rw [Layout.cost,mul_assoc,← prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ =>
      mul_nonneg (Real.rpow_pos_of_pos (Y.ratio 1 c _).property _).le (norm_nonneg _))
      (fun i _ => mul_le_mul_of_nonneg_right (he _) (norm_nonneg _))) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left ht (pow_nonneg h₀ _)).trans ?_
  rw [Y.prod_index,prod_insert hk,show f Y.k =
    (Y.ratio 0 c Y.k).val^(-loss F η.val) * ‖x‖ by simp only [f,update_self]]
  have hb := prod_le_prod₀ (s := s) (f := f) (g := Y.attached η V)
    (fun i _ => mul_nonneg (Real.rpow_pos_of_pos (Y.ratio 0 c i).property _).le (norm_nonneg _))
    (fun i hi => by
      have hn : i ≠ Y.k := fun e => hk (e ▸ hi)
      have hp := Y.ratio_price hs η i
      rw [Fan.level,ite_eq_right hn] at hp
      rw [show f i = (Y.ratio 0 c i).val^(-loss F η.val) * ‖V i‖ by simp [f,hn],
        Fan.attached,mul_comm]
      exact mul_le_mul_of_nonneg_left hp (norm_nonneg _))
  have hr := Y.root_fee η (ρ := ρ) hs.mono
  rw [Nat.sub_zero] at hr
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (mul_nonneg
      (Real.rpow_pos_of_pos (Y.ratio 0 c Y.k).property _).le (norm_nonneg _)))
    (Real.exp_pos _).le) (pow_nonneg h₀ _)).trans_eq ?_
  rw [← mul_assoc,← mul_assoc,← mul_assoc,hr]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Width
end
