module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Place.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Product
import Mathlib.Tactic.Positivity

/-! Insert one variable graph and the fixed legs for this batch.
The continuous linear map has the product price without an additional
factor for the cardinality of the batch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Fan

open Network.Flow Finset Function
open Network.Flow.Slot (Mass)
open Letter.Period.Magnetic.Placement (Layout loss loss_nonneg)
open Letter.Period.Magnetic.Report (tile)

variable {κ : Type} {F : Frame κ} {m M N n a c : ℕ} {u : ℝ}
    (Y : Fan F m M N n u) {s : Finset (Fin n)}
    (hs : Span Y.bin M N a c s) (hk : Y.k ∉ s) (ha : a ≤ M)
    (η : Wide) (hA : 1 ≤ F.protect) (V : Fin n → Mass F u)

def slot (s : Finset (Fin n)) := (insert Y.k s).equivFin ⟨Y.k,mem_insert_self _ _⟩

theorem index_slot (s : Finset (Fin n)) : Y.index s (Y.slot s) = Y.k :=
  congrArg Subtype.val ((insert Y.k s).equivFin.symm_apply_apply _)

def attach : Mass F u →L[ℝ] Mass F u :=
  ((Y.layout hs hk ha).product η hA Y.small).toContinuousLinearMap (V ∘ Y.index s) (Y.slot s)

theorem attach_apply (x : Mass F u) :
    Y.attach hs hk ha η hA V x =
      (Y.layout hs hk ha).product η hA Y.small (update V Y.k x ∘ Y.index s) := by
  refine congrArg ((Y.layout hs hk ha).product η hA Y.small)
    (show update (V ∘ Y.index s) (Y.slot s) x = _ from ?_)
  funext i
  by_cases hi : i = Y.slot s
  · subst i
    rw [update_self,comp_apply,Y.index_slot,update_self]
  have he : Y.index s i ≠ Y.k := fun e => hi (Y.index_injective s (e.trans (Y.index_slot s).symm))
  rw [update_of_ne hi,comp_apply,comp_apply,update_of_ne he]

theorem prod_index (s : Finset (Fin n)) (g : Fin n → ℝ) :
    (∏ i, g (Y.index s i)) = ∏ i ∈ insert Y.k s, g i :=
  (Fintype.prod_equiv (insert Y.k s).equivFin.symm _
    (fun j : ↥(insert Y.k s) => g j) (fun _ => rfl)).trans (Finset.prod_coe_sort _ g)

include hs in
theorem ratio_price (i : Fin n) :
    (Y.ratio a c i).val^(-loss F η.val) ≤ (tile F m (Y.level a i)).val^(-loss F η.val) := by
  have h₁ := hs.stop.elim (fun h => h.trans Y.b.terminal.le) Eq.le
  have hc : (tile F m c).val ≤ 1 := (Y.b.mono h₁).trans_eq Y.b.full
  exact Real.rpow_le_rpow_of_nonpos (tile F _ _).property
    (le_div_self (tile F _ _).property.le (tile F _ _).property hc)
    (neg_nonpos.mpr (loss_nonneg F η.nonneg))

theorem attach_price (x : Mass F u) :
    ‖Y.attach hs hk ha η hA V x‖ ≤ Real.exp η.val *
      ((Y.ratio a c Y.k).val^(-loss F η.val) * ‖x‖ *
        ∏ i ∈ s, ‖V i‖ * (tile F m (Y.depth i)).val^(-loss F η.val)) := by
  rw [Y.attach_apply]
  refine ((Y.layout hs hk ha).product_bound η hA Y.small _).trans ?_
  let g (i : Fin n) := (Y.ratio a c i).val^(-loss F η.val) * ‖update V Y.k x i‖
  rw [Layout.cost,mul_assoc,← prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  change (∏ i, g (Y.index s i)) ≤ _
  rw [Y.prod_index,prod_insert hk]
  have he : g Y.k = (Y.ratio a c Y.k).val^(-loss F η.val) * ‖x‖ := by
    unfold g
    rw [update_self]
  rw [he]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ =>
    mul_nonneg (Real.rpow_pos_of_pos (Y.ratio a c i).property _).le (norm_nonneg _))
    fun i hi => ?_) (mul_nonneg (Real.rpow_pos_of_pos (Y.ratio a c Y.k).property _).le
      (norm_nonneg _))
  have hn : i ≠ Y.k := fun e => hk (e ▸ hi)
  unfold g
  rw [update_of_ne hn,mul_comm]
  have hp := Y.ratio_price hs η i
  rw [level,ite_eq_right hn] at hp
  exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Fan
end
