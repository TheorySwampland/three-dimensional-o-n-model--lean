module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Shell

/-! The first attachment raises the distinguished slot by one
period but keeps every other slot on its actual depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Width

open Network Network.Flow Finset Function
open Slot (Local Mass)
open Letter.Period.Magnetic.Report (tile)
open scoped Classical

variable {κ : Type} {F : Frame κ} {m M N n c : ℕ} {u v : ℝ}
    (h : Width F u v) (Y : Fan F m M N n u)
    {s : Finset (Fin n)} (hs : Span Y.bin M N 0 c s)
    (hk : Y.k ∉ s) (hm : 1 ≤ M) (hc : 1 ≤ c)

def first : Layout F u (insert Y.k s).card where
  center i := Y.center c (Y.index s i)
  scale i := Y.ratio 1 c (Y.index s i)
  room i := widthAt Y v (Y.index s i)
  small i := by
    apply (div_le_one (tile F m c).property).mpr
    by_cases hi : Y.index s i = Y.k
    · rw [Fan.level,ite_eq_left hi]
      exact Y.b.mono hc
    rw [Fan.level,ite_eq_right hi]
    have ht := Y.fitted hs hk (Nat.zero_le M) _ (Y.index_mem s i)
    rwa [Fan.level,ite_eq_right hi] at ht
  period i := Y.lattice 1 c _
  inside i := by
    let j := Y.index s i
    have ht := h.contained Y hs hk hm hc j (Y.index_mem s i)
    rw [Fan.center,norm_smul_of_nonneg (inv_pos.mpr (tile F m c).property).le]
    change (tile F m c).val⁻¹ * ‖Y.x j-Y.origin c‖ +
      (tile F m (Y.level 1 j)).val / (tile F m c).val * widthAt Y v j ≤ u
    rwa [div_eq_inv_mul,mul_assoc,← mul_add,inv_mul_le_iff₀ (tile F m c).property]
  apart i j hij := by
    have ht := h.apart Y _ _ ((Y.index_injective s).ne hij)
    rw [Fan.center,Fan.center,← smul_sub,sub_sub_sub_cancel_right,
      norm_smul_of_nonneg (inv_pos.mpr (tile F m c).property).le]
    simp only [Fan.ratio,div_eq_inv_mul,mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left ht (inv_pos.mpr (tile F m c).property).le

variable (η : Wide) (hA : 1 ≤ F.protect)

def group (V : Fin n → Mass F u) :=
  (h.first Y hs hk hm hc).product η hA Y.small (V ∘ Y.index s)

def attach (V : Fin n → Mass F u) : Mass F u →L[ℝ] Mass F u :=
  ((h.first Y hs hk hm hc).product η hA Y.small).toContinuousLinearMap (V ∘ Y.index s) (Y.slot s)

theorem attach_apply (V : Fin n → Mass F u) (x : Mass F u) :
    h.attach Y hs hk hm hc η hA V x = h.group Y hs hk hm hc η hA (update V Y.k x) := by
  refine congrArg ((h.first Y hs hk hm hc).product η hA Y.small)
    (show update (V ∘ Y.index s) (Y.slot s) x = _ from ?_)
  funext i
  by_cases hi : i = Y.slot s
  · subst i
    rw [update_self,comp_apply,Y.index_slot,update_self]
  have he : Y.index s i ≠ Y.k := fun e => hi (Y.index_injective s (e.trans (Y.index_slot s).symm))
  rw [update_of_ne hi,comp_apply,comp_apply,update_of_ne he]

theorem allowed (x : Fin n → Local F u) :
    (h.first Y hs hk hm hc).allowed (x ∘ Y.index s) ↔ Slot.ValidLocal F v (x Y.k).val := by
  rw [Layout.allowed_iff _ _ (Y.slot s) (fun i hi => ?_)]
  · simp only [first,widthAt,comp_apply,Y.index_slot,ite_true]
  exact ite_eq_right (fun e => hi (Y.index_injective s (e.trans (Y.index_slot s).symm)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Width
end
