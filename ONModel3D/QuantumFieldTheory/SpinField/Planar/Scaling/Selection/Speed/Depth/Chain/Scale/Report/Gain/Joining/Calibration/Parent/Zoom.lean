module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Commute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Shrink

/-! Moving a singleton into a rescaled chamber is contractive on
expansion. On contraction one pays only the fixed power of its scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Network Network.Flow MeasureTheory
open Slot (Local Mass point ValidLocal shrinkBy)
open Letter.Period.Magnetic
open Critical (Spacing)

variable {κ : Type} {F : Frame κ} {u v : ℝ} {η : Wide}

structure Zoom (F : Frame κ) (u v : ℝ) where
  factor : Spacing
  period : ∃ p : ℤ, factor.val = F.period^p
  inside : factor.val*u ≤ v

namespace Zoom

variable (z : Zoom F u v)

theorem valid (w : Local F u) : ValidLocal F v (shrinkBy z.factor w.val) := by
  obtain ⟨p,hp⟩ := z.period
  refine ⟨(legal_scale _ _).mpr w.property.1,Slot.tuned_shrink F hp w.property.2.1,fun i => ?_⟩
  change ‖(Item.scale z.factor (w.val.2 i)).center‖ +
    F.protect * (Item.scale z.factor (w.val.2 i)).last F.ratio.val < v
  rw [Item.center_scale,Item.last_scale,norm_smul_of_nonneg z.factor.property.le,
    mul_left_comm F.protect,← mul_add]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (w.property.2.2 i) z.factor.property) z.inside

def atom (w : Local F u) : Local F v := ⟨shrinkBy z.factor w.val,z.valid w⟩

theorem measurable : Measurable z.atom :=
  ((Slot.measurable_shrinkBy _).comp measurable_subtypeVal).subtype_mk

theorem large (hz : 1 ≤ z.factor.val) (η : Wide) (w : Local F u) :
    Slot.price F η.val (z.atom w).val ≤ Slot.price F η.val w.val := by
  have hg : gaps (shrinkBy z.factor w.val).2 2 ≤ gaps w.val.2 2 := by
    rw [Slot.gaps_shrinkBy]
    exact Flow.omega_mono (fun _ => Item.first_pos _) (div_le_self zero_le_two hz)
  have hc : count (z.atom w).val.2 = count w.val.2 := count_scale z.factor _
  have hs : Slot.size F (z.atom w).val ≤ Slot.size F w.val := by
    rw [Slot.size,Slot.size,hc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (gapRate_pos F.ratio.val).le)
  rw [Slot.price,Slot.price,hc]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs η.nonneg))
    (mul_nonneg (pow_nonneg F.cost_pos.le _) (pow_nonneg (markPrice_pos F.ratio.property).le _))

def cost (η : Wide) := max 1 (z.factor.val^(-Placement.loss F η.val))

theorem cost_one (η : Wide) : 1 ≤ z.cost η := le_max_left _ _

def ratio (η : Wide) (w : Local F u) :=
  Slot.price F η.val (z.atom w).val / Slot.price F η.val w.val

theorem measurable_ratio (η : Wide) : Measurable (z.ratio η) :=
  ((Slot.measurable_price _ _).comp
    (measurable_subtypeVal.comp z.measurable)).div ((Slot.measurable_price _ _).comp measurable_subtypeVal)

theorem bound (η : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2) (w : Local F u) :
    |z.ratio η w| ≤ z.cost η := by
  rw [ratio,abs_of_pos (div_pos (Slot.price_pos _ _ _) (Slot.price_pos _ _ _))]
  rcases le_total 1 z.factor.val with hz|hz
  · exact ((div_le_one (Slot.price_pos _ _ _)).mpr (z.large hz η w)).trans (z.cost_one η)
  have hb := Placement.place_price 0 z.factor w.property hA hu η.nonneg hz
  rw [Placement.place,Placement.translate_price] at hb
  exact ((div_le_iff₀ (Slot.price_pos _ _ _)).mpr hb).trans (le_max_right _ _)

end Zoom
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
