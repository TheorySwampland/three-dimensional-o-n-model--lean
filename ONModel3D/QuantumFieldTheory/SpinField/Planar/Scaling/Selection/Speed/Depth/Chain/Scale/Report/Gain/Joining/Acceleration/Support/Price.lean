module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Volume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Moving all slots of a support through one block costs
one fixed factor per occupied site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Network.Flow.Slot (price price_pos Mass Local ValidLocal)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y : Finset Site} {n : ℕ}

open Critical (Spacing)
open Network.Flow.Slot (shrinkBy size)
open Letter.Period.Magnetic.Placement (place shift translate)
open Network.Volume (unitVolume)

variable {w : Flow.Family} {a : Spacing}

theorem Carrier.gap (hw : Carrier F u r X w) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (ha : a.val ≤ 1) :
    gaps (shrinkBy a w).2 2 ≤ gaps w.2 2 + X.card*(8*unitVolume)*Real.log a.val⁻¹ := by
  have hi (i : Fin w.1) : ∃ x ∈ X,
      QFTInfra.Foundation.radius ((w.2 i).center - r • embed x) ≤ 2 := by
    obtain ⟨x,hx,hh⟩ := hw.2.2 i
    refine ⟨x,hx,(Current.Multiple.radius_le_norm _).trans ?_⟩
    linarith only [hu,hh,mul_pos (one_pos.trans_le hA) ((w.2 i).last_pos F.ratio_ge)]
  have hu' : 2 ≤ 2 / a.val := (le_div_iff₀ a.property).mpr
    (mul_le_of_le_one_right (by norm_num) ha)
  rw [Slot.gaps_shrinkBy]
  have hh := omega_cover (a := fun i => (w.2 i).first) (fun i => (w.2 i).first_pos)
    hi two_pos hu'
  rw [show 2 / a.val / 2 = a.val⁻¹ by ring] at hh
  exact hh

theorem Carrier.cost (hw : Carrier F u r X w) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (b : Point 2) {η : ℝ} (hη : 0 ≤ η) (ha : a.val ≤ 1) :
    Slot.price F η (Letter.Period.Magnetic.Placement.place b a w) ≤
      (a.val^(-Letter.Period.Magnetic.Placement.loss F η))^X.card * Slot.price F η w := by
  have hg := hw.gap hA hu ha
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hg (gapRate_pos F.ratio.val).le) hη
  have hc : count (shrinkBy a w).2 = count w.2 := count_scale _ _
  have he : η * size F (shrinkBy a w) ≤ Real.log a.val *
      (-Letter.Period.Magnetic.Placement.loss F η * X.card) + η * size F w := by
    rw [Real.log_inv] at h
    rw [size,size,hc,show ((shrinkBy a w).1:ℝ) = (w.1:ℝ) from rfl,
      Letter.Period.Magnetic.Placement.loss]
    linarith only [h]
  have hr := Real.exp_le_exp.mpr he
  rw [Real.exp_add,← Real.rpow_def_of_pos a.property,Real.rpow_mul_natCast a.property.le] at hr
  rw [Letter.Period.Magnetic.Placement.place,Letter.Period.Magnetic.Placement.translate_price,Slot.price,Slot.price,hc,
    show F.cost^(shrinkBy a w).1 = F.cost^w.1 from rfl,
    mul_left_comm ((a.val ^ (-Letter.Period.Magnetic.Placement.loss F η))^X.card)]
  have hC := F.cost_pos
  have hB := markPrice_pos F.ratio.property
  exact mul_le_mul_of_nonneg_left hr (by positivity)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support
end
