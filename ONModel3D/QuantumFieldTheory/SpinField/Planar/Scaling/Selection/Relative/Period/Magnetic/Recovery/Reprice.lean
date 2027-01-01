module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normal.Closed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Mass
import Mathlib.Tactic.Positivity

/-! A graph with the stronger width in a smaller cube gives a
contractive input in every wider cube at the weaker width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery

open Network Network.Flow
open Slot (Mass Local price price_pos point)

variable {κ : Type} {F : Network.Flow.Frame κ} {q u : ℝ} {η θ : Wide}

theorem price_le (h : η.val ≤ θ.val) (w : Family) :
    price F η.val w ≤ price F θ.val w := by
  have hg : 0 ≤ gaps w.2 2 := Volume.nonneg _ _ _
  have hr := gapRate_pos F.ratio.val
  have hs : 0 ≤ Slot.size F w := by unfold Slot.size; positivity
  have hc := F.cost_pos
  have hm := markPrice_pos F.ratio.property
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hs))
    (by positivity)

def includeLocal (h : q ≤ u) (w : Local F q) : Local F u :=
  ⟨w.val,w.property.1,w.property.2.1,fun i => (w.property.2.2 i).trans_le h⟩

theorem include_measurable (h : q ≤ u) : Measurable (includeLocal (F := F) h) :=
  measurable_subtypeVal.subtype_mk

def ratio (η θ : Wide) (w : Local F q) := price F η.val w.val / price F θ.val w.val

theorem ratio_measurable : Measurable (ratio (F := F) (q := q) η θ) :=
  ((Slot.measurable_price _ _).comp measurable_subtypeVal).div
    ((Slot.measurable_price _ _).comp measurable_subtypeVal)

theorem ratio_le (h : η.val ≤ θ.val) (w : Local F q) : |ratio η θ w| ≤ 1 := by
  rw [ratio,abs_of_pos (div_pos (price_pos _ _ _) (price_pos _ _ _)),
    div_le_one (price_pos _ _ _)]
  exact price_le h _

def reprice (h : q ≤ u) (hη : η.val ≤ θ.val) : Mass F q →L[ℝ] Mass F u :=
  N.push (includeLocal h) (ratio η θ) (include_measurable h) ratio_measurable zero_le_one
    (ratio_le hη)

theorem reprice_norm (h : q ≤ u) (hη : η.val ≤ θ.val) : ‖reprice (F := F) h hη‖ ≤ 1 :=
  N.norm_push_le _ _ _ _ _ _

theorem reprice_point (h : q ≤ u) (hη : η.val ≤ θ.val) (w : Local F q) :
    reprice h hη (point θ w) = point η (includeLocal h w) := by
  rw [point,map_smul,reprice,N.push_dirac,smul_smul,ratio,mul_div_cancel₀ _ (price_pos _ _ _).ne']
  rfl

theorem reprice_vacuum (h : q ≤ u) (hη : η.val ≤ θ.val) :
    reprice h hη (Report.vacuum F q θ) = Report.vacuum F u η :=
  reprice_point h hη _

theorem reprice_tested (h : q ≤ u) (hη : η.val ≤ θ.val) (L : Table.Map (Local F u)) :
    Initial.Tested (fun M => N.eval _ (reprice h hη M) L) :=
  ⟨N.pull (includeLocal h) (ratio η θ) (include_measurable h) ratio_measurable
    zero_le_one (ratio_le hη) L,fun _ => rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery
end
