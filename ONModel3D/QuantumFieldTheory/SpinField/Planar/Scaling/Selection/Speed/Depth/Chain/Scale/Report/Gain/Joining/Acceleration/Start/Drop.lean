module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Carrier

/-! Changing weight and enlarging the enclosing support preserve the unweighted point represented by a local graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

open MeasureTheory
open Support (Carrier Fiber Space point)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (price price_pos)

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X Y : Finset Site}
    {η θ : Wide}


theorem cost_nonneg (F : Frame κ) (w : Flow.Family) : 0 ≤ Slot.size F w := by
  have hp : 0 ≤ gaps w.2 2 := Volume.nonneg _ _ _
  exact add_nonneg (by positivity) (mul_nonneg (gapRate_pos _).le hp)

def damp (F : Frame κ) (d : ℝ) (w : Flow.Family) := Real.exp (-d * Slot.size F w)

theorem damp_bound (F : Frame κ) {d : ℝ} (hd : 0 ≤ d) (w : Flow.Family) :
    |damp F d w| ≤ 1 := by
  rw [damp,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (cost_nonneg _ _)

theorem measurable_damp (F : Frame κ) (d : ℝ) : Measurable (damp F d) :=
  (measurable_const.mul (Slot.measurable_size F)).exp

theorem price_damp (F : Frame κ) (a d : ℝ) (w : Flow.Family) :
    price F a w * damp F d w = price F (a-d) w := by
  rw [price,damp,price,mul_assoc,← Real.exp_add,neg_mul,← sub_eq_add_neg,← sub_mul]

def drop (F : Frame κ) (u r : ℝ) (X : Finset Site) (h : η.val ≤ θ.val) :
    Space F u r X →L[ℝ] Space F u r X :=
  N.push id (fun w => damp F (θ.val-η.val) w.val) measurable_id
    ((measurable_damp _ _).comp measurable_subtypeVal) zero_le_one
    (fun _ => damp_bound _ (sub_nonneg.mpr h) _)

theorem drop_bound (h : η.val ≤ θ.val) : ‖drop F u r X h‖ ≤ 1 :=
  N.norm_push_le _ _ _ _ _ _

theorem drop_point (h : η.val ≤ θ.val) (w : Fiber F u r X) :
    drop F u r X h (point θ w) = point η w := by
  rw [drop,point,map_smul,N.push_dirac,smul_smul,price_damp,sub_sub_cancel]
  rfl

def includeCell (F : Frame κ) (r : ℝ) (hu : u ≤ v) (hX : X ⊆ Y) :
    Space F u r X →L[ℝ] Space F v r Y :=
  N.reindex (fun w => ⟨w.val,w.property.enlarge hu hX⟩) measurable_subtypeVal.subtype_mk

theorem includeCell_bound (hu : u ≤ v) (hX : X ⊆ Y) : ‖includeCell F r hu hX‖ ≤ 1 :=
  N.norm_reindex_le _ _

theorem includeCell_point (hu : u ≤ v) (hX : X ⊆ Y) (w : Fiber F u r X) :
    includeCell F r hu hX (point η w) =
      point η (⟨w.val,w.property.enlarge hu hX⟩ : Fiber F v r Y) := by
  rw [includeCell,point,map_smul,N.reindex_dirac]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
