module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Position
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The local gap integral is subadditive under juxtaposition. Shrinking all positions adds only a logarithmic cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open MeasureTheory Volume
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)

variable {κ : Type} {F : Frame κ} {u η : ℝ}

private def cover (w : Family) (t : ℝ) :=
  balls (fun i => (w.2 i).center) (fun i => (w.2 i).first) t

private theorem cover_join (v w : Family) (t : ℝ) :
    cover (join v w) t = cover v t ∪ cover w t := by
  ext x
  simp only [cover,balls,Set.mem_iUnion,Set.mem_union,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i,h⟩
    cases i using Fin.addCases with
    | left i => exact Or.inl ⟨i,by simpa only [join,Fin.append_left] using h⟩
    | right i => exact Or.inr ⟨i,by simpa only [join,Fin.append_right] using h⟩
  rintro (⟨i,h⟩ | ⟨i,h⟩)
  · exact ⟨i.castAdd w.1,by simpa only [join,Fin.append_left] using h⟩
  · exact ⟨i.natAdd v.1,by simpa only [join,Fin.append_right] using h⟩

theorem gaps_join (v w : Family) (D : ℝ) :
    gaps (join v w).2 D ≤ gaps v.2 D + gaps w.2 D := by
  have hi (x : Family) := Volume.integrable (fun i => (x.2 i).center)
    (fun i => (x.2 i).first) D (fun i => Item.first_pos _)
  unfold gaps omega
  rw [← integral_add (hi v) (hi w)]
  refine setIntegral_mono_on (hi (join v w)) ((hi v).add (hi w)) measurableSet_Ioc fun t _ => ?_
  change volume.real (cover (join v w) t) / t^4 ≤
    volume.real (cover v t) / t^4 + volume.real (cover w t) / t^4
  rw [cover_join,← add_div]
  exact div_le_div_of_nonneg_right (measureReal_union_le _ _) (by positivity)

theorem size_join (F : Frame κ) (v w : Family) :
    size F (join v w) ≤ size F v + size F w := by
  have hg := mul_le_mul_of_nonneg_left (gaps_join v w 2) (gapRate_pos F.ratio.val).le
  rw [size,size,size,count_join,
    show ((join v w).1:ℝ) = (v.1:ℝ) + w.1 from Nat.cast_add _ _]
  push_cast
  linarith only [hg]

theorem price_join (F : Frame κ) (hη : 0 ≤ η) (v w : Family) :
    price F η (join v w) ≤ price F η v * price F η w := by
  have hg := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (size_join F v w) hη)
  rw [mul_add,Real.exp_add] at hg
  rw [price,price,price,count_join,show (join v w).1 = v.1 + w.1 from rfl,pow_add,pow_add]
  have hC := F.cost_pos
  have hB := markPrice_pos F.ratio.property
  exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq (by ring)

/-- Scale every leg and every chain at once. -/
def shrinkBy (a : Spacing) (w : Family) : Family := ⟨w.1,Item.scale a ∘ w.2⟩

theorem measurable_shrinkBy (a : Spacing) : Measurable (shrinkBy a) :=
  measurable_family fun n => (measurable_mk n).comp (measurable_pi_iff.mpr fun i =>
    (Item.measurable_scale a).comp (measurable_pi_apply i))

theorem gaps_shrinkBy (a : Spacing) (w : Family) :
    gaps (shrinkBy a w).2 2 = gaps w.2 (2 / a.val) := by
  have ha : 0 < a.val := a.property
  have h := omega_scale (fun i => (w.2 i).center) (fun i => (w.2 i).first) ha
    (by positivity : 0 ≤ 2 / a.val)
  rw [mul_div_cancel₀ _ ha.ne'] at h
  unfold gaps
  refine Eq.trans ?_ h
  congr 1
  · exact funext fun i => Item.center_scale a (w.2 i)
  · exact funext fun i => Item.first_scale a (w.2 i)

theorem gaps_shrink_le {w : Family} (hw : ValidLocal F u w) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    {a : Spacing} (ha : a.val ≤ 1) :
    gaps (shrinkBy a w).2 2 ≤ gaps w.2 2 + 8*unitVolume*Real.log a.val⁻¹ := by
  have ha₀ : 0 < a.val := a.property
  have ha' : 2 ≤ 2 / a.val := (le_div_iff₀ ha₀).mpr (mul_le_of_le_one_right (by norm_num) ha)
  rw [gaps_shrinkBy]
  have hd (i j) : radius ((w.2 i).center - (w.2 j).center) ≤ 2 :=
    (distance_le_breadth F.ratio.val w.2 i j).trans (hw.diameter hA hu)
  have h := omega_beyond (fun i => (w.2 i).first_pos) hd two_pos ha'
  rw [show 2 / a.val / 2 = a.val⁻¹ by ring] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
