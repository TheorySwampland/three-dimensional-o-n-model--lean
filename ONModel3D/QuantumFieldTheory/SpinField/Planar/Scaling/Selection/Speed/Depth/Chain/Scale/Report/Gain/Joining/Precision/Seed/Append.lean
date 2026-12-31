module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Spacing
import Mathlib.Tactic.Linarith

/-! Keep the selected sites first, as in the unmarked input.
Graphs on the remaining sites can be appended without changing
the labels of the selected graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space point unit)
open Acceleration.Start (includeCell)
open Network.Flow.Slot (price price_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y Z : Finset Site}
    {η θ : Wide} {l k m n : ℕ}

namespace Append

abbrev Pair (F : Frame κ) (r : ℝ) (X Y : Finset Site) :=
  Fiber F (r/2) r Y × Fiber F (r/2) r (X \ Y)


theorem apart (hr : 0 < r) (w : Pair F r X Y) :
    FreePair F.protect F.ratio.val w.1.val w.2.val := by
  intro i j
  obtain ⟨x,hx,he⟩ := w.1.property.2.2 i
  obtain ⟨y,hy,hf⟩ := w.2.property.2.2 j
  have hxy : x ≠ y := fun he => (Finset.mem_sdiff.mp hy).2 (he ▸ hx)
  have hh : r ≤ ‖r • Stress.Fixed.Construction.Mesh.Root.embed x - r • Stress.Fixed.Construction.Mesh.Root.embed y‖ := by
    rw [← smul_sub,norm_smul_of_nonneg hr.le]
    exact le_mul_of_one_le_right hr.le (Acceleration.Start.spacing hxy)
  let c := (w.1.val.2 i).center
  let d := (w.2.val.2 j).center
  have ht := (dist_triangle (r • Stress.Fixed.Construction.Mesh.Root.embed x) c (r • Stress.Fixed.Construction.Mesh.Root.embed y)).trans
    (add_le_add_right (dist_triangle c d (r • Stress.Fixed.Construction.Mesh.Root.embed y)) _)
  rw [dist_comm (r • Stress.Fixed.Construction.Mesh.Root.embed x) c] at ht
  simp only [dist_eq_norm,c,d] at ht
  left
  unfold Apart
  exact lt_of_lt_of_le (by linarith only [he,hf,ht,hh])
    (Current.Multiple.norm_le_radius _)

def append (hr : 0 < r) (hu : r/2 ≤ u) (hy : Y ⊆ X)
    (w : Pair F r X Y) : Fiber F u r X :=
  ⟨_,Acceleration.Support.joined (w.1.property.enlarge hu hy)
    (w.2.property.enlarge hu Finset.sdiff_subset) (apart hr w)⟩

theorem measurable_append (hr : 0 < r) (hu : r/2 ≤ u) (hy : Y ⊆ X) :
    Measurable (append (F := F) hr hu hy) :=
  (measurable_join.comp ((measurable_subtypeVal.comp measurable_fst).prodMk
    (measurable_subtypeVal.comp measurable_snd))).subtype_mk

def ratio (η : Wide) (w : Pair F r X Y) :=
  Slot.price F η.val (Flow.join w.1.val w.2.val) /
    (Slot.price F η.val w.1.val * Slot.price F η.val w.2.val)

theorem measurable_ratio (η : Wide) :
    Measurable (ratio (F := F) (r := r) (X := X) (Y := Y) η) :=
  ((Slot.measurable_price F η.val).comp (measurable_join.comp
    ((measurable_subtypeVal.comp measurable_fst).prodMk
      (measurable_subtypeVal.comp measurable_snd)))).div
      (((Slot.measurable_price F η.val).comp (measurable_subtypeVal.comp measurable_fst)).mul
        ((Slot.measurable_price F η.val).comp (measurable_subtypeVal.comp measurable_snd)))

theorem ratio_le (η : Wide) (w : Pair F r X Y) : |ratio η w| ≤ 1 := by
  have h := mul_pos (price_pos F η.val w.1.val) (price_pos F η.val w.2.val)
  rw [ratio,abs_of_pos (div_pos (price_pos _ _ _) h),div_le_one h]
  exact Slot.price_join F η.nonneg _ _

def move (η : Wide) (hr : 0 < r) (hu : r/2 ≤ u) (hy : Y ⊆ X) :
    N (Pair F r X Y) →L[ℝ] Space F u r X :=
  N.push (append hr hu hy) (ratio η) (measurable_append hr hu hy) (measurable_ratio η)
    zero_le_one (ratio_le η)

theorem move_bound (η : Wide) (hr : 0 < r) (hu : r/2 ≤ u) (hy : Y ⊆ X) :
    ‖move (F := F) η hr hu hy‖ ≤ 1 := N.norm_push_le _ _ _ _ _ _

end Append

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
