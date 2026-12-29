module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Compare
import Mathlib.Tactic.Linarith

/-! # Two equal contributions to a centered straight band

Splitting the band at zero makes the lower and upper tests
congruent by a half turn, up to the null line at height zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R e x y t u : ℝ} {F : Frame} {g : ℝ → ℝ}

def up (F : Frame) := F.flatBand ∩ {z | 0 ≤ F.y z}

def down (F : Frame) := F.flatBand ∩ {z | F.y z < 0}

theorem window_up (F : Frame) : Sweep.Window (up F) :=
  ⟨F.window_flatBand.measurable.inter
    (isClosed_le continuous_const F.continuous_y).measurableSet,
    F.window_flatBand.bounded.subset inter_subset_left⟩

theorem window_down (F : Frame) : Sweep.Window (down F) :=
  ⟨F.window_flatBand.measurable.inter
    (isOpen_lt F.continuous_y continuous_const).measurableSet,
    F.window_flatBand.bounded.subset inter_subset_left⟩

theorem axis_bar (he : F.e ≤ 4*F.R) (z : ℂ) :
    z ∈ up F ↔ axis F z ∈ bar F.R F.e := by
  simp only [up,Frame.flatBand,Frame.flatZone,bar,axis_re,axis_im,mem_inter_iff,mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_,hx,hy⟩,hz⟩
    exact ⟨hx,hz,(le_abs_self _).trans_lt hy⟩
  rintro ⟨hx,hz,hy⟩
  rw [abs_of_nonneg hz]
  exact ⟨⟨⟨by linarith only [hx,abs_nonneg (F.x z)],hy.trans_le he⟩,hx,hy⟩,hz⟩

theorem turn_bar (he : F.e ≤ 4*F.R) (hz : F.y z ≠ 0) :
    z ∈ down F ↔ -axis F z ∈ bar F.R F.e := by
  simp only [down,Frame.flatBand,Frame.flatZone,bar,Complex.neg_re,Complex.neg_im,
    abs_neg,axis_re,axis_im,mem_inter_iff,mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_,hx,hy⟩,ha⟩
    exact ⟨hx,neg_nonneg.mpr ha.le,(neg_le_abs _).trans_lt hy⟩
  rintro ⟨hx,ha,hy⟩
  have ht := lt_of_le_of_ne (neg_nonneg.mp ha) hz
  rw [abs_of_neg ht]
  exact ⟨⟨⟨by linarith only [hx,abs_nonneg (F.x z)],hy.trans_le he⟩,hx,hy⟩,ht⟩

theorem up_price (ht : TranslationInvariant S) (he : F.e ≤ 4*F.R) :
    price S (up F) (F.flatLower ∪ down F) F.flatUpper =
      one S (6*F.R/5) (4*F.R) F.R F.e := by
  apply rigid_price ht (axis_rigid F) (window_up F) (F.window_flatLower.union (window_down F))
    F.window_flatUpper (window_bar ..) (window_bottom ..) ((window_top ..).sdiff (window_bar ..))
  · exact .of_forall (axis_bar he)
  · refine .of_forall fun z => ?_
    simp only [bottom,Frame.flatLower,down,mem_union,mem_inter_iff,Set.mem_sdiff,
      axis_room,mem_ofPred_eq,axis_im]
    have hh : z ∈ F.flatBand → z ∈ F.flatZone := fun hz => hz.1
    grind
  refine .of_forall fun z => ?_
  simp only [top,Frame.flatUpper,mem_inter_iff,Set.mem_sdiff,axis_room,mem_ofPred_eq,axis_im,
    ← axis_bar he]
  simp only [up,mem_inter_iff,mem_ofPred_eq]
  grind

theorem down_price (ht : TranslationInvariant S) (he : F.e ≤ 4*F.R) :
    price S (down F) F.flatLower (F.flatUpper ∪ up F) =
      one S (6*F.R/5) (4*F.R) F.R F.e := by
  rw [price,add_comm]
  apply rigid_price ht (axis_rigid F).negative (window_down F)
    (F.window_flatUpper.union (window_up F)) F.window_flatLower
    (window_bar ..) (window_bottom ..) ((window_top ..).sdiff (window_bar ..))
  · exact (Front.avoid F 0).mono fun _ hz => turn_bar he hz
  · filter_upwards [Front.avoid F 0] with z hz
    simp only [bottom,Frame.flatUpper,up,mem_union,mem_inter_iff,Set.mem_sdiff,
      turn_room,Complex.neg_im,mem_ofPred_eq,axis_im]
    have hh : z ∈ F.flatBand → z ∈ F.flatZone := fun h => h.1
    grind
  filter_upwards [Front.avoid F 0] with z hz
  simp only [top,Frame.flatLower,mem_inter_iff,Set.mem_sdiff,turn_room,Complex.neg_im,
    mem_ofPred_eq,axis_im,← turn_bar he hz]
  simp only [down,mem_inter_iff,mem_ofPred_eq]
  grind

theorem reading_eq (ht : TranslationInvariant S) (he : F.e ≤ 4*F.R) :
    F.flatReading S = 2 * one S (6*F.R/5) (4*F.R) F.R F.e := by
  have hh : F.flatBand = down F ∪ up F := by
    refine Subset.antisymm ?_ (union_subset inter_subset_left inter_subset_left)
    intro z hz
    exact (lt_or_ge (F.y z) 0).imp (fun h => ⟨hz,h⟩) (fun h => ⟨hz,h⟩)
  rw [Frame.flatReading,hh,append,down_price ht he,up_price ht he,two_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat
end
