module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Base.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Base.Flip
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Slot (charge)

variable {S : Finset Sweep.Site → ℝ} {R W M H e : ℝ}

def west (W M e : ℝ) := top M e ∩ {z : ℂ | z.re ≤ -W}

def east (W M e : ℝ) := top M e ∩ {z : ℂ | W ≤ z.re}

theorem window_west (W M e : ℝ) : Sweep.Window (west W M e) :=
  ⟨(window_top M e).measurable.inter (measurableSet_le Complex.measurable_re measurable_const),
    (window_top M e).bounded.subset inter_subset_left⟩

theorem window_east (W M e : ℝ) : Sweep.Window (east W M e) :=
  ⟨(window_top M e).measurable.inter (measurableSet_le measurable_const Complex.measurable_re),
    (window_top M e).bounded.subset inter_subset_left⟩

theorem left_lower (hw : 0 < W) (hm : W < M) (H : ℝ) :
    bottom W H ∪ left W M H = lower M W H := by
  ext z
  simp only [left,lower,bottom,room,mem_union,mem_inter_iff,mem_ofPred_eq,abs_lt]
  grind

theorem right_lower (hw : 0 < W) (hm : W < M) (H : ℝ) :
    bottom W H ∪ right W M H = lower W M H := by
  ext z
  simp only [right,lower,bottom,room,mem_union,mem_inter_iff,mem_ofPred_eq,abs_lt]
  grind

theorem displaced (ht : TranslationInvariant S) (hw : R < W)
    (hm : W < M) (he : 0 < e) (hh : 0 < H) :
    charge S (left W M H ∪ west W M e) (bottom W H ∪ bar R e ∪ west R W e ∪ east R W e)
      (right W M H ∪ east W M e) =
    charge S (left W M (H+e)) (bottom W (H+e)) (right W M (H+e)) := by
  let q (z : ℂ) := z + Complex.mk 0 (-e)
  have hq : Front.Rigid q := ⟨Complex.mk 0 (-e),1,fun z => by simp [q,add_comm]⟩
  refine Force.rigid_charge ht hq ((window_left ..).union (window_west ..))
    ((((window_bottom ..).union (window_bar ..)).union (window_west ..)).union (window_east ..))
    ((window_right ..).union (window_east ..)) (window_left ..) (window_bottom ..) (window_right ..)
    ?_ ?_ ?_
  all_goals
    filter_upwards with z
    simp only [left,right,west,east,top,bottom,room,bar,q,mem_union,mem_inter_iff,mem_ofPred_eq,
      abs_lt,Complex.add_re,Complex.add_im,add_zero]
    grind

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing
end
