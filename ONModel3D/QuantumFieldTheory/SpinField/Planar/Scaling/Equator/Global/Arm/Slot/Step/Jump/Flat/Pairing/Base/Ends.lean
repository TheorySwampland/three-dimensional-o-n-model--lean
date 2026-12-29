module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Base.Collar
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Slot (charge)

open scoped ComplexConjugate

variable {S : Finset Sweep.Site → ℝ} {R W M H e : ℝ}

theorem erase_left (ht : TranslationInvariant S) (hr : 0 < R) (hw : R < W)
    (hm : W < M) (he : 0 < e) (hh : 0 < H) :
    charge S (west W M e ∪ west R W e)
      (left W M H ∪ (bottom W H \ right R W H) ∪ bar R e)
      (right W M H ∪ east W M e ∪ east R W e ∪ right R W H) =
    charge S (Erase.Y M R e) (Erase.D_H M R R 0 e H) (Erase.U R M e H) := by
  have hq : Front.Rigid (fun z => z) := ⟨0,1,fun z => by simp⟩
  refine Force.rigid_charge ht hq ((window_west ..).union (window_west ..))
    (((window_left ..).union ((window_bottom ..).sdiff (window_right ..))).union (window_bar ..))
    ((((window_right ..).union (window_east ..)).union (window_east ..)).union (window_right ..))
    (Erase.window_Y ..) (Erase.window_D_H ..) (Erase.window_U ..) ?_ ?_ ?_
  · filter_upwards [Force.avoid_re (-R)] with z hz
    simp only [west,top,room,Erase.Y,mem_inter_iff,mem_union,mem_ofPred_eq,mem_Ioo,mem_Ico,abs_lt]
    grind
  · filter_upwards [Force.avoid_re (-R)] with z hz
    simp only [left,right,bottom,room,bar,Erase.D_H,Erase.D,Erase.height,mem_inter_iff,mem_union,
      Set.mem_sdiff,mem_ofPred_eq,abs_lt]
    split <;> grind
  filter_upwards with z
  simp only [right,east,bottom,top,room,Erase.U,mem_inter_iff,mem_union,mem_ofPred_eq,mem_Ioo,
    mem_Ico,abs_lt]
  grind

theorem erase_right (hφ : Inner.FlipInvariant S) (ht : TranslationInvariant S) (hr : 0 < R)
    (hw : R < W) (hm : W < M) (he : 0 < e) (hh : 0 < H) :
    charge S (east W M e ∪ east R W e)
      (right W M H ∪ (bottom W H \ left R W H) ∪ bar R e)
      (left W M H ∪ west W M e ∪ west R W e ∪ left R W H) =
    charge S (Erase.Y M R e) (Erase.D_H M R R 0 e H) (Erase.U R M e H) := by
  refine Eq.trans ?_ (erase_left ht hr hw hm he hh)
  refine flip_charge hφ ht ((window_east ..).union (window_east ..))
    (((window_right ..).union ((window_bottom ..).sdiff (window_left ..))).union (window_bar ..))
    ((((window_left ..).union (window_west ..)).union (window_west ..)).union (window_left ..))
    ((window_west ..).union (window_west ..))
    (((window_left ..).union ((window_bottom ..).sdiff (window_right ..))).union (window_bar ..))
    ((((window_right ..).union (window_east ..)).union (window_east ..)).union (window_right ..))
    ?_ ?_ ?_
  all_goals
    filter_upwards with z
    simp [left,right,west,east,bottom,top,room,bar,le_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing
end
