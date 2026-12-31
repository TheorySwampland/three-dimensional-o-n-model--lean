module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Stack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Packing.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Assign a period-lattice aperture to each magnetic point.
The fixed fraction is chosen before the arity or configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial

open MeasureTheory Finset Network Network.Flow
open Network.Flow.Slot (Local ValidLocal)
open Critical (Spacing)
open Packing (Points distance)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u q : ℝ} {k : ℕ}

structure Layout (F : Frame κ) (u q : ℝ) where
  protect : 1 ≤ F.protect
  small : u < 1/2
  inner : 0 < q
  fraction : ℝ
  pos : 0 < fraction
  apart : F.protect * fraction ≤ 1/4
  room : q + F.protect * fraction < u

theorem layout (hp : 1 ≤ F.protect) (hu : u < 1/2) (hq : 0 < q) (hr : q < u) :
    Nonempty (Layout F u q) := by
  have ha := zero_lt_one.trans_le hp
  let c := min (1/4) ((u-q)/2)
  have hc : 0 < c := lt_min (by norm_num) (half_pos (sub_pos.mpr hr))
  refine ⟨⟨hp,hu,hq,c/F.protect,div_pos hc ha,?_,?_⟩⟩
  · rw [mul_div_cancel₀ _ ha.ne']
    exact min_le_left _ _
  rw [mul_div_cancel₀ _ ha.ne']
  linarith only [hr,show c ≤ (u-q)/2 from min_le_right ..]

def Good (q : ℝ) (x : Points k) := ∀ i, ‖x i‖ ≤ q ∧ 0 < distance x i

theorem good (x : Points k) (hi : Function.Injective x) (hq : ∀ i, ‖x i‖ ≤ q) :
    Good q x := by
  intro i
  refine ⟨hq i,(Packing.lt_nearest _ _ _).mpr ⟨one_pos,?_⟩⟩
  exact fun j hj => dist_pos.mpr (hi.ne (mem_erase.mp hj).1.symm)

theorem measurable_good (q : ℝ) (k : ℕ) : MeasurableSet {x : Points k | Good q x} := by
  unfold Good
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_le (measurable_pi_apply i).norm measurable_const).inter
      (measurableSet_lt measurable_const (Packing.measurable_distance i))

namespace Layout

variable (g : Layout F u q) {x : Points k}

def unitAt (x : Points k) (i : Fin k) : Spacing :=
  F.tone (F.octave (g.fraction * distance x i))

theorem measurable_unitAt (i : Fin k) : Measurable (fun x : Points k => g.unitAt x i) :=
  (show Measurable F.tone from measurable_from_top).comp
    (F.measurable_octave.comp ((Packing.measurable_distance i).const_mul _))

theorem bounds (hx : Good q x) (i : Fin k) :
    g.fraction / F.period * distance x i ≤ (g.unitAt x i).val ∧
      (g.unitAt x i).val ≤ g.fraction * distance x i := by
  let t := g.fraction * distance x i
  have ht : 0 < t := mul_pos g.pos (hx i).2
  change _ ≤ F.period^⌊Real.logb F.period t⌋ ∧ F.period^⌊Real.logb F.period t⌋ ≤ t
  rw [← Real.rpow_intCast]
  refine ⟨?_,(Real.le_logb_iff_rpow_le F.period_gt ht).mp (Int.floor_le _)⟩
  have hu := (Real.logb_lt_iff_lt_rpow F.period_gt ht).mp (Int.lt_floor_add_one _)
  rw [Real.rpow_add F.period_pos,Real.rpow_one] at hu
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ F.period_pos).mpr hu.le

theorem protected_le (hx : Good q x) (i : Fin k) :
    F.protect * (g.unitAt x i).val ≤ distance x i / 4 := by
  have h := mul_le_mul_of_nonneg_left (g.bounds hx i).2 (zero_le_one.trans g.protect)
  rw [← mul_assoc] at h
  linarith only [h,mul_le_mul_of_nonneg_right g.apart (hx i).2.le]

theorem le_fraction (hx : Good q x) (i : Fin k) : (g.unitAt x i).val ≤ g.fraction :=
  (g.bounds hx i).2.trans (mul_le_of_le_one_right g.pos.le (Packing.nearest_le_one _ _ _))

theorem le_one (hx : Good q x) (i : Fin k) : (g.unitAt x i).val ≤ 1 := by
  have h := le_mul_of_one_le_left g.pos.le g.protect
  linarith only [g.le_fraction hx i,h,g.apart]

def family (c : Fin k → Fin 2) (x : Points k) : Family :=
  ⟨k,fun i => .inl (x i,g.unitAt x i,c i)⟩

theorem measurable_family (c : Fin k → Fin 2) : Measurable (g.family c) :=
  (measurable_mk k).comp (measurable_pi_iff.mpr fun i =>
    measurable_inl.comp ((measurable_pi_apply i).prodMk
      ((g.measurable_unitAt i).prodMk measurable_const)))

theorem valid (c : Fin k → Fin 2) (hx : Good q x) : ValidLocal F u (g.family c x) := by
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    left
    change F.protect * (g.unitAt x i).val + F.protect * (g.unitAt x j).val < _
    refine lt_of_lt_of_le ?_ (Current.Multiple.norm_le_radius (x i-x j))
    have hi : distance x i ≤ dist (x i) (x j) :=
      Packing.nearest_le _ _ i (mem_univ j) hij.symm
    have hj : distance x j ≤ dist (x j) (x i) :=
      Packing.nearest_le _ _ j (mem_univ i) hij
    rw [dist_comm] at hj
    rw [← dist_eq_norm]
    linarith only [g.protected_le hx i,g.protected_le hx j,hi,hj,(hx i).2]
  · intro i
    exact Slot.tuned_of_power F (p := F.octave (g.fraction * distance x i)) rfl
  intro i
  exact lt_of_le_of_lt (add_le_add (hx i).1
    (mul_le_mul_of_nonneg_left (g.le_fraction hx i) (zero_le_one.trans g.protect))) g.room

def diagram (c : Fin k → Fin 2) (x : Points k) : Local F u :=
  if h : Good q x then ⟨_,g.valid c h⟩ else ⟨_,Placement.valid_empty F u⟩

theorem diagram_val (c : Fin k → Fin 2) (hx : Good q x) :
    (g.diagram c x).val = g.family c x := by rw [diagram,dite_eq_left hx]

theorem measurable_diagram (c : Fin k → Fin 2) : Measurable (g.diagram c) := by
  suffices hm : Measurable (fun x => (g.diagram c x).val) from hm.subtype_mk
  have he : (fun x => (g.diagram c x).val) =
      fun x => if Good q x then g.family c x else Placement.empty := by
    funext x
    by_cases h : Good q x <;> simp only [diagram,h] <;> simp
  rw [he]
  exact Measurable.ite (measurable_good q k) (g.measurable_family c) measurable_const

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial
end
