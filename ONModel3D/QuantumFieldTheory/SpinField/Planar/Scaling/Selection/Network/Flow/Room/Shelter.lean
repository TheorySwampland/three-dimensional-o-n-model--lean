module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Housing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The lattice hull used for the full response is large enough to start the exterior chain and small enough to be charged to the original diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology
variable {x y : Point 2}

open Motor (shelter)

theorem shelter_center {w : Family} (hw : w.1 ≠ 0) (F : Frame κ) (N : Tuning κ) :
    (shelter F N w).1 = (w.2 ⟨0,Nat.pos_of_ne_zero hw⟩).center := by
  have he := slot_eq w ⟨0,Nat.pos_of_ne_zero hw⟩ 0
  exact congrArg Item.center he

theorem shelter_size (F : Frame κ) (N : Tuning κ) (w : Family) :
    (shelter F N w).2.val = F.period^N.margin * F.period^F.octave (breadth F.ratio.val w.2) := by
  change F.period^(F.octave (breadth F.ratio.val w.2)+(N.margin:ℤ)) = _
  rw [zpow_add₀ F.period_pos.ne',zpow_natCast,mul_comm]

theorem shelter_hi (F : Frame κ) (N : Tuning κ) (hw : w.1 ≠ 0) :
    (shelter F N w).2.val ≤ F.period^N.margin * breadth F.ratio.val w.2 := by
  have : Nonempty (Fin w.1) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hw)
  rw [shelter_size]
  exact mul_le_mul_of_nonneg_left (octave_bounds F (breadth_pos F.ratio_ge _)).1
    (pow_pos F.period_pos _).le

theorem Margins.shelter_lo (h : Margins F N) (hf : Fit F) (hw : w.1 ≠ 0) :
    64 * F.protect^2 * breadth F.ratio.val w.2 < (shelter F N w).2.val := by
  have : Nonempty (Fin w.1) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hw)
  have ha := (of_fit hf).pos
  have hd := (octave_bounds F (breadth_pos F.ratio_ge w.2)).2
  have ht := mul_lt_mul_of_pos_left hd (show 0 < 64*F.protect^2 by positivity)
  rw [shelter_size]
  refine ht.trans_le ?_
  rw [mul_comm _ F.period,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.margin (zpow_pos F.period_pos _).le

theorem Margins.shelter (h : Margins F N) (hf : Fit F) (hp : Proper F w) :
    Housed F N w (Motor.shelter F N w) := by
  refine ⟨hp,⟨F.octave (breadth F.ratio.val w.2)+(N.margin:ℤ),rfl⟩,fun i => ?_,fun hw =>
    (mul_le_of_le_one_right (Motor.shelter F N w).2.property.le hf.unit_le).trans
      (shelter_hi F N hw)⟩
  have hw := Nat.ne_of_gt (Fin.pos i)
  let j : Fin w.1 := ⟨0,Nat.pos_of_ne_zero hw⟩
  have ha := (of_fit hf).pos
  rw [Inside,shelter_center hw,lt_div_iff₀ ha]
  have h₁ := mul_le_mul_of_nonneg_right
    (add_le_add (distance_le_breadth F.ratio.val w.2 i j)
      (mul_le_mul_of_nonneg_left (last_le_breadth F.ratio.val w.2 i) ha.le)) ha.le
  have hd := breadth_nonneg F.ratio.val w.2
  refine h₁.trans_lt (lt_of_le_of_lt ?_ (h.shelter_lo hf hw))
  linarith only [mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hd hf.one) ha.le,
    mul_nonneg (sq_nonneg F.protect) hd]

theorem Ample.shelter (h : Ample F N K) (hf : Fit F) (hw : w.1 ≠ 0) :
    Charge F K 1 (pad w (Motor.shelter F N w)) w := by
  let q := Motor.shelter F N w
  let i : Fin w.1 := ⟨0,Nat.pos_of_ne_zero hw⟩
  have hb := breadth_nonneg F.ratio.val w.2
  have hd : breadth F.ratio.val w.2 ≤ q.2.val :=
    (le_mul_of_one_le_left hb (by nlinarith only [hf.one] : 1 ≤ 64 * F.protect^2)).trans
      (h.margins.shelter_lo hf hw).le
  have hh (j : Fin (seed q).1) : radius (((seed q).2 j).center - (w.2 i).center) ≤ q.2.val := by
    change radius ((Motor.shelter F N w).1-(w.2 i).center) ≤ q.2.val
    rw [shelter_center hw,radial_zero]
    exact q.2.property.le
  have hl := grow_local (k := 1) F.ratio_ge i hh
    (((w.2 i).first_le F.ratio_ge).trans ((last_le_breadth _ _ _).trans hd)) q.2.property
    (fun _ => le_rfl) (fun _ => le_rfl) le_rfl (shelter_hi F N hw)
    le_rfl (div_self q.2.property.ne').le (count_seed _)
  exact charge ((hl.fixed F.ratio_ge F.cost_pos (show |(1:ℝ)| ≤ 1 by norm_num)).mono
    F.ratio.property F.cost_pos h.bounds.shelter)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
