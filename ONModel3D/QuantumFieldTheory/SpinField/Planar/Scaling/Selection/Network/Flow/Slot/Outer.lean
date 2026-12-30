module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pairing a fixed external graph with a variable local family has bounded cost. The bound is independent of the internal family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Volume
open QFTInfra.Foundation (Point radius)
open Current.Multiple (radius_nonneg radius_triangle)

variable {κ : Type} {F : Frame κ} {u : ℝ} {w : Family}

/-- One upper diameter for the chosen external family and all local terms. -/
def extent (F : Frame κ) (v : Family) : ℝ :=
  2 + breadth F.ratio.val v.2 + ∑ i, radius (v.2 i).center

theorem extent_ge (F : Frame κ) (v : Family) :
    2 ≤ extent F v ∧ breadth F.ratio.val v.2 ≤ extent F v := by
  have h₁ := breadth_nonneg F.ratio.val v.2
  have h₂ := Finset.sum_nonneg (s := Finset.univ) fun i _ => radius_nonneg (v.2 i).center
  unfold extent
  constructor <;> linarith only [h₁,h₂]

variable (hA : 1 ≤ F.protect) (hu : u < 1/2) (hw : ValidLocal F u w)
include hA hu hw

theorem joined_breadth (v : Family) :
    breadth F.ratio.val (join v w).2 ≤ extent F v := by
  have h₁ := extent_ge F v
  have h₂ := hw.diameter hA hu
  have hd (i : Fin v.1) (j : Fin w.1) :
      radius ((v.2 i).center - (w.2 j).center) ≤ extent F v := by
    have hi := Finset.single_le_sum (f := fun i => radius (v.2 i).center)
      (fun i _ => radius_nonneg _) (Finset.mem_univ i)
    have hj : radius ((w.2 j).center - 0) ≤ 1 := by
      rw [sub_zero]
      exact (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hA)
        ((w.2 j).last_pos F.ratio_ge).le)).trans (hw.unit hA hu j).le
    have h := dist_triangle (center (v.2 i).center) (center (0:Point 2)) (center (w.2 j).center)
    rw [dist_comm (center (0:Point 2)) (center (w.2 j).center),dist_center,dist_center,
      dist_center,sub_zero] at h
    unfold extent
    linarith only [h,hi,hj,breadth_nonneg F.ratio.val v.2]
  refine breadth_le (zero_le_two.trans h₁.1) (fun i => ?_) fun i j => ?_
  · cases i using Fin.addCases with
    | left i => simpa only [join,Fin.append_left] using (last_le_breadth F.ratio.val v.2 i).trans h₁.2
    | right i =>
      simpa only [join,Fin.append_right] using
        (last_le_breadth F.ratio.val w.2 i).trans (h₂.trans h₁.1)
  cases i using Fin.addCases <;> cases j using Fin.addCases
  · simp only [join,Fin.append_left]
    exact (distance_le_breadth F.ratio.val v.2 _ _).trans h₁.2
  · simp only [join,Fin.append_left,Fin.append_right]
    exact hd _ _
  · simp only [join,Fin.append_left,Fin.append_right]
    rw [radius_flip]
    exact hd _ _
  simp only [join,Fin.append_right]
  exact (distance_le_breadth F.ratio.val w.2 _ _).trans (h₂.trans h₁.1)

theorem joined_gaps (v : Family) :
    gaps (join v w).2 (breadth F.ratio.val (join v w).2) ≤
      gaps v.2 (extent F v) + (gaps w.2 2 + 8*unitVolume*Real.log (extent F v / 2)) := by
  have hd (i j) : radius ((w.2 i).center - (w.2 j).center) ≤ 2 :=
    (distance_le_breadth F.ratio.val w.2 i j).trans (hw.diameter hA hu)
  refine (omega_mono (fun i => Item.first_pos _) (joined_breadth hA hu hw v)).trans
    ((gaps_join v w _).trans (add_le_add le_rfl ?_))
  exact omega_beyond (fun i => (w.2 i).first_pos) hd two_pos (extent_ge F v).1

def extra (F : Frame κ) (v : Family) : ℝ :=
  v.1 + (count v.2:ℝ) + gapRate F.ratio.val *
    (gaps v.2 (extent F v) + 8*unitVolume*Real.log (extent F v / 2))

theorem joined_size (v : Family) :
    expense F.ratio.val (join v w).2 ≤ extra F v + size F w := by
  have h := mul_le_mul_of_nonneg_left (joined_gaps hA hu hw v) (gapRate_pos F.ratio.val).le
  rw [expense,extra,size,Fintype.card_fin,count_join,
    show ((join v w).1:ℝ) = (v.1:ℝ) + w.1 from Nat.cast_add _ _]
  push_cast
  linarith only [h]

def allowance (F : Frame κ) (η : Wide) (v : Family) : ℝ :=
  F.diagram.amp v * Real.exp (η.val * extra F v)

omit hA hu hw in
theorem allowance_pos (F : Frame κ) (η : Wide) (v : Family) : 0 < allowance F η v :=
  mul_pos (F.diagram.pos _) (Real.exp_pos _)

theorem joined_load (η : Wide) (v : Family) :
    load F.ratio.val F.cost η.val (join v w) ≤ allowance F η v * price F η.val w := by
  have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (joined_size hA hu hw v) η.nonneg)
  rw [mul_add,Real.exp_add] at h
  refine (mul_le_mul_of_nonneg_left h (F.diagram.pos (join v w)).le).trans_eq ?_
  change F.cost^(v.1 + w.1) * markPrice F.ratio.val^count (join v w).2 * _ =
    (F.cost^v.1 * markPrice F.ratio.val^count v.2 * Real.exp (η.val * extra F v)) *
    (F.cost^w.1 * markPrice F.ratio.val^count w.2 * Real.exp (η.val * size F w))
  rw [count_join,pow_add,pow_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
