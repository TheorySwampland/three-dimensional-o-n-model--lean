module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Pane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Root
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! In the cap terms, pay for the template once. Replacing its selected tip by the point in the contact weight is free. -/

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

variable {side : Bool} {a₀ : Fin w.1}
open Motor (word capped hull opposite)

theorem Cluster.hull {v : Family} (h : Cluster F.ratio.val k 4 F.ends.unit.val q v)
    (hf : Fit F) (N : Tuning κ) :
    Cluster F.ratio.val (k+1) (4*F.period^N.margin) F.ends.unit.val q
      (pad v (Motor.hull F N q)) := by
  have hm := one_le_pow₀ (n := N.margin) F.period_gt.le
  have hu := le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 4) hm
  have hr := q.2.property
  have hl := mul_le_mul_of_nonneg_right hu hr.le
  refine ⟨h.high.trans hu,h.low,h.ratio.trans hu,?_,?_,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · rw [count_pad,h.count]
  · rw [pad_size]; exact Nat.succ_le_succ h.size
  · cases i using Fin.addCases with
    | left i =>
      simp only [pad,join,Fin.append_left]
      exact (h.center i).trans hl
    | right i =>
      simp only [pad,join,Fin.append_right]
      exact (radial_zero q.1).le.trans (mul_nonneg (zero_le_one.trans (h.high.trans hu)) hr.le)
  · cases i using Fin.addCases with
    | left i =>
      simp only [pad,join,Fin.append_left]
      exact h.first i
    | right i =>
      simp only [pad,join,Fin.append_right]
      exact (mul_le_mul_of_nonneg_right (hf.unit_le.trans hm) hr.le).trans_eq
        (hull_size F N q).symm
  cases i using Fin.addCases with
  | left i =>
    simp only [pad,join,Fin.append_left]
    exact (h.last i).trans hl
  | right i =>
    simp only [pad,join,Fin.append_right]
    exact (hull_size F N q).trans_le (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (zero_le_one.trans hm) (by norm_num)) hr.le)

theorem tip_index (F : Frame κ) (side : Bool) (b : Fin F.ends.count)
    (i : Fin (word F side b).size) (w : Family) (q : Sphere) :
    ∃ a : Fin (capped F side b (w,q)).1,
      (capped F side b (w,q)).2 a = Motor.tip F side b i (w,q) := by
  let j : Fin ((word F side b).at F.ends.unit q).1 := i
  refine ⟨Fin.natAdd w.1 j,?_⟩
  simp only [capped,join,Fin.append_right]
  rfl

namespace Ample

variable (h : Ample F N K)
include h

theorem word_price (side : Bool) (b : Fin F.ends.count) :
    |(-((word F side b).size : ℝ))| ≤ K := by
  rw [abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
  exact (Nat.cast_le.mpr (word_size F side b)).trans h.bounds.size

theorem cap_price (hf : Fit F) (side : Bool) (b : Fin F.ends.count) (w : Family) (q : Sphere) :
    Charge F K 1 (capped F side b (w,q)) (pad w q) :=
  charge ((((word_cluster hf side b q).replace F.ratio_ge w).fixed F.ratio_ge F.cost_pos
    (show |(1:ℝ)| ≤ 1 by norm_num)).mono F.ratio.property F.cost_pos h.bounds.cap)

theorem hull_price (hf : Fit F) (side : Bool) (b : Fin F.ends.count) (w : Family) (q : Sphere) :
    Charge F K 1 (pad (capped F side b (w,q)) (Motor.hull F N q)) (pad w q) := by
  have hc := ((word_cluster hf side b q).hull hf N).replace F.ratio_ge w
  unfold pad at hc
  rw [reassociate] at hc
  exact charge ((hc.fixed F.ratio_ge F.cost_pos (show |(1:ℝ)| ≤ 1 by norm_num)).mono
    F.ratio.property F.cost_pos h.bounds.hull)

theorem tip_price (hf : Fit F) (hp : Slot.Placement F (1/3))
    (hw : Pane F side w q) (b : Fin F.ends.count) (i : Fin (word F side b).size) :
    Charge F K 1 (Frame.rooted (root (capped F side b (w,q)) (Motor.tip F side b i (w,q))))
      (pad w q) := by
  obtain ⟨j,hj⟩ := tip_index F side b i w q
  have ht : ((capped F side b (w,q)).2 j).marks = 0 := by rw [hj]; rfl
  have hl := (root_loss hf (hw.close hf hp b).legal ht).trans
    ((word_cluster hf side b q).replace F.ratio_ge w)
  simp only [zero_add,hj] at hl
  exact charge ((hl.fixed F.ratio_ge F.cost_pos (show |(1:ℝ)| ≤ 1 by norm_num)).mono
    F.ratio.property F.cost_pos h.bounds.cap)

end Ample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
