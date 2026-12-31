module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Partition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Place a temporary sphere of radius eight times the seam radius on each side. This gives a common price even when either side would otherwise be empty. -/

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

def seamCost (B : ℝ) := splitCost + (3 + fee B 1 8 1)

structure Divide (B : ℝ) (s : Sphere) (r : ℝ) (v u w : Family) : Prop where
  low : s.2.val/4 ≤ r
  high : r ≤ 4*s.2.val
  selected : ∃ i, (w.2 i).center = s.1 ∧ (w.2 i).first ≤ s.2.val ∧ s.2.val ≤ (w.2 i).last B
  inner : ∀ i, radius ((v.2 i).center - s.1) ≤ r/4
  last : ∀ i, (v.2 i).last B ≤ s.2.val
  outer : ∀ i, (u.2 i).first ≤ r → 4*r ≤ radius ((u.2 i).center - s.1)
  small : Below B v w
  large : Below B u w
  more : v.1+u.1 ≤ w.1+1
  less : w.1 ≤ v.1+u.1+1
  marks : count v.2 + count u.2 + 1 = count w.2

namespace Divide

variable (h : Divide B s r v u w)

include h

theorem attach (hB : 1 ≤ B) :
    Bill.Loss 1 0 (fee B 1 8 1) (bill B (pad w (wide s))) (bill B w) := by
  obtain ⟨i,hc,hf,hl⟩ := h.selected
  have hp : 0 < s.2.val := s.2.property
  refine grow_local (v := seed (wide s)) (d := 8*s.2.val) (r := 8*s.2.val) hB i ?_
    (by linarith only [hf,hp]) (by positivity) (fun _ => le_rfl) (fun _ => le_rfl)
    le_rfl (mul_le_mul_of_nonneg_left (hl.trans (last_le_breadth _ _ _)) (by norm_num))
    le_rfl (by rw [div_self (by positivity)]) (count_seed _)
  intro j
  rw [hc]
  exact (radial_zero s.1).le.trans (by positivity)

theorem joint :
    Bill.Loss 3 0 3 (bill B (join (pad v (wide s)) (pad u (wide s))))
      (bill B (pad w (wide s))) := by
  have hb := (h.small.pad (wide s)).join (h.large.pad (wide s))
  have hm := h.marks
  have h₁ := h.more
  have h₂ := h.less
  suffices hh : Bill.Loss 3 0 ((3:ℕ):ℝ) (bill B (join (pad v (wide s)) (pad u (wide s))))
      (bill B (pad w (wide s))) by simpa using hh
  apply hb.loss
  · change (v.1+1)+(u.1+1) ≤ (w.1+1)+3
    omega
  · change w.1+1 ≤ (v.1+1)+(u.1+1)+3
    omega
  · rw [count_join,count_pad,count_pad,count_pad]
    omega
  rw [count_pad,count_join,count_pad,count_pad]
  omega

theorem loss (hB : 1 ≤ B) :
    Bill.Loss 4 0 (seamCost B) (bill B (pad v (wide s)) + bill B (pad u (wide s)))
      (bill B w) := by
  have hp : 0 < s.2.val := s.2.property
  have hr : 0 < r := lt_of_lt_of_le (by positivity) h.low
  have hu : r ≤ 8*s.2.val := by linarith only [h.high,hp]
  have hv := wide_breadth B s (fun i => (h.inner i).trans
    (by linarith only [h.high] : r/4 ≤ s.2.val)) h.last
  have hi (i : Fin (pad v (wide s)).1) :
      radius (((pad v (wide s)).2 i).center - s.1) ≤ r/4 := by
    cases i using Fin.addCases with
    | left i => simpa only [pad,join,Fin.append_left] using h.inner i
    | right i =>
      simp only [pad,join,Fin.append_right]
      exact (radial_zero s.1).le.trans (by positivity)
  have ho (i : Fin (pad u (wide s)).1) :
      ((pad u (wide s)).2 i).first ≤ r →
        4*r ≤ radius (((pad u (wide s)).2 i).center - s.1) := by
    cases i using Fin.addCases with
    | left i => simpa only [pad,join,Fin.append_left] using h.outer i
    | right i =>
      simp only [pad,join,Fin.append_right]
      intro hf
      change 8*s.2.val ≤ r at hf
      linarith only [hf,h.high,hp]
  exact (partition hp hr hu h.low (hu.trans (tip_size v (wide s) B)) hv hi ho).trans
    (h.joint.trans (h.attach hB))

end Divide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
