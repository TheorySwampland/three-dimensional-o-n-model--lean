module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Length
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Replace the end mark by an auxiliary point and then by any controlled template. The estimate keeps every old marked item at full price. -/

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

theorem delete_aux (B : ℝ) (w v : Family) (s : Sphere) :
    Bill.Loss 1 0 1 (bill B (join w v)) (bill B (join (pad w s) v)) := by
  rw [← move_pad]
  exact pad_loss _ _ _

theorem reassociate (B : ℝ) (w v u : Family) :
    bill B (join w (join v u)) = bill B (join (join w v) u) := by
  have hv : Below B (join w (join v u)) (join (join w v) u) :=
    ((Below.left B w v).trans (Below.left _ _ _)).join
      (((Below.right B w v).trans (Below.left _ _ _)).join (Below.right _ _ _))
  have hu : Below B (join (join w v) u) (join w (join v u)) :=
    ((Below.left _ _ _).join ((Below.left B v u).trans (Below.right _ _ _))).join
      ((Below.right B v u).trans (Below.right _ _ _))
  have hd := hv.diameter.antisymm hu.diameter
  have hg (D : ℝ) := (hv.gap D).antisymm (hu.gap D)
  have hc : (join w (join v u)).1 = (join (join w v) u).1 := (Nat.add_assoc _ _ _).symm
  simp only [bill,expense,Fintype.card_fin,hd,hg,hc,count_join,Nat.add_assoc]

namespace Line

variable (h : Line B n q s)

include h

theorem inward_pad (w : Family) :
    Bill.Loss 3 n (2+inwardCost B+n*2)
      (bill B (pad (join w (ring q n)) q)) (bill B (pad w s)) := by
  have h₁ := h.trim q rfl le_rfl h.le w
  have h₂ := delete_aux B w (ring q (n+1)) s
  have h₃ := (h₁.trans h₂).trans (h.inward w)
  rw [Nat.zero_add,← _root_.add_assoc,show (1:ℝ)+1 = 2 by norm_num] at h₃
  exact h₃

theorem outward_pad (w : Family) (e : Sphere) (hc : e.1 = q.1) (hf : q.2.val ≤ e.2.val)
    (hl : e.2.val ≤ s.2.val) :
    Bill.Loss 2 n (2+n*9) (bill B (pad (join w (ring q n)) e)) (bill B (pad w q)) := by
  have he := (h.trim e hc hf hl w).trans (h.outward w)
  rw [Nat.zero_add,← _root_.add_assoc,show (1:ℝ)+1 = 2 by norm_num] at he
  exact he

def innerCost (B : ℝ) (k : ℕ) (L ε : ℝ) := 1+fee B k L (L/ε)+(2+inwardCost B)

def outerCost (B : ℝ) (k : ℕ) (L ε : ℝ) := 1+fee B k L (L/ε)+2

theorem chain_in (hv : Cluster B k L ε q v) (w : Family) :
    Bill.Loss (1+k+3) n (innerCost B k L ε + n*2)
      (bill B (join w (join (ring q n) v))) (bill B (pad w s)) := by
  rw [reassociate]
  have he := (hv.replace h.large (join w (ring q n))).trans (h.inward_pad w)
  rw [Nat.zero_add,← _root_.add_assoc] at he
  exact he

theorem chain_out (hv : Cluster B k L ε s v) (w : Family) :
    Bill.Loss (1+k+2) n (outerCost B k L ε + n*9)
      (bill B (join w (join (ring q n) v))) (bill B (pad w q)) := by
  rw [reassociate]
  have he := (hv.replace h.large (join w (ring q n))).trans
    (h.outward_pad w s h.center.symm h.le le_rfl)
  rw [Nat.zero_add,← _root_.add_assoc] at he
  exact he

end Line

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
