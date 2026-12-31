module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Grow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Pad
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Attach a finite template to an anchored diagram at a bounded ratio, and move the auxiliary sphere through the attachment. -/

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

def fee (B : ℝ) (k : ℕ) (L a : ℝ) : ℝ :=
  k + gapRate B * ((k:ℝ)*(unitVolume*(log a+3)) + 8*unitVolume*log (1+2*L))

theorem grow_local (hB : 1 ≤ B) (i : Fin w.1)
    (hi : ∀ j, radius ((v.2 j).center - (w.2 i).center) ≤ d)
    (hs : (w.2 i).first ≤ d) (hr : 0 < r) (hv : ∀ j, r ≤ (v.2 j).first)
    (hl : ∀ j, (v.2 j).last B ≤ d) (hrd : r ≤ d) (hd : d ≤ L * breadth B w.2)
    (hk : v.1 ≤ k) (hE : d/r ≤ a) (hm : count v.2 = 0) :
    Bill.Loss k 0 (fee B k L a) (bill B (join w v)) (bill B w) := by
  have hh := grow hB i hi hs hr hv hl hrd hd hk
    (Real.log_le_log (div_pos (hr.trans_le hrd) hr) hE) le_rfl
  rwa [hm,Nat.cast_zero,add_zero] at hh

structure Cluster (B : ℝ) (k : ℕ) (L ε : ℝ) (q : Sphere) (v : Family) : Prop where
  high : 1 ≤ L
  low : 0 < ε
  ratio : ε ≤ L
  count : Flow.count v.2 = 0
  size : v.1 ≤ k
  center : ∀ j, radius ((v.2 j).center - q.1) ≤ L*q.2.val
  first : ∀ j, ε*q.2.val ≤ (v.2 j).first
  last : ∀ j, (v.2 j).last B ≤ L*q.2.val

theorem Cluster.loss (h : Cluster B k L ε q v) (hB : 1 ≤ B) (w : Family) :
    Bill.Loss k 0 (fee B k L (L/ε)) (bill B (join (pad w q) v)) (bill B (pad w q)) := by
  have ht := tip_size w q B
  have he := h.low
  have hp := zero_lt_one.trans_le h.high
  have hq : 0 < q.2.val := q.2.property
  refine grow_local (d := L*q.2.val) (r := ε*q.2.val) hB (tip w) ?_ ?_ (by positivity) h.first
    h.last (mul_le_mul_of_nonneg_right h.ratio hq.le)
    (mul_le_mul_of_nonneg_left ht hp.le) h.size ?_ h.count
  · rw [tip_eq]; exact h.center
  · rw [tip_eq]; exact le_mul_of_one_le_left hq.le h.high
  exact le_of_eq (by field_simp)

theorem Cluster.replace (h : Cluster B k L ε q v) (hB : 1 ≤ B) (w : Family) :
    Bill.Loss (1+k) 0 (1 + fee B k L (L/ε)) (bill B (join w v)) (bill B (pad w q)) := by
  have hb : Below B (join w v) (join (pad w q) v) :=
    ((old_pad w q B).trans (Below.left _ _ _)).join (Below.right _ _ _)
  have hc : Flow.count (join w v).2 = Flow.count (join (pad w q) v).2 := by
    rw [count_join,count_join,count_pad]
  have hu := hb.loss (k := 1) (by simp only [join,pad_size]; omega)
    (by simp only [join,pad_size]; omega) hc.le (hc.ge.trans (Nat.le_succ _))
  rw [Nat.cast_one] at hu
  exact hu.trans (h.loss hB w)

theorem move_pad (B : ℝ) (w v : Family) (q : Sphere) :
    bill B (pad (join w v) q) = bill B (join (pad w q) v) := by
  have h₁ : Below B (pad (join w v) q) (join (pad w q) v) :=
    (((old_pad w q B).trans (Below.left _ _ _)).join (Below.right _ _ _)).join
      ((Below.right B w (seed q)).trans (Below.left _ _ _))
  have h₂ : Below B (join (pad w q) v) (pad (join w v) q) :=
    (((Below.left B w v).trans (old_pad _ q B)).join (Below.right _ _ _)).join
      ((Below.right B w v).trans (old_pad _ q B))
  have hd := h₁.diameter.antisymm h₂.diameter
  have hg (D : ℝ) := (h₁.gap D).antisymm (h₂.gap D)
  have hc : (pad (join w v) q).1 = (join (pad w q) v).1 := by
    simp only [pad_size,join]; omega
  simp only [bill,expense,Fintype.card_fin,hd,hg,hc,count_pad,count_join]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
