module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Domination
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Count
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The expense after dropping a mark is bounded by the expense before the deletion, up to one item. The argument also works with a retained auxiliary point. -/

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

def seed (q : Sphere) : Family := ⟨1,fun _ => .inl (q.1,q.2,0)⟩

theorem count_seed (q : Sphere) : count (seed q).2 = 0 :=
  Finset.sum_eq_zero fun _ _ => rfl

theorem count_pad (w : Family) (q : Sphere) : count (pad w q).2 = count w.2 := by
  change count (join w (seed q)).2 = _
  rw [count_join,count_seed,add_zero]

def tip (w : Family) : Fin (w.1+1) := Fin.natAdd w.1 (0 : Fin 1)

theorem tip_eq (w : Family) (q : Sphere) :
    (pad w q).2 (tip w) = .inl (q.1,q.2,0) := by
  simp only [pad,join,tip,Fin.append_right]

theorem tip_size (w : Family) (q : Sphere) (B : ℝ) : q.2.val ≤ breadth B (pad w q).2 := by
  have h := last_le_breadth B (pad w q).2 (tip w)
  rw [tip_eq] at h
  exact h

theorem old_pad (w : Family) (q : Sphere) (B : ℝ) : Below B w (pad w q) :=
  Below.left B w (seed q)

theorem pad_loss (w : Family) (q : Sphere) (B : ℝ) :
    Bill.Loss 1 0 1 (bill B w) (bill B (pad w q)) := by
  simpa only [Nat.cast_one] using (old_pad w q B).loss
    (by rw [pad_size]; omega : w.1 ≤ (pad w q).1 + 1) le_rfl
    (count_pad w q).ge ((count_pad w q).le.trans (Nat.le_succ _))

theorem Cut.before {a : Fin w.1} (h : Cut A B w s k a) :
    Below B (unmark B h.ratio.base s w) w := by
  apply Below.join
  · intro i
    obtain ⟨b,_,_,hf,_⟩ := h.left i
    exact ⟨b,hf.before⟩
  intro i
  obtain ⟨b,_,_,hf,_⟩ := h.right i
  exact ⟨b,hf.before⟩

theorem Cut.center {a : Fin w.1} (h : Cut A B w s k a) :
    Below B (seed s) w := by
  obtain ⟨hc,hf,hl,_⟩ := h.mark.bounds h.ratio
  exact fun _ => ⟨a,hc.symm,hf,hl⟩

theorem Cut.drop_loss {a : Fin w.1} (h : Cut A B w s k a) (q : Sphere) :
    Bill.Loss 1 0 1 (bill B (pad (unmark B h.ratio.base s w) q)) (bill B (pad w q)) := by
  have hh := h.sizes
  apply Bill.Loss.mono (k := 1) (n := 0) (D := ((1:ℕ):ℝ)) _ le_rfl le_rfl (by norm_num)
  apply (h.before.pad q).loss
  · simp only [pad_size,unmark,join]
    omega
  · simp only [pad_size,unmark,join]
    omega
  · rw [count_pad,count_pad,unmark,count_join]
    exact Nat.le_of_succ_le h.count.le
  rw [count_pad,count_pad,unmark,count_join]
  exact h.count.ge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
