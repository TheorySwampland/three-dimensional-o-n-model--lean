module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Local
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An extra end mark covers every auxiliary point on a concentric chain. Its two endpoint radii determine the entire size change. -/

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

structure Line (B : ℝ) (n : ℕ) (q s : Sphere) : Prop where
  large : 1 ≤ B
  center : q.1 = s.1
  radius : s.2.val = q.2.val*B^n

theorem log_budget (hB : 1 ≤ B) :
    gapRate B * (unitVolume * log B) ≤ 1 := by
  have hu : unitVolume ≤ 5 := by rw [Volume.unitVolume_eq]; linarith only [Real.pi_lt_d2]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (Real.log_nonneg hB))
    (gapRate_pos _).le).trans (gapRate_pay _)

namespace Line

variable (h : Line B n q s)

include h

theorem le : q.2.val ≤ s.2.val := by
  rw [h.radius]
  exact le_mul_of_one_le_right q.2.property.le (one_le_pow₀ h.large)

theorem covers (e : Sphere) (hc : e.1 = q.1)
    (hf : q.2.val ≤ e.2.val) (hl : e.2.val ≤ s.2.val) :
    Below B (seed e) (ring q (n+1)) :=
  fun _ => ⟨⟨0,Nat.one_pos⟩,hc,hf,hl.trans_eq h.radius⟩

theorem covers_ring :
    Below B (ring q n) (ring q (n+1)) := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    intro i
    exact ⟨⟨0,Nat.one_pos⟩,rfl,le_rfl,mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h.large (Nat.le_succ n)) q.2.property.le⟩

theorem trim (e : Sphere) (hc : e.1 = q.1) (hf : q.2.val ≤ e.2.val)
    (hl : e.2.val ≤ s.2.val) (w : Family) :
    Bill.Loss 1 0 1 (bill B (pad (join w (ring q n)) e)) (bill B (join w (ring q (n+1)))) := by
  have hb := ((Below.left B w (ring q (n+1))).join
    (h.covers_ring.trans (Below.right B w _))).join
      ((h.covers e hc hf hl).trans (Below.right B w _))
  change Below B (pad (join w (ring q n)) e) _ at hb
  have ht := card_ring q n
  have hc₀ : count (pad (join w (ring q n)) e).2 + 1 = count (join w (ring q (n+1))).2 := by
    rw [count_pad,count_join,count_join,count_ring,count_ring,Nat.add_assoc]
  have h₁ : (pad (join w (ring q n)) e).1 ≤ (join w (ring q (n+1))).1 + 1 := by
    change w.1+(ring q n).1+1 ≤ w.1+1+1
    omega
  have h₂ : (join w (ring q (n+1))).1 ≤ (pad (join w (ring q n)) e).1 + 1 := by
    change w.1+1 ≤ w.1+(ring q n).1+1+1
    omega
  simpa only [Nat.cast_one] using hb.loss h₁ h₂ (Nat.le_of_succ_le hc₀.le) hc₀.ge

theorem pad_bound (w : Family) :
    breadth B (join w (ring q (n+1))).2 ≤ B^n * breadth B (pad w q).2 := by
  have hv : 1 ≤ B^n := one_le_pow₀ h.large
  have hh := le_mul_of_one_le_left (breadth_nonneg B (pad w q).2) hv
  have hz (i : Fin (join w (ring q (n+1))).1) :
      ∃ j, ((join w (ring q (n+1))).2 i).center = ((pad w q).2 j).center ∧
        ((pad w q).2 j).first = ((join w (ring q (n+1))).2 i).first ∧
        ((join w (ring q (n+1))).2 i).last B ≤ B^n * ((pad w q).2 j).last B := by
    refine ⟨i,?_⟩
    cases i using Fin.addCases with
    | left i =>
      simp only [join,pad,Flow.ring,Fin.append_left]
      exact ⟨trivial,trivial,le_mul_of_one_le_left ((w.2 i).last_pos h.large).le hv⟩
    | right i =>
      change Fin 1 at i
      simp only [join,pad,Flow.ring,Fin.append_right]
      exact ⟨rfl,rfl,(mul_comm q.2.val (B^n)).le⟩
  refine breadth_le ((breadth_nonneg _ _).trans hh) (fun i => ?_) (fun i j => ?_)
  · obtain ⟨k,_,_,hk⟩ := hz i
    exact hk.trans (mul_le_mul_of_nonneg_left (last_le_breadth _ _ _) (zero_le_one.trans hv))
  obtain ⟨k,hk,_,_⟩ := hz i
  obtain ⟨l,hl,_,_⟩ := hz j
  rw [hk,hl]
  exact (distance_le_breadth _ _ _ _).trans hh

end Line

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
