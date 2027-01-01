module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Line
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every added inward or outward mark has a fixed expense allowance, even in the presence of arbitrarily many older items. -/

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

namespace Line

theorem pad_gap (w : Family) (q : Sphere) (n : ℕ) (D : ℝ) :
    gaps (join w (ring q (n+1))).2 D = gaps (pad w q).2 D := by
  have hc : centers (join w (ring q (n+1))) = centers (pad w q) := by
    funext i
    cases i using Fin.addCases with
    | left i => simp only [centers,join,pad,Flow.ring,Fin.append_left]
    | right i => change Fin 1 at i; simp only [centers,join,pad,Flow.ring,Fin.append_right]; rfl
  have hu : units (join w (ring q (n+1))) = units (pad w q) := by
    funext i
    cases i using Fin.addCases with
    | left i => simp only [units,join,pad,Flow.ring,Fin.append_left]
    | right i => change Fin 1 at i; simp only [units,join,pad,Flow.ring,Fin.append_right]; rfl
  exact congrArg₂ (fun z t => Volume.omega z t D) hc hu

variable (h : Line B n q s)
include h

theorem outward (w : Family) :
    Bill.Loss 1 n (1+n*9) (bill B (join w (ring q (n+1)))) (bill B (pad w q)) := by
  let v := join w (ring q (n+1))
  let D := breadth B (pad w q).2
  have hp : 0 < D := q.2.property.trans_le (tip_size w q B)
  have hd : D ≤ B^n * D := le_mul_of_one_le_left hp.le (one_le_pow₀ h.large)
  have h₁ : gaps v.2 (breadth B v.2) ≤ gaps v.2 (B^n*D) :=
    omega_mono (fun _ => Item.first_pos _) (h.pad_bound w)
  unfold v at h₁
  rw [pad_gap w q n (B^n*D)] at h₁
  have h₂ : gaps (pad w q).2 (B^n*D) ≤ gaps (pad w q).2 D +
      8*unitVolume*log (B^n*D/D) :=
    omega_beyond (fun _ => Item.first_pos _) (distance_le_breadth _ _) hp hd
  rw [mul_div_cancel_right₀ _ hp.ne',Real.log_pow] at h₂
  have he := mul_le_mul_of_nonneg_left (h₁.trans h₂) (gapRate_pos B).le
  have h₃ := mul_le_mul_of_nonneg_left (log_budget h.large) (Nat.cast_nonneg (α := ℝ) n)
  refine ⟨Nat.le_succ _,Nat.le_succ _,?_,?_⟩
  · change count (pad w q).2 + n ≤ count (join w (ring q (n+1))).2 + 1
    rw [count_pad,count_join,count_ring]
    omega
  change expense B (join w (ring q (n+1))).2 ≤ expense B (pad w q).2 + _
  rw [expense,expense,count_join,count_ring,count_pad,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  change 1 + (Fintype.card (Fin (w.1+1)):ℝ) + _ + _ ≤
    1 + (Fintype.card (Fin (w.1+1)):ℝ) + _ + _ + _
  unfold D at he
  linarith only [he,h₃]

def inwardCost (B : ℝ) :=
  2 + gapRate B * (unitVolume * 3 + 8*unitVolume*log (1+2*1))

theorem inward (w : Family) :
    Bill.Loss 1 n (inwardCost B + n*2)
      (bill B (join (pad w s) (ring q (n+1)))) (bill B (pad w s)) := by
  have hn : log (s.2.val/q.2.val) ≤ (n:ℝ)*log B := by
    rw [h.radius,mul_comm q.2.val,mul_div_cancel_right₀ _ q.2.property.ne',Real.log_pow]
  have hg := grow (v := ring q (n+1)) (d := s.2.val) (r := q.2.val) (L := 1)
    h.large (tip w) (fun _ => by
      rw [tip_eq]
      change QFTInfra.Foundation.radius (q.1-s.1) ≤ s.2.val
      rw [h.center,radial_zero]
      exact s.2.property.le)
    (by rw [tip_eq]; exact le_rfl) q.2.property (fun _ => le_rfl) (fun _ => h.radius.ge) h.le
    ((tip_size w s B).trans_eq (one_mul _).symm) (le_refl 1) hn le_rfl
  rw [count_ring,Nat.cast_one,Nat.cast_add,Nat.cast_one] at hg
  refine hg.mono le_rfl (Nat.le_succ _) ?_
  unfold inwardCost
  linarith only [mul_le_mul_of_nonneg_left (log_budget h.large) (Nat.cast_nonneg (α := ℝ) n)]

end Line

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
