module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Interval

/-! Volume bounds for small disks and the three periodic boxes in the pressure comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open High
open Direction (north)
open Stiffness.Mark (along vectors signMean spinAction)
open Filter
open scoped InnerProductSpace

variable {N L b d : ℕ+} {β ρ m δ h : ℝ}

variable {a r : ℝ}

variable {i j k : Torus L b d}

theorem disk_le (i : Torus L b d) (hr : 0 ≤ r) :
    ((disk r i).card : ℝ) ≤ (2*r+1)^3 := by
  rw [card_disk,Nat.cast_mul,Nat.cast_mul,pow_succ,pow_two,mul_assoc]
  exact mul_le_mul (interval_le L hr)
    (mul_le_mul (interval_le b hr) (interval_le d hr) (by positivity) (by positivity))
    (by positivity) (by positivity)

theorem le_disk (i : Torus L b d) (hr : 0 ≤ r) (hL : 2*r ≤ L.val)
    (hb : b = L ∨ b = 2*L) (hd : d = L ∨ d = 2*L) :
    r^3 ≤ ((disk r i).card : ℝ) := by
  have ht (n : ℕ+) (hn : n = L ∨ n = 2*L) : 2*r ≤ n.val := by
    rcases hn with rfl|rfl
    · exact hL
    · push_cast
      linarith
  rw [card_disk,Nat.cast_mul,Nat.cast_mul,pow_succ,pow_two,mul_assoc]
  exact mul_le_mul (le_interval L hr hL)
    (mul_le_mul (le_interval b hr (ht b hb)) (le_interval d hr (ht d hd)) hr (by positivity))
    (by positivity) (by positivity)

theorem card_torus (hb : b = L ∨ b = 2*L) (hd : d = L ∨ d = 2*L) :
    (Fintype.card (Torus L b d) : ℝ) ≤ 4*(L.val : ℝ)^3 := by
  have ht (n : ℕ+) (hn : n = L ∨ n = 2*L) : (n.val : ℝ) ≤ 2*(L.val : ℝ) := by
    rcases hn with rfl|rfl
    · linarith only [Nat.cast_nonneg (α := ℝ) n.val]
    · simp
  simp only [Torus,Fintype.card_prod,ZMod.card,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (ht b hb) (ht d hd) (by positivity) (by positivity)) (by positivity)).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
