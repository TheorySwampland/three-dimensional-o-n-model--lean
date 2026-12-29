module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Tile
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Horizontal sections of the same tiles used for the two-leg estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Finset StatisticalMechanics.PhaseDiagram.Pressure
open Current.Twist.Row.Jump (tile mem_tile)

variable {r t : ℕ} {u z : Site}

def plate (t : ℕ) (z : Site) := (tile t z).filter fun u => u 0 = z 0

theorem mem_plate : u ∈ plate t z ↔ u - z ∈ box (3*t) ∧ u 0 = z 0 := by
  rw [plate,mem_filter,mem_tile]

theorem plate_subset (t : ℕ) (z : Site) : plate t z ⊆ tile t z :=
  filter_subset ..

theorem plate_card (t : ℕ) (z : Site) : (plate t z).card = (6*t+1)^2 := by
  let I := Icc (-(↑(3*t:ℕ):ℤ)) (↑(3*t:ℕ):ℤ)
  have hi : I.card = 6*t+1 := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  rw [← show (I ×ˢ I).card = (6*t+1)^2 by rw [card_product,hi,pow_two]]
  refine card_bij (fun x _ => ((x-z) 1,(x-z) 2)) ?_ ?_ ?_
  · intro x hx
    have hm := (box_mem_iff _ _).mp (mem_plate.mp hx).1
    exact mem_product.mpr ⟨mem_Icc.mpr (hm 1),mem_Icc.mpr (hm 2)⟩
  · intro x hx y hy he
    have h₀ := (mem_plate.mp hx).2.trans (mem_plate.mp hy).2.symm
    have h₁ : x 1 - z 1 = y 1 - z 1 := congrArg Prod.fst he
    have h₂ : x 2 - z 2 = y 2 - z 2 := congrArg Prod.snd he
    funext i
    fin_cases i
    · exact h₀
    · exact sub_left_inj.mp h₁
    exact sub_left_inj.mp h₂
  intro y hy
  obtain ⟨h₁,h₂⟩ := mem_product.mp hy
  let w : Site := ![0,y.1,y.2]
  refine ⟨w+z,mem_plate.mpr ⟨?_,zero_add _⟩,?_⟩
  · rw [add_sub_cancel_right,box_mem_iff]
    intro i
    fin_cases i
    · simp [w]
    · exact mem_Icc.mp h₁
    exact mem_Icc.mp h₂
  rw [add_sub_cancel_right]
  rfl

theorem plate_nonempty (t : ℕ) (z : Site) : (plate t z).Nonempty :=
  card_pos.mp (by rw [plate_card]; positivity)

theorem plate_size (ht : 1 ≤ t) (z : Site) :
    (t:ℝ)^2 ≤ (plate t z).card ∧ ((plate t z).card:ℝ) ≤ 49 * (t:ℝ)^2 := by
  rw [plate_card,Nat.cast_pow]
  refine ⟨pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) 2,?_⟩
  exact (pow_le_pow_left₀ (by positivity) (show ((6*t+1:ℕ):ℝ) ≤ 7*t by
    exact_mod_cast (show 6*t+1 ≤ 7*t by omega)) 2).trans_eq (by ring)

theorem plate_mono (hr : r ≤ t) (z : Site) : plate r z ⊆ plate t z := by
  intro u hu
  obtain ⟨hm,he⟩ := mem_plate.mp hu
  exact mem_plate.mpr ⟨Critical.Cut.box_subset (Nat.mul_le_mul_left _ hr) hm,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
