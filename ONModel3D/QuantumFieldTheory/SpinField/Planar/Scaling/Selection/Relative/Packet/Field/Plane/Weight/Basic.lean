module

public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A triangular cutoff symmetric about the midplane between
two neighboring lattice levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Finset

def weight (L : ℕ) (m : ℤ) := max 0 (1 - |(m:ℝ) - 1/2| / (L:ℝ))

def support (L : ℕ) := Finset.Icc (1 - (L:ℤ)) (L:ℤ)

theorem weight_nonneg (L : ℕ) (m : ℤ) : 0 ≤ weight L m := le_max_left _ _

theorem weight_le_one (L : ℕ) (m : ℤ) : weight L m ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)))

theorem weight_reflect (L : ℕ) (m : ℤ) : weight L (1-m) = weight L m := by
  rw [weight,weight,Int.cast_sub,Int.cast_one,
    show (1:ℝ)-m-1/2 = -((m:ℝ)-1/2) by linarith,abs_neg]

theorem weight_outside {L : ℕ} {m : ℤ} (h : 0 < L) (hn : m ∉ support L) :
    weight L m = 0 := by
  have hx : m ≤ -(L:ℤ) ∨ (L:ℤ)+1 ≤ m := by
    simp only [support,mem_Icc] at hn
    omega
  have hl : 0 < (L:ℝ) := by exact_mod_cast h
  rw [weight,max_eq_left]
  rw [sub_nonpos,le_div_iff₀ hl,one_mul]
  rcases hx with hx | hx
  · have hy : (m:ℝ) ≤ -(L:ℝ) := by exact_mod_cast hx
    exact le_trans (by linarith only [hy]) (neg_le_abs _)
  · have hy : (L:ℝ)+1 ≤ m := by exact_mod_cast hx
    exact le_trans (by linarith only [hy]) (le_abs_self _)

theorem weight_lower {t L : ℕ} {m : ℤ} (ht : 1 ≤ t) (hL : 4*t ≤ L)
    (hm : m ∈ Finset.Icc (-(t:ℤ)) 0) : 1/2 ≤ weight L m := by
  rw [mem_Icc] at hm
  have h₁ : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h₂ : (4:ℝ)*t ≤ L := by exact_mod_cast hL
  have h₃ : -(t:ℝ) ≤ m := by exact_mod_cast hm.1
  have h₄ : (m:ℝ) ≤ 0 := by exact_mod_cast hm.2
  refine le_trans ?_ (le_max_right _ _)
  rw [le_sub_comm,div_le_iff₀ (by linarith only [h₁,h₂] : 0 < (L:ℝ))]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
