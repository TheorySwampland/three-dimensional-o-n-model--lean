module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Scale
import Mathlib.Tactic.FieldSimp

/-! # The number of sites in a thin column

The column is cut into pieces whose height is its width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Shift

open Finset
open UniqueCFT.Entropy.Sweep

variable {ω : Circle × ℂ} {S : Finset Site} {w r : ℝ}

theorem planar_card (hS : Flat S) {q : ℕ} {y : Site} (h : ∀ x ∈ S, ‖x - y‖ ≤ q) :
    S.card ≤ (2*q+1)^2 := by
  have hc : ((Icc (-(q:ℤ)) q) ×ˢ (Icc (-(q:ℤ)) q)).card = (2*q+1)^2 := by
    rw [card_product,Int.card_Icc,sq]
    congr 1 <;> omega
  rw [← hc]
  refine card_le_card_of_injOn (fun x => (x 1 - y 1,x 2 - y 2)) (fun x hx => ?_) ?_
  · have hi (i : Fin 3) : x i - y i ∈ Icc (-(q:ℤ)) q := by
      have h₁ := abs_le.mp ((coordinate_le x y i).trans (h x hx))
      exact mem_Icc.mpr ⟨by exact_mod_cast h₁.1,by exact_mod_cast h₁.2⟩
    exact mem_product.mpr ⟨hi 1,hi 2⟩
  intro x hx z hz he
  have h₁ : x 1 - y 1 = z 1 - y 1 := congrArg Prod.fst he
  have h₂ : x 2 - y 2 = z 2 - y 2 := congrArg Prod.snd he
  funext i
  fin_cases i
  · exact (hS x hx).trans (hS z hz).symm
  · exact sub_left_injective h₁
  exact sub_left_injective h₂

theorem column_card (hS : Flat S) (hw : 0 < w) (hw' : w ≤ 1) (hr : 1 ≤ w*r)
    (h : ∀ x ∈ S, spot ω x ∈ Column w r) : (S.card : ℝ) ≤ 1000 * w * r^2 := by
  have hl : 0 < w*r := zero_lt_one.trans_le hr
  let f := fun x : Site => ⌊(spot ω x).im/(w*r)⌋
  let q := ⌈3*(w*r)⌉₊
  have hq : (q:ℝ) ≤ 3*(w*r) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hf : ∀ a ∈ S.image f, (S.filter fun x => f x = a).card ≤ (2*q+1)^2 := by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    refine planar_card (y := y) (fun x hx => hS x (mem_filter.mp hx).1) fun x hx => ?_
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    refine (le_spot ω ((hS x hx).trans (hS y hy).symm)).trans (le_trans ?_ (Nat.le_ceil _))
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h₁ := Int.abs_sub_lt_one_of_floor_eq_floor he
    rw [← sub_div,abs_div,abs_of_pos hl,div_lt_one hl] at h₁
    have h₂ := abs_sub (spot ω x).re (spot ω y).re
    rw [Complex.sub_re,Complex.sub_im]
    linarith only [h₁,h₂,(h x hx).1,(h y hy).1]
  have hi : ((S.image f).card : ℝ) ≤ 6/w := by
    have hs : S.image f ⊆ Icc ⌊-(2/w)⌋ ⌊2/w⌋ := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨h₁,h₂⟩ := abs_le.mp (h x hx).2
      have he : 2/w*(w*r) = 2*r := by field_simp
      refine mem_Icc.mpr ⟨Int.floor_le_floor ?_,Int.floor_le_floor ?_⟩
      · rw [le_div_iff₀ hl,neg_mul,he]
        exact h₁
      rw [div_le_iff₀ hl,he]
      exact h₂
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    have hz : 0 < 2/w := by positivity
    have h₁ := Int.floor_le (2/w)
    have h₂ := Int.lt_floor_add_one (-(2/w))
    have h₃ : (0:ℤ) ≤ ⌊2/w⌋ + 1 - ⌊-(2/w)⌋ := by
      have := Int.floor_le_floor (show -(2/w) ≤ 2/w by linarith only [hz])
      omega
    rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg h₃]
    push_cast
    have h₄ : 1 ≤ 1/w := (one_le_div hw).mpr hw'
    have h₅ : 2/w = 2*(1/w) := by ring
    have h₆ : 6/w = 6*(1/w) := by ring
    rw [h₅] at h₁ h₂ ⊢
    linarith only [h₁,h₂,h₄,h₆]
  have hc : (S.card : ℝ) ≤ ((2*q+1)^2 : ℕ) * ((S.image f).card : ℝ) := by
    exact_mod_cast card_le_mul_card_image S _ hf
  refine hc.trans ?_
  push_cast
  have hk : (2*(q:ℝ)+1)^2 ≤ (9*(w*r))^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hq,hr]) 2
  refine (mul_le_mul hk hi (Nat.cast_nonneg _) (sq_nonneg _)).trans ?_
  have he : (9*(w*r))^2 * (6/w) = 486 * (w*r^2) := by field_simp; ring
  rw [he]
  have : 0 ≤ w*r^2 := by positivity
  linarith only [this]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Shift
