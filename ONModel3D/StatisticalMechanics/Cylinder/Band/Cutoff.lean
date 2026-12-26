module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Decay
import Mathlib.Tactic

/-! Choose the difference order proportional to the distance, shortened
to one thirty-second of a period for distant layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open Real
open Increment (radius)

variable {N L : ℕ+} {β δ C r : ℝ}

def Estimate (N L : ℕ+) (β C ε : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → 32*d ≤ L.val → ∀ k : ℕ, 0 < k → C * k ≤ (d:ℝ) →
    ∃ a : ℕ, L.val ≤ 64*a*d ∧ 2*a*d < L.val ∧ ∀ i : Fin N,
      high L β i k d a ^ 2 ≤ exp (ε * L.val) * (C * k / (d:ℝ))^(a*k)

theorem shorten (hL : 64 ≤ L.val) (x : Square L) :
    ∃ d : ℕ, d ≤ radius x ∧ 32*d ≤ L.val ∧ radius x ≤ 32*d := by
  have := radius_le x
  exact ⟨min (radius x) (L.val/32),by omega,by omega,by omega⟩

theorem difference_order (hβ : 0 ≤ β) (hL : Even L.val) (hl : 64 ≤ L.val)
    (hc : 1 ≤ C) (hr : 0 < r) (hδ : 0 < δ)
    (h₁ : C * r ≤ 1) (h₂ : C * r ≤ threshold δ)
    (h : Estimate N L β C (r/128)) (x : Square L) :
    r/64 * radius x ≤ 1 ∨
      ∃ d k : ℕ, d ≤ radius x ∧ 0 < k ∧ ∀ i : Fin N,
        moment L β i k d ≤ (4*δ)^k * exp (-(r/64) * radius x) := by
  obtain ⟨d,hde,hdl,hed⟩ := shorten hl x
  have he : (radius x:ℝ) ≤ 32*d := by exact_mod_cast hed
  have hrd : r/64 * radius x ≤ r*d/2 := by
    linarith only [mul_le_mul_of_nonneg_left he hr.le]
  rcases le_total (r*d) 1 with hsmall | hbig
  · left
    linarith only [hrd,hsmall]
  right
  let k := ⌊r*d⌋₊
  have hk : 0 < k := Nat.floor_pos.mpr hbig
  have hkd : (k:ℝ) ≤ r*d := Nat.floor_le (by positivity)
  have hdk : r*d ≤ 2*(k:ℝ) := by
    have ht : r*d < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have hp : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    linarith only [ht,hp]
  have hd : 0 < d := by
    by_contra! h'
    norm_num [show d = 0 by omega] at hbig
  have hck : C*k ≤ (d:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hkd (zero_le_one.trans hc)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) h₁
  obtain ⟨a,ha,ha',hb⟩ := h d hd hdl k hk hck
  refine ⟨d,k,hde,hk,fun i =>
    (scaled_moment hβ hL hc hr hδ h₂ hd hk hkd hdk ha ha' i (hb i)).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hrd,hdk])) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
