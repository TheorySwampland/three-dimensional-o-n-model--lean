module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Cutoff
import Mathlib.Tactic

/-! Exponential transverse decay for finite time-frequency tests
away from both zeros of the even-step multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open Filter Real Finset
open Increment (Bands radius)

variable {N : ℕ+} {β : ℝ}

theorem bands (hβ : 0 ≤ β) (h : High N β) : Bands N β := by
  obtain ⟨C,hC,h⟩ := h
  intro δ hδ
  obtain ⟨r,hr,h₁,h₂⟩ := rate hC hδ
  have hN : 0 < (N.val : ℝ) := Nat.cast_pos.mpr N.pos
  refine ⟨N.val * exp 1,by positivity,r/64,by positivity,?_⟩
  have hl : ∀ᶠ L in Shape.widths, 64 ≤ L.val :=
    (tendsto_PNat_val_atTop_atTop.mono_left Shape.widths_le).eventually (eventually_ge_atTop 64)
  filter_upwards [h (r/128) (by positivity), Shape.even, hl] with L hh hL hlarge
  intro x a u v hu hv hA hB
  have hone : 1 ≤ exp 1 := one_le_exp_iff.mpr zero_le_one
  rcases difference_order hβ hL hlarge hC hr hδ h₁ h₂ (N := N) hh x with ht | ⟨d,k,hd,hk,hM⟩
  · refine (read_zero N hβ hL hδ hu hv hA hB x).trans ?_
    have ht' : 1 ≤ exp 1 * exp (-(r/64) * radius x) := by
      rw [← exp_add,one_le_exp_iff]
      linarith only [ht]
    rw [mul_assoc (N.val:ℝ) (exp 1),mul_add (exp 1),← mul_assoc (exp 1)]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (le_mul_of_one_le_left hu ht') (le_mul_of_one_le_left hv hone)) hN.le
  refine (read_le N hβ hL hδ hu hv hA hB x hd hk).trans ?_
  calc
    _ ≤ ∑ _ : Fin N, (exp (-(r/64) * radius x) * u + v) := by
      refine sum_le_sum fun i _ => ?_
      rw [add_comm v]
      refine add_le_add_left ?_ _
      refine (mul_le_mul_of_nonneg_left (hM i) (by positivity : 0 ≤ u/(4*δ)^k)).trans_eq ?_
      rw [← mul_assoc,div_mul_cancel₀ _ (by positivity),mul_comm]
    _ = N.val * (exp (-(r/64) * radius x) * u + v) := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hN.le hone) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
