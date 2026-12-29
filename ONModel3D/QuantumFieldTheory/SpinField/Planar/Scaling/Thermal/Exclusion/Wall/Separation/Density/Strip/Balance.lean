module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Mask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite endpoints of the time progression eventually lie
outside each fixed test point. The translated errors then sum to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip

open Real (smoothTransition)
open Filter
open scoped Topology

variable {L : ℕ} {w : ℝ}

theorem enough (hl : 0 < L) (u c : ℝ) :
    ∀ᶠ n : ℕ in atTop, |((n:ℝ)+1)*u-c| ≤ L * (reach n : ℝ) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (|u|+|c|))] with n hn
  have he : (1:ℝ) ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h₁ := le_mul_of_one_le_left (abs_nonneg c) he
  have h₂ := mul_le_mul_of_nonneg_left hn (zero_le_one.trans he)
  have h₃ := le_mul_of_one_le_left (sq_nonneg ((n:ℝ)+1)) (Nat.one_le_cast.mpr hl)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (zero_le_one.trans he),reach]
  push_cast
  linarith only [h₁,h₂,h₃]

theorem balanced (hl : 0 < L) (hw : 0 < w) (a c t : ℝ) :
    ∀ᶠ n in atTop, ∑ k ∈ Finset.range L,
      (1 - mask L w a c n (t + (k:ℝ)/speed L w n)) = 0 := by
  filter_upwards [enough hl (L*(t-a)/w) c] with n hn
  have hs := speed_pos hl hw n
  let y := speed L w n * (t-a) - c
  have he : |y| ≤ L * (reach n : ℝ) := by
    rw [show y = ((n:ℝ)+1)*(L*(t-a)/w) - c from by unfold y speed; ring]
    exact hn
  have hz (k : ℕ) : mask L w a c n (t + (k:ℝ)/speed L w n) =
      comb L (reach n) (y + k) := by
    unfold mask y
    congr 1
    rw [show t+(k:ℝ)/speed L w n-a = t-a+(k:ℝ)/speed L w n by ring,
      mul_add,mul_div_cancel₀ _ hs.ne']
    ring
  have h₀ : y - L * (reach n : ℝ) ≤ 0 := sub_nonpos.mpr (abs_le.mp he).2
  have h₁ : 1 ≤ y + L * ((reach n : ℝ)+1) := by
    linarith only [(abs_le.mp he).1,show (1:ℝ) ≤ L from Nat.one_le_cast.mpr hl]
  simp_rw [hz]
  rw [Finset.sum_sub_distrib,comb_sum,Real.smoothTransition.one_of_one_le h₁,
    Real.smoothTransition.zero_of_nonpos h₀]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip
end
