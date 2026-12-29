module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Growth by a factor of three halves per doubling is allowed
for the local moment bound. The residual factor of three quarters
gives a summable sequence of costs for the obtuse corner. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open Filter MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Corner

def Annular (S : Finset Sweep.Site → ℝ) (r A : ℝ) : Prop :=
  ∀ n : ℕ, moment S (r * 2^(n+1)) - moment S (r * 2^n) ≤ A * (3/2)^n

variable {S : Finset Sweep.Site → ℝ} {M A K r : ℝ}

theorem annular_of_uniform (ha : 0 ≤ A)
    (hm : ∀ r > 0, moment S (2*r) - moment S r ≤ A) (hr : 0 < r) :
    Annular S r A := by
  intro n
  rw [show r * 2^(n+1) = 2 * (r * 2^n) by rw [pow_succ]; ring]
  exact (hm _ (by positivity)).trans (le_mul_of_one_le_right ha (one_le_pow₀ (by norm_num)))

theorem Annular.partial_cost (h : Annular S r A) (hs : StripEntropy S M)
    (he : ExteriorDecay S) (hr : 0 < r) (n : ℕ) :
    π/6 * (r * ∫ x in r..(r*2^n), Lo S angle x) ≤ 4 * A * (1 - (3/4)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ : r ≤ r * 2^n := le_mul_of_one_le_right hr.le (one_le_pow₀ (by norm_num))
    have h₁ : r * 2^n ≤ r * 2^(n+1) := by
      rw [pow_succ, ← mul_assoc]
      exact le_mul_of_one_le_right (hr.le.trans h₀) one_le_two
    have h₂ := (band hs he (hr.le.trans h₀) h₁).trans (h n)
    have h₃ : π/6 * (r * ∫ x in (r*2^n)..(r*2^(n+1)), Lo S angle x) ≤ A * (3/4)^n := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^n)
      rw [mul_assoc A, ← mul_pow, show (3/4 : ℝ)*2 = 3/2 by norm_num]
      linarith only [h₂]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (corner_interval hs _ _ h₀) (corner_interval hs _ _ h₁), pow_succ (3/4:ℝ)]
    linarith only [ih, h₃]

theorem Annular.tail (h : Annular S r A) (hs : StripEntropy S M)
    (he : ExteriorDecay S) (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hr : 0 < r) :
    r * (∫ x in Ioi r, Lo S angle x) ≤ 24 * A / π := by
  have hi := integrable_Lo hs.submod hs.site he hk hh (Ioo_subset_Ioc_self angle_mem)
  have hu := intervalIntegral_tendsto_integral_Ioi r (hi.mono_set (Ioi_subset_Ioi hr.le))
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop hr)
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).const_sub 1).const_mul (4*A)
  rw [sub_zero, mul_one] at ht
  have hl := le_of_tendsto_of_tendsto ((hu.const_mul r).const_mul (π/6)) ht
    (.of_forall (h.partial_cost hs he hr))
  rw [le_div_iff₀ pi_pos]
  linarith only [hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
end
