module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge.Bias
import Mathlib.Tactic.Positivity

/-! The boundary-strip multiplier in the exceptional-coordinate estimate.
Its square may be relaxed to any exponent strictly between one and two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge

open Set MeasureTheory
open Transport (IsPlan)
open Real (rpow_le_rpow_of_exponent_ge rpow_natCast rpow_le_rpow div_rpow rpow_neg)

variable {ℓ h d k : ℝ}

theorem strip_one (hh : 0 < h) (hd : 0 < d) : min 1 (h/d) ^ 2 ≤ (1 : ℝ) :=
  pow_le_one₀ (le_min zero_le_one (div_pos hh hd).le) (min_le_left _ _)

theorem strip_le (hl : 0 < ℓ) (hu : ℓ < 2) (hh : 0 < h) (hd : 0 < d)
    (hk : h ^ ℓ ≤ k ^ (1-ℓ)) :
    min 1 (h/d) ^ 2 ≤ k ^ (1-ℓ) * d ^ (-ℓ) := by
  have hp := lt_min one_pos (div_pos hh hd)
  calc
    _ = min 1 (h/d) ^ ((2 : ℕ) : ℝ) := (rpow_natCast _ _).symm
    _ ≤ min 1 (h/d) ^ ℓ := rpow_le_rpow_of_exponent_ge hp (min_le_left _ _) (by simpa using hu.le)
    _ ≤ (h/d) ^ ℓ := rpow_le_rpow hp.le (min_le_right _ _) hl.le
    _ ≤ _ := by
      rw [div_rpow hh.le hd.le, div_eq_mul_inv, rpow_neg hd.le]
      exact mul_le_mul_of_nonneg_right hk (by positivity)

namespace Frame

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (G : Frame V E)
  {π : Measure ((V → ℝ) × (V → ℝ))}

theorem bias_strip (hπ : IsPlan G.μ G.ν π) (ho : ∀ᵐ z ∂π, z.2 ≤ z.1)
    (hh : 0 < h) (hs : h ^ G.ℓ ≤ k ^ (1-G.ℓ)) (i : V) :
    (∫ x, G.bias x i ∂G.μ) * min 1 (h / G.d i) ^ 2 ≤
      if G.r ≤ G.d i then k ^ (1-G.ℓ) * (G.d i ^ (-1-G.ℓ) * G.delta i)
      else 1 + G.visits i / G.d i := by
  have hd := G.box.pos i
  split
  · refine (mul_le_mul (G.bias_mean_le hπ ho i) (strip_le G.pos G.hu hh hd hs)
      (sq_nonneg _) (div_nonneg (G.delta_nonneg i) hd.le)).trans_eq ?_
    rw [power_div hd, div_eq_mul_inv]
    ring
  · exact (mul_le_of_le_one_right (G.mean_bias_nonneg i) (strip_one hh hd)).trans
      ((G.bias_mean_one hπ ho i).trans (le_add_of_nonneg_right (div_nonneg (G.visits_nonneg i) hd.le)))

theorem paid_strip (hπ : IsPlan G.μ G.ν π) (ho : ∀ᵐ z ∂π, z.2 ≤ z.1)
    (hh : 0 < h) (hs : h ^ G.ℓ ≤ k ^ (1-G.ℓ)) (i : V) :
    ((∫ x, G.bias x i ∂G.μ) + G.tail i + Real.exp (-G.K)) * min 1 (h / G.d i) ^ 2 ≤
      G.payment k i ∧ G.tail i ≤ G.payment k i := by
  have h1 := G.bias_strip hπ ho hh hs i
  have h2 : 1 ≤ G.r ^ (-G.ℓ) := by
    simpa only [Real.rpow_zero] using
      rpow_le_rpow_of_exponent_ge G.hr G.hr' (neg_nonpos.mpr G.pos.le)
  have h3 := le_mul_of_one_le_left (add_nonneg (G.tail_nonneg i) (Real.exp_pos (-(G.K:ℝ))).le) h2
  rw [payment]
  constructor
  · rw [add_assoc, add_mul]
    exact add_le_add h1 ((mul_le_of_le_one_right (add_nonneg (G.tail_nonneg i) (Real.exp_pos _).le)
      (strip_one hh (G.box.pos i))).trans h3)
  · exact ((le_add_of_nonneg_right (Real.exp_pos _).le).trans h3).trans
      (le_add_of_nonneg_left ((mul_nonneg (G.mean_bias_nonneg i) (sq_nonneg _)).trans h1))

end Frame

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge
end
