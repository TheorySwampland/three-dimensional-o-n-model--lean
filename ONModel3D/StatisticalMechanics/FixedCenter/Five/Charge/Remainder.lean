module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge.Threshold
import Mathlib.Tactic.Positivity

/-! Integrating the likelihood-ratio remainder costs the same budget as
the endpoint gradient comparison. No independence of the coupled tables
after conditioning on both exterior configurations is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge

open Set MeasureTheory
open Transport (IsPlan)

namespace Frame

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (G : Frame V E)
  {π : Measure ((V → ℝ) × (V → ℝ))} {h k : ℝ}

/-- The single-site bound on the derivative of the retained density ratio. -/
def L (x : V → ℝ) (i : V) :=
  multiplier G.D * poly G.K * (G.bias x i + G.H x i + Real.exp (-G.K))

theorem level_nonneg (x : V → ℝ) (hx : x ∈ Icc 0 G.d) (i : V) : 0 ≤ G.L x i :=
  mul_nonneg (mul_pos (multiplier_pos _) (poly_pos _)).le
    (add_nonneg (add_nonneg (G.bias_nonneg x hx i) (G.high_nonneg x hx i)) (Real.exp_pos _).le)

theorem density_bound (x : V → ℝ) (hx : x ∈ Icc 0 G.d) (i : V)
    (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (b : ℝ) (hb : b ∈ Icc (0:ℝ) 1) :
    Slope.density G.d G.P x i a ≤ Slope.ceiling G.D ^ 2 *
      (Slope.density G.d G.P x i b + G.L x i * a + G.H x i) :=
  Slope.density_upper G.net G.box G.t hx i G.hk ha hb

theorem level_integrable (i : V) : Integrable (fun x => G.L x i) G.μ := by
  have := G.left.prob G.box
  exact (((G.integrable (G.bias_cont i)).add (G.high_integrable i)).add
    (integrable_const _)).const_mul _

theorem level_mean (i : V) :
    (∫ x, G.L x i ∂G.μ) = multiplier G.D * poly G.K *
      ((∫ x, G.bias x i ∂G.μ) + G.tail i + Real.exp (-G.K)) := by
  have := G.left.prob G.box
  have h1 := G.integrable (G.bias_cont i)
  have h2 := G.high_integrable i
  have hs : Integrable (fun x => G.bias x i + G.H x i) G.μ := h1.add h2
  rw [← G.high_mean i]
  unfold L
  rw [integral_const_mul, integral_add hs (integrable_const _), integral_add h1 h2,
    integral_const, probReal_univ, one_smul]

theorem remainder_point (hπ : IsPlan G.μ G.ν π) (ho : ∀ᵐ z ∂π, z.2 ≤ z.1)
    (hh : 0 < h) (hs : h ^ G.ℓ ≤ k ^ (1-G.ℓ)) (i : V) :
    (∫ x, G.L x i * min 1 (h / G.d i) ^ 2 + G.H x i ∂G.μ) ≤
      (multiplier G.D + 1) * poly G.K * G.payment k i := by
  rw [integral_add ((G.level_integrable i).mul_const _) (G.high_integrable i),
    integral_mul_const, G.level_mean, G.high_mean]
  obtain ⟨h1,h2⟩ := G.paid_strip hπ ho hh hs i
  have h3 := h2.trans (le_mul_of_one_le_left ((G.tail_nonneg i).trans h2) (poly_ge G.K))
  linarith only [mul_le_mul_of_nonneg_left h1 (mul_pos (multiplier_pos G.D) (poly_pos G.K)).le, h3]

theorem remainder (hπ : IsPlan G.μ G.ν π) (ho : ∀ᵐ z ∂π, z.2 ≤ z.1)
    (hh : 0 < h) (hs : h ^ G.ℓ ≤ k ^ (1-G.ℓ)) :
    (∫ x, ∑ i, (G.L x i * min 1 (h / G.d i) ^ 2 + G.H x i) ∂G.μ) ≤
      (multiplier G.D + 1) * poly G.K * budget G.u G.v G.J G.t G.d G.ℓ G.r k G.K := by
  have hi (i : V) : Integrable (fun x => G.L x i * min 1 (h / G.d i) ^ 2 + G.H x i) G.μ :=
    ((G.level_integrable i).mul_const _).add (G.high_integrable i)
  rw [integral_finsetSum _ (fun i _ => hi i), ← G.payment_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => G.remainder_point hπ ho hh hs i

end Frame

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge
end
