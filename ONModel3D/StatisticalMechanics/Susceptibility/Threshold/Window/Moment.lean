module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window.Pair
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Smooth.Interpolate
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log

/-! Magnetic normalization cancels the two powers of the cell volume
against the all-ones moment and the box density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window

open PhaseDiagram Synchronous Response.Window QuantumFieldTheory.SpinField
open NonGaussian.Threshold (boxDensity boxDensity_pos beta_pos free_boundary)
open Smooth (cost cost_mono cost_pow)

variable {μ : Law} {β z C K : ℝ} {Λ : Finset Site} {d s p : ℕ} {w : Site × Site → ℝ}

def cap (d p : ℕ) (C K : ℝ) : ℝ :=
  1 + ((2*p).factorial:ℝ) * (C * (size d * spread d) * K)^(2*p)

theorem cap_pos (d p : ℕ) (hC : 0 ≤ C) (hK : 0 ≤ K) : 0 < cap d p C K := by
  have := size_pos d
  have := spread_pos d
  unfold cap
  positivity

variable [NonGaussian.IsBoundaryPhase β]

private theorem normalized (hs : 0 < s) (hC : 0 ≤ C)
    (hz : z^2 * boxDensity (XY.freeState β) s ≤ K) (m : ℕ) :
    ((z / (s:ℝ)^3)^2 * C)^m * E (XY.freeState β) (plain d s m) ≤
      (m.factorial:ℝ) * (C * (size d * spread d) * K)^m := by
  have hD := boxDensity_pos (free_boundary (β := β)) hs
  have hu := mul_le_mul_of_nonneg_left (uniform_mean (β := β) d m hs)
    (show 0 ≤ ((z / (s:ℝ)^3)^2 * C)^m * factor s m from
      mul_nonneg (by positivity) (factor_pos hs m).le)
  rw [uniform, Response.mean, map_smul, smul_eq_mul, mul_assoc, ← mul_assoc (factor s m),
    mul_inv_cancel₀ (factor_pos hs m).ne', one_mul] at hu
  refine hu.trans ?_
  have hv := mul_nonneg hC (mul_pos (size_pos d) (spread_pos d)).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hv (mul_nonneg (sq_nonneg z) hD.le))
      (mul_le_mul_of_nonneg_left hz hv) m) (Nat.cast_nonneg _))
  unfold factor scale boxDensity
  rw [← mul_pow, show (z / (s:ℝ)^3)^2 * C * ((s:ℝ)^3)^2 = z^2 * C by field_simp,
    show NonGaussian.boxSum (XY.freeState β) s = boxSum (XY.freeState β) s from rfl]
  simp only [mul_pow]
  exact le_of_eq (by ring)

theorem moment (hp : 0 < p) (hs : 0 < s) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hz : z^2 * boxDensity (XY.freeState β) s ≤ K)
    (hμ : μ = XY.freeLaw β Λ ∨ μ = XY.freeState β) (hΛ : box (side d s) ⊆ Λ)
    (hw : ∀ t ∈ box (side d s) ×ˢ box (side d s), |w t| ≤ (z / (s:ℝ)^3)^2 * C) :
    cost μ.toMeasure hp (sumPair (box (side d s)) w) ≤ cap d p C K := by
  have hq : 0 < 2*p := by omega
  refine (cost_mono (hP := hq) (by omega) _).trans ?_
  by_cases hx : cost μ.toMeasure hq (sumPair (box (side d s)) w) ≤ 1
  · exact hx.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (mul_nonneg (mul_nonneg hC (mul_pos (size_pos d) (spread_pos d)).le) hK) _)))
  refine (le_self_pow₀ (le_of_not_ge hx) hq.ne').trans ?_
  have he : cost μ.toMeasure hq (sumPair (box (side d s)) w) ^ (2*p) =
      E μ ((sumPair (box (side d s)) w) ^ (2*p)) := by
    rw [cost_pow, E_apply]
    simp only [ContinuousMap.pow_apply, (even_two_mul p).pow_abs]
  have hu := compare (beta_pos (β := β)).le hμ hΛ hw (2*p)
  rw [sum_one_pow] at hu
  rw [he]
  exact (le_abs_self _).trans (hu.trans ((normalized hs hC hz _).trans
    (le_add_of_nonneg_left zero_le_one)))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window
end
