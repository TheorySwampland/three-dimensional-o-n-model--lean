module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Pair
public import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

/-! Schwarz and arithmetic-mean bounds for the transverse pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open MeasureTheory
open Periodic (T law)

variable {N L : ℕ+} {n q : ℕ} [NeZero n] {β : ℝ}
    {F G H : (T n L → Spin N) → ℝ}

theorem pair_linear (β : ℝ) (q : ℕ) (t : ℝ)
    (hf : Continuous F) (hg : Continuous G) (hh : Continuous H) :
    pair β q (fun σ => t * F σ + G σ) H = t * pair β q F H + pair β q G H := by
  have hc := hh.comp (continuous_reverse N L n q)
  have hi : Integrable (fun σ => t * F σ * H (reverse q σ)) (law N L β n) :=
    ((hf.const_mul _).mul hc).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun σ => G σ * H (reverse q σ)) (law N L β n) :=
    (hg.mul hc).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [pair,add_mul]
  rw [integral_add hi hj]
  simp only [mul_assoc,integral_const_mul]

theorem pair_polynomial (hβ : 0 ≤ β) (hL : Even L.val) (hq : q ≤ 1)
    (hf : Continuous F) (hg : Continuous G)
    (hF : DependsOn F (half n L q)) (hG : DependsOn G (half n L q)) (t : ℝ) :
    0 ≤ pair β q F F * (t*t) + (2 * pair β q F G) * t + pair β q G G := by
  let J := fun σ => t * F σ + G σ
  have hj : Continuous J := (hf.const_mul _).add hg
  have hJ : DependsOn J (half n L q) := fun _ _ he => by simp only [J,hF he,hG he]
  refine (pair_nonneg hβ hL hq hj hJ).trans_eq ?_
  rw [pair_linear β q t hf hg hj,pair_symm _ _ F J,pair_symm _ _ G J]
  rw [pair_linear β q t hf hg hf,pair_linear β q t hf hg hg,pair_symm _ _ G F]
  ring

theorem pair_sq (hβ : 0 ≤ β) (hL : Even L.val) (hq : q ≤ 1)
    (hf : Continuous F) (hg : Continuous G)
    (hF : DependsOn F (half n L q)) (hG : DependsOn G (half n L q)) :
    pair β q F G ^ 2 ≤ pair β q F F * pair β q G G := by
  have h := discrim_le_zero (pair_polynomial hβ hL hq hf hg hF hG)
  unfold discrim at h
  linarith only [h]

theorem pair_abs (hβ : 0 ≤ β) (hL : Even L.val) (hq : q ≤ 1)
    (hf : Continuous F) (hg : Continuous G)
    (hF : DependsOn F (half n L q)) (hG : DependsOn G (half n L q)) :
    2 * |pair β q F G| ≤ pair β q F F + pair β q G G := by
  have he := pair_polynomial hβ hL hq hf hg hF hG
  rcases le_total 0 (pair β q F G) with h | h
  · rw [abs_of_nonneg h]
    linarith only [he (-1)]
  rw [abs_of_nonpos h]
  linarith only [he 1]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
