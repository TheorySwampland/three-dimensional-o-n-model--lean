module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.Laplace

/-! The covariance of a local observable with one site and its nearest-neighbour differences,
by the Cauchy inequality across the middle plane, non-gaussianity/arrival/flux.md (1). The
observable need not be even. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near

open MeasureTheory ProbabilityTheory QFTInfra QFTInfra.LatticeMaximalCorrelation
open QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction (midpoint_sq)
open Infrared (step)
open Energy (lag lag_shift)

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {F G : Configuration S → ℝ} {r : ℕ}

/-- The middle plane moves a site to the opposite side of the origin. -/
theorem mirror_self (x : Site) (i : Fin 3) :
    (Normal.axis i).mirror (x i) x = x + Pi.single i (-x i) := by
  rw [Normal.axis_mirror]
  funext l
  by_cases hl : l = i
  · subst hl; simp [axisReflection]
  · simp [axisReflection, hl]

theorem mirror_step (u : ℤ) (y : Site) (i k : Fin 3) : (Normal.axis i).mirror u (y + step k) =
    (Normal.axis i).mirror u y + (if k = i then -step k else step k) := by
  rw [Normal.axis_mirror]
  funext l
  by_cases hl : l = i
  · subst hl
    by_cases hk : k = l
    · subst hk; simp [axisReflection, step]; ring
    · simp [axisReflection, step, hk, Ne.symm hk]
  · by_cases hk : k = i
    · subst hk; simp [axisReflection, step, hl]
    · simp [axisReflection, step, hl, hk]

omit [MeasurableSpace S] in
theorem site_reflect (hG : ∀ σ ω : Configuration S, σ 0 = ω 0 → G σ = G ω) (i : Fin 3) (u : ℤ)
    (y : Site) : (Normal.axis i).reflect u (LatticeMaximalCorrelation.shift y G) =
      LatticeMaximalCorrelation.shift ((Normal.axis i).mirror u y) G := by
  funext σ
  refine hG _ _ ?_
  change σ ((Normal.axis i).mirror u (y + 0)) = σ ((Normal.axis i).mirror u y + 0)
  rw [add_zero, add_zero]

theorem site_local (hμ : IsReflectionPositiveState μ)
    (hG : IsLocalL2 μ (Metric.closedBall 0 (0:ℕ)) G) {x y : Site} (hy : dist y x ≤ r) :
    IsLocalL2 μ (Metric.closedBall x r) (LatticeMaximalCorrelation.shift y G) := by
  refine (hG.pullback (hμ.stationary y)).mono ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz0 : z = 0 := by simpa using hz
  rw [hz0, add_zero]
  exact hy

theorem dist_step (x : Site) (k : Fin 3) : dist (x + step k) x ≤ 1 := by
  rw [dist_eq_norm, add_sub_cancel_left, step, Pi.norm_single]
  simp

variable [IsProbabilityMeasure μ]

theorem value_lag (hμ : IsReflectionPositiveState μ)
    (hF : IsLocalL2 μ (Metric.closedBall 0 r) F) (hG : IsLocalL2 μ (Metric.closedBall 0 (0:ℕ)) G)
    (hG0 : ∀ σ ω : Configuration S, σ 0 = ω 0 → G σ = G ω) {x : Site} {i : Fin 3}
    (hx : 2*r ≤ (x i).natAbs) :
    lag μ F G x ^ 2 ≤ (Normal.axis i).reflectedCov μ (x i) F * lag μ G G (Pi.single i (-x i)) := by
  have h1 := midpoint_sq hμ hF (site_local hμ hG (x := x) (y := x) (r := r) (by simp)) i (by
    simp only [Pi.zero_apply, zero_sub, abs_neg, Int.abs_eq_natAbs]
    exact_mod_cast hx)
  simp only [Pi.zero_apply, zero_add] at h1
  refine h1.trans_eq ?_
  rw [Normal.reflectedCov, Normal.reflectedCov, site_reflect hG0, lag_shift hμ hG.memLp hG.memLp,
    mirror_self, add_sub_cancel_left]

/-- The second difference of the site function on the opposite side controls one step. -/
theorem step_lag (hμ : IsReflectionPositiveState μ)
    (hF : IsLocalL2 μ (Metric.closedBall 0 r) F) (hG : IsLocalL2 μ (Metric.closedBall 0 (0:ℕ)) G)
    (hG0 : ∀ σ ω : Configuration S, σ 0 = ω 0 → G σ = G ω) (hr : 1 ≤ r) {x : Site} {i : Fin 3}
    (hx : 2*r ≤ (x i).natAbs) (k : Fin 3) {D : ℝ}
    (hF0 : 0 ≤ (Normal.axis i).reflectedCov μ (x i) F)
    (hD : ∀ y, y = Pi.single i (-x i) ∨ y = Pi.single i (-x i) - step k →
      |lag μ G G (y + step k) - 2 * lag μ G G y + lag μ G G (y - step k)| ≤ D) :
    (lag μ F G (x + step k) - lag μ F G x) ^ 2 ≤ (Normal.axis i).reflectedCov μ (x i) F * D := by
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hs (y : Site) := mem_shift hμ y hG.memLp
  have h1 := midpoint_sq hμ hF ((site_local hμ hG (x := x) (y := x + step k) (r := r)
    ((dist_step x k).trans hr1)).sub (site_local hμ hG (x := x) (y := x) (r := r) (by simp))) i (by
      simp only [Pi.zero_apply, zero_sub, abs_neg, Int.abs_eq_natAbs]
      exact_mod_cast hx)
  rw [covariance_sub_right hF.memLp (hs _) (hs _)] at h1
  simp only [Pi.zero_apply, zero_add] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hF0)
  have h2 : (Normal.axis i).reflect (x i) (LatticeMaximalCorrelation.shift (x + step k) G -
      LatticeMaximalCorrelation.shift x G) =
      LatticeMaximalCorrelation.shift (x + Pi.single i (-x i) +
        (if k = i then -step k else step k)) G -
      LatticeMaximalCorrelation.shift (x + Pi.single i (-x i)) G := by
    rw [← mirror_self, ← mirror_step, ← site_reflect hG0, ← site_reflect hG0]
    rfl
  rw [Normal.reflectedCov, h2, covariance_sub_left (hs _) (hs _) ((hs _).sub (hs _)),
    covariance_sub_right (hs _) (hs _) (hs _), covariance_sub_right (hs _) (hs _) (hs _)]
  simp only [lag_shift hμ hG.memLp hG.memLp]
  set z : Site := Pi.single i (-x i)
  by_cases hk : k = i
  · rw [ite_eq_left hk]
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (hD (z - step k) (.inr rfl)))
    rw [show x + z + -step k - (x + step k) = z - step k - step k by abel,
      show x + z - (x + step k) = z - step k by abel, show x + z + -step k - x = z - step k by abel,
      show x + z - x = z by abel, sub_add_cancel]
    ring
  · rw [ite_eq_right hk]
    refine le_trans (le_of_eq ?_) ((neg_le_abs _).trans (hD z (.inl rfl)))
    rw [show x + z + step k - (x + step k) = z by abel,
      show x + z - (x + step k) = z - step k by abel, show x + z + step k - x = z + step k by abel,
      show x + z - x = z by abel]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near
end
