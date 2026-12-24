module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Weight
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Turn

/-! Uniform bounds of the bond weights of a smooth angle, and one bound of all
exponential moments of the current with such weights, continuity/orbit-score.md,
section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory
open PhaseDiagram (LatticeBond)
open PhaseDiagram.Infrared (Generator difference)
open Joint (bondWeight slope sampleNorm angle bondSum)
open Markov (level lower)
open CenterPlane (observed)
open QuantumFieldTheory.SpinField.OrderedPhase (Scale sampleConstant sampleConstant_pos)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β K : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {r : Scale} {b g : RealTest} {P : Finset LatticeBond}

/-- Uniform bounds of the bond weights of a smooth angle at one scale. -/
structure IsTame (r : Scale) (b : RealTest) (K : ℝ) : Prop where
  single : ∀ p, |bondWeight r (slope r b) p| ≤ K * tick r
  small : K * tick r ≤ 1
  square : ∀ P : Finset LatticeBond, ∑ p ∈ P, bondWeight r (slope r b) p ^ 2 ≤ K
  total : ∀ P : Finset LatticeBond, tick r * ∑ p ∈ P, |bondWeight r (slope r b) p| ≤ K

theorem eventually_tame (b : RealTest) : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K, K₀ ≤ K →
    ∀ᶠ r in atTop, IsTame r b K := by
  obtain ⟨L, hL, h⟩ := exists_slope_bound b
  have hs := sampleConstant_pos
  refine ⟨L + 17 * sampleConstant * L + 17 * sampleConstant * L ^ 2, by positivity, fun K hK => ?_⟩
  have h1 : 0 ≤ 17 * sampleConstant * L := by positivity
  have h2 : 0 ≤ 17 * sampleConstant * L ^ 2 := by positivity
  have ht := (tendsto_tick.const_mul K).eventually
    (eventually_le_nhds (show K * 0 < 1 by rw [mul_zero]; exact one_pos))
  filter_upwards [h, ht, eventually_ge_atTop (⟨1, one_pos⟩ : Scale)] with r hr h3 h4
  have h0 (i : Fin 3) : 0 ≤ sampleNorm (slope r b i) := apply_nonneg _ _
  refine ⟨fun p => (abs_weight_le r _ p).trans ?_, h3, fun P => (sum_sq_weight_le h4 _ P).trans ?_,
    fun P => (sum_abs_weight_le h4 _ P).trans ?_⟩
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (tick_pos r).le
  · have h5 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) fun i _ => h0 i
    have h6 := h5.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => h0 i) hr 2)
    linarith [mul_le_mul_of_nonneg_left h6 (show 0 ≤ 17 * sampleConstant by positivity)]
  · linarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 17 * sampleConstant by positivity)]

/-- One bound of all exponential moments for bounded weights. If the order is too large for
the Gaussian estimate, the trivial bound of the sum has the same form. -/
theorem exists_exp_moment (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T) (hK : 0 < K) :
    ∃ M : ℝ → ℝ, ∀ (θ : ℝ) (P : Finset LatticeBond) (w : LatticeBond → ℝ), 0 < θ →
      (∀ p, |w p| ≤ K * θ) → ∑ p ∈ P, w p ^ 2 ≤ K → θ * ∑ p ∈ P, |w p| ≤ K → ∀ s, 0 ≤ s →
        ∫ σ, Real.exp (s * |bondSum β T P w σ|) ∂ν.toMeasure ≤ M s := by
  obtain ⟨C, δ, hC, hδ, H⟩ := Joint.exists_current_exponential_bound hβ hν hT
  refine ⟨fun s => 2 * Real.exp (C * (s ^ 2 * K)) + Real.exp (β * ‖T‖ * (K * (K * s ^ 2 / δ))),
    fun θ P w hθ h1 h2 h3 s hs => ?_⟩
  have hc : Continuous fun σ => bondSum β T P w σ := Joint.continuous_bondSum P w
  have hi {F : SpinConfiguration N → ℝ} (hF : Continuous F) : Integrable F ν.toMeasure :=
    Turn.integrable_continuous hF
  by_cases h : s * (K * θ) ≤ δ
  · have hb (t : ℝ) (ht : |t| = s) : ∫ σ, Real.exp (t * bondSum β T P w σ) ∂ν.toMeasure ≤
        Real.exp (C * (s ^ 2 * K)) := by
      have h4 := H P (fun p => t * w p) fun p _ => by
        rw [abs_mul, ht]
        exact (mul_le_mul_of_nonneg_left (h1 p) hs).trans h
      simp only [mul_assoc, ← Finset.mul_sum, mul_pow, ← sq_abs t, ht] at h4
      refine h4.trans (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg s)) hC.le
    have h5 : ∫ σ, Real.exp (s * |bondSum β T P w σ|) ∂ν.toMeasure ≤
        ∫ σ, (Real.exp (s * bondSum β T P w σ) + Real.exp (-s * bondSum β T P w σ)) ∂ν.toMeasure := by
      refine integral_mono (hi (by fun_prop)) (hi (by fun_prop)) fun σ => ?_
      rcases abs_cases (bondSum β T P w σ) with h6 | h6
      · simp only [h6.1]
        exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · simp only [h6.1, mul_neg, neg_mul]
        exact le_add_of_nonneg_left (Real.exp_nonneg _)
    rw [integral_add (hi (by fun_prop)) (hi (by fun_prop))] at h5
    have h6 := hb s (abs_of_nonneg hs)
    have h7 := hb (-s) (by rw [abs_neg, abs_of_nonneg hs])
    linarith [Real.exp_nonneg (β * ‖T‖ * (K * (K * s ^ 2 / δ)))]
  · have h4 (σ : SpinConfiguration N) : |bondSum β T P w σ| ≤ β * ‖T‖ * ∑ p ∈ P, |w p| := by
      rw [bondSum, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [abs_mul, mul_comm]
      have h5 := Joint.abs_current_le (β := β) (T := T) p.2 p.1 σ
      rw [abs_of_pos hβ] at h5
      exact mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
    have h5 : s * ∑ p ∈ P, |w p| ≤ K * (K * s ^ 2 / δ) := by
      have h6 : ∑ p ∈ P, |w p| ≤ K / θ := (le_div_iff₀ hθ).mpr (by rwa [mul_comm])
      have h7 : s ≤ K * s ^ 2 * θ / δ := by
        rw [le_div_iff₀ hδ]
        nlinarith [mul_le_mul_of_nonneg_left (not_le.mp h).le hs]
      calc s * ∑ p ∈ P, |w p| ≤ (K * s ^ 2 * θ / δ) * (K / θ) :=
            mul_le_mul h7 h6 (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hs.trans h7)
        _ = _ := by field_simp
    have h6 : ∫ σ, Real.exp (s * |bondSum β T P w σ|) ∂ν.toMeasure ≤
        ∫ _, Real.exp (β * ‖T‖ * (K * (K * s ^ 2 / δ))) ∂ν.toMeasure := by
      refine integral_mono (hi (by fun_prop)) (integrable_const _) fun σ => Real.exp_le_exp.mpr ?_
      have h7 := mul_le_mul_of_nonneg_left (h4 σ) hs
      have h8 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hβ.le (norm_nonneg T))
      linarith
    rw [integral_const, probReal_univ, one_smul] at h6
    linarith [Real.exp_nonneg (C * (s ^ 2 * K))]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
