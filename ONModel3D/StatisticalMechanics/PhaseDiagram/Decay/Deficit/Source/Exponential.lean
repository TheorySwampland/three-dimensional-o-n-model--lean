module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Angular
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Riccati
import Mathlib.Probability.Moments.MGFAnalytic

/-! The exponential moment of minus a weighted sum of the amplitudes at the scale of its
standard deviation, cascade/tilt.md (1) and cascade/plane.md (1) without a tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {S : Finset Site} {v : Site → ℝ} {c t K : ℝ}

/-- The moments of the exponential weight. -/
def heatMoment (ν : ProbabilityMeasure (SpinConfiguration N)) (S : Finset Site) (v : Site → ℝ)
    (c : ℝ) (i j : Fin N) (m : ℕ) (t : ℝ) : ℝ :=
  ∫ σ, level S v c i j σ ^ m * heat S v c t i j σ ∂ν.toMeasure

theorem heatMoment_deriv (m : ℕ) (t : ℝ) :
    HasDerivAt (heatMoment ν S v c i j m) (heatMoment ν S v c i j (m+1) t) t := by
  refine ProbabilityTheory.hasDerivAt_integral_pow_mul_exp_real ?_ m
  have : ProbabilityTheory.integrableExpSet (level S v c i j) ν.toMeasure = Set.univ := by
    refine Set.eq_univ_of_forall fun s => ?_
    exact integrable ν (by fun_prop)
  rw [this, interior_univ]
  exact Set.mem_univ t

theorem heatMoment_zero (t : ℝ) :
    heatMoment ν S v c i j 0 t = ∫ σ, heat S v c t i j σ ∂ν.toMeasure := by
  simp only [heatMoment, pow_zero, one_mul]

theorem heatMoment_pos (t : ℝ) : 0 < heatMoment ν S v c i j 0 t := by
  rw [heatMoment_zero]
  exact integral_exp_pos (integrable ν (continuous_heat S v c t i j))

/-- The square of an integral of a product. -/
theorem product_le {F G W : SpinConfiguration N → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hW : Continuous W) (hW₀ : ∀ σ, 0 ≤ W σ) :
    ∫ σ, F σ * G σ * W σ ∂ν.toMeasure ≤
      √((∫ σ, F σ ^ 2 * W σ ∂ν.toMeasure) * ∫ σ, G σ ^ 2 * W σ ∂ν.toMeasure) := by
  set a := ∫ σ, F σ ^ 2 * W σ ∂ν.toMeasure with ha
  set b := ∫ σ, G σ ^ 2 * W σ ∂ν.toMeasure with hb
  set p := ∫ σ, F σ * G σ * W σ ∂ν.toMeasure with hp
  have h (s : ℝ) : 0 ≤ a * (s * s) + 2 * p * s + b := by
    have h1 : 0 ≤ ∫ σ, (s * F σ + G σ) ^ 2 * W σ ∂ν.toMeasure :=
      integral_nonneg fun σ => mul_nonneg (sq_nonneg _) (hW₀ σ)
    have h2 (σ : SpinConfiguration N) : (s * F σ + G σ) ^ 2 * W σ =
        ((s * s) * (F σ ^ 2 * W σ) + (2 * s) * (F σ * G σ * W σ)) + G σ ^ 2 * W σ := by ring
    simp only [h2] at h1
    rw [mean_add (F := fun σ => (s * s) * (F σ ^ 2 * W σ) + (2 * s) * (F σ * G σ * W σ))
      (by fun_prop) (by fun_prop), mean_add (F := fun σ => (s * s) * (F σ ^ 2 * W σ))
      (by fun_prop) (by fun_prop), integral_const_mul, integral_const_mul] at h1
    linarith
  have h3 := discrim_le_zero h
  rw [discrim] at h3
  refine Real.le_sqrt_of_sq_le ?_
  linarith

/-- The moments are controlled at the scale of the second harmonic. -/
theorem heat_paid (h : Setting β ν i j) (S : Finset Site) {v : Site → ℝ} (hv : ∀ x, 0 ≤ v x)
    (hK : 0 < K) (hK' : ∫ σ, gapSquare S v i j σ ∂ν.toMeasure ≤ K) :
    Paid (heatMoment ν S v (2 * (∑ x ∈ S, v x) / N) i j 0)
      (heatMoment ν S v (2 * (∑ x ∈ S, v x) / N) i j 1)
      (heatMoment ν S v (2 * (∑ x ∈ S, v x) / N) i j 2) √K := by
  have hs := spinSymmetric_of_isotropic h.state.isotropic
  obtain ⟨ρ, cρ, hρ, hrow⟩ := exists_row hs h.lower h.upper h.ne S v
  set c := 2 * (∑ x ∈ S, v x) / N with hc
  refine ⟨Real.sqrt_pos.mpr hK, heatMoment_pos, by simp [heatMoment, heat],
    heatMoment_deriv 0, heatMoment_deriv 1, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hrow t ht
  let J (σ : SpinConfiguration N) : ℝ := √(gapSquare S v i j σ)
  have cJ : Continuous J := (continuous_gapSquare S v i j).sqrt
  have cW := continuous_heat S v c t i j
  set Φ := heatMoment ν S v c i j 0 t with hΦ
  set m := heatMoment ν S v c i j 1 t with hm
  set n := heatMoment ν S v c i j 2 t with hn
  have hΦ₀ : 0 < Φ := heatMoment_pos t
  let r₁ := ∫ σ, ρ σ * heat S v c t i j σ ∂ν.toMeasure
  let r₂ := ∫ σ, ρ σ ^ 2 * heat S v c t i j σ ∂ν.toMeasure
  let q := ∫ σ, gapSquare S v i j σ * heat S v c t i j σ ∂ν.toMeasure
  let p := ∫ σ, J σ * ρ σ * heat S v c t i j σ ∂ν.toMeasure
  have hr₁ : 0 ≤ r₁ := integral_nonneg fun σ => mul_nonneg (hρ σ) (heat_pos σ).le
  have hr₂ : 0 ≤ r₂ := integral_nonneg fun σ => mul_nonneg (sq_nonneg _) (heat_pos σ).le
  have hq₀ : 0 ≤ q := integral_nonneg fun σ => mul_nonneg (gapSquare_nonneg σ) (heat_pos σ).le
  have hn₀ : 0 ≤ n := integral_nonneg fun σ => mul_nonneg (sq_nonneg _) (heat_pos σ).le
  have hq : q ≤ K * Φ := by
    refine (gap_tilt h S hv c ht).trans ?_
    rw [← heatMoment_zero]
    exact mul_le_mul_of_nonneg_right hK' hΦ₀.le
  have e1 : N * m = 2 * t * r₁ := by
    have e (σ : SpinConfiguration N) : (N * level S v c i j σ - 2 * t * ρ σ) * heat S v c t i j σ =
        N * (level S v c i j σ ^ 1 * heat S v c t i j σ) +
          (-(2 * t)) * (ρ σ * heat S v c t i j σ) := by ring
    simp only [e] at h1
    rw [mean_add (by fun_prop) (by fun_prop), integral_const_mul, integral_const_mul] at h1
    change (N:ℝ) * m + -(2 * t) * r₁ = 0 at h1
    linarith
  have e2 : 2 * r₁ ≤ q + t * p := by
    have e (σ : SpinConfiguration N) : (gapSquare S v i j σ + t * (√(gapSquare S v i j σ) * ρ σ) -
        2 * ρ σ) * heat S v c t i j σ = (gapSquare S v i j σ * heat S v c t i j σ +
          t * (J σ * ρ σ * heat S v c t i j σ)) + (-2) * (ρ σ * heat S v c t i j σ) := by
      simp only [J]
      ring
    simp only [e] at h2
    rw [mean_add (F := fun σ => gapSquare S v i j σ * heat S v c t i j σ +
      t * (J σ * ρ σ * heat S v c t i j σ)) (by fun_prop) (by fun_prop),
      mean_add (by fun_prop) (by fun_prop), integral_const_mul, integral_const_mul] at h2
    change 0 ≤ q + t * p + -2 * r₁ at h2
    linarith
  have e3 : t ^ 2 * r₂ ≤ 8 * n + q / 4 := by
    have e (σ : SpinConfiguration N) : (8 * level S v c i j σ ^ 2 + gapSquare S v i j σ / 4 -
        t ^ 2 * ρ σ ^ 2) * heat S v c t i j σ = (8 * (level S v c i j σ ^ 2 * heat S v c t i j σ) +
          (1/4) * (gapSquare S v i j σ * heat S v c t i j σ)) +
            (-t ^ 2) * (ρ σ ^ 2 * heat S v c t i j σ) := by ring
    simp only [e] at h3
    rw [mean_add (F := fun σ => 8 * (level S v c i j σ ^ 2 * heat S v c t i j σ) +
      (1/4) * (gapSquare S v i j σ * heat S v c t i j σ)) (by fun_prop) (by fun_prop),
      mean_add (by fun_prop) (by fun_prop), integral_const_mul, integral_const_mul,
      integral_const_mul] at h3
    change 0 ≤ 8 * n + 1/4 * q + -t ^ 2 * r₂ at h3
    linarith
  have e4 : p ≤ √(q * r₂) := by
    have := product_le (ν := ν) cJ cρ cW fun σ => (heat_pos σ).le
    simpa only [J, Real.sq_sqrt (gapSquare_nonneg _)] using this
  have e5 : t * p ≤ √K * √(Φ * (8 * n + K / 4 * Φ)) := by
    calc t * p ≤ t * √(q * r₂) := mul_le_mul_of_nonneg_left e4 ht
      _ = √(q * (t ^ 2 * r₂)) := by
        rw [show q * (t ^ 2 * r₂) = t ^ 2 * (q * r₂) by ring, Real.sqrt_mul (sq_nonneg t),
          Real.sqrt_sq ht]
      _ ≤ √(K * (Φ * (8 * n + K / 4 * Φ))) := by
        refine Real.sqrt_le_sqrt ?_
        rw [show K * (Φ * (8 * n + K / 4 * Φ)) = K * Φ * (8 * n + K / 4 * Φ) by ring]
        exact mul_le_mul hq (e3.trans (by linarith)) (mul_nonneg (sq_nonneg t) hr₂) (by positivity)
      _ = _ := Real.sqrt_mul hK.le _
  have hN : (3:ℝ) ≤ N := by exact_mod_cast h.lower
  have hm₀ : 0 ≤ m := by
    have : 0 ≤ (N:ℝ) * m := by rw [e1]; positivity
    exact nonneg_of_mul_nonneg_right this (by linarith)
  rw [Real.sq_sqrt hK.le]
  calc 3 * m ≤ N * m := mul_le_mul_of_nonneg_right hN hm₀
    _ = t * (2 * r₁) := by rw [e1]; ring
    _ ≤ t * (K * Φ + √K * √(Φ * (8 * n + K / 4 * Φ))) :=
      mul_le_mul_of_nonneg_left (e2.trans (add_le_add hq e5)) ht

/-- The exponential moment of the level of a plane. -/
theorem heat_le (h : Setting β ν i j) (S : Finset Site) {v : Site → ℝ} (hv : ∀ x, 0 ≤ v x)
    (hK : 0 < K) (hK' : ∫ σ, gapSquare S v i j σ ∂ν.toMeasure ≤ K) (ht : 0 ≤ t)
    (ht' : t ≤ 1 / (8 * √K)) :
    ∫ σ, heat S v (2 * (∑ x ∈ S, v x) / N) t i j σ ∂ν.toMeasure ≤ 2 := by
  have h1 := (heat_paid h S hv hK hK').mass_le ht ht'
  rw [heatMoment_zero] at h1
  refine h1.trans ?_
  have hr : 0 < √K := Real.sqrt_pos.mpr hK
  have h2 : √K * t ≤ 1 / 8 := by
    calc √K * t ≤ √K * (1 / (8 * √K)) := mul_le_mul_of_nonneg_left ht' hr.le
      _ = 1 / 8 := by field_simp
  have h3 := Real.exp_bound_div_one_sub_of_interval (x := 1/8) (by norm_num) (by norm_num)
  exact (Real.exp_le_exp.mpr h2).trans (h3.trans (by norm_num))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
