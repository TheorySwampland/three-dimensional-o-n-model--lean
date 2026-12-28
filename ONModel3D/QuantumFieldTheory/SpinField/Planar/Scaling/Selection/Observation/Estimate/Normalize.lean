module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Normalize.Velocity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integrating the finite velocity recovers increments of the
original observable. The error is uniform in the length of the time
interval and depends only on a lower bound for its left endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Normalize

open Critical NonGaussian MeasureTheory Filter Set
open Speed (spacing error)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {ξ σ μ R : ℝ}

private theorem integrable (hξ : 0 < ξ) (hσ : 0 < σ) :
    IntegrableOn (fun t => error ξ t ^ σ) (Ioi 0) := by
  simpa only [Real.rpow_zero, one_mul, error, ← Real.exp_mul, neg_mul, mul_comm σ] using
    integrableOn_rpow_mul_exp_neg_mul_rpow neg_one_lt_zero hξ hσ

private theorem split (hξ : 0 < ξ) (hσ : 0 < σ) {T t : ℝ} (hT : 0 ≤ T) (ht : T ≤ t) :
    error ξ t ^ σ ≤ error ξ T ^ (σ / 2) * error ξ t ^ (σ / 2) := by
  have h := Real.rpow_le_rpow (Speed.error_pos ξ t).le
    (Speed.error_antitone hξ hT (hT.trans ht) ht) (half_pos hσ).le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h
    (Real.rpow_pos_of_pos (Speed.error_pos ξ t) (σ / 2)).le)
  rw [← Real.rpow_add (Speed.error_pos ξ t), add_halves]

private theorem increment {G f : ℝ → ℝ} {C K : ℝ} (hξ : 0 < ξ) (hσ : 0 < σ)
    (hC : 0 ≤ C) (hm : Measurable f)
    (h : ∀ᶠ t in atTop, DifferentiableAt ℝ G t ∧ |deriv G t| ≤ K ∧
      |deriv G t - f t| ≤ C * error ξ t ^ σ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T in atTop, ∀ u v : ℝ, T ≤ u → u ≤ v →
      IntegrableOn f (Ioc u v) ∧ |G v - G u - ∫ t in Ioc u v, f t| ≤ D * error ξ T ^ (σ / 2) := by
  let r := fun t => error ξ t ^ (σ / 2)
  have hn (t) : 0 ≤ r t := (Real.rpow_pos_of_pos (Speed.error_pos ξ t) _).le
  have hi : IntegrableOn r (Ioi 0) := integrable hξ (half_pos hσ)
  refine ⟨C * ∫ t in Ioi 0, r t, mul_nonneg hC (integral_nonneg hn), ?_⟩
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop t₀, eventually_ge_atTop (0 : ℝ)] with T hT hT' u v hu hv
  have hs : Ioc u v ⊆ Ioi (0 : ℝ) := fun _ ht => (hT'.trans hu).trans_lt ht.1
  have hd : IntegrableOn (deriv G) (Ioc u v) :=
    IntegrableOn.of_bound measure_Ioc_lt_top (measurable_deriv G).aestronglyMeasurable K
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
        (Real.norm_eq_abs _).trans_le (ht₀ t ((hT.trans hu).trans ht.1.le)).2.1)
  have ha : IntervalIntegrable (deriv G) volume u v :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hv).mpr hd
  have hg : (∫ t in u..v, deriv G t) = G v - G u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht =>
      (ht₀ t ((hT.trans hu).trans ((uIcc_of_le hv ▸ ht : t ∈ Icc u v).1))).1.hasDerivAt) ha
  rw [intervalIntegral.integral_of_le hv] at hg
  have hk : 0 ≤ C * r T := mul_nonneg hC (hn _)
  have he (t : ℝ) (ht : t ∈ Ioc u v) : ‖deriv G t - f t‖ ≤ C * r T * r t := by
    rw [Real.norm_eq_abs, mul_assoc]
    exact (ht₀ t ((hT.trans hu).trans ht.1.le)).2.2.trans
      (mul_le_mul_of_nonneg_left (split hξ hσ hT' (hu.trans ht.1.le)) hC)
  have hy := Integrable.const_mul (hi.mono_set hs) (C * r T)
  have hx : IntegrableOn (fun t => deriv G t - f t) (Ioc u v) :=
    Integrable.mono' hy ((measurable_deriv G).sub hm).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc he)
  have hf : IntegrableOn f (Ioc u v) := by
    simpa only [Pi.sub_def, sub_sub_cancel] using hd.sub hx
  refine ⟨hf, ?_⟩
  rw [← hg, ← integral_sub hd hf, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hx.norm hy
    measurableSet_Ioc he).trans ?_)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (setIntegral_mono_set hi (ae_of_all _ hn)
    (ae_of_all _ hs)) hk).trans_eq (by unfold r; ring)

theorem integral (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (i : Separate.Test) (hμ : 0 < μ) (hR : 1 ≤ R)
    (hcharge : ∀ᶠ j : ℕ in atTop, Charge.Regular (Charge.mass ν) μ R (2 ^ j))
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T in atTop, ∀ u v : ℝ, T ≤ u → u ≤ v →
      IntegrableOn (slope ν p i ξ σ) (Ioc u v) ∧
      |Separate.read i (law ν S (probeUnit ν S p) (spacing v)) -
        Separate.read i (law ν S (probeUnit ν S p) (spacing u)) -
        ∫ t in Ioc u v, slope ν p i ξ σ t| ≤ D * error ξ T ^ (σ / 2) := by
  obtain ⟨D, hD, hd⟩ := approximation hν hS hp i hμ hR hcharge hξ hξ₁ hσ
  obtain ⟨K, _, hk⟩ := bounded hν hS hp i
  refine increment (G := fun s => Separate.read i (law ν S (probeUnit ν S p) (spacing s)))
    (K := K) hξ hσ hD (measurable_slope ν p i ξ σ) ?_
  filter_upwards [eventually_hasDerivAt hν hS hp, hk, hd] with t ht hb he
  exact ⟨(ht i).differentiableAt, hb, he⟩

/-! A single normalization along a sequence of observation times
works uniformly on the entire future from half of each time onward.
In particular the same divisor can be kept under bounded offsets. -/

open scoped Topology

variable {t A : ℕ → ℝ}

private theorem half_error (hξ : 0 < ξ) (hσ : 0 < σ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : x / 2 ≤ y) :
    error ξ y ^ σ ≤ error ξ x ^ (((1 : ℝ) / 2) ^ ξ * σ) := by
  refine (Real.rpow_le_rpow (Speed.error_pos ξ y).le (Speed.error_antitone hξ
    (div_nonneg hx zero_le_two) ((div_nonneg hx zero_le_two).trans hy) hy) hσ.le).trans_eq ?_
  rw [error, error, ← Real.exp_mul, ← Real.exp_mul,
    show x / 2 = x * (1 / 2) by ring, Real.mul_rpow hx (by norm_num)]
  congr 1
  ring

private theorem negligible {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hξ : 0 < ξ) (hσ : 0 < σ) (ht : Tendsto t atTop atTop)
    (hA : ∀ᶠ j in atTop, 0 < A j)
    (hslow : ∀ r : ℝ, 0 < r → Tendsto (fun j => error ξ (t j) ^ r / A j) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∀ u ≥ t j / 2, C * error ξ u ^ σ / A j < ε := by
  have hn := (hslow _ (mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) ξ)
    hσ)).const_mul C
  rw [mul_zero] at hn
  filter_upwards [ht.eventually_ge_atTop 0, hA, hn.eventually_lt_const hε] with j hj ha he u hu
  rw [mul_div_assoc]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (half_error hξ hσ hj hu) ha.le) hC) he

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (i : Separate.Test) (hμ : 0 < μ) (hR : 1 ≤ R)
    (hcharge : ∀ᶠ j : ℕ in atTop, Charge.Regular (Charge.mass ν) μ R (2 ^ j))
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) (ht : Tendsto t atTop atTop)
    (hA : ∀ᶠ j in atTop, 0 < A j)
    (hslow : ∀ r : ℝ, 0 < r → Tendsto (fun j => error ξ (t j) ^ r / A j) atTop (𝓝 0))

include hν hS hp hμ hR hcharge hξ hξ₁ hσ ht hA hslow

theorem uniform {ε : ℝ} (hε : 0 < ε) :
    let G := fun s => Separate.read i (law ν S (probeUnit ν S p) (spacing s))
    ∀ᶠ j in atTop, ∀ u ≥ t j / 2,
      |deriv G u / A j - slope ν p i ξ σ u / A j| < ε ∧
      ∀ v ≥ u, |(G v - G u) / A j - (∫ s in Ioc u v, slope ν p i ξ σ s) / A j| < ε := by
  obtain ⟨C, hC, hc⟩ := approximation hν hS hp i hμ hR hcharge hξ hξ₁ hσ
  obtain ⟨D, hD, hd⟩ := integral hν hS hp i hμ hR hcharge hξ hξ₁ hσ
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hc.and hd)
  filter_upwards [ht.eventually_ge_atTop (2 * T), hA, negligible hC hε hξ hσ ht hA hslow,
    negligible hD hε hξ (half_pos hσ) ht hA hslow] with j hj ha hc' hd' u hu
  obtain ⟨h₁, h₂⟩ := hT u (by linarith only [hj, hu])
  constructor
  · rw [← sub_div, abs_div, abs_of_pos ha]
    exact (div_le_div_of_nonneg_right h₁ ha.le).trans_lt (hc' u hu)
  intro v hv
  rw [← sub_div, abs_div, abs_of_pos ha]
  exact (div_le_div_of_nonneg_right (h₂ u v le_rfl hv).2 ha.le).trans_lt (hd' u hu)

theorem tendsto_iff {u : ℕ → ℝ} {L y : ℝ} (hu : ∀ᶠ j in atTop, |u j| ≤ L) :
    let G := fun s => Separate.read i (law ν S (probeUnit ν S p) (spacing s))
    Tendsto (fun j => deriv G (t j + u j) / A j) atTop (𝓝 y) ↔
      Tendsto (fun j => slope ν p i ξ σ (t j + u j) / A j) atTop (𝓝 y) := by
  intro G
  let f := fun j => deriv G (t j + u j) / A j
  let g := fun j => slope ν p i ξ σ (t j + u j) / A j
  have hh : Tendsto (fun j => f j - g j) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [ht.eventually_ge_atTop (2 * L), hu,
      uniform hν hS hp i hμ hR hcharge hξ hξ₁ hσ ht hA hslow hε] with j hj hu' he
    rw [Real.dist_eq, sub_zero]
    exact (he (t j + u j) (by linarith only [hj, (abs_le.mp hu').1])).1
  change Tendsto f _ _ ↔ Tendsto g _ _
  constructor
  · intro hf
    simpa only [sub_sub_cancel, sub_zero] using hf.sub hh
  intro hg
  simpa only [sub_add_cancel, zero_add] using hh.add hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Normalize
