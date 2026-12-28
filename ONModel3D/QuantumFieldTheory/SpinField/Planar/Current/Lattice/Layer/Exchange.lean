module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Cauchy

/-!
# The covariance bound for two exponentials

Use the logarithmic identity and split every tilted covariance by the
arithmetic mean inequality. The tilted covariance appears with its own
partition function as a weight, so it can be averaged later.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Cumulant

open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
  {H K : Ω → ℝ} (hH : Tame H) (hK : Tame K)

theorem sub_le_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |a - b| ≤ max a b * |Real.log a - Real.log b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, max_comm, abs_sub_comm (Real.log a)]
    exact this hb ha (le_of_not_ge hab)
  have hl := Real.log_le_log hb hab
  rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg (sub_nonneg.mpr hl), max_eq_left hab]
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h ha.le
  have : a * (b / a - 1) = b - a := by field_simp
  rw [this] at h'
  linarith

include hH hK

/-- The tilted covariance with the inverse partition function. -/
theorem tiltedCov_le {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    |tiltedCov ρ H K u v| ≤
      2 * moment ρ H K ^ 5 * value ρ H K (fun _ => 1) u v := by
  let B := moment ρ H K
  let m := value ρ H K (fun _ => 1) u v
  have hB : 1 ≤ B := one_le_moment ρ hH hK
  have hm : 0 < m := value_pos ρ hH hK u v
  have hg : 1 ≤ B * m := value_ge ρ hH hK hu hv
  have he (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hx := value_le ρ hH hK (F := fun ω => H ω * K ω) (fun ω => by
    rw [abs_mul, Real.exp_add]
    exact mul_le_mul (he _) (he _) (abs_nonneg _) (Real.exp_pos _).le) hu hv
  have hh := value_le ρ hH hK (F := H) (fun ω => (he _).trans
    (Real.exp_le_exp.mpr (le_add_of_nonneg_right (abs_nonneg _)))) hu hv
  have hk := value_le ρ hH hK (F := K) (fun ω => (he _).trans
    (Real.exp_le_exp.mpr (le_add_of_nonneg_left (abs_nonneg _)))) hu hv
  have hd {x : ℝ} (h : |x| ≤ B) : |x / m| ≤ B ^ 2 := by
    rw [abs_div, abs_of_pos hm, div_le_iff₀ hm]
    nlinarith
  have hs : |tiltedCov ρ H K u v| ≤ B ^ 2 + B ^ 2 * B ^ 2 := by
    refine (abs_sub _ _).trans (add_le_add (hd hx) ?_)
    rw [abs_mul]
    exact mul_le_mul (hd hh) (hd hk) (abs_nonneg _) (by positivity)
  refine hs.trans ?_
  have h₁ : B ^ 2 ≤ B ^ 4 := pow_le_pow_right₀ hB (by norm_num)
  have h₂ : B ^ 4 ≤ B ^ 4 * (B * m) := le_mul_of_one_le_right (by positivity) hg
  change _ ≤ 2 * B ^ 5 * m
  nlinarith

/-- The covariance of the exponentials, with a free parameter. -/
theorem exp_covariance {s : ℝ} (hs : 0 < s) :
    |(∫ ω, Real.exp (H ω) * Real.exp (K ω) ∂ρ) -
        (∫ ω, Real.exp (H ω) ∂ρ) * ∫ ω, Real.exp (K ω) ∂ρ| ≤
      s * moment ρ H K ^ 9 + 1 / (2 * s) *
        ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
          value ρ H K (fun _ => 1) u v * |tiltedCov ρ H K u v| := by
  let B := moment ρ H K
  let m := value ρ H K fun _ => 1
  have h1 : Tame fun _ : Ω => (1 : ℝ) := ⟨measurable_const, 1, fun _ => by simp⟩
  have hB : 1 ≤ B := one_le_moment ρ hH hK
  have hm (u v : ℝ) : 0 < m u v := value_pos ρ hH hK u v
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hb {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) : m u v ≤ B :=
    (le_abs_self _).trans (value_le ρ hH hK (F := fun _ => 1) (fun ω => by
      rw [abs_one]
      exact Real.one_le_exp (by positivity)) hu hv)
  have e₁ : (∫ ω, Real.exp (H ω) * Real.exp (K ω) ∂ρ) = m 1 1 :=
    integral_congr_ae (.of_forall fun ω => by simp [Real.exp_add])
  have e₂ : (∫ ω, Real.exp (H ω) ∂ρ) = m 1 0 := integral_congr_ae (.of_forall fun ω => by simp)
  have e₃ : (∫ ω, Real.exp (K ω) ∂ρ) = m 0 1 := integral_congr_ae (.of_forall fun ω => by simp)
  have e₄ : m 0 0 = 1 := by simp [m, value]
  have hl := log_eq ρ hH hK
  change Real.log (m 1 1) - Real.log (m 1 0) - Real.log (m 0 1) + Real.log (m 0 0) = _ at hl
  rw [e₄, Real.log_one, add_zero] at hl
  rw [e₁, e₂, e₃]
  have hx := sub_le_log (hm 1 1) (mul_pos (hm 1 0) (hm 0 1))
  rw [Real.log_mul (hm 1 0).ne' (hm 0 1).ne', ← sub_sub, hl] at hx
  have hM : max (m 1 1) (m 1 0 * m 0 1) ≤ B ^ 2 := by
    refine max_le ((hb h₁ h₁).trans ?_) ?_
    · nlinarith
    · rw [pow_two]
      exact mul_le_mul (hb h₁ h₀) (hb h₀ h₁) (hm 0 1).le (by positivity)
  refine hx.trans ((mul_le_mul_of_nonneg_right hM (abs_nonneg _)).trans ?_)
  have hT := tiltedCov_cont ρ hH hK
  have hi : Continuous fun p : ℝ × ℝ => m p.1 p.2 * |tiltedCov ρ H K p.1 p.2| :=
    (value_cont ρ hH hK h1).mul hT.abs
  have hr {F : ℝ × ℝ → ℝ} (hF : Continuous F) : Continuous fun u => ∫ v in (0 : ℝ)..1, F (u, v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u v => F (u, v)) hF 0 1
  have ha : |∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, tiltedCov ρ H K u v| ≤
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, |tiltedCov ρ H K u v| := by
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one ((hr hT).abs.intervalIntegrable 0 1)
      ((hr hT.abs).intervalIntegrable 0 1) fun u _ => ?_
    exact intervalIntegral.abs_integral_le_integral_abs zero_le_one
  refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_
  have hp {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
      B ^ 2 * |tiltedCov ρ H K u v| ≤
        s * B ^ 9 + 1 / (2 * s) * (m u v * |tiltedCov ρ H K u v|) := by
    let c := |tiltedCov ρ H K u v|
    have hc : 0 ≤ c := abs_nonneg _
    have ht : c ≤ 2 * B ^ 5 * m u v := tiltedCov_le ρ hH hK hu hv
    have hq : 0 ≤ (B ^ 2 * s - m u v) ^ 2 := sq_nonneg _
    have hn := hm u v
    have hw : c * (B ^ 2 * s * (2 * m u v)) ≤ c * (B ^ 4 * s ^ 2 + m u v ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hc
    have hw' : c * (B ^ 4 * s ^ 2) ≤ 2 * B ^ 5 * m u v * (B ^ 4 * s ^ 2) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    have hz : (B ^ 2 * c) * (2 * s * m u v) ≤
        (s * B ^ 9 + 1 / (2 * s) * (m u v * c)) * (2 * s * m u v) := by
      have : (s * B ^ 9 + 1 / (2 * s) * (m u v * c)) * (2 * s * m u v) =
          2 * B ^ 5 * m u v * (B ^ 4 * s ^ 2) + c * m u v ^ 2 := by
        field_simp
      rw [this]
      nlinarith
    exact le_of_mul_le_mul_right hz (by positivity)
  have hq {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
      B ^ 2 * (∫ v in (0 : ℝ)..1, |tiltedCov ρ H K u v|) ≤
        s * B ^ 9 + 1 / (2 * s) * ∫ v in (0 : ℝ)..1, m u v * |tiltedCov ρ H K u v| := by
    have hj {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
        IntervalIntegrable (fun v => F (u, v)) volume 0 1 :=
      (hF.comp (by fun_prop : Continuous fun v : ℝ => (u, v))).intervalIntegrable 0 1
    have hc : IntervalIntegrable (fun _ : ℝ => s * B ^ 9) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    have h := intervalIntegral.integral_mono_on zero_le_one ((hj hT.abs).const_mul (B ^ 2))
      (hc.add ((hj hi).const_mul (1 / (2 * s)))) fun v hv => hp hu hv
    rwa [intervalIntegral.integral_add hc ((hj hi).const_mul _),
      intervalIntegral.integral_const, sub_zero, one_smul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  have hc : IntervalIntegrable (fun _ : ℝ => s * B ^ 9) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have h := intervalIntegral.integral_mono_on zero_le_one
    (((hr hT.abs).intervalIntegrable 0 1).const_mul (B ^ 2))
    (hc.add (((hr hi).intervalIntegrable 0 1).const_mul (1 / (2 * s)))) fun u hu => hq hu
  rwa [intervalIntegral.integral_add hc (((hr hi).intervalIntegrable 0 1).const_mul _),
    intervalIntegral.integral_const, sub_zero, one_smul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Cumulant
end
