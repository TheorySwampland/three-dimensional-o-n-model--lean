module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Weak

/-!
# Moments on the limiting scalar field

For each truncation the error from the even part of the pinning
density vanishes on the weakly convergent row. Removing the truncation
then gives every even moment with the same Schwartz seminorm.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics
open scoped Topology

open OrderedPhase Laplace
open scoped BoundedContinuousFunction ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s q : ℕ → ℕ}
    {μ : FieldLaw 1} {C : ℝ} {f : SpinTest 1}

structure Row (ν : ProbabilityMeasure (SpinConfiguration 2)) (s q : ℕ → ℕ)
    (μ : FieldLaw 1) (C : ℝ) : Prop where
  control : Control ν C
  width : ∀ j, 1 ≤ s j
  positive : ∀ j, 1 ≤ q j
  grows : Tendsto q atTop atTop
  converges : Tendsto (laws ν s q) atTop (𝓝 μ)

private def clip (f : SpinTest 1) (k n : ℕ) : SpinField.Field 1 →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω => min ((ω f)^(2*k)) (n : ℝ)) (by fun_prop) n fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (le_min ((even_two_mul k).pow_nonneg _) (Nat.cast_nonneg _))]
      exact min_le_right _ _

private theorem clip_nonneg (f : SpinTest 1) (k n : ℕ) (ω : SpinField.Field 1) :
    0 ≤ clip f k n ω :=
  le_min ((even_two_mul k).pow_nonneg _) (Nat.cast_nonneg _)

private theorem clip_le (x : ℝ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    min (x^(2*k)) (n : ℝ) ≤ (n+1 : ℝ) * x^2 := by
  rw [pow_mul]
  rcases le_total (x^2) 1 with h | h
  · exact (min_le_left _ _).trans ((pow_le_of_le_one (sq_nonneg _) h
      (by omega : k ≠ 0)).trans (le_mul_of_one_le_left (sq_nonneg _) (by simp)))
  exact (min_le_right _ _).trans ((le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) h))

private theorem Row.clip_bound (r : Row ν s q μ C) (hf : sampleSeminorm 1 f ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (∫ ω, clip f k n ω ∂μ.toMeasure) ≤ 2 * bound C (2*k) := by
  have hq : Tendsto (fun j => (q j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp r.grows
  have hp := tendsto_const_nhds.div_atTop (a := penalty C) hq
  have h := ((hp.const_mul (16 * (n+1 : ℝ))).const_add (bound C (2*k))).const_mul 2
  rw [mul_zero, add_zero] at h
  refine le_of_tendsto_of_tendsto'
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp r.converges (clip f k n)) h fun j => ?_
  exact integral_estimate (r.control.bounds _ (r.width j)) (r.control.turn _ (r.width j))
    (r.positive j) hf (F := fun x => min (x^(2*k)) (n : ℝ)) (k := 2*k)
    (by positivity) ((clip f k n).integrable _) (fun x => by
      rw [(even_two_mul k).pow_abs]; exact min_le_left _ _) (fun x => clip_le x hk n)

theorem Row.even_unit (r : Row ν s q μ C) (hf : sampleSeminorm 1 f ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω => (ω f)^(2*k)) μ.toMeasure ∧
      (∫ ω, (ω f)^(2*k) ∂μ.toMeasure) ≤ 2 * bound C (2*k) := by
  have hh (ω : SpinField.Field 1) :
      ENNReal.ofReal ((ω f)^(2*k)) = ⨆ n, ENNReal.ofReal (clip f k n ω) := by
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n, hn⟩ := exists_nat_ge ((ω f)^(2*k))
    exact le_iSup_of_le n (le_of_eq (congrArg ENNReal.ofReal (min_eq_left hn).symm))
  have hle : ∫⁻ ω, ENNReal.ofReal ((ω f)^(2*k)) ∂μ.toMeasure ≤ ENNReal.ofReal (2 * bound C (2*k)) := by
    simp_rw [hh]
    rw [lintegral_iSup (fun n => (clip f k n).continuous.measurable.ennreal_ofReal)]
    · refine iSup_le fun n => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal ((clip f k n).integrable μ.toMeasure)
        (Eventually.of_forall (clip_nonneg f k n))]
      exact ENNReal.ofReal_le_ofReal (r.clip_bound hf hk n)
    · exact fun n m hnm ω => ENNReal.ofReal_le_ofReal
        (min_le_min_left _ (Nat.cast_le.mpr hnm))
  have hn : ∀ᵐ ω ∂μ.toMeasure, 0 ≤ (ω f)^(2*k) :=
    Eventually.of_forall fun _ => (even_two_mul _).pow_nonneg _
  have hi : Integrable (fun ω => (ω f)^(2*k)) μ.toMeasure :=
    (lintegral_ofReal_ne_top_iff_integrable
      ((continuous_eval_const f).pow _).aestronglyMeasurable hn).mp
        (hle.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hi, (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num) (bound_nonneg _ _))).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hi hn]

theorem Row.even (r : Row ν s q μ C) (f : SpinTest 1) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω => (ω f)^(2*k)) μ.toMeasure ∧
      (∫ ω, (ω f)^(2*k) ∂μ.toMeasure) ≤ 2 * bound C (2*k) * (sampleSeminorm 1 f)^(2*k) := by
  by_cases hf : f = 0
  · simp [hf, show 2*k ≠ 0 by omega]
  obtain ⟨hi, hb⟩ := r.even_unit (smul_unit hf) hk
  simp only [map_smul, smul_eq_mul, mul_pow, inv_pow] at hi hb
  rw [integral_const_mul] at hb
  have hp := pow_pos (sample_pos_of_ne_zero hf) (2*k)
  exact ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero hp.ne'))
    (fun ω : SpinField.Field 1 => (ω f)^(2*k))).mp hi,
    ((inv_mul_le_iff₀ hp).mp hb).trans_eq (mul_comm _ _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law
end
