module

public import ONModel3D.StatisticalMechanics.Cylinder.Temporal.Signal
import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Turn
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested
import Mathlib.Tactic

/-! Remove a finite temporal truncation in the characteristic function.
Only a second moment upper bound is required for the omitted terms.
A symmetric finite set suffices for the real linear central limit. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Orientation

open MeasureTheory Filter
open Shape (widths)
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}

private theorem integrable_wave (hX : Integrable X μ) :
    Integrable (fun σ => Complex.exp (Complex.I * (X σ : ℂ))) μ := by
  have hc : Continuous (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ))) := by fun_prop
  refine (integrable_const (1:ℝ)).mono'
    (hc.comp_aestronglyMeasurable hX.aestronglyMeasurable) (.of_forall fun σ => ?_)
  rw [mul_comm,Complex.norm_exp_ofReal_mul_I]

private theorem test_error (hX : Integrable X μ) (hY : Integrable Y μ)
    (hX₂ : Integrable (fun σ => X σ ^ 2) μ) (hY₂ : Integrable (fun σ => Y σ ^ 2) μ) :
    dist (∫ σ, Complex.exp (Complex.I * (X σ : ℂ)) ∂μ)
      (∫ σ, Complex.exp (Complex.I * (Y σ : ℂ)) ∂μ) ^ 2 ≤
        ∫ σ, (X σ - Y σ)^2 ∂μ := by
  have hx := (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mpr hX₂
  have hy := (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mpr hY₂
  rw [dist_eq_norm,← integral_sub (integrable_wave hX) (integrable_wave hY)]
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (norm_integral_le_of_norm_le (hX.sub hY).norm (.of_forall fun σ => ?_)) 2).trans ?_
  · rw [mul_comm Complex.I,mul_comm Complex.I]
    exact Stiffness.Continuity.norm_exp_sub_le _ _
  simpa only [Pi.sub_apply,Real.norm_eq_abs,sq_abs] using
    Stiffness.Stem.sq_integral_le (hx.sub hy).norm

theorem truncated {Ω : ℕ+ → Type} [∀ L, MeasurableSpace (Ω L)]
    (μ : ∀ L, Measure (Ω L)) [∀ L, IsProbabilityMeasure (μ L)]
    (X : ∀ L, Finset ℤ → Ω L → ℝ) (D : ℕ+ → Finset ℤ) (q : Finset ℤ → ℝ) (v : ℝ)
    (hi : ∀ L B, Integrable (X L B) (μ L))
    (h₂ : ∀ L B, Integrable (fun σ => X L B σ ^ 2) (μ L))
    (hq : Tendsto q atTop (𝓝 v))
    (hd : ∀ B, ∃ w : ℕ+ → ℝ,
      (∀ᶠ L in widths, (∫ σ, (X L (D L) σ - X L B σ)^2 ∂μ L) ≤ w L) ∧
        Tendsto w widths (𝓝 (v-q B)))
    (hc : ∀ B, Temporal.Symmetric B →
      Tendsto (fun L => ∫ σ, Complex.exp (Complex.I * (X L B σ : ℂ)) ∂μ L)
        widths (𝓝 (Complex.exp (-(q B:ℂ)/2)))) :
    Tendsto (fun L => ∫ σ, Complex.exp (Complex.I * (X L (D L) σ : ℂ)) ∂μ L)
      widths (𝓝 (Complex.exp (-(v:ℂ)/2))) := by
  have hg : Continuous (fun t : ℝ => Complex.exp (-(t:ℂ)/2)) := by fun_prop
  have ht := tendsto_const_nhds (x := v) |>.sub hq
  rw [sub_self] at ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp := half_pos hε
  have hp' := half_pos hp
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    ((ht.eventually_lt_const (sq_pos_of_pos hp)).and
      (Metric.tendsto_nhds.mp ((hg.tendsto v).comp hq) _ hp'))
  obtain ⟨C,hBC,hC⟩ := Temporal.enlarge B
  obtain ⟨hv,he⟩ := hB C hBC
  obtain ⟨w,hw,hw'⟩ := hd C
  filter_upwards [hw,hw'.eventually_lt_const hv,
    Metric.tendsto_nhds.mp (hc C hC) _ hp'] with L hL hL' hL''
  have hs := (test_error (hi L (D L)) (hi L C) (h₂ L (D L)) (h₂ L C)).trans_lt
    (hL.trans_lt hL')
  have h₁ := (sq_lt_sq₀ dist_nonneg hp.le).mp hs
  have h₂' := (dist_triangle _ _ _).trans_lt ((add_lt_add hL'' he).trans_eq (add_halves _))
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add h₁ h₂').trans_eq (add_halves _))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Orientation
