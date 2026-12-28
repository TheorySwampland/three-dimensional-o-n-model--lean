module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Region

/-! Read the heat mark at a separated point by averaging inside the
available gap. The width is measured as a fraction of the outer radius.
All high-order cancellation is performed by the common one-sided stencil. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open MeasureTheory Filter Set
open scoped Topology

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]

/-- A unit mass window in dimension three. At width `x` the support
has physical size of order `x S`, up to a fixed geometry constant. -/
structure Window (μ : Measure X) (W : ℝ → X → ℝ) (p : X) (K S : ℝ) : Prop where
  integral : ∀ x ∈ Ioc (0 : ℝ) 1, Integrable (W x) μ
  unit : ∀ x ∈ Ioc (0 : ℝ) 1, (∫ z, W x z ∂μ) = 1
  nonneg : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ᵐ z ∂μ, 0 ≤ W x z
  height : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ᵐ z ∂μ, W x z * x ^ 3 ≤ K * S ^ (-(3 : ℝ))
  shrink : ∀ U ∈ 𝓝 p, ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ᵐ z ∂μ, W x z = 0 ∨ z ∈ U

/-- Multiplying the average by its width makes its point limit a
derivative and makes the sample at the zero node vanish. -/
def localProbe (μ : Measure X) (W : ℝ → X → ℝ) (ρ : X → ℝ) (x : ℝ) : ℝ :=
  x * ∫ z, W x z * ρ z ∂μ

namespace Window

variable {μ : Measure X} {W : ℝ → X → ℝ} {p : X} {K S : ℝ} {ρ : X → ℝ}

theorem product (h : Window μ W p K S) (hi : Integrable ρ μ)
    (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : Integrable (fun z => W x z * ρ z) μ := by
  apply hi.bdd_mul (c := (K * S ^ (-(3 : ℝ))) / x ^ 3)
    (h.integral x hx).aestronglyMeasurable
  filter_upwards [h.nonneg x hx, h.height x hx] with z hz hb
  rw [Real.norm_of_nonneg hz, le_div_iff₀ (pow_pos hx.1 _)]
  exact hb

theorem limit (h : Window μ W p K S) (hi : Integrable ρ μ) (hc : ContinuousAt ρ p) :
    Tendsto (fun x => ∫ z, W x z * ρ z ∂μ) (𝓝[>] 0) (𝓝 (ρ p)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu := hc.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, h.shrink _ hu] with x hx hU
  have hb : ‖∫ z, W x z * ρ z - W x z * ρ p ∂μ‖ ≤ ∫ z, W x z * (ε/2) ∂μ := by
    apply norm_integral_le_of_norm_le ((h.integral x hx).mul_const _)
    filter_upwards [h.nonneg x hx, hU] with z hz hz'
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg hz]
    rcases hz' with he | he
    · simp [he]
    · exact mul_le_mul_of_nonneg_left (le_of_lt (by
        rw [← dist_eq_norm]
        exact Metric.mem_ball.mp he)) hz
  rw [integral_sub (h.product hi x hx) ((h.integral x hx).mul_const _),
    integral_mul_const, integral_mul_const, h.unit x hx, one_mul, one_mul] at hb
  rw [dist_eq_norm]
  exact hb.trans_lt (half_lt_self hε)

theorem point (h : Window μ W p K S) (hi : Integrable ρ μ) (hc : ContinuousAt ρ p)
    (hd : DifferentiableWithinAt ℝ (localProbe μ W ρ) (Icc 0 1) 0) :
    reading (localProbe μ W ρ) = ρ p := by
  have ht := hd.hasDerivWithinAt.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT zero_lt_one)
  apply tendsto_nhds_unique ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp ht)
  refine (h.limit hi hc).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  rw [slope_def_field, localProbe, localProbe, zero_mul, sub_zero, sub_zero,
    mul_div_cancel_left₀ _ hp.ne']

theorem mass (h : Window μ W p K S) (hi : Integrable ρ μ) (hρ : ∀ᵐ z ∂μ, 0 ≤ ρ z)
    (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
    |localProbe μ W ρ x| * x ^ 2 ≤ K * (∫ z, ρ z ∂μ) * S ^ (-(3 : ℝ)) := by
  have hn : 0 ≤ ∫ z, W x z * ρ z ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [h.nonneg x hx, hρ] with z hz hr using mul_nonneg hz hr
  have ht : (∫ z, W x z * ρ z * x ^ 3 ∂μ) ≤ (∫ z, (K * S ^ (-(3 : ℝ))) * ρ z ∂μ) := by
    apply integral_mono_ae ((h.product hi x hx).mul_const _) (hi.const_mul _)
    filter_upwards [h.height x hx, hρ] with z hz hr
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hz hr
  rw [integral_mul_const, integral_const_mul] at ht
  rw [localProbe, abs_of_nonneg (mul_nonneg hx.1.le hn)]
  linarith

end Window

/-- Supply the integrated and pointwise tests of `Budget` from the
finite-region inequality and two fixed-order derivative controls. -/
theorem Region.oneSided {μ : Measure X} {Ω : ℕ → Set X} {ρ : ℝ → X → ℝ}
    {C f : ℝ → ℝ} {t y a K M S : ℝ} {n : ℕ} {W : ℝ → X → ℝ} {p : X}
    (h : Region μ Ω ρ C) (hs : UniformDose C f t y a)
    (hw : Window μ W p K S) (hc : ContinuousAt (ρ 0) p) (hK : (3*t*y)⁻¹ ≤ K)
    (hf : Probe n (K * S ^ M) f) (hg : Probe n (K * S ^ M) (localProbe μ W (ρ 0))) :
    OneSided n K M S (∫ z, ρ 0 z ∂μ) f (localProbe μ W (ρ 0)) ∧
      ρ 0 p = reading (localProbe μ W (ρ 0)) := by
  have hd := hf.smooth.differentiableOn (by simp) 0 (left_mem_Icc.mpr zero_le_one)
  have hi := h.integrable hs hd
  have ht := h.total hs hd
  refine ⟨⟨hf, hg, hs.outward, ht.1, ?_, by simp [localProbe],
    hw.mass hi h.nonneg⟩, (hw.point hi hc ?_).symm⟩
  · have hp : 0 < 3*t*y := mul_pos (mul_pos (by norm_num) hs.dose) hs.exponent
    have hnonneg := (le_div_iff₀ hp).mp (ht.1.trans ht.2)
    refine ht.2.trans ?_
    rw [div_eq_inv_mul]
    have ha := hs.weight
    exact mul_le_mul hK (by linarith) (by linarith) ((inv_pos.mpr hp).le.trans hK)
  · exact hg.smooth.differentiableOn (by simp) 0 (left_mem_Icc.mpr zero_le_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
