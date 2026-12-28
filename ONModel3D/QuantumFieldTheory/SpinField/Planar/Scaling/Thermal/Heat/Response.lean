module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Budget
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Derive the one-sided total budget before interpolation. We differentiate
the change of scale, with the integral still restricted to a bounded
region away from the outer legs. Only afterwards do we exhaust space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Set Filter
open scoped Topology

/-- Dose increment corresponding to increasing the radius by a factor `1+x`. -/
def increment (t y x : ℝ) : ℝ := t * ((1+x) ^ y - 1)

/-- Both profiles are divided by the original magnetic expectation.
`C h` changes the dose from `t` to `t+h`, `f x` changes only the radius. -/
structure UniformDose (C f : ℝ → ℝ) (t y a : ℝ) : Prop where
  dose : 0 < t
  exponent : 0 < y
  weight : 0 ≤ a
  unit : C 0 = 1
  decreasing : ∀ h : ℝ, 0 ≤ h → C h ∈ Icc (0 : ℝ) 1
  change : ∀ x ∈ Icc (0 : ℝ) 1, (1+x)^a * f x = C (increment t y x)

/-- Each `B k` is the heat insertion integrated over a fixed bounded
region, divided by the original expectation. Only positive dose increments
are tested. The three bonds are counted at the same dose. -/
structure Truncation (C : ℝ → ℝ) (B : ℕ → ℝ → ℝ) (I : ℝ) : Prop where
  continuous : ∀ k, Continuous (B k)
  nonneg : ∀ k, 0 ≤ B k 0
  exhaust : Tendsto (fun k => B k 0) atTop (𝓝 I)
  loss : ∀ k, ∀ᶠ h : ℝ in 𝓝[>] 0,
    3 * (∫ u in (0 : ℝ)..h, B k u) ≤ C 0 - C h

variable {C f : ℝ → ℝ} {B : ℕ → ℝ → ℝ} {t y a I : ℝ}

private theorem pow_derivative (a : ℝ) :
    HasDerivAt (fun x : ℝ => (1+x)^a) a 0 := by
  simpa using (((hasDerivAt_id' (0 : ℝ)).const_add 1).rpow_const
    (p := a) (Or.inl (by norm_num)))

theorem increment_derivative (t y : ℝ) :
    HasDerivAt (increment t y) (t*y) 0 :=
  ((pow_derivative y).sub_const 1).const_mul t

theorem UniformDose.outward (h : UniformDose C f t y a) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    |f x| ≤ 1 := by
  have hx' := le_add_of_nonneg_right (a := (1 : ℝ)) hx.1
  have hi := mul_nonneg h.dose.le (sub_nonneg.mpr (Real.one_le_rpow hx' h.exponent.le))
  have hc := h.decreasing (increment t y x) hi
  rw [← h.change x hx] at hc
  have ha := Real.one_le_rpow hx' h.weight
  have hp := zero_lt_one.trans_le ha
  rw [abs_of_nonneg (nonneg_of_mul_nonneg_right hc.1 hp)]
  exact le_of_mul_le_mul_left (hc.2.trans (by rwa [mul_one])) hp

theorem UniformDose.origin (h : UniformDose C f t y a) : f 0 = 1 := by
  simpa [increment, h.unit] using h.change 0 (left_mem_Icc.mpr zero_le_one)

theorem UniformDose.tendsto_increment (h : UniformDose C f t y a) :
    Tendsto (increment t y) (𝓝[>] 0) (𝓝[>] 0) := by
  have hc : Tendsto (increment t y) (𝓝 0) (𝓝 0) := by
    simpa [increment] using (increment_derivative t y).continuousAt.tendsto
  refine tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact mul_pos h.dose (sub_pos.mpr (Real.one_lt_rpow
    (lt_add_of_pos_right (1 : ℝ) (show 0 < x from hx)) h.exponent))

/-- A dose derivative is unnecessary. Take the right derivative of the
finite-region inequality along `h = t * ((1+x)^y - 1)` instead. -/
theorem Truncation.region (h : Truncation C B I) (hs : UniformDose C f t y a)
    (hf : DifferentiableWithinAt ℝ f (Icc 0 1) 0) (k : ℕ) :
    3 * (B k 0 * (t*y)) + (a + reading f) ≤ 0 := by
  have hc := h.continuous k
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 0) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hd' : HasDerivAt (fun x => ∫ u in (0 : ℝ)..increment t y x, B k u)
      (B k 0 * (t*y)) 0 := by
    have h0 : increment t y 0 = 0 := by simp [increment]
    have hd₀ : HasDerivAt (fun z => ∫ u in (0 : ℝ)..z, B k u)
        (B k 0) (increment t y 0) := by rwa [h0]
    exact hd₀.comp 0 (increment_derivative t y)
  have ha := ((pow_derivative a).hasDerivWithinAt.fun_mul hf.hasDerivWithinAt)
  rw [hs.origin, mul_one, add_zero, Real.one_rpow, one_mul] at ha
  have hu := ((hd'.const_mul 3).hasDerivWithinAt.fun_add ha).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGT zero_lt_one)
  refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hu) ?_
  filter_upwards [hs.tendsto_increment.eventually (h.loss k), Ioc_mem_nhdsGT zero_lt_one]
    with x hℓ hx
  rw [slope_def_field, sub_zero]
  apply div_nonpos_of_nonpos_of_nonneg _ hx.1.le
  apply sub_nonpos.mpr
  rw [hs.change x (Ioc_subset_Icc_self hx), hs.change 0 (left_mem_Icc.mpr zero_le_one)]
  have hi : increment t y 0 = 0 := by simp [increment]
  rw [hi, intervalIntegral.integral_same, mul_zero, zero_add]
  exact (le_sub_iff_add_le.mp hℓ)

/-- Sharp one-sided inequality, including the magnetic scaling weight. -/
theorem Truncation.total (h : Truncation C B I) (hs : UniformDose C f t y a)
    (hf : DifferentiableWithinAt ℝ f (Icc 0 1) 0) :
    0 ≤ I ∧ I ≤ -(a + reading f) / (3 * t * y) := by
  refine ⟨ge_of_tendsto h.exhaust (Eventually.of_forall h.nonneg), ?_⟩
  apply le_of_tendsto h.exhaust
  refine Eventually.of_forall fun k => ?_
  rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) hs.dose) hs.exponent)]
  linarith [h.region hs hf k]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
