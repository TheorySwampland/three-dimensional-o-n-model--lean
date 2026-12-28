module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Secant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Marking

/-! For an outer dipole the total one-sided response is uniformly
bounded without interpolation. Reflection gives a secant bound for
the moving two-point profile at every radius. The estimate is applied
on bounded regions and only then on the whole complement of the legs. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter MeasureTheory Set NonGaussian
open Reheat (profile)
open scoped Topology

variable {C f : ℝ → ℝ} {t y a K : ℝ}

private theorem response_of_secant (hs : UniformDose C f t y a)
    (hb : ∀ᶠ x : ℝ in 𝓝[>] 0, C 0 - C (increment t y x) ≤ K*x)
    {B : ℝ → ℝ} (hc : Continuous B)
    (hl : ∀ᶠ h : ℝ in 𝓝[>] 0, 3 * (∫ u in (0:ℝ)..h, B u) ≤ C 0 - C h) :
    B 0 ≤ K / (3*t*y) := by
  have hi : increment t y 0 = 0 := by simp [increment]
  have hd : HasDerivAt (fun z => ∫ u in (0:ℝ)..z, B u) (B 0) (increment t y 0) := by
    rw [hi]
    exact intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 0) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hd' : HasDerivAt (fun x => 3 * ∫ u in (0:ℝ)..increment t y x, B u)
      (3 * (B 0 * (t*y))) 0 := (hd.comp 0 (increment_derivative t y)).const_mul _
  rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) hs.dose) hs.exponent),
    show B 0 * (3*t*y) = 3 * (B 0 * (t*y)) by ring]
  refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    hd'.hasDerivWithinAt) ?_
  filter_upwards [hb,hs.tendsto_increment.eventually hl,self_mem_nhdsWithin] with x hx he hpos
  rw [slope_def_field, hi, intervalIntegral.integral_same, mul_zero, sub_zero, sub_zero,
    div_le_iff₀ (show 0 < x from hpos)]
  exact he.trans hx

theorem Region.sharp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Ω : ℕ → Set X} {ρ : ℝ → X → ℝ} (h : Region μ Ω ρ C)
    (hs : UniformDose C f t y a)
    (hb : ∀ᶠ x : ℝ in 𝓝[>] 0, C 0 - C (increment t y x) ≤ K*x) :
    Integrable (ρ 0) μ ∧ (∫ z, ρ 0 z ∂μ) ≤ K / (3*t*y) := by
  have ht : ∀ᶠ k in atTop, (∫ z in Ω k, ρ 0 z ∂μ) ≤ K / (3*t*y) :=
    Eventually.of_forall fun k => response_of_secant hs hb (h.continuous k) (h.loss k)
  have hi := h.cover.integrable_of_integral_bounded_of_nonneg_ae _ h.finite h.nonneg ht
  exact ⟨hi, le_of_tendsto (h.cover.integral_tendsto_of_countably_generated hi) ht⟩

variable {ν : State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ}
    {ℓ : ℕ → ℕ} {P Q : FieldLaw 2}

/-- A single constant controls the loss for every ratio of outer
radius to window diameter. No derivative of `profile` is needed. -/
theorem dipole_secant (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t ℓ Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hg : Relative (profile P)) :
    ∃ K > (0:ℝ), ∀ r > (0:ℝ), ∀ x ≥ (0:ℝ),
      1 - profile P ((1+x)*r) / profile P r ≤ K * x := by
  obtain ⟨D,hD,hd⟩ := hg.ratio
  refine ⟨4*D,by linarith,fun r hr x hx => ?_⟩
  have hh := (hd _ _ (half_pos hr) (half_le_self hr.le)).2
  rw [show r/(r/2) = 2 by field_simp] at hh
  have he := (le_abs_self _).trans (profile_secant hν hS hp h hT ht hr hx)
  conv_lhs => lhs; rw [← div_self (hg.positive r hr).ne']
  rw [← sub_div, div_le_iff₀ (hg.positive r hr)]
  exact he.trans ((mul_le_mul_of_nonneg_left hh hx).trans_eq (by ring))

/-- The total integral of the actual thermal mark at a fixed
temperature is bounded at all measured radii. This form applies to
the two-leg external words of `localClass`. -/
theorem dipole_total (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p (Unit.T ν) t ℓ Q P)
    (hT : Tendsto (Unit.T ν) atTop atTop) (ht : 0 ≤ t) (hg : Relative (profile P)) :
    ∃ K > (0:ℝ), ∀ m : Marking ν t ℓ, ∀ r > (0:ℝ),
      (∀ x ∈ Icc (0:ℝ) 1, m.radial x = profile P ((1+x)*r) / profile P r) →
      Integrable (m.kernel 0) ∧ (∫ z, m.kernel 0 z) ≤ K / (3*t*m.y) := by
  obtain ⟨D,hD,hb⟩ := dipole_secant hν hS hp h hT ht hg
  refine ⟨D,hD,fun m r hr hm => ?_⟩
  obtain ⟨Ω,hΩ⟩ := m.realization.region_of_point m.domain m.full m.continuous
    (point_of_bonds ν m.length m.bond)
  have hs := m.realization.uniform m.dose m.exponent m.weight m.normalized m.dilation
  suffices he : ∀ᶠ x : ℝ in 𝓝[>] 0, m.C 0 - m.C (increment t m.y x) ≤ D*x by
    simpa only [max_self] using hΩ.sharp hs he
  filter_upwards [Icc_mem_nhdsGT zero_lt_one] with x hx
  have hm' := hm x hx
  have hf : 0 ≤ m.radial x := by
    rw [hm']
    have hx' := hx.1
    exact div_nonneg (hg.positive _ (by positivity)).le (hg.positive _ hr).le
  rw [m.normalized, ← m.dilation x hx]
  exact (sub_le_sub_left (le_mul_of_one_le_left hf
    (Real.one_le_rpow (le_add_of_nonneg_right hx.1) m.weight)) 1).trans
    (by rw [hm']; exact hb r hr x hx.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
