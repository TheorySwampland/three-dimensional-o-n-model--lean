module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Density

/-! Spectral density and axial profile after both the dilation and the free
normalization of a flat limit in large-charge/exponent.md. All comparisons of
the lattice profile hold with an additive error which vanishes with the
ratio of the normalization to the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat

open Filter MeasureTheory QFTInfra.Foundation Critical Spectral
open QFTModel.ONModel3D.StatisticalMechanics
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {μ : FieldLaw N}
  {b : SpinSpace N} {G : Site → ℝ} {w : Point 2 → ℝ} {A : ℝ → ℝ} {R : ℕ → Scale} {s : ℕ → ℝ}

def renormalizedDensity (w : Point 2 → ℝ) (c : ℝ) (r : Scale) (q : Point 2) : ℝ :=
  c ^ 2 * scaledDensity w r q

def renormalizedProfile (A : ℝ → ℝ) (c : ℝ) (r : Scale) (t : ℝ) : ℝ :=
  c ^ 2 * r.val⁻¹ ^ 2 * A (min 1 (r.val⁻¹ * t))

theorem shape_renormalized (ha : AxialProfile w A) (c : ℝ) (r : Scale) :
    Shape (renormalizedProfile A c r) :=
  (shape_clip ha).rescale (by positivity) (inv_pos.mpr r.property)

theorem renormalizedDensity_nonneg (h : Spectrum G w) (c : ℝ) (r : Scale) :
    0 ≤ᵐ[volume] renormalizedDensity w c r :=
  (scaledDensity_nonneg h.nonneg r).mono fun _ hq => mul_nonneg (sq_nonneg c) hq

theorem renormalizedDensity_upper (ha : SharpProfile w A) (c : ℝ) (r : Scale) :
    ∀ᵐ q ∂(volume : Measure (Point 2)),
      renormalizedDensity w c r q ≤ renormalizedProfile A c r ‖q‖ := by
  have hr := inv_pos.mpr r.property
  filter_upwards [ae_frequency_pos, (Measure.quasiMeasurePreserving_smul
    (volume : Measure (Point 2)) hr.ne').ae ha.axial.upper] with q hq hu
  rw [norm_smul, Real.norm_of_nonneg hr.le] at hu
  rw [renormalizedDensity, scaledDensity, renormalizedProfile, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu (mul_pos hr hq)) (by positivity)

theorem renormalizedDensity_lower (ha : SharpProfile w A) (c : ℝ) (r : Scale) :
    ∀ᵐ q ∂(volume : Measure (Point 2)), oneNorm q ≤ r.val →
      renormalizedProfile A c r (oneNorm q) - (c / r.val) ^ 2 * (2 * A 1) ≤
        renormalizedDensity w c r q := by
  have hr := inv_pos.mpr r.property
  filter_upwards [(Measure.quasiMeasurePreserving_smul
    (volume : Measure (Point 2)) hr.ne').ae ha.lower] with q hl hq
  have h1 : r.val⁻¹ * oneNorm q ≤ 1 := (inv_mul_le_one₀ r.property).mpr hq
  rw [oneNorm_smul hr.le] at hl
  rw [renormalizedDensity, scaledDensity, renormalizedProfile, min_eq_right h1, div_eq_mul_inv,
    mul_pow, ← mul_sub, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hl h1) (by positivity)

theorem renormalizedDensity_coarse (ha : SharpProfile w A) (c : ℝ) (r : Scale) :
    ∀ᵐ q ∂(volume : Measure (Point 2)), 0 < ‖q‖ → 3 * ‖q‖ ≤ r.val →
      renormalizedProfile A c r (3 * ‖q‖) ≤ 4 * renormalizedDensity w c r q := by
  have hr := inv_pos.mpr r.property
  filter_upwards [(Measure.quasiMeasurePreserving_smul
    (volume : Measure (Point 2)) hr.ne').ae ha.axial.lower] with q hl hp hq
  have h1 : r.val⁻¹ * (3 * ‖q‖) ≤ 1 := (inv_mul_le_one₀ r.property).mpr hq
  rw [norm_smul, Real.norm_of_nonneg hr.le, mul_left_comm] at hl
  rw [renormalizedDensity, scaledDensity, renormalizedProfile, min_eq_right h1,
    ← mul_assoc (c ^ 2), mul_left_comm 4]
  exact mul_le_mul_of_nonneg_left (hl (mul_pos hr hp) (by linarith)) (by positivity)

theorem renormalizedDensity_controlled (h : Spectrum G w) (ha : SharpProfile w A) {C : ℝ}
    (c : ℝ) (r : Scale) (hC : renormalizedProfile A c r 1 ≤ C) :
    Controlled C (renormalizedDensity w c r) := by
  refine ⟨(h.scaled_measurable r).const_mul _, ?_⟩
  filter_upwards [ae_frequency_pos, renormalizedDensity_nonneg h c r,
    renormalizedDensity_upper ha c r] with q hq hn hu
  rw [Real.norm_of_nonneg hn]
  exact hu.trans (((shape_renormalized ha.axial c r).le_one hq).trans
    (mul_le_mul_of_nonneg_right hC (sq_nonneg _)))

theorem renormalizedDensity_eq_zero (ha : SharpProfile w A) (c : ℝ) (r : Scale) {q : Point 2}
    (hq : r.val⁻¹ • q ∉ frequencyCell) : renormalizedDensity w c r q = 0 := by
  rw [renormalizedDensity, scaledDensity_eq_zero ha.supported r hq, mul_zero]

theorem integrable_renormalized (h : Spectrum G w) (c : ℝ) (r : Scale) (f : RealTest)
    (hf : HasCompactSupport (⇑f)) :
    Integrable fun q => renormalizedDensity w c r q * ‖sampledTransform (spacing r) f q‖ ^ 2 := by
  simpa only [renormalizedDensity, mul_assoc] using (h.integrable_scaled r f hf).const_mul (c ^ 2)

theorem mixedMoment_smul_fluctuation (c : ℝ) (v : SpinSpace N) (r : Scale) {n : ℕ}
    (f : Fin n → SpinTest N) :
    mixedMoment (ν.map fun σ => c • fluctuation v r σ) f =
      ∫ σ, ∏ i, c * fluctuation v r σ (f i) ∂ν.toMeasure :=
  integral_map ((continuous_fluctuation v r).const_smul c).measurable.aemeasurable
    (continuous_product f).aestronglyMeasurable

/-- The variances of the renormalized densities converge to the variance of the limit law. -/
theorem ScaledLimit.tendsto_variance (h : ScaledLimit ν s R μ)
    (hw : Spectrum (corr ν (probe ν b)) w) (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    Tendsto (fun k => ∫ q, renormalizedDensity w (s k) (R k) q *
      ‖sampledTransform (spacing (R k)) f q‖ ^ 2) atTop
      (𝓝 (∫ ω, (ω (directionTest b f)) ^ 2 ∂μ.toMeasure)) := by
  have hl := (h.limit.2 2 fun _ => directionTest b f).2.2
  simp only [mixedMoment_smul_fluctuation] at hl
  simp only [mixedMoment, Fin.prod_univ_two, ← sq] at hl
  refine hl.congr fun k => ?_
  have he := integral_fluctuation_eq h.reflected.stationary hw (R k) f hf
  rw [h.centered] at he
  simp only [mul_pow, integral_const_mul, he, renormalizedDensity, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat
end
