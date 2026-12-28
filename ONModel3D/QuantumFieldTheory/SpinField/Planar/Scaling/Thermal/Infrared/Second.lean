module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Zoom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Bound

/-! Second moments of the real and imaginary magnetic tests bound the
absolute first moment of a dipole, including its whole-lattice mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Critical Collision Filter MeasureTheory
open scoped ComplexConjugate Topology

/-- Sum of the second moments of the two real components. -/
def second (P : FieldLaw 2) (f : RealTest) : ℝ := (moment P [f] [f]).re

theorem second_eq (P : FieldLaw 2) (f : RealTest) :
    second P f = ∫ ω, ‖magnetic ω f‖ ^ 2 ∂P.toMeasure := by
  simp only [second, moment_singleton, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    integral_complex_ofReal, Complex.ofReal_re]

theorem tendsto_second {P : FieldLaw 2} {X : ℕ → FieldLaw 2}
    (h : HasFieldLimit atTop X P) (f : RealTest) :
    Tendsto (fun i => second (X i) f) atTop (𝓝 (second P f)) :=
  (Complex.continuous_re.tendsto _).comp (tendsto_moment h [f] [f])

theorem second_zoom (P : FieldLaw 2) {G : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hg : 0 < G r)
    (f : RealTest) :
    second (zoom P G r) f = second P (resize f r) / G r := by
  rw [second, zoom, moment_map_smul, moment_spatial _ hr]
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  change (Real.sqrt (G r))⁻¹ ^ 2 * second P (resize f r) = _
  rw [inv_pow, Real.sq_sqrt hg.le, div_eq_inv_mul]

/-- Only the common second moment estimate on the normalized orbit
is needed, even though the compactness theorem controls all orders. -/
theorem second_upper {P : FieldLaw 2} {D : ℝ} (h : Reheat.Upper P D) (f : RealTest) :
    second P f ≤ 2 * (D * (2 * (4 * Real.exp 1) * (envelopeConstant * testSize f) ^ 2)) := by
  have he (ω : Field 2) : ‖magnetic ω f‖ ^ 2 =
      (ω (componentTest 0 f)) ^ 2 + (ω (componentTest 1 f)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [magnetic, sq]
  have h₀ := h.even 0 1 f
  have h₁ := h.even 1 1 f
  simp only [Nat.cast_one, pow_one, mul_one] at h₀ h₁
  rw [second_eq]
  simp_rw [he]
  rw [integral_add h₀.1 h₁.1, two_mul]
  exact add_le_add h₀.2 h₁.2

variable {S : LatticeFamily}

theorem second_sample (ν : State) (hS : IsRawField S) (z : UnitFn) (a : Spacing)
    (f : RealTest) :
    (∫ σ, ‖Removal.sample hS z a f σ‖ ^ 2 ∂ν.toMeasure) = second (law ν S z a) f := by
  erw [second_eq, law, ProbabilityMeasure.toMeasure_map, integral_map
    ((lattice_scaled hS z) a).1.aemeasurable ((continuous_magnetic f).norm.pow 2).aestronglyMeasurable]
  rfl

theorem sample_abs_le (ν : State) (hS : IsRawField S) (z : UnitFn) (a : Spacing)
    (H : Dipole) :
    (∫ σ, |sample hS z a H σ| ∂ν.toMeasure) ≤
      second (law ν S z a) H.1 + second (law ν S z a) H.2 := by
  let f := Removal.sample hS z a H.1
  let g := Removal.sample hS z a H.2
  have hi (w : Removal.Test) : Integrable (fun σ => ‖w σ‖ ^ 2) ν.toMeasure :=
    (w.continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← second_sample ν hS, ← second_sample ν hS, ← integral_add (hi f) (hi g)]
  refine integral_mono ((sample hS z a H).continuous.abs.integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((hi f).add (hi g)) fun σ => ?_
  change |(f σ * conj (g σ)).re| ≤ ‖f σ‖ ^ 2 + ‖g σ‖ ^ 2
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, RCLike.norm_conj]
  nlinarith [sq_nonneg (‖f σ‖ - ‖g σ‖)]

theorem center_abs_le (ν μ : State) (X : Observable) :
    (∫ σ, |center ν X σ| ∂μ.toMeasure) ≤
      (∫ σ, |X σ| ∂μ.toMeasure) + ∫ σ, |X σ| ∂ν.toMeasure := by
  have hi : Integrable (fun σ => |X σ|) μ.toMeasure :=
    X.continuous.abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine le_trans (integral_mono ((center ν X).continuous.abs.integrable_of_hasCompactSupport
    (.of_compactSpace _)) (hi.add (integrable_const |∫ τ, X τ ∂ν.toMeasure|))
      (fun _ => abs_sub _ _)) ?_
  erw [integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul]
  exact add_le_add le_rfl abs_integral_le_integral_abs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
