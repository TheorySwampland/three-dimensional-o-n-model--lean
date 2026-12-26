module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Form

/-! Complex magnetic moments. The two lists record insertions of the
complex spin and its conjugate on the same real vector field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical NonGaussian MeasureTheory

/-- All finite products of real observations are integrable. -/
abbrev HasProducts (μ : FieldLaw 2) : Prop := Pairing.IntegrableWords μ

/-- A magnetic word with arbitrary charges, including empty lists. -/
def moment (μ : FieldLaw 2) (f g : List RealTest) : ℂ :=
  ∫ ω, (f.map (magnetic ω)).prod * starRingEnd ℂ (g.map (magnetic ω)).prod ∂μ.toMeasure

theorem moment_ofFn (μ : FieldLaw 2) {m n : ℕ} (f : Fin m → RealTest) (g : Fin n → RealTest) :
    moment μ (List.ofFn f) (List.ofFn g) =
      ∫ ω, (∏ i, magnetic ω (f i)) * starRingEnd ℂ (∏ j, magnetic ω (g j)) ∂μ.toMeasure := by
  simp only [moment, List.map_ofFn, List.prod_ofFn, Function.comp_apply]

theorem moment_singleton (μ : FieldLaw 2) (f g : RealTest) :
    moment μ [f] [g] = ∫ ω, magnetic ω f * starRingEnd ℂ (magnetic ω g) ∂μ.toMeasure := by
  simp only [moment, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem magnetic_directional (ω : Field 2) (f : RealTest) :
    magnetic ω f = (ω (directionalTest (EuclideanSpace.single 0 1) f) : ℂ) +
      Complex.I * ω (directionalTest (EuclideanSpace.single 1 1) f) := rfl

theorem magnetic_smul (t : ℝ) (ω : Field 2) (f : RealTest) :
    magnetic (t • ω) f = (t : ℂ) * magnetic ω f := by
  simp only [magnetic, smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_add]
  rw [mul_left_comm Complex.I]

theorem continuous_magnetic (f : RealTest) : Continuous (fun ω : Field 2 => magnetic ω f) :=
  (Complex.continuous_ofReal.comp (continuous_eval_const _)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_eval_const _)))

theorem continuous_magnetic_prod (f : List RealTest) :
    Continuous (fun ω : Field 2 => (f.map (magnetic ω)).prod) := by
  induction f with
  | nil => exact continuous_const
  | cons f l ih => exact (continuous_magnetic f).mul ih

theorem continuous_word (f g : List RealTest) :
    Continuous (fun ω : Field 2 =>
      (f.map (magnetic ω)).prod * starRingEnd ℂ (g.map (magnetic ω)).prod) :=
  (continuous_magnetic_prod f).mul (Complex.continuous_conj.comp (continuous_magnetic_prod g))

theorem magnetic_prod_smul (t : ℝ) (ω : Field 2) (f : List RealTest) :
    (f.map (magnetic (t • ω))).prod = (t : ℂ) ^ f.length * (f.map (magnetic ω)).prod := by
  induction f with
  | nil => simp
  | cons a f ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, magnetic_smul, ih, pow_succ']
    exact mul_mul_mul_comm _ _ _ _

/-- Both signs of the charge use the same real field multiplier. -/
theorem moment_map_smul (μ : FieldLaw 2) (t : ℝ) (f g : List RealTest) :
    moment (μ.map (fun ω => t • ω)) f g =
      (t : ℂ) ^ (f.length + g.length) * moment μ f g := by
  rw [moment, ProbabilityMeasure.toMeasure_map, integral_map
    (continuous_const_smul t).measurable.aemeasurable (continuous_word f g).aestronglyMeasurable,
    moment, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by
    simp only [magnetic_prod_smul, map_mul, map_pow, Complex.conj_ofReal, pow_add]
    exact mul_mul_mul_comm _ _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
end
