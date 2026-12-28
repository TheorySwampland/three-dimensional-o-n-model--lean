module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Minimum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Exterior
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested

/-! # Second moment under the stationary law

Only the squared distance needs to be measurable in the heights. A
nonnegative majorant, such as an extended relative entropy, may be
integrated in the individual dose variables by monotonicity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Distance

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open scoped ENNReal

open Minimum
open Gap.Report (Test)

abbrev Profile := Site → ℝ

theorem dose_mono {B : ℝ≥0∞} {L : List (Finset Site)}
    {F G : Coefficient → ℝ≥0∞} (h : ∀ a, F a ≤ G a)
    (hb : DoseBound B L G) : DoseBound B L F := by
  induction L generalizing F G with
  | nil => exact fun b => (h _).trans (hb b)
  | cons S L ih =>
    intro i d hd
    exact ih (fun _ => lintegral_mono fun _ => h _) (hb i d hd)

theorem second_mean {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} {C : ℝ} (hf : Test F C) :
    ENNReal.ofReal ((∫ ω, F ω ∂μ) ^ 2) ≤ ∫⁻ ω, ENNReal.ofReal (F ω ^ 2) ∂μ := by
  have hi : Integrable (fun ω => F ω ^ 2) μ := by
    simpa only [pow_two] using (hf.mul hf).integrable μ
  have hs := StatisticalMechanics.Stiffness.Stem.sq_integral_le
    ((memLp_two_iff_integrable_sq hf.1.aestronglyMeasurable).mpr hi)
  exact (ENNReal.ofReal_le_ofReal hs).trans_eq
    (ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => sq_nonneg _))

theorem mean_square (k : ℕ) (D : ℝ) {R : ℕ}
    {L : List (Finset Site)} (hL : ∀ V ∈ L, V.Nonempty)
    (hR : ∀ V ∈ L, ∃ z, ∀ i ∈ V, ‖point k D i-z‖ ≤ (R : ℝ))
    {F : Profile → ℝ} {C : ℝ} (hf : Test F C) {G : Profile → ℝ≥0∞}
    (h : ∀ x, ENNReal.ofReal (F x ^ 2) ≤ G x) {B : ℝ≥0∞}
    (hb : ∀ w ∈ Root.cell, DoseBound B (L.map (selected k D w))
      (fun a => G (fun i => observe a (point k D i - w)))) :
    ENNReal.ofReal ((∫ ω, F (level k D ω) ∂law.toMeasure) ^ 2) ≤ price R ^ L.length * B := by
  have hm : Measurable (level k D) := Measurable.of_eval (measurable_level k D)
  refine (second_mean (μ := law.toMeasure) (hf.comp hm)).trans ?_
  refine level_estimate k D hL hR (F := fun _ x => ENNReal.ofReal (F x ^ 2))
    (((hf.1.comp measurable_snd).pow_const 2).ennreal_ofReal) ?_
  exact fun w hw => dose_mono (fun _ => h _) (hb w hw)

theorem mean_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℝ} {d : ℝ}
    (hd : 0 ≤ d)
    (h : ENNReal.ofReal ((∫ ω, F ω ∂μ) ^ 2) ≤ ENNReal.ofReal (d^2)) :
    (∫ ω, F ω ∂μ) ≤ d := by
  exact (le_abs_self _).trans
    ((sq_le_sq₀ (abs_nonneg _) hd).mp
      ((sq_abs _).le.trans ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg d)).mp h)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Distance
end
