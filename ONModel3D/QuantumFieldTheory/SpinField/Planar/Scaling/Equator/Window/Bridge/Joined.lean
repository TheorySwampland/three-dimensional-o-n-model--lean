module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Bayes
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Center

/-! Two independent Gaussian tables can be read in succession.
Their joined posterior is the same at each output, and integrating
in successive observation laws gives the joined observation law. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open MeasureTheory StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
namespace Joined

variable {Ω K L : Type} [MeasurableSpace Ω] [Fintype K] [Fintype L]

def both (U : Ω → K → ℝ) (V : Ω → L → ℝ) (σ : Ω) := Sum.elim (U σ) (V σ)

variable {U : Ω → K → ℝ} {V : Ω → L → ℝ} (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [Fintype K] [Fintype L] in
theorem measurable_both (hu : Measurable U) (hv : Measurable V) :
    Measurable (both U V) := by
  refine Measurable.of_eval fun k => ?_
  cases k with
  | inl i => exact (measurable_pi_apply i).comp hu
  | inr j => exact (measurable_pi_apply j).comp hv

theorem pdf_both (u y : K → ℝ) (v z : L → ℝ) :
    Heat.pdf 1 (Sum.elim u v) (Sum.elim y z) = Heat.pdf 1 u y * Heat.pdf 1 v z := by
  unfold Heat.pdf
  rw [Fintype.prod_sum_type]
  rfl

theorem density_both (hu : Measurable U) (V : Ω → L → ℝ) (y : K → ℝ) (z : L → ℝ) :
    Heat.density (Heat.post μ U 1 y) V 1 z =
      Heat.density μ (both U V) 1 (Sum.elim y z) / Heat.density μ U 1 y := by
  rw [Heat.density,Heat.integral_post μ hu one_pos]
  refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun ω => ?_))
  dsimp only [both]
  rw [pdf_both, mul_comm]

theorem successive (hu : Measurable U) (hv : Measurable V) (y : K → ℝ) (z : L → ℝ)
    (F : Ω → ℝ) :
    (∫ σ, F σ ∂Heat.post (Heat.post μ U 1 y) V 1 z) =
      ∫ σ, F σ ∂Heat.post μ (both U V) 1 (Sum.elim y z) := by
  let := Heat.probability_post μ hu one_pos y
  rw [Heat.integral_post _ hv one_pos,Heat.integral_post μ hu one_pos,density_both μ hu,
    div_div_div_cancel_right₀ (Heat.density_pos μ hu one_pos y).ne',
    Heat.integral_post μ (measurable_both hu hv) one_pos]
  refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun ω => ?_))
  dsimp only [both]
  rw [pdf_both,mul_assoc,mul_comm (Heat.pdf 1 (V ω) z)]

theorem output_integral (hu : Measurable U) (F : (K → ℝ) → ℝ) :
    (∫ y, F y ∂Heat.observed μ U 1) = ∫ y, F y * Heat.density μ U 1 y := by
  rw [Heat.observed_density _ hu one_pos, integral_withDensity_eq_integral_toReal_smul
    (Heat.continuous_density _ hu _).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Heat.density_pos μ hu one_pos y).le,smul_eq_mul,mul_comm]

theorem output_integrable (hu : Measurable U) {F : (K → ℝ) → ℝ} (hf : Bounded F) :
    Integrable (fun y => F y * Heat.density μ U 1 y) := by
  let := Heat.probability_observed μ hu 1
  have hi := hf.integrable (Heat.observed μ U 1)
  rw [Heat.observed_density _ hu one_pos,
    integrable_withDensity_iff (Heat.continuous_density μ hu _).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  simpa only [ENNReal.toReal_ofReal (Heat.density_pos μ hu one_pos _).le] using hi

theorem average (hu : Measurable U) (hv : Measurable V)
    {F : (K ⊕ L → ℝ) → ℝ} (hf : Bounded F) :
    (∫ y, ∫ z, F (Sum.elim y z) ∂Heat.observed (Heat.post μ U 1 y) V 1
       ∂Heat.observed μ U 1) =
      ∫ w, F w ∂Heat.observed μ (both U V) 1 := by
  let φ := (MeasurableEquiv.sumPiEquivProdPi (fun _ : K ⊕ L => ℝ)).symm
  have he (y : K → ℝ) (z : L → ℝ) : φ (y,z) = Sum.elim y z := by
    funext k
    cases k <;> rfl
  have hφ := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : K ⊕ L => ℝ)
  have hi := hφ.integrable_comp_of_integrable
    (output_integrable μ (measurable_both hu hv) hf)
  simp only [Function.comp_def] at hi
  rw [output_integral μ hu, output_integral μ (measurable_both hu hv),
    ← hφ.integral_comp' (fun z => F z * Heat.density μ (both U V) 1 z)]
  erw [integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  let := Heat.probability_post μ hu one_pos y
  dsimp only
  rw [output_integral _ hv,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change F (Sum.elim y z) * Heat.density (Heat.post μ U 1 y) V 1 z *
    Heat.density μ U 1 y = F (φ (y,z)) * Heat.density μ (both U V) 1 (φ (y,z))
  rw [density_both μ hu, mul_assoc, div_mul_cancel₀ _
    (Heat.density_pos μ hu one_pos _).ne', he]

end Joined

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
