module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Clip

/-! Averaged posterior moments equal the raw moments on the same observation table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {ν : ProbabilityMeasure Ω} {S : I × Fin 2 → Ω → ℝ}
    {V : I → Axis → Fin 2 → Ω → ℝ} {i : I} {b : Axis}

local notation "Noise" => (I × Fin 2 → ℝ)

/-- The sample includes the latent configuration and all unit-variance noises. -/
def output (S : I × Fin 2 → Ω → ℝ) (p : Ω × Noise) : Noise :=
  fun u => S u p.1 + p.2 u

omit [Fintype I] in
theorem measurable_output (hS : ∀ u, Measurable (S u)) : Measurable (output S) :=
  Measurable.of_eval fun u => ((hS u).comp measurable_fst).add
    ((measurable_pi_apply u).comp measurable_snd)

def sample (ν : ProbabilityMeasure Ω) (S : I × Fin 2 → Ω → ℝ)
    (F : Ω × Noise → ℝ) (p : Ω × Noise) : ℝ :=
  posterior ν S (output S p) (fun ω => F (ω, output S p))

theorem integral_sample (hS : ∀ u, Measurable (S u))
    {F : Ω × Noise → ℝ} (hF : Measurable F)
    (hi : Integrable (fun p => F (p.1, output S p)) (ν.toMeasure.prod (Mesh.Grid.noise I))) :
    Integrable (sample ν S F) (ν.toMeasure.prod (Mesh.Grid.noise I)) ∧
    (∫ p, sample ν S F p ∂ν.toMeasure.prod (Mesh.Grid.noise I)) =
      ∫ p, F (p.1, output S p) ∂ν.toMeasure.prod (Mesh.Grid.noise I) := by
  have hj : Integrable (fun p => F (p.1, Heat.read (table S) 1 p))
      (ν.toMeasure.prod (Heat.noise (I × Fin 2))) := by
    simp only [read_one]
    exact hi
  let h (y : Noise) := posterior ν S y (fun ω => F (ω,y))
  have hu : Integrable h (volume.withDensity (fun y => ENNReal.ofReal (marginal ν S y))) := by
    rw [marginal_eq_density, ← Heat.observed_density _ (measurable_table hS) one_pos]
    simp only [h, posterior_eq_integral ν hS]
    exact Heat.integrable_integral_post (measurable_table hS) one_pos hF hj
  have hp := observed ν hS
  refine ⟨hp.integrable_comp_of_integrable hu, ?_⟩
  have he := integral_map hp.aemeasurable (f := h) (by rw [hp.map_eq]; exact hu.1)
  rw [hp.map_eq] at he
  exact he.symm.trans (bayes ν hS hF hi).symm

/-- The subtracted tails are measured in the generating law, so there
is no table-size penalty in the mean clipping error. -/
theorem clip_test {r : ℝ} (hr : 0 ≤ r) :
    Gap.Report.Test (Trim.clip r) r :=
  ⟨measurable_const.min (measurable_const.max measurable_id), Trim.clip_bound hr⟩

theorem clip_error_sq {r : ℝ} (hr : 0 < r) (z : ℝ) :
    |z - Trim.clip r z| ≤ z ^ 2 / r := by
  rw [Trim.clip_error hr.le, Trim.excess, le_div_iff₀ hr]
  split
  · rename_i h
    rw [mul_one, mul_one]
    nlinarith [sq_abs z, mul_le_mul_of_nonneg_right h.le (abs_nonneg z)]
  · rw [mul_zero, mul_zero, sub_self, zero_mul]
    exact sq_nonneg _

theorem sample_clip_point (hS : ∀ u, Measurable (S u)) {F : Ω × Noise → ℝ}
    (hF : ∀ y, Integrable (fun ω => F (ω, y)) ν.toMeasure)
    {r : ℝ} (hr : 0 < r) (p : Ω × Noise) :
    |sample ν S F p - sample ν S (Trim.clip r ∘ F) p| ≤
      sample ν S (fun z => |F z - Trim.clip r (F z)|) p := by
  let y := output S p
  let X := fun ω => F (ω, y)
  let Y := Trim.clip r ∘ X
  have hi (U : Ω → ℝ) (h : Integrable U ν.toMeasure) :
      Integrable (fun ω => U ω * likelihood S y ω) ν.toMeasure :=
    h.mul_bdd (measurable_likelihood hS y).aestronglyMeasurable (c := 1)
      (.of_forall fun ω => by rw [Real.norm_of_nonneg (likelihood_pos S y ω).le]
                              exact likelihood_le_one S y ω)
  have hx : Integrable X ν.toMeasure := hF _
  have hy : Integrable Y ν.toMeasure :=
    Integrable.of_bound ((clip_test hr.le).1.comp_aemeasurable
      hx.aemeasurable).aestronglyMeasurable r (.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact Trim.clip_bound hr.le _)
  change |posterior ν S y X - posterior ν S y Y| ≤ posterior ν S y (fun ω => |X ω - Y ω|)
  unfold posterior
  rw [← sub_div, ← integral_sub (hi X hx) (hi Y hy), abs_div, abs_of_pos (evidence_pos ν hS y)]
  apply div_le_div_of_nonneg_right _ (evidence_pos ν hS y).le
  simpa only [← sub_mul, abs_mul, abs_of_pos (likelihood_pos S y _)] using
    (abs_integral_le_integral_abs (μ := ν.toMeasure)
      (f := fun ω => X ω * likelihood S y ω - Y ω * likelihood S y ω))

theorem sample_clip_mean (hS : ∀ u, Measurable (S u)) {F : Ω × Noise → ℝ}
    (hm : Measurable F) (hF : ∀ y, Integrable (fun ω => F (ω, y)) ν.toMeasure)
    (hi : Integrable (fun p => F (p.1, output S p) ^ 2) (ν.toMeasure.prod (Mesh.Grid.noise I)))
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun p => |sample ν S F p - sample ν S (Trim.clip r ∘ F) p|)
        (ν.toMeasure.prod (Mesh.Grid.noise I)) ∧
    (∫ p, |sample ν S F p - sample ν S (Trim.clip r ∘ F) p|
      ∂ν.toMeasure.prod (Mesh.Grid.noise I)) ≤
      (∫ p, F (p.1, output S p) ^ 2 ∂ν.toMeasure.prod (Mesh.Grid.noise I)) / r := by
  let G (p : Ω × Noise) := |F p - Trim.clip r (F p)|
  have hg : Measurable G :=
    continuous_abs.measurable.comp (hm.sub ((clip_test hr.le).1.comp hm))
  let μ := ν.toMeasure.prod (Mesh.Grid.noise I)
  have hμ : Integrable (fun p => G (p.1, output S p)) μ :=
    (hi.div_const r).mono_nonneg
      (hg.comp (measurable_fst.prodMk (measurable_output hS))).aestronglyMeasurable
      (.of_forall fun _ => abs_nonneg _)
      (.of_forall fun _ => clip_error_sq hr _)
  obtain ⟨hj, he⟩ := integral_sample hS hg hμ
  have hs := measurable_fst.prodMk (measurable_output hS)
  have hx := (memLp_two_iff_integrable_sq (hm.comp hs).aestronglyMeasurable).mpr hi
  have hu := (integral_sample hS hm (hx.integrable (by norm_num))).1
  have hv := (integral_sample (ν := ν) hS ((clip_test hr.le).1.comp hm)
    (((clip_test hr.le).comp (hm.comp hs)).integrable μ)).1
  have hw := (hu.sub hv).abs
  refine ⟨hw, (integral_mono hw hj (sample_clip_point hS hF hr)).trans ?_⟩
  rw [he, ← integral_div]
  exact integral_mono hμ (hi.div_const r) fun _ => clip_error_sq hr _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
