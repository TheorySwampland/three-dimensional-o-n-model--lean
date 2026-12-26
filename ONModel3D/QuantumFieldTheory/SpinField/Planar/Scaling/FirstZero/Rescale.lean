module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Leading.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Euler
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Higher.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact

/-! A common positive multiplier rescales the reciprocal squared
zero by its square. In the lattice change of variables the source
already includes the volume factor, leaving only the ratio of norms. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical Collision Filter MeasureTheory NonGaussian
open scoped Topology ComplexConjugate

variable {μ : FieldLaw 2} {A : Source}

private theorem leading_mul {f g : ℂ → ℂ} (hf : ContinuousAt f 0) (h0 : f 0 ≠ 0)
    {c : ℝ} (hc : 0 < c) (he : ∀ t, g t = f (t * c)) : leading g = c ^ 2 * leading f := by
  have hp := pow_pos hc 2
  have hz (u : ℝ) : g (Complex.I / Real.sqrt (c^2 * u)) = f (Complex.I / Real.sqrt u) := by
    rw [he,Real.sqrt_mul hp.le,Real.sqrt_sq hc.le,Complex.ofReal_mul,
      div_mul_eq_div_div_swap,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc.ne')]
  refine le_antisymm (leading_le (mul_nonneg hp.le (leading_nonneg _)) ?_) ?_
  · intro u hu h
    apply (div_le_iff₀' hp).mp
    apply le_leading hf h0 (div_pos hu hp)
    rw [← hz, mul_div_cancel₀ _ hp.ne', h]
  · have hg : ContinuousAt g 0 := by
      have hm : Tendsto (fun t : ℂ => t * c) (𝓝 0) (𝓝 0) := by
        simpa only [zero_mul,id] using (tendsto_id (α := ℂ) (x := 𝓝 0)).mul_const (c : ℂ)
      simpa only [ContinuousAt,funext he,zero_mul,Function.comp_def] using hf.tendsto.comp hm
    have hg0 : g 0 ≠ 0 := by rwa [he,zero_mul]
    refine (le_div_iff₀' hp).mp (leading_le (div_nonneg (leading_nonneg _) hp.le) ?_)
    intro u hu h
    exact (le_div_iff₀' hp).mpr (le_leading hg hg0 (mul_pos hp hu) ((hz u).trans h))

private theorem continuous_integrand (A : Source) (t : ℂ) :
    Continuous (fun ω => Complex.exp (t * amplitude A ω)) :=
  (continuous_const.mul ((continuous_magnetic (A 0)).add
    (Complex.continuous_conj.comp (continuous_magnetic (A 1))))).cexp

private theorem amp_smul (A : Source) (c : ℝ) (ω : Field 2) :
    amplitude A (c • ω) = (c : ℂ) * amplitude A ω := by
  simp only [amplitude,magnetic_smul,map_mul,Complex.conj_ofReal,mul_add]

theorem first_smul (hg : ContinuousAt (generator μ A) 0) {c : ℝ} (hc : 0 < c) :
    first (μ.map (fun ω => c • ω)) A = c ^ 2 * first μ A := by
  rw [first_eq_leading,first_eq_leading]
  refine leading_mul hg (by simp) hc fun t => ?_
  rw [generator,ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_const_smul c).measurable.aemeasurable
      (continuous_integrand A t).aestronglyMeasurable,generator]
  simp only [amp_smul,mul_assoc]

theorem first_source_smul (hg : ContinuousAt (generator μ A) 0) {c : ℝ} (hc : 0 < c) :
    first μ (c • A) = c ^ 2 * first μ A := by
  rw [first_eq_leading,first_eq_leading]
  refine leading_mul hg (by simp) hc fun t => ?_
  simp only [generator,amplitude,Pi.smul_apply,magnetic_smul_test,map_mul,
    Complex.conj_ofReal,mul_add,mul_assoc]

variable {ν : State} {S : LatticeFamily} {p : RealTest}

private theorem raw_amp (hS : IsRawField S) (r a : Spacing) (A : Source)
    (σ : SpinConfiguration 2) :
    amplitude (rescale r A) (S a σ) = amplitude A (S (Dilation.mesh r a) σ) := by
  have he (i : Fin (2 : ℕ+)) (j : Fin 2) :
      componentTest (N := 2) i (rescale r A j) = r.val ^ 3 • Dilation.pull r (componentTest i (A j)) :=
    (SchwartzMap.postcompCLM
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ)))).map_smul
      (r.val ^ 3) (Dilation.probe r (A j))
  simp only [amplitude,magnetic,Dilation.raw hS,he,map_smul,smul_eq_mul]

private theorem generator_law (ν : State) (hS : IsRawField S) (z : UnitFn) (a : Spacing)
    (A : Source) (t : ℂ) :
    generator (law ν S z a) A t =
      ∫ σ, Complex.exp (t * ((z a).val * amplitude A (S a σ))) ∂ν.toMeasure := by
  rw [generator,law,ProbabilityMeasure.toMeasure_map,
    integral_map ((lattice_scaled hS z a).1.aemeasurable)
      (continuous_integrand A t).aestronglyMeasurable]
  simp only [amp_smul]

theorem parameter_rescale (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) {A : Source} (ha : Valid A) (r : Spacing) :
    ∀ᶠ a in atBot, parameter ν S p (rescale r A) a =
      (probeNorm ν S p (Dilation.mesh r a) / probeNorm ν S p a) ^ 2 *
        parameter ν S p A (Dilation.mesh r a) := by
  have hpos := probe_pos hν hS hp
  filter_upwards [hpos,(Dilation.tendsto_mesh r).eventually hpos] with a h₁ h₂
  rw [parameter,parameter,first_eq_leading,first_eq_leading]
  refine leading_mul (continuous_generator (law_regular hν hS _ _) ha).continuousAt
    (by simp) (div_pos h₂ h₁) fun t => ?_
  have he : (probeNorm ν S p (Dilation.mesh r a) / probeNorm ν S p a) *
      (probeUnit ν S p (Dilation.mesh r a)).val = (probeUnit ν S p a).val := by
    simp only [probeUnit,dite_eq_left h₁,dite_eq_left h₂,div_eq_mul_inv]
    rw [mul_comm (probeNorm ν S p (Dilation.mesh r a)), mul_assoc, mul_inv_cancel₀ h₂.ne',mul_one]
  rw [generator_law ν hS,generator_law ν hS]
  simp only [raw_amp hS,← he,Complex.ofReal_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
