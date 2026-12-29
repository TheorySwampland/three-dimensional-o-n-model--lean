module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Damping
public import Mathlib.MeasureTheory.Function.L2Space
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Energy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A finite diagonal boundary value gives an undamped spectral vector.
For spectral vectors the mixed boundary values converge by domination. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open MeasureTheory Filter Set QFTInfra.Foundation
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic
open scoped ComplexConjugate Topology ENNReal

variable {P : Point 2 → ℝ} {σ : Measure EnergyPoint} {X Y : EnergyPoint → ℂ}

private theorem continuous_heat (ε : ℝ) : Continuous (Reading.heat ε) := by
  unfold Reading.heat
  fun_prop

private theorem heat_tendsto (z : EnergyPoint) :
    Tendsto (fun ε : ℝ => Reading.heat ε z) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (fun ε => Reading.heat ε z) := by unfold Reading.heat; fun_prop
  have h : Tendsto (fun ε => Reading.heat ε z) (𝓝[>] 0) (𝓝 (Reading.heat 0 z)) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa only [Reading.heat, zero_mul, neg_zero, Real.exp_zero] using h

private theorem heat_square_integrable (h : Spectrum.Law P σ) (hc : Continuous X)
    (hb : ∃ B : ℝ, ∀ z, ‖X z‖ ≤ B) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun z => Reading.heat ε z * ‖X z‖ ^ 2) σ := by
  obtain ⟨B,hB⟩ := hb
  have hi : Integrable (Reading.heat ε) σ := h.integrable hε
  refine (hi.const_mul (B ^ 2)).mono' ((continuous_heat ε).mul
    (hc.norm.pow 2)).aestronglyMeasurable (.of_forall fun z => ?_)
  have hheat : 0 ≤ Reading.heat ε z := Real.exp_nonneg _
  change ‖Reading.heat ε z * ‖X z‖ ^ 2‖ ≤ B ^ 2 * Reading.heat ε z
  rw [Real.norm_of_nonneg (mul_nonneg hheat (sq_nonneg _)), mul_comm (B ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB z) 2) hheat

theorem memLp_of_heat_diagonal (h : Spectrum.Law P σ) (hc : Continuous X)
    (hb : ∃ B : ℝ, ∀ z, ‖X z‖ ≤ B) {a : ℂ}
    (ht : Tendsto (fun ε : ℝ => ∫ z, (Reading.heat ε z : ℂ) * (conj (X z) * X z) ∂σ)
      (𝓝[>] 0) (𝓝 a)) : MemLp X 2 σ := by
  let F (ε : ℝ) (z : EnergyPoint) := Reading.heat ε z * ‖X z‖ ^ 2
  have hF (ε : ℝ) (z : EnergyPoint) : 0 ≤ F ε z :=
    mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have he (ε : ℝ) : (∫ z, (Reading.heat ε z : ℂ) * (conj (X z) * X z) ∂σ) =
      ((∫ z, F ε z ∂σ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [F, Complex.ofReal_mul]
    rw [mul_comm (conj (X z)), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have ht' : Tendsto (fun ε : ℝ => ∫ z, F ε z ∂σ) (𝓝[>] 0) (𝓝 a.re) := by
    simpa only [Function.comp_def, he, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto a).comp ht
  have ht'' : Tendsto (fun ε : ℝ => ∫⁻ z, ENNReal.ofReal (F ε z) ∂σ)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal a.re)) := by
    refine ((ENNReal.continuous_ofReal.tendsto a.re).comp ht').congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
    exact ofReal_integral_eq_lintegral_ofReal (heat_square_integrable h hc hb hε) (.of_forall (hF ε))
  have hd (z : EnergyPoint) : Tendsto (fun ε : ℝ => ENNReal.ofReal (F ε z))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (‖X z‖ ^ 2))) := by
    simpa only [F, Function.comp_def, one_mul] using
      (ENNReal.continuous_ofReal.tendsto _).comp ((heat_tendsto z).mul tendsto_const_nhds)
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  refine ⟨(hc.norm.pow 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (.of_forall fun z => sq_nonneg ‖X z‖)).2 ?_⟩
  calc
    (∫⁻ z, ENNReal.ofReal (‖X z‖ ^ 2) ∂σ) =
        ∫⁻ z, liminf (fun ε : ℝ => ENNReal.ofReal (F ε z)) (𝓝[>] 0) ∂σ :=
      lintegral_congr fun z => (hd z).liminf_eq.symm
    _ ≤ liminf (fun ε : ℝ => ∫⁻ z, ENNReal.ofReal (F ε z) ∂σ) (𝓝[>] 0) :=
      lintegral_liminf_le fun ε => ((continuous_heat ε).mul (hc.norm.pow 2)).measurable.ennreal_ofReal
    _ = ENNReal.ofReal a.re := ht''.liminf_eq
    _ < ∞ := ENNReal.ofReal_lt_top

theorem heat_pair_tendsto (h : Spectrum.Law P σ) (hx : MemLp X 2 σ) (hy : MemLp Y 2 σ) :
    Tendsto (fun ε : ℝ => ∫ z, (Reading.heat ε z : ℂ) * (conj (X z) * Y z) ∂σ)
      (𝓝[>] 0) (𝓝 (∫ z, conj (X z) * Y z ∂σ)) := by
  let f (z : EnergyPoint) := conj (X z) * Y z
  have hf : Integrable f σ := hx.star.integrable_mul hy
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖f z‖) ?_ ?_ hf.norm ?_
  · exact .of_forall fun ε =>
      (Complex.continuous_ofReal.comp (continuous_heat ε)).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
    filter_upwards [Spectrum.energy h.cone] with z hz
    have hε' : 0 ≤ ε := (mem_Ioi.mp hε).le
    have hm : Reading.heat ε z ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hε' hz))
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ Reading.heat ε z from Real.exp_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) hm
  · refine .of_forall fun z => ?_
    simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using
      ((Complex.continuous_ofReal.tendsto 1).comp (heat_tendsto z)).mul tendsto_const_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
