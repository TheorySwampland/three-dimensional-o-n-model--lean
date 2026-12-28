module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Mixture
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Integrable

/-! Gaussian output divergence and private processing through a given
spin record. The two inputs need not have compatible densities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher

open MeasureTheory Filter Finset
open Stress.Fixed.Construction.Posterior.Precision
open scoped Topology


open ProbabilityTheory InformationTheory StatisticalMechanics.FixedCenter.Five
open scoped ENNReal

private theorem ratio {E Y : Type} [MeasurableSpace E] [MeasurableSpace Y]
    {P Q R : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f g : Y → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₀ : ∀ y, 0 < f y) (hg₀ : ∀ y, 0 < g y)
    (hp : P = R.withDensity (fun y => ENNReal.ofReal (f y)))
    (hq : Q = R.withDensity (fun y => ENNReal.ofReal (g y)))
    {ν : Measure E} {u : E → Y} (hu : MeasurePreserving u ν P) :
    (klDiv P Q).toReal = ∫ x, Real.log (f (u x) / g (u x)) ∂ν := by
  let w := fun y => ENNReal.ofReal (f y / g y)
  have hw : Measurable w := (hf.div hg).ennreal_ofReal
  have he : P = Q.withDensity w := by
    rw [hp, hq, ← withDensity_mul R hg.ennreal_ofReal hw]
    refine congrArg (Measure.withDensity R) (funext fun y => ?_)
    rw [Pi.mul_apply, show w y = ENNReal.ofReal (f y / g y) from rfl,
      ← ENNReal.ofReal_mul (hg₀ y).le, mul_div_cancel₀ _ (hg₀ y).ne']
  have hPQ : P ≪ Q := he.symm ▸ withDensity_absolutelyContinuous _ _

  have hr := Measure.rnDeriv_withDensity Q hw
  rw [← he] at hr
  let L := fun y => Real.log (f y / g y)
  have hl : Measurable L := (hf.div hg).log
  have hd : llr P Q =ᵐ[P] L := by
    filter_upwards [hPQ.ae_le hr] with y hy
    rw [llr, hy, show w y = ENNReal.ofReal (f y / g y) from rfl,
      ENNReal.toReal_ofReal (div_pos (hf₀ y) (hg₀ y)).le]
  have ht := integral_map hu.aemeasurable (f := L) hl.aestronglyMeasurable
  rw [hu.map_eq] at ht
  rw [toReal_klDiv_of_measure_eq hPQ (by simp), integral_congr_ae hd]
  exact ht

variable {Ω K E : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [CompactSpace Ω] [OpensMeasurableSpace Ω] [Fintype K] [MeasurableSpace E]
    {S : K → Ω → ℝ} (μ ρ : ProbabilityMeasure Ω)

theorem cross_integrable (hs : ∀ i, Continuous (S i)) :
    Integrable (logOutput μ S) (ρ.toMeasure.prod (Heat.noise K)) := by
  obtain ⟨D, hd⟩ := signal_bound hs
  have hi : Integrable (fun ξ : K → ℝ => ∑ i, ξ i ^ 2) (Heat.noise K) :=
    integrable_finsetSum _ fun i _ => Heat.integrable_noise_sq i
  have h := (integrable_const |Real.log (normalizer K)|).add ((hi.comp_snd ρ.toMeasure).add
    (integrable_const (Fintype.card K * (2 * D) ^ 2)))
  exact h.mono' (measurable_logOutput μ (fun i => (hs i).measurable)).aestronglyMeasurable
    (.of_forall fun p => (Real.norm_eq_abs _).trans_le (log_bound μ hs hd p))


def reading (μ : ProbabilityMeasure Ω) (S : K → Ω → ℝ) :=
  Heat.observed μ.toMeasure (signal S) 1

def score (μ ρ : ProbabilityMeasure Ω) (S : K → Ω → ℝ) :=
  ∫ p, logOutput μ S p ∂ρ.toMeasure.prod (Heat.noise K)

theorem output (hs : ∀ i, Continuous (S i)) :
    (klDiv (reading ρ S) (reading μ S)).toReal = energy ρ S - score μ ρ S := by
  have hm := measurable_signal fun i => (hs i).measurable
  have hρ := Heat.probability_observed ρ.toMeasure hm 1
  have hμ := Heat.probability_observed μ.toMeasure hm 1
  have he : MeasurePreserving (report S) (ρ.toMeasure.prod (Heat.noise K)) (reading ρ S) :=
    ⟨Heat.measurable_read hm _, rfl⟩
  unfold reading
  rw [ratio (Heat.continuous_density ρ.toMeasure hm 1).measurable
      (Heat.continuous_density μ.toMeasure hm 1).measurable
      (Heat.density_pos ρ.toMeasure hm zero_lt_one) (Heat.density_pos μ.toMeasure hm zero_lt_one)
      (Heat.observed_density ρ.toMeasure hm zero_lt_one)
      (Heat.observed_density μ.toMeasure hm zero_lt_one) he,
    energy, score, ← integral_sub (integrable_logOutput ρ hs) (cross_integrable μ ρ hs)]
  exact integral_congr_ae (ae_of_all _ fun p => Real.log_div
    (Heat.density_pos ρ.toMeasure hm zero_lt_one _).ne'
    (Heat.density_pos μ.toMeasure hm zero_lt_one _).ne')

omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] in
theorem factor_reading {Z : Ω → E} (hz : Measurable Z)
    {W : E → K → ℝ} (hw : Measurable W) (he : ∀ x, signal S x = W (Z x)) :
    reading μ S = Heat.observed (μ.toMeasure.map Z) W 1 := by

  have hp := Measure.map_prod_map μ.toMeasure (Heat.noise K) hz measurable_id
  rw [Measure.map_id] at hp
  rw [reading, Heat.observed, Heat.observed, hp,
    Measure.map_map (Heat.measurable_read hw _) (hz.prodMap measurable_id)]
  exact congrArg (Measure.map · _) (funext fun p => by simp [Heat.read, he])

omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] in
theorem through {Z : Ω → E} (hz : Measurable Z)
    {W : E → K → ℝ} (hw : Measurable W) (he : ∀ x, signal S x = W (Z x)) :
    klDiv (reading ρ S) (reading μ S) ≤ klDiv (ρ.toMeasure.map Z) (μ.toMeasure.map Z) := by
  rw [factor_reading ρ hz hw he, factor_reading μ hz hw he, Heat.observed, Heat.observed]
  apply (klDiv_map_le _ _ (Heat.measurable_read hw 1)).trans
  rw [← Measure.compProd_const, ← Measure.compProd_const, klDiv_compProd_left]

theorem bound {Z : Ω → E} (hs : ∀ i, Continuous (S i))
    (hz : Measurable Z) {W : E → K → ℝ} (hw : Measurable W)
    (he : ∀ x, signal S x = W (Z x)) :
    ENNReal.ofReal (energy ρ S - score μ ρ S) ≤
      klDiv (ρ.toMeasure.map Z) (μ.toMeasure.map Z) := by
  rw [← output μ ρ hs]
  exact ENNReal.ofReal_toReal_le.trans (through μ ρ hz hw he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher
end
