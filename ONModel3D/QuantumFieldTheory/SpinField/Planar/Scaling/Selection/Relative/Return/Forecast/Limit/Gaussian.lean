module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Forecast.Limit.Density
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integrate over the weakly converging spins at each fixed standard
Gaussian sample, then remove the common Gaussian envelope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast

open Filter MeasureTheory StatisticalMechanics Finset StatisticalMechanics.FixedCenter.Five
open scoped Topology
open Equator.Window.Ramp

local notation "Noise" => White.Tag → Channel.Vector

theorem continuous_white_record (X : ℝ) : Continuous (White.record X) :=
  continuous_fst.prodMk (continuous_pi fun j =>
    ((White.continuous_signal X j).comp continuous_fst).add
      ((continuous_apply j).comp continuous_snd))

def gaussianEnvelope (X : ℝ) (D : Finset White.Tag) (z : Noise) : ℝ :=
  ∑ j ∈ D, ∑ k : Fin 2, (Real.sqrt (j.2 / X) * |z j k| + (3/2) * (Real.sqrt (j.2 / X))^2)

theorem gaussianEnvelope_integrable (X : ℝ) (D : Finset White.Tag) :
    Integrable (gaussianEnvelope X D) White.noise := by
  unfold gaussianEnvelope
  refine integrable_finsetSum D (fun j _ => ?_)
  refine integrable_finsetSum univ (fun k _ => ?_)
  have hp := measurePreserving_eval_infinitePi (fun _ : White.Tag => Heat.noise (Fin 2)) j
  have h := hp.integrable_comp_of_integrable ((Heat.integrable_noise (Fin 2)).eval k)
  exact (h.abs.const_mul _).add (integrable_const _)

theorem envelope_record (X : ℝ) (D : Finset White.Tag) (p : White.Sample) :
    White.envelope X D (White.record X p) ≤ gaussianEnvelope X D p.2 := by
  unfold White.envelope gaussianEnvelope
  apply sum_le_sum
  intro j hj
  apply sum_le_sum
  intro k hk
  have hs : |White.signal X j p.1 k| ≤ Real.sqrt (j.2 / X) := by
    have h : |(p.1 j.1).val k| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ k).trans_eq (norm_eq_of_mem_sphere _)
    change |Real.sqrt (j.2 / X) * (p.1 j.1).val k| ≤ _
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h
  let a := Real.sqrt (j.2 / X)
  change a * |White.signal X j p.1 k + p.2 j k| + a^2/2 ≤ a * |p.2 j k| + (3/2)*a^2
  calc
    _ ≤ a * (a + |p.2 j k|) + a^2/2 :=
      add_le_add (mul_le_mul_of_nonneg_left
        ((abs_add_le (White.signal X j p.1 k) (p.2 j k)).trans (add_le_add hs le_rfl))
        (Real.sqrt_nonneg _)) le_rfl
    _ = _ := by ring

theorem tendsto_whiteIntegral {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → Channel.State} {ν : Channel.State} (hu : Tendsto u l (𝓝 ν))
    (X : ℝ) {F : Channel.State × White.Sample → ℝ} (hF : Continuous F)
    (hFm : ∀ μ, Measurable (fun p => F (μ,p)))
    {b : Noise → ℝ} (hi : Integrable b White.noise)
    (hb : ∀ μ σ z, ‖F (μ,White.record X (σ,z))‖ ≤ b z) :
    Tendsto (fun i => ∫ p, F (u i,p) ∂White.law (u i) X) l
      (𝓝 (∫ p, F (ν,p) ∂White.law ν X)) := by
  let K (μ : Channel.State) (p : White.Sample) := F (μ,White.record X p)
  have hK (μ : Channel.State) : Measurable (K μ) :=
    (hFm μ).comp (White.measurable_record X)
  have he (μ : Channel.State) :
      (∫ p, F (μ,p) ∂White.law μ X) = ∫ z, ∫ σ, K μ (σ,z) ∂μ.toMeasure ∂White.noise := by
    rw [White.law,integral_map (White.measurable_record X).aemeasurable
      (hFm μ).aestronglyMeasurable]
    exact integral_prod_symm _ ((hi.comp_snd μ.toMeasure).mono' (hK μ).aestronglyMeasurable
      (.of_forall fun p => hb μ p.1 p.2))
  simp_rw [he]
  refine tendsto_integral_filter_of_dominated_convergence b
    (.of_forall fun i => (hK (u i)).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable)
    (.of_forall fun i => .of_forall fun z => ?_) hi (.of_forall fun z => ?_)
  · simpa only [probReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ := (u i).toMeasure) (.of_forall fun σ => hb (u i) σ z))
  · exact tendsto_integral_joint hu hu
      ⟨fun q => K q.1 (q.2,z),hF.comp
        (continuous_fst.prodMk ((continuous_white_record X).comp
          (continuous_snd.prodMk continuous_const)))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Forecast
end
