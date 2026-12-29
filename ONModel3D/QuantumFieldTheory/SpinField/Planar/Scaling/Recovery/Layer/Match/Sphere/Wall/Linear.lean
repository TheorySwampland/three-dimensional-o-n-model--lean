module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Magnetic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Mean
import Mathlib.Tactic.Ring

/-! The mixed reading of one unbounded magnetic component and one
bounded continuous field test converges along the original filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Wall

open MeasureTheory StatisticalMechanics Critical Filter Scaling
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open NonGaussian (betaChi)
open Letter
open scoped Topology BoundedContinuousFunction
local notation "Ω" => SpinConfiguration 2
open Stress.Fixed.Construction

variable {l : Filter ℕ} {μ : FieldLaw 2} {ν : State} {S : LatticeFamily}

private theorem linear_clip (f : SpinTest 2) (G : Field 2 →ᵇ ℝ)
    {r : ℝ} (hr : 0 < r) {ρ : FieldLaw 2}
    (hi : Integrable (fun ω => (ω f)^2) ρ.toMeasure) :
    dist (∫ ω, ω f * G ω ∂ρ.toMeasure)
      (∫ ω, Trim.clip r (ω f) * G ω ∂ρ.toMeasure) ≤
      (∫ ω, (ω f)^2 ∂ρ.toMeasure) / r * ‖G‖ := by
  have he : Continuous (fun ω : Field 2 => ω f) := continuous_eval_const _
  have hu := (memLp_two_iff_integrable_sq he.aestronglyMeasurable).mpr hi
  have hc : Integrable (fun ω => Trim.clip r (ω f)) ρ.toMeasure := by
    have h : Continuous (fun ω : Field 2 => Trim.clip r (ω f)) :=
      continuous_const.min (continuous_const.max (continuous_eval_const f))
    exact .of_bound h.aestronglyMeasurable r (.of_forall fun _ =>
      (Real.norm_eq_abs _).trans_le (Trim.clip_bound hr.le _))
  have hb (ω) : ‖G ω‖ ≤ ‖G‖ := G.norm_coe_le_norm ω
  rw [dist_eq_norm,← integral_sub
    ((hu.integrable (by norm_num)).mul_bdd G.continuous.aestronglyMeasurable (.of_forall hb))
    (hc.mul_bdd G.continuous.aestronglyMeasurable (.of_forall hb)),
    ← integral_div,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hi.div_const _).mul_const _) (.of_forall fun ω => ?_)
  rw [← sub_mul,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul (Posterior.clip_error_sq hr _) (hb _) (norm_nonneg _) (by positivity)

theorem linear {U : ℕ → FieldLaw 2} (h : HasFieldLimit l U μ)
    (f : SpinTest 2) (G : Field 2 →ᵇ ℝ) :
    Tendsto (fun k => ∫ ω, ω f * G ω ∂(U k).toMeasure) l
      (𝓝 (∫ ω, ω f * G ω ∂μ.toMeasure)) := by
  have hv :
      Integrable (fun ω => (ω f)^2) μ.toMeasure ∧
      (∀ k, Integrable (fun ω => (ω f)^2) (U k).toMeasure) ∧
      Tendsto (fun k => ∫ ω, (ω f)^2 ∂(U k).toMeasure) l
        (𝓝 (∫ ω, (ω f)^2 ∂μ.toMeasure)) := by
    simpa only [mixedMoment,Fin.prod_const] using h.2 2 (fun _ => f)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let M := (∫ ω, (ω f)^2 ∂μ.toMeasure) + 1
  obtain ⟨r,hr⟩ := exists_gt (max 0 (M*‖G‖/(ε/3)))
  have hr' := (le_max_left _ _).trans_lt hr
  have he : M / r * ‖G‖ < ε/3 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hr',mul_comm (ε/3)]
    exact (div_lt_iff₀ (by positivity : 0 < ε/3)).mp ((le_max_right _ _).trans_lt hr)
  let H : Field 2 →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω => Trim.clip r (ω f))
    (continuous_const.min (continuous_const.max (continuous_eval_const f))) r
    (fun _ => (Real.norm_eq_abs _).trans_le (Trim.clip_bound hr'.le _))
  have hm : (∫ ω, (ω f)^2 ∂μ.toMeasure) < M := lt_add_one _
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.1 (H*G)
  filter_upwards [hv.2.2.eventually_lt_const hm,Metric.tendsto_nhds.mp ht (ε/3)
    (by positivity)] with k hk hh
  have h₁ := (linear_clip f G hr' (hv.2.1 k)).trans_lt
    ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk.le hr'.le) (norm_nonneg G)).trans_lt he)
  have h₂ := (linear_clip f G hr' hv.1).trans_lt
    ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm.le hr'.le) (norm_nonneg G)).trans_lt he)
  rw [dist_comm] at h₂
  refine (dist_triangle4 _ (∫ ω, (H*G) ω ∂(U k).toMeasure)
    (∫ ω, (H*G) ω ∂μ.toMeasure) _).trans_lt ?_
  exact (add_lt_add (add_lt_add h₁ hh) h₂).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Wall
end
