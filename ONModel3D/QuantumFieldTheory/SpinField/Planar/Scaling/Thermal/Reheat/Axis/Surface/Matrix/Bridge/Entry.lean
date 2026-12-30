module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Bridge.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Reveal
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Markov reflection makes the conditional square exact in every infinite row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Bridge

open Filter MeasureTheory Set
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open CenterPlane
open UniqueCFT.Entropy
open Equator.Plane (Bit data layer block)
open Equator.Plane.Bridge (Config Row hit area observed_hit measurable_hit agree entry pair
  continuous_pair decompose)
open Stiffness.Markov (level lower upper given mirror reindex)
open scoped Topology

open Stiffness.Markov (given_mul given_mirror mirror_measurable)
open Equator.Plane.Bridge.Bits (root integrable_root dominate chain revealed measurable_root)

variable (β : Length.Band) {s t : Finset Bit} {F : Config → ℝ} {p : ℕ → Finset Bit}
local notation "rowLaw" => (XY.freeState β)

theorem conditional_square (hc : Continuous F)
    (hd : DependsOn F (lower 0 0)) :
    (XY.freeState β).toMeasure[pair F | observed 2 (level 0 0)] =ᵐ[(XY.freeState β).toMeasure]
      fun σ => (given rowLaw (level 0 0) F σ)^2 := by
  have h := Surface.Plane.phase β
  let G := fun σ => F (reindex (mirror 0 0) σ)
  have hF : Integrable F (XY.freeState β).toMeasure := hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hG : Integrable G (XY.freeState β).toMeasure :=
    (hc.comp (reindex _).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi : Integrable (F * G) (XY.freeState β).toMeasure :=
    (hc.mul (hc.comp (reindex _).continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hf := (measurable_observed hc.measurable hd).stronglyMeasurable
  have hg : StronglyMeasurable[observed 2 (upper 0 0)] G := mirror_measurable hf
  have he := given_mul (Surface.Plane.positive β) h hF hf hG hg hi
  have hr : given rowLaw (level 0 0) G =ᵐ[(XY.freeState β).toMeasure] given rowLaw (level 0 0) F :=
    given_mirror (Surface.Plane.positive β) h hF
  have hq : pair F = F * G := funext fun _ => mul_comm _ _
  rw [hq]
  filter_upwards [he,hr] with σ hσ hr'
  exact hσ.trans (by rw [Pi.mul_apply,hr',sq])

theorem conditional_root (hc : Continuous F)
    (hd : DependsOn F (lower 0 0)) (hp : ∀ σ, 0 < F σ) :
    (fun σ => Real.sqrt ((XY.freeState β).toMeasure[pair F | observed 2 (level 0 0)] σ)) =ᵐ[(XY.freeState β).toMeasure]
      given rowLaw (level 0 0) F := by
  have hh : 0 ≤ᵐ[(XY.freeState β).toMeasure] given rowLaw (level 0 0) F :=
    condExp_nonneg (.of_forall fun σ => (hp σ).le)
  filter_upwards [conditional_square β hc hd, hh] with σ he hf
  exact (congrArg Real.sqrt he).trans (Real.sqrt_sq hf)

theorem reduction_eq {F : Config → ℝ} {x y : Row s} (hf : Continuous F) (hw : Ratio β x y F)
    (h : LayerBridge.Surface.Updates β.val (area s) rowLaw) (ht : Disjoint s t) :
    reduction (data rowLaw) s t x y =
      ∫ σ in hit x, root rowLaw (pair F) (s ∪ t) σ ∂(XY.freeState β).toMeasure := by
  rw [reduction_apply,decompose x t (integrable_root (continuous_pair hf) _ _)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [entry,entry,hw h ht z]
  exact (Equator.Plane.Bridge.Bits.identity x z ((continuous_pair hf).integrable_of_hasCompactSupport
    (.of_compactSpace _))).symm

theorem root_limit (hc : Continuous F)
    (hd : DependsOn F (lower 0 0)) (hf : ∀ σ, 0 < F σ)
    (x : Row s) (hp : Monotone p) (ht : Tendsto p atTop atTop) :
    Tendsto (fun n => ∫ σ in hit x, root rowLaw (pair F) (s ∪ (p n \ s)) σ ∂(XY.freeState β).toMeasure)
      atTop (𝓝 (∫ σ in hit x, F σ ∂(XY.freeState β).toMeasure)) := by
  have he := tendsto_ae_condExp (ℱ := chain s hp) (μ := (XY.freeState β).toMeasure) (pair F)
  rw [revealed s hp ht] at he
  obtain ⟨M,hM⟩ := dominate (continuous_pair hc) rowLaw
  have hi : Integrable F (XY.freeState β).toMeasure := hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← setIntegral_condExp (observed_le 2 (level 0 0)) hi (observed_hit x)]
  refine tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun _ => (measurable_root ..).aestronglyMeasurable) (integrable_const M)
    (fun _ => ae_restrict_of_ae (hM _)) (ae_restrict_of_ae ?_)
  filter_upwards [he,conditional_root β hc hd hf] with σ he' hs
  change Tendsto _ _ (𝓝 (given rowLaw (level 0 0) F σ))
  rw [← hs]
  exact he'.sqrt

/-- The off-diagonal matrix element is an integral of one continuous
three-layer factor over a local event of the original spin law. -/
theorem matrix_entry (hc : Continuous F)
    (hd : DependsOn F (lower 0 0)) (hf : ∀ σ, 0 < F σ) {x y : Row s} (hw : Ratio β x y F) :
    localState (data rowLaw) s x y = ∫ σ in hit x, F σ ∂(XY.freeState β).toMeasure := by
  obtain ⟨q,hq,hq'⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset Bit)
  have h := (gibbs_iff_specification _ _).mp (XY.freeState_gibbs β.val) (area s)
  refine tendsto_nhds_unique ((tendsto_reduction_apply _ x y).comp hq') ?_
  exact (root_limit β hc hd hf x hq hq').congr' (.of_forall fun _ =>
    (reduction_eq β hc hw h disjoint_sdiff_self_right).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Bridge
end
