module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Restriction
import all ONModel3D.StatisticalMechanics.LayerBridge.Patch.Approximate

/-! Every exterior indicator admits continuous exterior
approximants on each magnetic vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

open Cross.Plane (State value agrees)
open CenterPlane (observed observed_le dependsOn_of_observed)
open LayerBridge.Patch (exists_continuous_bounded_approx)

variable {t : Set (SpinConfiguration 2)} (ht : MeasurableSet[observed 2 (exterior h)] t)

include ht in
theorem exterior_approximate :
    ∃ U : ℕ → Exterior h, (∀ n, ‖(U n).val‖ ≤ 1) ∧
      ∀ᵐ σ ∂vacuum, Tendsto (fun n => (U n).val σ) atTop
        (𝓝 (t.indicator (fun _ => (1:ℝ)) σ)) := by
  let τ := Classical.choice (nonempty_of_isProbabilityMeasure vacuum)
  let k := keep (exterior h) τ
  let ρ := vacuum.map k
  have : IsProbabilityMeasure ρ := ⟨by
    unfold ρ
    rw [Measure.map_apply k.continuous.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  let H := t.indicator (fun _ => (1:ℝ))
  have hm : Measurable[observed 2 (exterior h)] H := measurable_const.indicator ht
  have he (σ : SpinConfiguration 2) : |H σ| ≤ 1 := by
    by_cases hx : σ ∈ t <;> simp [H,hx]
  obtain ⟨G,hG,hg⟩ := exists_continuous_bounded_approx ρ
    (hm.mono (observed_le _ _) le_rfl) zero_le_one (.of_forall he)
  let U (n : ℕ) : Exterior h := ⟨(G n).comp k,fun _ _ h =>
    congrArg (G n) (dependsOn_keep (exterior _) τ h)⟩
  refine ⟨U,fun n => (ContinuousMap.norm_le _ zero_le_one).mpr fun σ => ?_,?_⟩
  · rw [Real.norm_eq_abs]
    exact hG n _
  filter_upwards [ae_of_ae_map k.continuous.measurable.aemeasurable hg] with σ hσ
  have hh : H (k σ) = H σ :=
    dependsOn_of_observed hm fun _ hx => keep_mem τ σ hx
  change Tendsto _ _ (𝓝 (H σ))
  rw [← hh]
  exact hσ

theorem approximate_part (x : State) {ε : ℝ} (he : 0 < ε) :
    ∃ U : Exterior h, dist (restrict (exterior_observed ht) x) (outside U x) ≤ ε := by
  let y := restrict (exterior_observed ht) x
  obtain ⟨U,hb,hU⟩ := exterior_approximate ht
  let G (n : ℕ) : Split.readings := ⟨(U n).val,outside_depends (U n)⟩
  let H := t.indicator (fun _ => (1:ℝ))
  have hz : (∫ σ, (value y σ - H σ * value x σ)^2 ∂vacuum) = 0 := by
    refine Eq.trans (integral_congr_ae (g := fun _ => (0:ℝ)) ?_) (integral_zero ..)
    filter_upwards [restrict_ae (exterior_observed ht) x] with σ hσ
    change (value (restrict (exterior_observed ht) x) σ - _ * _)^2 = _
    rw [hσ]
    by_cases hm : σ ∈ t <;> simp [H,hm]
  have hk := Split.angle_error y x G (H := H) hb hU
  rw [hz] at hk
  obtain ⟨n,hn⟩ := (hk.eventually_le_const (sq_pos_of_pos he)).exists
  refine ⟨U n,(sq_le_sq₀ dist_nonneg he.le).mp ?_⟩
  rw [dist_eq_norm,← Cross.Plane.embed.norm_map,map_sub,← real_inner_self_eq_norm_sq,L2.inner_def]
  refine Eq.trans_le (integral_congr_ae ?_) hn
  filter_upwards [Lp.coeFn_sub (Cross.Plane.embed y) (Cross.Plane.embed (outside (U n) x)),
    agrees y,outside_ae (U n) x] with σ hs hy hu
  rw [Real.inner_apply,hs,Pi.sub_apply,hy,hu,Pi.mul_apply,sq]

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
