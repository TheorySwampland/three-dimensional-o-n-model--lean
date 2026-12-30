module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Screen.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Compress.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Spin

/-! Replacing the two regional spins by their conditional cell
draws leaves any bounded test of the exterior and panel nearly
unchanged. The exterior set may be infinite. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open Equator.Window Ramp
open Ramp.White (Sample same)
open NonGaussian (betaChi)
open Recovery.Relay.Label
open Thermal.Infrared.Panel.Coupling (spins)
open Recovery.Cell (information information_le measurable_local)
open Recovery.Block.Compact (Joint)
open Recovery.Block.Variation (project)
open StatisticalMechanics
open scoped Classical Topology

namespace Screen

variable {ν : ProbabilityMeasure Patch.Spin} {X d : ℝ} {U : Ramp.Panel}
    {A B D : Set Site} {I J : Type} {u : Patch.Spin → I} {v : Patch.Spin → J}
    {f : Output U × Patch.Spin → ℝ}

theorem statistic_local (X : ℝ) (hU : (U.support : Set Site) ⊆ A ∪ B)
    (hf : Measurable f) (hd : ∀ w, DependsOn (fun σ => f (w,σ)) D) :
    Measurable[(information A).prod ((information B).prod (information D))]
      (statistic A U X f) := by
  obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure vacuum
  let lift := fun q : Patch.Spin × (Patch.Spin × Patch.Spin) =>
    (keep A τ q.1,(keep B τ q.2.1,keep D τ q.2.2))
  have hk (R : Set Site) : Measurable[information R] (keep R τ) :=
    measurable_local (keep R τ).continuous.measurable (dependsOn_keep R τ)
  have hl : Measurable[(information A).prod ((information B).prod (information D))] lift :=
    ((hk A).comp measurable_fst).prodMk (((hk B).comp measurable_snd.fst).prodMk
      ((hk D).comp measurable_snd.snd))
  have he : statistic A U X f = statistic A U X f ∘ lift := by
    funext q
    refine integral_congr_ae (.of_forall fun w => ?_)
    have hu : sensors A U X (q.2.1,(q.1,w)) =
        sensors A U X ((lift q).2.1,((lift q).1,w)) := by
      apply view_local X U w
      intro x hx
      by_cases ha : x ∈ A
      · simp only [paste,lift,keep_mem _ _ ha]
      have hb := (hU hx).resolve_left ha
      simp [paste,lift,keep,ha,hb]
    dsimp only
    rw [hu]
    exact hd _ fun _ h => (keep_mem _ _ h).symm
  rw [he]
  exact (statistic_measurable _ _ hf).comp hl

variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

def Accurate (A E : Set Site) (u : Patch.Spin → I) (d : ℝ) : Prop :=
  Measurable[information A] u ∧
    ∃ H, Joint vacuum (information A) (information E) H ∧
      (∫ q, |H q - Recovery.Block.Variation.project vacuum u H q| ∂vacuum.prod vacuum) ≤ d

theorem models (hν : IsFreeBoundaryState betaChi ν)
    (X : ℝ) (hU : (U.support : Set Site) ⊆ A ∪ B)
    (hu : Accurate A (B ∪ D) u d) (hv : Accurate B (A ∪ D) v d) :
    Compress.Models (observation ν X U) D (fun σ => (u σ,v σ)) (model A U X u v) (d+d) := by
  obtain ⟨hu,K,hK,hk⟩ := hu
  obtain ⟨hv,H,hH,hh⟩ := hv
  rw [← spin_information_union] at hK hH
  intro f hf hb hd
  have he := pair_resample (information_le _) (information_le _) (information_le _)
    hu hv hK hH (statistic_local X hU hf hd) (statistic_bound A X hb)
  rw [actual_integral A X ν hf hb,free_unique hν NonGaussian.Threshold.free_at_chi]
  simp_rw [model_integral A X u v hf hb]
  exact he.trans (add_le_add hk hh)

end Screen

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
