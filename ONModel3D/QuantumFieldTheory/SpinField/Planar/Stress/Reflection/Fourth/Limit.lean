module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Collar
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! # Passing a middle-wall event estimate to the punctured limit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Construction StatisticalMechanics NonGaussian MeasureTheory Filter
open scoped Topology

namespace Fourth

open WallGate.Angle

variable {q Q : ProbabilityMeasure (SpinConfiguration 2)} {t s n : ℕ}
    {φ : ℕ → ℕ} {X : Observable} {D d : ℝ}

theorem neighborhood_subset {U V : Finset Site} (h : U ⊆ V) : neighborhood U ⊆ neighborhood V :=
  Finset.union_subset_union h (Finset.union_subset_union
    (Finset.image_mono _ (incident_mono h)) (Finset.image_mono _ (incident_mono h)))

theorem wall_inside (h : 4 * t + 1 < s) (hn : s < n) :
    neighborhood (cubeWall s) ⊆ Arm.window t n := by
  have hm : cubeWall s ⊆ (box n \ box (4 * t)) \ cubeWall (4 * t + 1) := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨?_, fun ht => ?_⟩
    · exact Arm.window_mono t hn.le (Arm.window_wall (by omega) hx)
    · exact wall_disjoint_of_lt h x hx (Finset.mem_sdiff.mp ht).1
  have hl : neighborhood (cubeWall s) ⊆ box n :=
    (neighborhood_subset Finset.sdiff_subset).trans
      ((Critical.Activation.neighborhood_box _).trans (box_le_box hn))
  exact (Finset.subset_inter (neighborhood_subset hm) hl).trans (WallGate.outside_inside _ _)

theorem punctured_window (h : 4 * t + 1 < s) (hn : s < n) :
    ResamplesWindow betaChi (cubeWall s) (punctured t n) :=
  fun F => integral_resample_of_interior _ (wall_inside h hn) _ _ (observe F)

theorem tendsto_wall (h : 4 * t + 1 < s) (hφ : StrictMono φ)
    (hq : Tendsto (fun j => punctured t (φ j)) atTop (𝓝 q))
    (hx : IsBoundedObservable X) (hs : DependsOn X (cubeWall s : Set Site)) :
    Tendsto (fun j => ∫ σ, X σ ∂(punctured t (φ j)).toMeasure)
      atTop (𝓝 (∫ σ, X σ ∂q.toMeasure)) := by
  have hu : ∀ᶠ j in atTop, ResamplesWindow betaChi (cubeWall s) (punctured t (φ j)) :=
    (hφ.tendsto_atTop.eventually (eventually_gt_atTop s)).mono fun _ hn => punctured_window h hn
  have hc (F : C(SpinConfiguration 2, ℝ)) :=
    ((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto q).comp hq
  have hv : ResamplesWindow betaChi (cubeWall s) q := by
    intro F
    exact tendsto_nhds_unique ((hc (observe F)).congr' (hu.mono fun _ hm => hm F))
      (hc ⟨_, continuous_resample _ _ _⟩)
  obtain ⟨B, hb⟩ := hx.2
  have hb' (η) : ‖pull (cubeWall s) X η‖ ≤ B :=
    (Real.norm_eq_abs _).le.trans (hb _)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [eventually_forall_window tendsto_const_nhds hq hu hv B he] with j hj
  simpa only [dist_eq_norm, pull_eq hs] using hj _ (measurable_pull hx.1) hb'

theorem wallLoss_limit (h : 4 * t + 1 < s) (hφ : StrictMono φ)
    (hq : Tendsto (fun j => punctured t (φ j)) atTop (𝓝 q))
    (he : ∀ᶠ n : ℕ in atTop, WallLoss (punctured t n) Q s D d) :
    WallLoss q Q s D d := by
  intro F hm hs hv
  have hf : IsBoundedObservable F :=
    ⟨hm, 1, fun σ => by rcases hv σ with h | h <;> simp [h]⟩
  refine ge_of_tendsto (((tendsto_wall h hφ hq hf hs).const_mul D).add_const d) ?_
  filter_upwards [hφ.tendsto_atTop.eventually he] with j hj
  exact hj F hm hs hv

end Fourth

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
