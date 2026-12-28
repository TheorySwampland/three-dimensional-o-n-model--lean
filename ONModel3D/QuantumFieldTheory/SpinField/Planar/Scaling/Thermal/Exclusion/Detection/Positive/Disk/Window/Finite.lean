module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Window.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Window.Slice

/-! Strictly positive finite readings approximate any nonnegative
continuous reading, with norm convergence of the associated trials. -/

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

namespace Gibbs.Window

open Split (Mask Core Base Outer separate paste radial density rim trial readings actual)
open Cross.Plane (State value agrees)

variable {n : ℕ} (S : Mask h) (hn : h ≤ n)

def fixed : Angle := Classical.choice (nonempty_of_isProbabilityMeasure vacuum)

def finite (F : Observable) (n : ℕ) : Test (Patch n) :=
  ⟨fun q => F (fillRegion (square n) fixed q) + 1 / ((n:ℝ)+1),
    (F.continuous.comp (continuous_fill _ _)).add continuous_const⟩

theorem finite_pos {F : Observable} (hf : ∀ σ, 0 ≤ F σ) (n : ℕ) (q : Config (Patch n)) :
    0 < finite F n q :=
  add_pos_of_nonneg_of_pos (hf _) (by positivity)

theorem finite_bound (F : Observable) (n : ℕ) : ‖observable (finite F n)‖ ≤ ‖F‖ + 1 := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun σ => ?_
  let τ := fillRegion (square n) fixed (coord n σ)
  change ‖F τ + 1 / ((n:ℝ)+1)‖ ≤ _
  refine (norm_add_le ..).trans (add_le_add (F.norm_coe_le_norm τ) ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_self zero_le_one (by simp)

theorem finite_limit {F : Observable} (hf : DependsOn F (plane 0)) (σ : Angle) :
    Tendsto (fun n => observable (finite F n) σ) atTop (𝓝 (F σ)) := by
  have hx : Tendsto (fun n => fillRegion (square n) fixed (coord n σ))
      atTop (𝓝 (keep (plane 0) fixed σ)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_subset_box {i}] with n hn
    have hi := hn (Finset.mem_singleton_self i)
    by_cases hm : i ∈ plane 0
    · have he : i ∈ square n := Finset.mem_filter.mpr ⟨hi,hm⟩
      rw [keep_mem _ _ hm,fillRegion,dite_eq_left he]
      rfl
    have he : i ∉ square n := fun h => hm (Finset.mem_filter.mp h).2
    simp [keep,hm,fillRegion,he]
  have hF : F (keep (plane 0) fixed σ) = F σ := hf fun _ ht => keep_mem _ _ ht
  have ht := ((F.continuous.tendsto _).comp hx).add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [hF,add_zero] at ht
  exact ht

theorem finite_trials {F : Observable} (hf : DependsOn F (plane 0)) :
    Tendsto (fun n => vector h (finite F n)) atTop (𝓝 (trial h F)) :=
  trial_limit hf (G := fun n => ⟨observable (finite F n),on_plane _⟩)
    (finite_bound F) (finite_limit hf)

end Gibbs.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
