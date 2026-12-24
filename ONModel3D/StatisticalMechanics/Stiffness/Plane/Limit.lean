module

public import ONModel3D.StatisticalMechanics.Stiffness.Plane.Volume
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.TwoPoint

/-! Every finite part of the plane sum keeps its bound in the infinite free
state, along regions symmetric under the mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.PlaneSum

open Filter MeasureTheory PhaseDiagram XY
open scoped InnerProductSpace Topology

variable {β : ℝ}

theorem continuous_sinePair (x y u v : Site) :
    Continuous fun ν : ProbabilityMeasure (SpinConfiguration 2) =>
      ∫ σ, sine x y σ * sine v u σ ∂ν.toMeasure :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_, (continuous_sine x y).mul (continuous_sine v u)⟩ : C(SpinConfiguration 2, ℝ))

theorem free_bound (hβ : 0 ≤ β) (i : Fin 3) {S : Finset Site} (hS : ∀ z ∈ S, z i = 0)
    {u v : Site} (hu : u i ≤ 0) (hv : v i ≤ 0) :
    ∑ z ∈ S, β * |∫ σ, sine z (z + Pi.single i 1) σ * sine v u σ ∂(freeState β).toMeasure| ≤
      spinTwoPoint (freeState β) ((fold i).mirror v - u) := by
  rw [← integral_spin_inner_eq (freeState_stationary hβ)]
  have ht := tendsto_freeLaw hβ (fold i).covers
  have hl : Continuous fun ν : ProbabilityMeasure (SpinConfiguration 2) =>
      ∑ z ∈ S, β * |∫ σ, sine z (z + Pi.single i 1) σ * sine v u σ ∂ν.toMeasure| :=
    continuous_finsetSum _ fun z _ => continuous_const.mul (continuous_sinePair _ _ _ _).abs
  have hr : Continuous fun ν : ProbabilityMeasure (SpinConfiguration 2) =>
      ∫ σ, ⟪(σ u).val, (σ ((fold i).mirror v)).val⟫_ℝ ∂ν.toMeasure :=
    ProbabilityMeasure.continuous_integral_continuousMap
      (⟨_, continuous_spin_inner 2 _ _⟩ : C(SpinConfiguration 2, ℝ))
  refine le_of_tendsto_of_tendsto ((hl.tendsto _).comp ht) ((hr.tendsto _).comp ht) ?_
  filter_upwards [(fold i).covers (insert u (insert v S))] with r h
  exact volume_bound hβ i ((fold i).region_closed r) hS
    (fun z hz => h (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)))
    (h (Finset.mem_insert_self _ _))
    (h (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hu hv

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.PlaneSum
end
