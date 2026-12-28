module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Plane.Bond
import ONModel3D.StatisticalMechanics.PhaseDiagram.Exterior
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Bond reflection positivity extends from finite plane readings to
the whole observed L² plane, including arbitrary signed vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Plane

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical InnerProductSpace Topology
open CenterPlane (observed_le)
open NonGaussian.Threshold (free_at_chi)
open Transfer (plane)
open Wall (Observable vacuum)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)


def functions : Submodule ℝ Observable where
  carrier := {X | DependsOn (X : Observable) (plane 0)}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun {_ _} hx hy _ _ e => congrArg₂ (· + ·) (hx e) (hy e)
  smul_mem' := fun c _ hx _ _ e => congrArg (c • ·) (hx e)

theorem dense : Dense (functions.map Disk.project0.toLinearMap : Set State) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot]
  refine Disk.detect x 1 (fun _ => zero_lt_one) fun X hX => ?_
  rw [one_mul,real_inner_comm]
  exact hx _ ⟨X,hX,rfl⟩

private theorem finite {A : Set Site} (ha : A.Finite) (hs : A ⊆ plane 0)
    (X : Observable) (hx : DependsOn X A) :
    0 ≤ ∫ σ, X σ * X (σ ∘ axisReflection 2 (-1)) ∂vacuum := by
  have hb : A ⊆ {z : Site | (-1:ℤ) ≤ 2 * z 2} := by
    intro z hz
    have he : z 2 = 0 := hs hz
    change (-1:ℤ) ≤ 2 * z 2
    omega
  exact (NonGaussian.Threshold.reflected free_at_chi).1.axis 2 (-1) _ ha hb _
    ⟨X.continuous.measurable,square_integrable X,hx⟩

private theorem test_nonneg (X : Observable) (hx : DependsOn X (plane 0)) :
    0 ≤ ∫ σ, X σ * X (σ ∘ axisReflection 2 (-1)) ∂vacuum := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw 2)
  let τ : SpinConfiguration 2 := fun _ => s
  let Z (r : ℕ) : Observable :=
    ⟨fun σ => X (fillRegion (box r) τ (fun i => σ i.val)),
      X.continuous.comp ((continuous_fill _ _).comp (continuous_pi fun i => continuous_apply i.val))⟩
  let R := fun σ : SpinConfiguration 2 => σ ∘ axisReflection 2 (-1)
  have hc : Continuous R := continuous_pi fun z => continuous_apply _
  have hz (σ : SpinConfiguration 2) : Tendsto (fun r => Z r σ) atTop (𝓝 (X σ)) :=
    (X.continuous.tendsto σ).comp (tendsto_truncation τ σ)
  have ht : Tendsto (fun r => ∫ σ, Z r σ * Z r (R σ) ∂vacuum) atTop
      (𝓝 (∫ σ, X σ * X (R σ) ∂vacuum)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖X‖ * ‖X‖)
      (fun r => ((Z r).continuous.fun_mul ((Z r).continuous.comp hc)).aestronglyMeasurable)
      (integrable_const _) ?_ (.of_forall fun σ => (hz σ).mul (hz (R σ)))
    refine fun r => .of_forall fun σ => ?_
    rw [norm_mul]
    exact mul_le_mul (X.norm_coe_le_norm _) (X.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  refine ge_of_tendsto ht (.of_forall fun r => ?_)
  refine finite ((box r).finite_toSet.inter_of_right (plane 0)) Set.inter_subset_left (Z r) ?_
  intro σ ω e
  apply hx
  intro x hx'
  by_cases he : x ∈ box r
  · simpa only [fillRegion,dite_eq_left he] using e x ⟨hx',he⟩
  · simp only [fillRegion,dite_eq_right he]

private theorem reflected_preserving :
    MeasurePreserving (fun σ : SpinConfiguration 2 => σ ∘ axisReflection 2 (-1))
      vacuum vacuum :=
  Critical.HasCubicSymmetry.axis (NonGaussian.Threshold.reflected free_at_chi).1.cubic
    Transfer.phase.stationary 2 (-1)

private theorem projected_nonneg (X : Observable) (hx : DependsOn X (plane 0)) :
    0 ≤ ⟪heat (Disk.project0 X),Disk.project0 X⟫_ℝ := by
  have hv : value (Disk.project0 X) =ᵐ[vacuum] X := by
    refine (Disk.projected X).trans ?_
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (observed_le 2 _)
      (Stiffness.Markov.stronglyMeasurable_of_dependsOn hx) (Wall.integrable X))
  rw [form]
  refine (test_nonneg X hx).trans_eq (integral_congr_ae ?_)
  filter_upwards [hv,reflected_preserving.quasiMeasurePreserving.ae hv] with σ ha hb
  exact (mul_comm ..).trans (congrArg₂ (· * ·) hb.symm ha.symm)

theorem nonneg (x : State) : 0 ≤ ⟪heat x,x⟫_ℝ := by
  have hs : IsClosed {v : State | 0 ≤ ⟪heat v,v⟫_ℝ} :=
    isClosed_le continuous_const (heat.continuous.inner (𝕜 := ℝ) continuous_id)
  have hm : (functions.map Disk.project0.toLinearMap : Set State) ⊆
      {v : State | 0 ≤ ⟪heat v,v⟫_ℝ} := by
    rintro _ ⟨X,hX,rfl⟩
    exact projected_nonneg X hX
  exact closure_minimal hm hs (dense x)

theorem positive : heat.IsPositive := ⟨symmetric,nonneg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Plane
end
