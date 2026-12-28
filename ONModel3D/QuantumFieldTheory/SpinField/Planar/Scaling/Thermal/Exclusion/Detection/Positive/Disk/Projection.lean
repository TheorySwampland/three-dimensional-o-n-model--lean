module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Plane

/-! Vacuum and conditional projection on the observed plane.
Their scalar products use the critical Gibbs measure from the
original lattice. -/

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

open Cross.Plane (State value agrees)
open CenterPlane (observed observed_le)
open Stiffness.Markov (given lower stronglyMeasurable_of_dependsOn)
open Positive.Opposite (turn reverse)

def project0 : Observable →L[ℝ] State :=
  (condExpL2 ℝ ℝ (observed_le 2 (plane 0))).comp (ContinuousMap.toLp 2 vacuum ℝ)

def origin : State := project0 1

theorem projected (X : Observable) :
    value (project0 X) =ᵐ[vacuum] given Transfer.law (plane 0) X := by
  let f := ContinuousMap.toLp 2 vacuum ℝ X
  have h := MemLp.condExpL2_ae_eq_condExp (𝕜 := ℝ) (observed_le 2 (plane 0)) (Lp.memLp f)
  rw [Lp.toLp_coeFn] at h
  exact (agrees _).symm.trans (h.trans (condExp_congr_ae (ContinuousMap.coeFn_toLp vacuum X)))

theorem project_test (X F : Observable) (hF : DependsOn F (plane 0)) :
    (∫ σ, X σ * F σ ∂vacuum) = ∫ σ, value (project0 X) σ * F σ ∂vacuum := by
  rw [Stiffness.Markov.integral_mul_condExp (Wall.integrable X)
    (stronglyMeasurable_of_dependsOn hF) (Stiffness.Markov.integrable_mul (Wall.integrable X) F)]
  exact integral_congr_ae ((projected X).symm.mono fun _ he => congrArg (· * _) he)

theorem pairing (x y : State) :
    ⟪x,y⟫_ℝ = ∫ σ, value x σ * value y σ ∂vacuum := by
  rw [← Cross.Plane.embed.inner_map_map x y,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [agrees x,agrees y] with σ hx hy
  simp only [Real.inner_apply,hx,hy]

theorem test (x : State) (X : Observable) :
    ⟪project0 X,x⟫_ℝ = ∫ σ, X σ * value x σ ∂vacuum := by
  rw [pairing]
  have ht := (Cross.Plane.square x).integrable one_le_two
  refine (integral_congr_ae ((projected X).mono fun _ h => congrArg (· * _) h)).trans ?_
  exact (Stiffness.Markov.integral_mul_condExp (Wall.integrable X)
    (Cross.Plane.measured x).stronglyMeasurable
    (ht.bdd_mul X.continuous.aestronglyMeasurable (.of_forall X.norm_coe_le_norm))).symm

theorem left_origin (X : Observable) :
    ⟪origin,project0 X⟫_ℝ = ∫ σ, X σ ∂vacuum := by
  rw [origin,test]
  simpa only [ContinuousMap.one_apply,one_mul,mul_one] using
    (project_test X 1 (fun _ _ _ => rfl)).symm

theorem origin_norm : ‖origin‖ = 1 := by
  have h : ‖origin‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪origin,project0 1⟫_ℝ = _
    rw [left_origin]
    simp
  nlinarith only [h,norm_nonneg origin]

theorem folded {X Y : Observable}
    (hx : DependsOn (reverse X) (Stiffness.Markov.lower 2 0))
    (hy : DependsOn (reverse Y) (Stiffness.Markov.lower 2 0)) :
    ⟪project0 X,project0 Y⟫_ℝ = ∫ σ, X σ * reverse Y σ ∂vacuum := by
  have hm (U : Observable) : given Transfer.law (plane 0) (reverse U) =ᵐ[vacuum] value (project0 U) :=
    (Stiffness.Markov.given_mirror NonGaussian.Threshold.betaChi_pos Transfer.phase
      (Wall.integrable U)).trans (projected U).symm
  have ht := Stiffness.Markov.integral_mirror_mul NonGaussian.Threshold.betaChi_pos Transfer.phase
    (Cross.square_integrable (reverse X)) (stronglyMeasurable_of_dependsOn hx)
    (Cross.square_integrable (reverse Y)) (stronglyMeasurable_of_dependsOn hy)
  rw [pairing]
  refine (integral_congr_ae ((hm X).symm.mul (hm Y).symm)).trans (ht.symm.trans ?_)
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have he : turn (turn σ) = σ :=
    funext fun x => congrArg σ ((Stiffness.Markov.mirror 2 0).left_inv x)
  change X (turn (turn σ)) * reverse Y σ = _
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
