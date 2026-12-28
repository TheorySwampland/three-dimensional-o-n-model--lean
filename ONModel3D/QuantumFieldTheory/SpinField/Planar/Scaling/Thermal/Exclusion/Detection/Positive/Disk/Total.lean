module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Product

/-! Strict positivity of the conditional weight implies totality of
exterior product vectors on the observed plane. -/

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

open Cross.Plane (State value)
open CenterPlane (observed condExp_eq_of_tests)

theorem detect (x : State) (W : Observable) (hw : ∀ σ, 0 < W σ)
    (hz : ∀ F : Observable, DependsOn F (plane 0) → ⟪x,project0 (W * F)⟫_ℝ = 0) :
    x = 0 := by
  let G := ⇑W * value x
  have hx := Cross.Plane.square x
  have hi : Integrable G vacuum :=
    (hx.integrable one_le_two).bdd_mul W.continuous.aestronglyMeasurable
      (.of_forall W.norm_coe_le_norm)
  have hj : Integrable (G * value x) vacuum := by
    unfold G
    rw [mul_assoc]
    exact (hx.integrable_mul hx).bdd_mul W.continuous.aestronglyMeasurable
      (.of_forall W.norm_coe_le_norm)
  have hc : vacuum[G | observed 2 (plane 0)] =ᵐ[vacuum] 0 := by
    refine condExp_eq_of_tests hi (integrable_zero _ _ _) (by
      let : MeasurableSpace (SpinConfiguration 2) := observed 2 (plane 0)
      exact measurable_zero) fun F hF => ?_
    have ht := hz F hF
    rw [real_inner_comm,test] at ht
    simp only [Pi.zero_apply,zero_mul,integral_zero]
    refine Eq.trans ?_ ht
    exact integral_congr_ae (.of_forall fun σ => mul_right_comm (W σ) (value x σ) (F σ))
  have hm : 0 ≤ G * value x := by
    intro σ
    change 0 ≤ W σ * value x σ * value x σ
    rw [mul_assoc]
    exact mul_nonneg (hw σ).le (mul_self_nonneg _)
  have he : G * value x =ᵐ[vacuum] 0 := by
    refine (integral_eq_zero_iff_of_nonneg hm hj).mp ?_
    change (∫ σ, G σ * value x σ ∂vacuum) = 0
    rw [Stiffness.Markov.integral_mul_condExp hi (Cross.Plane.measured x).stronglyMeasurable hj]
    refine Eq.trans (integral_congr_ae (hc.mul (EventuallyEq.rfl (f := value x)))) ?_
    simp
  have hn : ‖x‖ ^ 2 = 0 := by
    rw [← Cross.Plane.norm]
    refine Eq.trans (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_) (integral_zero ..)
    filter_upwards [he] with σ hσ
    change W σ * value x σ * value x σ = 0 at hσ
    rw [mul_assoc,← sq] at hσ
    exact (mul_eq_zero.mp hσ).resolve_left (hw σ).ne'
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)

theorem total (hh : 1 ≤ h) (x : State)
    (hx : ∀ (U : Exterior h) v, ⟪x,attach U v⟫_ℝ = 0) : x = 0 := by
  let L := (innerSL ℝ x).comp (project0.comp (ContinuousLinearMap.mul ℝ Observable (weight h)))
  refine detect x (weight h) (weight_pos h) (separates (h := h) L ?_)
  intro U f
  change ⟪x,project0 (weight h * product U f)⟫_ℝ = 0
  have he : weight h * product U f = vector U f := by
    ext σ
    rw [ContinuousMap.mul_apply,mul_comm,vector_apply]
  rw [he,← attach_lift hh]
  exact hx _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
