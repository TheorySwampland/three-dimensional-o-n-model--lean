module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Identify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Trials
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Domination

/-! A bounded plane multiplier controls the exterior mass at every
measurable event. The estimate extends from the dense weighted
trials without dividing by a vacuum density. -/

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

namespace Split

open Cross.Plane (State value)


private theorem lift_bound {I : Type} [Fintype I] (f g : Test I) {C : ℝ} (hf : ‖f‖ ≤ C) :
    ‖lift (f*g)‖ ≤ C * ‖lift g‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  have he (v : Test I) : ⇑(lift v) =ᵐ[prior I] v := ContinuousMap.coeFn_toLp _ _
  filter_upwards [he (f*g),he g] with x hx hy
  rw [hx,hy,ContinuousMap.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right ((f.norm_coe_le_norm x).trans hf) (norm_nonneg _)

variable (S : Mask h) (hh : 1 ≤ h)

theorem multiply {F G : Observable} (hf : DependsOn F (plane 0)) (hg : DependsOn G (plane 0)) :
    ∀ᵐ p ∂law S, ‖rim S hh (trial h (F*G)) p‖ ≤ ‖F‖ * ‖rim S hh (trial h G) p‖ := by
  have hp : DependsOn (⇑(F*G)) (plane 0) :=
    fun _ _ he => congrArg₂ (· * ·) (hf he) (hg he)
  rw [identify S hh hp,identify S hh hg]
  filter_upwards [profile_ae S (F*G),profile_ae S G] with p hu hv
  rw [hu,hv,radial_mul,norm_smul,norm_smul,mul_left_comm ‖F‖]
  exact mul_le_mul_of_nonneg_left (lift_bound _ _ (radial_norm S F p)) (norm_nonneg _)

theorem angular_bound {F : Observable} (hf : DependsOn F (plane 0))
    {x : State} {W : Cross.Space} (he : ⇑W =ᵐ[vacuum] ⇑F * value x)
    (v : State) (s : Set (Base S)) :
    Domination.mass (rim S hh v) s ≤ 2 * dist (Cross.Plane.embed v) W ^ 2 +
      4 * ‖F‖^2 * Domination.mass (rim S hh x) s := by
  let R := rim S hh
  let a := dist (Cross.Plane.embed v) W
  let m := Domination.mass (R x) s
  have ha : 0 ≤ a := dist_nonneg
  let cost (y : State) := 2 * (a + ‖F‖ * dist x y)^2 +
    4 * ‖F‖^2 * (dist x y ^ 2 + m)
  suffices Domination.mass (R v) s ≤ cost x by
    simpa only [cost,a,m,R,dist_self,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),
      zero_add] using this
  refine (dense_trials h).induction_on (p := fun y => Domination.mass (R v) s ≤ cost y) x
    (isClosed_le continuous_const (by unfold cost; fun_prop)) fun G => ?_
  let y := trial h G.val
  let z := trial h (F*G.val)
  have ht : dist v z ≤ a + ‖F‖ * dist x y := by
    rw [← Cross.Plane.embed.dist_map v z]
    exact (dist_triangle _ W _).trans (add_le_add le_rfl (compare_trial hf G.val he))
  have hz := Domination.estimate (R v) (R z) (R y) (multiply S hh hf G.property) s
  have hy := Domination.estimate (R y) (R x) (R x) (C := 1)
    (.of_forall fun _ => by rw [one_mul]) s
  rw [← map_sub,LinearIsometry.norm_map,← dist_eq_norm] at hz hy
  rw [dist_comm y x] at hy
  change Domination.mass (R v) s ≤ 2 * (a + ‖F‖ * dist x y)^2 +
    4 * ‖F‖^2 * (dist x y ^ 2 + Domination.mass (R x) s)
  exact hz.trans (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ht 2)
    (by norm_num)) ((mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 2 * ‖F‖^2)).trans
    (le_of_eq (by ring))))

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
