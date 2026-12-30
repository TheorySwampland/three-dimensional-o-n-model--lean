module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Law
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Restriction
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Action
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Rotor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Among all values of the fixed spins the common direction gives the
largest mean of a free spin. With aligned fixed spins the graph is a
smaller graph with a nonnegative field on the sites next to them. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open StatisticalMechanics.LayerBridge.Twist (fixAngles cut phases charge_fixAngles)
open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open scoped InnerProductSpace

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : NonGaussian.Bridge.Graph I E) {S : Finset I}

/-- All fixed spins point in the common direction. -/
@[expose] def common : I → Spin 2 := fun _ => XY.axis

omit [Fintype I] in
private theorem points_splice (η ζ : I → Spin 2) :
    XY.points I (splice S η ζ) = fixAngles S (XY.points I ζ) (XY.points I η) := by
  funext i
  by_cases hi : i ∈ S
  · change XY.point (splice S η ζ i) = _
    simp only [splice,fixAngles,ite_eq_left hi]
    rfl
  · change XY.point (splice S η ζ i) = _
    simp only [splice,fixAngles,ite_eq_right hi]
    rfl

omit [Fintype I] in
private theorem weight_splice (η ζ : I → Spin 2) : density g 1 (splice S η ζ) =
    XY.angleWeight (fun e => cut S (g.charge e)) (g.weaken 1)
      (phases S g.charge (XY.points I ζ)) (XY.points I η) := by
  rw [density_eq,points_splice]
  simp only [XY.angleWeight,Pi.one_apply,mul_one,charge_fixAngles S _ (XY.points I ζ) (XY.points I η),
    phases]

/-- Mean of the component along e, as an angular average. -/
private theorem mean_angle (ζ : I → Spin 2) {x : I} (hx : x ∉ S) (e : Spin 2) :
    fixedMean g S ζ (fun σ => ⟪(σ x).val,e.val⟫_ℝ) =
      XY.angleAverage (fun e => cut S (g.charge e)) (g.weaken 1)
        (phases S g.charge (XY.points I ζ)) (XY.realTest (XY.evaluation x) (XY.point e)⁻¹) := by
  have hp := XY.points_preserving I
  have h (F : (I → Circle) → ℝ) : (∫ η, F (XY.points I η) ∂LeeYang.prior I 2) =
      ∫ z, F z ∂XY.product I := hp.integral_comp (XY.points I).measurableEmbedding F
  rw [fixedMean,fixedMoment,fixedVacuum,XY.angleAverage,XY.partition,← h,← h]
  congr 1
  · refine integral_congr_ae (.of_forall fun η => ?_)
    dsimp only
    rw [weight_splice]
    congr 1
    simp only [splice,ite_eq_right hx]
    rw [XY.inner_eq,div_eq_mul_inv]
    rfl
  · exact integral_congr_ae (.of_forall fun η => weight_splice g η ζ)

theorem inner_le (ζ : I → Spin 2) {x : I} (hx : x ∉ S) (e : Spin 2) :
    fixedMean g S ζ (fun σ => ⟪(σ x).val,e.val⟫_ℝ) ≤
      fixedMean g S common (fun σ => ⟪(σ x).val,XY.axis.val⟫_ℝ) := by
  have h₀ : XY.points I common = 1 := by
    funext i
    change XY.point XY.axis = 1
    exact XY.point.apply_symm_apply 1
  have h₁ : (XY.point XY.axis)⁻¹ = 1 := by
    rw [show XY.point XY.axis = 1 from XY.point.apply_symm_apply 1,inv_one]
  rw [mean_angle g ζ hx,mean_angle g common hx,h₀,LayerBridge.Twist.phases_one,h₁]
  exact XY.comparison _ (g.weaken_nonneg 1) (fun _ => le_rfl) _ _ _

private def unit (c : Fin 2) : Spin 2 := ⟨EuclideanSpace.single c 1, by
  rw [Metric.mem_sphere,dist_zero_right]
  erw [EuclideanSpace.single,PiLp.norm_single,norm_one]⟩

private theorem unit_inner (c : Fin 2) (s : Spin 2) : ⟪s.val,(unit c).val⟫_ℝ = s.val c := by
  change ⟪s.val,EuclideanSpace.single c 1⟫_ℝ = _
  erw [EuclideanSpace.inner_single_right]
  simp

theorem axis_inner (s : Spin 2) : ⟪s.val,XY.axis.val⟫_ℝ = s.val 0 := by
  rw [XY.inner_eq,show XY.point XY.axis = 1 from XY.point.apply_symm_apply 1,div_one]
  exact FixedCenter.Large.Plane.re_point s

/-- A single coordinate, for any fixed spins, against the common direction. -/
theorem coord_le (ζ : I → Spin 2) {x : I} (hx : x ∉ S) (c : Fin 2) :
    |fixedMean g S ζ (coord c x)| ≤ fixedMean g S common (coord 0 x) := by
  have h₀ : (fun σ : I → Spin 2 => ⟪(σ x).val,XY.axis.val⟫_ℝ) = coord 0 x :=
    funext fun σ => axis_inner (σ x)
  have h₁ : (fun σ : I → Spin 2 => ⟪(σ x).val,(unit c).val⟫_ℝ) = coord c x :=
    funext fun σ => unit_inner c (σ x)
  have h₂ : (fun σ : I → Spin 2 => ⟪(σ x).val,(-unit c).val⟫_ℝ) = fun σ => -coord c x σ :=
    funext fun σ => by
      change ⟪(σ x).val,-(unit c).val⟫_ℝ = _
      rw [inner_neg_right,unit_inner]
      rfl
  have ha := inner_le g ζ hx (unit c)
  have hb := inner_le g ζ hx (-unit c)
  rw [h₀,h₁] at ha
  rw [h₀,h₂] at hb
  refine abs_le.mpr ⟨?_,ha⟩
  have he : fixedMean g S ζ (fun σ => -coord c x σ) = -fixedMean g S ζ (coord c x) := by
    simp only [fixedMean,fixedMoment,neg_mul,integral_neg,neg_div]
  rw [he] at hb
  linarith only [hb]

/-- The field on the free sites that comes from their bonds to S. -/
@[expose] def pull (S : Finset I) (i : I) : ℝ :=
  ∑ e, ((if g.left e = i ∧ i ∉ S ∧ g.right e ∈ S then g.coupling e else 0) +
    if g.right e = i ∧ i ∉ S ∧ g.left e ∈ S then g.coupling e else 0)

omit [Fintype I] in
theorem pull_nonneg (S : Finset I) : 0 ≤ pull g S := fun _ =>
  Finset.sum_nonneg fun e _ => add_nonneg (ite_nonneg (g.nonneg e) le_rfl)
    (ite_nonneg (g.nonneg e) le_rfl)

/-- Bonds between free sites only. -/
@[expose] def inner (S : Finset I) (e : E) : ℝ :=
  if g.left e ∈ S ∨ g.right e ∈ S then 0 else g.coupling e

omit [Fintype I] [Fintype E] in
theorem inner_nonneg (S : Finset I) (e : E) : 0 ≤ inner g S e :=
  ite_nonneg le_rfl (g.nonneg e)

theorem common_mean {x : I} (hx : x ∉ S) : fixedMean g S common (coord 0 x) =
    LeeYang.mean (N := 2) (Stiffness.Slab.act 0 g.left g.right (inner g S) (pull g S))
      (fun σ => (σ x).val 0) := by
  let H := Stiffness.Slab.act (N := 2) 0 g.left g.right (inner g S) (pull g S)
  let K := ∑ e, if g.left e ∈ S ∧ g.right e ∈ S then g.coupling e else 0
  have hd (η : I → Spin 2) : density g 1 (splice S η common) = Real.exp K * Real.exp (H η) := by
    rw [density,← Real.exp_add]
    congr 1
    have hp : LeeYang.projection (pull g S) 0 η =
        ∑ e, ((if g.left e ∉ S ∧ g.right e ∈ S then g.coupling e * (η (g.left e)).val 0 else 0) +
          if g.right e ∉ S ∧ g.left e ∈ S then g.coupling e * (η (g.right e)).val 0 else 0) := by
      unfold LeeYang.projection pull
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,ite_and,Finset.sum_ite_eq,
        Finset.mem_univ,ite_true]
    change _ = K + (exchange g.left g.right (inner g S) η + LeeYang.projection (pull g S) 0 η)
    rw [hp,exchange,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hl : g.left e ∈ S <;> by_cases hr : g.right e ∈ S
    · simp [splice,hl,hr,inner,common]
    · rw [real_inner_comm]
      simp [splice,hl,hr,inner,common,axis_inner]
    · simp [splice,hl,hr,inner,common,axis_inner]
    · simp [splice,hl,hr,inner]
  have hm (F : (I → Spin 2) → ℝ) : (∫ η, F η * density g 1 (splice S η common) ∂LeeYang.prior I 2) =
      Real.exp K * ∫ η, F η * Real.exp (H η) ∂LeeYang.prior I 2 := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun η => by dsimp only; rw [hd]; ring)
  have h₁ := hm 1
  simp only [Pi.one_apply,one_mul] at h₁
  have h₂ : fixedMoment g S common (coord 0 x) =
      ∫ η, (η x).val 0 * density g 1 (splice S η common) ∂LeeYang.prior I 2 := by
    refine integral_congr_ae (.of_forall fun η => ?_)
    change (splice S η common x).val 0 * _ = _
    rw [show splice S η common x = η x from ite_eq_right hx]
  rw [fixedMean,h₂,hm,fixedVacuum,h₁,mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition
end
