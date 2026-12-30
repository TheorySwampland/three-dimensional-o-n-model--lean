module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Graph
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Pair
import ONModel3D.StatisticalMechanics.Stiffness.Slab.Compare
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Graph
import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Test
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Bound
import Mathlib.Tactic.Ring

/-! Adding a positive field to a planar rotor graph raises the mean of a
spin by at most the transverse correlations of the graph without field.
These are half of the two-point function and increase with the bonds. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge
open StatisticalMechanics.Stiffness (Slab.act Slab.kernel Slab.kernel_ward Slab.kernel_anti)

variable {I E : Type} [Fintype I] [Fintype E] {u v : E → I} {J L : E → ℝ} {a b : I → ℝ}

theorem increment_le (hJ : ∀ e, 0 ≤ J e) (ha : 0 ≤ a) (hb : 0 ≤ b) (x : I) :
    LeeYang.mean (N := 2) (Slab.act 0 u v J (a+b)) (fun σ => (σ x).val 0) ≤
      LeeYang.mean (N := 2) (Slab.act 0 u v J a) (fun σ => (σ x).val 0) +
        ∑ y, b y * Slab.kernel (N := 2) 0 1 u v J 0 x y := by
  rw [Slab.kernel_ward (N := 2) (i := 0) (j := 1) (by decide),
    Slab.kernel_ward (N := 2) (i := 0) (j := 1) (by decide)]
  simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  refine add_le_add (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (ha y))
    (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hb y))
  · exact Slab.kernel_anti (by decide) (by decide) (by decide) hJ ha
      (fun z => le_add_of_nonneg_right (hb z)) x y
  · exact Slab.kernel_anti (by decide) (by decide) (by decide) hJ (fun _ => le_rfl)
      (add_nonneg ha hb) x y

private theorem average_transverse [DecidableEq I] (i j : I) :
    Twist.average (Twist.graphWeight u v J) (fun z => XY.im (z i) * XY.im (z j)) =
      1 / 2 * XY.angleAverage (Twist.edgeCharge u v) J 1
        (XY.realTest (XY.evaluation i / XY.evaluation j) 1) := by
  let W := Twist.graphWeight u v J
  let c : I → Circle := fun _ => Twist.quarter
  have hW (z : I → Circle) : W (c * z) = W z := by
    simp [W, c, Twist.graphWeight]
  have hq : Twist.quarter * Twist.quarter = -1 := by
    apply Circle.ext
    simp [Twist.coe_quarter]
  have hprod (z : I → Circle) : (c * z) i * (c * z) j = -(z i * z j) := by
    change (Twist.quarter * z i) * (Twist.quarter * z j) = _
    rw [mul_mul_mul_comm, hq, neg_mul, one_mul]
  have hi := integral_mul_left_eq_self (μ := XY.product I)
    (fun z => XY.re (z i * z j) * W z) c
  simp only [hprod, hW, XY.re, Circle.coe_neg, Complex.neg_re, neg_mul, integral_neg] at hi
  have hz : (∫ z, XY.re (z i * z j) * W z ∂XY.product I) = 0 := neg_eq_self.mp hi
  have hc : Continuous W := Twist.continuous_graphWeight _ _ _
  have hd : Continuous (fun z => XY.re (z i / z j) * W z) :=
    (XY.continuous_re.comp ((continuous_apply i).div' (continuous_apply j))).mul hc
  have hm : Continuous (fun z => XY.re (z i * z j) * W z) :=
    (XY.continuous_re.comp ((continuous_apply i).mul (continuous_apply j))).mul hc
  have he (z : I → Circle) : XY.im (z i) * XY.im (z j) * W z =
      1 / 2 * (XY.re (z i / z j) * W z - XY.re (z i * z j) * W z) := by
    rw [XY.real_div, XY.real_mul]
    ring
  change Twist.average W _ = _
  unfold Twist.average
  simp_rw [he]
  rw [integral_const_mul, integral_sub (hd.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hm.integrable_of_hasCompactSupport (.of_compactSpace _)), hz, sub_zero, mul_div_assoc]
  rw [show W = XY.angleWeight (Twist.edgeCharge u v) J 1 from Twist.graphWeight_eq u v J]
  simp [XY.angleAverage, XY.partition, XY.realTest]
  rfl

theorem kernel_zero [DecidableEq I] (i j : I) : Slab.kernel (N := 2) 0 1 u v J 0 i j =
    1 / 2 * XY.angleAverage (Twist.edgeCharge u v) J 1
      (XY.realTest (XY.evaluation i / XY.evaluation j) 1) := by
  rw [← average_transverse,Slab.kernel,LeeYang.mean,LeeYang.partition,Twist.average]
  have hp := XY.points_preserving I
  have h (F : (I → Circle) → ℝ) : (∫ η, F (XY.points I η) ∂LeeYang.prior I 2) =
      ∫ z, F z ∂XY.product I := hp.integral_comp (XY.points I).measurableEmbedding F
  have hw (η : I → Spin 2) : Real.exp (Slab.act (N := 2) 0 u v J 0 η) =
      Twist.graphWeight u v J (XY.points I η) := by
    have h₀ : LeeYang.projection (0 : I → ℝ) (N := 2) 0 η = 0 := by simp [LeeYang.projection]
    rw [Slab.act,h₀,add_zero,Capacity.exchange,Twist.graphWeight]
    refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
    rw [XY.inner_eq]
    rfl
  rw [← h,← h]
  congr 1
  · refine integral_congr_ae (.of_forall fun η => ?_)
    dsimp only
    rw [hw,FixedCenter.Large.Plane.im_points,FixedCenter.Large.Plane.im_points]
  · exact integral_congr_ae (.of_forall fun η => hw η)

theorem kernel_bond [DecidableEq I] (hJ : ∀ e, 0 ≤ J e) (h : ∀ e, J e ≤ L e) (i j : I) :
    Slab.kernel (N := 2) 0 1 u v J 0 i j ≤ Slab.kernel (N := 2) 0 1 u v L 0 i j := by
  rw [kernel_zero,kernel_zero]
  exact mul_le_mul_of_nonneg_left (XY.comparison _ hJ h 1 _ 1) (by norm_num)

/-- Without field the transverse correlation is half of the two-point mass. -/
theorem kernel_response [DecidableEq I] (g : NonGaussian.Bridge.Graph I E) (i j : I) :
    Slab.kernel (N := 2) 0 1 g.left g.right g.coupling 0 i j =
      1 / 2 * NonGaussian.Bridge.response g 1 i j := by
  rw [kernel_zero,NonGaussian.Bridge.response_one,XY.fourier_eq]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition
end
