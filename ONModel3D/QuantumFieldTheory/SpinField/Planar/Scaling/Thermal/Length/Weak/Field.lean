module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Ghost
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Test

/-! A finite axial field supported on the remote set cancels from
the conditional density given that set. The maximum ratio is therefore
controlled by the exterior pin at the aligned interior configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory hiding average
open NonGaussian StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Twist hiding star
open StatisticalMechanics.LayerBridge.Twist renaming star → axisWeight
open StatisticalMechanics.FixedCenter.Large.Plane
  (charge charge_edge charge_site angleAverage_eq_mean re_point)
open Ring.Patch (field magnet)

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
    (T : Finset I) (t : ℝ)

def tilt : (I → Circle) → ℝ :=
  XY.angleWeight (charge g.left g.right) (Sum.elim g.coupling (field T t)) 1

theorem tilt_continuous : Continuous (tilt g T t) := XY.continuous_angleWeight _ _ _

theorem tilt_pos (z : I → Circle) : 0 < tilt g T t z := Real.exp_pos _

theorem tilt_magnet (i : I) :
    magnet g i T t = average (tilt g T t) (fun z => XY.re (z i)) := by
  change _ = XY.angleAverage (charge g.left g.right) (Sum.elim g.coupling (field T t)) 1
    (fun z => XY.re (z i))
  rw [angleAverage_eq_mean]
  have he (σ : I → Spin 2) : XY.re (XY.points I σ i) = (σ i).val 0 := re_point _
  simp only [he]
  rfl

theorem tilt_eq (z : I → Circle) :
    tilt g T t z = XY.angleWeight g.charge g.coupling 1 z * axisWeight T id t 1 z := by
  rw [tilt, XY.angleWeight, Fintype.sum_sum_type, Real.exp_add]
  simp only [XY.angleWeight, axisWeight, Sum.elim_inl, Sum.elim_inr, charge_edge, charge_site,
    Pi.one_apply, mul_one, div_one, field, ite_mul, zero_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum]
  rfl

theorem tilt_zero : tilt g T 0 = XY.angleWeight g.charge g.coupling 1 := by
  funext z
  simp [tilt_eq,axisWeight]

private theorem pinned_tilt {U : Finset I} (hu : T ⊆ U) (z : I → Circle) :
    pinned U (tilt g T t) z =
      pinned U (XY.angleWeight g.charge g.coupling 1) z * axisWeight T id t 1 z := by
  rw [pinned,pinned, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [tilt_eq]
  exact congrArg (_ * ·) (star_congr T id t 1 _ _ fun i hi => ite_eq_left (hu hi))

variable {T t} {S : Finset I}

theorem given_tilt (hd : Disjoint S T) (t : ℝ) (x z : I → Circle) :
    given S T (tilt g T t) x z = given S T (XY.angleWeight g.charge g.coupling 1) x z := by
  have he : axisWeight T id t 1 (fixAngles S x z) = axisWeight T id t 1 z :=
    star_congr _ _ _ _ _ _ fun i hi => ite_eq_right (Finset.disjoint_right.mp hd hi)
  rw [given,given,joint,joint,pinned_tilt g T t Finset.subset_union_right,
    pinned_tilt g T t (Finset.Subset.refl T), he,
    mul_div_mul_right _ _ (star_pos T id t 1 z).ne']

theorem tilt_marginal {C : ℝ} (hd : Disjoint S T) (ht : 0 ≤ t)
    (hp : ∀ y, given S T (XY.angleWeight g.charge g.coupling 1) 1 y ≤
      C * marginal S (XY.angleWeight g.charge g.coupling 1) 1)
    (z : I → Circle) : marginal S (tilt g T t) z ≤
      C * marginal S (XY.angleWeight g.charge g.coupling 1) z := by
  have h₀ (e) : 0 ≤ Sum.elim g.coupling (field T 0) e := by
    cases e with
    | inl e => exact g.nonneg e
    | inr i => exact ite_nonneg le_rfl le_rfl
  have h₁ (e) : Sum.elim g.coupling (field T 0) e ≤ Sum.elim g.coupling (field T t) e := by
    cases e with
    | inl e => exact le_rfl
    | inr i =>
      simp [field]
      exact ite_nonneg ht le_rfl
  have h : marginal S (tilt g T t) z * marginal S (tilt g T 0) 1 ≤
      marginal S (tilt g T t) 1 * marginal S (tilt g T 0) z :=
    marginal_ratio S (charge g.left g.right) h₀ h₁ z
  rw [tilt_zero] at h
  have hm := marginal_le_of_given hd (tilt_continuous g T t) (tilt_pos g T t) 1
    (fun y => (given_tilt g hd t 1 y).le.trans (hp y))
  have ha := marginal_pos S (XY.continuous_angleWeight g.charge g.coupling 1)
    (fun _ => Real.exp_pos _)
  apply le_of_mul_le_mul_right _ (ha 1)
  exact h.trans ((mul_le_mul_of_nonneg_right hm (ha z).le).trans_eq (mul_right_comm _ _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
