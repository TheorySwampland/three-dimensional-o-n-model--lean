module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Observable
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Extension
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.TableOrder

/-! Attaching finite stars to vertices already in the graph. The common
angle at the root is free. The lower bound is supermodularity of the
untwisted partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Star

open MeasureTheory StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Lattice.Certificate (score continuous_weight)
open Lattice.Certificate renaming weight → starWeight

open Twist (starCoupling)
open StatisticalMechanics.FixedCenter.Large.Plane (tablePartition_zero)
open StatisticalMechanics.FixedCenter.Moderate.Exchange (partition_cross_le)

variable {I E : Type}

/-- Additional bonds join the sites in the observed set to its marked root. -/
def attach (q : E → XY.Charge I) (A : Finset I) (a : I) : E ⊕ ↥A → XY.Charge I :=
  Sum.elim q (fun x => XY.evaluation x.val / XY.evaluation a)

variable [Fintype E]

theorem attach_weight (q : E → XY.Charge I) (J : E → ℝ) (A : Finset I)
    (a : I) (t : ℝ) (z : I → Circle) :
    XY.angleWeight (attach q A a) (starCoupling A J t) 1 z =
      XY.angleWeight q J 1 z * starWeight A a t z := by
  simp only [XY.angleWeight, Fintype.sum_sum_type, Pi.one_apply, mul_one, starWeight,
    score, ← Real.exp_add, Finset.mul_sum]
  rw [← Finset.sum_coe_sort A]
  rfl

@[simp] theorem attach_zero (q : E → XY.Charge I) (J : E → ℝ) (A : Finset I)
    (a : I) : XY.angleWeight (attach q A a) (starCoupling A J 0) 1 = XY.angleWeight q J 1 := by
  funext z
  simp only [attach_weight, starWeight, zero_mul, Real.exp_zero, mul_one]

variable [Fintype I]

theorem positive_pair (q : E → XY.Charge I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (A B : Finset I) (a b : I) {t : ℝ} (ht : 0 ≤ t) :
    XY.angleAverage q J 1 (starWeight A a t) * XY.angleAverage q J 1 (starWeight B b t) ≤
      XY.angleAverage q J 1 (fun z => starWeight A a t z * starWeight B b t z) := by
  let Q := attach (attach q B b) A a
  let L (s r : ℝ) := starCoupling A (starCoupling B J r) s
  have h := partition_cross_le Q (A := L t 0) (B := L 0 t) (A' := L t t) (B' := L 0 0) 0
    (by
      rintro ((e | i) | i) <;> simp [L, starCoupling, abs_of_nonneg ht]
      exact (abs_of_nonneg (add_nonneg (hJ e) (hJ e))).le)
    (by
      rintro ((e | i) | i) <;> simp [L, starCoupling, abs_of_nonneg ht])
  simp only [tablePartition_zero, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  have hp := XY.partition_pos q J 1
  unfold XY.angleAverage
  rw [div_mul_div_comm, ← mul_div_mul_right _ (XY.partition q J 1) hp.ne',
    div_le_div_iff_of_pos_right (mul_pos hp hp)]
  unfold XY.partition at h ⊢
  simp only [Q, L, attach_weight, starWeight, zero_mul, Real.exp_zero, mul_one] at h
  simpa only [starWeight, mul_comm, mul_left_comm, mul_assoc] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Star
