module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Spin.Basic
import Mathlib.Tactic.Ring

/-! A positive longitudinal field and the deletion of bonds both preserve
the free-box upper bound for a nonnegative transverse spin sum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Spin

open NonGaussian MeasureTheory
open NonGaussian.Threshold (betaChi_pos)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open StatisticalMechanics.LeeYang StatisticalMechanics.Stiffness
open Stress.Fixed.Construction.WallGate Stress.Fixed.Gap

variable {Ω D : Finset Site} {a : Site → ℝ} {f : ↥Ω → ℝ}

private theorem average_transverse_zero {V E : Type} [Fintype V] [Fintype E]
    (u v : E → V) (J : E → ℝ) (i j : V) :
    Twist.average (Twist.graphWeight u v J) (fun z => XY.im (z i) * XY.im (z j)) =
      1 / 2 * XY.angleAverage (Twist.edgeCharge u v) J 1
        (XY.realTest (XY.evaluation i / XY.evaluation j) 1) := by
  let W := Twist.graphWeight u v J
  let c : V → Circle := fun _ => Twist.quarter
  have hW (z : V → Circle) : W (c * z) = W z := by
    simp [W, c, Twist.graphWeight]
  have hq : Twist.quarter * Twist.quarter = -1 := by
    apply Circle.ext
    simp [Twist.coe_quarter]
  have hprod (z : V → Circle) : (c * z) i * (c * z) j = -(z i * z j) := by
    change (Twist.quarter * z i) * (Twist.quarter * z j) = _
    rw [mul_mul_mul_comm, hq, neg_mul, one_mul]
  have hi := integral_mul_left_eq_self (μ := XY.product V)
    (fun z => XY.re (z i * z j) * W z) c
  simp only [hprod, hW, XY.re, Circle.coe_neg, Complex.neg_re, neg_mul, integral_neg] at hi
  have hz : (∫ z, XY.re (z i * z j) * W z ∂XY.product V) = 0 := neg_eq_self.mp hi
  have hc : Continuous W := Twist.continuous_graphWeight _ _ _
  have hd : Continuous (fun z => XY.re (z i / z j) * W z) :=
    (XY.continuous_re.comp ((continuous_apply i).div' (continuous_apply j))).mul hc
  have hm : Continuous (fun z => XY.re (z i * z j) * W z) :=
    (XY.continuous_re.comp ((continuous_apply i).mul (continuous_apply j))).mul hc
  have he (z : V → Circle) : XY.im (z i) * XY.im (z j) * W z =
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

private theorem kernel_zero {E : Type} [Fintype E] (u v : E → ↥Ω) (J : E → ℝ) (i j : ↥Ω) :
    Slab.kernel (N := 2) 0 1 u v J 0 i j =
      1 / 2 * XY.angleAverage (Twist.edgeCharge u v) J 1
        (XY.realTest (XY.evaluation i / XY.evaluation j) 1) := by
  have hfield : Pressure.field (Ω := Ω) (0 : Site → ℝ) = 1 := by
    funext z
    simp [Pressure.field]
  have hp (x : ↥Ω) : probe (Pi.single x 1 : ↥Ω → ℝ) = fun z => XY.im (z x) := by
    funext z
    simp [probe, Pi.single_apply, ite_mul]
  have hs (x : ↥Ω) : projection (Pi.single x 1) (N := 2) 1 =
      fun σ => (σ x).val 1 := by
    funext σ
    simp [projection, Pi.single_apply, ite_mul]
  have h := average_graph u v J 0 (Pi.single i 1) (Pi.single j 1)
  rw [hfield, mul_one, hp, hp, hs, hs] at h
  change Twist.average (Twist.graphWeight u v J) (fun z => XY.im (z i) * XY.im (z j)) =
    Slab.kernel (N := 2) 0 1 u v J 0 i j at h
  exact h.symm.trans (average_transverse_zero u v J i j)

private theorem induced_pair_sum (o : ↥Ω) (D : Finset Site) (a : Site → ℝ) (f g : ↥Ω → ℝ) :
    Twist.average (induced betaChi o D * Pressure.field a) (probe f * probe g) =
      ∑ i, ∑ j, f i * g j * Slab.kernel (N := 2) 0 1 (first o) (last o)
        (XY.freeCoupling betaChi D Ω) (fun x => a x.val) i j := by
  rw [induced, average_graph]
  rw [show (fun σ : Pattern 2 Ω => projection f 1 σ * projection g 1 σ) =
    (fun σ => ∑ i, ∑ j, f i * g j * ((σ i).val 1 * (σ j).val 1)) from by
      funext σ
      rw [projection, projection, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring]
  exact Slab.mean_double (Slab.continuous_act ..)
    (fun i j => (ExternalField.Decay.continuous_coord i 1).mul
      (ExternalField.Decay.continuous_coord j 1)) _

theorem square (o : ↥Ω) (hD : D ⊆ Ω) (ha : 0 ≤ a) (hf : 0 ≤ f) :
    Twist.average (induced betaChi o D * Pressure.field a) (probe f * probe f) ≤
      Probe.Box.pair 0 f f := by
  rw [show Probe.Box.pair 0 f f = _ from pair o (0 : Site → ℝ) f f,
    induced_pair_sum, induced_pair_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hf i) (hf j))
  refine (Slab.kernel_anti (N := 2) (i := 0) (j := 1) (u := first o) (v := last o) (h := 0)
    (by decide) (by decide) (by decide)
    (XY.freeCoupling_nonneg betaChi_pos.le D Ω) (fun _ => le_rfl) (fun x => ha x.val) i j).trans ?_
  change Slab.kernel (N := 2) 0 1 (first o) (last o) (XY.freeCoupling betaChi D Ω) 0 i j ≤
    Slab.kernel (N := 2) 0 1 (first o) (last o) (XY.freeCoupling betaChi Ω Ω) 0 i j
  rw [kernel_zero, kernel_zero]
  exact mul_le_mul_of_nonneg_left
    (XY.comparison (Twist.edgeCharge (first o) (last o)) (XY.freeCoupling_nonneg betaChi_pos.le D Ω)
      (XY.freeCoupling_le betaChi_pos.le le_rfl hD) 1 _ 1) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Spin
end
