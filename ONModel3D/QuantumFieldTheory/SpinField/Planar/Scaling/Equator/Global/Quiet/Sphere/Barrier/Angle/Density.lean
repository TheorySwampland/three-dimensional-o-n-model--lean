module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Angle.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A one-sided comparison of two probability densities bounds the
squared change of a real reading by the excess times its second moment
in the comparison law. Only the marginal on the reading is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Angle

open MeasureTheory StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed.Gap.Pressure
open StatisticalMechanics.LayerBridge.Twist (pinned fixAngles given marginal)

variable {V : Type} [Fintype V] [DecidableEq V] {W A B D : Reading V}
    {S T U O P : Finset V} {k l : ℝ}

variable {F G : Reading V}

private theorem young {d p k : ℝ} (hd : 0 < d) (hp : 0 < p) (h : d ≤ k*p)
    (t f : ℝ) : 2*t*(f*d - f*p) ≤ f^2*p + t^2*((k-2)*d + p) := by
  apply le_of_mul_le_mul_right _ hp
  nlinarith only [sq_nonneg (f*p - t*(d-p)),mul_nonneg (sq_nonneg t)
    (mul_nonneg hd.le (sub_nonneg.mpr h))]

omit [DecidableEq V] in
private theorem density (hW : Continuous W) (hA : Continuous A)
    (hw : ∀ z, 0 < W z) (ha : ∀ z, 0 < A z)
    (pw : (∫ z, W z ∂XY.product V) = 1) (pa : (∫ z, A z ∂XY.product V) = 1)
    (hk : 1 < k) (h : ∀ z, W z ≤ k * A z) (hf : Continuous F) :
    ((∫ z, F z * W z ∂XY.product V) - ∫ z, F z * A z ∂XY.product V)^2 ≤
      (k - 1) * ∫ z, F z ^ 2 * A z ∂XY.product V := by
  have hi {G : Reading V} (hg : Continuous G) : Integrable G (XY.product V) :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  let x := (∫ z, F z * W z ∂XY.product V) - ∫ z, F z * A z ∂XY.product V
  have hiw := hi (hf.fun_mul hW)
  have hia := hi (hf.fun_mul hA)
  have hf2 := hi ((hf.fun_pow 2).fun_mul hA)
  have hp : Integrable (fun z => (k-2)*W z + A z) (XY.product V) :=
    ((hi hW).const_mul (k-2)).add (hi hA)
  have he (t : ℝ) : 2*t*x ≤ (∫ z, F z ^ 2 * A z ∂XY.product V) + t^2*(k-1) := by
    have hn := integral_mono ((hiw.sub hia).const_mul (2*t))
      (hf2.add (hp.const_mul (t^2))) (fun z => young (hw z) (ha z) (h z) t (F z))
    simp only [Pi.sub_apply,Pi.add_apply] at hn
    rw [integral_const_mul,integral_sub hiw hia,integral_add hf2 (hp.const_mul _),
      integral_const_mul, integral_add ((hi hW).const_mul _) (hi hA), integral_const_mul,
      pw,pa,mul_one,show k-2+1=k-1 by ring] at hn
    exact hn
  have hn := he (x/(k-1))
  have ha' := sub_pos.mpr hk
  field_simp at hn
  change x ^ 2 ≤ _
  nlinarith only [hn]

private theorem marginal_mass (hA : Ferro A) (S : Finset V) :
    (∫ z, marginal S A z ∂XY.product V) = 1 := by
  simp only [marginal,integral_div,Twist.integral_pinned_one S hA.continuous,
    div_self (Twist.total_pos hA.continuous hA.pos).ne']

omit [DecidableEq V] [Fintype V] in
theorem product (hf : Supported S F) (hg : Supported S G) :
    Supported S (F * G) :=
  fun x y he => congrArg₂ (· * ·) (hf x y he) (hg x y he)

theorem change_sq (hW : Ferro W) (hA : Ferro A) (hk : 1 < k)
    (hd : ∀ z, marginal S W z ≤ k * marginal S A z) (hF : Continuous F)
    (hf : Supported S F) :
    (Twist.average W F - Twist.average A F)^2 ≤ (k-1) * Twist.average A (F*F) := by
  have hx := density (Twist.continuous_marginal S hW.continuous)
    (Twist.continuous_marginal S hA.continuous) (Twist.marginal_pos S hW.continuous hW.pos)
    (Twist.marginal_pos S hA.continuous hA.pos) (marginal_mass hW S) (marginal_mass hA S)
    hk hd hF
  rw [Twist.integral_marginal hW.continuous hF hf,
    Twist.integral_marginal hA.continuous hF hf] at hx
  rw [← Twist.integral_marginal hA.continuous (hF.mul hF) (product hf hf)]
  simpa only [Pi.mul_apply,pow_two] using hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Angle
