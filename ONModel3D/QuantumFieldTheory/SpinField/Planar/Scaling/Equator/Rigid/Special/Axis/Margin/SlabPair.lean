module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabShift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Covariance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! Read the Euclidean spectral leg pairing from the unnormalized magnetic two-point kernel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical Collision MeasureTheory Filter QFTInfra.Foundation NonGaussian
open Recovery.Plane (stationary)
open Recovery.Plane.Embedding (pull)
open scoped InnerProductSpace Topology

variable {Q : FieldLaw 2} {M : MomentFamily 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {a : ℕ → Spacing} {z : Spacing → Spacing}

theorem fieldLeg_inner (hm : RepresentsMoments Q M) (F G : RealTest) :
    ⟪fieldLeg hm F, fieldLeg hm G⟫_ℂ = (windowPair Q 0 F G : ℂ) := by
  rw [L2.inner_def, windowPair, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [fieldLeg_apply hm F, fieldLeg_apply hm G] with ω hF hG
  rw [hF, hG, RCLike.inner_apply]
  simp only [fieldRead, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]

theorem fieldLeg_pair_kernel (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hm : RepresentsMoments Q M) (F G : RealTest) :
    Integrable (fun x : Point 2 × Point 2 => Magnetic.kernel Q 2 ![0,0] ![x.1,x.2] * F x.1 * G x.2) ∧
    ⟪fieldLeg hm F, fieldLeg hm G⟫_ℂ =
      ((∫ x : Point 2 × Point 2,
        Magnetic.kernel Q 2 ![0,0] ![x.1,x.2] * F x.1 * G x.2 ∂volume : ℝ) : ℂ) := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  obtain ⟨hi,hread⟩ := hg.represents hν hS hp hQ F G
  let k (x : Point 2 × Point 2) := Magnetic.kernel Q 2 ![0,0] ![x.1,x.2] * F x.1 * G x.2
  have he (x : Point 2 × Point 2) :
      (2 * Magnetic.kernel Q 2 ![0,0] ![x.1,x.2]) * F x.1 * G x.2 = 2 * k x := by
    simp only [k, mul_assoc]
  have hi' : Integrable (fun x => 2 * k x) := hi.congr (.of_forall he)
  have hk : Integrable k := by
    refine (hi'.const_mul (1 / 2 : ℝ)).congr (.of_forall fun x => ?_)
    change (1 / 2 : ℝ) * (2 * k x) = k x
    ring
  have hr : Collision.pair Q F G = ∫ x, 2 * k x :=
    hread.trans (integral_congr_ae (.of_forall he))
  rw [Collision.pair, integral_const_mul] at hr
  have hcov : windowPair Q 0 F G = ∫ x, k x := mul_left_cancel₀ (two_ne_zero (α := ℝ)) hr
  exact ⟨hk,(fieldLeg_inner hm F G).trans (congrArg Complex.ofReal hcov)⟩

theorem fieldLeg_timeShift_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 Q))
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hm : RepresentsMoments Q M) (F G : RealTest) (s : ℝ) :
    Integrable (fun x : Point 2 × Point 2 =>
      Magnetic.kernel Q 2 ![0,0] ![x.1,x.2] * F x.1 * G (x.2 - Pi.single 0 s)) ∧
    ⟪fieldLeg hm F, pull (stationary hν hS ha hl (Pi.single 0 s)) (fieldLeg hm G)⟫_ℂ =
      ((∫ x : Point 2 × Point 2,
        Magnetic.kernel Q 2 ![0,0] ![x.1,x.2] * F x.1 * G (x.2 - Pi.single 0 s) ∂volume : ℝ) : ℂ) := by
  rw [fieldLeg_timeShift hν hS ha hl hm G s]
  simpa only [SchwartzMap.compSubConstCLM_apply] using
    fieldLeg_pair_kernel hν hS hp hQ hm F (G.compSubConstCLM ℝ (Pi.single 0 s))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
