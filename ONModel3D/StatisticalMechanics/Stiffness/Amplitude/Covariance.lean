module

public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Center
import ONModel3D.StatisticalMechanics.Translation
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! The second moment of two fluctuation fields at a finite scale is the
connected spin kernel summed against the two sampled tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude

open MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.OrderedPhase.Spectral (probe probe_apply)
open Critical (RealTest)
open scoped InnerProductSpace

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem spinKernel_shift (ht : IsTranslationInvariant ν) (u v : SpinSpace N) (x y : Site) :
    (∫ σ, probe ν u (σ x) * probe ν v (σ y) ∂ν.toMeasure) = spinKernel ν u v (y - x) := by
  have hc : Continuous fun σ : SpinConfiguration N => probe ν u (σ 0) * probe ν v (σ (y-x)) :=
    ((probe ν u).continuous.comp (continuous_apply 0)).mul
      ((probe ν v).continuous.comp (continuous_apply _))
  have h := integral_translate x ν hc
  rw [(translationInvariant_iff _).mp ht x] at h
  simpa only [spinKernel, probe_apply, shift, add_zero, add_sub_cancel] using h.symm

/-- The fluctuation field against `f ⊗ u` and `g ⊗ v` at one scale. -/
def moment (ν : ProbabilityMeasure (SpinConfiguration N)) (u v : SpinSpace N) (R : Scale)
    (f g : RealTest) : ℝ :=
  ∫ σ, fluctuation (magnetization ν) R σ (directionTest u f) *
    fluctuation (magnetization ν) R σ (directionTest v g) ∂ν.toMeasure

theorem hasSum_reading (u : SpinSpace N) (R : Scale) (f : RealTest) (σ : SpinConfiguration N) :
    HasSum (fun x : Site => f (samplePoint R x) * probe ν u (σ x))
      (R.val ^ ((5 : ℝ) / 2) * fluctuation (magnetization ν) R σ (directionTest u f)) := by
  have h : HasSum (fun x => atom (magnetization ν) R σ x (directionTest u f))
      (fluctuation (magnetization ν) R σ (directionTest u f)) :=
    (hasSum_atom _ _ _).mapL (ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) (directionTest u f))
  refine (h.mul_left (R.val ^ ((5 : ℝ) / 2))).congr_fun fun x => ?_
  rw [atom_apply, directionTest_apply, real_inner_smul_left, probe_apply, ← mul_assoc,
    ← Real.rpow_add R.property, neg_div, add_neg_cancel, Real.rpow_zero, one_mul]

theorem hasSum_moment (ht : IsTranslationInvariant ν) (u v : SpinSpace N) (R : Scale)
    (f g : RealTest) :
    HasSum (fun q : Site × Site => f (samplePoint R q.1) * g (samplePoint R q.2) *
      spinKernel ν u v (q.2 - q.1)) (R.val ^ 5 * moment ν u v R f g) := by
  let T (q : Site × Site) (σ : SpinConfiguration N) : ℝ :=
    (f (samplePoint R q.1) * probe ν u (σ q.1)) * (g (samplePoint R q.2) * probe ν v (σ q.2))
  have hp (w : SpinSpace N) (h : RealTest) (x : Site) : Continuous
      fun σ : SpinConfiguration N => h (samplePoint R x) * probe ν w (σ x) :=
    continuous_const.mul ((probe ν w).continuous.comp (continuous_apply x))
  have hc (q : Site × Site) : Continuous (T q) := (hp u f q.1).mul (hp v g q.2)
  have hi (q : Site × Site) : Integrable (T q) ν.toMeasure :=
    (hc q).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb (w : SpinSpace N) (h : RealTest) (x : Site) (σ : SpinConfiguration N) :
      ‖h (samplePoint R x) * probe ν w (σ x)‖ ≤ ‖h (samplePoint R x)‖ * ‖probe ν w‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((probe ν w).norm_coe_le_norm _) (norm_nonneg _)
  have hn (q : Site × Site) (σ : SpinConfiguration N) : ‖T q σ‖ ≤
      (‖f (samplePoint R q.1)‖ * ‖probe ν u‖) * (‖g (samplePoint R q.2)‖ * ‖probe ν v‖) := by
    rw [norm_mul]
    exact mul_le_mul (hb u f _ _) (hb v g _ _) (norm_nonneg _) (by positivity)
  have hs : Summable fun q : Site × Site =>
      (‖f (samplePoint R q.1)‖ * ‖probe ν u‖) * (‖g (samplePoint R q.2)‖ * ‖probe ν v‖) :=
    ((summable_sample R f).mul_right _).mul_of_nonneg ((summable_sample R g).mul_right _)
      (fun _ => by positivity) fun _ => by positivity
  have hsum := hasSum_integral_of_summable_integral_norm hi (hs.of_nonneg_of_le
    (fun q => integral_nonneg fun _ => norm_nonneg _) fun q => by
      simpa using integral_mono (hi q).norm (integrable_const _) (hn q))
  have he (q : Site × Site) : (∫ σ, T q σ ∂ν.toMeasure) =
      f (samplePoint R q.1) * g (samplePoint R q.2) * spinKernel ν u v (q.2 - q.1) := by
    simp only [T, mul_mul_mul_comm]
    rw [integral_const_mul, spinKernel_shift ht]
  have hv : (∫ σ, ∑' q, T q σ ∂ν.toMeasure) = R.val ^ 5 * moment ν u v R f g := by
    rw [moment, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    have hT : Summable fun q => T q σ := .of_norm_bounded hs fun q => hn q σ
    refine (((hasSum_reading u R f σ).mul (hasSum_reading v R g σ) hT).tsum_eq).trans ?_
    rw [mul_mul_mul_comm, ← Real.rpow_add R.property]
    norm_num
  simp only [he, hv] at hsum
  exact hsum

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude
end
