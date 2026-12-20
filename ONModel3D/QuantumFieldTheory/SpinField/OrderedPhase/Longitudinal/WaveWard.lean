module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.ReadingWard
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.PolynomialWave
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisReading
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rotation derivative bound of longitudinal-zero/short.md, line 9.
The Gibbs variation is performed on the original spin law. Testing against
the negative Laplacian gives the same Dirichlet energy on both sides. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open Filter MeasureTheory
open scoped Topology
open StatisticalMechanics.PhaseDiagram
open PolynomialField
open Critical (RealTest)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)} {B : Infrared.Generator N}
    {F G : Spin N → ℝ}

theorem scalarSample_eq_centeredReading (ν : ProbabilityMeasure (SpinConfiguration N))
    (F : Spin N → ℝ) (r : Scale) (g : RealTest) (hg : HasCompactSupport (⇑g))
    (σ : SpinConfiguration N) :
    scalarSample ν F r g σ =
      r.val ^ (-(5 : ℝ)/2) * centeredReading ν F (compactSample r g hg) σ := by
  rw [scalarSample, centeredReading, Finset.mul_sum]
  simp only [compactSample_apply]
  apply tsum_eq_sum
  intro x hx
  rw [← compactSample_apply r g hg x, Finsupp.notMem_support_iff.mp hx, zero_mul, mul_zero]

private theorem reading_support_eq (a b : Site →₀ ℝ) :
    (∑ x ∈ b.support, a x * b x) = ∑ x ∈ a.support, a x * b x := by
  trans ∑' x, a x * b x
  · exact (tsum_eq_sum (s := b.support)
      (fun x hx => by rw [Finsupp.notMem_support_iff.mp hx, mul_zero])).symm
  · exact tsum_eq_sum (s := a.support)
      (fun x hx => by rw [Finsupp.notMem_support_iff.mp hx, zero_mul])

theorem scaled_reading_ward (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hβ : 0 ≤ β) (hc : ∀ s, ‖B.op s‖ ≤ ‖s‖) (h : RotationDerivative B F G)
    (r : Scale) (f g : RealTest) (hf : HasCompactSupport (⇑f)) (hg' : HasCompactSupport (⇑g)) :
    (r.val⁻¹ ^ 3 * (∑ x ∈ (compactSample r f hf).support,
      f (samplePoint r x) * g (samplePoint r x)) * axisMean ν G)^2 ≤
      β * (r.val⁻¹ * Infrared.stiffness (compactSample r f hf)) *
        ∫ σ, (scalarSample ν F r g σ)^2 ∂ν.toMeasure := by
  have hb := reading_ward_bound ht hg hβ hc h (compactSample r f hf) (compactSample r g hg')
  rw [reading_support_eq] at hb
  simp only [compactSample_apply] at hb
  have he : (r.val ^ (-(5 : ℝ)/2))^2 = (r.val⁻¹)^5 := by
    rw [← Real.rpow_mul_natCast r.property.le,
      show -(5 : ℝ)/2 * ((2 : ℕ) : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg r.property.le, Real.rpow_natCast, inv_pow]
  simp_rw [scalarSample_eq_centeredReading ν F r g hg', mul_pow (r.val ^ (-(5 : ℝ)/2)), he]
  rw [integral_const_mul, axisMean]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hb
    (pow_nonneg (inv_pos.mpr r.property).le 6)).trans_eq ?_) <;> ring

theorem HasWave.ward_bound (hw : HasWave (encode N) ν W) (he : IsErgodicGibbsState β ν)
    (hβ : 0 < β) (hF : DegreeLE 4 F) (hc : ∀ s, ‖B.op s‖ ≤ ‖s‖)
    (h : RotationDerivative B F G) : (axisMean ν G)^2 ≤ β * ‖W F‖^2 := by
  obtain ⟨f, hf, hp⟩ := exists_energy_probe
  obtain ⟨R, hR⟩ := exists_seq_tendsto (atTop : Filter Scale)
  have hb := le_of_tendsto_of_tendsto
    (((tendsto_sample_negativeLaplace hR f hf).mul_const (axisMean ν G)).pow 2)
    (((tendsto_stiffness hR f hf).const_mul β).mul ((hw.energy hF f hf).comp hR))
    (Eventually.of_forall fun n => scaled_reading_ward he.2.1 he.1 hβ.le hc h (R n)
      f (negativeLaplace f) hf (hasCompactSupport_negativeLaplace hf))
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hp)).mp
  linarith only [hb]

theorem HasWave.derivative_zero (hw : HasWave (encode N) ν W)
    (he : IsErgodicGibbsState β ν) (hβ : 0 < β) (hF : DegreeLE 4 F)
    (hc : ∀ s, ‖B.op s‖ ≤ ‖s‖) (h : RotationDerivative B F G) (hz : W F = 0) :
    axisMean ν G = 0 := by
  have hb := hw.ward_bound he hβ hF hc h
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hb
  exact sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
