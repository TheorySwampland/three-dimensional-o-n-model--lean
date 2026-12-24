module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Calculus
public import ONModel3D.StatisticalMechanics.Stiffness.Joint.ExponentialField
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample

/-! Moments of the scaled current field. An even moment is at most the power of any
number above the square norm of the test, up to a constant which depends on the order
only. A continuous seminorm bounds the moments of one component on all smooth tests,
continuity/ordered-current.md, (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField.OrderedPhase (Scale samplePoint sampleConstant
  sampleConstant_pos tendsto_sample_tsum)
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (testMul testMul_apply)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- Two exponential moments of opposite sign bound every even moment. -/
theorem even_moment_le {F : SpinConfiguration N → ℝ} (hF : Continuous F) {t B : ℝ}
    (h1 : (∫ σ, Real.exp (t * F σ) ∂ν.toMeasure) ≤ B)
    (h2 : (∫ σ, Real.exp (-t * F σ) ∂ν.toMeasure) ≤ B) (n : ℕ) :
    t ^ (2*n) * ∫ σ, F σ ^ (2*n) ∂ν.toMeasure ≤ 2 * (2*n).factorial * B := by
  have hc (s : ℝ) : Continuous fun σ => Real.exp (s * F σ) := (continuous_const.mul hF).rexp
  have hle (σ : SpinConfiguration N) : t ^ (2*n) * F σ ^ (2*n) ≤
      (2*n).factorial * (Real.exp (t * F σ) + Real.exp (-t * F σ)) := by
    have h := Real.pow_div_factorial_le_exp |t * F σ| (abs_nonneg _) (2*n)
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)), (even_two_mul n).pow_abs,
      mul_pow] at h
    refine h.trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    rw [neg_mul]
    rcases abs_cases (t * F σ) with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he]
    · exact le_add_of_nonneg_right (Real.exp_pos _).le
    · exact le_add_of_nonneg_left (Real.exp_pos _).le
  rw [← integral_const_mul]
  refine (integral_mono (g := fun σ => ((2*n).factorial : ℝ) *
      (Real.exp (t * F σ) + Real.exp (-t * F σ)))
    (Twist.integrable (continuous_const.mul (hF.pow _)))
    (Twist.integrable (continuous_const.mul ((hc t).add (hc (-t))))) hle).trans ?_
  rw [integral_const_mul, integral_add (Twist.integrable (hc t)) (Twist.integrable (hc (-t)))]
  have hf : (0:ℝ) ≤ (2*n).factorial := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hf
  linarith

/-- Even moments of the current field for every smooth test. -/
theorem exists_currentField_moment_bound (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (u : Fin 3 → RealTest) (K : ℝ), dot u u < K →
      ∀ᶠ r in atTop, (∫ σ, currentField β T r u σ ^ (2*n) ∂ν.toMeasure) ≤ C * K^n := by
  obtain ⟨C, hC, H⟩ := exists_currentField_exponential_bound hβ hν hT
  refine ⟨2 * (2*n).factorial * Real.exp C, by positivity, fun u K hK => ?_⟩
  have hp : 0 < K := (dot_self_nonneg u).trans_lt hK
  let t := (Real.sqrt K)⁻¹
  have ht : t^2 = K⁻¹ := by rw [inv_pow, Real.sq_sqrt hp.le]
  have he : C * t^2 * K = C := by rw [ht, inv_mul_cancel_right₀ hp.ne']
  filter_upwards [H u K hK t, H u K hK (-t)] with r h1 h2
  rw [neg_sq, he] at h2
  rw [he] at h1
  have h := even_moment_le (continuous_currentField r u) h1 h2 n
  rw [pow_mul, ht, inv_pow, inv_mul_le_iff₀ (pow_pos hp n)] at h
  exact h.trans_eq (mul_comm _ _)

theorem integral_mul_self_le (f : RealTest) :
    (∫ y, f y * f y) ≤ sampleConstant * sampleNorm f ^ 2 := by
  let R (n : ℕ) : Scale := ⟨n + 1, Nat.cast_add_one_pos n⟩
  have hR : Tendsto R atTop atTop := tendsto_Ioi_atTop.mpr
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h := tendsto_sample_tsum hR (testMul f f)
  simp only [testMul_apply] at h
  refine le_of_tendsto h (Eventually.of_forall fun n => ?_)
  have hr : 1 ≤ (R n).val := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have h0 := (R n).property.ne'
  have hs := summable_abs_sample (R n) (testMul f f)
  simp only [testMul_apply] at hs
  rw [tsum_mul_left]
  have hb : ∑' x : Site, f (samplePoint (R n) x) * f (samplePoint (R n) x) ≤
      sampleConstant * (R n).val^3 * sampleNorm f * sampleNorm f := by
    refine hs.of_abs.tsum_le_of_sum_le fun S => ?_
    refine (Finset.sum_le_sum fun x _ => ?_).trans ((Finset.sum_mul _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_right (sum_abs_sample_le hr f S) (apply_nonneg _ _)))
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_sampleNorm f _) (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  field_simp

theorem dot_single_self (i : Fin 3) (f : RealTest) :
    dot (Pi.single i f) (Pi.single i f) = ∫ y, f y * f y := by
  rw [dot, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => ?_]
  · rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hj]
    simp

/-- One continuous seminorm for all smooth tests of one component. -/
theorem exists_currentField_seminorm (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T)
    (n : ℕ) (i : Fin 3) : ∃ p : Seminorm ℝ RealTest, Continuous p ∧ ∀ f, ∀ᶠ r in atTop,
      (∫ σ, currentField β T r (Pi.single i f) σ ^ (2*n) ∂ν.toMeasure) ≤ p f ^ (2*n) := by
  obtain ⟨C, hC, H⟩ := exists_currentField_moment_bound hβ hν hT n
  have hs := sampleConstant_pos
  let a : NNReal := ⟨(C + 1) * (sampleConstant + 1), by positivity⟩
  refine ⟨a • sampleNorm, continuous_sampleNorm.const_smul a, fun f => ?_⟩
  change ∀ᶠ r in atTop, _ ≤ (a.val * sampleNorm f) ^ (2*n)
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  rcases (apply_nonneg sampleNorm f).eq_or_lt with h0 | h0
  · have hf : f = 0 := by
      ext y
      exact abs_nonpos_iff.mp ((abs_le_sampleNorm f y).trans_eq h0.symm)
    refine Eventually.of_forall fun r => ?_
    have hz (σ : SpinConfiguration N) : currentField β T r (Pi.single i f) σ = 0 := by
      rw [hf, Pi.single_zero, ← currentLinear_apply, map_zero]
    simp only [hz, ← h0, mul_zero, zero_pow (Nat.mul_pos two_pos hn).ne', integral_zero, le_refl]
  · have hK : dot (Pi.single i f) (Pi.single i f) < (sampleConstant + 1) * sampleNorm f ^ 2 := by
      rw [dot_single_self, add_mul, one_mul]
      exact (integral_mul_self_le f).trans_lt (lt_add_of_pos_right _ (pow_pos h0 2))
    filter_upwards [H _ _ hK] with r hr
    refine hr.trans ?_
    rw [mul_pow (sampleConstant + 1), ← pow_mul, ← mul_assoc, mul_pow a.val]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg h0.le _)
    change _ ≤ ((C + 1) * (sampleConstant + 1)) ^ (2*n)
    rw [mul_pow]
    refine mul_le_mul ?_ (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity) (by positivity)
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (by linarith) (Nat.mul_pos two_pos hn).ne')

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
