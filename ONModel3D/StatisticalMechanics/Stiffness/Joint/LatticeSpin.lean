module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.LatticeFamily
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.MaximalLimit
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalMoment
import NonGaussianQFT.GaussianMoment

/-! The limiting moments of one spin component are the moments of a centered Gaussian
field, by the field limit of every maximal phase. They obey the local scaling bound
and the Gaussian recurrence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (gaussianReal_zero_moment_add_two)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

theorem evaluate_pow (A : tempered ν) (n : ℕ) (r : Scale) (σ : SpinConfiguration N) :
    (A ^ n).val r σ = A.val r σ ^ n := rfl

variable (hβ : 0 < β) (hν : IsPhase β ν) (hJ : HasCurrentMoments β ν T) (y : SpinSpace N)
  (U : Ultrafilter Scale) (hU : (U : Filter Scale) ≤ atTop)

/-- The limiting moments of the spin are those of any field limit of the phase. -/
theorem mean_spin_pow {μ : FieldLaw N}
    (hl : HasFieldLimit atTop (fun r => ν.map (fluctuation (magnetization ν) r)) μ)
    (f : RealTest) (n : ℕ) :
    mean U hU (fieldMap hβ hν hJ y (spin f) ^ n) =
      ∫ ω, ω (directionTest y f) ^ n ∂μ.toMeasure := by
  have h := ((hl.2 n fun _ => directionTest y f).2.2).mono_left hU
  have hp : mixedMoment μ (fun _ : Fin n => directionTest y f) =
      ∫ ω, ω (directionTest y f) ^ n ∂μ.toMeasure := by
    simp only [mixedMoment, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hp] at h
  refine mean_eq U hU (h.congr fun r => ?_)
  rw [mixedMoment_fluctuation]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [evaluate_pow, fieldMap_apply, jointField_none]
  rfl

theorem mean_spin_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (x : Point 2) (r M : ℝ), 0 < r → 0 ≤ M →
    ∀ f : RealTest, (∀ z, ‖f z‖ ≤ M) → (∀ z, r < ‖z - x‖ → f z = 0) →
      mean U hU (fieldMap hβ hν hJ y (spin f) ^ (2*n)) ≤ C * (r^5 * M^2)^n := by
  obtain ⟨A,μ,_,_,hl⟩ := exists_gaussian_limit_of_maximal hβ hν.stationary hν.gibbs hν.length
  let R (n : ℕ) : Scale := ⟨n + 1, Nat.cast_add_one_pos n⟩
  have hR : Tendsto R atTop atTop := tendsto_Ioi_atTop.mpr
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hs : HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ :=
    ⟨hl.1.comp hR, fun k u => ⟨(hl.2 k u).1, fun r => (hl.2 k u).2.1 (R r),
      (hl.2 k u).2.2.comp hR⟩⟩
  obtain ⟨C,hC,H⟩ := Wick.exists_local_even_bound
    (InfraredControl.of_ergodic (Amplitude.ergodic_of_phase hβ hν) hβ) hβ hR hs n
  refine ⟨C * (‖y‖^2)^n + C, by positivity, fun x r M hr hM f hf hz => ?_⟩
  rw [mean_spin_pow hβ hν hJ y U hU hl]
  refine (H x r (M * ‖y‖) hr (by positivity) (directionTest y f) (fun z => ?_) fun z hz' => ?_).trans ?_
  · rw [directionTest_apply, norm_smul]
    exact mul_le_mul_of_nonneg_right (hf z) (norm_nonneg _)
  · rw [directionTest_apply, hz z hz', zero_smul]
  · have h1 : (r^5 * (M * ‖y‖)^2)^n = (‖y‖^2)^n * (r^5 * M^2)^n := by
      rw [← mul_pow]
      congr 1
      ring
    rw [h1, add_mul, mul_assoc]
    exact le_add_of_nonneg_right (by positivity)

theorem mean_spin_gaussian (f : RealTest) : mean U hU (fieldMap hβ hν hJ y (spin f)) = 0 ∧
    ∀ n : ℕ, mean U hU (fieldMap hβ hν hJ y (spin f) ^ (n+2)) =
      (n+1 : ℝ) * mean U hU (fieldMap hβ hν hJ y (spin f) ^ 2) *
        mean U hU (fieldMap hβ hν hJ y (spin f) ^ n) := by
  obtain ⟨A,μ,_,hμ,hl⟩ := exists_gaussian_limit_of_maximal hβ hν.stationary hν.gibbs hν.length
  have h0 (n : ℕ) : mean U hU (fieldMap hβ hν hJ y (spin f) ^ n) =
      ∫ x : ℝ, x ^ n ∂gaussianReal 0 (vectorPair A (directionTest y f) (directionTest y f)).toNNReal := by
    rw [mean_spin_pow hβ hν hJ y U hU hl, ← hμ.map_eval]
    exact (integral_map (continuous_eval_const _).measurable.aemeasurable
      (continuous_id.pow n).aestronglyMeasurable).symm
  refine ⟨?_, fun n => ?_⟩
  · have h1 := h0 1
    simp only [pow_one, integral_id_gaussianReal] at h1
    exact h1
  · have h2 := gaussianReal_zero_moment_add_two
      (vectorPair A (directionTest y f) (directionTest y f)).toNNReal 0
    simp only [zero_add, Nat.cast_zero, pow_zero, integral_const, probReal_univ,
      smul_eq_mul, mul_one] at h2
    rw [h0, h0, h0, h2, gaussianReal_zero_moment_add_two]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
