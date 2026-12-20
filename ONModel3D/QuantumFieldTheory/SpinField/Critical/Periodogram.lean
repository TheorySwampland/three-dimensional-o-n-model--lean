module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Block

/-! The finite cubic spectral approximation. Before division by the
volume, the character moment is the overlap count times the covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter UnitAddTorus StatisticalMechanics.PhaseDiagram
open scoped ComplexConjugate Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

def periodogram (ν : ProbabilityMeasure (SpinConfiguration N)) (S : Finset Site)
    (p : FrequencyTorus) : ℂ :=
  ∑ x ∈ S, ∑ y ∈ S, (mFourier x p * conj (mFourier y p)) * (spinTwoPoint ν (y-x) : ℂ)

theorem continuous_periodogram (ν : ProbabilityMeasure (SpinConfiguration N)) (S : Finset Site) :
    Continuous (periodogram ν S) := by
  unfold periodogram
  fun_prop

theorem periodogram_real (ht : IsTranslationInvariant ν) (S : Finset Site) (p : FrequencyTorus) :
    ((periodogram ν S p).re : ℂ) = periodogram ν S p := by
  apply Complex.conj_eq_iff_re.mp
  simp only [periodogram,map_sum,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [mul_comm (conj _),← neg_sub y x,spinTwoPoint_neg ht]

theorem periodogram_nonneg (ht : IsTranslationInvariant ν) (S : Finset Site) (p : FrequencyTorus) :
    0 ≤ (periodogram ν S p).re := by
  let u (x : Site) := (mFourier x p).re
  let v (x : Site) := (mFourier x p).im
  have he : (periodogram ν S p).re = spinForm ν S u + spinForm ν S v := by
    simp only [periodogram,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add,add_mul,
      Finset.sum_add_distrib,spinForm,u,v]
  rw [he,← lpNorm_weightedSpin_sq ht,← lpNorm_weightedSpin_sq ht]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem integral_periodogram_mode (ν : ProbabilityMeasure (SpinConfiguration N))
    (S : Finset Site) (z : Site) :
    (∫ p, mFourier z p * periodogram ν S p ∂torusHaar (Fin 3)) =
      ((overlapping S z).card : ℂ) * (spinTwoPoint ν z : ℂ) := by
  let U (x y : Site) (p : FrequencyTorus) :=
    mFourier z p * ((mFourier x p * conj (mFourier y p)) * (spinTwoPoint ν (y-x) : ℂ))
  have hi (x y) : Integrable (U x y) (torusHaar (Fin 3)) :=
    (by unfold U; fun_prop : Continuous (U x y)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm (x y : Site) : (∫ p, U x y p ∂torusHaar (Fin 3)) =
      if y = z+x then (spinTwoPoint ν z : ℂ) else 0 := by
    simp only [U,← mul_assoc,← mFourier_add,integral_mul_const,integral_mode_pair]
    split
    · next h => rw [h,add_sub_cancel_right,one_mul]
    · rw [zero_mul]
  have hx (x : Site) : (∫ p, ∑ y ∈ S, U x y p ∂torusHaar (Fin 3)) =
      if z+x ∈ S then (spinTwoPoint ν z : ℂ) else 0 := by
    rw [integral_finsetSum _ (fun y _ => hi x y)]
    simp [hm]
  have he (p) : mFourier z p * periodogram ν S p = ∑ x ∈ S, ∑ y ∈ S, U x y p := by
    simp only [periodogram,Finset.mul_sum,U]
  simp only [he]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  simp only [hx,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,overlapping]

theorem integral_periodogram (ht : IsTranslationInvariant ν) (S : Finset Site) :
    (∫ p, (periodogram ν S p).re ∂torusHaar (Fin 3)) = (S.card : ℝ) := by
  have he : overlapping S 0 = S := by ext; simp [overlapping]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [periodogram_real ht]
  simpa only [mFourier_zero,ContinuousMap.one_apply,one_mul,he,spinTwoPoint_zero,
    Complex.ofReal_one,mul_one,Complex.ofReal_natCast] using integral_periodogram_mode ν S 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
