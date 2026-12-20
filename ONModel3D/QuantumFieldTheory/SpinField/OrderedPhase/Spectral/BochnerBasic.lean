module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Observable
import ONModel3D.StatisticalMechanics.Translation

/-! Stationarity makes a real one-site correlation even. Its quadratic
forms on finite boxes are second moments, also when individual
correlations have no fixed sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open MeasureTheory Filter
open QFTModel.ONModel3D.StatisticalMechanics

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {A : C(Spin N,ℝ)}

theorem corr_zero (ha : Normalized ν A) : corr ν A 0 = 1 := by
  simpa only [corr,sq] using ha.square

theorem corr_shift (ht : IsTranslationInvariant ν) (A : C(Spin N,ℝ)) (x y : Site) :
    (∫ σ, A (σ x) * A (σ y) ∂ν.toMeasure) = corr ν A (y-x) := by
  have hc : Continuous fun σ : SpinConfiguration N => A (σ 0) * A (σ (y-x)) :=
    (A.continuous.comp (continuous_apply 0)).mul (A.continuous.comp (continuous_apply _))
  have h := integral_translate x ν hc
  rw [(translationInvariant_iff _).mp ht x] at h
  simpa only [corr,shift,add_zero,add_sub_cancel] using h.symm

theorem corr_neg (ht : IsTranslationInvariant ν) (A : C(Spin N,ℝ)) (y : Site) :
    corr ν A (-y) = corr ν A y := by
  have h := corr_shift ht A y 0
  rw [zero_sub] at h
  rw [← h,corr]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

theorem integral_sq_sum_eq_corr (ht : IsTranslationInvariant ν) (A : C(Spin N,ℝ))
    (S : Finset Site) (c : Site → ℝ) :
    (∫ σ, (∑ x ∈ S, c x * A (σ x))^2 ∂ν.toMeasure) =
      ∑ x ∈ S, ∑ y ∈ S, c x * c y * corr ν A (y-x) := by
  have hi (x y : Site) : Integrable (fun σ => c x * c y * (A (σ x) * A (σ y))) ν.toMeasure :=
    (((A.continuous.comp (continuous_apply x)).mul (A.continuous.comp (continuous_apply y))).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  have he (σ : SpinConfiguration N) : (∑ x ∈ S, c x * A (σ x))^2 =
      ∑ x ∈ S, ∑ y ∈ S, c x * c y * (A (σ x) * A (σ y)) := by
    rw [sq,Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => mul_mul_mul_comm _ _ _ _
  simp only [he]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_finsetSum _ (fun y _ => hi x y)]
  simp only [integral_const_mul,corr_shift ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
