module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Balance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Score
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Relative entropy grows with the algebra, and it grows by no more than
the modular logarithm of the reference vector. The second bound uses the
commutants, which are ordered the other way. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Relative

open MeasureTheory Set
open UniqueCFT.Modular
open UniqueCFT.Modular.Logarithm (gap entropy)
open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {ψ Ω : H} {t : ℝ}

private theorem bounded (M : VonNeumannAlgebra H) (ψ Ω : H) (ht : 0 < t) :
    BddAbove (range fun X : ↥M => 2 * (expect ψ X.val).re -
      (t * (expect ψ (star X.val * X.val)).re + (expect Ω (X.val * star X.val)).re)) := by
  refine ⟨‖ψ‖ ^ 2 / t,forall_mem_range.mpr fun X => ?_⟩
  rw [score_term]
  exact linear_bound _ _ ht (sq_nonneg _)

theorem score_mono (h : M ≤ N) (ψ Ω : H) (ht : 0 < t) :
    score M (expect ψ) (expect Ω) t ≤ score N (expect ψ) (expect Ω) t :=
  ciSup_le fun X => le_ciSup_of_le (bounded N ψ Ω ht) ⟨X.val,h X.property⟩ le_rfl

/-- Scalar tests show that the relative entropy density is nonnegative. -/
theorem integrand_nonneg (M : VonNeumannAlgebra H) (hψ : ‖ψ‖ = 1) (hΩ : ‖Ω‖ = 1) (ht : 0 < t) :
    0 ≤ integrand (score M (expect ψ) (expect Ω)) t := by
  have hp : 0 < 1 + t := by linarith only [ht]
  refine sub_nonneg.mpr (le_ciSup_of_le (bounded M ψ Ω ht)
    ⟨((1/(1+t) : ℝ) : ℂ) • 1,M.toStarSubalgebra.smul_mem (one_mem M) _⟩ (le_of_eq ?_))
  rw [score_term]
  change _ = 2 * (⟪ψ, (((1/(1+t) : ℝ) : ℂ) • (1 : H →L[ℂ] H)) ψ⟫_ℂ).re -
    (t * ‖(((1/(1+t) : ℝ) : ℂ) • (1 : H →L[ℂ] H)) ψ‖ ^ 2 +
      ‖star (((1/(1+t) : ℝ) : ℂ) • (1 : H →L[ℂ] H)) Ω‖ ^ 2)
  rw [star_smul, star_one, RCLike.star_def, Complex.conj_ofReal, smul_apply, smul_apply,
    one_apply_eq_self, one_apply_eq_self, norm_smul, norm_smul, hψ, hΩ, inner_smul_right,
    Complex.re_ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hn : (⟪ψ, ψ⟫_ℂ).re = 1 := by
    have hs := inner_self_eq_norm_sq (𝕜 := ℂ) ψ
    rw [hψ, one_pow] at hs
    exact hs
  rw [hn]
  field_simp
  ring

private theorem measurable (M : VonNeumannAlgebra H) (ψ Ω : H) :
    AEStronglyMeasurable (integrand (score M (expect ψ) (expect Ω))) (volume.restrict (Ioi 0)) := by
  have ha : AntitoneOn (score M (expect ψ) (expect Ω)) (Ioi 0) := fun s hs t _ hst =>
    ciSup_le fun X => le_ciSup_of_le (bounded M ψ Ω hs) X (by
      rw [score_term, score_term]
      linarith only [mul_le_mul_of_nonneg_right hst (sq_nonneg ‖X.val ψ‖)])
  exact ((aemeasurable_restrict_of_antitoneOn measurableSet_Ioi ha).sub
    (by fun_prop)).aestronglyMeasurable

/-- A finite relative entropy is finite on every smaller algebra. -/
theorem integrable_mono (h : M ≤ N) (hψ : ‖ψ‖ = 1) (hΩ : ‖Ω‖ = 1)
    (hi : IntegrableOn (integrand (score N (expect ψ) (expect Ω))) (Ioi 0)) :
    IntegrableOn (integrand (score M (expect ψ) (expect Ω))) (Ioi 0) := by
  refine hi.mono' (measurable M ψ Ω) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (integrand_nonneg M hψ hΩ ht)]
  exact sub_le_sub_right (score_mono h ψ Ω ht) _

theorem relative_nonneg (M : VonNeumannAlgebra H) (hψ : ‖ψ‖ = 1) (hΩ : ‖Ω‖ = 1) :
    0 ≤ relative M (expect ψ) (expect Ω) :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht => integrand_nonneg M hψ hΩ ht

theorem relative_mono (h : M ≤ N) (hψ : ‖ψ‖ = 1) (hΩ : ‖Ω‖ = 1)
    (hi : IntegrableOn (integrand (score N (expect ψ) (expect Ω))) (Ioi 0)) :
    relative M (expect ψ) (expect Ω) ≤ relative N (expect ψ) (expect Ω) :=
  setIntegral_mono_on (integrable_mono h hψ hΩ hi) hi measurableSet_Ioi fun _ ht =>
    sub_le_sub_right (score_mono h ψ Ω ht) _

/-- The growth of the relative entropy is at most the growth of the
expected modular logarithm. -/
theorem gain_le (h : M ≤ N) (hM : Regular M ψ Ω) (hN : Regular N ψ Ω)
    (hψ : ‖ψ‖ = 1) (hΩ : ‖Ω‖ = 1)
    (hi : IntegrableOn (integrand (score N (expect ψ) (expect Ω))) (Ioi 0))
    (hi' : IntegrableOn (integrand (score M.commutant (expect ψ) (expect Ω))) (Ioi 0))
    (hm : IntegrableOn (gap (standard hM.last hM.last') ψ) (Ioi 0))
    (hn : IntegrableOn (gap (standard hN.last hN.last') ψ) (Ioi 0)) :
    relative N (expect ψ) (expect Ω) - relative M (expect ψ) (expect Ω) ≤
      entropy (standard hN.last hN.last') ψ - entropy (standard hM.last hM.last') ψ := by
  have hc : N.commutant ≤ M.commutant := UniqueCFT.Entropy.PulseWord.Algebra.anti h
  have h₁ := balance hM hψ (integrable_mono h hψ hΩ hi) hi' hm
  have h₂ := balance hN hψ hi (integrable_mono hc hψ hΩ hi') hn
  have h₃ := relative_mono hc hψ hΩ hi'
  linarith only [h₁,h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Relative
