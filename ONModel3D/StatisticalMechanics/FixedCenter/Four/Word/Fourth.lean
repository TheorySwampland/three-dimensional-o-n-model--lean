module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Continuity

/-! Payment of fourth moments by testing doubled words in the reference graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open MeasureTheory PhaseDiagram
open Five.Change (Moment)
open scoped ENNReal

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {V E J : Type} [Fintype V] [Fintype E] [Fintype J]
  {μ ν : Measure Ω} {D B : ℝ} {R : Ω → S} {θ : Ω → V → Circle}
  {χ : E → XY.Charge V} {A : S → E → ℝ}
variable (ξ : J → XY.Charge V) {K : Type} [Fintype K] (η : K → XY.Charge V)
  (g : Projects μ R θ χ A) {b : S → J → ℝ}
include g

theorem Projects.auxiliary_nonneg [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    (hD : Shift.Entropy ν μ D) (hp : ∀ r j, 0 ≤ b r j) :
    ∀ᵐ ω ∂ν, ∀ p, 0 ≤ auxiliary χ ξ (A (R ω)) (b (R ω)) p :=
  (entropy_ac hD).ae_le (g.nonneg.mono fun _ hA => Word.auxiliary_nonneg χ ξ hA (hp _))

theorem Projects.payment_nonneg [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    (hD : Shift.Entropy ν μ D) (hp : ∀ r j, 0 ≤ b r j) :
    ∀ᵐ ω ∂ν, 0 ≤ payment χ ξ (A (R ω)) (b (R ω)) :=
  (entropy_ac hD).ae_le (g.nonneg.mono fun _ hA => Word.payment_nonneg χ ξ hA (hp _))

theorem Projects.integrable_power [IsFiniteMeasure ν] (hb : Measurable b)
    (p : XY.Charge V) (m : ℕ) :
    Integrable (fun ω => auxiliary χ ξ (A (R ω)) (b (R ω)) p ^ m) ν := by
  refine Integrable.of_bound
    (((measurable_auxiliary χ ξ g.rate hb p).comp g.record).pow_const m).aestronglyMeasurable
    1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (auxiliary_abs_le χ ξ _ _ p)

theorem Projects.fourth [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hD : Shift.Entropy ν μ D) (hb : Measurable b) (hp : ∀ r j, 0 ≤ b r j)
    (hi : ∀ j, Integrable (fun ω => b (R ω) j) ν) {t : ℝ} (ht : 0 ≤ t)
    (hm : Moment μ (fun ω => t * ∑ k, XY.re ((η k ^ 2) (θ ω))) B) :
    t * (∫ ω, ∑ k, auxiliary χ ξ (A (R ω)) (b (R ω)) (η k) ^ 4 ∂ν) ≤
      D + B + ∫ ω, payment χ ξ (A (R ω)) (b (R ω)) ∂ν := by
  refine le_trans ?_ (g.budget ξ (fun k => η k ^ 2) hD hb hp hi t hm)
  refine mul_le_mul_of_nonneg_left (integral_mono_ae
    (integrable_finsetSum _ fun k _ => g.integrable_power ξ hb (η k) 4)
    (integrable_finsetSum _ fun k _ => g.integrable_auxiliary ξ hb (η k ^ 2)) ?_) ht
  filter_upwards [(entropy_ac hD).ae_le g.nonneg] with ω hA
  exact Finset.sum_le_sum fun k _ => auxiliary_fourth χ ξ hA (hp _) (η k)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
