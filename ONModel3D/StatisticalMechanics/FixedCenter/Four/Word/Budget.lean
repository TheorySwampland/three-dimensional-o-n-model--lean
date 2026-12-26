module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Comparison

/-! The second scalar entropy bound. The auxiliary table may be chosen using the entire record. -/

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

theorem Projects.integrable_auxiliary [IsFiniteMeasure ν] (hb : Measurable b)
    (p : XY.Charge V) :
    Integrable (fun ω => auxiliary χ ξ (A (R ω)) (b (R ω)) p) ν :=
  Integrable.of_bound ((measurable_auxiliary χ ξ g.rate hb p).comp g.record).aestronglyMeasurable
    1 (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact auxiliary_abs_le χ ξ _ _ p)

theorem Projects.budget [IsProbabilityMeasure ν] (hD : Shift.Entropy ν μ D)
    (hb : Measurable b) (hp : ∀ r j, 0 ≤ b r j)
    (hi : ∀ j, Integrable (fun ω => b (R ω) j) ν)
    (t : ℝ) (hm : Moment μ (fun ω => t * ∑ k, XY.re (η k (θ ω))) B) :
    t * (∫ ω, ∑ k, auxiliary χ ξ (A (R ω)) (b (R ω)) (η k) ∂ν) ≤
      D + B + ∫ ω, payment χ ξ (A (R ω)) (b (R ω)) ∂ν := by
  have h₁ := (integrable_finsetSum Finset.univ fun k _ =>
    g.integrable_auxiliary (ν := ν) ξ hb (η k)).const_mul t
  have h₂ := g.integrable_payment ξ hb hi
  have h₃ := entropy_test hD (g.calibrate ξ η hb hp t hm) (h₁.sub' h₂)
  rw [integral_sub h₁ h₂, integral_const_mul] at h₃
  exact sub_le_iff_le_add.mp h₃

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
