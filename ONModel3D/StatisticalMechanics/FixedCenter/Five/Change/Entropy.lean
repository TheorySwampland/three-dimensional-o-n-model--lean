module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Moment
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Tactic.Linarith

/-! The two-change variational inequality. Only an integrable lower estimate
on the combination of the forward and backward tests is needed under the
actual law. The two logarithmic Jacobians need no separate integrability proof. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change

open MeasureTheory InformationTheory

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {ρ F G V : X → ℝ} {B ℓ : ℝ}

variable [IsProbabilityMeasure μ]

/-- The affine lower bound on the exponential supplies an integrable majorant
even when the test is unbounded below. -/
theorem Relative.majorant (hr : Relative μ ν ρ) (hF : Moment ν F B) :
    ∃ U : X → ℝ, Integrable U μ ∧ (∀ x, F x ≤ U x) ∧
      (∫ x, U x ∂μ) ≤ B + ∫ x, Real.log (ρ x) ∂μ := by
  let W (x : X) := Real.exp (F x - B - Real.log (ρ x))
  have hw : Integrable W μ := (hr.normalize hF).integrable
  have hw1 : (∫ x, W x ∂μ) ≤ 1 := by simpa only [Real.exp_zero] using (hr.normalize hF).integral_le
  have h1 := (integrable_const B).add hr.integrable
  have h2 := hw.sub (integrable_const 1)
  refine ⟨fun x => B + Real.log (ρ x) + (W x - 1), h1.add h2, fun x => ?_, ?_⟩
  · dsimp only [W]
    linarith only [Real.add_one_le_exp (F x - B - Real.log (ρ x))]
  · erw [integral_add h1 h2, integral_add (integrable_const _) hr.integrable,
      integral_sub hw (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    linarith only [hw1]

theorem Relative.variation (hr : Relative μ ν ρ) (hF : Moment ν F B)
    (hV : Integrable V μ) (h : ∀ᵐ x ∂μ, V x ≤ F x) :
    (∫ x, V x ∂μ) ≤ B + ∫ x, Real.log (ρ x) ∂μ := by
  obtain ⟨U, hU, hFU, hi⟩ := hr.majorant hF
  exact (integral_mono_ae hV hU (h.mono fun _ hx => hx.trans (hFU _))).trans hi

/-- Cancel the first variation by combining the forward test with a small
backward change of variables. -/
theorem Relative.cancel (hr : Relative μ ν ρ) (hF : Moment ν F B)
    (hG : Moment ν G 0) (hℓ : 0 < ℓ) (hV : Integrable V μ)
    (h : ∀ᵐ x ∂μ, V x ≤ F x + ℓ⁻¹ * G x) :
    (∫ x, V x ∂μ) ≤ B + (1 + ℓ⁻¹) * ∫ x, Real.log (ρ x) ∂μ := by
  obtain ⟨U, hU, hFU, hi⟩ := hr.majorant hF
  obtain ⟨W, hW, hGW, hj⟩ := hr.majorant hG
  have h0 := (inv_pos.mpr hℓ).le
  calc
    _ ≤ ∫ x, U x + ℓ⁻¹ * W x ∂μ :=
      integral_mono_ae hV (hU.add (hW.const_mul _)) (h.mono fun x hx =>
        hx.trans (add_le_add (hFU x) (mul_le_mul_of_nonneg_left (hGW x) h0)))
    _ ≤ _ := by
      rw [integral_add hU (hW.const_mul _), integral_const_mul]
      linarith only [hi, mul_le_mul_of_nonneg_left hj h0]

/-- The cancellation estimate also applies to marked observations. Only the
unmarked law needs a density relative to the reference experiment. -/
theorem Relative.cancel_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X₀ : Ω → X}
    {W : Ω → ℝ} (hr : Relative μ ν ρ) (hX : Measurable X₀) (hμ : P.map X₀ = μ)
    (hF : Moment ν F B) (hG : Moment ν G 0) (hℓ : 0 < ℓ) (hW : Integrable W P)
    (h : ∀ᵐ ω ∂P, W ω ≤ F (X₀ ω) + ℓ⁻¹ * G (X₀ ω)) :
    (∫ ω, W ω ∂P) ≤ B + (1 + ℓ⁻¹) * ∫ x, Real.log (ρ x) ∂μ := by
  obtain ⟨U, hU, hFU, hi⟩ := hr.majorant hF
  obtain ⟨Y, hY, hGY, hj⟩ := hr.majorant hG
  have h0 := (inv_pos.mpr hℓ).le
  have hm : MeasurePreserving X₀ P μ := ⟨hX, hμ⟩
  have hu := hm.integrable_comp_of_integrable hU
  have hy := hm.integrable_comp_of_integrable hY
  have eq (g : X → ℝ) (hg : Integrable g μ) :
      (∫ ω, (g ∘ X₀) ω ∂P) = ∫ x, g x ∂μ := by
    rw [← hμ] at hg ⊢
    exact (integral_map hX.aemeasurable hg.aestronglyMeasurable).symm
  calc
    _ ≤ ∫ ω, (U ∘ X₀) ω + ℓ⁻¹ * (Y ∘ X₀) ω ∂P :=
      integral_mono_ae hW (hu.add (hy.const_mul _)) (h.mono fun ω hω =>
        hω.trans (add_le_add (hFU _) (mul_le_mul_of_nonneg_left (hGY _) h0)))
    _ ≤ _ := by
      rw [integral_add hu (hy.const_mul _), integral_const_mul, eq U hU, eq Y hY]
      linarith only [hi, mul_le_mul_of_nonneg_left hj h0]

theorem cancel_kl [IsProbabilityMeasure ν] (hr : klDiv μ ν ≠ ⊤) (hF : Moment ν F B)
    (hG : Moment ν G 0) (hℓ : 0 < ℓ) (hV : Integrable V μ)
    (h : ∀ᵐ x ∂μ, V x ≤ F x + ℓ⁻¹ * G x) :
    (∫ x, V x ∂μ) ≤ B + (1 + ℓ⁻¹) * (klDiv μ ν).toReal := by
  obtain ⟨h1, h2⟩ := klDiv_ne_top_iff.mp hr
  rw [toReal_klDiv h1 h2, probReal_univ, probReal_univ, add_sub_cancel_right]
  exact (Relative.of_ac h1 h2).cancel hF hG hℓ hV h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change
end
