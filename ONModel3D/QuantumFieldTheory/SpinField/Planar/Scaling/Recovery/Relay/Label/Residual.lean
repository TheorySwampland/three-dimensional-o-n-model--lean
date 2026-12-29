module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Linarith

/-! A bounded version of the error of conditioning a unit test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open MeasureTheory Filter

variable {Ω : Type*} {L X : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F G : Ω → ℝ} {C : ℝ}

def clip (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clip_nonneg (x : ℝ) : 0 ≤ clip x := le_max_left ..

theorem clip_le_one (x : ℝ) : clip x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem clip_eq {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : clip x = x := by
  rw [clip,min_eq_right h₁,max_eq_right h₀]

theorem measurable_clip : Measurable clip :=
  measurable_const.max (measurable_const.min measurable_id)

theorem integrable_bound (hF : Measurable F) (hb : ∀ᵐ ω ∂μ, |F ω| ≤ C) : Integrable F μ :=
  Integrable.of_bound hF.aestronglyMeasurable C (by simpa only [Real.norm_eq_abs] using hb)

theorem condExp_unit (hL : L ≤ m) (hF : Measurable F)
    (hb : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1) :
    ∀ᵐ ω ∂μ, 0 ≤ (μ[F | L]) ω ∧ (μ[F | L]) ω ≤ 1 := by
  have hi := integrable_bound (μ := μ) hF (.of_forall fun ω =>
    (abs_of_nonneg (hb ω).1).trans_le (hb ω).2)
  have h₀ : 0 ≤ᵐ[μ] μ[F | L] := condExp_nonneg (.of_forall fun ω => (hb ω).1)
  have h₁ := condExp_mono (m := L) hi (integrable_const (1:ℝ))
    (.of_forall fun ω => (hb ω).2)
  rw [condExp_const (μ := μ) hL (1:ℝ)] at h₁
  exact h₀.and h₁

theorem integral_mul_condExp (hL : L ≤ m) (hF : Integrable F μ)
    (hG : Measurable[L] G) (hI : Integrable (F * G) μ) :
    (∫ ω, F ω * G ω ∂μ) = ∫ ω, (μ[F | L]) ω * G ω ∂μ := by
  change (∫ ω, (F * G) ω ∂μ) = ∫ ω, (μ[F | L] * G) ω ∂μ
  exact (integral_condExp (μ := μ) (f := F * G) hL).symm.trans
    (integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hG.stronglyMeasurable hI hF))

def centered (μ : Measure Ω) (L : MeasurableSpace Ω) (F : Ω → ℝ) (ω : Ω) : ℝ :=
  F ω - clip ((μ[F | L]) ω)

omit [IsFiniteMeasure μ] in
theorem centered_measurable (hLX : L ≤ X) (hF : Measurable[X] F) :
    Measurable[X] (centered μ L F) :=
  hF.sub (measurable_clip.comp
    (stronglyMeasurable_condExp.measurable.mono hLX le_rfl))

omit [IsFiniteMeasure μ] in
theorem centered_bound (hb : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1) (ω : Ω) :
    |centered μ L F ω| ≤ 1 := by
  have ⟨h₀,h₁⟩ := hb ω
  have hc₀ := clip_nonneg ((μ[F | L]) ω)
  have hc₁ := clip_le_one ((μ[F | L]) ω)
  exact abs_le.mpr ⟨by unfold centered; linarith,by unfold centered; linarith⟩

theorem centered_ae (hL : L ≤ m) (hF : Measurable F)
    (hb : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1) :
    centered μ L F =ᵐ[μ] F - μ[F | L] := by
  filter_upwards [condExp_unit (μ := μ) hL hF hb] with ω hω
  exact congrArg (F ω - ·) (clip_eq hω.1 hω.2)

theorem integral_centered_mul (hL : L ≤ m) (hF : Measurable F)
    (hb : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1)
    (hG : Measurable[L] G) (hC : ∀ᵐ ω ∂μ, |G ω| ≤ C) :
    (∫ ω, centered μ L F ω * G ω ∂μ) = 0 := by
  have hi := integrable_bound (μ := μ) hF (.of_forall fun ω =>
    (abs_of_nonneg (hb ω).1).trans_le (hb ω).2)
  have hm : AEStronglyMeasurable G μ := (hG.mono hL le_rfl).aestronglyMeasurable
  have hC' : ∀ᵐ ω ∂μ, ‖G ω‖ ≤ C := by simpa only [Real.norm_eq_abs] using hC
  have h₁ := hi.mul_bdd hm hC'
  have h₂ := (integrable_condExp (μ := μ) (m := L) (f := F)).mul_bdd hm hC'
  calc
    _ = ∫ ω, (F ω - (μ[F | L]) ω) * G ω ∂μ :=
      integral_congr_ae ((centered_ae hL hF hb).mul (EventuallyEq.rfl : G =ᵐ[μ] G))
    _ = (∫ ω, F ω * G ω ∂μ) - ∫ ω, (μ[F | L]) ω * G ω ∂μ := by
      simp only [sub_mul]
      exact integral_sub h₁ h₂
    _ = 0 := sub_eq_zero.mpr (integral_mul_condExp hL hi hG h₁)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
