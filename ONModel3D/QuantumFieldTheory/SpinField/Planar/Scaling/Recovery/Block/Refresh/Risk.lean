module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Squared risk of a predictor on an observed sigma algebra

For a reading bounded by one, clipping its conditional expectation
only changes its values on a null set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Refresh

open MeasureTheory Filter

variable {Ω : Type} {A B : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y Z : Ω → ℝ}

def risk (μ : Measure Ω) (A : MeasurableSpace Ω) (Y : Ω → ℝ) : ℝ :=
  ∫ x, (Y x - (μ[Y | A]) x)^2 ∂μ

def clip (x : ℝ) := max (-1) (min 1 x)

theorem clip_bound (x : ℝ) : |clip x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_eq {x : ℝ} (h : |x| ≤ 1) : clip x = x := by
  rw [clip,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

theorem measurable_clip : Measurable clip :=
  measurable_const.max (measurable_const.min measurable_id)

theorem integral_unit (hy : Measurable Y) (h : ∀ x, |Y x| ≤ 1) :
    Integrable Y μ :=
  Integrable.of_bound hy.aestronglyMeasurable 1
    (.of_forall fun x => (Real.norm_eq_abs _).trans_le (h x))

theorem clip_ae (ha : A ≤ m) (hy : Measurable Y) (h : ∀ x, |Y x| ≤ 1) :
    clip ∘ μ[Y | A] =ᵐ[μ] μ[Y | A] := by
  have hi : Integrable Y μ := integral_unit hy h
  have h₁ := condExp_mono (m := A) (integrable_const (-1:ℝ)) hi
    (.of_forall fun x => (abs_le.mp (h x)).1)
  have h₂ := condExp_mono (m := A) hi (integrable_const (1:ℝ))
    (.of_forall fun x => (abs_le.mp (h x)).2)
  rw [condExp_const ha] at h₁ h₂
  filter_upwards [h₁,h₂] with x hx hx' using clip_eq (abs_le.mpr ⟨hx,hx'⟩)

theorem error_bound {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x - y| ≤ 2 :=
  (abs_sub x y).trans ((add_le_add hx hy).trans_eq one_add_one_eq_two)

theorem square_bound {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |(x-y)^2| ≤ 4 := by
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) (error_bound hx hy) 2).trans_eq (show (2:ℝ)^2 = 4 by norm_num)

theorem square_integrable (hy : Measurable Y) (hz : Measurable Z)
    (hY : ∀ x, |Y x| ≤ 1) (hZ : ∀ x, |Z x| ≤ 1) :
    Integrable (fun x => (Y x - Z x)^2) μ :=
  Integrable.of_bound ((hy.sub hz).pow_const 2).aestronglyMeasurable 4
    (.of_forall fun x => (Real.norm_eq_abs _).trans_le (square_bound (hY x) (hZ x)))

theorem risk_split (ha : A ≤ m) (hy : Measurable Y) (hY : ∀ x, |Y x| ≤ 1)
    (hz : Measurable[A] Z) (hZ : ∀ x, |Z x| ≤ 1) :
    (∫ x, (Y x - Z x)^2 ∂μ) = risk μ A Y + ∫ x, ((μ[Y | A]) x - Z x)^2 ∂μ := by
  let X := clip ∘ μ[Y | A]
  let R := fun x => X x - Z x
  have hx : Measurable[A] X := measurable_clip.comp stronglyMeasurable_condExp.measurable
  have hX : ∀ x, |X x| ≤ 1 := fun x => clip_bound _
  have hr : Measurable[A] R := hx.sub hz
  have hr' : ∀ᵐ x ∂μ, ‖R x‖ ≤ 2 := .of_forall fun x =>
    (Real.norm_eq_abs _).trans_le (error_bound (hX x) (hZ x))
  have hm : AEStronglyMeasurable R μ := (hr.mono ha le_rfl).aestronglyMeasurable
  have hi : Integrable Y μ := integral_unit hy hY
  have hj := integral_unit (μ := μ) (hx.mono ha le_rfl) hX
  have h₁ := hi.mul_bdd hm hr'
  have h₂ := hj.mul_bdd hm hr'
  have ht : X =ᵐ[μ] μ[Y | A] := clip_ae ha hy hY
  have he : (∫ x, Y x * R x ∂μ) = ∫ x, X x * R x ∂μ := by
    have hp := condExp_mul_of_stronglyMeasurable_right hr.stronglyMeasurable h₁ hi
    exact (integral_condExp (μ := μ) (f := Y * R) ha).symm.trans
      ((integral_congr_ae hp).trans
        (integral_congr_ae ((ht.symm).mul (EventuallyEq.rfl : R =ᵐ[μ] R))))
  have hc : (∫ x, 2 * (Y x * R x - X x * R x) ∂μ) = 0 := by
    rw [integral_const_mul,integral_sub h₁ h₂,he,sub_self,mul_zero]
  have hz' := hz.mono ha le_rfl
  have hx' := hx.mono ha le_rfl
  have hu := square_integrable (μ := μ) hy hx' hY hX
  have hv := square_integrable (μ := μ) hx' hz' hX hZ
  have hp : (∫ x, (Y x - X x)^2 ∂μ) = risk μ A Y :=
    integral_congr_ae (ht.mono fun x hh => by dsimp only; rw [hh])
  have hq : (∫ x, (X x - Z x)^2 ∂μ) = ∫ x, ((μ[Y | A]) x - Z x)^2 ∂μ :=
    integral_congr_ae (ht.mono fun x hh => by dsimp only; rw [hh])
  have hw : Integrable (fun x => Y x * R x - X x * R x) μ := h₁.sub h₂
  rw [← hp,← hq,← integral_add hu hv,← add_zero (∫ x, (Y x - X x)^2 + (X x - Z x)^2 ∂μ),
    ← hc,← integral_add (hu.fun_add hv) (hw.const_mul 2)]
  exact integral_congr_ae (.of_forall fun x => by dsimp only [R]; ring)

theorem nested (ha : A ≤ m) (hb : B ≤ A) (hy : Measurable Y) (hY : ∀ x, |Y x| ≤ 1) :
    risk μ B Y = risk μ A Y + ∫ x, ((μ[Y | A]) x - (μ[Y | B]) x)^2 ∂μ := by
  let Z := clip ∘ μ[Y | B]
  have hz : Measurable[B] Z := measurable_clip.comp stronglyMeasurable_condExp.measurable
  have he : Z =ᵐ[μ] μ[Y | B] := clip_ae (hb.trans ha) hy hY
  have h₁ : (∫ x, (Y x - Z x)^2 ∂μ) = risk μ B Y :=
    integral_congr_ae (he.mono fun x hh => by dsimp only; rw [hh])
  have h₂ : (∫ x, ((μ[Y | A]) x - Z x)^2 ∂μ) =
      ∫ x, ((μ[Y | A]) x - (μ[Y | B]) x)^2 ∂μ :=
    integral_congr_ae (he.mono fun x hh => by dsimp only; rw [hh])
  rw [← h₁,← h₂]
  exact risk_split ha hy hY (hz.mono hb le_rfl) fun x => clip_bound _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Refresh
end
