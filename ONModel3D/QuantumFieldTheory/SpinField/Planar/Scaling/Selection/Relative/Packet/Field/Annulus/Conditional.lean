module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Test
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! The conditional reading has a version bounded on the entire field space.
Taking its signed power as a test recovers the corresponding moment,
while conditional separation recovers every bounded exterior pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open Critical NonGaussian MeasureTheory Filter
open Recovery.Strong.Magnetic (info info_le)
open scoped ENNReal

variable {H Y : Field 2 → ℝ} {μ : FieldLaw 2} {r R : Spacing} {p : ℕ}

theorem Local.predict (h : Local r H) (μ : FieldLaw 2) (hr : r.val ≤ R.val/2) :
    ∃ Y, Prediction μ R H Y := by
  obtain ⟨C,hC⟩ := h.bounded
  let P := μ.toMeasure[H | info (band 0 R.val)]
  have hi := (h.mem μ 2).integrable one_le_two
  have hc : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hl := condExp_mono (m := info (band 0 R.val)) (integrable_const (-C)) hi
    (.of_forall fun ω => (abs_le.mp (hC ω)).1)
  have hu := condExp_mono (m := info (band 0 R.val)) hi (integrable_const C)
    (.of_forall fun ω => (abs_le.mp (hC ω)).2)
  rw [condExp_const (info_le (band 0 R.val))] at hl hu
  refine ⟨fun ω => max (-C) (min C (P ω)),h.inner hr,
    measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable),
    ⟨C, fun ω => abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hc) (min_le_left _ _)⟩⟩,?_⟩
  filter_upwards [hl,hu] with ω h₁ h₂
  exact (congrArg (max (-C)) (min_eq_right h₂)).trans (max_eq_right h₁)

theorem Prediction.bound (h : Prediction μ R H Y) (hH : Local r H) (hp : 0 < p) :
    lpNorm Y p μ.toMeasure ≤ lpNorm H p μ.toMeasure := by
  rw [← toReal_eLpNorm,eLpNorm_congr_ae h.value,toReal_eLpNorm]
  exact ENNReal.toReal_mono (hH.mem μ p).eLpNorm_ne_top
    (eLpNorm_condExp_le_eLpNorm _ (by exact_mod_cast hp))

theorem Prediction.power (h : Prediction μ R H Y) (hH : Local r H) (hp : 2 ≤ p) :
    (∫ ω, |Y ω|^p ∂μ.toMeasure) =
      ∫ ω, H ω * Y ω * |Y ω|^(p-2) ∂μ.toMeasure := by
  let F := fun ω => Y ω * |Y ω|^(p-2)
  have hm : Measurable[info (band 0 R.val)] F := by
    let _ : MeasurableSpace (Field 2) := info (band 0 R.val)
    exact h.annular.mul (h.annular.abs.pow_const _)
  have hi := (hH.mem μ 2).integrable one_le_two
  obtain ⟨C,hC⟩ := h.bounded
  have hb : ∀ᵐ ω ∂μ.toMeasure, ‖F ω‖ ≤ C * C^(p-2) := by
    refine .of_forall fun ω => ?_
    dsimp only [F]
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_abs]
    exact mul_le_mul (hC ω) (pow_le_pow_left₀ (abs_nonneg _) (hC ω) _)
      (by positivity) ((abs_nonneg _).trans (hC ω))
  have he := condExp_mul_of_stronglyMeasurable_right hm.stronglyMeasurable
    (hi.mul_bdd (hm.mono (info_le _) le_rfl).aestronglyMeasurable hb) hi
  simp_rw [mul_assoc]
  refine (integral_congr_ae ?_).trans ((integral_condExp (μ := μ.toMeasure)
    (f := H * F) (info_le (band 0 R.val))).trans ?_)
  · filter_upwards [he,h.value] with ω h₁ h₂
    rw [h₁,Pi.mul_apply,← h₂]
    dsimp only [F]
    rw [← mul_assoc,← sq,← sq_abs,← pow_add,
      Nat.add_sub_of_le hp]
  rfl

theorem Prediction.remote (h : Prediction μ R H Y) (hH : Local r H)
    (hsep : Recovery.Separation.Conditional μ (within 0 R.val) (beyond 0 R.val) (band 0 R.val))
    (Z : Field 2 → ℝ) (hz : Measurable[info (beyond 0 R.val)] Z)
    (hb : ∃ B, ∀ ω, |Z ω| ≤ B) :
    (∫ ω, Y ω * Z ω ∂μ.toMeasure) = ∫ ω, H ω * Z ω ∂μ.toMeasure := by
  obtain ⟨B,hB⟩ := hb
  have hZ : MemLp Z 2 μ.toMeasure :=
    MemLp.of_bound (hz.mono (info_le _) le_rfl).aestronglyMeasurable B
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hB ω))
  refine (integral_congr_ae ?_).trans (pair hsep h.inside hz (hH.mem μ 2) hZ)
  exact h.value.mul (.refl _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
