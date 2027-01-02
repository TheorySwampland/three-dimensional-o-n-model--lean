module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Screen.Product
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-! Screening on the interior leaves the outer prediction unchanged. A subtracted correction contributes only its positive majorant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter MeasureTheory
open Critical Reference
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (band within beyond pair)
open Recovery.Strong.Magnetic (info info_le info_mono)
open Chain.Scale.Report.Gain.Joining
open Network
open SiteData (shadow)
open scoped Classical

variable {μ : FieldLaw 2} {U S T : Set Volume.Space} {X Y H Z W : Field 2 → ℝ}
    {x : Point 2} {L : ℝ} {ι : Type}
local notation "μ₀" => μ.toMeasure

theorem Screened.shadow_eq (h : Screened μ U X Y)
    (hd : ∀ z ∈ band x L, Volume.center z ∉ U) :
    shadow μ Y x L =ᵐ[μ₀] shadow μ X x L := by
  have hm := info_le (band x L)
  refine ae_eq_condExp_of_forall_setIntegral_eq hm h.inside.1.integrable
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable
  intro E hE _
  have he := hm _ hE
  let H := E.indicator (fun _ : Field 2 => (1:ℝ))
  have hu : Situated μ Uᶜ H := by
    refine ⟨⟨measurable_const.indicator he,1,.of_forall fun ω => ?_⟩,
      (measurable_const.indicator hE).mono (info_mono hd) le_rfl⟩
    by_cases hω : ω ∈ E <;> simp [H,hω]
  have ha (Z : Field 2 → ℝ) : (fun ω => Z ω * H ω) = E.indicator Z := by
    funext ω
    by_cases hω : ω ∈ E <;> simp [H,hω]
  change (∫ ω in E, μ₀[Y | info (band x L)] ω ∂μ₀) = _
  rw [setIntegral_condExp hm h.output.1.integrable hE,
    ← integral_indicator he,← integral_indicator he,← ha,← ha]
  exact h.test disjoint_compl_right hu

theorem Screened.step (h : Screened μ U X Y)
    (hd : ∀ z ∈ band x L, Volume.center z ∉ U)
    (hz : Capped μ₀ Z) (hw : Capped μ₀ W)
    (hb : ∀ᵐ ω ∂μ₀, |Z ω| ≤ W ω) :
    (fun ω => |shadow μ (X-Z) x L ω|) ≤ᵐ[μ₀]
      shadow μ W x L + shadow μ (fun ω => |Y ω|) x L := by
  have hle := condExp_mono (m := info (band x L)) hz.integrable.abs hw.integrable hb
  filter_upwards [h.shadow_eq hd,condExp_sub h.inside.1.integrable hz.integrable (info (band x L)),
    norm_condExp_le (μ := μ₀) (m := info (band x L)) Y,
    norm_condExp_le (μ := μ₀) (m := info (band x L)) Z,hle] with ω he hs hy hz' hl
  change μ₀[Y | info (band x L)] ω = μ₀[X | info (band x L)] ω at he
  change |μ₀[X-Z | info (band x L)] ω| ≤ μ₀[W | info (band x L)] ω +
    μ₀[(fun z => |Y z|) | info (band x L)] ω
  simp only [Pi.sub_apply] at hs
  simp only [Real.norm_eq_abs] at hy hz'
  rw [hs,← he,add_comm]
  refine le_trans ?_ (add_le_add hy (hz'.trans hl))
  simpa only [sub_zero,zero_sub,abs_neg] using
    (abs_sub_le (μ₀[Y | info (band x L)] ω) 0 (μ₀[Z | info (band x L)] ω))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
