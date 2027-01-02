module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Screen.Conditional

/-! Extend exact screening to arbitrary square-integrable exterior tests by identifying the exterior conditional expectation. -/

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

local notation "m₀" => info (Volume.center ⁻¹' Uᶜ)

theorem Screened.trace (h : Screened μ U X Y) :
    μ₀[Y | m₀] =ᵐ[μ₀] μ₀[X | m₀] := by
  have hm := info_le (Volume.center ⁻¹' Uᶜ)
  refine ae_eq_condExp_of_forall_setIntegral_eq hm h.inside.1.integrable
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable
  intro E hE _
  have he := hm _ hE
  let V := E.indicator (fun _ : Field 2 => (1:ℝ))
  have hv : Situated μ Uᶜ V := by
    refine ⟨⟨measurable_const.indicator he,1,.of_forall fun ω => ?_⟩,
      measurable_const.indicator hE⟩
    by_cases hω : ω ∈ E <;> simp [V,hω]
  have ha (Z : Field 2 → ℝ) : (fun ω => Z ω * V ω) = E.indicator Z := by
    funext ω
    by_cases hω : ω ∈ E <;> simp [V,hω]
  rw [setIntegral_condExp hm h.output.1.integrable hE,
    ← integral_indicator he,← integral_indicator he,← ha,← ha]
  exact h.test disjoint_compl_right hv

theorem Screened.exterior (h : Screened μ U X Y)
    (hH : Measurable[info (Volume.center ⁻¹' Uᶜ)] H) (hh : MemLp H 2 μ₀) :
    (∫ ω, H ω * Y ω ∂μ₀) = ∫ ω, H ω * X ω ∂μ₀ := by
  have he (Z : Field 2 → ℝ) (hz : MemLp Z 2 μ₀) :
      (∫ ω, H ω * Z ω ∂μ₀) = ∫ ω, H ω * μ₀[Z | m₀] ω ∂μ₀ := by
    have hv := condExp_mul_of_stronglyMeasurable_left hH.stronglyMeasurable
      (hh.integrable_mul hz) (hz.integrable one_le_two)
    exact (integral_condExp (info_le _)).symm.trans (integral_congr_ae hv)
  rw [he _ h.output.1.mem,he _ h.inside.1.mem]
  exact integral_congr_ae (h.trace.mono fun ω hω => congrArg (H ω * ·) hω)

theorem Screened.scale (h : Screened μ U X Y) (a : ℝ) :
    Screened μ U (a • X) (a • Y) := by
  refine ⟨⟨h.inside.1.scale a,measurable_const.mul h.inside.2⟩,
    ⟨h.output.1.scale a,measurable_const.mul h.output.2⟩,?_⟩
  intro S H hd hH
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,h.test hd hH]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
