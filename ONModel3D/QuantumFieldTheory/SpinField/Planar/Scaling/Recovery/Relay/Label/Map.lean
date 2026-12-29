module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Coarsen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport.Pull

/-! A bounded selected residual is unchanged by transporting the
observation through its actual marginal law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open Finset Filter MeasureTheory

variable {Ω Y I : Type*} {L : MeasurableSpace Y} [mΩ : MeasurableSpace Ω]
    [m : MeasurableSpace Y] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {μ : Measure Ω} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Ω → Y} {g : Y → I} {F : I → Y → ℝ}

theorem selected_centered_map (hs : MeasurePreserving s μ ν) (hL : L ≤ m)
    (hg : Measurable g) (hF : ∀ i, Measurable (F i)) (hFb : ∀ i y, 0 ≤ F i y ∧ F i y ≤ 1) :
    (∫ ω, centered (m := mΩ) μ (L.comap s) (F (g (s ω)) ∘ s) ω ∂μ) =
      ∫ y, centered (m := m) ν L (F (g y)) y ∂ν := by
  have hU : L.comap s ≤ mΩ := Plane.Transport.pulled_le hs hL
  change (∫ ω, centered (m := mΩ) μ (L.comap s) ((fun i => F i ∘ s) ((g ∘ s) ω)) ω ∂μ) = _
  rw [selected_centered (m := mΩ) (μ := μ) (g := g ∘ s) (F := fun i => F i ∘ s) hU (hg.comp hs.measurable)
    (fun i => (hF i).comp hs.measurable) (fun i ω => hFb i (s ω)),
    selected_centered (m := m) (μ := ν) hL hg hF hFb]
  apply sum_congr rfl
  intro i _
  have hM : Measurable (mark g i) := mark_measurable hg i
  have hMi : Integrable (mark g i) ν := integrable_bound hM (.of_forall fun y =>
    (abs_of_nonneg (mark_unit g i y).1).trans_le (mark_unit g i y).2)
  have he : mark (g ∘ s) i = mark g i ∘ s := by
    funext ω
    rfl
  have hp : (forecast (m := m) ν L g i) ∘ s =ᵐ[μ] forecast (m := mΩ) μ (L.comap s) (g ∘ s) i := by
    simpa only [forecast,he] using Plane.Transport.predict hs hL hMi
  let H (y : Y) := F i y * (mark g i y - forecast (m := m) ν L g i y)
  have hP : Measurable (forecast (m := m) ν L g i) :=
    stronglyMeasurable_condExp.measurable.mono hL le_rfl
  have hm : Measurable H := (hF i).mul (hM.sub hP)
  have hInt : (∫ ω, H (s ω) ∂μ) = ∫ y, H y ∂ν := by
    rw [← hs.map_eq,integral_map hs.measurable.aemeasurable hm.aestronglyMeasurable]
  refine (integral_congr_ae ?_).trans hInt
  filter_upwards [hp] with ω hω
  change F i (s ω) * (mark (g ∘ s) i ω - forecast (m := mΩ) μ (L.comap s) (g ∘ s) i ω) = H (s ω)
  simp only [H,he,Function.comp_apply]
  rw [← hω]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
