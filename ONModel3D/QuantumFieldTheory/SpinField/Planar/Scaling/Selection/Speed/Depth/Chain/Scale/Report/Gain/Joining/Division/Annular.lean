module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Move

/-! Translate the conditional projection through the observation of the entire open band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division

open MeasureTheory QFTInfra.Foundation Stress
open Recovery.Strong.Magnetic (info info_le)
open Letter.Packet.Field.Annulus

variable {μ : FieldLaw 2} {Δ r : ℝ} {X : Field 2 → ℝ}

theorem band_projection (hμ : ConformalLaw μ Δ) (x : Point 2)
    (hX : Integrable X μ.toMeasure) :
    μ.toMeasure[X | info (band x r)] ∘ move (-x) =ᵐ[μ.toMeasure]
      μ.toMeasure[X ∘ move (-x) | info (band 0 r)] := by
  have h := move_preserving hμ (-x)
  have hm := move_info (U := band x r) (V := band 0 r) (-x) fun _ hy => by
    simpa only [band,Set.mem_ofPred_eq,sub_neg_eq_add,add_sub_cancel_right,sub_zero] using hy
  refine ae_eq_condExp_of_forall_setIntegral_eq (info_le _) (h.integrable_comp_of_integrable hX)
    (fun _ _ _ => (h.integrable_comp_of_integrable integrable_condExp).integrableOn) ?_
    (stronglyMeasurable_condExp.measurable.comp hm).aestronglyMeasurable
  intro s hs _
  have hs' : MeasurableSet[info (band x r)] (move x ⁻¹' s) :=
    move_info (U := band 0 r) x (fun _ hy => by
      simpa only [band,Set.mem_ofPred_eq,sub_zero] using hy) hs
  have integral (F : Field 2 → ℝ) :
      (∫ ω in s, (F ∘ move (-x)) ω ∂μ.toMeasure) =
        ∫ ω in move x ⁻¹' s, F ω ∂μ.toMeasure := by
    rw [← (move_preserving hμ x).setIntegral_preimage_emb
      (moveEquiv x).measurableEmbedding (F ∘ move (-x)) s]
    simp only [Function.comp_apply,move_add,neg_add_cancel,move_zero]
  rw [integral,integral]
  exact setIntegral_condExp (info_le _) hX hs'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division
end
