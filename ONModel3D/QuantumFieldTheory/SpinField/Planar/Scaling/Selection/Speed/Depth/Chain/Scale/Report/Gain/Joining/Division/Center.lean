module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Annular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Pairing

/-! Transport the annular Markov property to an arbitrary center on the same field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division

open MeasureTheory QFTInfra.Foundation Stress
open Recovery.Strong.Magnetic (info info_le)
open Letter.Packet.Field.Annulus

variable {μ : FieldLaw 2} {Δ r : ℝ} {X : Field 2 → ℝ}

theorem recenter (hμ : ConformalLaw μ Δ)
    (h : Recovery.Separation.Conditional μ (within 0 r) (beyond 0 r) (band 0 r))
    (x : Point 2) :
    Recovery.Separation.Conditional μ (within x r) (beyond x r) (band x r) := by
  intro X Y hX hY hx hy
  have hm := move_info (U := within x r) (V := within 0 r) (-x) fun _ ht => by
    simpa only [within,Set.mem_ofPred_eq,sub_neg_eq_add,add_sub_cancel_right,sub_zero] using ht
  have ht := move_preserving hμ (-x)
  have hz := h _ _ (hX.comp hm) (move_back hY)
    (hx.comp_measurePreserving ht) (hy.comp_measurePreserving ht)
  have hi := band_projection (r := r) hμ x (hx.integrable one_le_two)
  have ho := band_projection (r := r) hμ x (hy.integrable one_le_two)
  have he := (band_projection (r := r) hμ x (hx.integrable_mul hy)).trans
    (hz.trans (hi.mul ho).symm)
  have ha := (move_preserving hμ x).quasiMeasurePreserving.ae_eq_comp he
  filter_upwards [ha] with ω hω
  simpa only [Function.comp_apply,Pi.mul_apply,move_add,neg_add_cancel,move_zero] using hω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division
end
