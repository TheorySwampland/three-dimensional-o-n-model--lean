module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Endpoint

/-! Apply the same endpoint contraction to the active tone and to the full sheet. It commutes with the slice replacement at every width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice

open Critical Network Network.Flow Filter
open Critical.Interaction (Kernel)
open Mobius.Table (Kit Sound)
open scoped Classical
variable {κ : Type} {A B b C D Δ a : ℝ} {F : Frame κ}

def increaseTone (F : Frame κ) (hC : 0 < C) (h : C ≤ D) :
    Table.Map F.Tone →L[ℝ] Table.Map F.Tone :=
  pullback id measurable_id (fun q => endpoint C D q.val.val)
    ((measurable_endpoint C D).comp (measurable_subtypeVal.comp measurable_subtypeVal))
    zero_le_one (fun _ => endpoint_bound hC h _)

theorem increase_slice (hC : 0 < C) (h : C ≤ D) (o : F.Tables) (v : Width) :
    increaseTone F hC h (F.slice o v) = F.slice (increase hC h o) v := by
  ext w
  rfl

theorem increase_inject (hC : 0 < C) (h : C ≤ D) (v : Width) (x : Table.Map F.Tone) :
    F.inject v (increaseTone F hC h x) = increase hC h (F.inject v x) := by
  ext q
  change _ = endpoint C D q.2.val * F.inject v x q
  by_cases hw : ∃ w, F.lay v w = q
  · obtain ⟨w,rfl⟩ := hw
    unfold Frame.lay
    rw [F.inject_apply,F.inject_apply]
    rfl
  rw [F.inject_other _ _ hw,F.inject_other _ _ hw,mul_zero]

theorem increase_put (hC : 0 < C) (h : C ≤ D) (o : F.Tables) (v : Width)
    (x : Table.Map F.Tone) :
    F.put (increase hC h o) v (increaseTone F hC h x) = increase hC h (F.put o v x) := by
  rw [Frame.put,Frame.put,← increase_slice,← map_sub,increase_inject,map_add]

theorem increase_read (hC : 0 < C) (h : C ≤ D) (o : F.Tables) (v : Width)
    (x : Table.Map F.Tone) :
    Flow.value D F.period_pos (F.put (increase hC h o) v (increaseTone F hC h x)) v =
      Flow.value C F.period_pos (F.put o v x) v := by
  rw [increase_put,value_increase]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice
end
