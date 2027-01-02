module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Priced

/-! Place each actual local input on the north chart and reprice it at the common physical scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mixed (Graph)
open Mixed.Magnetic (mark)
open Projection.Registration (Model)
open Slot (Mass Local point)
open Pressure.Convolution (reprice reprice_raw reprice_pull)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {o : F.Tables} {l : Grade.Gain F o}
    {b s : ℝ} {M : Projection.Registration.Model F} {θ η : Wide}

namespace Priced

variable (h : Priced l θ G b M)

def transport : Mass G b →L[ℝ] N Graph :=
  N.push (fun x => chart x.val) (multiplier l θ M)
    ((Graph.measurable_single Atlas.north Atlas.north_norm).comp measurable_subtypeVal)
    measurable_multiplier (show 0 ≤ premium F M.loss from (Real.exp_pos _).le) h.bounded

def send (s : ℝ) : Mass G b →L[ℝ] N Graph :=
  (reprice M zero_lt_two s).comp h.transport

theorem send_point (s : ℝ) (x : Local G b) :
    h.send s (point θ x) = amplify l x.val • M.raw s (chart x.val) := by
  have he : h.transport (point θ x) = amplify l x.val • M.raw 2 (chart x.val) := by
    rw [transport,Slot.point,map_smul]
    erw [N.push_dirac,smul_smul,multiplier,
      mul_div_cancel₀ _ (Slot.price_pos _ _ _).ne',Model.raw,smul_smul]
  rw [send,ContinuousLinearMap.comp_apply,he,map_smul,reprice_raw]

theorem send_bound (s : ℝ) :
    ‖h.send s‖ ≤ ‖reprice M zero_lt_two s‖ * premium F M.loss :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (N.norm_push_le _ _ _ _ _ _) (norm_nonneg _))

theorem send_test {T : N Graph → ℝ} (hT : Tested T) (s : ℝ) :
    Tested (T ∘ h.send s) := by
  obtain ⟨t,ht⟩ := hT
  obtain ⟨u,hu⟩ := reprice_pull M zero_lt_two s t
  simp only [Function.comp_def,ht,send,ContinuousLinearMap.comp_apply,hu,transport]
  exact ⟨_,fun _ => N.eval_push ..⟩

end Priced

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
