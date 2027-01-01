module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Collect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Multilinear
import Mathlib.Tactic.Positivity

/-! Extend real product maps to the common complex graph space.
The bound costs two per input and works for separate real inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {L D A p B s H r σ : ℝ}


open Acceleration.Scalar

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [Fintype J]

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 800000 in
theorem complexify (f : ContinuousMultilinearMap ℝ (fun _ : J => E) W) :
    ∃ g : ContinuousMultilinearMap ℂ (fun _ : J => Hull E) (Hull W),
      ‖g‖ ≤ 2^(Fintype.card J)*‖f‖ ∧
      ∀ x : J → E, g (fun i => embed E (x i)) = embed W (f x) := by
  let e := Fintype.equivFin J
  let a := ContinuousMultilinearMap.domDomCongr e f
  obtain ⟨h,hh,he⟩ := multilinear (Fintype.card J) ((embed W).compContinuousMultilinearMap a)
  refine ⟨ContinuousMultilinearMap.domDomCongr e.symm h,?_,?_⟩
  · have hu : ‖embed W‖ ≤ 1 := (embed W).opNorm_le_bound zero_le_one fun x =>
      by rw [embed_norm,one_mul]
    rw [ContinuousMultilinearMap.norm_domDomCongr]
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hu).trans ?_)
    rw [show a = ContinuousMultilinearMap.domDomCongr e f from rfl,
      ContinuousMultilinearMap.norm_domDomCongr]
  intro x
  change h (fun i => embed E ((x ∘ e.symm) i)) = _
  rw [he]
  change embed W (f ((x ∘ e.symm) ∘ e)) = _
  rw [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
