module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Dispatch

/-! Combine the isolated and multi-input fees into one simultaneous complex extension on every supported label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Reference Atlas Pressure.Geometry Finset Translation.Vacuum
open Spherical.Projection.Registration
open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {n b : ℕ}
    {A : ℝ} {ha : 0 ≤ A} {u : Finset (Object (Cell (n*b)))}

open Spherical.Projection.Carrier
open Real (exp)
open Acceleration.Scalar

variable {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {c D B : ℝ} {i : Finset (Cell (n*b))}

namespace Stage
set_option maxHeartbeats 800000
variable (w : Stage M E U n b ha c D B)

variable {e : ℝ} (he : 1 ≤ e) (L : ℝ)

include he in
theorem output (hu : u ∈ source n b A ha) :
    ∃ f : ContinuousMultilinearMap ℂ (fun _ : u => Hull (Common E)) (Hull (Common E)),
      ‖f‖ ≤ share (M.toll A) L u * multiplier L (c*(e*D)*B*2) ^ u.card ∧
      ∀ x : ↥u → Common E, f (fun i => embed _ (c⁻¹ • x i)) =
        embed _ (e • w.dispatch hu x) := by
  by_cases h : ∃ i : Finset (Cell (n*b)), u = {.inl i}
  · obtain ⟨i,rfl⟩ := h
    have ht : (contact (n*b) A ha).Connected i :=
      pieces_connected hu ⟨.inl i,mem_singleton_self _⟩
    obtain ⟨f,hf,hr⟩ := alone w.factor he w.minimum (toll ha) w.finite L hu
      (w.aloneOp i) (w.alone_bound ht)
    refine ⟨f,hf,fun x => ?_⟩
    rw [w.dispatch_single]
    exact hr x
  obtain ⟨f,hf,hr⟩ := paid w.width w.scale w.positive w.threshold w.room w.S
    (w.P (w.target u)) hu (w.target u) (w.cost _) w.factor he (toll ha) w.slope L
  refine ⟨f,hf,fun x => ?_⟩
  rw [dispatch,dite_eq_right h]
  exact hr x

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
