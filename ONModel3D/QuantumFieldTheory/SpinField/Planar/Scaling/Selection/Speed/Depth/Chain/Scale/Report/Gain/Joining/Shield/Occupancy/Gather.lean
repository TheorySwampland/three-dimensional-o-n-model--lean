module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Slice

/-! Absolute convergence on each exact support gives absolute convergence of the full inverse history on the same finite region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ} {η θ : Wide}
    {U : Finset Site} {B : ℝ}
    (D : Record F W η θ B U) (x : ℕ → N W) (t : ℝ)
    {sites : W → Finset Site} (hs : Measurable sites)
    (hv : ∀ w, sites w ⊆ U)

include hv in
theorem regional_sum
    (hr : ∀ X ⊆ U, Summable fun j => ‖t^j • D.activation x sites hs X j‖) :
    (Summable fun j => ‖t^j • D.reverse x j‖) ∧
      D.gathered x t = ∑ X ∈ U.powerset, ∑' j, t^j • D.activation x sites hs X j := by
  have he (j : ℕ) :
      t^j • D.reverse x j = ∑ X ∈ U.powerset, t^j • D.activation x sites hs X j := by
    rw [← smul_sum]
    exact congrArg (t^j • ·) (parts sites hs hv _).symm
  have h := hasSum_sum (s := U.powerset) fun X hX => (hr X (mem_powerset.mp hX)).hasSum
  have h' := hasSum_sum (s := U.powerset) fun X hX => (hr X (mem_powerset.mp hX)).of_norm.hasSum
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ h.summable,?_⟩
  · intro j
    rw [he]
    exact norm_sum_le _ _
  unfold gathered
  exact (h'.congr_fun (fun j => by rw [he])).tsum_eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
