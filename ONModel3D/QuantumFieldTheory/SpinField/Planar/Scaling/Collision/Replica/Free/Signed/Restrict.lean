module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Signed.Restrict.Sum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Frame.Restrict

/-! The finite-volume probe and payment are the restrictions of the
site formulas. The coefficient of each pair remains the response of
the finite free graph until passage to the limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

open NonGaussian

variable {Λ : Finset Site} {w : Dose}

theorem probe_restrict (hw : w.support ⊆ Λ) (s : Sample Site) :
    Response.field (field Λ w) (restrict Λ s) = probe w s :=
  sum_field hw (fun i => Probe.single i s)

private theorem graph_response (i j : ↥Λ) :
    Bridge.response (graph Λ) 1 i j =
      Bridge.freeResponse Threshold.betaChi_pos.le Λ i.val j.val := by
  rw [Bridge.freeResponse,dite_eq_left ⟨i.property,j.property⟩]

theorem cost_restrict (hw : w.support ⊆ Λ) (A : Finset (Site × Site)) (K t : ℝ)
    (s : Sample Site) :
    Response.physicalCost (graph Λ) (field Λ w) (cut Λ A) K t (restrict Λ s) =
      cost (Bridge.freeResponse Threshold.betaChi_pos.le Λ) w A K t s := by
  rw [Response.physicalCost,cost]
  refine congrArg (t * ·) (congrArg₂ (· + ·) (congrArg (3 * ·) ?_) (congrArg (K⁻¹ * ·) ?_))
  · simp only [physicalPair_restrict,graph_response]
    exact sum_near hw A (fun i j =>
      Response.physicalPair (Bridge.freeResponse Threshold.betaChi_pos.le Λ i j) i j s)
  · exact sum_far hw A (fun i j k => triple i j k s)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
