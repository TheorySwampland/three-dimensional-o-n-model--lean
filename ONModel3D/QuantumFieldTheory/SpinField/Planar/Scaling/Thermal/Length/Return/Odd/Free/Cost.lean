module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Free.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Signed.Restrict
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Frame.Restrict

/-! Subtract the horizontal edge on the current graph before
taking the thermal row limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

namespace Free
open Collision Collision.Replica Collision.Replica.Free

open NonGaussian

variable {ν : State} (hν : Active ν) {Λ : Finset Site} {w : Dose}

private theorem graph_response (i j : ↥Λ) :
    Bridge.response (graphOf hν Λ) 1 i j =
      Bridge.freeResponse (positive hν).le Λ i.val j.val := by
  rw [Bridge.freeResponse,dite_eq_left ⟨i.property,j.property⟩]
  rfl

theorem cost_restrict (hw : w.support ⊆ Λ) (A : Finset (Site × Site)) (K t : ℝ)
    (s : Sample Site) :
    Response.physicalCost (graphOf hν Λ) (field Λ w) (cut Λ A) K t (restrict Λ s) =
      cost (Bridge.freeResponse (positive hν).le Λ) w A K t s := by
  rw [Response.physicalCost,cost]
  refine congrArg (t * ·) (congrArg₂ (· + ·) (congrArg (3 * ·) ?_) (congrArg (K⁻¹ * ·) ?_))
  · simp only [physicalPair_restrict,graph_response]
    exact sum_near hw A (fun i j =>
      Response.physicalPair (Bridge.freeResponse (positive hν).le Λ i j) i j s)
  · exact sum_far hw A (fun i j k => triple i j k s)

end Free

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
