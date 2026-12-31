module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Word.Action

/-! Choose the self-adjoint representative of a plane reading and record its action before projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory Real
open Recovery.Plane (space project vacuum)
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {M : VonNeumannAlgebra H}
    {c a : ℝ} {X : Field 2 → ℝ}

namespace TraceAction

def op (h : TraceAction M j c X) : H →L[ℂ] H := h.lower.operator.choose

theorem op_mem (h : TraceAction M j c X) : h.op ∈ M := h.lower.operator.choose_spec.1

theorem op_self (h : TraceAction M j c X) : IsSelfAdjoint h.op :=
  h.lower.operator.choose_spec.2.1

theorem op_norm (h : TraceAction M j c X) : ‖h.op‖ ≤ c :=
  h.lower.operator.choose_spec.2.2.1

theorem op_apply (h : TraceAction M j c X) (Y Z : Lp ℂ 2 Q.toMeasure)
    (hz : ⇑Z =ᵐ[Q.toMeasure] (fun w => (X w : ℂ) * Y w)) :
    h.op (j (project Q Y)) = j (project Q Z) :=
  h.lower.operator.choose_spec.2.2.2 Y Z hz

theorem op_step (h : TraceAction M j c X) (Y : Lp ℂ 2 Q.toMeasure) :
    ∃ Z : Lp ℂ 2 Q.toMeasure, ⇑Z =ᵐ[Q.toMeasure] (fun w => (X w : ℂ) * Y w) ∧
      h.op (j (project Q Y)) = j (project Q Z) := by
  obtain ⟨_,_,_,_,ha⟩ := h.lower
  obtain ⟨Z,hz,_⟩ := ha Y
  exact ⟨Z,hz,h.op_apply Y Z hz⟩

end TraceAction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
end
