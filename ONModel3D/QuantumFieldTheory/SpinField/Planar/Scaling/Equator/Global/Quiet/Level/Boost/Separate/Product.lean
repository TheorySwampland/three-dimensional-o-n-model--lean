module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Separate.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Separate.Change

/-! Products of trace representatives are determined on the vacuum by separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Separate

open Critical Filter MeasureTheory Real
open Recovery.Plane (space project vacuum)
open UniqueCFT.Modular
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {M : VonNeumannAlgebra H}
    {c a : ℝ} {X : Field 2 → ℝ}

variable {Ω : H} {Y Z : Field 2 → ℝ} {b d : ℝ}

private theorem vacuum_project (Q : FieldLaw 2) :
    project Q (vacuum Q).val = vacuum Q :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _

theorem compose (hc : Cyclic M.commutant Ω) (hj : j (vacuum Q) = Ω)
    (h : TraceAction M j a X) (k : TraceAction M j b Y) (l : TraceAction M j d Z)
    (he : ∀ w, X w * Y w = Z w) (ξ : H) : h.op (k.op ξ) = l.op ξ := by
  suffices hop : h.op * k.op = l.op from congrArg (fun B : H →L[ℂ] H => B ξ) hop
  refine TraceAction.determined hc (mul_mem h.op_mem k.op_mem) l.op_mem ?_
  obtain ⟨F,hF,hf⟩ := k.op_step (vacuum Q).val
  obtain ⟨G,hG,hg⟩ := h.op_step F
  have h1 := l.op_apply (vacuum Q).val G (by
    filter_upwards [hF,hG] with w h₁ h₂
    rw [h₂,h₁,← mul_assoc,← Complex.ofReal_mul,he])
  rw [vacuum_project,hj] at hf h1
  rw [mul_apply_eq_comp,hf,hg,h1]

theorem invert (hc : Cyclic M.commutant Ω) (hj : j (vacuum Q) = Ω)
    (h : TraceAction M j a X) (k : TraceAction M j b Y)
    (he : ∀ w, X w * Y w = 1) (ξ : H) : h.op (k.op ξ) = ξ := by
  suffices hop : h.op * k.op = 1 from congrArg (fun B : H →L[ℂ] H => B ξ) hop
  refine TraceAction.determined hc (mul_mem h.op_mem k.op_mem) (one_mem M) ?_
  obtain ⟨F,hF,hf⟩ := k.op_step (vacuum Q).val
  have hg := h.op_apply F (vacuum Q).val (by
    filter_upwards [hF] with w h₁
    rw [h₁,← mul_assoc,← Complex.ofReal_mul,he,Complex.ofReal_one,one_mul])
  rw [vacuum_project,hj] at hf hg
  rw [mul_apply_eq_comp,hf,hg,one_apply_eq_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Separate
end
