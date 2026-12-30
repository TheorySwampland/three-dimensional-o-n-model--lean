module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Column

/-! Three decaying marked readings at a dense set give all mixed endpoint estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open scoped InnerProductSpace

namespace Mark

variable {E K U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {r : ℝ}

/-- The constants in these bounds may depend on the chosen word. -/
def Observed (a : Mark E K) (b : U →L[ℝ] E) (c : E →L[ℝ] U) (r : ℝ) : Prop :=
  ∃ s : Set E, Dense s ∧ ∀ x ∈ s, (Decay r fun n => (a.g.prod c) (a.chain n x)) ∧
    (Decay r fun n => ⟪x,a.chain n x⟫_ℝ) ∧ Decay r (a.entries b (innerSL ℝ x))

variable {a : Mark E K} {b : U →L[ℝ] E} {c : E →L[ℝ] U}

theorem Observed.endpoints (ho : a.Observed b c r) (hr : 0 < r)
    (ht : Decay r (a.entries b (a.g.prod c))) : (a.feedback b c).Endpoints r := by
  obtain ⟨s,hd,h⟩ := ho
  refine ⟨s,hd,fun x hx => ?_⟩
  obtain ⟨hi,hh,he⟩ := h x hx
  refine ⟨a.decay_column b hr _ x ht hi,a.decay_column b hr (innerSL ℝ x) x he hh,?_⟩
  have h' : (a.feedback b c).edge (innerSL ℝ x) =
      block (a.entries b (innerSL ℝ x)) ((innerSL ℝ x).comp b) (a.g.comp b) :=
    funext (a.columns b _)
  rw [h']
  exact he.block hr _ _

end Mark

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
