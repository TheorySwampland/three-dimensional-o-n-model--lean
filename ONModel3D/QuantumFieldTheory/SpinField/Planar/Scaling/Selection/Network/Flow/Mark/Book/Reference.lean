module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Forest

/-! The actual reference table is printed by the fixed program on every legal family. No extra agreement is needed on diagonal products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Critical.Interaction (Kernel)
open Mobius.Table (Kit diagram kids_eq)
open Speed.Depth.Radial.Magnetic.Word
open Finset
open scoped Classical

variable {κ : Type} [Fintype κ] {b : Book κ} {F : Frame κ} {Δ : ℝ} {k : Kit κ}
    {L : Space ℝ →ₗ[ℝ] ℝ} {D : Module.End ℝ (κ → ℝ)} {K : Kernel 2}

set_option maxHeartbeats 600000 in
theorem printed_reference (ha : Fit F) (he : F.ends = b.ends) (hf : F.Prints Δ k)
    (hd : ∀ i j, k.entry i j = entry D i j) (h : Agrees L K Δ) (hs : Similar L) :
    b.Printed L D F (reference K Δ k F.protect F.ratio.val) := by
  intro w hw _
  have hx : Diagram.Valid F.protect F.ratio.val (Tree.data w) :=
    valid_draw ha.one F.ratio_ge ha.ratio (P := kinds w) (fun _ => rfl) hw
  have hl := h _ (b.interior L D ha hw)
  rw [state,Source.finish,Source.slot_token] at hl
  rw [hl,reference_eq hw]
  change diagram K Δ k F.ratio.val (Tree.data w) = _
  rw [diagram,kids_eq (one_lt_two.trans_le (bound ha)) ha.ratio hx,
    code,Cut.Scheme.program,Diagram.Forest.roots,Source.merge,map_prod (encode Δ)]
  obtain ⟨ε,m⟩ := Geometry.margin b.inner b.outer
  exact congrArg (Mobius.Table.value K) (prod_congr rfl fun j _ =>
    (encode_branch m ha hx he hf hd h hs _ j (card_le_univ _)).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
