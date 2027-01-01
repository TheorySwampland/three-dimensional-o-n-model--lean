module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Edit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.State
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each original leg occurs exactly once, even when a projector closes it before the final mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity

open Network Network.Flow Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open Mixed (labels lift)
open Critical (Spacing)
open scoped Classical

variable {κ : Type} [Fintype κ] (b : Book κ) (L : Space ℝ →ₗ[ℝ] ℝ)
    (D : Module.End ℝ (κ → ℝ)) (B : Spacing) {σ : Diagram.Shape}
    (x p : Diagram.Data σ) (z : Diagram.Chain σ → Atlas.Space) (w : Atlas.Space)

open Recovery.Letter.Restart.Symmetry (Signed)
open Mixed (Graph)
open Mark.Orbit (polarity)

theorem polarity_place (g : Graph) :
    polarity negative (g.place w) = polarity negative g.word := by
  unfold polarity
  refine Finset.prod_congr (show _ = (Finset.univ : Finset (Fin g.word.1)) from rfl) ?_
  intro i _
  change (if (Mixed.item (g.pole i) w (g.word.2 i)).marks = 0 then
      negative.sign (Mixed.item (g.pole i) w (g.word.2 i)).pin.2.2 else 1) = _
  rw [Mixed.marks]
  simp only [negative,Signed.sign,ite_true]

theorem scalar {F : Frame κ} (g : Graph) (hf : Fit F)
    (hw : Legal F.protect F.ratio.val (g.place w).2) :
    Source.value L (edit b F.ratio (g.initial w) (Tree.data (g.place w)) (g.patch w) w)
      (Book.key D) (b.code F (g.place w)) =
      polarity negative g.word • g.state w b L D F := by
  let v := g.place w
  let r := form (kinds v)
  let y := token ℝ ∘ g.tag w b F.ratio
  let c (i : Diagram.Leg r) := negative.sign ((Tree.data v).1 i).2.2
  have hm (i : Diagram.Leg r) : Source.Degree (.inl i) (b.code F v) 1 :=
    Source.once b.base b.inner b.outer
      (valid_draw hf.one F.ratio_ge hf.ratio (P := kinds v) (fun _ => rfl) hw)
      (one_lt_two.trans_le (Book.bound hf)) hf.ratio i
  have ht := Source.scale_inputs L y (Book.key D) Finset.univ Sum.inl c hm
  have hc : ∏ i, c i = polarity negative g.word :=
    (Mark.Orbit.polarity_draw negative v).trans (polarity_place w g)
  rw [hc] at ht
  refine Eq.trans (congrArg (fun a => Source.value L a (Book.key D) (b.code F v)) ?_) ht
  funext j
  cases j with
  | inl i =>
    simp only [Sum.inl.injEq,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
    change sign ℝ negative (token ℝ ((Tree.data v).1 i)) =
      c i • token ℝ ((Tree.data v).1 i)
    rw [sign_token]
    rfl
  | inr i =>
    simp only [reduceCtorEq,ite_false,Finset.prod_const_one,one_smul]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end
