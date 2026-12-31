module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Substitution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Scalar

/-! Every original leg contributes its sign once. Old marked packets produce no additional factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Speed.Depth.Radial.Magnetic.Word
open Recovery.Letter.Restart.Symmetry (Signed)
open Slot (ValidLocal)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J] (b : Book κ)
    (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    [Fintype κ] {F : Frame κ} {w : Family} {u : ℝ}

theorem edited_polarity (ha : Fit F) (hw : Legal F.protect F.ratio.val w.2)
    (g : Signed (Fin 2)) :
    b.edited L D F w (sign J g ∘ token J) =
      algebraMap ℝ J (Orbit.polarity g w) • b.edited L D F w (token J ∘ Orbit.recolor g) := by
  let s := form (kinds w)
  let a := b.inputs F w (token J ∘ Orbit.recolor g)
  let c (i : Diagram.Leg s) := algebraMap ℝ J (g.sign ((Tree.data w).1 i).2.2)
  have hm (i : Diagram.Leg s) : Source.Degree (.inl i) (b.code F w) 1 :=
    Source.once b.base b.inner b.outer
      (valid_draw ha.one F.ratio_ge ha.ratio (P := kinds w) (fun _ => rfl) hw)
      (one_lt_two.trans_le (bound ha)) ha.ratio i
  have hp := Source.scale_inputs L a (key D) Finset.univ Sum.inl c hm
  have hx (z : Cut.Atom s) :
      (∏ i : Diagram.Leg s, @ite J (Sum.inl i = z) (Classical.propDecidable _) (c i) 1) • a z =
        b.inputs F w (sign J g ∘ token J) z := by
    cases z with
    | inl i =>
      simp only [Sum.inl.injEq,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
      exact (sign_token J g ((Tree.data w).1 i)).symm
    | inr v =>
      simp only [reduceCtorEq,ite_false,Finset.prod_const_one,one_smul]
      rfl
  have hc : ∏ i, c i = algebraMap ℝ J (Orbit.polarity g w) := by
    rw [← Orbit.polarity_draw,map_prod]
  rw [hc] at hp
  refine Eq.trans (congrArg (fun l => Source.value L l (key D) (b.code F w)) ?_) hp
  funext z
  exact (hx z).symm

variable {b L D}

theorem sign_state (ha : Fit F) (hw : ValidLocal F u w) {g : Signed (Fin 2)}
    (he : F.ends = b.ends) (hd : ∀ y, gram F L (D y) = y) (hs : Similar L)
    (hi : Orbit.Invariant b J) (hg : Keeps L g) :
    sign J g (b.state L D F w) =
      algebraMap ℝ J (Orbit.polarity g w) • b.state L D F (Orbit.permute g w) := by
  rw [edited_sign ha hw.1 he hd hs hi hg,b.edited_polarity L D ha hw.1,
    b.edited_permute L D ha hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
