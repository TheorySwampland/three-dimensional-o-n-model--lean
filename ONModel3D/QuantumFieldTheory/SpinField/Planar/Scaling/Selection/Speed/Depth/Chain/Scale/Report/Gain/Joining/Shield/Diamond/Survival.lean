module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Diamond.Orientation

/-! A second obstruction keeps every fragment of the first, its active closing template, and the entire side put aside by the first opening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Diamond

open Network Network.Flow Network.Flow.Room Finset
open QFTInfra.Foundation (radius)
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open scoped Classical

variable {κ : Type} {F : Frame κ} {X : Finset Site} {u r A B : ℝ}
    {q s t : Flow.Sphere} {i j x : Item} {k l m n : ℕ}
    {w v : Flow.Family}
variable {g h : Gate F q}

theorem free_ne (hf : Fit F) (hx : Free F.protect F.ratio.val x i) : x ≠ i := by
  rintro rfl
  exact Network.Flow.Mark.Tree.free_irrefl hf.one F.ratio_ge _ hx

theorem legal_free (hw : Legal A B w.2) (hi : i ∈ nodes w) (hj : j ∈ nodes w)
    (he : i ≠ j) : Free A B i j := by
  obtain ⟨a,rfl⟩ := mem_nodes.mp hi
  obtain ⟨b,rfl⟩ := mem_nodes.mp hj
  exact hw (fun h => he (congrArg w.2 h))

namespace Adjacent

variable (p : Adjacent g h)
include p

theorem fragment (hx : Fragment F.protect F.ratio.val x g.item) : h.keeps x := by
  have hF := of_fit p.fit
  have hr := Fragment.refl F.protect F.ratio.val h.item
  have hl := hx.free hr hF.pos.le p.free
  refine ⟨free_ne p.fit hl,?_⟩
  rw [← p.orientation]
  refine ⟨fun he => ?_,hx.within hr hF.pos.le⟩
  rcases p.free with ha|ha|ha
  · have hu : Apart F.protect F.ratio.val x h.item := by
      rw [Apart,hx.same]
      exact (add_le_add (mul_le_mul_of_nonneg_left hx.last hF.pos.le) le_rfl).trans_lt ha
    exact False.elim (apart_excludes hF hu he)
  · exact ha
  exact False.elim (within_excludes hF he (hr.within hx hF.pos.le ha))

theorem small (he : ¬g.enters) (hx : Small F.protect F.ratio.val g.ball x) : h.keeps x := by
  have hF := of_fit p.fit
  have ho := (g.mark.outside_iff hF p.free.symm).mp (mt p.swap.orientation.mp he)
  refine ⟨free_ne p.fit (hx.free ho),?_⟩
  rw [hx.within_iff ho hF,← g.mark.encloses_iff hF p.free.symm,p.orientation]

theorem lower (he : ¬g.enters) (b : Fin F.ends.count)
    (hx : x ∈ nodes ((F.ends.inner b).at F.ends.unit g.ball)) : h.keeps x := by
  obtain ⟨i,rfl⟩ := mem_nodes.mp hx
  exact p.small he (inner_small p.fit _ _ i)

theorem upper (he : g.enters) (b : Fin F.ends.count)
    (hx : x ∈ nodes ((F.ends.outer b).at F.ends.unit g.ball)) : h.keeps x := by
  obtain ⟨i,rfl⟩ := mem_nodes.mp hx
  have hF := of_fit p.fit
  have hi := (g.mark.within_iff hF p.free.symm).mp (p.swap.orientation.mpr he)
  have ha := hi.apart_template p.fit b i
  rw [Apart,add_comm,radius_flip] at ha
  exact ⟨free_ne p.fit (Or.inl ha),iff_of_false (apart_excludes hF ha) (p.outer he)⟩

theorem aside (hf : Free F.protect F.ratio.val x g.item) (hx : g.setsAside x) :
    h.keeps x := by
  have hF := of_fit p.fit
  by_cases he : g.enters
  · have hn : ¬Within F.protect F.ratio.val x g.item :=
      fun hu => hx.2 (iff_of_true hu he)
    have hi := p.swap.orientation.mpr he
    refine ⟨fun e => hn (e.symm ▸ hi),iff_of_false ?_ (p.outer he)⟩
    exact fun hu => hn (Network.Flow.Mark.Tree.nested p.fit.one F.ratio_ge hu hi)
  have hn : Within F.protect F.ratio.val x g.item := by
    by_contra hu
    exact hx.2 (iff_of_false hu he)
  exact p.small he (((g.mark.within_iff hF hf).mp hn).smallAt hF)

end Adjacent

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Diamond
end
