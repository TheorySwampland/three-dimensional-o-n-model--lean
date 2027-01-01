module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Diamond.Branch

/-! A disjoint additional diagram never blocks the local insertion. At every cut it remains intact on the outer side. -/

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
variable {T : Tuning κ} {K : ℝ}
open Transfer (Values openValue)
variable {W V : Values} {d : Transfer.Vector F} {D : Transfer.Dual F}
variable {U : Finset Site} {z : Flow.Family} {P : Values} {c : ℝ}

theorem never (hf : Fit F) (hv : Remote F u r X v)
    (hq : ∃ x ∈ X, Passage.Kept F u r x q) (g : Gate F q) : g.item ∉ nodes v := by
  obtain ⟨x,hx,hk⟩ := hq
  intro hg
  have ha := hv.center hx hk hg
  obtain ⟨he,_,hl,_⟩ := g.mark.bounds (of_fit hf)
  rw [he] at ha
  exact ha.not_ge (by
    linarith only [g.meets.2,mul_le_mul_of_nonneg_left hl (of_fit hf).pos.le,
      le_mul_of_one_le_left q.2.property.le hf.one])

theorem clear_added (hf : Fit F) (hv : Remote F u r X v)
    (hq : ∃ x ∈ X, Passage.Kept F u r x q) (he : nodes z = nodes w ∪ nodes v)
    (hw : tag (w,q) ∉ F.blocked) : tag (z,q) ∉ F.blocked := by
  intro hh
  obtain ⟨g,hg,_⟩ := selected hh
  rw [he] at hg
  exact hw (Gate.blocked (g := g) ((mem_union.mp hg).resolve_right (never hf hv hq g)))

variable (hf : Fit F) (hv : Remote F u r X v)
    (hw : Carrier F u r X w) (hz : Legal F.protect F.ratio.val z.2)
    (he : nodes z = nodes w ∪ nodes v) (hg : g.item ∈ nodes w)
include hf hv hw hz he hg

theorem inner_same :
    nodes (innerPart F.ratio.val g.ball z) = nodes (innerPart F.ratio.val g.ball w) := by
  have hg' : g.item ∈ nodes z := he.symm ▸ mem_union_left _ hg
  ext x
  rw [Gate.inner_mem hf hz hg',Gate.inner_mem hf hw.1 hg,he,mem_union]
  refine or_congr ⟨?_,fun hu => ⟨Or.inl hu.1,hu.2⟩⟩ Iff.rfl
  rintro ⟨(hx|hx),hn,hi⟩
  · exact ⟨hx,hn,hi⟩
  have ha := hv.apart hw hg hx
  rw [Apart,add_comm,radius_flip] at ha
  exact False.elim (apart_excludes (of_fit hf) ha hi)

theorem outer_added :
    nodes (outerPart F.ratio.val F.ratio.property g.ball z) =
      nodes (outerPart F.ratio.val F.ratio.property g.ball w) ∪ nodes v := by
  have hg' : g.item ∈ nodes z := he.symm ▸ mem_union_left _ hg
  ext x
  rw [Gate.outer_mem hf hz hg',mem_union,Gate.outer_mem hf hw.1 hg,he,mem_union]
  constructor
  · rintro (⟨(hx|hx),hn,hi⟩|hx)
    · exact Or.inl (Or.inl ⟨hx,hn,hi⟩)
    · exact Or.inr hx
    exact Or.inl (Or.inr hx)
  rintro ((⟨hx,hn,hi⟩|hx)|hx)
  · exact Or.inl ⟨Or.inl hx,hn,hi⟩
  · exact Or.inr hx
  have ha := hv.apart hw hg hx
  rw [Apart,add_comm,radius_flip] at ha
  exact Or.inl ⟨Or.inr hx,free_ne hf (Or.inl ha),apart_excludes (of_fit hf) ha⟩

theorem inside_same (a : Transfer.Pair F) : nodes (g.inside a z) = nodes (g.inside a w) := by
  rw [Gate.inside,Gate.inside,nodes_join,nodes_join,inner_same hf hv hw hz he hg]

theorem outside_added (a : Transfer.Pair F) :
    nodes (g.outside a z) = nodes (g.outside a w) ∪ nodes v := by
  rw [Gate.outside,Gate.outside,nodes_join,nodes_join,outer_added hf hv hw hz he hg,
    union_right_comm]

theorem drop_added :
    nodes (g.follow none z) = nodes (g.follow none w) ∪ nodes v := by
  simp only [Gate.follow,unmark,nodes_join,inner_same hf hv hw hz he hg,
    outer_added hf hv hw hz he hg,union_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Diamond
end
