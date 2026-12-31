module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Probe

/-! Insert a tagged center leg of the prescribed short unit. Replacing that leg by an arbitrary open state gives the same functional as grafting the entire interior forest. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (b : Book κ) (L : Space J →ₗ[J] J)

variable [Fintype κ] (D : Module.End J (κ → J)) (F : Frame κ)

open Slot (ValidLocal Local)
open QFTInfra.Foundation (radius)

variable {F} {u : ℝ} {v w O : Family}

open Slot (Room Placement)

variable {η : Wide} {γ : ℝ}

private theorem leave {i : Item} {t : Leg} (hn : i ≠ .inl t) (z y : Space J) :
    b.rule L D F.ratio (Source.replace id t z) i y =
      b.rule L D F.ratio (token J) i y := by
  rcases i with i|⟨c,r,n⟩
  · have hi : t ≠ i := fun he => hn (congrArg Sum.inl he.symm)
    rw [rule,rule,Source.replace,ite_eq_right hi]
    rfl
  rfl

theorem socket (h : Room F u η γ) (p : Placement F u) (hO : Remote F O) :
    ∃ V ∈ outside L, b.Socket L D (F := F) O V := by
  let t : Leg := (0,F.ends.unit,0)
  let w := (h.centerLeg p 0).val
  have hw := (h.centerLeg p 0).property
  have ht : Tree.nodes w = {Sum.inl t} := Tree.nodes_leaf t
  have hi := hO.insert h.fit h.upper hw
  have hm : Sum.inl t ∈ Tree.nodes w := by rw [ht]; exact Finset.mem_singleton_self _
  obtain ⟨V,hV,hv⟩ := b.tagged L D h.fit (hO.join h.fit h.upper hw) (u := t) rfl
    (by rw [Tree.nodes_join]; exact Finset.mem_union_right _ hm)
  refine ⟨V,hV,fun y z hz => ?_⟩
  obtain ⟨r,hr,he⟩ := hv y
  rw [Tree.nodes_join] at hr
  let R := b.rule L D F.ratio (Source.replace id t y)
  have hy : Tree.Evaluates F.protect F.ratio.val R (Tree.nodes w) y := by
    have ht' : R (.inl t) 1 = y := by
      dsimp only [R,rule,Source.replace]
      rw [ite_eq_left rfl,mul_one]
    rw [ht]
    exact ht' ▸ Tree.single R h.fit.one F.ratio_ge (.inl t)
  have hg := hi.graft h.fit.one F.ratio_ge hr hy
  have hn (i : Item) (hi' : i ∈ Tree.nodes O) : i ≠ .inl t :=
    fun e => Finset.disjoint_left.mp hi.separate hi' (e.symm ▸ hm)
  rw [hz.unique (hg.congr (fun i hi' => b.leave L D (F := F) (hn i hi') y)) h.fit.one F.ratio_ge]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
