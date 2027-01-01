module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Outlet
import Mathlib.Tactic.Linarith

/-! The free word at the output of an inner forest stays inside the open unit ball. This is uniform over the choices of terms at all internal walls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Network Network.Flow Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Filter Finset
open scoped Topology Classical

variable {A B : ℝ} {w : Family} {t u : Leg}

open Diagram (size last first center)
variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    {F : Network.Flow.Frame κ} {q : ℝ} {η : Wide} {γ : ℝ}
    (h : Slot.Room F q η γ) (b : Book κ) (L : Space J →ₗ[J] J)
    (D : Module.End J (κ → J))

def localSpan (J : Type) [CommRing J] : Submodule J (Space J) :=
  Submodule.span J (word J '' {w | Interior w ∧ ∀ i, radius (w.2 i).center < 1})

omit [Fintype κ] in
include h in
theorem radius_guard (hw : Slot.ValidLocal F q w)
    {i : Diagram.Branch (form (kinds w))} {a : Cut.Atom (form (kinds w))}
    {ε : ℝ} (he : 0 < ε) (hr : Geometry.room F.ratio.val ε (Tree.data w) i a) :
    radius (Geometry.loc F.ratio.val (Tree.data w) a) < 1 := by
  let x := Tree.data w
  have hn : Tree.Near F.protect F.ratio.val (Tree.item (Tree.data w) i) := by
    rw [Tree.item_draw]
    exact hw.unit h.fit.one h.upper _
  rw [Tree.Near,Tree.item_center,Tree.item_outer] at hn
  have hd : radius (0 - center x (first i)) + size F.ratio.val x (last i) ≤ 1 := by
    rw [radius_flip,sub_zero]
    exact le_trans (add_le_add le_rfl (le_mul_of_one_le_left
      (Diagram.positive F.ratio.property x (last i)).le h.fit.one)) hn.le
  have hh := Geometry.Inside.place hr hd
  rw [Geometry.Inside,sub_zero] at hh
  exact lt_of_lt_of_le (lt_add_of_pos_right _
    (mul_pos he (Geometry.unit_pos F.ratio.property x a))) hh

include h in
theorem inner_state (w : Slot.Local F q) : b.state L D F w.val ∈ localSpan J := by
  let y := Tree.data w.val
  have hv : Diagram.Valid F.protect F.ratio.val y :=
    valid_draw h.fit.one F.ratio_ge h.fit.ratio (fun _ => rfl) w.property.1
  obtain ⟨ε,hε⟩ := Geometry.margin b.inner b.outer
  have hc : Geometry.Guard F.ratio.val ε y (b.code F w.val)
      (fun a => radius (Geometry.loc F.ratio.val y a) < 1) :=
    Geometry.merge (p := none) (U := (b.scheme _).branch F.protect F.ratio.val y)
      hv (one_lt_two.trans_le (Book.bound h.fit)) h.fit.ratio hε.positive.le
      (fun i _ => hε.branch b.base hv (Book.bound h.fit) h.fit.ratio b.small i)
      (fun _ _ _ ha => radius_guard h w.property hε.positive ha)
  rw [Book.state,Source.expansion]
  refine Submodule.sum_mem _ fun i _ => (localSpan J).smul_mem _ ?_
  let f := b.labels F.ratio y
  let z := (b.code F w.val).free i
  have hd : Source.Distinct f z :=
    Source.distinct b.unit F.ratio.property hε.positive.le (hc.free i)
  rw [← Source.list_word]
  refine Submodule.subset_span ⟨Source.list f z,⟨hd.interior,?_⟩,rfl⟩
  intro j
  change radius (Cut.label b.unit F.ratio.val F.ratio.property y (z.toList.get j)).1 < 1
  rw [Cut.label_loc]
  exact hc.place i _ (Multiset.mem_toList.mp (List.get_mem _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
