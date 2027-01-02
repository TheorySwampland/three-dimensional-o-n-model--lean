module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Exchange

/-! Remove the choice of a numerical first mark from every intrinsic reading of a proper diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (Proper Buffered Ample)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open Diamond (Gate Branch Adjacent)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {w z : Flow.Family} {i j : Item} {n m : ℕ} {g h : Gate F q}
    {W : Values}

namespace Scheme

variable {D : Transfer.Dual F} {E : ℕ → Values} (S : Scheme F q W D E)
include S

theorem first : Selectable q W D E 0 := by
  intro w R g hg
  obtain ⟨h,hh,he⟩ := Diamond.selected (Gate.blocked hg)
  by_cases he' : g = h
  · subst h
    exact S.step _ _ R _ hg he
  have p := Diamond.adjacent S.fit R.buffer hg hh he'
  have R' := R.follow S.fit S.placement hg none
  exact False.elim (R'.zero S.fit (Gate.blocked (g := h) (p.survives R.proper.legal hg hh none)))

theorem next (hs : Stable F q E n) (hu : Selectable q W D E n) :
    Selectable q W D E (n+1) := by
  intro w R g hg
  obtain ⟨g',hg',he⟩ := Diamond.selected (Gate.blocked hg)
  rw [S.step _ _ R _ hg' he]
  by_cases he' : g' = g
  · rw [he']
  exact S.exchange (Diamond.adjacent S.fit R.buffer hg' hg he') R hg' hg hu hs

theorem stable (hs : Stable F q E n) (hu : Selectable q W D E n) :
    Stable F q E (n+1) := by
  intro w z R R' he
  by_cases hw : Room.tag (w,q) ∈ F.blocked
  · obtain ⟨g,hg,_⟩ := Diamond.selected hw
    have hg' : g.item ∈ nodes z := he ▸ hg
    rw [hu _ R g hg,hu _ R' g hg']
    refine sum_congr rfl fun b _ => ?_
    have h₁ (b : Transfer.Pair F) : nodes (g.shelf b w) = nodes (g.shelf b z) := by
      ext x
      rw [Gate.shelf_mem S.fit R.proper.legal hg,Gate.shelf_mem S.fit R'.proper.legal hg',he]
    have h₂ : nodes (g.follow b w) = nodes (g.follow b z) := by
      ext x
      rw [Gate.follow_mem S.fit R.proper.legal hg,Gate.follow_mem S.fit R'.proper.legal hg',he]
    rw [S.fee R R' hg hg' h₁ b,hs _ _ (R.follow S.fit S.placement hg b)
      (R'.follow S.fit S.placement hg' b) h₂]
  have hz : Room.tag (z,q) ∉ F.blocked := by
    intro hz
    obtain ⟨g,hg,_⟩ := Diamond.selected hz
    exact hw (Gate.blocked (g := g) (he.symm ▸ hg))
  exact S.clear _ _ _ R R' hw hz he

theorem order (n : ℕ) : Stable F q E n ∧ Selectable q W D E n := by
  induction n with
  | zero =>
    exact ⟨fun _ _ R R' => S.clear _ _ _ R R' (R.zero S.fit) (R'.zero S.fit),S.first⟩
  | succ n ih => exact ⟨S.stable ih.1 ih.2,S.next ih.1 ih.2⟩

end Scheme

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Intrinsic
end
