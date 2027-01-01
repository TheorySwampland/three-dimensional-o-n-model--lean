module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Evaluate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Outlet
import Mathlib.Tactic.Linarith

/-! Read any remote family by ordinary exterior words even when older chains surround the complete unit ball. -/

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

open Slot (Room)

variable {κ J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ]
    {F : Network.Flow.Frame κ} {η : Wide} {q γ : ℝ}
    (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))

theorem socket (h : Room F q η γ) (p : Slot.Placement F q) {O : Family}
    (hO : Book.Remote F O) : ∃ V ∈ distant L, b.Socket L D (F := F) O V := by
  let t : Leg := (0,F.ends.unit,0)
  let w := (h.centerLeg p 0).val
  have hw := (h.centerLeg p 0).property
  have ht : Tree.nodes w = {Sum.inl t} := Tree.nodes_leaf t
  have hi := hO.insert h.fit h.upper hw
  have hm : Sum.inl t ∈ Tree.nodes w := by rw [ht]; exact Finset.mem_singleton_self _
  have hc : ClearAt F.protect F.ratio.val (join O w) t := by
    intro i he hn
    rw [Tree.nodes_join,ht,mem_union,mem_singleton] at he
    obtain ⟨j,rfl⟩ := Tree.mem_nodes.mp (he.resolve_right hn)
    exact hO.clear j
  have ht₀ : Tree.Near F.protect F.ratio.val (.inl t) := hw.unit h.fit.one h.upper (0 : Fin 1)
  obtain ⟨V,hV,hv⟩ := eval_tagged L b D h.fit (hO.join h.fit h.upper hw) hc ht₀
    (by rw [Tree.nodes_join]; exact Finset.mem_union_right _ hm)
  refine ⟨V,hV,fun y z hz => ?_⟩
  obtain ⟨r,hr,he⟩ := hv y
  rw [Tree.nodes_join] at hr
  let R := b.rule L D F.ratio (Source.replace id t y)
  have hy : Tree.Evaluates F.protect F.ratio.val R (Tree.nodes w) y := by
    have ht' : R (.inl t) 1 = y := by
      dsimp only [R,Book.rule,Source.replace]
      rw [ite_eq_left rfl,mul_one]
    rw [ht]
    exact ht' ▸ Tree.single R h.fit.one F.ratio_ge (.inl t)
  have hg := hi.graft h.fit.one F.ratio_ge hr hy
  have hn (i : Item) (hi' : i ∈ Tree.nodes O) : i ≠ .inl t :=
    fun e => Finset.disjoint_left.mp hi.separate hi' (e.symm ▸ hm)
  rw [hz.unique (hg.congr (fun i hi' => b.leave L D (F := F) (hn i hi') y)) h.fit.one F.ratio_ge]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
