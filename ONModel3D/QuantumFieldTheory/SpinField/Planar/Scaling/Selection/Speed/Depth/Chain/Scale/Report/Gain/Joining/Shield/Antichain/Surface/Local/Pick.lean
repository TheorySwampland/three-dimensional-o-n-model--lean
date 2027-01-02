module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Linked

/-! Each connected packet needs just one old contact per object. The remaining cells of its output can be joined by their internal links. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join

open Finset
open Acceleration.Register (lattice Geometry Packet size)
open Precision.Count (Connected)
open Turn.Draw (Marked output title attached)
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open scoped Classical

variable {H r u δ : ℝ} {m i j : ℕ}
    {M V U X Y Z Q : Finset Site} {S : Finset (Finset Site)} {p : Marked}
    {x y z : Site}

set_option maxHeartbeats 800000

theorem linked_roots (g : Geometry m H r u δ)
    (hp : p ∈ Turn.Draw.attached m H S M) (hD : Packet H p.1) :
    ∃ T ⊆ M, T.card ≤ p.1.card ∧ Linked H T (output m p.2) := by
  let P := p.1.filter fun X => ¬ (lattice H).Apart (title m p.2 X) M
  have hc (i : ↥P) : ∃ y ∈ M, ∃ x ∈ title m p.2 i.val, ‖x-y‖ ≤ H := by
    have he := (mem_filter.mp i.property).2
    rw [Acceleration.Register.apart_iff g.positive.le] at he
    push Not at he
    obtain ⟨x,hx,y,hy,he⟩ := he
    exact ⟨y,hy,x,hx,he⟩
  choose a ha h using hc
  refine ⟨univ.image a,?_,?_,?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact ha i
  · refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_coe]
    exact card_le_card (filter_subset _ _)
  intro U hu hn
  let A := p.1.filter fun X => (title m p.2 X ∩ U).Nonempty
  have hA : A.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨X,hX,hi⟩ := Turn.Draw.mem_output.mp (hu hx)
    exact ⟨X,mem_filter.mpr ⟨hX,x,mem_inter.mpr ⟨hi,hx⟩⟩⟩
  obtain ⟨X,hX,h₀⟩ := (Turn.Draw.mem_attached.mp hp).2 A (filter_subset _ _) hA
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hX
  by_cases hs : title m p.2 X ⊆ U
  · rcases h₀ with hm|⟨Y,hY,hy,he⟩
    · let i : ↥P := ⟨X,mem_filter.mpr ⟨h₁,(mem_filter.mp hm).2⟩⟩
      obtain ⟨x,hx,hx'⟩ := h i
      exact ⟨x,hs hx,a i,mem_union_left _ (mem_image_of_mem _ (mem_univ i)),hx'⟩
    refine link g.positive.le hs ?_ (mem_filter.mp he).2
    intro y hi
    exact mem_union_right _ (mem_sdiff.mpr
      ⟨Turn.Draw.subset_output m p.2 hY hi,fun h => hy (mem_filter.mpr
        ⟨hY,y,mem_inter.mpr ⟨hi,h⟩⟩)⟩)
  exact split_title (Turn.Draw.title_connected p.2 (hD.connected X h₁) g)
    h₂ (Turn.Draw.subset_output m p.2 h₁) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join
end
