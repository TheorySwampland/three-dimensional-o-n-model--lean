module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Attached
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Component
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push

/-! Forget the order of the attached components but retain their physical edges. Every nonempty group of new parent sites reaches either an old site or another new site. -/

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

def Linked (H : ℝ) (M V : Finset Site) :=
  ∀ U ⊆ V, U.Nonempty →
    ∃ x ∈ U, ∃ y ∈ M ∪ (V \ U), ‖x-y‖ ≤ H

theorem split_title (hc : Connected H X) (hi : (X ∩ U).Nonempty) (hv : X ⊆ V)
    (he : ¬ X ⊆ U) :
    ∃ x ∈ U, ∃ y ∈ M ∪ (V \ U), ‖x-y‖ ≤ H := by
  have hd : (X \ U).Nonempty := sdiff_nonempty.mpr he
  have hx : X = X ∩ U ∪ (X \ U) := by
    ext
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  obtain ⟨x,hx,y,hy,he⟩ := hc.2 _ _ hi hd hx
  exact ⟨x,(mem_inter.mp hx).2,y,mem_union_right _
    (mem_sdiff.mpr ⟨hv (mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2⟩),he⟩

theorem link (hH : 0 ≤ H) (hX : X ⊆ U) (hY : Y ⊆ M ∪ (V \ U))
    (h : ¬ (lattice H).Apart X Y) :
    ∃ x ∈ U, ∃ y ∈ M ∪ (V \ U), ‖x-y‖ ≤ H := by
  rw [Acceleration.Register.apart_iff hH] at h
  push Not at h
  obtain ⟨x,hx,y,hy,h⟩ := h
  exact ⟨x,hX hx,y,hY hy,h⟩

theorem attached_linked (g : Geometry m H r u δ) (hp : p ∈ Turn.Draw.attached m H S M)
    (hD : Packet H p.1) : Linked H M (output m p.2) := by
  intro U hu hn
  let A := p.1.filter fun X => (title m p.2 X ∩ U).Nonempty
  have hA : A.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨X,hX,hi⟩ := Turn.Draw.mem_output.mp (hu hx)
    exact ⟨X,mem_filter.mpr ⟨hX,x,mem_inter.mpr ⟨hi,hx⟩⟩⟩
  obtain ⟨X,hX,h⟩ := (Turn.Draw.mem_attached.mp hp).2 A (filter_subset _ _) hA
  obtain ⟨h₀,h₁⟩ := mem_filter.mp hX
  by_cases hs : title m p.2 X ⊆ U
  · rcases h with hm|⟨Y,hY,hy,he⟩
    · exact link g.positive.le hs subset_union_left (mem_filter.mp hm).2
    refine link g.positive.le hs ?_ (mem_filter.mp he).2
    intro y hi
    exact mem_union_right _ (mem_sdiff.mpr
      ⟨Turn.Draw.subset_output m p.2 hY hi,fun h => hy (mem_filter.mpr
        ⟨hY,y,mem_inter.mpr ⟨hi,h⟩⟩)⟩)
  exact split_title (Turn.Draw.title_connected p.2 (hD.connected X h₀) g)
    h₁ (Turn.Draw.subset_output m p.2 h₀) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join
end
