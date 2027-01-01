module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Separation

/-! Characterize connected pieces inside a fixed global assignment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset Reference
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration.Register (Packet support size span region Geometry lattice mem_support subset_support)
open Translation.Vacuum (blocks touch)
open scoped Classical

variable {X Y Z M : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E S T P V W : Finset (Finset Site)} {p q a b : Marked} {C C' : Finset Marked}


open Acceleration.Register (contact_of_union union_of_contact contact_iff)

theorem title_connected (v : Mark D) (h : Connected H X) (g : Geometry m H r u δ) :
    Connected H (title m v X) := by
  rw [title]
  split
  · exact Acceleration.Register.singleton_connected g.positive.le _
  have he := Acceleration.Register.title_connected h g.one g.fits
  rename_i hn
  rwa [Acceleration.Register.title,ite_eq_right hn] at he

theorem Agrees.connected (h : Agrees p q) (hc : Draw.Cluster m H p.2) :
    (second m H q.2).Connected p.1 := by
  have hc' := hc.2
  rw [h.output_eq] at hc'
  exact contact_of_union hc' (fun _ hX => title_nonempty m _ (h.1 hX))

theorem Agrees.cluster (h : Agrees p q) (hp : Packet H q.1) (g : Geometry m H r u δ)
    (he : (second m H q.2).Connected p.1) : Draw.Cluster m H p.2 := by
  have ht (X) (hx : X ∈ p.1) := title_connected q.2 (hp.connected X (h.1 hx)) g
  refine ⟨hp.mono h.1,?_⟩
  rw [h.output_eq]
  refine union_of_contact he ht ?_
  intro X hX Y hY hXY
  rcases hXY with rfl|hc
  · obtain ⟨i,hi⟩ := (ht _ hX).1
    exact ⟨i,hi,i,hi,by rw [sub_self,norm_zero]; exact g.positive.le⟩
  exact (contact_iff g.positive.le).mp hc

structure Components (m : ℕ) (H : ℝ) (C : Finset Marked) : Prop where
  cluster : ∀ p ∈ C, Draw.Cluster m H p.2
  separated : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → (lattice H).Apart (output m p.2) (output m q.2)

theorem disjoint_of_apart (g : Geometry m H r u δ) {v : Mark D} {w : Mark E}
    (hD : Packet H D) (hE : Packet H E)
    (he : (lattice H).Apart (output m v) (output m w)) : Disjoint D E := by
  refine disjoint_left.mpr fun X hx hy => ?_
  obtain ⟨x,hx'⟩ := (hD.connected _ hx).1
  have hh := distinct g hD hE he hx hy hx' hx'
  rw [sub_self,norm_zero] at hh
  exact g.positive.not_ge hh.le

theorem Components.disjoint (h : Components m H C) (g : Geometry m H r u δ) :
    ∀ p ∈ C, ∀ q ∈ C, p ≠ q → Disjoint p.1 q.1 :=
  fun p hp q hq hn => disjoint_of_apart g (h.cluster p hp).1 (h.cluster q hq).1
    (h.separated p hp q hq hn)

theorem Components.agrees (h : Components m H C) (g : Geometry m H r u δ) (hp : p ∈ C) :
    Agrees p (combined C) := combined_agrees (h.disjoint g) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
