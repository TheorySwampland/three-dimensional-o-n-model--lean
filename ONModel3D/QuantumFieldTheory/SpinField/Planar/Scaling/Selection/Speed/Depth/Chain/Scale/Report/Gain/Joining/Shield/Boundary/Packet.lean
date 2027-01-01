module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Boundary.Entry

/-! One unsupported object kills the multilinear product for every choice of representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Network Network.Flow Acceleration Turn
open Cluster (Scheme site)
open Draw (choices mem_choices)
open Register (Packet)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ q : ℝ}
    {m a : ℕ} {X U Y : Finset Site} {D S : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) {x : Bundle.Pair F u r}

theorem vanishing_packet (h : Supported q U x.1)
    (hv : ∀ i, x.1.1 i = 0 → x.2 i = 0) (hd : Packet H D)
    (v : Draw.Mark D) (hm : ¬ D ⊆ labels H U) :
    Draw.merge g η hd v q (fun _ => x) = 0 := by
  obtain ⟨X,hX,hn⟩ := not_subset.mp hm
  have hu : ¬ X ⊆ U := fun hh => hn (mem_labels.mpr ⟨hh,hd.connected _ hX⟩)
  obtain ⟨i,hi⟩ := hd.enumerate.surjective ⟨X,hX⟩
  have he : site hd i = X := congrArg Subtype.val hi
  rw [Draw.merge_apply]
  suffices ((Draw.placement g hd v).product η g.protect g.small
      (fun j => Acceleration.Cluster.entry F u r q m H D (site hd j) x)) = 0 by rw [this,map_zero]
  apply ContinuousMultilinearMap.map_coord_zero _ i
  exact h.entry_zero hv (he.symm ▸ hu)

theorem vanishing_choice (h : Supported q U x.1)
    (hv : ∀ i, x.1.1 i = 0 → x.2 i = 0) (i : ↥(choices m H S Y))
    (hm : ¬ i.val.1 ⊆ labels H U) :
    Draw.selected g η q x i = 0 := by
  obtain ⟨_,hc,he⟩ := mem_choices.mp i.property
  have hh := vanishing_packet g η h hv hc.1 i.val.2 hm
  suffices ∀ Z (e : Draw.output m i.val.2 = Z), Draw.price i.val.1 •
      cast (congrArg (Support.Space F u r) e) (Draw.merge g η hc.1 i.val.2 q (fun _ => x)) = 0 from
    this Y he
  rintro Z rfl
  change Draw.price i.val.1 • Draw.merge g η hc.1 i.val.2 q (fun _ => x) = 0
  rw [hh,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
