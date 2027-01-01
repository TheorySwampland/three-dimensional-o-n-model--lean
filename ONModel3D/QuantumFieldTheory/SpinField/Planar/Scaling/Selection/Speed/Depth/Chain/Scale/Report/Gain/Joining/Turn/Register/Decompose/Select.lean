module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Unique

/-! Choose the one component contributing each occupied parent support. -/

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


open Translation.Packet (packets mem_packets)

abbrev Rows (m : ℕ) (H : ℝ) (S P : Finset (Finset Site)) :=
  Σ T : ↥((blocks (lattice H)).families P), Choice m H S T.val

theorem outputs (c : Choice m H S T) : (ensemble c).image (fun p => output m p.2) = T := by
  ext Y
  constructor
  · intro hY
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hY
    obtain ⟨Z,rfl⟩ := mem_ensemble.mp hp
    rw [output_choice c]
    exact Z.property
  intro hY
  exact mem_image.mpr ⟨_,mem_ensemble.mpr ⟨⟨Y,hY⟩,rfl⟩,output_choice c _⟩

theorem components (c : Choice m H S T) (h : (blocks (lattice H)).Allowed T) :
    Components m H (ensemble c) := by
  constructor
  · intro p hp
    obtain ⟨Y,rfl⟩ := mem_ensemble.mp hp
    exact (mem_choices.mp (c Y).property).2.1
  intro p hp q hq hn
  obtain ⟨Y,rfl⟩ := mem_ensemble.mp hp
  obtain ⟨Z,rfl⟩ := mem_ensemble.mp hq
  rw [output_choice c,output_choice c]
  by_contra he
  exact hn (congrArg (fun y => (c y).val) (Subtype.ext (h _ Y.property _ Z.property (.inr he))))

theorem choice_unique {c d : Choice m H S T} (h : ensemble c = ensemble d) : c = d := by
  funext Y
  have hx : (c Y).val ∈ ensemble d := h ▸ (mem_ensemble.mpr ⟨Y,rfl⟩ : (c Y).val ∈ ensemble c)
  obtain ⟨Z,hZ⟩ := mem_ensemble.mp hx
  have hh := congrArg (fun p : Marked => output m p.2) hZ
  rw [output_choice,output_choice] at hh
  have hy : Z = Y := Subtype.ext hh
  exact Subtype.ext (by rwa [hy,eq_comm] at hZ)

theorem selected_unique (hc : Components m H C) (hp : p ∈ C) (hq : q ∈ C)
    (h : output m p.2 = output m q.2) : p = q := by
  by_contra hn
  obtain ⟨y,hy⟩ := (hc.cluster _ hp).2.1
  exact hc.separated _ hp _ hq hn y hy y (h ▸ hy) ((lattice H).self _)

theorem select (hc : Components m H C) (hs : domain C ⊆ S) (hp : Includes m H S P) :
    ∃ r : Rows m H S P, ensemble r.2 = C := by
  let T := C.image (fun p => output m p.2)
  have hD (p) (h : p ∈ C) : p.1 ⊆ S := fun _ hi => hs (mem_domain.mpr ⟨p,h,hi⟩)
  have ht : T ∈ (blocks (lattice H)).families P := by
    refine (blocks _).mem_families.mpr ⟨?_,?_⟩
    · intro Y hY
      obtain ⟨p,hp',rfl⟩ := mem_image.mp hY
      exact hp p (hD p hp') (hc.cluster p hp')
    intro Y hY Z hZ he
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hY
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hZ
    rcases eq_or_ne p q with rfl|hn
    · rfl
    exact he.resolve_right (fun h => h (hc.separated p hp' q hq hn))
  have hex (Y : ↥T) : ∃ p ∈ C, output m p.2 = Y.val := mem_image.mp Y.property
  choose d hd ho using hex
  let c : Choice m H S T := fun Y => ⟨d Y,mem_choices.mpr
    ⟨hD _ (hd Y),hc.cluster _ (hd Y),ho Y⟩⟩
  refine ⟨⟨⟨T,ht⟩,c⟩,?_⟩
  change ensemble c = C
  ext p
  rw [mem_ensemble]
  constructor
  · rintro ⟨Y,rfl⟩
    exact hd Y
  intro h
  let Y : ↥T := ⟨_,mem_image_of_mem (fun p : Marked => output m p.2) h⟩
  exact ⟨Y,selected_unique hc (hd Y) h (ho Y)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
