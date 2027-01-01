module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Component

/-! Joining marked components preserves isolation and the original packing. -/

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


open Translation.Vacuum (Pack touch_apart apart_touch)
open Acceleration.Register (mem_cover)

theorem Agrees.refl (p : Marked) : Agrees p p := ⟨Subset.rfl,fun _ _ => rfl⟩

theorem Components.packet (h : Components m H C) (g : Geometry m H r u δ) :
    Packet H (domain C) := by
  constructor
  · intro X hX
    obtain ⟨p,hp,hx⟩ := mem_domain.mp hX
    exact (h.cluster _ hp).1.connected X hx
  intro X hX Y hY he x hx y hy
  obtain ⟨p,hp,hX⟩ := mem_domain.mp hX
  obtain ⟨q,hq,hY⟩ := mem_domain.mp hY
  rcases eq_or_ne p q with rfl|hn
  · exact (h.cluster _ hp).1.apart X hX Y hY he x hx y hy
  exact distinct g (h.cluster _ hp).1 (h.cluster _ hq).1 (h.separated _ hp _ hq hn) hX hY hx hy

theorem Components.alone (h : Components m H C) (g : Geometry m H r u δ)
    (hp : p ∈ C) (hX : X ∈ p.1) :
    Acceleration.Register.Alone m H (domain C) X ↔ Acceleration.Register.Alone m H p.1 X := by
  refine ⟨fun he Y hY => he Y (mem_domain.mpr ⟨p,hp,hY⟩),?_⟩
  intro he Y hY hn x hx y hy
  obtain ⟨q,hq,hY⟩ := mem_domain.mp hY
  rcases eq_or_ne p q with rfl|hh
  · exact he _ hY hn _ hx _ hy
  exact apart g (h.cluster _ hp).1 (h.cluster _ hq).1 (h.separated _ hp _ hq hh) hX hY hx hy

theorem Components.isolated (h : Components m H C) (g : Geometry m H r u δ)
    (hp : p ∈ C) (hX : X ∈ p.1) :
    Acceleration.Register.Isolated m H (domain C) X ↔ Acceleration.Register.Isolated m H p.1 X :=
  and_congr_right' (h.alone g hp hX)

theorem projected (C : Finset Marked) :
    Translation.Vacuum.cover (C.image Sigma.fst) = domain C := by
  ext X
  rw [mem_cover,mem_domain]
  constructor
  · rintro ⟨D,hD,hX⟩
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hD
    exact ⟨p,hp,hX⟩
  rintro ⟨p,hp,hX⟩
  exact ⟨_,mem_image_of_mem _ hp,hX⟩

theorem Components.pack (h : Components m H C) (g : Geometry m H r u δ) :
    Pack (second m H (combined C).2) (combined C).1 (C.image Sigma.fst) := by
  refine (blocks _).mem_families.mpr ⟨?_,?_⟩
  · intro D hD
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hD
    exact mem_filter.mpr ⟨mem_powerset.mpr (h.agrees g hp).1,
      (h.agrees g hp).connected (h.cluster p hp)⟩
  intro D hD E hE he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hD
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hE
  by_contra hn
  have ha := h.separated p hp q hq (fun h => hn (congrArg Sigma.fst h))
  rw [(h.agrees g hp).output_eq,(h.agrees g hq).output_eq] at ha
  apply he.elim hn
  intro hw
  apply hw
  intro X hX Y hY he
  have hu := ha.restrict (subset_biUnion_of_mem _ hX) (subset_biUnion_of_mem _ hY)
  rcases he with rfl|h₁
  · obtain ⟨x,hx⟩ := title_nonempty m _ ((h.agrees g hp).1 hX)
    exact hu x hx x hx ((lattice H).self _)
  exact h₁ hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
