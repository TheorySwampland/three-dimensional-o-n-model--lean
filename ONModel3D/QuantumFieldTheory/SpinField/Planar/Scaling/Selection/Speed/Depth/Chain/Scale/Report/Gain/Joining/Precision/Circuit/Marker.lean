module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Vacancy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Join

/-! Adding one marker at every selected vacant parent preserves the fine packet for every choice of representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Acceleration Turn
open Draw (Marked Mark markedPackets mem_markedPackets Agrees output)
open Register (Geometry Packet)
open Stress.Fixed.Construction.Mesh.Root
open Lift (marker marked_only supplement)
open scoped Classical

variable {H r u δ : ℝ} {m : ℕ} {M A : Finset Site}
    {V D S : Finset (Finset Site)} {p q : Marked}

theorem cover_marker (g : Geometry m H r u δ) (h : Packet H p.1)
    (ha : Disjoint A (output m p.2)) {X : Finset Site} (hX : X ∈ p.1)
    {x y : Site} (hx : x ∈ X) (hy : y ∈ A) :
    H < ‖x - Block.center 0 m y‖ := by
  by_contra! hh
  apply disjoint_left.mp ha hy
  refine Draw.subset_output _ p.2 hX (Draw.reads p.2 hX (h.connected X hX) g.positive.le hx ?_)
  rw [dist_eq_norm]
  exact (add_le_add_left hh _).trans (Lift.center_margin g)

theorem insert_apart (ha : Disjoint A (output m p.2)) :
    Disjoint (A.image (marker m)) p.1 := by
  refine disjoint_left.mpr fun X hx hv => ?_
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact disjoint_left.mp ha hy (Draw.subset_output _ p.2 hv
    (by rw [singleton_title hv,Lift.marker_title]; exact mem_singleton_self _))

theorem insert_packet (g : Geometry m H r u δ)
    (h : Packet H p.1) (ha : Disjoint A (output m p.2)) : Packet H (supplement m p.1 A) := by
  have hw := Lift.marker_packet g A
  have he : ∀ X ∈ p.1, ∀ Y ∈ A.image (marker m), ∀ x ∈ X, ∀ y ∈ Y, H < ‖x-y‖ := by
    intro X hX Y hY x hx y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hY
    obtain rfl := mem_singleton.mp hy
    exact cover_marker g h ha hX hx hz
  refine ⟨fun X hX => (mem_union.mp hX).elim (h.connected X) (hw.connected X),?_⟩
  intro X hX Y hY hne x hx y hy
  rcases mem_union.mp hX with hX|hX <;> rcases mem_union.mp hY with hY|hY
  · exact h.apart _ hX _ hY hne _ hx _ hy
  · exact he X hX Y hY x hx y hy
  · rw [norm_sub_rev]
    exact he Y hY X hX y hy x hx
  · exact hw.apart _ hX _ hY hne _ hx _ hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
