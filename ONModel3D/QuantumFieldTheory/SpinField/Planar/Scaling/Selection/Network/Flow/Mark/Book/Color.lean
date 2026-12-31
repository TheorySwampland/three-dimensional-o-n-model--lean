module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Shrink

/-! Only the two-point normalization is left to be supplied for a signed average. The center in either coordinate is a single unreduced letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Slot (Room Placement)
open scoped Classical

variable {κ J ι : Type} [CommRing J] [Algebra ℝ J] [Fintype ι] [Fintype κ]
    {F : Frame κ} {b : Book κ} {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
    {u γ : ℝ} {η : Wide} {d : J} {k : ℕ}

theorem orbit_color (I : Fin 2 → Atom ι F u) (t : Trace ι J) (ha : Fit F)
    (he : F.ends = b.ends) (hd : ∀ y, gram F L (D y) = y) (hs : Similar L)
    (hi : Orbit.Invariant b J) (hg : ∀ g, Keeps L g)
    (hn : ∀ i j, d * view L (Room.far F k i) (phi J j) = if i = j then 1 else 0) :
    Color L F.ratio (fun i => view L (Room.far F k i))
      (fun i => (Atom.orbit I i).openState t (b.localState L D F u)) d :=
  colors k (hg _) (hg _) (hg _)
    (Atom.orbit_carries I t ha he hd hs hi hg _) (Atom.orbit_carries I t ha he hd hs hi hg _)
    (Atom.orbit_carries I t ha he hd hs hi hg _)
    (fun i => Atom.interior t b L D ha (Atom.orbit I i)) hn

theorem center (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (h : Room F u η γ) (p : Placement F u) (i : Fin 2) :
    b.localState L D F u (h.centerLeg p i) = word J (h.centerLeg p i).val :=
  b.plain L D h.fit (h.centerLeg p i).property.1 (fun _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
