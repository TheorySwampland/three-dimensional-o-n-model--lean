module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Order

/-! The bridge, the two sets of plain endpoint words and the chosen exterior all read one and the same chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (b : Book κ) (L : Space J →ₗ[J] J)

variable [Fintype κ] (D : Module.End J (κ → J)) (F : Frame κ)

open Letter.Period.Magnetic.Short (lens lens_val)
open Slot (Room Placement ValidLocal Local shrinkBy)
open QFTInfra.Foundation (radius)

variable {F L} {r : J} {w : Family} {u γ : ℝ} {η : Wide}

variable {b D} {O : Family} {V : Space J →ₗ[J] J} {R : Family → J}
    (he : F.ends = b.ends) (hd : ∀ y, gram F L (D y) = y)
    (hc : Dilates (moment L) F.ratio r) (h : Room F u η γ)
    (p : Placement F u) (hr : b.Printed L D F R)

include he hd hc h p hr

theorem bridge : Bridge F L (panel F L D hd) R := by
  intro i j n
  have hO := top_remote h.fit p i
  have hw := enters h (p.localWord j) n
  have hl := hO.join h.fit h.upper hw
  have hv := legal_bridge h.fit i j n
  have ht := Slot.tuned_join F hO.tuned hw.2.1
  have hh := high he hd hc h p hr i ⟨_,p.localWord j⟩ n
  change R (join (F.topWord i Frame.unit.2) (enter F n (F.lowWord j))) =
    view L (F.topWord i Frame.unit.2) ((panel F L D hd).level n (b.state L D F (F.lowWord j))) at hh
  rw [b.plain L D h.fit (p.localWord j).1 (F.lowWord_plain j)] at hh
  rw [b.state_eq L D hr hv (tuned_bridge p i j n),
    b.common D h.fit hc hv hl n (nodes_bridge F i j n),← b.state_eq L D hr hl ht]
  exact hh

theorem link (hO : Remote F O) (hv : b.Socket L D (F := F) O V) :
    Linked L p (panel F L D hd) R (b.localState L D F u) O V :=
  ⟨bridge he hd hc h p hr,
    fun j => b.plain L D h.fit (p.localWord j).1 (F.lowWord_plain j),
    high he hd hc h p hr,pairing he hd hc h hr hO hv⟩

theorem linked (hO : Remote F O) :
    ∃ V ∈ outside L, Linked L p (panel F L D hd) R (b.localState L D F u) O V := by
  obtain ⟨V,hV,hv⟩ := b.socket L D h p hO
  exact ⟨V,hV,link he hd hc h p hr hO hv⟩

theorem probe {k : ℕ} (hk : 0 < k) (i : Fin 2) :
    Linked L p (panel F L D hd) R (b.localState L D F u)
      (Room.far F k i) (view L (Room.far F k i)) := by
  have ho := probe_remote h.fit hk i
  exact link he hd hc h p hr ho (b.socket_plain L D h.fit ho (exterior_probe _ _ _).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
