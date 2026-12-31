module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Spectator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Outlet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Reading

/-! Open all old marks once. Every ordinary diagram of the initial
measure is then tested by the same finite combination of ordinary
spectators. With empty exterior the resulting kernel is the physical
kernel itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial

open Network Network.Flow Finset Critical
open Mark (Space view word inside outside Agrees Book)
open Mark.Book (Remote)
open Slot (readAt point)
open Packing (Points)
open scoped Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q d γ : ℝ} {K : Critical.Interaction.Kernel 2}
    {L V : Space ℝ →ₗ[ℝ] ℝ} {k : ℕ} {O : Family}

theorem Good.injective {x : Points k} (hx : Good q x) : Function.Injective x := by
  intro i j h
  by_contra hn
  have hd := Packing.nearest_le (fun i j => dist (x i) (x j)) univ i (mem_univ j) (Ne.symm hn)
  have ht := lt_of_lt_of_le (hx i).2 hd
  rw [h,dist_self] at ht
  exact ht.false

theorem remote_empty (F : Network.Flow.Frame κ) : Remote F Placement.empty :=
  ⟨(Placement.valid_empty F 0).1,(Placement.valid_empty F 0).2.1,fun i => Fin.elim0 i⟩

variable [Fintype κ] {b : Book κ} {D : Module.End ℝ (κ → ℝ)}
    (g : Layout F u q) {η : Wide} (o : F.Tables) (z : Table.Map F.Tone)
    (ht : b.Printed L D F (Network.Flow.value F.cost F.period_pos (F.put o η.width z) η.width))

include ht

theorem socket_reading (h : Fit F) (hO : Remote F O) (hv : b.Socket L D (F := F) O V)
    (c : Fin k → Fin 2) {x : Points k} (hx : Good q x) :
    N.eval _ (point η (g.diagram c x)) (readAt g.protect g.small η O o z) =
      V (word ℝ (g.family c x)) := by
  have hw := g.valid c hx
  rw [show N.eval _ (point η (g.diagram c x)) (readAt g.protect g.small η O o z) = _
    from Slot.pairing_point g.protect g.small η O o z (g.diagram c x),g.diagram_val c hx,
    b.state_eq L D ht (hO.join h g.small hw) (Slot.tuned_join F hO.tuned hw.2.1),
    b.socket_read L D h g.small hO hw hv,b.plain L D h hw.1 (g.plain c x)]

theorem marked (h : Slot.Room F u η γ) (p : Slot.Placement F u) (hO : Remote F O)
    (ha : Agrees L K d) (hs : Mobius.Table.Symmetric K) (hz : Vanishes L) :
    ∃ H ∈ extension K d, Reads g η d (readAt g.protect g.small η O o z) H := by
  obtain ⟨V,hV,hv⟩ := b.socket L D h p hO
  obtain ⟨H,hH,he⟩ := extend g ha hs hz hV
  exact ⟨H,hH,fun k c x hx => (socket_reading g o z ht h.fit hO hv c hx).trans (he k c x)⟩

theorem plain (h : Fit F) (hO : Remote F O) (hp : Plain O)
    (ha : Agrees L K d) (hs : Mobius.Table.Symmetric K) (hz : Vanishes L) :
    Reads g η d (readAt g.protect g.small η O o z) (spectator K d O) := by
  intro k c x hx
  exact (socket_reading g o z ht h hO (b.socket_plain L D h hO hp) c hx).trans
    (observe g ha hs hz hp c x)

theorem empty (h : Fit F) (ha : Agrees L K d) (hs : Mobius.Table.Symmetric K) :
    Reads g η d (readAt g.protect g.small η Placement.empty o z) K := by
  intro k c x hx
  have hv := b.socket_plain L D h (remote_empty F) (fun i => Fin.elim0 i)
  refine (socket_reading g o z ht h (remote_empty F) hv c hx).trans ?_
  have he : word ℝ Placement.empty = 1 := by
    have : IsEmpty (Fin Placement.empty.1) := inferInstanceAs (IsEmpty (Fin 0))
    exact Finset.prod_of_isEmpty (ι := Fin Placement.empty.1) _
  change L (word ℝ Placement.empty * _) = _
  rw [he,one_mul]
  exact ordinary g ha hs c x hx.injective

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial
end
