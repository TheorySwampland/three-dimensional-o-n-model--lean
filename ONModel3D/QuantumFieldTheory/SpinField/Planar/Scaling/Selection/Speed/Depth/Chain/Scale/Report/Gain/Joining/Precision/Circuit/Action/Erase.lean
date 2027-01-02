module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Vacuum

/-! Two fine assignments agreeing off the unread sites give exactly one partial fill of the original physical input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action

open Finset Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Function (update update_self update_of_ne update_eq_self)
open Calibration
open Support (Space Fiber Layout)
open Register (Packet lattice)
open Board (RoomFor)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u v r w s H δ : ℝ} {B U X Y Z : Finset Site}
    {D : Finset (Finset Site)} {m n : ℕ} (g : Cluster.Scheme F u r H δ m n)
    (l : Parent.Length F u r δ) (η : Wide)

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1100000
open Roster (Words pull)
open Letter.Period.Magnetic.Report (vacuum)
variable {C : Type} {E : Finset Site} {i : Site}
    {S : Finset Port}
    (z : Input F u v r B) (W : C → Slot.Mass F u)
open Board (available vacant)
open Translation.Packet (packets mem_packets)
open Roster (Ledger rest)
variable (hB : B ⊆ U) (hd : D ∈ packets H (available H U B))
    (old : Words C B → Space F (r*(1/2+δ)) r B)
    (d : Parent.Entries C F (r*(1/2+δ)) r) (pad : C)
    (he : E ⊆ vacant U B D)
    (x y : Words C U)
    (hy : ∀ i : ↥U, i.val ∉ E → x i = y i)

include he hy in
theorem patch_data :
    Board.board g l η hB hd old d W x =
    sheet g l η hB hd (patch (data hB old d W y pad) W E (Roster.pull (he.trans sdiff_subset) x)) := by
  rw [← sheet_data g l η hB hd old d W x pad]
  refine (sheet_slots g l η hB hd).only _ _ ?_
  intro j hj
  have hn {i : Site} (hi : i ∈ B ∪ Register.support D) : i ∉ E :=
    fun h => (mem_sdiff.mp (he h)).2 hi
  rcases mem_union.mp hj with hj|hj
  · rcases mem_union.mp hj with hj|hj
    · obtain rfl := mem_singleton.mp hj
      exact congrArg old (funext fun i => hy ⟨_,hB i.property⟩ (hn (mem_union_left _ i.property)))
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hj
    refine congrArg (d X) (funext fun i => ?_)
    have hx := Register.subset_support hX i.property
    have hu := Board.active_inside hd hx
    simp only [dite_eq_left hu]
    exact hy ⟨_,hu⟩ (hn (mem_union_right _ hx))
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  have hu := (mem_sdiff.mp hi).1
  change W (if h : i ∈ U then x ⟨_,h⟩ else pad) =
    if h : i ∈ E then W (x ⟨i,(mem_sdiff.mp (he h)).1⟩) else
      W (if h : i ∈ U then y ⟨_,h⟩ else pad)
  simp only [dite_eq_left hu]
  by_cases hm : i ∈ E
  · rw [dite_eq_left hm]
  rw [dite_eq_right hm]
  exact congrArg W (hy ⟨i,hu⟩ hm)

include he in
theorem unused_slots : E.image Port.letter ⊆ bundle D (vacant U B D) :=
  (image_mono _ he).trans subset_union_right

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action
end
