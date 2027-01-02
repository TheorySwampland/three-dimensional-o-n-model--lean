module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Read

/-! Identify a seam by its original occurrence and layer. Its label in
the common chart remembers the exact mark, even in a long nested chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Finset Network Network.Flow
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Registration.Patch.Cut (Packed OpenAt)
open Network.Flow.Mark (Book Space token)
open Network.Flow.Room (markSet mem_markSet pair_mark of_fit)
open Letter.Period.Magnetic.Insertion
open Letter.Period.Magnetic.Insertion.Tree (Branch Template)
open Letter.Period.Magnetic.Insertion.Tree.Route (Quiet)
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

structure Marked (g : Graph) where
  i : Fin g.word.1
  j : ℕ
  hj : j < (g.word.2 i).marks

namespace Marked

variable {κ : Type} {F : Frame κ} {M : Model F} {g : Graph} {w Y : Atlas.Space}
    (a : Marked g)


def key := Nat.pair a.i.val a.j

theorem in_marks : a.key ∈ markSet g.word :=
  mem_markSet.mpr ((pair_mark g.word a.i a.j).mpr a.hj)

theorem from_key {m : ℕ} (h : m ∈ markSet g.word) : ∃ a : Marked g, a.key = m := by
  rw [markSet,mem_biUnion] at h
  obtain ⟨i,_,hi⟩ := h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact ⟨⟨i,j,mem_range.mp hj⟩,rfl⟩

theorem placed_marks (g : Graph) (w : Atlas.Space) :
    markSet (g.place w) = markSet g.word := by
  unfold markSet
  refine Finset.biUnion_congr rfl fun i _ => ?_
  rw [show ((g.place w).2 i).marks = (g.word.2 i).marks from Mixed.marks _ _ _]

def tag (F : Frame κ) (g : Graph) (w : Atlas.Space) := markSphere F.ratio (g.place w)
def label (a : Marked g) (F : Frame κ) (w : Atlas.Space) := tag F g w a.key
def sphere (a : Marked g) (F : Frame κ) :=
  Book.sphere F.ratio (g.word.2 a.i).seat a.j

theorem tag_inj (hf : Fit F) (hl : Legal F.protect F.ratio.val (g.place w).2) :
    Set.InjOn (tag F g w) ↑(markSet g.word) := by
  rw [← placed_marks g w]
  exact Tree.Route.mark_injective (of_fit hf) hl

theorem label_ne (hf : Fit F) (hl : Legal F.protect F.ratio.val (g.place w).2)
    {l : Fin g.word.1} {k : ℕ} (hk : k < (g.word.2 l).marks)
    (he : a.i ≠ l ∨ a.j ≠ k) :
    a.label F w ≠ Stitch.slots (tag F g w) l.val k := by
  intro h
  have h₀ := tag_inj hf hl a.in_marks
    (mem_markSet.mpr ((pair_mark g.word l k).mpr hk)) h
  have hh := congrArg Nat.unpair h₀
  rw [key,Nat.unpair_pair,Nat.unpair_pair,Prod.mk.injEq] at hh
  exact he.elim (fun h => h (Fin.ext hh.1)) (fun h => h hh.2)

theorem cut (hf : Fit F) (hl : Legal F.protect F.ratio.val (g.place w).2) :
    Room.Cut F.protect F.ratio.val (g.place w) (a.label F w) a.j a.i := by
  have hm : a.key ∈ markSet (g.place w) := by rw [placed_marks]; exact a.in_marks
  have ht := Room.mark_at F.ratio (mem_markSet.mp hm)
  rw [key,Room.slot_eq (g.place w) a.i a.j,Nat.unpair_pair] at ht
  exact ⟨of_fit hf,hl,ht⟩

end Marked

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
