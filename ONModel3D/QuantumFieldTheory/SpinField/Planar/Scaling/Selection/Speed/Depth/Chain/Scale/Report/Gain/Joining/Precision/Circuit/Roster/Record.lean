module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Claim

/-! Identify the genuine letter assignment on a union with the active and idle coordinates used by the row kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster

open Finset Acceleration Turn
open Draw (Mark Marked output)
open Register (Packet Geometry lattice)
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Calibration.Parent (Length address)
open Letter.Period.Magnetic.Report (zone tile)
open Letter.Period.Magnetic.Packing (Grid)
open scoped Classical

variable {m a : ℕ} {H r u δ t : ℝ} {V W U A M Z B X Y : Finset Site}
    {D S T : Finset (Finset Site)} {p q : Marked}
    {x y z : Site} {i : Grid m} {J : Finset (Grid m)}

open Cluster (site)
open Raise (Record lookup word)

variable {C : Type} (h : Packet H D) (pad : C)

def record (x : ↥(Register.support D ∪ B) → C) : Record C h B :=
  (fun i z => x ⟨z.val,mem_union_left _ (Register.subset_support (h.enumerate i).property z.property)⟩,
   fun i => x ⟨_,mem_union_right _ (B.equivFin.symm i).property⟩)

theorem record_idle (x : ↥(Register.support D ∪ B) → C) (hy : y ∈ B) :
    (record h x).2 (B.equivFin ⟨y,hy⟩) = x ⟨y,mem_union_right _ hy⟩ := by
  unfold record
  simp

theorem record_lookup (hd : Disjoint (Register.support D) B) (x : ↥(Register.support D ∪ B) → C)
    (y : ↥(Register.support D ∪ B)) : lookup h pad (record h x) y.val = x y := by
  rcases mem_union.mp y.property with ha|hb
  · obtain ⟨X,hX,hy⟩ := Register.mem_support.mp ha
    obtain ⟨i,hi⟩ := h.enumerate.surjective ⟨X,hX⟩
    have he : y.val ∈ site h i := by unfold site; rw [hi]; exact hy
    rw [Raise.lookup_occupied h pad _ hd i he]
    rfl
  rw [Raise.lookup_idle h pad _ hb,record_idle]

def recordEquiv (hd : Disjoint (Register.support D) B) :
    (↥(Register.support D ∪ B) → C) ≃ Record C h B where
  toFun := record h
  invFun z y := lookup h pad z y.val
  left_inv x := funext (record_lookup h pad hd x)
  right_inv z := by
    apply Prod.ext
    · funext i y
      exact Raise.lookup_occupied h pad z hd i y.property
    funext i
    exact (Raise.lookup_idle h pad z (B.equivFin.symm i).property).trans
      (congrArg z.2 (B.equivFin.apply_symm_apply _))

theorem record_word (hd : Disjoint (Register.support D) B)
    (x : ↥(Register.support D ∪ B) → C) (hi : address y i ∈ Register.support D ∪ B) :
    word h pad (record h x) y i = x ⟨address y i,hi⟩ :=
  record_lookup h pad hd x ⟨_,hi⟩

theorem record_word_core (x : ↥(Register.support D ∪ Raise.children J Y D) → C)
    (hy : y ∈ Y) (hi : i ∈ J) :
    ∃ he : address y i ∈ Register.support D ∪ Raise.children J Y D,
      word h pad (record h x) y i = x ⟨address y i,he⟩ := by
  have he : address y i ∈ claim J Y D :=
    mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨i,hi,rfl⟩⟩)
  rw [claim_eq] at he
  exact ⟨he,record_word h pad (Raise.child_free ..) x he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster
end
