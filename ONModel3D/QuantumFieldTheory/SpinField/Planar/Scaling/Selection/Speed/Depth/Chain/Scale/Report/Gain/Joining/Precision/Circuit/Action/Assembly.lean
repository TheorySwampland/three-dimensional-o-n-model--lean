module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Port
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Read

/-! The active product consumes each occupied slot once. The ordinary product uses exactly one slot at each unused site. -/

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

theorem join {S R : Finset Port} {w' : ℝ} {f : Input F u v r B → Space F w r X}
    {z : Input F u v r B → Space F s r Y} (h : RoomFor r w s w' X Y Z)
    (hf : Uses S f) (hz : Uses R z) (hd : Disjoint S R) :
    Uses (S ∪ R) (fun x => h.glue η (f x) (z x)) :=
  (hf.product hz hd).move (h.fuse η) (fun _ => h.tested η)

def active (hp : Packet H D) (z : Input F u (v₀) r B) :=
  (Raise.occupied g hp).product η g.protect (g.room.trans_lt g.small)
    (fun i => z (.group (Cluster.site hp i)))

def idle (Y : Finset Site) (z : Input F u (v₀) r B) :=
  (Raise.ordinary g l.small l.lattice Y).product η g.protect g.small
    (fun i => Support.toSingle r (z (.letter (Y.equivFin.symm i).val)))

theorem active_slots (hp : Packet H D) :
    Uses (D.image Port.group) (active g η hp (B := B)) := by
  let e (i : Fin D.card) := Port.group (Cluster.site hp i)
  have hi : Function.Injective e := fun _ _ h => hp.enumerate.injective
    (Subtype.ext (Port.group.inj h))
  have he : univ.image e = D.image Port.group := by
    ext j
    rw [mem_image,mem_image]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact ⟨_,(hp.enumerate i).property,rfl⟩
    rintro ⟨X,hX,rfl⟩
    obtain ⟨i,hi⟩ := hp.enumerate.surjective ⟨X,hX⟩
    exact ⟨i,mem_univ _,congrArg Port.group (congrArg Subtype.val hi)⟩
  rw [← he]
  exact singleton (P := Atom F u (v₀) r B) e hi (p := fun i x => x (e i))
    (fun i => Uses.slot (e i)) ((Raise.occupied g hp).product η g.protect (g.room.trans_lt g.small))
    (fun _ => Turn.tested_slot _ _ _ _)

theorem idle_slots (Y : Finset Site) :
    Uses (Y.image Port.letter) (idle g l η Y (B := B)) := by
  let e (i : Fin Y.card) := Port.letter (Y.equivFin.symm i).val
  have hi : Function.Injective e := fun _ _ h => Y.equivFin.symm.injective
    (Subtype.ext (Port.letter.inj h))
  have he : univ.image e = Y.image Port.letter := by
    ext j
    rw [mem_image,mem_image]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact ⟨_,(Y.equivFin.symm i).property,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨Y.equivFin ⟨_,hx⟩,mem_univ _,by simp [e]⟩
  rw [← he]
  refine singleton (P := Atom F u (v₀) r B) e hi (E := fun _ => Fiber F u r {0})
    (p := fun i z => Support.toSingle r (z (e i))) ?_
    ((Raise.ordinary g l.small l.lattice Y).product η g.protect g.small)
    (fun _ => Turn.tested_slot _ _ _ _)
  exact fun i => (Uses.slot (P := Atom F u (v₀) r B) (e i)).move (Support.toSingle r)
    (fun _ => Turn.tested_reindex _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action
end
