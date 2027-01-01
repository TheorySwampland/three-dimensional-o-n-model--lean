module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Factors

/-! Decompose a marked trial while keeping the complete random registration in every summand. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup

open Finset Acceleration Turn
open Register (Geometry Packet lattice contact_iff)
open Draw (Marked Mark output Choice markedPackets mem_markedPackets Agrees Includes Available
  attached splits mem_splits fuse exteriorSet combined ensemble outside)
open Translation.Packet (packets packets_eq mem_packets)
open Translation.Vacuum (blocks distant)
open Stress.Fixed.Construction.Mesh.Root
open Precision.Count (Connected)
open Lift (marker)
open scoped Classical

variable {H r u δ : ℝ} {m : ℕ} {M A U B X Y : Finset Site}
    {S D P T V W : Finset (Finset Site)} {p q : Marked}

variable {G : Type*} [AddCommMonoid G] [Module ℝ G]

theorem joined (g : Geometry m H r u δ) (hd : D ⊆ S)
    (he : Available m H S D M) (f : Marked → G) :
    (∑ p ∈ markedPackets H D, Draw.price p.1 • f p) =
      ∑ v ∈ splits m H S D M, Draw.price v.1.1 • Draw.price v.2.1 • f (fuse v) := by
  symm
  refine sum_bij (fun v _ => fuse v) (fun v h => (mem_splits.mp h).fused g he)
    (fun v hv w hw e => (mem_splits.mp hv).unique (mem_splits.mp hw) g e) ?_ ?_
  · intro p hp
    obtain ⟨v,hv,h⟩ := Draw.exists_split hd hp m M
    exact ⟨v,hv,h⟩
  intro v hv
  change _ = Draw.price (v.1.1 ∪ v.2.1) • f (fuse v)
  rw [Draw.price_union ((mem_splits.mp hv).disjoint g),mul_smul]

theorem outer (g : Geometry m H r u δ) (hp : Includes m H S P)
    (hP : ∀ X ∈ P, Connected H X) (M : Finset Site) (f : Marked → G) :
    (∑ p ∈ exteriorSet m H S M, Draw.price p.1 • f p) =
      ∑ T ∈ packets H (distant (lattice H) P M),
        ∑ c : Choice m H S T, Draw.cost c • f (combined (ensemble c)) := by
  let F (p : Marked) := if (lattice H).Apart (output m p.2) M then f p else 0
  have he : packets H (distant (lattice H) P M) =
      ((blocks (lattice H)).families P).filter fun T => (lattice H).Apart (Register.support T) M := by
    rw [packets_eq (S := distant (lattice H) P M) (fun X hX => hP X (mem_filter.mp hX).1)]
    ext T
    rw [mem_filter]
    constructor
    · intro h
      obtain ⟨hs,ha⟩ := (blocks _).mem_families.mp h
      have ht := (blocks _).mem_families.mpr ⟨hs.trans (filter_subset _ _),ha⟩
      exact ⟨ht,(Draw.outside_iff ht).mp h⟩
    exact fun h => (Draw.outside_iff h.1).mpr h.2
  have hs : (∑ p ∈ exteriorSet m H S M, Draw.price p.1 • f p) =
      ∑ p ∈ markedPackets H S, Draw.price p.1 • F p := by
    rw [exteriorSet,sum_filter]
    exact sum_congr rfl fun p _ => by unfold F; split <;> simp
  rw [hs,Draw.regroup g hp,he,sum_filter]
  refine sum_congr rfl fun T hT => ?_
  have ht := ((blocks _).mem_families.mp hT).2
  by_cases hx : (lattice H).Apart (Register.support T) M
  · rw [ite_eq_left hx]
    refine sum_congr rfl fun c _ => ?_
    unfold F
    rw [Draw.partition_output c g ht,ite_eq_left hx]
  rw [ite_eq_right hx]
  refine sum_eq_zero fun c _ => ?_
  unfold F
  rw [Draw.partition_output c g ht,ite_eq_right hx,smul_zero]

theorem marked (g : Geometry m H r u δ) (hp : Includes m H S P)
    (hP : ∀ X ∈ P, Connected H X) (hd : D ⊆ S) (he : Available m H S D M)
    (f : Marked → G) :
    (∑ p ∈ markedPackets H D, Draw.price p.1 • f p) = ∑ p ∈ attached m H S M,
      if p.1 ∈ packets H D then Draw.price p.1 •
        ∑ T ∈ packets H (outside m H P M p), ∑ c : Choice m H S T,
          Draw.cost c • f (fuse ⟨p,combined (ensemble c)⟩) else 0 := by
  rw [joined g hd he,splits,sum_sigma,← sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [outside,← outer g hp hP _ (fun q => f (fuse ⟨p,q⟩)),smul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup
end
