module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup.Activate

/-! Each marked output component owns exactly its genuine occupied sites and free read positions. -/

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
open Translation.Packet (packets mem_packets)
open Draw (Choice outside)
open Regroup (Far options mem_options)
variable (p : Marked) (c : Choice m H S T)
    (g : Geometry m H r u δ) (hJ : Core H J)
    (v : ↥(options m (A \ M) p)) (w : Far m (A \ M) c)
    (h : ∀ x, x ∈ U ↔ Block.index 0 m x ∈ A)
    (ht : T ∈ packets H (outside m H (labels H A) M p))
    (hp : p.1 ∈ packets H S)
    (hs : S ⊆ labels H U)
    (hz : M = Z.image (Block.index 0 m))

def far (J : Finset (Grid m)) (c : Choice m H S T)
    (w : Far m (A \ M) c) (i : ↥T) :=
  Register.support (w i).val ∪ Raise.children J i.val (w i).val

def ordinary (J : Finset (Grid m)) (Y : Finset Site) (i : ↥Y) :=
  J.image (address i.val)

def vacant (A M : Finset Site) (T : Finset (Finset Site)) :=
  A \ (M ∪ Register.support T)

theorem ordinary_eq {Y : Finset Site} (i : ↥Y) :
    ordinary J Y i = coreSites J {i.val} := by rw [ordinary,coreSites,singleton_biUnion]

theorem far_eq (i : ↥T) : far J c w i = claim J i.val (w i).val :=
  (claim_eq J _ _).symm

theorem claim_inside (h : ∀ x, x ∈ U ↔ Block.index 0 m x ∈ A)
    (hD : D ⊆ labels H U) (hy : Y ⊆ A) : claim J Y D ⊆ U := by
  refine union_subset ?_ (fun x hx => (h x).mpr (hy (parent hx)))
  intro x hx
  obtain ⟨X,hX,hx⟩ := Register.mem_support.mp hx
  exact (mem_labels.mp (hD hX)).1 hx

include g hJ h ht hs in
theorem far_ledger : Ledger U (far J c w) := by
  constructor
  · intro i
    rw [far_eq]
    exact claim_inside h
      ((mem_options.mp (w i).property).1.trans ((Draw.mem_choices.mp (c i).property).1.trans hs))
      ((mem_labels.mp (mem_filter.mp ((mem_packets.mp ht).1 i.property)).1).1)
  intro i j hn
  rw [far_eq,far_eq]
  have hT := (mem_packets.mp ht).2
  exact separated hJ g (Draw.mem_choices.mp (c i).property).2.1.1
    (Draw.mem_choices.mp (c j).property).2.1.1
    (mem_options.mp (w i).property).1 (mem_options.mp (w j).property).1
    (Draw.output_choice c i).subset (Draw.output_choice c j).subset
    ((Register.apart_iff g.positive.le).mpr
      (hT.apart _ i.property _ j.property (fun he => hn (Subtype.ext he))))

include h in
theorem ordinary_ledger (hY : Y ⊆ A) (J : Finset (Grid m)) : Ledger U (ordinary J Y) := by
  constructor
  · intro i x hx
    rw [ordinary_eq] at hx
    exact (h x).mpr (hY ((mem_singleton.mp (parent hx)).symm ▸ i.property))
  intro i j hn
  rw [ordinary_eq,ordinary_eq]
  exact core_disjoint (by simpa using (fun e => hn (Subtype.ext e) : i.val ≠ j.val)) J

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster
end
