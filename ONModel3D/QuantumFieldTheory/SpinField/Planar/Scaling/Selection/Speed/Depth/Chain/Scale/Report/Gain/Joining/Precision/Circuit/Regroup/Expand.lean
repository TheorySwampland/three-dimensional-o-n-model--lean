module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup.Piece

/-! Rewrite a fixed pair of fine and coarse letter assignments by summing the exact correction slots in each completed marked trial. -/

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

variable {G : Type} [AddCommMonoid G] [Module ℝ G]
    (K L : Site → ℝ) (f : Finset (Finset Site) → G)

def term (A M : Finset Site) (m : ℕ) (p : Marked) (X : Finset Site) :=
  channel K L A (M ∪ output m p.2) X • f p.1

def packet (A M : Finset Site) (m : ℕ) (p : Marked) (V : Finset (Finset Site)) :=
  channel K L A (M ∪ output m p.2) (Register.output m (p.1 \ V)) • f V

theorem at_packet (A M : Finset Site) (m : ℕ) (p : Marked) :
    filled m (A \ M) (term K L f A M m) p =
      ∑ V ∈ options m (A \ M) p, packet K L f A M m p V := by
  refine sum_congr rfl fun V hv => ?_
  have hh := (mem_filter.mp hv).2
  unfold term packet
  rw [completed,← hh.output,Draw.part_fst hh.1]

theorem correction (A M : Finset Site) (m : ℕ) (p : Marked) :
    (∏ y ∈ A, K y) • f p.1 =
      ∑ X ∈ ((A \ M) \ output m p.2).powerset, term K L f A M m p X := by
  have he : (A \ M) \ output m p.2 = A \ (M ∪ output m p.2) := by
    ext
    simp only [mem_sdiff,mem_union]
    tauto
  rw [he,expand_one K L A (M ∪ output m p.2),sum_smul]
  rfl

local notation "S₀" => labels H U
local notation "D₀" => distant (lattice H) (labels H U) B
local notation "P₀" => labels H A

theorem expansion (g : Geometry m H r u δ)
    (h : ∀ x, x ∈ U ↔ Block.index 0 m x ∈ A)
    (hB : B.image (Block.index 0 m) ⊆ M) :
    (∑ V ∈ packets H D₀, (∏ y ∈ A, K y) • f V) =
    ∑ p ∈ attached m H S₀ M, if p.1 ∈ packets H D₀ then Draw.price p.1 •
      ∑ T ∈ packets H (outside m H P₀ M p), ∑ c : Choice m H S₀ T,
        Draw.cost c • ∑ V ∈ options m (A \ M) (fuse ⟨p,combined (ensemble c)⟩),
          packet K L f A M m (fuse ⟨p,combined (ensemble c)⟩) V else 0 := by
  have e := expand_region g h hB (term K L f A M m)
  simp only [at_packet] at e
  rw [← e,← Draw.total]
  exact sum_congr rfl fun p _ => congrArg (Draw.price p.1 • ·) (correction K L f A M m p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup
end
