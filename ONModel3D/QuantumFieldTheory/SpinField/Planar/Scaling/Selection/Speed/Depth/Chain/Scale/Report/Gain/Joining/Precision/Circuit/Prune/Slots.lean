module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Realized

/-! Keep independent labels for all previous inputs, newly activated objects and unoccupied sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset Network Network.Flow Acceleration Calibration
open Letter.Period.Magnetic
open Initial (Tested)
open Initial.Place (act)
open Function (update update_self update_of_ne update_eq_self)
open Support (Space Fiber)
open Slot (Mass)
open Mark.Tree (nodes)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Circuit.Action (Uses Port moved)
open scoped Classical

variable {κ ι : Type} {F : Frame κ} {u v r H δ : ℝ} {m n : ℕ} {B X Y : Finset Site}
    (g : Cluster.Scheme F u r H δ m n) (l : Parent.Length F u r δ) (η : Wide)

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1300000
open Translation.Packet (packets mem_packets)
open Board (available)
open Register (Packet)
open Cluster (site)

variable {D : ι → Route} {E : Finset (Finset Site)}
    (he : Packet H E) {V : Finset Site}

abbrev Slots (ι : Type) (E : Finset (Finset Site)) (V : Finset Site) :=
  ι ⊕ Fin E.card ⊕ ↥V

def rows (D : ι → Route) (he : Packet H E) (V : Finset Site) : Slots ι E V → Route
  | .inl i => D i
  | .inr (.inl i) => ⟨.group (site he i),0⟩
  | .inr (.inr i) => ⟨.letter i.val,0⟩

def batch (D : ι → Route) (he : Packet H E) (V : Finset Site) : Slots ι E V → Route :=
  fun i => (rows D he V i).next

def load (z : Input F u v r D) (a : ∀ i, Space F v r (site he i))
    (b : Roster.Words (Mass F u) V) : Input F u v r (batch D he V)
  | .inl i => z i
  | .inr (.inl i) => a i
  | .inr (.inr i) => b i

def oldSlots [Fintype ι] [DecidableEq ι] (E : Finset (Finset Site)) (V : Finset Site) :=
  univ.image (Sum.inl : ι → Slots ι E V)

def groups (ι : Type) [DecidableEq ι] (E : Finset (Finset Site)) (V : Finset Site) :=
  univ.image (fun i : Fin E.card => (Sum.inr (.inl i) : Slots ι E V))

def letters (ι : Type) [DecidableEq ι] (E : Finset (Finset Site)) (V : Finset Site) :=
  univ.image (fun i : ↥V => (Sum.inr (.inr i) : Slots ι E V))

variable [Fintype ι] [DecidableEq ι]

theorem slots_all : (oldSlots (ι := ι) E V ∪ groups ι E V) ∪ letters ι E V = univ := by
  ext i
  rcases i with i | i | i <;> simp [oldSlots,groups,letters]

theorem slots_groups : Disjoint (oldSlots (ι := ι) E V) (groups ι E V) := by
  refine disjoint_left.mpr fun i hi hj => ?_
  obtain ⟨i,_,rfl⟩ := mem_image.mp hi
  simp [groups] at hj

theorem slots_letters :
    Disjoint (oldSlots (ι := ι) E V ∪ groups ι E V) (letters ι E V) := by
  refine disjoint_left.mpr fun i hi hj => ?_
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  simp [oldSlots,groups] at hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
