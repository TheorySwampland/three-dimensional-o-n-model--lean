module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Collapse

/-! Only admissible packets enter an actual transition, so identities need to hold only on disjoint microscopic supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (hits edges)
open Shield.Frontier.Letter (Attached)
variable {j k p : ℕ} {V : Finset (Finset Site)} {X : Finset Site}

open Vacuum (pieces)
variable {ℓ n : ℕ} {U U' : ℕ → Finset Site}



variable {t : ℂ} {f g : Reading} {w : Finset Site → ℂ}

theorem assembled (geo : Geometry m H r u δ) (ht : Acceleration.Register.Packet H T)
    (c : Choice m H S T) : Acceleration.Register.Packet H (assemble c) := by
  refine (components c ?_).packet geo
  have hs : ∀ X ∈ T, Connected H X := ht.connected
  have he := packets_eq hs
  have hv : T ∈ packets H T := mem_packets.mpr ⟨Subset.rfl,ht⟩
  rw [he] at hv
  exact ((blocks (lattice H)).mem_families.mp hv).2

theorem marked_assembled (geo : Geometry m H r u δ) (hv : Acceleration.Register.Packet H V)
    (ht : T ∈ packets H (distant (lattice H) P (M ∪ output m V))) (c : Choice m H S T) :
    Acceleration.Register.Packet H (V ∪ assemble c) := by
  refine packet_union geo hv (assembled geo (mem_packets.mp ht).2 c) (m := m) ?_
  rw [assemble_output]
  intro x hx y hy
  obtain ⟨Y,hY,hy⟩ := mem_support.mp hy
  exact fun he => (mem_filter.mp ((mem_packets.mp ht).1 hY)).2 y hy x
    (mem_union_right _ hx) ((lattice H).symm he)

def RepresentsPacket (t : ℂ) (H : ℝ) (g f : Reading) :=
  ∀ D, Acceleration.Register.Packet H D → g D = restore t f D

theorem RepresentsPacket.transfer (h : RepresentsPacket t H g f)
    (geo : Geometry m H r u δ) (hs : ∀ X ∈ S, Connected H X) :
    Transfer m H S P g (restore t (collapse m H S t f)) := by
  intro T ht
  rw [← collapse_transfer hs T ht]
  exact sum_congr rfl fun c _ => h _ (assembled geo (mem_packets.mp ht).2 c)

theorem RepresentsPacket.branch (h : RepresentsPacket t H g f)
    (geo : Geometry m H r u δ) (hs : ∀ X ∈ S, Connected H X) (hw : ∀ X, w X ≠ 0) :
    Branch m H S D P M g (weight w t) (fun V => restore t (append m H S t w f V)) := by
  intro V ha hv T ht
  rw [← append_branch hs hw V ha hv T ht]
  exact sum_congr rfl fun c _ => h _ (marked_assembled geo (mem_packets.mp hv).2 ht c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
