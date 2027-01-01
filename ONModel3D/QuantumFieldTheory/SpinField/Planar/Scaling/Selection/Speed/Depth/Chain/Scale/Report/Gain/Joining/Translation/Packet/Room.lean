module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Series

/-! A common interior permits the same choices at every following layer, up to the fixed Taylor order. -/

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

variable {D' : Finset (Finset Site)} {a e h : ℕ} {f g : Leaf} {B b c : ℝ}

theorem active_mono (ha : a ≤ k) :
    active m H S D M a ⊆ active m H S D M k := by
  intro V hv
  obtain ⟨hv,hp,hs⟩ := mem_active.mp hv
  exact mem_active.mpr ⟨hv,hp,hs.trans ha⟩

structure Room (m : ℕ) (H B : ℝ) (k : ℕ) (U : ℕ → Finset Site) (j n : ℕ) : Prop where
  large : (radius m H k:ℝ) + m ≤ B
  full : ∀ i, j < i → i ≤ j+n → contains (U i) (width m*B + radius m H k)

theorem Room.tail (h : Room m H B k U j (n+1)) : Room m H B k U (j+1) n :=
  ⟨h.large,fun i hi hi' => h.full i (by omega) (by omega)⟩

structure Shared (m : ℕ) (H : ℝ) (k : ℕ) (S S' : Finset (Finset Site)) (M : Finset Site)
    (D D' : Finset (Finset Site)) : Prop where
  left : D ⊆ S
  right : D' ⊆ S'
  region : ∀ X ⊆ fringe m H k M, X ∈ D ↔ X ∈ D'

theorem Shared.eq {S' : Finset (Finset Site)} (hs : Shared m H k S S' M D D')
    (hH : 0 ≤ H) (ha : a ≤ k) : active m H S D M a = active m H S' D' M a := by
  have hu := active_subset (S := S) hH hs.right (fun X hx => (hs.region X hx).mp)
  have hv := active_subset (S := S') hH hs.left (fun X hx => (hs.region X hx).mpr)
  exact Subset.antisymm (fun _ hx => mem_active.mpr
    ⟨(mem_active.mp (hu (active_mono ha hx))).1,(mem_active.mp (hu (active_mono ha hx))).2.1,
      (mem_active.mp hx).2.2⟩)
    (fun _ hx => mem_active.mpr
    ⟨(mem_active.mp (hv (active_mono ha hx))).1,(mem_active.mp (hv (active_mono ha hx))).2.1,
      (mem_active.mp hx).2.2⟩)

theorem common_next (h : Room m H B k U j (n+1)) (h' : Room m H B k U' j (n+1))
    (hm : inside (nextMark m M V) B) :
    Shared m H k (labels H U (j+1)) (labels H U' (j+1)) (nextMark m M V)
      (remainder m H U j M V) (remainder m H U' j M V) := by
  refine ⟨filter_subset ..,filter_subset ..,?_⟩
  intro X hx
  have h₁ := hx.trans ((fringe_inside hm m H k).subset (h.full _ (Nat.lt_succ_self _) (by omega)))
  have h₂ := hx.trans ((fringe_inside hm m H k).subset (h'.full _ (Nat.lt_succ_self _) (by omega)))
  simp only [remainder,outside,distant,pieces,mem_filter,mem_powerset,h₁,h₂,true_and]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
