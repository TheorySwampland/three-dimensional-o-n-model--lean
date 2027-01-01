module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Fringe

/-! The number of possible attachments at a given order and layer is independent of the total volume. One packet is determined by its occupied fine sites. -/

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

def active (m : ℕ) (H : ℝ) (S D : Finset (Finset Site)) (M : Finset Site) (k : ℕ) :=
  (attached m H S M).filter fun V => V ∈ packets H D ∧ size V ≤ k

theorem mem_active : V ∈ active m H S D M k ↔
    V ∈ attached m H S M ∧ V ∈ packets H D ∧ size V ≤ k := mem_filter

theorem active_packet (h : V ∈ active m H S D M k) :
    Acceleration.Register.Packet H V := (mem_packets.mp (mem_active.mp h).2.1).2

theorem support_subset (hH : 0 ≤ H) (h : V ∈ active m H S D M k) :
    support V ⊆ fringe m H k M := by
  obtain ⟨ha,_,hk⟩ := mem_active.mp h
  intro x hx
  obtain ⟨X,hX,hx⟩ := mem_support.mp hx
  exact fringe_contains (located hH ha (active_packet h) hk hX) hx

theorem fringe_card (m : ℕ) (H : ℝ) (k : ℕ) (M : Finset Site) :
    (fringe m H k M).card ≤ M.card * (box (radius m H k)).card := by
  refine card_biUnion_le.trans ?_
  have h (z : Site) :
      (StatisticalMechanics.move (Block.center 0 m z) (box (radius m H k))).card =
      (box (radius m H k)).card := card_map _
  simp only [h,sum_const,smul_eq_mul,le_refl]

def options (m : ℕ) (H : ℝ) (p k : ℕ) := 2 ^ (p * (box (radius m H k)).card)

theorem count_active (hH : 0 ≤ H) (hp : M.card ≤ p) :
    (active m H S D M k).card ≤ options m H p k := by
  have hi : Set.InjOn support (↑(active m H S D M k)) :=
    fun _ hu _ hv => (active_packet hu).unique (active_packet hv)
  have hs : (active m H S D M k).image support ⊆ (fringe m H k M).powerset := by
    intro Y hY
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hY
    exact mem_powerset.mpr (support_subset hH hV)
  rw [← card_image_of_injOn hi]
  refine (card_le_card hs).trans ?_
  rw [card_powerset,options]
  exact Nat.pow_le_pow_right (by decide) ((fringe_card m H k M).trans (Nat.mul_le_mul_right _ hp))

theorem empty_active (m : ℕ) (H : ℝ) (S D : Finset (Finset Site)) (M : Finset Site) (k : ℕ) :
    ∅ ∈ active m H S D M k := by
  refine mem_active.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩,
    mem_packets.mpr ⟨empty_subset _,fun _ h => (notMem_empty _ h).elim,
    fun _ h => (notMem_empty _ h).elim⟩,by simp [size]⟩
  exact fun U hu he => (he.ne_empty (subset_empty.mp hu)).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
