module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Range

/-! A finite neighborhood of the marked cells contains the complete child supports of all active packets. -/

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

theorem card_le_size (h : Acceleration.Register.Packet H V) : V.card ≤ size V := by
  calc
    V.card = ∑ _X ∈ V, 1 := by simp
    _ ≤ size V := sum_le_sum fun X hx => card_pos.mpr (h.connected X hx).1

theorem member_size (h : X ∈ V) : X.card ≤ size V :=
  single_le_sum (f := fun Y => Y.card) (fun _ _ => Nat.zero_le _) h

theorem internal (h : V ∈ attached m H S M) :
    Attached (fun X => if X ∈ V then edges (lattice H) (title m) V X else ∅)
      (hits (lattice H) (title m) V M) V := by
  refine Attach.transport (mem_filter.mp h).2
    (fun X hx he => mem_filter.mpr ⟨hx,(mem_filter.mp he).2⟩) ?_
  intro X hx Y hy he
  rw [ite_eq_left hx]
  exact mem_filter.mpr ⟨hy,(mem_filter.mp he).2⟩

theorem located (hH : 0 ≤ H) (h : V ∈ attached m H S M)
    (hp : Acceleration.Register.Packet H V) (hk : size V ≤ k) :
    (V : Set (Finset Site)) ⊆ visible m H k M k := by
  refine Attach.reachable (internal h) _ (visible_mono hH) (n := 0) ?_ ?_ ?_
  · intro X hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact visible_first hH (hp.connected X hx) ((member_size hx).trans hk) he
  · intro j _ X hx Y hy
    change Y ∈ (if X ∈ V then edges (lattice H) (title m) V X else ∅) at hy
    split at hy
    · obtain ⟨hy,he⟩ := mem_filter.mp hy
      exact visible_next hH (hp.connected X ‹X ∈ V›) (hp.connected Y hy)
        ((member_size hy).trans hk) he hx
    exact (notMem_empty _ hy).elim
  rw [zero_add]
  exact (card_le_size hp).trans hk

def radius (m : ℕ) (H : ℝ) (k : ℕ) : ℕ := ⌈(k+1:ℝ)*stride m H k⌉₊

def fringe (m : ℕ) (H : ℝ) (k : ℕ) (M : Finset Site) :=
  M.biUnion fun z => StatisticalMechanics.move (Block.center 0 m z) (box (radius m H k))

theorem fringe_contains (hx : X ∈ visible m H k M k) : X ⊆ fringe m H k M := by
  intro x h
  obtain ⟨z,hz,he⟩ := hx x h
  exact mem_biUnion.mpr ⟨z,hz,(Block.mem_move_box ..).mpr (he.trans (Nat.le_ceil _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
