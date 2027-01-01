module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Stability
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Compare

/-! Preserve the active-site budget and the two interior inclusions at every stage of the short comparison. -/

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

open Filter
local notation "base" => (width m : ℝ)
variable {N : ℕ} {x : Site}

variable {S' : Finset (Finset Site)} {y : Site}

variable {b b' : ℂ → Reading} {a i : ℕ} {E : ℝ}

def Reachable (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (j : ℕ) (M : Finset Site)
    (D : Finset (Finset Site)) :=
  available (lattice H) (title m) (labels H U j) M ⊆ D

theorem next_reachable (g : Geometry m H r u δ) (U : ℕ → Finset Site)
    (j : ℕ) (M : Finset Site) (V : Finset (Finset Site)) :
    Reachable m H U (j+1) (nextMark m M V) (remainder m H U j M V) := by
  apply covers g (fun _ => piece_connected g.positive.le)
  exact Subset.rfl

def Guard (m : ℕ) (H : ℝ) (N k : ℕ) (B : ℝ) (U : ℕ → Finset Site) (j n : ℕ) :=
  Room m H B k U j n ∧ j + n ≤ N/4+1 ∧ 8 ≤ N ∧
    ∀ i, j ≤ i → i < j+n →
      contains (U i) (central m N i) ∧ width m * B + radius m H k ≤ central m N i

theorem Guard.tail (h : Guard m H N k B U j (n+1)) : Guard m H N k B U (j+1) n :=
  ⟨h.1.tail,by have := h.2.1; omega,h.2.2.1,
    fun i hi hi' => h.2.2.2 i (by omega) (by omega)⟩

theorem Guard.support (h : Guard m H N k B U j (n+1)) (hH : 0 ≤ H) (hm : inside M B)
    (hv : V ∈ active m H S D M a) (ha : a ≤ k) :
    inside (Acceleration.Register.support V) (central m N j) :=
  fun x hx => (fringe_inside hm m H k x (support_subset hH (active_mono ha hv) hx)).trans
    (h.2.2.2 j le_rfl (by omega)).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
