module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.InverseRegion
import Mathlib.Tactic.Positivity

/-! The original fine support uniquely determines a selected inverse branch. Only a bounded enlargement of each selected parent contributes. -/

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

def sources (m : ℕ) (T : Finset (Finset Site)) :=
  (support T).biUnion fun y => StatisticalMechanics.move (Block.center 0 m y) (box (2*width m))

def multiplicity (m k : ℕ) := 2^(k*(box (2*width m)).card)

theorem support_sources (g : Geometry m H r u δ) (ht : Acceleration.Register.Packet H T)
    (c : Choice m H S T) : support (assemble c) ⊆ sources m T := by
  intro x hx
  obtain ⟨X,hX,hx⟩ := mem_support.mp hx
  obtain ⟨y,hy,hd⟩ := covered ((assembled g ht c).connected _ hX) g.positive.le m hx
  have he := subset_output m hX hy
  rw [assemble_output] at he
  refine mem_biUnion.mpr ⟨y,he,(Block.mem_move_box ..).mpr ?_⟩
  rw [← dist_eq_norm,Nat.cast_mul,Nat.cast_ofNat]
  exact hd.trans (center_slack g)

theorem choice_injective (g : Geometry m H r u δ) (ht : Acceleration.Register.Packet H T) :
    Function.Injective (fun c : Choice m H S T => support (assemble c)) := by
  intro a b he
  have hv := (assembled g ht a).unique (assembled g ht b) he
  have hg : (blocks (lattice H)).Allowed T := by
    have hp : T ∈ packets H T := mem_packets.mpr ⟨Subset.rfl,ht⟩
    rw [packets_eq ht.connected] at hp
    exact ((blocks (lattice H)).mem_families.mp hp).2
  exact choice_unique ((components a hg).unique (components b hg) hv)

theorem count_choices (g : Geometry m H r u δ) (ht : Acceleration.Register.Packet H T)
    (hk : size T ≤ k) : Fintype.card (Choice m H S T) ≤ multiplicity m k := by
  let e (c : Choice m H S T) : ↥(sources m T).powerset :=
    ⟨_,mem_powerset.mpr (support_sources g ht c)⟩
  have hi : Function.Injective e := fun _ _ h => choice_injective g ht (congrArg Subtype.val h)
  refine (Fintype.card_le_of_injective _ hi).trans ?_
  rw [Fintype.card_coe,card_powerset,multiplicity]
  refine Nat.pow_le_pow_right (by decide) (card_biUnion_le.trans ?_)
  have hv (y : Site) :
      (StatisticalMechanics.move (Block.center 0 m y) (box (2*width m))).card =
        (box (2*width m)).card := card_map _
  simp only [hv,sum_const,smul_eq_mul,ht.support_card]
  exact Nat.mul_le_mul_right _ hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
