module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Location
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! With no new stopping sites, empty layers only move the register. A nonempty packet adds at most its order in marked cells. -/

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
variable {S' D' : Finset (Finset Site)} {U U' : Finset Site} {B : ℝ}

variable {R : Register Site}

theorem current_record {I A : Type} (R : Register A) (j : ℕ) (U : I → Finset A)
    (V : Finset I) (hs : R.stops (j+1) = ∅) :
    (record R j U V).current (j+1) = (R.current j ∪ V.biUnion U).image (R.parent j) := by
  rw [Register.current,Register.current,Register.step]
  simp only [record,Joining.Precision.Partition.next,Joining.Precision.Partition.record_eq R j _ j le_rfl,
    ite_true,hs,union_empty,image_union]
  congr 1
  ext y
  simp only [mem_biUnion,Attach.send,mem_image]
  grind

def nextMark (m : ℕ) (M : Finset Site) (V : Finset (Finset Site)) :=
  (M ∪ output m V).image (Block.index 0 m)

theorem advance_eq (hr : R.parent j = Block.index 0 m) (hs : R.stops (j+1) = ∅)
    (V : Finset (Finset Site)) :
    (advance R j m V).current (j+1) = nextMark m (R.current j) V := by
  rw [advance,current_record _ _ _ _ hs,hr,nextMark]
  ext
  simp only [mem_image,mem_union,output,mem_biUnion]

theorem output_size (h : Acceleration.Register.Packet H V) (m : ℕ) :
    (output m V).card ≤ size V :=
  card_biUnion_le.trans (sum_le_sum fun X hx => title_size (h.connected X hx).1 m)

theorem next_count (h : Acceleration.Register.Packet H V) (m : ℕ) (M : Finset Site) :
    (nextMark m M V).card ≤ M.card + size V :=
  card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl (output_size h m)))

theorem next_inside (g : Geometry m H r u δ) (hb : (radius m H k:ℝ) + m ≤ B)
    (hm : inside M B) (h : V ∈ active m H S D M k) : inside (nextMark m M V) B := by
  have hh := (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) (radius m H k))).trans hb
  have hn := (Nat.cast_nonneg (α := ℝ) m).trans hh
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  refine shrink g hh ?_
  rcases mem_union.mp hy with hy|hy
  · linarith only [hm y hy,hn]
  exact output_bound g hb hm h y hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
