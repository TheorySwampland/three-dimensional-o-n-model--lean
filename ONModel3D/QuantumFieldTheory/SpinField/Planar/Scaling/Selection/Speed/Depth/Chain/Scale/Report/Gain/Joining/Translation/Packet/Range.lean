module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reach from the current marked cells through the title graph. A single contact costs at most one enlarged cell width and one support diameter. -/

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

def stride (m : ℕ) (H : ℝ) (k : ℕ) := k * H + span m H

def visible (m : ℕ) (H : ℝ) (k : ℕ) (M : Finset Site) (j : ℕ) : Set (Finset Site) :=
  {X | ∀ x ∈ X, ∃ z ∈ M, ‖x-Block.center 0 m z‖ ≤ (j+1:ℝ)*stride m H k}

theorem visible_mono (hH : 0 ≤ H) : Monotone (visible m H k M) := by
  intro j i hj X h x hx
  obtain ⟨z,hz,he⟩ := h x hx
  refine ⟨z,hz,he.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · exact add_le_add (Nat.cast_le.mpr hj) le_rfl
  unfold stride span
  positivity

theorem visible_first (hH : 0 ≤ H) (hx : Connected H X) (hk : X.card ≤ k)
    (h : ¬(lattice H).Apart (title m X) M) : X ∈ visible m H k M 0 := by
  obtain ⟨i,hi,z,hz,he⟩ := (contact_iff hH).mp h
  obtain ⟨u,hu,ht⟩ := child hx.1 hi
  have hh : Block.center 0 m z ∈ Block.tile 0 m z := by
    rw [Block.tile,Block.mem_move_box,sub_self,norm_zero]
    exact Nat.cast_nonneg _
  intro x hX
  refine ⟨z,hz,?_⟩
  rw [Nat.cast_zero,zero_add,one_mul,stride]
  exact (norm_sub_le_norm_sub_add_norm_sub x u _).trans
    (add_le_add ((hx.diam hH hX hu).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hk) hH)) (Acceleration.Register.distance ht hh he))

theorem visible_next (hH : 0 ≤ H) (hx : Connected H X) (hy : Connected H Y)
    (hk : Y.card ≤ k) (h : ¬(lattice H).Apart (title m Y) (title m X))
    (hv : X ∈ visible m H k M j) : Y ∈ visible m H k M (j+1) := by
  obtain ⟨i,hi,l,hl,he⟩ := (contact_iff hH).mp h
  obtain ⟨x,hx',ht⟩ := child hx.1 hl
  obtain ⟨y,hy',hu⟩ := child hy.1 hi
  obtain ⟨z,hz,hz'⟩ := hv x hx'
  intro a ha
  refine ⟨z,hz,?_⟩
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ (stride ..)]
  refine (norm_sub_le_norm_sub_add_norm_sub a x _).trans (add_le_add ?_ hz')
  exact (norm_sub_le_norm_sub_add_norm_sub a y x).trans
    (add_le_add ((hy.diam hH ha hy').trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hH)) (Acceleration.Register.distance hu ht he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
