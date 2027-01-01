module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A ring on the insertion arm needs only a polynomial lower radius.
Its report still has at most j layers and the same polynomial cardinal
bound as one ring in a cut graph. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open Critical Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (width_extent)
open TreeJet.Layout (Room depth cell reach report ring_card thickness_eq)
open TreeJet.Entry (cost)
open scoped Classical

def size (m j : ℕ) := j*width m^j

def domain (m j : ℕ) := box (size m j)

structure Placed (m N j d : ℕ) (p : Site) : Prop where
  exponent : 1 ≤ N
  large : 25*width m ≤ j
  room : Room m (j^N) d
  bound : ‖p‖ + (d:ℝ) ≤ size m j

namespace Placed

variable {m N j d : ℕ} {p : Site} (h : Placed m N j d p)

include h

theorem positive : 1 ≤ j := by
  have := h.large
  have := width_pos m
  omega

theorem limit : d ≤ size m j :=
  Nat.cast_le (α := ℝ) |>.mp ((le_add_of_nonneg_left (norm_nonneg p)).trans h.bound)

theorem length : TreeJet.Layout.depth m (j^N) d + 1 ≤ j := by
  have hN := h.exponent
  have he : j ≤ 32*Survey.thickness 4 (j^N) := by
    rw [thickness_eq N h.positive]
    exact (le_self_pow₀ h.positive (by omega : N*4 ≠ 0)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  have hb := h.room.bounds.1
  rw [TreeJet.Layout.cell,width_extent] at hb
  have hp := ((Nat.mul_le_mul_left _ he).trans hb).trans h.limit
  rw [size,Nat.mul_comm j] at hp
  exact (Nat.pow_le_pow_iff_right h.room.base).mp (Nat.le_of_mul_le_mul_right hp h.positive)

theorem degree :
    j^3 ≤ TreeJet.Layout.reach m (j^N) d ∧ 2*TreeJet.Layout.reach m (j^N) d + 1 ≤ j^(N*4+1) := by
  obtain ⟨ha,hb⟩ := h.room.size
  rw [thickness_eq N h.positive] at ha hb
  have hN := h.exponent
  refine ⟨(Nat.pow_le_pow_right h.positive (show 3 ≤ N*4 by omega)).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 12)).trans ha),?_⟩
  rw [pow_succ,mul_comm _ j]
  have he := Nat.mul_le_mul_right (j^(N*4)) h.large
  have hh : 25*width m*j^(N*4) = 2*(12*width m*j^(N*4))+width m*j^(N*4) := by ring
  omega

theorem card : (TreeJet.Layout.report m (j^N) d p).2.card ≤ TreeJet.Entry.cost N j := by
  rw [TreeJet.Entry.cost,pow_mul]
  exact (ring_card ..).trans (Nat.pow_le_pow_left h.degree.2 _)

theorem gap : j^(4*N) ≤ TreeJet.Layout.reach m (j^N) d - TreeJet.Layout.reach m (j^N) d / 2 := by
  rw [Nat.mul_comm 4 N,← thickness_eq N h.positive]
  exact h.room.gap

end Placed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
