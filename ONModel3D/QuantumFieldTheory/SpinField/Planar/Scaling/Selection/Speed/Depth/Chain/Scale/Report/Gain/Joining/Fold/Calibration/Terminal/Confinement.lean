module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Distance
import Mathlib.Tactic.Linarith

/-! Bound each recorded lower slot at its own physical level using only the accumulated number of occupied cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct

open Finset
open Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join (Linked)
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open scoped Classical

variable {m j N : ℕ} {H r u δ K : ℝ} {S W X Y M : Finset Site}

set_option maxHeartbeats 1100000

open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (tile_dist index_mem center)
open Precision.Circuit.Prune.Display (step)
open Acceleration.Register (width_real Geometry size support mem_support)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join (attached_linked output_bound)
open Fair (SlotIndex degree)
open Translation.Packet (packets mem_packets outside)
open Translation.Reversal.Average (branches)
open Turn.Draw (Marked output)
local notation "β" => (width m:ℝ)

variable {v x y : Site} {B R : ℝ} {p : Marked} {T : Finset (Finset Site)}
    {U : ℕ → Finset Site} {L : Finset SlotIndex}

def Confined (m : ℕ) (v : Site) (L : Finset SlotIndex) (B : ℝ) :=
  ∀ i ∈ L, Bounded m (i.1-1) v i.2 B

theorem Confined.raise (h : Confined m v L B) (he : B ≤ R) :
    Confined m v L R := fun i hi => (h i hi).raise he

theorem Confined.next (h : Confined m v L B) (ht : Bounded m j v (Acceleration.Register.support T) B) :
    Confined m v (Fair.append L j T) B := by
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · exact h i hi
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hi
  exact fun x hx => ht x (Acceleration.Register.subset_support hY hx)

theorem bounded_step (g : Geometry m H r u δ) (hb : 1 ≤ B)
    (h : Bounded m j v M B) (hp : p ∈ branches m H T (M.image (index 0 m))) :
    Bounded m (j+1) v (parent m M p) (B + size p.1*H) ∧
    Bounded m j v (Acceleration.Register.support p.1) (β*(B + size p.1*H + 2)) := by
  have hv := (mem_packets.mp (Fair.branch_packet hp)).2
  have hl := attached_linked g (mem_filter.mp hp).1 hv
  have ho : Bounded m (j+1) v (parent m M p) (B + size p.1*H) :=
    ((h.up hb).links hl g.positive.le).raise (by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (output_bound g hv))
        g.positive.le))
  refine ⟨ho,?_⟩
  intro x hx
  obtain ⟨X,hX,hx⟩ := Acceleration.Register.mem_support.mp hx
  obtain ⟨y,hy,hd⟩ := Turn.Draw.covered p.2 hX (hv.connected X hX) g.positive.le m hx
  have hy' := ho y (mem_union_right _ (Turn.Draw.subset_output m p.2 hX hy))
  refine (child_extent (m := m) (j := j) x y v).trans ?_
  have hm : (m:ℝ) ≤ β := by simp [width]; linarith
  rw [mul_add β _ 2,add_comm _ (β*2)]
  exact add_le_add (hd.trans (show (m:ℝ)+54*H ≤ β*2 by linarith only [hm,g.wide]))
    (mul_le_mul_of_nonneg_left hy' (width_real m).le)

theorem Route.confined (h : Route m H U S j M L) (g : Geometry m H r u δ)
    (hs : Bounded m 0 v S B) (hb : 1 ≤ B) :
    Bounded m j v M (B + degree L*H) ∧ Confined m v L (β*(B + degree L*H + 2)) := by
  induction h with
  | start => exact ⟨by simpa [degree] using hs,fun _ hi => (notMem_empty _ hi).elim⟩
  | @step j M L p hr hp _ ih =>
    have hn : 0 ≤ (degree L:ℝ)*H := mul_nonneg (Nat.cast_nonneg _) g.positive.le
    obtain ⟨hm,hh⟩ := bounded_step g (hb.trans (le_add_of_nonneg_right hn)) ih.1 hp
    rw [hr.valid.degree_append,Nat.cast_add,add_mul,← add_assoc]
    refine ⟨hm,(ih.2.raise ?_).next hh⟩
    exact mul_le_mul_of_nonneg_left
      (add_le_add (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) g.positive.le)) le_rfl)
      (width_real m).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
